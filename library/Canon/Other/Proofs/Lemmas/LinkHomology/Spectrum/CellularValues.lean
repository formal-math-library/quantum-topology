import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomologyModTwo
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.StableSquare

/-!
# Values of classes on the cells of a realisation

A based cocycle modulo two on a realisation has values on the elements of the functor at the
vertices, a cocycle of the cube complex that determines its class. So the second Steenrod square
becomes a number attached to a cocycle of the cube complex and a chain two degrees higher whose
boundary is even.
-/

noncomputable section

open scoped Classical

namespace Canon.LinkHomology.RealizationCohomology

open ElementComplex Canon.ModTwoCochain

variable {n k : ℕ} {F : BurnsideCubeFunctor n}

/-- A cochain modulo two of the cube complex. -/
abbrev CellCochain (F : BurnsideCubeFunctor n) (k q : ℕ) : Type :=
  (VertexIndex F k q →₀ ℤ) →+ ZMod 2

/-- A cochain that vanishes on boundaries. -/
def IsCellCocycle {q : ℕ} (c : CellCochain F k q) : Prop :=
  c.comp (vertexBoundary F k q) = 0

/-- A cochain of the form `a ∘ ∂`. -/
def IsCellCoboundary : {q : ℕ} → CellCochain F k q → Prop
  | 0, c => c = 0
  | q + 1, c => ∃ a : CellCochain F k q, c = a.comp (vertexBoundary F k q)

/-- A chain with even boundary. -/
def IsModTwoCycle : {q : ℕ} → (VertexIndex F k q →₀ ℤ) → Prop
  | 0, _ => True
  | q + 1, z => ∀ a : CellCochain F k q, a (vertexBoundary F k q z) = 0

theorem IsCellCoboundary.apply_cycle {q : ℕ} {c : CellCochain F k q} (hc : IsCellCoboundary c)
    {z : VertexIndex F k q →₀ ℤ} (hz : IsModTwoCycle z) : c z = 0 := by
  rcases q with - | q
  · rw [show c = 0 from hc, AddMonoidHom.zero_apply]
  · obtain ⟨a, rfl⟩ := hc
    exact hz a

theorem IsCellCoboundary.zero {q : ℕ} : IsCellCoboundary (0 : CellCochain F k q) := by
  rcases q with - | q
  · rfl
  · exact ⟨0, AddMonoidHom.zero_comp _ |>.symm⟩

theorem IsCellCoboundary.add {q : ℕ} {c c' : CellCochain F k q} (hc : IsCellCoboundary c)
    (hc' : IsCellCoboundary c') : IsCellCoboundary (c + c') := by
  rcases q with - | q
  · rw [show c = 0 from hc, show c' = 0 from hc', add_zero]
    rfl
  · obtain ⟨a, rfl⟩ := hc
    obtain ⟨a', rfl⟩ := hc'
    exact ⟨a + a', (AddMonoidHom.add_comp _ _ _).symm⟩

variable (r : SpatialRefinement F k) (hk : 0 < k) {m q : ℕ}

/-- The values of a cochain on the cells. -/
def cellValue (f : Cochain r.Realization q) : CellCochain F k q :=
  (offBaseValues (base r) q f).comp ((realizationHom r hk).f q)

theorem cellValue_add (f g : Cochain r.Realization q) :
    cellValue r hk (f + g) = cellValue r hk f + cellValue r hk g := by
  rw [cellValue, map_add, AddMonoidHom.add_comp]
  rfl

theorem isCellCocycle_cellValue {f : Cochain r.Realization q}
    (hf : f ∈ modTwoCocycles r.Realization (base r) q) : IsCellCocycle (cellValue r hk f) :=
  AddMonoidHom.ext fun s => by
    show offBaseValues (base r) q f ((realizationHom r hk).f q (vertexBoundary F k q s)) = 0
    rw [← ofBasis_d (hδ := vertexBoundary_vertexBoundary (cubicalBoundary_cubicalBoundary r hk))
      q s, (realizationHom r hk).comm]
    exact (mem_modTwoCocycles_iff.1 hf).2 _

/-- Every cocycle of the cube complex is, up to a coboundary, that of a based cocycle. -/
theorem exists_cellValue_eq {c : CellCochain F k q} (hc : IsCellCocycle c) :
    ∃ f ∈ modTwoCocycles r.Realization (base r) q, IsCellCoboundary (cellValue r hk f + c) := by
  have : Subsingleton ((vertexComplex (cubicalBoundary_cubicalBoundary r hk)).X 0) :=
    subsingleton_vertexIndex_finsupp hk
  obtain ⟨a, b, ha, hab⟩ := (isHomologyIso_realizationHom r hk).exists_cocycle isFree_ofBasis
    isFree_ofBasis q c fun s => by
      rw [ofBasis_d]
      exact DFunLike.congr_fun hc s
  refine ⟨offBaseExtend a, mem_modTwoCocycles_iff.2
    ⟨offBaseExtend_mem a, by rw [offBaseValues_extend]; exact ha⟩, ?_⟩
  have hsum : ∀ s, (cellValue r hk (offBaseExtend a) + c) s =
      b ((vertexComplex (cubicalBoundary_cubicalBoundary r hk)).d q (q - 1) s) := fun s => by
    rw [AddMonoidHom.add_apply, cellValue, offBaseValues_extend, AddMonoidHom.comp_apply, hab,
      add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  rcases q with - | q
  · exact AddMonoidHom.ext fun s => by
      rw [show s = 0 from Subsingleton.elim _ _, map_zero, map_zero]
  · exact ⟨b, AddMonoidHom.ext fun s => (hsum s).trans (congrArg b (ofBasis_d q s))⟩

/-- A based cocycle is a coboundary when its values on the cells are. -/
theorem isRelCoboundary_of_cellValue {f : Cochain r.Realization q}
    (hf : f ∈ modTwoCocycles r.Realization (base r) q)
    (h : IsCellCoboundary (cellValue r hk f)) :
    IsRelCoboundary {{base r}} f := by
  have : Subsingleton ((vertexComplex (cubicalBoundary_cubicalBoundary r hk)).X 0) :=
    subsingleton_vertexIndex_finsupp hk
  refine isRelCoboundary_point.2
    ((mem_modTwoCoboundaries_iff (mem_modTwoCocycles_iff.1 hf).1).2 ?_)
  rcases q with - | q
  · exact (isHomologyIso_realizationHom r hk).exists_eq_comp_d isFree_ofBasis isFree_ofBasis 0 _
      (mem_modTwoCocycles_iff.1 hf).2 0 fun s => DFunLike.congr_fun h s
  · obtain ⟨a, ha⟩ := h
    exact (isHomologyIso_realizationHom r hk).exists_eq_comp_d isFree_ofBasis isFree_ofBasis
      (q + 1) _ (mem_modTwoCocycles_iff.1 hf).2 a fun s =>
        (DFunLike.congr_fun ha s).trans (congrArg a (ofBasis_d q s).symm)

/-- The values of a coboundary form a coboundary. -/
theorem isCellCoboundary_cellValue {f : Cochain r.Realization q}
    (h : IsRelCoboundary {{base r}} f) : IsCellCoboundary (cellValue r hk f) := by
  have hf := isRelCocycle_point.1 h.isRelCocycle
  obtain ⟨a, ha⟩ :=
    (mem_modTwoCoboundaries_iff (mem_modTwoCocycles_iff.1 hf).1).1 (isRelCoboundary_point.1 h)
  rcases q with - | q
  · refine AddMonoidHom.ext fun s => ?_
    show offBaseValues (base r) 0 f _ = 0
    rw [ha, (offBaseComplex (base r)).shape 0 0 (by omega), AddMonoidHom.comp_zero,
      AddMonoidHom.zero_apply]
  · refine ⟨a.comp ((realizationHom r hk).f q), AddMonoidHom.ext fun s => ?_⟩
    show offBaseValues (base r) (q + 1) f _ = a ((realizationHom r hk).f q (vertexBoundary F k q s))
    rw [← ofBasis_d (hδ := vertexBoundary_vertexBoundary (cubicalBoundary_cubicalBoundary r hk))
      q s, (realizationHom r hk).comm]
    exact DFunLike.congr_fun ha _

/-- The value on a chain of the square of the class of a cocycle of the cube complex. -/
def squareValue (c : CellCochain F k m) (z : VertexIndex F k (m + 2) →₀ ℤ) : ZMod 2 :=
  if h : IsCellCocycle c then cellValue r hk (square (exists_cellValue_eq r hk h).choose) z else 0

/-- Any based cocycle with the given values computes the square value. -/
theorem squareValue_eq {c : CellCochain F k m} {z : VertexIndex F k (m + 2) →₀ ℤ}
    (hc : IsCellCocycle c) (hz : IsModTwoCycle z) {f : Cochain r.Realization m}
    (hf : f ∈ modTwoCocycles r.Realization (base r) m)
    (hfc : IsCellCoboundary (cellValue r hk f + c)) :
    squareValue r hk c z = cellValue r hk (square f) z := by
  rw [squareValue, dif_pos hc]
  obtain ⟨hg, hgc⟩ := (exists_cellValue_eq r hk hc).choose_spec
  set g := (exists_cellValue_eq r hk hc).choose
  have hdiff : IsRelCoboundary {{base r}} (f + g) := by
    refine isRelCoboundary_of_cellValue r hk (add_mem hf hg) ?_
    rw [cellValue_add, show cellValue r hk f + cellValue r hk g =
      (cellValue r hk f + c) + (cellValue r hk g + c) by
        rw [add_add_add_comm, show c + c = 0 from AddMonoidHom.ext fun s =>
          CharTwo.add_self_eq_zero (c s), add_zero]]
    exact hfc.add hgc
  have h := isCellCoboundary_cellValue r hk
    ((IsRelCoboundary.square_add (isRelCocycle_point.2 hf) hdiff))
  have h0 := h.apply_cycle hz
  rw [← _root_.add_assoc, ZModModule.add_self, zero_add, cellValue_add, AddMonoidHom.add_apply,
    CharTwo.add_eq_zero] at h0
  exact h0

/-- A square value one gives a non-zero Steenrod square. -/
theorem hasSquare_of_squareValue {c : CellCochain F k m} {z : VertexIndex F k (m + 2) →₀ ℤ}
    (hc : IsCellCocycle c) (hz : IsModTwoCycle z) (h : squareValue r hk c z = 1) :
    HasSquare ({{base r}} : Set (Set r.Realization)) m := by
  obtain ⟨f, hf, hfc⟩ := exists_cellValue_eq r hk hc
  rw [squareValue_eq r hk hc hz hf hfc] at h
  refine ⟨f, isRelCocycle_point.2 hf, fun hb => one_ne_zero (α := ZMod 2) ?_⟩
  rw [← h, (isCellCoboundary_cellValue r hk hb).apply_cycle hz]

/-- A cochain of the cube complex that is no coboundary is `1` on a chain with even boundary. -/
theorem exists_cycle_of_not_isCellCoboundary {g : CellCochain F k (q + 1)}
    (hg : ¬ IsCellCoboundary g) : ∃ z, IsModTwoCycle z ∧ g z = 1 := by
  have : Fintype (VertexIndex F k (q + 1)) := Fintype.ofFinite _
  let L : CellCochain F k q →+ (VertexIndex F k (q + 1) → ZMod 2) :=
    { toFun := fun a i => a (vertexBoundary F k q (Finsupp.single i 1))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let S : Submodule (ZMod 2) (VertexIndex F k (q + 1) → ZMod 2) :=
    AddSubgroup.toZModSubmodule 2 L.range
  have hnot : (fun i => g (Finsupp.single i 1)) ∉ S := fun ⟨a, ha⟩ => hg ⟨a,
    Finsupp.addHom_ext fun i t => by
      rw [← Finsupp.smul_single_one i t, map_zsmul, map_zsmul]
      exact congrArg (t • ·) (congrFun ha i).symm⟩
  obtain ⟨φ, hφ, hφS⟩ := S.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let z : VertexIndex F k (q + 1) →₀ ℤ :=
    ∑ i, Finsupp.single i ((φ (Pi.single i 1)).val : ℤ)
  have hz : ∀ v : CellCochain F k (q + 1), v z = φ fun i => v (Finsupp.single i 1) := fun v => by
    conv_rhs => rw [← Finset.univ_sum_single fun i => v (Finsupp.single i 1)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finsupp.smul_single_one i ((φ (Pi.single i 1)).val : ℤ), map_zsmul, zsmul_eq_mul,
      Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id,
      show Pi.single i (v (Finsupp.single i 1)) =
        v (Finsupp.single i 1) • (Pi.single i 1 : VertexIndex F k (q + 1) → ZMod 2) by
        rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  refine ⟨z, fun a => ?_, ?_⟩
  · refine (hz (a.comp (vertexBoundary F k q))).trans ?_
    have : φ (L a) ∈ S.map φ := Submodule.mem_map_of_mem ⟨a, rfl⟩
    rw [hφS, Submodule.mem_bot] at this
    exact this
  · rw [hz g]
    exact Fin.eq_one_of_ne_zero _ hφ

/-- A non-zero Steenrod square is seen by a square value one. -/
theorem exists_squareValue_eq_one (h : HasSquare ({{base r}} : Set (Set r.Realization)) m) :
    ∃ c z, IsCellCocycle (q := m) c ∧ IsModTwoCycle z ∧ squareValue r hk c z = 1 := by
  obtain ⟨f, hf, hb⟩ := h
  have hf' := isRelCocycle_point.1 hf
  have hg : ¬ IsCellCoboundary (cellValue r hk (square f)) := fun hc =>
    hb (isRelCoboundary_of_cellValue r hk (isRelCocycle_point.1 hf.square) hc)
  obtain ⟨z, hz, hz1⟩ := exists_cycle_of_not_isCellCoboundary hg
  refine ⟨cellValue r hk f, z, isCellCocycle_cellValue r hk hf', hz, ?_⟩
  rw [squareValue_eq r hk (isCellCocycle_cellValue r hk hf') hz hf' ?_, hz1]
  rw [show cellValue r hk f + cellValue r hk f = 0 from AddMonoidHom.ext fun s =>
    CharTwo.add_self_eq_zero _]
  exact .zero

end Canon.LinkHomology.RealizationCohomology

end
