import Canon.Lemmas.StringNet.BoundaryCount
import Canon.Lemmas.StringNet.CyclePairing
import Canon.Lemmas.StringNet.Decoration
import Canon.Lemmas.StringNet.DualGraphMap
import Canon.Lemmas.StringNet.SideTransfer
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# The Schmidt spectrum of the sphere functional on a cycle between two faces

On a cycle of `n` edges between two faces `f` and `g`, the matrix of amplitudes between the data at
`f` and at `g` of the sphere functional, read on labellings with square roots of the dimensions as
weights, has rows that are orthogonal, the row of a labelling having the squared norm of the
product of the dimensions of its labels, times one constant. So its normalised spectrum takes the
value `(∏ j, d (q j)) / D ^ (n - 1)` once for every `n` labels `q` and every vector of a basis of
the morphisms from the unit object to their product.

## Main results

* `StringNet.mul_conjTranspose_sideAmplitude_cycle`: the Gram matrix is diagonal.
* `StringNet.sum_cycle_eq_sum_word`: labellings of the cycle are words of `n` labels.
* `StringNet.schmidtSum_sideAmplitude_cycle`: the sum over the normalised spectrum.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory Matrix
open scoped ComplexConjugate

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}
  (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
  (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)
  (hbase : ∀ h, M.face (base h) = h) {f g : F}

section Data

variable (hv : ∀ z, M.rot (M.rot z) = z ∧ M.rot z ≠ z) (hall : ∀ h, h = f ∨ h = g)

include hv hall in
/-- On a cycle between two faces every edge has exactly one side in each of them. -/
theorem bijective_edge_subtype {h : F} :
    Function.Bijective fun d : {d // M.face d = h} => M.edge d.1 := by
  refine ⟨fun a b hab => ?_, fun e => ?_⟩
  · rcases (M.edge_eq_iff _ _).1 hab with he | he
    · exact Subtype.ext he.symm
    · exact absurd (by rw [a.2, ← he, b.2]) (M.face_ne_of_forall_valence_two hv a.1)
  · obtain ⟨x, rfl⟩ := M.edge_surjective e
    by_cases hx : M.face x = h
    · exact ⟨⟨x, hx⟩, rfl⟩
    · refine ⟨⟨M.flip x, ?_⟩, M.edge_flip_eq x⟩
      have hne := M.face_ne_of_forall_valence_two hv x
      rcases hall (M.face x) with h1 | h1 <;> rcases hall (M.face (M.flip x)) with h2 | h2 <;>
        rcases hall h with h3 | h3 <;> rw [h1] at hx hne <;> rw [h2] at hne ⊢ <;> rw [h3] at hx ⊢ <;>
        first | exact absurd rfl hx | exact absurd rfl hne

omit [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [PivotalCategoryB C] [IsSpherical C] in
open Classical in
include hv hall in
/-- Labellings with a frame index at `f` are the same as data at `f`. -/
theorem exists_equiv_sideData :
    ∃ Θ : (Σ l : E → SimpleClass C, Fin (Module.finrank ℂ
        (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))) ≃ SideData C M o base {f},
      ∀ p : StateIndex C M o base, sideOf hbase {f} p = Θ ⟨p.1, p.2 f⟩ := by
  let ee := Equiv.ofBijective _ (bijective_edge_subtype hv hall (h := f))
  let Φ : (Σ l : E → SimpleClass C, Fin (Module.finrank ℂ
      (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))) ≃ FaceData C M o base f :=
    Equiv.sigmaCongr (Equiv.arrowCongr ee.symm (Equiv.refl _))
      fun l => finCongr (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
        (faceWord_edge hbase l f)).symm
  refine ⟨Φ.trans (Equiv.piUnique fun h : ({f} : Set F) => FaceData C M o base h.1).symm,
    fun p => ?_⟩
  rw [Equiv.trans_apply, Equiv.eq_symm_apply]
  rfl

end Data

section Spectrum

variable [DecidableEq F] (φ : space ℂ C M o base →ₗ[ℂ] ℂ) (r : SimpleClass C → ℂ)
  (hreal : ∀ i, conj (r i) = r i) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim ℂ i.out)

omit [IsCStarFusion C] [IsSpherical C] in
open Classical in
include hB hreal hr in
/-- The Gram matrix of the amplitudes between the two faces of a cycle is diagonal. -/
theorem mul_conjTranspose_sideAmplitude_cycle [Fintype E]
    (hv : ∀ z, M.rot (M.rot z) = z ∧ M.rot z ≠ z) (hfg : f ≠ g) (hall : ∀ h, h = f ∨ h = g)
    [Fintype ↥({f} : Set F)] [Fintype ↥({f}ᶜ : Set F)] {c : ℝ} (hflat : IsFlatAcross B φ f g c)
    (Θ : (Σ l : E → SimpleClass C, Fin (Module.finrank ℂ
        (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))) ≃ SideData C M o base {f})
    (hΘ : ∀ p : StateIndex C M o base, sideOf hbase {f} p = Θ ⟨p.1, p.2 f⟩) :
    sideAmplitude B hbase (φ ∘ₗ weightedDualGraphMap ℂ M o base r) {f} *
        (sideAmplitude B hbase (φ ∘ₗ weightedDualGraphMap ℂ M o base r) {f})ᴴ =
      diagonal fun a => (((c * ∏ e, (PivotalCategoryB.scalarDim ℂ ((Θ.symm a).1 e).out).re : ℝ)) :
        ℂ) := by
  have := IsFusion.simple_unit ℂ C
  have hgc : g ∈ ({f}ᶜ : Set F) := fun h => hfg (Set.mem_singleton_iff.1 h).symm
  -- the index at both faces
  let idx : ∀ l : E → SimpleClass C,
      Fin (Module.finrank ℂ (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) →
      Fin (Module.finrank ℂ (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) g)) →
      StateIndex C M o base := fun l i j =>
    ⟨l, fun h => if e : h = f then Fin.cast (by rw [e]) i
      else Fin.cast (by rw [(hall h).resolve_left e]) j⟩
  have hif : ∀ l i j, (idx l i j).2 f = i := fun l i j => by simp [idx]
  have hig : ∀ l i j, (idx l i j).2 g = j := fun l i j => by simp [idx, hfg.symm]
  set φG := φ ∘ₗ weightedDualGraphMap ℂ M o base r with hφG
  set K := sideAmplitude B hbase φG {f} with hK
  have hglue : ∀ a z p, faceDataOf hbase p = glueSides {f} a z → K a z = conj (φG (stateVec B p)) :=
    fun a z p h => by
      change dataAmplitude B hbase φG (glueSides {f} a z) = _
      rw [← h, dataAmplitude_faceDataOf]
  have hzero : ∀ a z, (¬ ∃ p, faceDataOf hbase p = glueSides {f} a z) → K a z = 0 :=
    fun a z h => dataAmplitude_of_not_exists B hbase φG h
  -- the data on the other side determine the labelling and the index at `g`
  have hside : ∀ p q : StateIndex C M o base,
      sideOf hbase {f}ᶜ p = sideOf hbase {f}ᶜ q → p.1 = q.1 ∧ HEq (p.2 g) (q.2 g) := by
    intro p q h
    have hd : faceDataOf hbase p g = faceDataOf hbase q g := congrFun h ⟨g, hgc⟩
    obtain ⟨l, i⟩ := p
    obtain ⟨l', i'⟩ := q
    obtain rfl : l = l' := funext fun e => by
      obtain ⟨x, rfl⟩ := (bijective_edge_subtype hv hall (h := g)).2 e
      exact congrFun (congrArg Sigma.fst hd) x
    simp only [faceDataOf, Sigma.mk.injEq, heq_eq_eq, true_and] at hd
    exact ⟨rfl, heq_of_eq (Fin.cast_injective _ hd)⟩
  have hrow : ∀ l i z, K (Θ ⟨l, i⟩) z ≠ 0 → ∃ j, z = sideOf hbase {f}ᶜ (idx l i j) := by
    intro l i z hz
    by_contra hne
    refine hz (hzero _ _ ?_)
    rintro ⟨p, hp⟩
    obtain ⟨h1, h2⟩ := (glueSides_eq_iff hbase {f} _ z p).1 hp
    rw [hΘ] at h1
    obtain ⟨l', s⟩ := p
    obtain ⟨rfl, hs⟩ := Sigma.mk.inj_iff.1 (Θ.injective h1)
    refine hne ⟨s g, ?_⟩
    rw [← h2]
    refine congrArg (sideOf hbase {f}ᶜ) (Sigma.ext rfl (heq_of_eq (funext fun h => ?_)))
    rcases hall h with rfl | rfl
    · exact (eq_of_heq hs).trans (hif l' i (s g)).symm
    · exact (hig l' i (s h)).symm
  have hval : ∀ l i j, K (Θ ⟨l, i⟩) (sideOf hbase {f}ᶜ (idx l i j)) =
      conj (φG (stateVec B (idx l i j))) := fun l i j =>
    hglue _ _ _ ((glueSides_eq_iff hbase {f} _ _ _).2 ⟨by rw [hΘ, hif], rfl⟩)
  have hoff : ∀ l i j l' i', l' ≠ l → K (Θ ⟨l', i'⟩) (sideOf hbase {f}ᶜ (idx l i j)) = 0 := by
    intro l i j l' i' hl
    by_contra hne
    obtain ⟨j', hj'⟩ := hrow l' i' _ hne
    exact hl (hside _ _ hj').1.symm
  have hsame : ∀ l i i' j, sideOf hbase {f}ᶜ (idx l i' j) = sideOf hbase {f}ᶜ (idx l i j) := by
    intro l i i' j
    refine funext fun h => ?_
    obtain ⟨h, hh⟩ := h
    obtain rfl : h = g := (hall h).resolve_left hh
    simp only [sideOf, faceDataOf]
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp only [hig]
  -- the value at a basis vector
  have hd : ∀ i, ((PivotalCategoryB.scalarDim ℂ (SimpleClass.out i : C)).re : ℂ) =
      r i * r i := fun i => by
    rw [← sq, hr]
    exact Complex.conj_eq_iff_re.1 (by rw [← hr, map_pow, hreal])
  have hamp : ∀ l i j, φG (stateVec B (idx l i j)) = (∏ e, r (l e)) *
      φ (mk ℂ M o base (fun e => (l e).out) (Function.update
        (Function.update 0 f (B _ i)) g (B _ j))) := fun l i j => by
    rw [hφG, LinearMap.comp_apply]
    refine (congrArg φ (weightedDualGraphMap_labelIncl_labelTprod r l _)).trans ?_
    rw [map_smul, smul_eq_mul, finprod_eq_prod_of_fintype]
    refine congrArg (_ * φ ·) (congrArg (mk ℂ M o base fun e => (l e).out) (funext fun h => ?_))
    rcases hall h with rfl | rfl
    · rw [Function.update_of_ne hfg, Function.update_self, hif]
    · rw [Function.update_self, hig]
  ext a a'
  obtain ⟨⟨l, i⟩, rfl⟩ := Θ.surjective a
  obtain ⟨⟨l', i'⟩, rfl⟩ := Θ.surjective a'
  simp only [mul_apply, conjTranspose_apply, RCLike.star_def, diagonal_apply,
    Equiv.symm_apply_apply, Θ.apply_eq_iff_eq]
  rw [← Fintype.sum_of_injective (fun j => sideOf hbase {f}ᶜ (idx l i j))
    (fun j j' h => by simpa [hig] using (hside _ _ h).2) _
    (fun z => K (Θ ⟨l, i⟩) z * conj (K (Θ ⟨l', i'⟩) z)) (fun z hz => ?_) fun j => rfl]
  · by_cases hl : l' = l
    · subst hl
      rw [Finset.sum_congr rfl fun j _ => show _ =
        conj (((∏ e, r (l' e)) * (∏ e, r (l' e))) *
          (φ (mk ℂ M o base _ (Function.update (Function.update 0 f (B _ i)) g (B _ j))) *
            conj (φ (mk ℂ M o base _ (Function.update (Function.update 0 f (B _ i')) g (B _ j))))))
        from ?_, ← map_sum, ← Finset.mul_sum, hflat]
      · rw [Function.update_self, Function.update_self, daggerInner_frame B hB,
          ← Finset.prod_mul_distrib]
        simp only [← hd, map_mul, map_prod, Complex.conj_ofReal, Complex.ofReal_mul,
          Complex.ofReal_prod]
        split_ifs with h1 h2 h2
        · rw [map_one, mul_one, mul_comm]
        · exact absurd (by rw [h1]) h2
        · exact absurd (by simpa using h2) h1
        · simp
      · rw [hval, ← hsame l' i i' j, hval, hamp, hamp]
        simp only [map_mul, map_prod, hreal, Complex.conj_conj]
        ring
    · rw [if_neg fun h => hl (congrArg Sigma.fst h).symm]
      exact Finset.sum_eq_zero fun j _ => by rw [hoff l i j l' i' hl, map_zero, mul_zero]
  · by_cases h0 : K (Θ ⟨l, i⟩) z = 0
    · rw [h0, zero_mul]
    · obtain ⟨j, rfl⟩ := hrow l i z h0
      exact absurd ⟨j, rfl⟩ hz

omit [IsCStarFusion C] [DaggerCategory C] [DecidableEq F] in
include hbase in
/-- Labellings of a cycle with a frame index at one face are words of labels with a basis vector
of the morphisms from the unit object to their product. -/
theorem sum_cycle_eq_sum_word [Fintype E] [DecidableEq E] [Fintype (SimpleClass C)]
    (hv : ∀ z, M.rot (M.rot z) = z ∧ M.rot z ≠ z) (hall : ∀ h, h = f ∨ h = g) {n : ℕ}
    (hn : Nat.card E = n) (G : ℝ → ℝ) :
    ∑ p : Σ l : E → SimpleClass C, Fin (Module.finrank ℂ
        (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)),
        G (∏ e, (PivotalCategoryB.scalarDim ℂ (p.1 e).out).re) =
      ∑ q : Fin n → SimpleClass C,
        (Module.finrank ℂ (𝟙_ C ⟶ listObj (fun j => (q j).out) (List.finRange n)) : ℝ) *
          G (∏ j, (PivotalCategoryB.scalarDim ℂ (q j).out).re) := by
  classical
  set L := walk M (base f) with hL
  have hmem : ∀ x, x ∈ L ↔ M.face x = f := mem_walk_base_iff M hbase f
  let ε : Fin L.length ≃ E := Equiv.ofBijective (fun j => M.edge (L.get j))
    ⟨fun a b h => List.nodup_iff_injective_get.1 (nodup_walk M _) (congrArg Subtype.val
      ((bijective_edge_subtype hv hall).1 (a₁ := ⟨L.get a, (hmem _).1 (List.get_mem _ _)⟩)
        (a₂ := ⟨L.get b, (hmem _).1 (List.get_mem _ _)⟩) h)),
      fun e => by
        obtain ⟨x, rfl⟩ := (bijective_edge_subtype hv hall (h := f)).2 e
        obtain ⟨j, hj⟩ := List.mem_iff_get.1 ((hmem x.1).2 x.2)
        exact ⟨j, by simp only [hj]⟩⟩
  obtain rfl : L.length = n := by rw [← hn, ← Nat.card_congr ε, Nat.card_fin]
  let sgn : Fin L.length → (SimpleClass C ≃ SimpleClass C) := fun j =>
    if o.1 (L.get j) then Equiv.refl _ else (SimpleClass.dual_involutive ℂ).toPerm
  let Λ : (E → SimpleClass C) ≃ (Fin L.length → SimpleClass C) :=
    (Equiv.arrowCongr ε.symm (Equiv.refl _)).trans (Equiv.piCongrRight sgn)
  have hiso : ∀ (b : Bool) (a : SimpleClass C), Nonempty (signed b a.out ≅
      ((if b then Equiv.refl _ else (SimpleClass.dual_involutive ℂ).toPerm) a).out) ∧
      PivotalCategoryB.scalarDim ℂ
          ((if b then Equiv.refl _ else (SimpleClass.dual_involutive ℂ).toPerm) a).out =
        PivotalCategoryB.scalarDim ℂ a.out := by
    rintro (_ | _) a
    · obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ a
      have e : (a.outᘁ : C) ≅ (SimpleClass.dual ℂ a).out := rightDualIso inferInstance p
      exact ⟨⟨e⟩, ((PivotalCategoryB.scalarDim_rightDual_of_isSpherical ℂ IsFusion.unit_end
        a.out).symm.trans (PivotalCategoryB.scalarDim_eq_of_iso ℂ e)).symm⟩
    · exact ⟨⟨Iso.refl _⟩, rfl⟩
  rw [Fintype.sum_sigma]
  refine Fintype.sum_equiv Λ _ _ fun l => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcomp : ∀ j, Λ l j = sgn j (l (M.edge (L.get j))) := fun j => rfl
  refine congrArg₂ (· * ·) (congrArg Nat.cast ?_) (congrArg G ?_)
  · have hw : L = (List.finRange L.length).map L.get := (by rw [← List.ofFn_eq_map, List.ofFn_get])
    refine Eq.trans (congrArg (fun K => Module.finrank ℂ (𝟙_ C ⟶ listObj
      (leg M o fun e => (l e).out) K)) hw) ?_
    rw [listObj_map]
    exact (Linear.homCongr ℂ (Iso.refl _) (listIso (fun j =>
      (hiso (o.1 (L.get j)) (l (M.edge (L.get j)))).1.some) _)).finrank_eq
  · rw [← ε.prod_comp]
    refine Finset.prod_congr rfl fun j _ => congrArg Complex.re ?_
    exact ((hiso (o.1 (L.get j)) (l (M.edge (L.get j)))).2).symm

variable (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)

open Classical in
include hB hU hreal hr in
/-- **The spectrum on a cycle.** For a cycle of `n` edges between two faces `f` and `g` and a
nonzero functional `φ` on string nets that lets loops around the vertices out at the price of
their dimensions, the normalised spectrum of the amplitudes across the cut `{f}` takes the value
`(∏ j, d (q j)) / D ^ (n - 1)` with the multiplicity `dim Hom(𝟙, q 0 ⊗ ⋯ ⊗ q (n - 1))`. -/
theorem schmidtSum_sideAmplitude_cycle [Fintype F] [Fintype (SimpleClass C)]
    [Fintype ↥({f} : Set F)] [Fintype ↥({f}ᶜ : Set F)]
    (hv : ∀ z, M.rot (M.rot z) = z ∧ M.rot z ≠ z) (hfg : f ≠ g) (hall : ∀ h, h = f ∨ h = g)
    (hφ : φ ≠ 0)
    (hloop : ∀ p X, φ ∘ₗ loops ℂ M o base (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ)
    {n : ℕ} (hn : Nat.card E = n) (hn0 : n ≠ 0) {f₀ : ℝ → ℝ} (hf₀ : f₀ 0 = 0) :
    Quantum.schmidtSum f₀
        (sideAmplitude B hbase (φ ∘ₗ weightedDualGraphMap ℂ M o base r) {f}) =
      ∑ q : Fin n → SimpleClass C,
        (Module.finrank ℂ (𝟙_ C ⟶ listObj (fun j => (q j).out) (List.finRange n)) : ℝ) *
          f₀ ((∏ j, (PivotalCategoryB.scalarDim ℂ (q j).out).re) /
            (∑ a : SimpleClass C, (PivotalCategoryB.scalarDim ℂ a.out).re ^ 2) ^ (n - 1)) := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨c, hc, hflat⟩ := exists_pos_isFlatAcross B hB hU hv hfg hall hbase φ hφ hloop
  obtain ⟨Θ, hΘ⟩ := exists_equiv_sideData (C := C) (o := o) hbase hv hall
  have hdiag := mul_conjTranspose_sideAmplitude_cycle B hB hbase φ r hreal hr hv hfg hall hflat Θ hΘ
  set K := sideAmplitude B hbase (φ ∘ₗ weightedDualGraphMap ℂ M o base r) {f}
  have hspec : ∀ G : ℝ → ℝ, G 0 = 0 →
      ∑ i, G ((isHermitian_mul_conjTranspose_self K).eigenvalues i) =
        ∑ q : Fin n → SimpleClass C,
          (Module.finrank ℂ (𝟙_ C ⟶ listObj (fun j => (q j).out) (List.finRange n)) : ℝ) *
            G (c * ∏ j, (PivotalCategoryB.scalarDim ℂ (q j).out).re) := by
    intro G hG
    rw [(isHermitian_mul_conjTranspose_self K).sum_eigenvalues_eq_of_eq_mul_diagonal_mul
        (1 : Matrix (SideData C M o base {f}) (SideData C M o base {f}) ℂ)
        (fun a => c * ∏ e, (PivotalCategoryB.scalarDim ℂ ((Θ.symm a).1 e).out).re)
        (by rw [conjTranspose_one, Matrix.mul_one])
        (by rw [hdiag, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]) hG,
      ← Θ.sum_comp]
    simp only [Equiv.symm_apply_apply]
    exact sum_cycle_eq_sum_word hbase hv hall hn fun x => G (c * x)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hreal' : ∀ a : SimpleClass C, ((PivotalCategoryB.scalarDim ℂ a.out).re : ℂ) =
      PivotalCategoryB.scalarDim ℂ a.out := fun a =>
    Complex.conj_eq_iff_re.1 (by rw [← hr, map_pow, hreal])
  have htot : ∑ q : Fin (m + 1) → SimpleClass C,
      (Module.finrank ℂ (𝟙_ C ⟶ listObj (fun j => (q j).out) (List.finRange (m + 1))) : ℝ) *
        ∏ j, (PivotalCategoryB.scalarDim ℂ (q j).out).re =
      (∑ a : SimpleClass C, (PivotalCategoryB.scalarDim ℂ a.out).re ^ 2) ^ m := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow,
      Complex.ofReal_natCast, hreal']
    exact sum_finrank_unit_hom_mul_prod ℂ fun _ : Fin (m + 1) => true
  rw [Quantum.schmidtSum, show ∑ i, (isHermitian_mul_conjTranspose_self K).eigenvalues i = _ from
    hspec id rfl, hspec (fun x => f₀ (x / _)) (by simp [hf₀])]
  simp only [id_eq, mul_left_comm _ c, ← Finset.mul_sum, htot, mul_div_mul_left _ _ hc.ne',
    Nat.succ_sub_one]

end Spectrum

end StringNet
