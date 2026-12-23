/-
The graphs of groups of marked codes.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Marked
import Canon.Lemmas.LowDimensionalTopology.GraphCode.OfGlued
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.MarkedEnd

/-!
# Gluings by matrices

When the words of the ends of a marked code are injective marks its graph code is glued, and in
every graph of groups that it marks the subgroup of a dart is the image of the mark and the
gluing is the map of the matrix in the marks.

## Main definitions

* `LowDimensionalTopology.MarkedCode.HasMarks`.

## Main results

* `LowDimensionalTopology.MarkedCode.HasMarks.isGlued`, `LowDimensionalTopology.MarkedCode.HasMarks.glued`,
  `LowDimensionalTopology.MarkedCode.HasMarks.glued_rev`.
-/

open NormalSurfaces.Conjugacy (GenWord)
open DihedralGroup LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology

universe u

/-- An edge given by two homomorphisms of a model at generators of the model: the subgroup of the
dart is the image of the first and the gluing takes the first to the second. -/
theorem GraphCode.Marking.glued_of_gens {K : Type u} [Group K] {V D : Type} {c : GraphCode}
    {Γ : GraphGroup K V D} (M : Marking c Γ) (k : Fin c.numEdges) {A : Type} [Group A]
    (f : A →* listedGroup (c.vertex (M.fstEnd k))) (g : A →* listedGroup (c.vertex (M.sndEnd k)))
    {S : Set A} (hS : Subgroup.closure S = ⊤)
    (hpairs : ∀ q ∈ (c.edge k).2, ∃ x, f x = listedVal _ q.1)
    (hgens : ∀ x ∈ S, ∃ q ∈ (c.edge k).2, f x = listedVal _ q.1 ∧ g x = listedVal _ q.2) :
    Γ.edge (M.dartEquiv (k, true)) =
        f.range.map ((Γ.grp (M.vertexEquiv (M.fstEnd k))).subtype.comp
          (M.grpEquiv (M.fstEnd k)).toMonoidHom) ∧
      ∀ y, Γ.tr (M.dartEquiv (k, true)) (M.grpEquiv _ (f y) : K) =
        (M.grpEquiv (M.sndEnd k) (g y) : K) := by
  have key : ∀ y, (M.grpEquiv _ (f y) : K) ∈ Γ.edge (M.dartEquiv (k, true)) ∧
      Γ.tr (M.dartEquiv (k, true)) (M.grpEquiv _ (f y) : K) =
        (M.grpEquiv (M.sndEnd k) (g y) : K) := by
    intro y
    have hy : y ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top y
    induction hy using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨q, hq, hf, hg⟩ := hgens x hx
      rw [hf, hg]
      exact ⟨M.edge_eq k ▸ Subgroup.subset_closure ⟨q, hq, rfl⟩, M.tr_eq k q hq⟩
    | one => simp
    | mul x y _ _ hx hy =>
      simp only [map_mul, Subgroup.coe_mul]
      exact ⟨mul_mem hx.1 hy.1, by rw [Γ.tr_mul _ _ hx.1 _ hy.1, hx.2, hy.2]⟩
    | inv x _ hx =>
      simp only [map_inv, Subgroup.coe_inv]
      refine ⟨inv_mem hx.1, ?_⟩
      have h := Γ.tr_mul _ _ hx.1 _ (inv_mem hx.1)
      rw [mul_inv_cancel, Γ.tr_one, hx.2] at h
      exact eq_inv_of_mul_eq_one_right h.symm
  refine ⟨le_antisymm ?_ ?_, fun y => (key y).2⟩
  · rw [M.edge_eq, Subgroup.closure_le]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨x, hx⟩ := hpairs q hq
    exact ⟨f x, ⟨x, rfl⟩, by simp [hx]⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact (key y).1

/-- The generators of the toral model generate it. -/
theorem closure_torusGen : Subgroup.closure ({torusGen 0, torusGen 1} : Set TorusEnd) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun v => ?_
  rw [torusEnd_eq v]
  exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
    (zpow_mem (Subgroup.subset_closure (by simp)) _)

/-- The generators of the annular model generate it. -/
theorem closure_annulusGen :
    Subgroup.closure ({annulusGen, (1, sr 0), (1, sr 1)} : Set AnnulusEnd) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun v => ?_
  obtain ⟨t, y⟩ := v
  rw [show ((t, y) : AnnulusEnd) = annulusGen ^ t.toAdd * (1, y) by
    ext <;> simp [annulusGen, ← ofAdd_zsmul]]
  refine mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _) ?_
  have h0 : ((1, sr 0) : AnnulusEnd) ∈
      Subgroup.closure ({annulusGen, (1, sr 0), (1, sr 1)} : Set AnnulusEnd) :=
    Subgroup.subset_closure (by simp)
  have h1 : ((1, r 1) : AnnulusEnd) ∈
      Subgroup.closure ({annulusGen, (1, sr 0), (1, sr 1)} : Set AnnulusEnd) := by
    rw [show ((1, r 1) : AnnulusEnd) = (1, sr 0) * (1, sr 1) by simp]
    exact mul_mem h0 (Subgroup.subset_closure (by simp))
  rcases y with i | i <;> obtain ⟨i, rfl⟩ := ZMod.intCast_surjective i
  · rw [show ((1, r (Int.cast i)) : AnnulusEnd) = (1, r 1) ^ i by simp]
    exact zpow_mem h1 _
  · rw [show ((1, sr (Int.cast i)) : AnnulusEnd) = (1, sr 0) * (1, r 1) ^ i by simp]
    exact mul_mem h0 (zpow_mem h1 _)

/-- A gluing by an invertible map of a model, seen from the opposite dart. -/
theorem GraphGroup.edge_rev_of_model {K : Type u} [_root_.Group K] {V D : Type}
    (Γ : GraphGroup K V D) {d : D} {A : Type} [_root_.Group A] {f g : A →* K}
    {θ θ' : A → A} (hθ : ∀ y, θ (θ' y) = y)
    (he : Γ.edge d = f.range) (ht : ∀ y, Γ.tr d (f y) = g (θ y)) :
    Γ.edge (Γ.rev d) = g.range ∧ ∀ y, Γ.tr (Γ.rev d) (g y) = f (θ' y) := by
  have hback : ∀ y, g y = Γ.tr d (f (θ' y)) := fun y => by rw [ht, hθ]
  have hmem : ∀ y, f y ∈ Γ.edge d := fun y => he ▸ ⟨y, rfl⟩
  refine ⟨le_antisymm (fun z hz => ?_) ?_, fun y => by rw [hback, Γ.tr_rev _ _ (hmem _)]⟩
  · have h1 := Γ.tr_mem _ z hz
    rw [Γ.rev_rev, he] at h1
    obtain ⟨y, hy⟩ := h1
    refine ⟨θ y, ?_⟩
    have h2 := Γ.tr_rev _ z hz
    rw [Γ.rev_rev, ← hy, ht] at h2
    exact h2
  · rintro _ ⟨y, rfl⟩
    exact hback y ▸ Γ.tr_mem _ _ (hmem _)

namespace MarkedCode

/-- The inverse matrix. -/
theorem const_mul_constantsInv {g : Constants} (h : IsUnit (const g).det) :
    const g * const (constantsInv g) = 1 ∧ const (constantsInv g) * const g = 1 ∧
      IsUnit (const (constantsInv g)).det ∧
      (g.1.2 = 0 ∧ g.2.1 = 0 → (constantsInv g).1.2 = 0 ∧ (constantsInv g).2.1 = 0) := by
  have hd : (g.1.1 * g.2.2 - g.1.2 * g.2.1) * (g.1.1 * g.2.2 - g.1.2 * g.2.1) = 1 := by
    rw [const, Matrix.det_fin_two_of] at h
    rcases Int.isUnit_iff.1 h with h | h <;> simp [h]
  have h1 : const g * const (constantsInv g) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [const, constantsInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hd | linear_combination
  have h2 : const (constantsInv g) * const g = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [const, constantsInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hd | linear_combination
  refine ⟨h1, h2, ?_, fun h' => by simp [constantsInv, h'.1, h'.2]⟩
  exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h2, Matrix.det_one])

/-- The words of an end give the mark. -/
def IsMarkOf (P : Presentation) (w : EndWords) : MarkedEnd (listedGroup P) → Prop
  | .inl m => w.1 = false ∧ m (torusGen 0) = listedVal P w.2.1 ∧
      m (torusGen 1) = listedVal P w.2.2.1
  | .inr m => w.1 = true ∧ m annulusGen = listedVal P w.2.1 ∧
      m (1, sr 0) = listedVal P w.2.2.1 ∧ m (1, sr 1) = listedVal P w.2.2.2

/-- The words of all ends are injective marks. -/
def HasMarks (c : MarkedCode)
    (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.toGraphCode.vertex e.1))) : Prop :=
  ∀ e : ℕ × ℕ, e.2 < c.numEnds e.1 → IsMarkOf _ (c.endWords e) (m e) ∧ (m e).Injective

/-- A map of the model of a glued pair: the map of the matrix between marks of one kind. -/
def IsGluedMap {P Q : Presentation} (g : Constants) : MarkedEnd (listedGroup P) →
    MarkedEnd (listedGroup Q) → (listedGroup P → listedGroup Q → Prop) → Prop
  | .inl m, .inl m', R => ∀ y, R (m y) (m' (torusMap (const g) y))
  | .inr m, .inr m', R => ∀ y, R (m y) (m' (annulusMatrixMap (const g) y))
  | _, _, _ => False

variable {c : MarkedCode} {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.toGraphCode.vertex e.1))}

/-- A matrix of an annular gluing is one of signs. -/
theorem exists_signMatrix {g : Constants} (h : IsUnit (const g).det) (h' : g.1.2 = 0 ∧ g.2.1 = 0) :
    ∃ s d : ℤˣ, g = (((s : ℤ), 0), (0, (d : ℤ))) ∧ const g = signMatrix s d := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
  obtain ⟨rfl, rfl⟩ := h'
  rw [const, Matrix.det_fin_two_of, mul_zero, sub_zero, IsUnit.mul_iff] at h
  exact ⟨h.1.unit, h.2.unit, by simp, by simp [const, signMatrix]⟩

/-- The words of a glued pair in the marks, for each kind. -/
theorem HasMarks.exists_model (hm : HasMarks c m) {d : MarkedGlue} (ht : c.glueTest d = true) :
    ∃ (A : Type) (_ : Group A) (f : A →* listedGroup (c.toGraphCode.vertex d.1.1.1))
      (g : A →* listedGroup (c.toGraphCode.vertex d.1.2.1)) (S : Set A),
      Function.Injective f ∧ Function.Injective g ∧ Subgroup.closure S = ⊤ ∧
      (∀ q ∈ c.pairs d, ∃ x ∈ S, f x = listedVal _ q.1 ∧ g x = listedVal _ q.2) ∧
      (∀ x ∈ S, ∃ q ∈ c.pairs d, f x = listedVal _ q.1 ∧ g x = listedVal _ q.2) ∧
      f.range = (m d.1.1).range ∧
      ∀ R, (∀ y, R (f y) (g y)) → IsGluedMap d.2 (m d.1.1) (m d.1.2) R := by
  obtain ⟨hi, hj, hkind, hdet, hoff⟩ := glueTest_iff.1 ht
  obtain ⟨hma, hinj⟩ := hm d.1.1 hi
  obtain ⟨hmb, hinj'⟩ := hm d.1.2 hj
  generalize m d.1.1 = a at hma hinj ⊢
  generalize m d.1.2 = b at hmb hinj' ⊢
  rcases a with a | a <;> rcases b with b | b <;> obtain ⟨hka, hma⟩ := hma <;>
    obtain ⟨hkb, hmb⟩ := hmb
  · have himg := listedVal_torusImages hmb.1 hmb.2 d.2
    refine ⟨TorusEnd, inferInstance, a, b.comp (torusMap (const d.2)), _, hinj,
      hinj'.comp ((bijective_torusMap_iff _).2 hdet).1, closure_torusGen, fun q hq => ?_,
      fun x hx => ?_, rfl, fun R h => h⟩
    · simp only [pairs, EndWords.gens, EndWords.images, hka, hkb, cond_false, torusImages,
        List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨_, Set.mem_insert _ _, hma.1, (himg 0).symm⟩
      · exact ⟨_, Set.mem_insert_of_mem _ rfl, hma.2, (himg 1).symm⟩
    · simp only [pairs, EndWords.gens, EndWords.images, hka, hkb, cond_false, torusImages,
        List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left]
      rcases hx with rfl | rfl
      · exact Or.inl ⟨hma.1, (himg 0).symm⟩
      · exact Or.inr ⟨hma.2, (himg 1).symm⟩
  · simp [hka, hkb] at hkind
  · simp [hka, hkb] at hkind
  · obtain ⟨s, t, hg, hM⟩ := exists_signMatrix hdet (hoff hka)
    obtain ⟨h1, h2, h3⟩ := listedVal_annulusImages hmb.1 hmb.2.1 hmb.2.2 s t
    refine ⟨AnnulusEnd, inferInstance, a, b.comp (annulusMatrixMap (const d.2)), _, hinj,
      hinj'.comp (hM ▸ (annulusMatrixMap_signMatrix s t).symm ▸ bijective_annulusMap s t).1,
      closure_annulusGen, fun q hq => ?_, fun x hx => ?_, rfl, fun R h => h⟩
    · simp only [pairs, EndWords.gens, EndWords.images, hka, hkb, cond_true, hg, annulusImages,
        List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨_, Set.mem_insert _ _, hma.1,
          by rw [MonoidHom.comp_apply, hM, annulusMatrixMap_signMatrix]; exact h1.symm⟩
      · exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_insert _ _), hma.2.1,
          by rw [MonoidHom.comp_apply, hM, annulusMatrixMap_signMatrix]; exact h2.symm⟩
      · exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl), hma.2.2,
          by rw [MonoidHom.comp_apply, hM, annulusMatrixMap_signMatrix]; exact h3.symm⟩
    · simp only [MonoidHom.comp_apply, hM, annulusMatrixMap_signMatrix]
      simp only [pairs, EndWords.gens, EndWords.images, hka, hkb, cond_true, hg, annulusImages,
        List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left]
      rcases hx with rfl | rfl | rfl
      · exact Or.inl ⟨hma.1, h1.symm⟩
      · exact Or.inr (Or.inl ⟨hma.2.1, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨hma.2.2, h3.symm⟩)

/-- **Injective marks glue the graph code.** -/
theorem HasMarks.isGlued (hm : HasMarks c m) (hwf : c.isWellFormed = true) :
    c.toGraphCode.IsGlued := fun k hk => by
  have hk' : k < c.2.length := by simpa [GraphCode.numEdges, toGraphCode] using hk
  obtain ⟨A, _, f, g, S, hf, hg, -, hpairs, -⟩ :=
    hm.exists_model ((isWellFormed_iff.1 hwf).2.1 _ (List.getElem_mem hk'))
  have he := edge_toGraphCode (c := c) hk'
  unfold GraphCode.fstHom GraphCode.sndHom at *
  revert hpairs hf hg f g
  generalize c.pairs c.2[k] = qs at he
  intro f g hf hg hpairs
  refine GraphCode.ker_fstHom_eq_of_injective (M := A) (f := he ▸ f) (g := he ▸ g) ?_ ?_ ?_ <;>
    revert he <;> generalize c.toGraphCode.edge k = E <;> rintro rfl
  · exact hf
  · exact hg
  · exact fun q hq => (hpairs q hq).imp fun x hx => hx.2

/-- **The gluing of a marked dart is the map of the matrix in the marks.** -/
theorem HasMarks.glued (hm : HasMarks c m) (hwf : c.isWellFormed = true) {K : Type u} [Group K]
    {V D : Type} {Γ : GraphGroup K V D} (M : c.toGraphCode.Marking Γ)
    (k : Fin c.toGraphCode.numEdges) {a b : Fin c.toGraphCode.numVertices} {i j : ℕ}
    {g : Constants} (hd : c.2[(k : ℕ)]'(by simpa [GraphCode.numEdges, toGraphCode] using k.2) =
      ((((a : ℕ), i), ((b : ℕ), j)), g)) :
    Γ.edge (M.dartEquiv (k, true)) = (m (a, i)).range.map
        ((Γ.grp (M.vertexEquiv a)).subtype.comp (M.grpEquiv a).toMonoidHom) ∧
      IsGluedMap g (m (a, i)) (m (b, j)) fun x y =>
        Γ.tr (M.dartEquiv (k, true)) (M.grpEquiv a x : K) = (M.grpEquiv b y : K) := by
  have hk' : (k : ℕ) < c.2.length := by simpa [GraphCode.numEdges, toGraphCode] using k.2
  have he := edge_toGraphCode (c := c) hk'
  have ht := (isWellFormed_iff.1 hwf).2.1 _ (List.getElem_mem hk')
  rw [hd] at he ht
  obtain ⟨A, _, f, f', S, -, -, hS, hpairs, hgens, hrange, hmap⟩ := hm.exists_model ht
  obtain rfl : M.fstEnd k = a := Fin.ext (by rw [← M.fstEnd_eq, he])
  obtain rfl : M.sndEnd k = b := Fin.ext (by rw [← M.sndEnd_eq, he])
  obtain ⟨h1, h2⟩ := M.glued_of_gens k f f' hS
    (fun q hq => by
      rw [he] at hq
      obtain ⟨x, -, hx, -⟩ := hpairs q hq
      exact ⟨x, hx⟩)
    (fun x hx => by
      rw [he]
      exact hgens x hx)
  exact ⟨hrange ▸ h1, hmap _ h2⟩

/-- **The opposite dart is glued by the inverse matrix.** -/
theorem HasMarks.glued_rev (hm : HasMarks c m) (hwf : c.isWellFormed = true) {K : Type u} [Group K]
    {V D : Type} {Γ : GraphGroup K V D} (M : c.toGraphCode.Marking Γ)
    (k : Fin c.toGraphCode.numEdges) {a b : Fin c.toGraphCode.numVertices} {i j : ℕ}
    {g : Constants} (hd : c.2[(k : ℕ)]'(by simpa [GraphCode.numEdges, toGraphCode] using k.2) =
      ((((a : ℕ), i), ((b : ℕ), j)), g)) :
    Γ.edge (M.dartEquiv (k, false)) = (m (b, j)).range.map
        ((Γ.grp (M.vertexEquiv b)).subtype.comp (M.grpEquiv b).toMonoidHom) ∧
      IsGluedMap (constantsInv g) (m (b, j)) (m (a, i)) fun x y =>
        Γ.tr (M.dartEquiv (k, false)) (M.grpEquiv b x : K) = (M.grpEquiv a y : K) := by
  have hk' : (k : ℕ) < c.2.length := by simpa [GraphCode.numEdges, toGraphCode] using k.2
  have ht := (isWellFormed_iff.1 hwf).2.1 _ (List.getElem_mem hk')
  rw [hd] at ht
  obtain ⟨hi, hj, -, hdet, hoff⟩ := glueTest_iff.1 ht
  obtain ⟨hka, -⟩ := hm (a, i) hi
  obtain ⟨hinv1, hinv2, hdet', hoff'⟩ := const_mul_constantsInv hdet
  obtain ⟨h1, h2⟩ := hm.glued hwf M k hd
  generalize m (a, i) = p at hka h1 h2 ⊢
  generalize m (b, j) = q at h1 h2 ⊢
  rw [show M.dartEquiv (k, false) = Γ.rev (M.dartEquiv (k, true)) by
    rw [M.rev_dartEquiv]; rfl]
  let ι := (Γ.grp (M.vertexEquiv a)).subtype.comp (M.grpEquiv a).toMonoidHom
  let κ := (Γ.grp (M.vertexEquiv b)).subtype.comp (M.grpEquiv b).toMonoidHom
  rcases p with p | p <;> rcases q with q | q
  · obtain ⟨he, htr⟩ := Γ.edge_rev_of_model (f := ι.comp p) (g := κ.comp q)
      (θ' := torusMap (const (constantsInv g)))
      (fun y => by rw [← MonoidHom.comp_apply, ← torusMap_mul, hinv1, torusMap_one]; rfl)
      (h1.trans (MonoidHom.map_range ι p)) h2
    exact ⟨he.trans (MonoidHom.map_range κ q).symm, htr⟩
  · exact h2.elim
  · exact h2.elim
  · obtain ⟨s, t, -, hM⟩ := exists_signMatrix hdet (hoff hka.1)
    obtain ⟨s', t', -, hM'⟩ := exists_signMatrix hdet' (hoff' (hoff hka.1))
    obtain ⟨he, htr⟩ := Γ.edge_rev_of_model (f := ι.comp p) (g := κ.comp q)
      (θ' := annulusMatrixMap (const (constantsInv g)))
      (fun y => by
        rw [← MonoidHom.comp_apply, ← isEndModel_annulus.map_matrix_mul ⟨s, t, hM⟩ ⟨s', t', hM'⟩,
          hinv1, show (1 : Matrix (Fin 2) (Fin 2) ℤ) = signMatrix 1 1 by
            simp [signMatrix, Matrix.one_fin_two], annulusMatrixMap_signMatrix, annulusMap_one]
        rfl)
      (h1.trans (MonoidHom.map_range ι p)) h2
    exact ⟨he.trans (MonoidHom.map_range κ q).symm, htr⟩

end MarkedCode

end LowDimensionalTopology
