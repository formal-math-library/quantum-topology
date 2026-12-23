/-
A Cartan datum with its index set relabelled.
-/
import Canon.QuantumInvariant.WeightForm
import Canon.RootSystem.ReducedWord
import Mathlib.Data.Finsupp.Basic

/-!
# Relabelling the index set of a Cartan datum

When a bijection of the index sets carries one Cartan datum to another, it carries along the
notions that are read off the Cartan matrix and the symmetrizers: finite type, simplicity, the
determinant, roots, the sum of the positive roots, the invariant form and the longest words.

## Main definitions

* `QuantumGroup.CartanDatum.IsRelabelled C C' e`: `C'` is `C` with the indices renamed by `e`.
-/

open Matrix

namespace QuantumGroup

namespace CartanDatum

variable {I J : Type*} (C : CartanDatum I) (C' : CartanDatum J) (e : J ≃ I)

/-- The datum `C'` is the datum `C` with the indices renamed by `e`. -/
structure IsRelabelled : Prop where
  /-- The Cartan matrices agree. -/
  cartan : ∀ i j, C'.cartan i j = C.cartan (e i) (e j)
  /-- The symmetrizers agree. -/
  d_eq : ∀ i, C'.d i = C.d (e i)

variable {C C' e}

/-- The datum with renamed indices exists. -/
theorem exists_isRelabelled (C : CartanDatum I) (e : J ≃ I) :
    ∃ C' : CartanDatum J, IsRelabelled C C' e :=
  ⟨{ cartan := Matrix.of fun i j => C.cartan (e i) (e j)
     d := fun i => C.d (e i)
     cartan_diag := fun i => C.cartan_diag (e i)
     cartan_nonpos := fun _ _ hij => C.cartan_nonpos _ _ (e.injective.ne hij)
     d_pos := fun i => C.d_pos (e i)
     symm := fun i j => C.symm (e i) (e j) }, ⟨fun _ _ => rfl, fun _ => rfl⟩⟩

/-- Renaming back. -/
theorem IsRelabelled.symm (h : IsRelabelled C C' e) : IsRelabelled C' C e.symm :=
  ⟨fun i j => by simp [h.cartan], fun i => by simp [h.d_eq]⟩

/-- The reflection of the root lattice at a renamed index. -/
theorem IsRelabelled.rootLatticeReflection_domCongr (h : IsRelabelled C C' e) (i : J)
    (x : J →₀ ℤ) :
    Finsupp.domCongr e (C'.rootLatticeReflection i x) =
      C.rootLatticeReflection (e i) (Finsupp.domCongr e x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single a b =>
    have hs : ∀ (k : J) (c : ℤ),
        Finsupp.domCongr e (Finsupp.single k c) = Finsupp.single (e k) c := fun k c => by
      simp [Finsupp.domCongr_apply]
    simp [rootLatticeReflection, simpleCoroot, hs, h.cartan, -Finsupp.domCongr_apply]

/-- The element of the Weyl group of a renamed word. -/
theorem IsRelabelled.wordProd_domCongr (h : IsRelabelled C C' e) (w : List J) (x : J →₀ ℤ) :
    Finsupp.domCongr e (C'.wordProd w x) = C.wordProd (w.map e) (Finsupp.domCongr e x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    show Finsupp.domCongr e (C'.rootLatticeReflection i (C'.wordProd w x)) =
      C.rootLatticeReflection (e i) (C.wordProd (w.map e) (Finsupp.domCongr e x))
    rw [h.rootLatticeReflection_domCongr, ih]

/-- A word is reduced exactly when the renamed word is. -/
theorem IsRelabelled.isReducedWord_iff (h : IsRelabelled C C' e) (w : List J) :
    C'.IsReducedWord w ↔ C.IsReducedWord (w.map e) := by
  have key : ∀ w' : List J, C'.wordProd w' = C'.wordProd w ↔
      C.wordProd (w'.map e) = C.wordProd (w.map e) := by
    intro w'
    constructor
    · intro hw
      refine AddMonoidHom.ext fun x => ?_
      obtain ⟨x, rfl⟩ := (Finsupp.domCongr (M := ℤ) e).surjective x
      rw [← h.wordProd_domCongr, ← h.wordProd_domCongr, hw]
    · intro hw
      refine AddMonoidHom.ext fun x => (Finsupp.domCongr (M := ℤ) e).injective ?_
      rw [h.wordProd_domCongr, h.wordProd_domCongr, hw]
  refine ⟨fun hw w' hw' => ?_, fun hw w' hw' => ?_⟩
  · have hmap : (w'.map e.symm).map e = w' := by simp [List.map_map]
    have := hw (w'.map e.symm) ((key _).2 (by rw [hmap]; exact hw'))
    simpa using this
  · simpa using hw (w'.map e) ((key w').1 hw')

/-- A word is a longest word exactly when the renamed word is. -/
theorem IsRelabelled.isLongestWord_iff (h : IsRelabelled C C' e) (w : List J) :
    C'.IsLongestWord w ↔ C.IsLongestWord (w.map e) := by
  refine and_congr (h.isReducedWord_iff w) ⟨fun hw w' hw' => ?_, fun hw w' hw' => ?_⟩
  · have hmap : (w'.map e.symm).map e = w' := by simp [List.map_map]
    simpa using hw (w'.map e.symm) ((h.isReducedWord_iff _).2 (by rwa [hmap]))
  · simpa using hw (w'.map e) ((h.isReducedWord_iff w').1 hw')

variable [Fintype I] [Fintype J]

/-- The weight of an element of the root lattice. -/
theorem IsRelabelled.toWeight_comp (h : IsRelabelled C C' e) (β : I → ℤ) :
    C'.toWeight (β ∘ e) = C.toWeight β ∘ e := by
  funext j
  simp only [toWeight, Finset.sum_apply, Pi.smul_apply, simpleRoot, Function.comp_apply, h.cartan]
  exact Equiv.sum_comp e fun i => β i • C.cartan (e j) i

/-- The square length of an element of the root lattice. -/
theorem IsRelabelled.rootNorm_comp (h : IsRelabelled C C' e) (β : I → ℤ) :
    C'.rootNorm (β ∘ e) = C.rootNorm β := by
  simp only [rootNorm, form, h.toWeight_comp, Function.comp_apply, h.d_eq]
  exact Equiv.sum_comp e fun i => β i * (C.d i * C.toWeight β i)

/-- Finite type does not depend on the names. -/
theorem IsRelabelled.isFiniteType (h : IsRelabelled C C' e) (hC : C.IsFiniteType) :
    C'.IsFiniteType := fun β hβ => by
  have hb : (β ∘ e.symm) ∘ e = β := by funext j; simp
  rw [← hb, h.rootNorm_comp]
  exact hC _ fun h0 => hβ (by rw [← hb, h0]; rfl)

/-- Indecomposability does not depend on the names. -/
theorem IsRelabelled.isIndecomposable (h : IsRelabelled C C' e) (hC : C.IsIndecomposable) :
    C'.IsIndecomposable := by
  refine ⟨e.symm.nonempty_congr.1 hC.1, fun S hS hSc => ?_⟩
  have hu := hC.2 (S.map e.toEmbedding) (hS.map) fun i hi j hj => by
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [Equiv.coe_toEmbedding, ← h.cartan]
    exact hSc i hiS j fun hjS => hj (Finset.mem_map_of_mem _ hjS)
  refine Finset.eq_univ_iff_forall.2 fun j => ?_
  obtain ⟨i, hi, he⟩ := Finset.mem_map.1 (hu ▸ Finset.mem_univ (e j))
  exact e.injective he ▸ hi

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
/-- Simplicity does not depend on the names. -/
theorem IsRelabelled.isSimple (h : IsRelabelled C C' e) (hC : C.IsSimple) : C'.IsSimple :=
  ⟨h.isFiniteType hC.1, h.isIndecomposable hC.2.1,
    let ⟨i, hi⟩ := hC.2.2; ⟨e.symm i, by simp [h.d_eq, hi]⟩⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- The Cartan matrix of the renamed datum. -/
theorem IsRelabelled.cartan_eq_submatrix (h : IsRelabelled C C' e) :
    C'.cartan = C.cartan.submatrix e e :=
  Matrix.ext fun i j => h.cartan i j

/-- The determinants agree. -/
theorem IsRelabelled.index_eq (h : IsRelabelled C C' e) : C'.index = C.index := by
  rw [index, index, h.cartan_eq_submatrix, Matrix.det_submatrix_equiv_self]

/-- The numerators of the invariant forms agree. -/
theorem IsRelabelled.scaledWeightForm_comp (h : IsRelabelled C C' e) (x y : I → ℤ) :
    C'.scaledWeightForm (x ∘ e) (y ∘ e) = C.scaledWeightForm x y := by
  have hM : Matrix.diagonal (fun i => (C'.d i : ℤ)) * C'.cartan.adjugate =
      (Matrix.diagonal (fun i => (C.d i : ℤ)) * C.cartan.adjugate).submatrix e e := by
    rw [h.cartan_eq_submatrix, Matrix.adjugate_submatrix_equiv_self]
    ext i j
    simp [Matrix.diagonal_mul, h.d_eq]
  rw [scaledWeightForm, scaledWeightForm, hM]
  rw [Matrix.submatrix_mulVec_equiv]
  simp only [dotProduct, Function.comp_apply]
  rw [Equiv.sum_comp e fun i => x i *
    ((Matrix.diagonal (fun i => (C.d i : ℤ)) * C.cartan.adjugate) *ᵥ ((y ∘ e) ∘ e.symm)) i]
  simp [Function.comp_assoc]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- A simple reflection of a renamed element is a simple reflection. -/
theorem IsRelabelled.isSimpleReflection_comp [Fintype J] (h : IsRelabelled C C' e)
    {β γ : I → ℤ} (hr : C.IsSimpleReflection β γ) : C'.IsSimpleReflection (β ∘ e) (γ ∘ e) := by
  obtain ⟨i, hi, hne⟩ := hr
  refine ⟨e.symm i, ?_, fun j hj => hne _ fun hji => hj (by simp [← hji])⟩
  rw [h.toWeight_comp]
  simpa using hi

omit [DecidableEq I] [DecidableEq J] in
/-- The roots correspond. -/
theorem IsRelabelled.comp_mem_roots (h : IsRelabelled C C' e) {β : I → ℤ} (hβ : β ∈ C.roots) :
    β ∘ e ∈ C'.roots := by
  obtain ⟨α, ⟨i, hi, hne⟩, hr⟩ := hβ
  refine ⟨α ∘ e, ⟨e.symm i, by simpa using hi, fun j hj => hne _ fun hji => hj (by simp [← hji])⟩,
    hr.lift (fun γ : I → ℤ => γ ∘ e) fun _ _ => h.isSimpleReflection_comp⟩

omit [DecidableEq I] [DecidableEq J] in
/-- The set of roots of the renamed datum. -/
theorem IsRelabelled.roots_eq (h : IsRelabelled C C' e) :
    C'.roots = (fun β : I → ℤ => β ∘ e) '' C.roots := by
  ext β
  refine ⟨fun hβ => ⟨β ∘ e.symm, h.symm.comp_mem_roots hβ, by funext j; simp⟩, ?_⟩
  rintro ⟨γ, hγ, rfl⟩
  exact h.comp_mem_roots hγ

omit [DecidableEq I] [DecidableEq J] in
/-- The lacing numbers agree. -/
theorem IsRelabelled.lacingNumber_eq (h : IsRelabelled C C' e) :
    C'.lacingNumber = C.lacingNumber := by
  have hind : C'.IsIndecomposable ↔ C.IsIndecomposable :=
    ⟨h.symm.isIndecomposable, h.isIndecomposable⟩
  have hnorm : C'.rootNorm '' C'.roots = C.rootNorm '' C.roots := by
    rw [h.roots_eq, Set.image_image]
    simp only [h.rootNorm_comp]
  unfold lacingNumber
  rw [hnorm]
  by_cases hC : C.IsIndecomposable
  · rw [if_pos hC, if_pos (hind.2 hC)]
  · rw [if_neg hC, if_neg (mt hind.1 hC)]

omit [DecidableEq I] [DecidableEq J] in
/-- The sums of the positive roots correspond. -/
theorem IsRelabelled.domCongr_twoRho (h : IsRelabelled C C' e) :
    Finsupp.domCongr e C'.twoRho = C.twoRho := by
  have hpos : C'.positiveRoots = (fun β : I → ℤ => β ∘ e) '' C.positiveRoots := by
    ext β
    simp only [positiveRoots, h.roots_eq, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨γ, hγ, rfl⟩, hpos⟩
      exact ⟨γ, ⟨hγ, fun i => by simpa using hpos (e.symm i)⟩, rfl⟩
    · rintro ⟨γ, ⟨hγ, hpos⟩, rfl⟩
      exact ⟨⟨γ, hγ, rfl⟩, fun j => hpos _⟩
  let E : (I → ℤ) ≃+ (J → ℤ) :=
    { Equiv.arrowCongr e.symm (Equiv.refl ℤ) with map_add' := fun _ _ => rfl }
  have hsum : (∑ᶠ β ∈ C'.positiveRoots, β) = E (∑ᶠ β ∈ C.positiveRoots, β) := by
    rw [hpos, finsum_mem_image e.surjective.injective_comp_right.injOn, AddEquiv.map_finsum]
    refine finsum_congr fun β => ?_
    rw [AddEquiv.map_finsum]
    rfl
  ext i
  simp only [twoRho, Finsupp.domCongr_apply, hsum, Finsupp.equivMapDomain_apply,
    Finsupp.coe_equivFunOnFinite_symm]
  exact congrArg (∑ᶠ β ∈ C.positiveRoots, β) (e.apply_symm_apply i)

end CartanDatum

end QuantumGroup
