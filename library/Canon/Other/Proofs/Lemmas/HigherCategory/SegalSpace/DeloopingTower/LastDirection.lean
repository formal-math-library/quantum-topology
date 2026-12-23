import Canon.Other.Proofs.HigherCategory.SegalSpace.InsertOne
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MultiPower
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Products with a simplicial set in the last monoidal index

A diagram over the first `m` monoidal indices and the last `n` indices times a simplicial set in
the index `m + 1`. If that direction is Segal, restriction along the products with an inner
anodyne extension is a trivial fibration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra

namespace Canon

variable {m n : ℕ}

namespace MultiSimplex

/-- Forget the last of the first `m + 1` indices. -/
def omitLast (m n : ℕ) : MultiSimplex (m + 1 + n) ⥤ MultiSimplex (m + n) :=
  Functor.pi' fun j ↦ Pi.eval (fun _ : Fin (m + 1 + n) ↦ SimplexCategory)
    (Fin.addCases (fun i ↦ Fin.castAdd n i.castSucc) (fun i ↦ Fin.natAdd (m + 1) i) j)

/-- The last of the first `m + 1` indices. -/
abbrev lastIndex (m n : ℕ) : MultiSimplex (m + 1 + n) ⥤ SimplexCategory :=
  Pi.eval (fun _ : Fin (m + 1 + n) ↦ SimplexCategory) (Fin.castAdd n (Fin.last m))

/-- The first `m` indices are kept. -/
theorem omitLast_eval_castAdd (i : Fin m) :
    omitLast m n ⋙ Pi.eval _ (Fin.castAdd n i) =
      Pi.eval (fun _ : Fin (m + 1 + n) ↦ SimplexCategory) (Fin.castAdd n i.castSucc) := by
  rw [omitLast, Functor.pi'_eval, Fin.addCases_left]

/-- The last `n` indices are kept. -/
theorem omitLast_eval_natAdd (i : Fin n) :
    omitLast m n ⋙ Pi.eval _ (Fin.natAdd m i) =
      Pi.eval (fun _ : Fin (m + 1 + n) ↦ SimplexCategory) (Fin.natAdd (m + 1) i) := by
  rw [omitLast, Functor.pi'_eval, Fin.addCases_right]

/-- Forgetting the inserted index gives back the multi-simplex. -/
theorem insertOne_comp_omitLast : insertOne m n ⋙ omitLast m n = 𝟭 _ := by
  refine Functor.pi_ext _ _ fun j ↦ ?_
  rw [Functor.assoc, Functor.id_comp]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · rw [omitLast_eval_castAdd, insertOne_eval_castSucc]
  · rw [omitLast_eval_natAdd, insertOne_eval_natAdd]

end MultiSimplex

namespace MultiSimplicialSpace

/-- A diagram times a simplicial set in the last monoidal index. -/
noncomputable abbrev lastTensor (A : MultiSimplicialSpace.{0} (m + n)) (K : SSet.{0}) :
    MultiSimplicialSpace.{0} (m + 1 + n) :=
  ((MultiSimplex.omitLast m n).op ⋙ A) ⊗ ((MultiSimplex.lastIndex m n).op ⋙ discreteSpace K)

/-- The product of a map of diagrams and a map of simplicial sets in the last monoidal index. -/
noncomputable abbrev lastTensorMap {A B : MultiSimplicialSpace.{0} (m + n)} (f : A ⟶ B)
    {K L : SSet.{0}} (c : K ⟶ L) : lastTensor A K ⟶ lastTensor B L :=
  Functor.whiskerLeft (MultiSimplex.omitLast m n).op f ⊗ₘ
    Functor.whiskerLeft (MultiSimplex.lastIndex m n).op (discreteSpaceMap c)

/-- Products of monomorphisms are monomorphisms. -/
theorem mono_lastTensorMap {A B : MultiSimplicialSpace.{0} (m + n)} (f : A ⟶ B) [Mono f]
    {K L : SSet.{0}} (c : K ⟶ L) [Mono c] : Mono (lastTensorMap f c) := by
  have := mono_discreteSpaceMap c
  have h₁ : Mono (Functor.whiskerLeft (MultiSimplex.omitLast m n).op f) :=
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun b ↦
      inferInstanceAs (Mono (f.app ((MultiSimplex.omitLast m n).op.obj b)))
  have h₂ : Mono (Functor.whiskerLeft (MultiSimplex.lastIndex m n).op (discreteSpaceMap c)) :=
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun b ↦
      inferInstanceAs (Mono ((discreteSpaceMap c).app ((MultiSimplex.lastIndex m n).op.obj b)))
  exact ⟨fun u v w ↦ CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono (Functor.whiskerLeft _ f)).1
      (by simpa [lastTensorMap] using w =≫ CartesianMonoidalCategory.fst _ _))
    ((cancel_mono (Functor.whiskerLeft _ (discreteSpaceMap c))).1
      (by simpa [lastTensorMap] using w =≫ CartesianMonoidalCategory.snd _ _))⟩

/-- A simplicial space spread along a direction at vanishing indices is its pullback along that
index. -/
def alongZeroProj (i : Fin n) (S : SimplicialSpace.{0}) :
    (alongDirection i (fun _ ↦ ⦋0⦌)).obj S ⟶
      (Pi.eval (fun _ : Fin n ↦ SimplexCategory) i).op ⋙ S where
  app b := CartesianMonoidalCategory.snd _ _

/-- This comparison is an isomorphism. -/
theorem isIso_alongZeroProj (i : Fin n) (S : SimplicialSpace.{0}) : IsIso (alongZeroProj i S) :=
  isIso_of_bijective _ fun _ _ ↦
    ⟨fun _ _ h ↦ Prod.ext (ULift.ext _ _ (funext fun _ ↦ Subsingleton.elim _ _)) h,
    fun s ↦ ⟨(⟨fun _ ↦ SimplexCategory.const _ _ 0⟩, s), rfl⟩⟩

/-- If the last monoidal direction is Segal, restriction along the product of a diagram with an
inner anodyne extension in that index is a trivial fibration. -/
theorem rlp_precomp_lastTensorMap {X : MultiSimplicialSpace.{0} (m + 1 + n)}
    (hX : IsInjectivelyFibrant X)
    (hS : ∀ k, (X.direction (Fin.castAdd n (Fin.last m)) k).IsSegalSpace)
    (A : MultiSimplicialSpace.{0} (m + n)) {K L : SSet.{0}} (c : K ⟶ L) [Mono c]
    (hc : SSet.innerAnodyneExtensions c) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (mapSpace.precomp (lastTensorMap (𝟙 A) c) X) := by
  let i : Fin (m + 1 + n) := Fin.castAdd n (Fin.last m)
  let k₀ : MultiSimplex (m + 1 + n) := fun _ ↦ ⦋0⦌
  let W := (MultiSimplex.omitLast m n).op ⋙ A
  have h : ∀ V, IsWeakEquivalence
      (mapSpace.precomp ((alongDirection i k₀).map (discreteSpaceMap c) ▷ V) X) :=
    mapSpace.isWeakEquivalence_precomp_whiskerRight hX fun ⟨l⟩ ↦
      (isWeakEquivalence_precomp_alongCorep_iff i hX c l).2
        (SimplicialSpace.restrictionEquivalences_of_innerAnodyne
          (isDiscretelyFibrant_direction hX i l) (hS l) (hc.whiskerLeft _))
  let e : ∀ T : SSet.{0}, lastTensor A T ≅ (alongDirection i k₀).obj (discreteSpace T) ⊗ W :=
    fun T ↦
      haveI := isIso_alongZeroProj i (discreteSpace T)
      β_ _ _ ≪≫ whiskerRightIso (asIso (alongZeroProj i (discreteSpace T))).symm W
  have he : lastTensorMap (𝟙 A) c =
      (e K).hom ≫ ((alongDirection i k₀).map (discreteSpaceMap c) ▷ W) ≫ (e L).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    have := isIso_alongZeroProj i (discreteSpace K)
    have := isIso_alongZeroProj i (discreteSpace L)
    simp only [e, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, asIso_inv, Category.assoc]
    rw [← comp_whiskerRight, BraidedCategory.braiding_naturality_assoc]
    simp only [Functor.whiskerLeft_id', tensorHom_id]
    erw [← comp_whiskerRight]
    congr 2
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    rfl
  have := mono_lastTensorMap (𝟙 A) c
  have := mapSpace.fibration_precomp (lastTensorMap (𝟙 A) c) hX
  have := mapSpace.kanComplex (X := lastTensor A K) hX
  refine IsWeakEquivalence.rlp_of_fibration ?_
  rw [he, mapSpace.precomp_comp, mapSpace.precomp_comp]
  exact ((IsWeakEquivalence.of_isIso (mapSpace.isoOfIso (e L) X).hom).comp (h W)).comp
    (IsWeakEquivalence.of_isIso (mapSpace.isoOfIso (e K) X).inv)

end MultiSimplicialSpace

end Canon
