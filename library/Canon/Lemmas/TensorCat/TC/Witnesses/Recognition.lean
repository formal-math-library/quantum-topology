import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Lemmas.HigherCat.ToComponents
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.PairEquivalence
import Canon.TensorCat.TC.Presentation

/-!
# Maps that preserve the labels of finite tensor categories are equivalences

Let two functors on Segal's category `Γ` be presented as the 3-category of finite tensor categories.
A map between them that carries the labels of the one presentation to those of the other is a weak
homotopy equivalence at every level.  So two symmetric monoidal 3-categories with presentations are
equivalent as soon as a symmetric monoidal functor between them preserves the labels.

## Main definitions and results

* `TensorCat.TCPresentation.PreservesLabels`: maps that carry labels to labels.
* `TensorCat.TCPresentation.IsJoined`: presentations that such maps join.
* `TensorCat.TCPresentation.PreservesLabels.isWeakEquivalence`: these maps are equivalences.
* `TensorCat.isDwyerKanEquivalence_of_labels`: maps of complete spaces with labelled objects.
* `TensorCat.isWeakEquivalence_of_isHomotopyDiscrete`: maps of homotopy discrete spaces.
-/

universe w

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace

namespace TensorCat

/-- A map of homotopy discrete simplicial sets that is bijective on path components is a weak
homotopy equivalence. -/
theorem isWeakEquivalence_of_isHomotopyDiscrete {K L : SSet.{w}} (hK : IsHomotopyDiscrete K)
    (hL : IsHomotopyDiscrete L) {f : K ⟶ L} (hf : Function.Bijective (SSet.mapπ₀ f)) :
    IsWeakEquivalence f := by
  have e : f ≫ discreteHomEquiv.symm (id : SSet.π₀ L → SSet.π₀ L) =
      discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K) ≫ discrete.map (↾(SSet.mapπ₀ f)) := by
    apply discrete_hom_ext
    intro x
    change (discreteHomEquiv.symm id).app (op ⦋0⦌) (f.app _ x) =
      SSet.mapπ₀ f ((discreteHomEquiv.symm id).app (op ⦋0⦌) x)
    rw [discreteHomEquiv_symm_app, discreteHomEquiv_symm_app]
    rfl
  refine IsWeakEquivalence.of_comp_right ((isWeakEquivalence_toComponents_iff_exists L).2 hL) ?_
  rw [e]
  exact ((isWeakEquivalence_toComponents_iff_exists K).2 hK).comp
    ((isWeakEquivalence_discrete_map_iff _).2 hf)

/-- A map of complete (n+1)-fold Segal spaces is a Dwyer–Kan equivalence if labels exhaust the
objects of its source, their images those of its target, and if it is one on the arrows between
labelled objects. -/
theorem isDwyerKanEquivalence_of_labels {n : ℕ} {X Y : NUpleSimplicialSpace.{w} (n + 1)}
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) {f : X ⟶ Y} {ι : Type*}
    {l : ι → X.Obj} {l' : ι → Y.Obj} (e : ∀ i, objMap f (l i) = l' i)
    (h : ∀ x, ∃ i, IsEquivalentObj X (l i) x) (h' : ∀ y, ∃ i, IsEquivalentObj Y (l' i) y)
    (H : ∀ i j, IsDwyerKanEquivalence (homSpaceMapOfEq f (e i) (e j))) :
    IsDwyerKanEquivalence f := by
  obtain rfl : (fun i => objMap f (l i)) = l' := funext e
  refine ⟨fun y => (h' y).imp' l fun _ hi => hi, fun x x' => ?_⟩
  obtain ⟨i, hi⟩ := h x
  obtain ⟨j, hj⟩ := h x'
  exact (isDwyerKanEquivalence_homSpaceMap_iff_of_π₀ isDwyerKanEquivalence_iff_of_levelwise f hX.1
    hY.1 ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 hi)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 hj)).1 (H i j)

namespace TCPresentation

variable {k : Type w} [Field k] [PerfectField k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- Let `P` and `P'` be presentations of `A` and `A'` as the 3-category of finite tensor categories.
A map `φ` from `A` to `A'` *preserves the labels* if it carries the objects, the 1-morphisms and the
2-morphisms that `P` labels to those with the same labels in `P'`, and the 3-morphisms up to
paths. -/
structure PreservesLabels (P : TCPresentation k A) (P' : TCPresentation k A') (φ : A ⟶ A') :
    Prop where
  obj (C) : objMap (φ.app (1 : ℕ)) (P.obj C) = P'.obj C
  one {C D} (M : FinBimodCat k C D) :
    objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (obj C) (obj D)) (P.one M) = P'.one M
  two {C D} {M N : FinBimodCat k C D} (f : M ⟶ N) :
    objMap (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (obj C) (obj D)) (one M) (one N))
      (P.two f) = P'.two f
  three {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N} (η : f ⟶ g) :
    IsEquivalentObj ((twoHom (A'.obj (1 : ℕ)) (P'.one M) (P'.one N)).homSpace (P'.two f) (P'.two g))
      (objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (obj C) (obj D))
        (one M) (one N)) (two f) (two g)) (P.three η)) (P'.three η)

/-- Presentations `P` of `A` and `P'` of `A'` are *joined by maps that preserve the labels* if a
third functor with a presentation maps to `A` and to `A'` and both maps preserve the labels. -/
def IsJoined (P : TCPresentation k A) (P' : TCPresentation k A') : Prop :=
  ∃ (E : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) (Q : TCPresentation k E) (a : E ⟶ A) (b : E ⟶ A'),
    Q.PreservesLabels P a ∧ Q.PreservesLabels P' b

/-- A map that preserves the labels is a Dwyer–Kan equivalence of the underlying 3-fold Segal
spaces. -/
theorem PreservesLabels.isDwyerKanEquivalence {P : TCPresentation k A} {P' : TCPresentation k A'}
    {φ : A ⟶ A'} (h : P.PreservesLabels P' φ) : IsDwyerKanEquivalence (φ.app (1 : ℕ)) := by
  have c₁ : ∀ C D, IsCompleteNFoldSegal (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) := fun C D =>
    HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace P.complete _ _
  have c₁' : ∀ C D, IsCompleteNFoldSegal (oneHom (A'.obj (1 : ℕ)) (P'.obj C) (P'.obj D)) :=
    fun C D => HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace P'.complete _ _
  refine isDwyerKanEquivalence_of_labels P.complete P'.complete h.obj P.obj_essSurj P'.obj_essSurj
    fun C D => isDwyerKanEquivalence_of_labels (c₁ C D) (c₁' C D) h.one P.one_essSurj P'.one_essSurj
      fun M N => isDwyerKanEquivalence_of_labels
        (HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace (c₁ C D) _ _)
        (HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace (c₁' C D) _ _) h.two
        P.two_essSurj P'.two_essSurj fun f g => ?_
  refine isWeakEquivalence_of_isHomotopyDiscrete (P.three_discrete f g) (P'.three_discrete f g)
    ⟨fun a b hab => ?_, fun b => ?_⟩
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨η, hη⟩ := P.three_surjective x
    obtain ⟨θ, hθ⟩ := P.three_surjective y
    obtain rfl := P'.three_injective η θ ((h.three η).symm.trans
      (((congrArg (SSet.mapπ₀ _) hη).trans (hab.trans (congrArg (SSet.mapπ₀ _) hθ).symm)).trans
        (h.three θ)))
    exact hη.symm.trans hθ
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨η, hη⟩ := P'.three_surjective y
    exact ⟨SSet.π₀.mk (P.three η), (h.three η).trans hη⟩

/-- **A map that preserves the labels is an equivalence.** A map between two functors on Segal's
category `Γ` that are presented as the 3-category of finite tensor categories is a weak homotopy
equivalence at every level if it carries the labels of the one presentation to those of the
other. -/
theorem PreservesLabels.isWeakEquivalence {P : TCPresentation k A} {P' : TCPresentation k A'}
    {φ : A ⟶ A'} (h : P.PreservesLabels P' φ) (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((φ.app m).app K) := by
  have h₁ := h.isDwyerKanEquivalence.isWeakEquivalence_app_of_isCompleteNFoldSegal P.complete
    P'.complete K
  have := P.complete.2.1 K.unop
  have := P'.complete.2.1 K.unop
  refine IsWeakEquivalence.of_comp_right (P'.monoidal.1.2 m K) ?_
  have e : (φ.app m).app K ≫
      Pi.lift (fun β : Fin m => (A'.map (SegalGamma.segalMorphism m β)).app K) =
      Pi.lift (fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K) ≫
        Limits.Pi.map fun _ : Fin m => (φ.app (1 : ℕ)).app K := by
    refine Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π, Pi.lift_π_assoc,
      ← NatTrans.comp_app, ← φ.naturality, NatTrans.comp_app]
  exact e ▸ (P.monoidal.1.2 m K).comp (isWeakEquivalence_pi_map fun _ => h₁)

end TCPresentation

end TensorCat
