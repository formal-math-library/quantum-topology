import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DeloopingTower.LastDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MultiPower

/-!
# Products with a simplicial set in the first index

A diagram over the later indices times a simplicial set in the first index. Maps out of the
product with a standard simplex are maps into the level of that degree in the first direction. If
restriction along the products of a map of simplicial sets with simplices is a trivial fibration
in the first direction, maps extend along its pushout-products with monomorphisms.

## Main results

* `Canon.MultiSimplicialSpace.exists_extension_firstTensor`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra

namespace Canon

namespace MultiSimplex

/-- Forget the first index. -/
def omitFirst (n : ℕ) : MultiSimplex (n + 1) ⥤ MultiSimplex n :=
  Functor.pi' fun i ↦ Pi.eval (fun _ : Fin (n + 1) ↦ SimplexCategory) i.succ

/-- The multi-index with the first index replaced by the target of a map out of it. -/
def spreadFirst {n : ℕ} {j : MultiSimplex (n + 1)} {a : SimplexCategory} (f : j 0 ⟶ a) :
    j ⟶ (cons n).obj (a, (omitFirst n).obj j) :=
  Fin.cases (motive := fun i ↦ j i ⟶ (cons n).obj (a, (omitFirst n).obj j) i) f fun _ ↦ 𝟙 _

/-- These maps are natural in the multi-index. -/
lemma comp_spreadFirst {n : ℕ} {j j' : MultiSimplex (n + 1)} {a : SimplexCategory} (α : j' ⟶ j)
    (f : j 0 ⟶ a) :
    α ≫ spreadFirst f =
      spreadFirst (α 0 ≫ f) ≫ (cons n).map (Prod.mkHom (𝟙 a) ((omitFirst n).map α)) := by
  funext i
  cases i using Fin.cases with
  | zero => exact (Category.comp_id (α 0 ≫ f)).symm
  | succ i => exact (Category.comp_id (α i.succ)).trans (Category.id_comp (α i.succ)).symm

/-- These maps are natural in the target. -/
lemma spreadFirst_comp {n : ℕ} {j : MultiSimplex (n + 1)} {a b : SimplexCategory} (f : j 0 ⟶ a)
    (θ : a ⟶ b) :
    spreadFirst f ≫ (cons n).map (Prod.mkHom θ (𝟙 ((omitFirst n).obj j))) =
      spreadFirst (f ≫ θ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact Category.comp_id (𝟙 (j i.succ))

end MultiSimplex

namespace MultiSimplicialSpace

variable {n : ℕ} {A B : MultiSimplicialSpace.{0} n} {K L : SSet.{0}}
  {X : MultiSimplicialSpace.{0} (n + 1)} {a b : SimplexCategory}

/-- A diagram over the later indices times a simplicial set in the first index. -/
noncomputable abbrev firstTensor (B : MultiSimplicialSpace.{0} n) (K : SSet.{0}) :
    MultiSimplicialSpace.{0} (n + 1) :=
  ((MultiSimplex.omitFirst n).op ⋙ B) ⊗
    ((Pi.eval (fun _ : Fin (n + 1) ↦ SimplexCategory) 0).op ⋙ discreteSpace K)

/-- The product of a map of diagrams and a map of simplicial sets in the first index. -/
noncomputable abbrev firstTensorMap (f : A ⟶ B) (c : K ⟶ L) : firstTensor A K ⟶ firstTensor B L :=
  Functor.whiskerLeft (MultiSimplex.omitFirst n).op f ⊗ₘ
    Functor.whiskerLeft (Pi.eval (fun _ : Fin (n + 1) ↦ SimplexCategory) 0).op (discreteSpaceMap c)

/-- Products of monomorphisms are monomorphisms. -/
theorem mono_firstTensorMap (f : A ⟶ B) [Mono f] (c : K ⟶ L) [Mono c] :
    Mono (firstTensorMap f c) :=
  have : ∀ j, Mono ((firstTensorMap f c).app j) := fun j ↦
    have : ∀ l, Mono (((firstTensorMap f c).app j).app l) := fun l ↦
      (mono_iff_injective _).2 fun x y h ↦ Prod.ext
        ((mono_iff_injective ((f.app _).app l)).1 inferInstance (Prod.ext_iff.1 h).1)
        ((mono_iff_injective (c.app _)).1 inferInstance (Prod.ext_iff.1 h).2)
    NatTrans.mono_of_mono_app _
  NatTrans.mono_of_mono_app _

/-- A map into the level `a` as a map out of the product with `Δ[a]`. -/
noncomputable def spreadHom (u : B ⟶ X.slice.obj (op a)) :
    firstTensor B (SSet.stdSimplex.obj a) ⟶ X where
  app j :=
    { app := fun l ↦ ↾fun p ↦
        (X.map (MultiSimplex.spreadFirst (SSet.stdSimplex.objEquiv p.2)).op).app l
          ((u.app (op ((MultiSimplex.omitFirst n).obj j.unop))).app l p.1)
      naturality := fun l l' g ↦ by
        ext p
        exact (congrArg _ (NatTrans.naturality_apply
          (u.app (op ((MultiSimplex.omitFirst n).obj j.unop))) g p.1)).trans
            (NatTrans.naturality_apply
              (X.map (MultiSimplex.spreadFirst (SSet.stdSimplex.objEquiv p.2)).op) g _) }
  naturality j j' α := by
    refine SSet.hom_ext fun l ↦ ?_
    ext p
    let f := SSet.stdSimplex.objEquiv p.2
    refine (congrArg ((X.map (MultiSimplex.spreadFirst (α.unop 0 ≫ f)).op).app l)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (u.naturality ((MultiSimplex.omitFirst n).map α.unop).op) l) p.1)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) l) _).symm.trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) l) _)
    exact congrArg (fun q ↦ (X.map (Quiver.Hom.op q)).app l ((u.app _).app l p.1))
      (MultiSimplex.comp_spreadFirst α.unop f).symm

/-- A map out of the product with `Δ[a]`, read at the index `a`. -/
noncomputable def readHom (φ : firstTensor B (SSet.stdSimplex.obj a) ⟶ X) :
    B ⟶ X.slice.obj (op a) where
  app k :=
    { app := fun l ↦ ↾fun z ↦ (φ.app (op ((MultiSimplex.cons n).obj (a, k.unop)))).app l
        (z, SSet.stdSimplex.objEquiv.symm (𝟙 a))
      naturality := fun l l' g ↦ by
        ext z
        exact NatTrans.naturality_apply (φ.app (op ((MultiSimplex.cons n).obj (a, k.unop)))) g
          ((z, SSet.stdSimplex.objEquiv.symm (𝟙 a)) : (_ × _)) }
  naturality k k' g := by
    refine SSet.hom_ext fun l ↦ ?_
    ext z
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality
      ((MultiSimplex.cons n).map (Prod.mkHom (𝟙 a) g.unop)).op) l)
        ((z, SSet.stdSimplex.objEquiv.symm (𝟙 a)) : (_ × _)))
    exact congrArg ((φ.app _).app l) (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective
      (Category.id_comp (𝟙 a)).symm))

/-- Reading a spread map gives it back. -/
theorem readHom_spreadHom (u : B ⟶ X.slice.obj (op a)) : readHom (spreadHom u) = u := by
  refine NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦ ?_)
  ext z
  refine Eq.trans (congrArg (fun q ↦ (X.map (Quiver.Hom.op q)).app l ((u.app k).app l z)) ?_)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) l) _)
  funext i
  cases i using Fin.cases <;> rfl

/-- Reading respects maps of diagrams. -/
theorem readHom_firstTensorMap_left (i : A ⟶ B) (φ : firstTensor B (SSet.stdSimplex.obj a) ⟶ X) :
    readHom (firstTensorMap i (𝟙 _) ≫ φ) = i ≫ readHom φ :=
  rfl

/-- Reading respects maps of simplices. -/
theorem readHom_firstTensorMap_right (θ : b ⟶ a)
    (φ : firstTensor B (SSet.stdSimplex.obj a) ⟶ X) :
    readHom (firstTensorMap (𝟙 B) (SSet.stdSimplex.map θ) ≫ φ) =
      readHom φ ≫ X.slice.map θ.op := by
  refine NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦ ?_)
  ext z
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality
    ((MultiSimplex.cons n).map (Prod.mkHom θ (𝟙 k.unop))).op) l)
      ((z, SSet.stdSimplex.objEquiv.symm (𝟙 a)) : (_ × _)))
  refine congrArg ((φ.app _).app l) (Prod.ext ?_ (SSet.stdSimplex.objEquiv.injective ?_))
  · change z = (B.map (𝟙 k)).app l z
    rw [B.map_id]
    rfl
  · exact (Category.id_comp θ).trans (Category.comp_id θ).symm

/-- Spreading respects maps of simplices. -/
theorem firstTensorMap_right_spreadHom (θ : b ⟶ a) (u : B ⟶ X.slice.obj (op a)) :
    firstTensorMap (𝟙 B) (SSet.stdSimplex.map θ) ≫ spreadHom u =
      spreadHom (u ≫ X.slice.map θ.op) := by
  refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ?_)
  ext p
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) l) _)
  exact congrArg (fun q ↦ (X.map (Quiver.Hom.op q)).app l ((u.app _).app l p.1))
    (MultiSimplex.spreadFirst_comp (SSet.stdSimplex.objEquiv p.2) θ).symm

/-- If restriction along the products of `c` with simplices is a trivial fibration in the first
direction, so is restriction along the product of a diagram with `c`. -/
theorem rlp_precomp_firstTensorMap (hX : IsInjectivelyFibrant X) (c : K ⟶ L) [Mono c]
    (h : ∀ l, (X.direction 0 l).restrictionEquivalences (SSet.stdSimplex.{0}.obj (l 0) ◁ c))
    (B : MultiSimplicialSpace.{0} n) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (mapSpace.precomp (firstTensorMap (𝟙 B) c) X) := by
  let k₀ : MultiSimplex (n + 1) := fun _ ↦ ⦋0⦌
  let W := (MultiSimplex.omitFirst n).op ⋙ B
  have h' : ∀ V, IsWeakEquivalence
      (mapSpace.precomp ((alongDirection 0 k₀).map (discreteSpaceMap c) ▷ V) X) :=
    mapSpace.isWeakEquivalence_precomp_whiskerRight hX fun ⟨l⟩ ↦
      (isWeakEquivalence_precomp_alongCorep_iff 0 hX c l).2 (h l)
  let e : ∀ T : SSet.{0}, firstTensor B T ≅ (alongDirection 0 k₀).obj (discreteSpace T) ⊗ W :=
    fun T ↦
      haveI := isIso_alongZeroProj (0 : Fin (n + 1)) (discreteSpace T)
      β_ _ _ ≪≫ whiskerRightIso (asIso (alongZeroProj 0 (discreteSpace T))).symm W
  have he : firstTensorMap (𝟙 B) c =
      (e K).hom ≫ ((alongDirection 0 k₀).map (discreteSpaceMap c) ▷ W) ≫ (e L).inv := by
    refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ?_)
    have := isIso_alongZeroProj (0 : Fin (n + 1)) (discreteSpace K)
    simp only [e, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      Iso.symm_hom, Iso.symm_inv, asIso_inv, asIso_hom, Category.assoc, NatTrans.comp_app]
    ext ⟨z, f⟩
    refine Prod.ext rfl (congrArg (c.app _) ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (IsIso.inv_hom_id (alongZeroProj (0 : Fin (n + 1)) (discreteSpace K))) j) l) f).symm
  have := mono_firstTensorMap (𝟙 B) c
  have := mapSpace.fibration_precomp (firstTensorMap (𝟙 B) c) hX
  have := mapSpace.kanComplex (X := firstTensor B K) hX
  refine IsWeakEquivalence.rlp_of_fibration ?_
  rw [he, mapSpace.precomp_comp, mapSpace.precomp_comp]
  exact ((IsWeakEquivalence.of_isIso (mapSpace.isoOfIso (e L) X).hom).comp (h' W)).comp
    (IsWeakEquivalence.of_isIso (mapSpace.isoOfIso (e K) X).inv)

/-- If restriction along the products of `c` with simplices is a trivial fibration in the first
direction, maps extend along the pushout-product of `c` and a monomorphism of diagrams. -/
theorem exists_extension_firstTensor (hX : IsInjectivelyFibrant X) (c : K ⟶ L) [Mono c]
    (h : ∀ l, (X.direction 0 l).restrictionEquivalences (SSet.stdSimplex.{0}.obj (l 0) ◁ c))
    (i : A ⟶ B) [Mono i] (φ : firstTensor B K ⟶ X) (u : firstTensor A L ⟶ X)
    (e : firstTensorMap i (𝟙 K) ≫ φ = firstTensorMap (𝟙 A) c ≫ u) :
    ∃ ψ : firstTensor B L ⟶ X,
      firstTensorMap (𝟙 B) c ≫ ψ = φ ∧ firstTensorMap i (𝟙 L) ≫ ψ = u := by
  have w : firstTensorMap i (𝟙 K) ≫ firstTensorMap (𝟙 B) c =
      firstTensorMap (𝟙 A) c ≫ firstTensorMap i (𝟙 L) := rfl
  let κ : pushout (firstTensorMap i (𝟙 K)) (firstTensorMap (𝟙 A) c) ⟶ firstTensor B L :=
    pushout.desc (firstTensorMap (𝟙 B) c) (firstTensorMap i (𝟙 L)) w
  have : Mono κ := by
    have : ∀ j, Mono (κ.app j) := fun j ↦ by
      have : ∀ l, Mono ((κ.app j).app l) := fun l ↦ by
        have hp := ((IsPushout.of_hasPushout (firstTensorMap i (𝟙 K))
          (firstTensorMap (𝟙 A) c)).map
            ((evaluation (MultiSimplex (n + 1))ᵒᵖ SSet.{0}).obj j)).map
              ((evaluation SimplexCategoryᵒᵖ Type).obj l)
        have hi : Function.Injective
            ((i.app (op ((MultiSimplex.omitFirst n).obj j.unop))).app l) :=
          (mono_iff_injective _).1 inferInstance
        have hc : Function.Injective (c.app (op (j.unop 0))) :=
          (mono_iff_injective _).1 inferInstance
        have : Mono (((firstTensorMap (𝟙 B) c).app j).app l) :=
          (mono_iff_injective _).2 fun x y h ↦
            Prod.ext (Prod.ext_iff.1 h).1 (hc (Prod.ext_iff.1 h).2)
        refine Types.mono_of_isPushout_of_isPullback hp
          (r' := ((firstTensorMap (𝟙 B) c).app j).app l)
          (b' := ((firstTensorMap i (𝟙 L)).app j).app l) ?_ ?_ ?_ ?_
        · refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
          · rintro ⟨x, t⟩ ⟨x', t'⟩ ⟨h, h'⟩
            exact Prod.ext (Prod.ext_iff.1 h').1 (Prod.ext_iff.1 h).2
          · rintro ⟨x, t⟩ ⟨x', t'⟩ h
            exact ⟨(x', t), Prod.ext (Prod.ext_iff.1 h).1.symm rfl,
              Prod.ext rfl (Prod.ext_iff.1 h).2⟩
        · change (((pushout.inl _ _) ≫ κ).app j).app l = _
          rw [pushout.inl_desc]
        · change (((pushout.inr _ _) ≫ κ).app j).app l = _
          rw [pushout.inr_desc]
        · rintro ⟨x, t⟩ ⟨x', t'⟩ _ _ h
          exact Prod.ext (hi (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have hd := MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{0}).rlp)
    (mapSpace.isPullback_precomp (IsPushout.of_hasPushout (firstTensorMap i (𝟙 K))
      (firstTensorMap (𝟙 A) c)) X).flip (rlp_precomp_firstTensorMap hX c h A)
  have hB := rlp_precomp_firstTensorMap hX c h B
  rw [← pushout.inl_desc (firstTensorMap (𝟙 B) c) (firstTensorMap i (𝟙 L)) w,
    mapSpace.precomp_comp] at hB
  have := mapSpace.fibration_precomp κ hX
  have := mapSpace.kanComplex (X := pushout (firstTensorMap i (𝟙 K)) (firstTensorMap (𝟙 A) c)) hX
  have hκ : (MorphismProperty.monomorphisms SSet.{0}).rlp (mapSpace.precomp κ X) :=
    ((IsWeakEquivalence.comp_iff_left (.of_rlp hd)).1 (.of_rlp hB)).rlp_of_fibration
  obtain ⟨y, hy⟩ : ∃ y, (mapSpace.precomp κ X).app (op ⦋0⦌) y =
      mapSpace.ofHom (pushout.desc φ u e) :=
    surjective_app_zero_of_rlp hκ _
  obtain ⟨ψ, rfl⟩ := mapSpace.ofHom_surjective y
  rw [mapSpace.precomp_ofHom] at hy
  have hψ : κ ≫ ψ = pushout.desc φ u e := mapSpace.ofHom_injective hy
  refine ⟨ψ, ?_, ?_⟩
  · rw [← pushout.inl_desc φ u e, ← hψ, pushout.inl_desc_assoc]
  · rw [← pushout.inr_desc φ u e, ← hψ, pushout.inr_desc_assoc]

end MultiSimplicialSpace

end Canon
