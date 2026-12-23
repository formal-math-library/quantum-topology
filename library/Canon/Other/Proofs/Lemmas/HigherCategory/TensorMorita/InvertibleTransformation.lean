import Canon.Other.Proofs.HigherCategory.TensorMorita.External
import Canon.Other.Proofs.HigherCategory.TensorMorita.Horizontal
import Canon.Other.Proofs.HigherCategory.TensorMorita.Vect
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeTensorLift

/-!
# Invertible transformations of bimodule functors

A bimodule transformation is invertible when all its components are. Composites of invertible
transformations along a bimodule category or an object and their Deligne products are invertible.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v v₂ v₃ u u₁ u₂ u₃ v₁

attribute [local instance] BimoduleCategory.regular

section

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]

/-- A balanced transformation is invertible when all its components are. -/
theorem BalancedFunctor.isIso_of_app {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    {F G : BalancedFunctor k C M N L} (η : F ⟶ G)
    [∀ m n, IsIso ((η.toNatTrans.app m).app n)] : IsIso η := by
  have : ∀ m, IsIso (η.toNatTrans.app m) := fun m => NatIso.isIso_of_isIso_app _
  have : IsIso η.toNatTrans := NatIso.isIso_of_isIso_app _
  let θ : G ⟶ F :=
    { toNatTrans := inv η.toNatTrans
      comm := fun m c n => by
        rw [← cancel_epi ((η.toNatTrans.app (m ⊙ᵣ c)).app n), ← Category.assoc,
          ← η.comm]
        simp }
  exact ⟨θ, BalancedFunctor.hom_ext (IsIso.hom_inv_id η.toNatTrans),
    BalancedFunctor.hom_ext (IsIso.inv_hom_id η.toNatTrans)⟩

/-- Transformations of right exact linear functors out of a relative tensor product are
invertible as soon as they are so on all products. -/
theorem BalancedFunctor.IsRelativeTensor.isIso_of_app {P L : Type u} [Category.{v} P] [Abelian P]
    [Linear k P] [Category.{v} L] [Abelian L] [Linear k L] {B : BalancedFunctor k C M N P}
    (hB : B.IsRelativeTensor) {G G' : P ⥤ L} (hG : IsRightExactLinear k G)
    (hG' : IsRightExactLinear k G') (ζ : G ⟶ G')
    (h : ∀ m n, IsIso (ζ.app ((B.toFunctor.obj m).obj n))) : IsIso ζ := by
  have := hB.postcomp_isEquivalence L
  let φ : (⟨G, hG⟩ : RightExactLinearFunctor k P L) ⟶ ⟨G', hG'⟩ := ObjectProperty.homMk ζ
  have : ∀ m n, IsIso ((((B.postcomp L).map φ).toNatTrans.app m).app n) := h
  have : IsIso ((B.postcomp L).map φ) := BalancedFunctor.isIso_of_app _
  have : IsIso φ := isIso_of_reflects_iso φ (B.postcomp L)
  exact inferInstanceAs (IsIso ((ObjectProperty.ι _).map φ))

end

/-- Transformations of right exact linear functors out of a Deligne product are invertible as
soon as they are so on all products. -/
theorem IsDeligneProduct.isIso_of_app {k : Type w} [Field k]
    {C : Type (w + 1)} [Category.{w} C] [Abelian C] [Linear k C]
    {D : Type (w + 1)} [Category.{w} D] [Abelian D] [Linear k D]
    {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P] {B : C ⥤ D ⥤ P}
    (hB : IsDeligneProduct k B) {A : Type (w + 1)} [Category.{w} A] [Abelian A] [Linear k A]
    {G G' : P ⥤ A} (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G') (ζ : G ⟶ G')
    (h : ∀ c d, IsIso (ζ.app ((B.obj c).obj d))) : IsIso ζ := by
  let Φ := fun {X Y : P ⥤ A} (η : X ⟶ Y) =>
    Functor.whiskerLeft B ((Functor.whiskeringRight D P A).map η)
  have : ∀ c d, IsIso (((Φ ζ).app c).app d) := h
  have : ∀ c, IsIso ((Φ ζ).app c) := fun c => NatIso.isIso_of_isIso_app _
  have : IsIso (Φ ζ) := NatIso.isIso_of_isIso_app _
  obtain ⟨θ, hθ : Φ θ = inv (Φ ζ)⟩ := (hB.map_bijective A G' G hG' hG).2 (inv (Φ ζ))
  refine ⟨θ, (hB.map_bijective A G G hG hG).1 ?_, (hB.map_bijective A G' G' hG' hG').1 ?_⟩
  · calc Φ (ζ ≫ θ) = Φ ζ ≫ Φ θ := by simp [Φ]
      _ = Φ (𝟙 G) := by rw [hθ, IsIso.hom_inv_id]; rfl
  · calc Φ (θ ≫ ζ) = Φ θ ≫ Φ ζ := by simp [Φ]
      _ = Φ (𝟙 G') := by rw [hθ, IsIso.inv_hom_id]; rfl

variable {k : Type w} [Field k] {C D : FiniteTensorCat.{w, w, w + 1} k}
  {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
  {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}

/-- A bimodule transformation is invertible when all its components are. -/
theorem BimoduleTransformation.isIso_of_app (η : F ⟶ G)
    (h : ∀ m, IsIso (η.toNatTrans.app m)) : IsIso η := by
  have : IsIso η.toNatTrans := NatIso.isIso_of_isIso_app _
  let θ : G ⟶ F :=
    { toNatTrans := inv η.toNatTrans
      left_comm := fun c m => by
        rw [← cancel_epi (c ⊴ₗ η.toNatTrans.app m), ← Category.assoc, ← η.left_comm]
        simp
      right_comm := fun m d => by
        rw [← cancel_epi (η.toNatTrans.app m ⊵ᵣ d), ← Category.assoc, ← η.right_comm]
        simp }
  exact ⟨θ, BimoduleTransformation.ext (IsIso.hom_inv_id η.toNatTrans),
    BimoduleTransformation.ext (IsIso.inv_hom_id η.toNatTrans)⟩

/-- The components of an invertible bimodule transformation are invertible. -/
theorem BimoduleTransformation.isIso_app (η : F ⟶ G) [IsIso η] (m : M.carrier) :
    IsIso (η.toNatTrans.app m) :=
  ⟨(inv η).toNatTrans.app m,
    congrArg (fun x : F ⟶ F => x.toNatTrans.app m) (IsIso.hom_inv_id η),
    congrArg (fun x : G ⟶ G => x.toNatTrans.app m) (IsIso.inv_hom_id η)⟩

/-- The zero transformation from a bimodule functor to another. -/
def BimoduleTransformation.zero (F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    F ⟶ G where
  toNatTrans := 0
  left_comm c m := by
    obtain ⟨h₁, h₂, h₃⟩ := M.bimodule.left_actionLeft c
    obtain ⟨g₁, g₂, g₃⟩ := N.bimodule.left_actionLeft c
    have e : c ⊴ₗ (0 : F.toFunctor.obj m ⟶ G.toFunctor.obj m) = 0 :=
      (MonoidalLeftAction.actionLeft N.carrier c).map_zero _ _
    simp [e]
  right_comm m d := by
    obtain ⟨g₁, g₂, g₃⟩ := N.bimodule.right_actionRight d
    have e : (0 : F.toFunctor.obj m ⟶ G.toFunctor.obj m) ⊵ᵣ d = 0 :=
      (MonoidalRightAction.actionRight N.carrier d).map_zero _ _
    simp [e]

/-- The composite of two invertible transformations along a bimodule category is invertible. -/
theorem BimoduleTransformation.isIso_of_isComposite
    {P : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F' : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {G₀ G₁ : BimoduleFunctor k C.carrier D.carrier N.carrier P.carrier}
    {η : F ⟶ F'} {θ : G₀ ⟶ G₁} (ζ : F.comp G₀ ⟶ F'.comp G₁) (hη : IsIso η) (hθ : IsIso θ)
    (h : ∀ m, ζ.toNatTrans.app m =
      G₀.toFunctor.map (η.toNatTrans.app m) ≫ θ.toNatTrans.app (F'.toFunctor.obj m)) : IsIso ζ :=
  BimoduleTransformation.isIso_of_app ζ fun m => by
    rw [h m]
    exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _
      (BimoduleTransformation.isIso_app η m)) (BimoduleTransformation.isIso_app θ _)

/-- The horizontal composite of two invertible transformations along a relative tensor product is
invertible. -/
theorem BimoduleFunctor.HorizontalComposite.isIso_of_isHorizontalTransformation
    {E : FiniteTensorCat.{w, w, w + 1} k}
    {N₀ N₁ : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
    {P P' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
    {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N₀.carrier P.carrier}
    {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier N.carrier N₁.carrier P'.carrier}
    {G₀ G₁ : BimoduleFunctor k D.carrier E.carrier N₀.carrier N₁.carrier}
    {H K : BimoduleFunctor k C.carrier E.carrier P.carrier P'.carrier}
    {η : F ⟶ G} {θ : G₀ ⟶ G₁} {ζ : H ⟶ K} (h : HorizontalComposite B B' F G₀ H)
    (h' : HorizontalComposite B B' G G₁ K) (hB : B.toBalancedFunctor.IsRelativeTensor)
    (hη : IsIso η) (hθ : IsIso θ) (hζ : h.IsHorizontalTransformation h' η θ ζ) : IsIso ζ := by
  have : IsIso ζ.toNatTrans := hB.isIso_of_app H.rightExactLinear K.rightExactLinear _
    fun m n => by
      have := BimoduleTransformation.isIso_app η m
      have := BimoduleTransformation.isIso_app θ n
      have : IsIso (ζ.toNatTrans.app ((B.toFunctor.obj m).obj n) ≫ (h'.iso m n).hom) := by
        rw [hζ m n]; infer_instance
      exact IsIso.of_isIso_comp_right _ (h'.iso m n).hom
  exact BimoduleTransformation.isIso_of_app ζ fun p => inferInstance

/-- The Deligne product of two invertible transformations is invertible. -/
theorem BimoduleFunctor.ExternalProduct.isIso_of_isExternalTransformation
    {C' D' P Q : FiniteTensorCat.{w, w, w + 1} k}
    {eC : FiniteTensorCat.ExternalProduct C C' P} {eD : FiniteTensorCat.ExternalProduct D D' Q}
    {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
    {R S : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier}
    {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
    {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
    {F' G' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
    {H K : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier}
    {η : F ⟶ G} {η' : F' ⟶ G'} {ζ : H ⟶ K}
    (h : BimoduleFunctor.ExternalProduct eM eN F F' H)
    (h' : BimoduleFunctor.ExternalProduct eM eN G G' K)
    (hη : IsIso η) (hη' : IsIso η') (hζ : h.IsExternalTransformation h' η η' ζ) : IsIso ζ := by
  have : IsIso ζ.toNatTrans :=
    eM.isDeligneProduct.isIso_of_app H.rightExactLinear K.rightExactLinear _ fun a b => by
      have := BimoduleTransformation.isIso_app η a
      have := BimoduleTransformation.isIso_app η' b
      have : IsIso (ζ.toNatTrans.app (eM.box.obj (a, b)) ≫ h'.iso.hom.app (a, b)) := by
        rw [hζ (a, b)]
        exact IsIso.comp_isIso' inferInstance
          (@Functor.map_isIso _ _ _ _ _ _ _ _ ((isIso_prod_iff _ _).2 ⟨‹_›, ‹_›⟩))
      exact IsIso.of_isIso_comp_right (ζ.toNatTrans.app (eM.box.obj (a, b)))
        (h'.iso.hom.app (a, b))
  exact BimoduleTransformation.isIso_of_app ζ fun r => inferInstance

/-- The zero transformation of the identity of vector spaces is not invertible. -/
theorem BimoduleTransformation.not_isIso_zero_id_vect :
    ¬ IsIso (BimoduleTransformation.zero
      (BimoduleFunctor.id k (FiniteTensorCat.vect k).carrier (FiniteTensorCat.vect k).carrier
        (FiniteTensorCat.regularBimodule k (FiniteTensorCat.vect k)).carrier :
          BimoduleFunctor k _ _ (FiniteTensorCat.regularBimodule k (FiniteTensorCat.vect k)).carrier
            (FiniteTensorCat.regularBimodule k (FiniteTensorCat.vect k)).carrier)
      (BimoduleFunctor.id k (FiniteTensorCat.vect k).carrier (FiniteTensorCat.vect k).carrier
        (FiniteTensorCat.regularBimodule k (FiniteTensorCat.vect k)).carrier)) := fun h => by
  have h₀ := @BimoduleTransformation.isIso_app _ _ _ _ _ _ _ _ _ h
    (FGModuleCat.of k k : (FiniteTensorCat.vect k).carrier)
  have hz : IsZero (FGModuleCat.of k k) :=
    ((isIsoZero_iff_source_target_isZero _ _).1 h₀).1
  exact not_subsingleton k (ModuleCat.subsingleton_of_isZero
    ((forget₂ (FGModuleCat k) (ModuleCat k)).map_isZero hz))

end Canon
