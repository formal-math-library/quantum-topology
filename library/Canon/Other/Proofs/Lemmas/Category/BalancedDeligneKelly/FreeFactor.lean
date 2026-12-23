import Canon.Other.Proofs.Category.DeligneKellyProduct
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Balanced products with a free factor of rank one

When one factor of a balanced functor is generated freely by an object `e` over the acting
category, a balanced transformation is determined by its components at `e`, and any natural family
of components extends. So the balanced functor is a balanced Deligne–Kelly product as soon as
fixing that object gives an equivalence from the other factor.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v w₁ u₁ u₂ u u'

variable {k : Type w} [CommRing k] {A : Type w₁} [Category.{v} A] [MonoidalCategory A]

section Precomposition

variable {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- Precomposition with a cocontinuous linear functor. -/
def IsCocontinuousLinear.precomp {e : M ⥤ P} (he : IsCocontinuousLinear k e)
    (L : Type u') [Category.{v} L] [Preadditive L] [Linear k L] :
    CocontinuousLinearFunctor k P L ⥤ CocontinuousLinearFunctor k M L :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft M P L).obj e) fun G ↦ by
    obtain ⟨_, _, _⟩ := he
    obtain ⟨_, _, _⟩ := G.property
    exact ⟨inferInstanceAs (e ⋙ G.obj).Additive, inferInstanceAs ((e ⋙ G.obj).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (e ⋙ G.obj))⟩

/-- A quasi-inverse of a cocontinuous linear equivalence is cocontinuous linear. -/
theorem IsCocontinuousLinear.inv {e : M ⥤ P} (he : IsCocontinuousLinear k e) [e.IsEquivalence] :
    IsCocontinuousLinear k e.inv where
  additive := @Equivalence.inverse_additive _ _ _ _ _ _ e.asEquivalence he.additive
  linear := @Equivalence.inverseLinear _ _ _ _ _ _ _ _ _ _ e.asEquivalence he.linear
  preservesColimits := inferInstance

/-- Precomposition with a cocontinuous linear equivalence is an equivalence. -/
theorem IsCocontinuousLinear.isEquivalence_precomp {e : M ⥤ P} (he : IsCocontinuousLinear k e)
    [e.IsEquivalence] (L : Type u') [Category.{v} L] [Preadditive L] [Linear k L] :
    (he.precomp L).IsEquivalence where
  faithful := ⟨fun h ↦ ObjectProperty.hom_ext _
    (((Functor.whiskeringLeft M P L).obj e).map_injective congr(($h).hom))⟩
  full := ⟨fun τ ↦ by
    obtain ⟨η, hη⟩ := ((Functor.whiskeringLeft M P L).obj e).map_surjective τ.hom
    exact ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ hη⟩⟩
  essSurj := ⟨fun H ↦ ⟨(he.inv.precomp L).obj H, ⟨ObjectProperty.isoMk _
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.asEquivalence.unitIso.symm _ ≪≫
      H.obj.leftUnitor)⟩⟩⟩

end Precomposition

namespace BalancedFunctor

variable {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- If `e` generates `N`, two balanced transformations agree when they do at `e`. -/
theorem hom_ext_at_right (e : N) [((MonoidalLeftAction.curriedAction A N).flip.obj e).EssSurj]
    {F G : BalancedFunctor k A M N L} {η θ : F ⟶ G}
    (h : ∀ m, (η.toNatTrans.app m).app e = (θ.toNatTrans.app m).app e) : η = θ := by
  refine hom_ext (NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦ ?_)))
  let φ := (MonoidalLeftAction.curriedAction A N).flip.obj e
  have h' : (η.toNatTrans.app m).app (φ.objPreimage n ⊙ₗ e) =
      (θ.toNatTrans.app m).app (φ.objPreimage n ⊙ₗ e) := by
    rw [← cancel_epi (F.balance m (φ.objPreimage n) e).hom, η.comm, θ.comm, h]
  let u : φ.objPreimage n ⊙ₗ e ≅ n := φ.objObjPreimageIso n
  rw [← cancel_epi ((F.toFunctor.obj m).map u.hom), (η.toNatTrans.app m).naturality u.hom,
    (θ.toNatTrans.app m).naturality u.hom, h']

/-- If `e` generates `N` freely, a natural family of components at `e` extends to a balanced
transformation. -/
theorem exists_transformation_at_right (e : N)
    [((MonoidalLeftAction.curriedAction A N).flip.obj e).IsEquivalence]
    (F G : BalancedFunctor k A M N L) (τ : F.toFunctor.flip.obj e ⟶ G.toFunctor.flip.obj e) :
    ∃ η : F ⟶ G, ∀ m, (η.toNatTrans.app m).app e = τ.app m := by
  let φ := (MonoidalLeftAction.curriedAction A N).flip.obj e
  let u : ∀ n, φ.objPreimage n ⊙ₗ e ≅ n := φ.objObjPreimageIso
  let η₀ : ∀ (m : M) (a : A), (F.toFunctor.obj m).obj (a ⊙ₗ e) ⟶
      (G.toFunctor.obj m).obj (a ⊙ₗ e) := fun m a ↦
    (F.balance m a e).inv ≫ τ.app (m ⊙ᵣ a) ≫ (G.balance m a e).hom
  have hτ : ∀ {m m' : M} (f : m ⟶ m'),
      (F.toFunctor.map f).app e ≫ τ.app m' = τ.app m ≫ (G.toFunctor.map f).app e :=
    fun f ↦ τ.naturality f
  have hnat : ∀ (m : M) {a a' : A} (g : a ⟶ a'),
      (F.toFunctor.obj m).map (g ⊵ₗ e) ≫ η₀ m a' =
        η₀ m a ≫ (G.toFunctor.obj m).map (g ⊵ₗ e) := fun m a a' g ↦ by
    simp only [η₀, Category.assoc, ← G.balance_naturality_middle]
    rw [← cancel_epi (F.balance m a e).hom, ← reassoc_of% (F.balance_naturality_middle m g e),
      Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, reassoc_of% (hτ (m ⊴ᵣ g))]
  have hM : ∀ {m m' : M} (f : m ⟶ m') (a : A),
      (F.toFunctor.map f).app (a ⊙ₗ e) ≫ η₀ m' a =
        η₀ m a ≫ (G.toFunctor.map f).app (a ⊙ₗ e) := fun {m m'} f a ↦ by
    simp only [η₀, Category.assoc, ← G.balance_naturality_left]
    rw [← cancel_epi (F.balance m a e).hom, ← reassoc_of% (F.balance_naturality_left f a e),
      Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, reassoc_of% (hτ (f ⊵ᵣ a))]
  let η₁ : ∀ (m : M) (n : N), (F.toFunctor.obj m).obj n ⟶ (G.toFunctor.obj m).obj n :=
    fun m n ↦ (F.toFunctor.obj m).map (u n).inv ≫ η₀ m _ ≫ (G.toFunctor.obj m).map (u n).hom
  have hN : ∀ (m : M) {a : A} {n : N} (v : a ⊙ₗ e ⟶ n),
      (F.toFunctor.obj m).map v ≫ η₁ m n = η₀ m a ≫ (G.toFunctor.obj m).map v := fun m a n v ↦ by
    obtain ⟨g, hg⟩ := φ.map_surjective (v ≫ (u n).inv)
    have h := hnat m g
    change g ⊵ₗ e = v ≫ (u n).inv at hg
    rw [hg, Functor.map_comp, Category.assoc] at h
    calc _ = ((F.toFunctor.obj m).map v ≫ (F.toFunctor.obj m).map (u n).inv ≫ η₀ m _) ≫
          (G.toFunctor.obj m).map (u n).hom := by simp [η₁]
      _ = _ := by rw [h, Category.assoc, ← Functor.map_comp]; simp
  refine ⟨⟨{ app := fun m ↦ { app := η₁ m, naturality := ?_ }, naturality := ?_ }, ?_⟩,
    fun m ↦ ?_⟩
  · intro n n' f
    rw [← cancel_epi ((F.toFunctor.obj m).map (u n).hom), ← Functor.map_comp_assoc, hN,
      reassoc_of% (hN m (u n).hom), Functor.map_comp]
  · intro m m' f
    ext n
    change (F.toFunctor.map f).app n ≫ η₁ m' n = η₁ m n ≫ (G.toFunctor.map f).app n
    rw [← cancel_epi ((F.toFunctor.obj m).map (u n).hom), NatTrans.naturality_assoc, hN,
      reassoc_of% (hM f (φ.objPreimage n)), reassoc_of% (hN m (u n).hom), NatTrans.naturality]
  · intro m c n
    change (F.balance m c n).hom ≫ η₁ m (c ⊙ₗ n) = η₁ (m ⊙ᵣ c) n ≫ (G.balance m c n).hom
    let a := φ.objPreimage n
    have key : (F.balance m c (a ⊙ₗ e)).hom ≫ (F.toFunctor.obj m).map (αₗ c a e).inv ≫
        η₀ m (c ⊗ a) = η₀ (m ⊙ᵣ c) a ≫ (G.balance m c (a ⊙ₗ e)).hom ≫
          (G.toFunctor.obj m).map (αₗ c a e).inv := by
      rw [← cancel_epi (F.balance (m ⊙ᵣ c) a e).hom,
        ← cancel_epi ((F.toFunctor.map (αᵣ m c a).hom).app e)]
      simp only [η₀, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← reassoc_of% (F.pentagon m c a e), Iso.map_hom_inv_id_assoc, Iso.hom_inv_id_assoc,
        reassoc_of% (hτ (αᵣ m c a).hom), ← reassoc_of% (G.pentagon m c a e),
        Iso.map_hom_inv_id, Category.comp_id]
    have hα : c ⊴ₗ (u n).hom = (αₗ c a e).inv ≫ (αₗ c a e).hom ≫ c ⊴ₗ (u n).hom := by simp
    calc _ = (F.toFunctor.obj (m ⊙ᵣ c)).map (u n).inv ≫ ((F.balance m c (a ⊙ₗ e)).hom ≫
          (F.toFunctor.obj m).map (c ⊴ₗ (u n).hom) ≫ η₁ m (c ⊙ₗ n)) := by
          rw [← reassoc_of% (F.balance_naturality_right m c (u n).hom), ← Functor.map_comp_assoc,
            Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
      _ = (F.toFunctor.obj (m ⊙ᵣ c)).map (u n).inv ≫ η₀ (m ⊙ᵣ c) a ≫
          (G.balance m c (a ⊙ₗ e)).hom ≫ (G.toFunctor.obj m).map (c ⊴ₗ (u n).hom) := by
          rw [hα, Functor.map_comp, Category.assoc, hN, reassoc_of% key, ← Functor.map_comp]
      _ = _ := by
          rw [← G.balance_naturality_right]
          simp [η₁, a]
  · change η₁ m e = _
    have h := hN m (MonoidalLeftAction.actionUnitIso (C := A) e).hom
    rw [← cancel_epi ((F.toFunctor.obj m).map (MonoidalLeftAction.actionUnitIso (C := A) e).hom), h,
      ← cancel_epi (F.balance m (𝟙_ A) e).hom, reassoc_of% (F.triangle m e), hτ]
    simp [η₀, G.triangle]

/-- If `e` generates `M`, two balanced transformations agree when they do at `e`. -/
theorem hom_ext_at_left (e : M) [((MonoidalRightAction.curriedAction A M).flip.obj e).EssSurj]
    {F G : BalancedFunctor k A M N L} {η θ : F ⟶ G}
    (h : ∀ n, (η.toNatTrans.app e).app n = (θ.toNatTrans.app e).app n) : η = θ := by
  refine hom_ext (NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦ ?_)))
  let φ := (MonoidalRightAction.curriedAction A M).flip.obj e
  have h' : (η.toNatTrans.app (e ⊙ᵣ φ.objPreimage m)).app n =
      (θ.toNatTrans.app (e ⊙ᵣ φ.objPreimage m)).app n := by
    rw [← cancel_mono (G.balance e (φ.objPreimage m) n).hom, ← η.comm, ← θ.comm, h]
  let u : e ⊙ᵣ φ.objPreimage m ≅ m := φ.objObjPreimageIso m
  rw [← cancel_epi ((F.toFunctor.map u.hom).app n), ← NatTrans.comp_app, ← NatTrans.comp_app,
    η.toNatTrans.naturality, θ.toNatTrans.naturality, NatTrans.comp_app, NatTrans.comp_app, h']

/-- If `e` generates `M` freely, a natural family of components at `e` extends to a balanced
transformation. -/
theorem exists_transformation_at_left (e : M)
    [((MonoidalRightAction.curriedAction A M).flip.obj e).IsEquivalence]
    (F G : BalancedFunctor k A M N L) (τ : F.toFunctor.obj e ⟶ G.toFunctor.obj e) :
    ∃ η : F ⟶ G, ∀ n, (η.toNatTrans.app e).app n = τ.app n := by
  let φ := (MonoidalRightAction.curriedAction A M).flip.obj e
  let u : ∀ m, e ⊙ᵣ φ.objPreimage m ≅ m := φ.objObjPreimageIso
  let η₀ : ∀ (a : A) (n : N), (F.toFunctor.obj (e ⊙ᵣ a)).obj n ⟶
      (G.toFunctor.obj (e ⊙ᵣ a)).obj n := fun a n ↦
    (F.balance e a n).hom ≫ τ.app (a ⊙ₗ n) ≫ (G.balance e a n).inv
  have hnat : ∀ {a a' : A} (g : a ⟶ a') (n : N),
      (F.toFunctor.map (e ⊴ᵣ g)).app n ≫ η₀ a' n =
        η₀ a n ≫ (G.toFunctor.map (e ⊴ᵣ g)).app n := fun {a a'} g n ↦ by
    simp only [η₀, reassoc_of% (F.balance_naturality_middle e g n), NatTrans.naturality_assoc,
      Category.assoc]
    rw [← cancel_mono (G.balance e a' n).hom]
    simp [G.balance_naturality_middle]
  have hN : ∀ (a : A) {n n' : N} (f : n ⟶ n'),
      (F.toFunctor.obj (e ⊙ᵣ a)).map f ≫ η₀ a n' =
        η₀ a n ≫ (G.toFunctor.obj (e ⊙ᵣ a)).map f := fun a n n' f ↦ by
    simp only [η₀, reassoc_of% (F.balance_naturality_right e a f), NatTrans.naturality_assoc,
      Category.assoc]
    rw [← cancel_mono (G.balance e a n').hom]
    simp [G.balance_naturality_right]
  let η₁ : ∀ (m : M) (n : N), (F.toFunctor.obj m).obj n ⟶ (G.toFunctor.obj m).obj n :=
    fun m n ↦ (F.toFunctor.map (u m).inv).app n ≫ η₀ _ n ≫ (G.toFunctor.map (u m).hom).app n
  have hM : ∀ {a : A} {m : M} (v : e ⊙ᵣ a ⟶ m) (n : N),
      (F.toFunctor.map v).app n ≫ η₁ m n = η₀ a n ≫ (G.toFunctor.map v).app n := fun {a m} v n ↦ by
    obtain ⟨g, hg⟩ := φ.map_surjective (v ≫ (u m).inv)
    have h := hnat g n
    change e ⊴ᵣ g = v ≫ (u m).inv at hg
    rw [hg, Functor.map_comp, NatTrans.comp_app, Category.assoc] at h
    calc _ = ((F.toFunctor.map v).app n ≫ (F.toFunctor.map (u m).inv).app n ≫ η₀ _ n) ≫
          (G.toFunctor.map (u m).hom).app n := by simp [η₁]
      _ = _ := by rw [h, Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp]; simp
  refine ⟨⟨{ app := fun m ↦ { app := η₁ m, naturality := ?_ }, naturality := ?_ }, ?_⟩,
    fun n ↦ ?_⟩
  · intro n n' f
    rw [← cancel_epi ((F.toFunctor.map (u m).hom).app n), ← NatTrans.naturality_assoc, hM,
      reassoc_of% (hN _ f), reassoc_of% (hM (u m).hom n), NatTrans.naturality]
  · intro m m' f
    ext n
    change (F.toFunctor.map f).app n ≫ η₁ m' n = η₁ m n ≫ (G.toFunctor.map f).app n
    rw [← cancel_epi ((F.toFunctor.map (u m).hom).app n), ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, hM, reassoc_of% (hM (u m).hom n), ← NatTrans.comp_app,
      ← Functor.map_comp]
  · intro m c n
    change (F.balance m c n).hom ≫ η₁ m (c ⊙ₗ n) = η₁ (m ⊙ᵣ c) n ≫ (G.balance m c n).hom
    let a := φ.objPreimage m
    have key : (F.balance (e ⊙ᵣ a) c n).hom ≫ η₀ a (c ⊙ₗ n) =
        (F.toFunctor.map (αᵣ e a c).inv).app n ≫ η₀ (a ⊗ c) n ≫
          (G.toFunctor.map (αᵣ e a c).hom).app n ≫ (G.balance (e ⊙ᵣ a) c n).hom := by
      rw [← cancel_epi ((F.toFunctor.map (αᵣ e a c).hom).app n),
        ← cancel_mono (G.balance e a (c ⊙ₗ n)).hom]
      simp only [η₀, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.map_hom_inv_id_app_assoc]
      rw [← reassoc_of% (F.pentagon e a c n), ← G.pentagon, Iso.inv_hom_id_assoc, τ.naturality]
    have hv : (u m).hom ⊵ᵣ c = (αᵣ e a c).inv ≫ (αᵣ e a c).hom ≫ (u m).hom ⊵ᵣ c := by simp
    rw [← cancel_epi ((F.toFunctor.map ((u m).hom ⊵ᵣ c)).app n),
      reassoc_of% (F.balance_naturality_left (u m).hom c n), hM]
    conv_rhs => rw [hv, Functor.map_comp, NatTrans.comp_app, Category.assoc, reassoc_of% (hM _ n)]
    rw [reassoc_of% key]
    simp [← G.balance_naturality_left]
  · change η₁ e n = _
    have h := hM (MonoidalRightAction.actionUnitIso (C := A) e).hom n
    rw [← cancel_epi ((F.toFunctor.map (MonoidalRightAction.actionUnitIso (C := A) e).hom).app n),
        h]
    simp [η₀, ← F.triangle, ← G.triangle]


/-- If `e ∈ N` generates `N` freely and fixing it gives an equivalence `M ⥤ P`, a balanced functor
cocontinuous in each variable into a locally presentable category is a balanced Deligne–Kelly
product. -/
theorem isBalancedDeligneKellyProduct_of_isEquivalence_right [IsLocallyPresentable.{v} P] (e : N)
    [((MonoidalLeftAction.curriedAction A N).flip.obj e).IsEquivalence]
    {B : BalancedFunctor k A M N P} (hB : IsCocontinuousBilinear k B.toFunctor)
    [(B.toFunctor.flip.obj e).IsEquivalence] : B.IsBalancedDeligneKellyProduct where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := hB
  isEquivalence L _ _ _ _ := by
    let ev : CocontinuousBalancedFunctor k A M N L ⥤ CocontinuousLinearFunctor k M L :=
      { obj := fun F ↦ ⟨F.obj.toFunctor.flip.obj e, F.property.cocontinuousLinear_right e⟩
        map := fun η ↦ ObjectProperty.homMk
          { app := fun m ↦ (η.hom.toNatTrans.app m).app e
            naturality := fun _ _ f ↦ NatTrans.congr_app (η.hom.toNatTrans.naturality f) e } }
    have : ev.Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _
      (hom_ext_at_right e fun m ↦ congr(($h).hom.app m))⟩
    have : ev.Full := ⟨fun τ ↦ by
      obtain ⟨η, hη⟩ := exists_transformation_at_right e _ _ τ.hom
      exact ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ (NatTrans.ext (funext hη))⟩⟩
    have := (hB.cocontinuousLinear_right e).isEquivalence_precomp L
    have : (cocontinuousPostcomp hB L ⋙ ev).IsEquivalence :=
      Functor.isEquivalence_of_iso (Iso.refl ((hB.cocontinuousLinear_right e).precomp L))
    have : ev.EssSurj := ⟨fun H ↦
      ⟨(cocontinuousPostcomp hB L).obj ((cocontinuousPostcomp hB L ⋙ ev).objPreimage H),
        ⟨(cocontinuousPostcomp hB L ⋙ ev).objObjPreimageIso H⟩⟩⟩
    have : ev.IsEquivalence := { }
    exact Functor.isEquivalence_of_comp_right (cocontinuousPostcomp hB L) ev

/-- If `e ∈ M` generates `M` freely and fixing it gives an equivalence `N ⥤ P`, a balanced functor
cocontinuous in each variable into a locally presentable category is a balanced Deligne–Kelly
product. -/
theorem isBalancedDeligneKellyProduct_of_isEquivalence_left [IsLocallyPresentable.{v} P] (e : M)
    [((MonoidalRightAction.curriedAction A M).flip.obj e).IsEquivalence]
    {B : BalancedFunctor k A M N P} (hB : IsCocontinuousBilinear k B.toFunctor)
    [(B.toFunctor.obj e).IsEquivalence] : B.IsBalancedDeligneKellyProduct where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := hB
  isEquivalence L _ _ _ _ := by
    let ev : CocontinuousBalancedFunctor k A M N L ⥤ CocontinuousLinearFunctor k N L :=
      { obj := fun F ↦ ⟨F.obj.toFunctor.obj e, F.property.cocontinuousLinear_left e⟩
        map := fun η ↦ ObjectProperty.homMk (η.hom.toNatTrans.app e) }
    have : ev.Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _
      (hom_ext_at_left e fun n ↦ congr(($h).hom.app n))⟩
    have : ev.Full := ⟨fun τ ↦ by
      obtain ⟨η, hη⟩ := exists_transformation_at_left e _ _ τ.hom
      exact ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ (NatTrans.ext (funext hη))⟩⟩
    have := (hB.cocontinuousLinear_left e).isEquivalence_precomp L
    have : (cocontinuousPostcomp hB L ⋙ ev).IsEquivalence :=
      Functor.isEquivalence_of_iso (Iso.refl ((hB.cocontinuousLinear_left e).precomp L))
    have : ev.EssSurj := ⟨fun H ↦
      ⟨(cocontinuousPostcomp hB L).obj ((cocontinuousPostcomp hB L ⋙ ev).objPreimage H),
        ⟨(cocontinuousPostcomp hB L ⋙ ev).objObjPreimageIso H⟩⟩⟩
    have : ev.IsEquivalence := { }
    exact Functor.isEquivalence_of_comp_right (cocontinuousPostcomp hB L) ev

end BalancedFunctor

end Canon
