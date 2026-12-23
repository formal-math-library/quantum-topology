import Canon.Other.Proofs.Category.Fusion.DualCategory
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeFactor
import Canon.Other.Proofs.Lemmas.Category.Action.Adjunction
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.LaxLinearRigid
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPullback

/-!
# Balanced products along an equivalence of module categories

A balanced Deligne–Kelly product precomposed in the first variable with a linear equivalence of
module categories is a balanced Deligne–Kelly product.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear Functor.OplaxRightLinear

namespace Canon

universe w v u₁ u₂ u₃ u₄ u

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {X : Type u₂} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalRightAction A X]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₄} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {L P : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  [Category.{v} P] [Preadditive P] [Linear k P]

namespace BalancedFunctor

/-- A balanced functor precomposed in the first variable with a linear functor. -/
def precompFst (F : BalancedFunctor k A M N L) (j : X ⥤ M) [j.RightLinear A]
    (hj : IsRightExactLinear k j) : BalancedFunctor k A X N L :=
  letI := ModuleFunctor.idLeftLinear A N
  F.pullback j (𝟭 N) hj ⟨inferInstance, inferInstance, inferInstance⟩

/-- Precomposition in the first variable, functorially in balanced functors that are cocontinuous
in each variable. -/
def precompFstFunctor (j : X ⥤ M) [j.RightLinear A] (hj : IsCocontinuousLinear k j) :
    CocontinuousBalancedFunctor k A M N L ⥤ CocontinuousBalancedFunctor k A X N L where
  obj F := ⟨F.obj.precompFst j hj.isRightExactLinear,
    ⟨fun x ↦ F.property.cocontinuousLinear_left (j.obj x),
      fun n ↦ hj.comp (F.property.cocontinuousLinear_right n)⟩⟩
  map {F G} η := ObjectProperty.homMk
    { toNatTrans := Functor.whiskerLeft j (Functor.whiskerRight η.hom.toNatTrans _)
      comm := fun x a n ↦ by
        change ((F.obj.toFunctor.map (δᵣ j x a)).app n ≫ (F.obj.balance (j.obj x) a n).hom ≫
              (F.obj.toFunctor.obj _).map (𝟙 _)) ≫
            (η.hom.toNatTrans.app (j.obj x)).app (a ⊙ₗ n) =
          (η.hom.toNatTrans.app (j.obj (x ⊙ᵣ a))).app n ≫
            (G.obj.toFunctor.map (δᵣ j x a)).app n ≫ (G.obj.balance (j.obj x) a n).hom ≫
              (G.obj.toFunctor.obj _).map (𝟙 _)
        simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc]
        rw [η.hom.comm, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ _) (NatTrans.congr_app (η.hom.toNatTrans.naturality (δᵣ j x a)) n) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Precompositions with two linear functors cancel when the composite is the identity,
linearly. -/
def precompFstFunctorCancel (j : X ⥤ M) [j.RightLinear A] (hj : IsCocontinuousLinear k j)
    (i : M ⥤ X) [i.RightLinear A] (hi : IsCocontinuousLinear k i) (ε : i ⋙ j ≅ 𝟭 M)
    (hε : ∀ m (a : A), ε.hom.app (m ⊙ᵣ a) =
      j.map (δᵣ i m a) ≫ δᵣ j (i.obj m) a ≫ ε.hom.app m ⊵ᵣ a) :
    precompFstFunctor (k := k) (A := A) (N := N) (L := L) j hj ⋙ precompFstFunctor i hi ≅
      𝟭 (CocontinuousBalancedFunctor k A M N L) :=
  NatIso.ofComponents (fun F ↦
    have comm (m : M) (a : A) (n : N) :
        ((F.obj.toFunctor.map (j.map (δᵣ i m a))).app n ≫
            ((F.obj.toFunctor.map (δᵣ j (i.obj m) a)).app n ≫
              (F.obj.balance (j.obj (i.obj m)) a n).hom ≫ (F.obj.toFunctor.obj _).map (𝟙 _)) ≫
              (F.obj.toFunctor.obj _).map (𝟙 _)) ≫
            (F.obj.toFunctor.map (ε.hom.app m)).app (a ⊙ₗ n) =
          (F.obj.toFunctor.map (ε.hom.app (m ⊙ᵣ a))).app n ≫ (F.obj.balance m a n).hom := by
      simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc, hε,
        Functor.map_comp, NatTrans.comp_app]
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        (F.obj.balance_naturality_left (ε.hom.app m) a n).symm)
    have gen {o₁ o₂ o₃ o₄ : L} {e₁ : o₁ ≅ o₂} {e₂ : o₃ ≅ o₄} {c : o₁ ⟶ o₃} {d : o₂ ⟶ o₄}
        (H : c ≫ e₂.hom = e₁.hom ≫ d) : d ≫ e₂.inv = e₁.inv ≫ c := by
      rw [Iso.comp_inv_eq, Category.assoc, H, Iso.inv_hom_id_assoc]
    ObjectProperty.isoMk _
      { hom :=
          { toNatTrans :=
              { app := fun m ↦
                  { app := fun n ↦ (F.obj.toFunctor.map (ε.hom.app m)).app n
                    naturality := fun _ _ g ↦ (F.obj.toFunctor.map (ε.hom.app m)).naturality g }
                naturality := fun m m' f ↦ NatTrans.ext (funext fun n ↦ by
                  change (F.obj.toFunctor.map (j.map (i.map f))).app n ≫
                      (F.obj.toFunctor.map (ε.hom.app m')).app n =
                    (F.obj.toFunctor.map (ε.hom.app m)).app n ≫ (F.obj.toFunctor.map f).app n
                  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp,
                    ← Functor.map_comp]
                  exact congrArg (fun t ↦ (F.obj.toFunctor.map t).app n)
                    (ε.hom.naturality f)) }
            comm := comm }
        inv :=
          { toNatTrans :=
              { app := fun m ↦
                  { app := fun n ↦ (F.obj.toFunctor.map (ε.inv.app m)).app n
                    naturality := fun _ _ g ↦ (F.obj.toFunctor.map (ε.inv.app m)).naturality g }
                naturality := fun m m' f ↦ NatTrans.ext (funext fun n ↦ by
                  change (F.obj.toFunctor.map f).app n ≫
                      (F.obj.toFunctor.map (ε.inv.app m')).app n =
                    (F.obj.toFunctor.map (ε.inv.app m)).app n ≫
                      (F.obj.toFunctor.map (j.map (i.map f))).app n
                  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp,
                    ← Functor.map_comp]
                  exact congrArg (fun t ↦ (F.obj.toFunctor.map t).app n)
                    (ε.inv.naturality f)) }
            comm := fun m a n ↦
              gen (e₁ := (F.obj.toFunctor.mapIso (ε.app (m ⊙ᵣ a))).app n)
                (e₂ := (F.obj.toFunctor.mapIso (ε.app m)).app (a ⊙ₗ n)) (comm m a n) }
        hom_inv_id := by
          ext m n
          change (F.obj.toFunctor.map (ε.hom.app m)).app n ≫
              (F.obj.toFunctor.map (ε.inv.app m)).app n = 𝟙 _
          simp [← NatTrans.comp_app, ← Functor.map_comp]
        inv_hom_id := by
          ext m n
          change (F.obj.toFunctor.map (ε.inv.app m)).app n ≫
              (F.obj.toFunctor.map (ε.hom.app m)).app n = 𝟙 _
          simp [← NatTrans.comp_app, ← Functor.map_comp] })
    fun {F G} η ↦ by
      ext m n
      exact (NatTrans.congr_app (η.hom.toNatTrans.naturality (ε.hom.app m)) n).symm

/-- Precomposition with a linear equivalence is an equivalence of categories of balanced
functors. -/
theorem isEquivalence_precompFstFunctor (j : X ⥤ M) [j.RightLinear A] [j.IsEquivalence]
    (hj : IsCocontinuousLinear k j) :
    (precompFstFunctor (k := k) (A := A) (N := N) (L := L) j hj).IsEquivalence := by
  let e := j.asEquivalence
  let adj : j ⊣ e.inverse := e.toAdjunction
  let i := e.inverse
  let : i.LaxRightLinear A := rightAdjointLaxRightLinear adj
  have hμ (m : M) (a : A) : IsIso (μᵣ i m a) :=
    (e.unitIso.app (i.obj m ⊙ᵣ a) ≪≫ e.inverse.mapIso
      ((Functor.RightLinear.μᵣIso j (i.obj m) a).symm ≪≫
        (MonoidalRightAction.actionRight M a).mapIso (e.counitIso.app m))).isIso_hom
  let : i.RightLinear A :=
    rightLinearOfIso (fun m a ↦ @asIso _ _ _ _ (μᵣ i m a) (hμ m a))
      (fun m _ _ f ↦ μᵣ_naturality_right i m f) (fun f a ↦ μᵣ_naturality_left i f a)
      (μᵣ_associativity i) (μᵣ_unitality i)
  have hε (m : M) (a : A) : e.counitIso.hom.app (m ⊙ᵣ a) =
      j.map (δᵣ i m a) ≫ δᵣ j (i.obj m) a ≫ e.counitIso.hom.app m ⊵ᵣ a := by
    have h := congrArg (j.map (δᵣ i m a) ≫ ·)
      (map_homEquiv_counit adj (δᵣ j (i.obj m) a ≫ adj.counit.app m ⊵ᵣ a))
    refine Eq.trans ?_ h
    change _ = j.map (δᵣ i m a) ≫ j.map (μᵣ i m a) ≫ e.counitIso.hom.app (m ⊙ᵣ a)
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((j.map_comp _ _).symm.trans
      ((congrArg j.map (Functor.RightLinear.δᵣ_comp_μᵣ i m a)).trans (j.map_id _)))).trans
        (Category.id_comp _))).symm
  have hη (x : X) (a : A) : e.unitIso.inv.app (x ⊙ᵣ a) =
      i.map (δᵣ j x a) ≫ δᵣ i (j.obj x) a ≫ e.unitIso.inv.app x ⊵ᵣ a := by
    have hx (y : X) : j.map (e.unitIso.inv.app y) = e.counitIso.hom.app (j.obj y) :=
      (e.counit_app_functor y).symm
    apply j.map_injective
    refine (hx _).trans ((cancel_mono (δᵣ j x a)).1
      ((e.counitIso.hom.naturality (δᵣ j x a)).symm.trans ?_))
    have gen {o₁ o₂ o₃ o₄ : X} {z : M} (f : o₁ ⟶ o₂) (g : o₂ ⟶ o₃) (h : o₃ ⟶ o₄)
        (t : j.obj o₄ ⟶ z) : j.map f ≫ j.map g ≫ j.map h ≫ t = j.map (f ≫ g ≫ h) ≫ t := by
      simp only [Functor.map_comp, Category.assoc]
    have hC : δᵣ j (i.obj (j.obj x)) a ≫ e.counitIso.hom.app (j.obj x) ⊵ᵣ a =
        j.map (e.unitIso.inv.app x ⊵ᵣ a) ≫ δᵣ j x a :=
      ((δᵣ_naturality_left j (e.unitIso.inv.app x) a).trans
        (congrArg (_ ≫ ·) (congrArg (· ⊵ᵣ a) (hx x)))).symm
    exact (congrArg (j.map (i.map (δᵣ j x a)) ≫ ·) ((hε (j.obj x) a).trans
      (congrArg (j.map (δᵣ i (j.obj x) a) ≫ ·) hC))).trans (gen _ _ _ _)
  exact (CategoryTheory.Equivalence.mk (precompFstFunctor j hj) (precompFstFunctor i hj.inv)
    (precompFstFunctorCancel j hj i hj.inv e.counitIso hε).symm
    (precompFstFunctorCancel i hj.inv j hj e.unitIso.symm hη)).isEquivalence_functor

/-- A balanced Deligne–Kelly product precomposed in the first variable with a linear equivalence is
one. -/
theorem IsBalancedDeligneKellyProduct.precompFst {B : BalancedFunctor k A M N P}
    (h : B.IsBalancedDeligneKellyProduct) (j : X ⥤ M) [j.RightLinear A] [j.IsEquivalence]
    (hj : IsCocontinuousLinear k j) :
    (B.precompFst j hj.isRightExactLinear).IsBalancedDeligneKellyProduct where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear :=
    ((precompFstFunctor j hj).obj ⟨B, h.isCocontinuousBilinear⟩).property
  isEquivalence L' _ _ _ _ := by
    have := h.isEquivalence L'
    have := isEquivalence_precompFstFunctor (k := k) (A := A) (N := N) (L := L') j hj
    refine Functor.isEquivalence_of_iso
      (F := cocontinuousPostcomp h.isCocontinuousBilinear L' ⋙ precompFstFunctor j hj)
      (NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk _
        { hom := { toNatTrans := 𝟙 _, comm := ?_ }
          inv := { toNatTrans := 𝟙 _, comm := ?_ }
          hom_inv_id := BalancedFunctor.hom_ext (Category.comp_id _)
          inv_hom_id := BalancedFunctor.hom_ext (Category.comp_id _) }) fun {G G'} f ↦ ?_)
    · intro x a n
      change (_ ≫ _ ≫ (G.obj.map _)) ≫ 𝟙 _ = 𝟙 _ ≫ G.obj.map (_ ≫ _ ≫ _)
      simp only [Category.comp_id, Category.id_comp]
      exact ((congrArg (_ ≫ ·) (G.obj.map_comp _ _).symm).trans (G.obj.map_comp _ _).symm)
    · intro x a n
      change G.obj.map (_ ≫ _ ≫ _) ≫ 𝟙 _ = 𝟙 _ ≫ _ ≫ _ ≫ (G.obj.map _)
      simp only [Category.comp_id, Category.id_comp]
      exact ((congrArg (_ ≫ ·) (G.obj.map_comp _ _).symm).trans (G.obj.map_comp _ _).symm).symm
    · ext x n
      exact (Category.comp_id _).trans (Category.id_comp _).symm

end BalancedFunctor

end Canon
