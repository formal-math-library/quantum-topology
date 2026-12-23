/-
Shifts for two module categories with loops, as balanced functors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftData
import Canon.Lemmas.Links.Proofs.CategoryTheory.CocontinuousLinear
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Bimodule

/-!
# Shifts as balanced functors

A right and a left module category of a braided category, with an automorphism of each object acted
on, are a pair of attachments of discs with loops.  A shift for this pair is a balanced functor that
takes the automorphisms of the one module category to those of the other.

* `Supplements.actionAttachments`: the pair of attachments.
* `Supplements.MatchesLoops`: balanced functors that match the automorphisms.
* `Supplements.balancedOfShift`, `Supplements.shiftOfBalanced`: the comparison.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Canon (IsCocontinuousBilinear)
open FactorizationHomology.Bridge
open Published.Links.CocontinuousLinear (isCocontinuousBilinear_iff)

noncomputable section

namespace Supplements

variable {k : Type w} [Field k] {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) (Λ : ∀ (n : N) (a : A), a ⊙ₗ n ≅ a ⊙ₗ n)
  {T : Type (w + 1)} [Category.{w} T] [Preadditive T] [Linear k T]
  {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]

/-- A balanced functor matches the loops if its balancing takes those of the first module category
to those of the second. -/
def MatchesLoops (F : TensorCat.BalancedFunctor k A M N T) : Prop :=
  ∀ (m : M) (a : A) (n : N), (F.functor.map (Γ m a).hom).app n ≫ (F.balancing m a n).hom =
    (F.balancing m a n).hom ≫ (F.functor.obj m).map (Λ n a).hom

variable {Γ Λ}

theorem MatchesLoops.of_iso {F F' : TensorCat.BalancedFunctor k A M N T} (h : MatchesLoops Γ Λ F)
    (e : F ≅ F') : MatchesLoops Γ Λ F' := fun m a n => by
  let ε := TensorCat.BalancedFunctor.functorIso e
  have hε : (F.balancing m a n).hom ≫ (ε.hom.app m).app (a ⊙ₗ n) =
    (ε.hom.app (m ⊙ᵣ a)).app n ≫ (F'.balancing m a n).hom := e.hom.comm m a n
  have h₁ := congr_app (ε.hom.naturality (Γ m a).hom) n
  have h₂ := (ε.hom.app m).naturality (Λ n a).hom
  rw [NatTrans.comp_app, NatTrans.comp_app] at h₁
  rw [← cancel_epi ((ε.hom.app (m ⊙ᵣ a)).app n), ← reassoc_of% h₁, ← hε, reassoc_of% (h m a n), h₂,
    reassoc_of% hε]

theorem MatchesLoops.postcomp {F : TensorCat.BalancedFunctor k A M N T} (h : MatchesLoops Γ Λ F)
    (G : T ⥤ L) (hG : TensorCat.IsRightExactLinear k G) :
    MatchesLoops Γ Λ (F.postcomp G hG) := fun m a n =>
  (G.map_comp _ _).symm.trans ((congrArg (fun t => G.map t) (h m a n)).trans (G.map_comp _ _))

variable [BraidedCategory A]

variable (Γ Λ) in
/-- Discs attached to two module categories, with given loops. -/
@[simps mul one braid out into]
def actionAttachments : AttachmentPair A M N where
  mul := curriedTensor A
  one := 𝟙_ A
  braid := β_
  out := MonoidalRightAction.curriedAction A M
  into := MonoidalLeftAction.curriedAction A N
  assocOut m a b := (αᵣ m a b).symm
  assocIn n a b := (αₗ b a n).symm ≪≫ (MonoidalLeftAction.actionRight A n).mapIso (β_ b a)
  unitOut m := ρᵣ m
  unitIn n := λₗ n
  loopOut := Γ
  loopIn := Λ

variable (Q : MarkedShift (actionAttachments Γ Λ) k T)

/-- The balancing of a shift. -/
def balancingOfShift (m : M) (a : A) (n : N) :
    (Q.functor.obj (m ⊙ᵣ a)).obj n ≅ (Q.functor.obj m).obj (a ⊙ₗ n) :=
  (Q.shift m a n).symm

/-- The balanced functor of a shift. -/
def balancedOfShift : TensorCat.BalancedFunctor k A M N T where
  functor := Q.functor
  isRightExactBilinear := ((isCocontinuousBilinear_iff _).1 Q.bilinear).isRightExactBilinear
  balancing := balancingOfShift Q
  balancing_naturality {m m' a a' n n'} f g h := by
    have h₁ : (Q.functor.map f).app (a ⊙ₗ n) ≫ (balancingOfShift Q m' a n).inv =
      (balancingOfShift Q m a n).inv ≫ (Q.functor.map (f ⊵ᵣ a)).app n := Q.shift_natural_left f a n
    have h₂ : (Q.functor.obj m').map (g ⊵ₗ n) ≫ (balancingOfShift Q m' a' n).inv =
        (balancingOfShift Q m' a n).inv ≫ (Q.functor.map (m' ⊴ᵣ g)).app n :=
      Q.shift_natural_middle m' g n
    have h₃ : (Q.functor.obj m').map (a' ⊴ₗ h) ≫ (balancingOfShift Q m' a' n').inv =
        (balancingOfShift Q m' a' n).inv ≫ (Q.functor.obj (m' ⊙ᵣ a')).map h :=
      Q.shift_natural_right m' a' h
    rw [← Category.assoc, ← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
    simp [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def, h₃, reassoc_of% h₂,
      reassoc_of% h₁]
  pentagon m a b n := by
    have h : (Q.shift m a (b ⊙ₗ n) ≪≫ Q.shift (m ⊙ᵣ a) b n) ≪≫
        (Q.functor.mapIso (αᵣ m a b).symm).app n =
      (Q.functor.obj m).mapIso (αₗ a b n).symm ≪≫ Q.shift m (a ⊗ b) n := by
      refine Iso.ext ((Category.assoc _ _ _).trans ((Q.shift_tensor m a b n).trans
        (congrArg (fun t => (Q.functor.obj m).map t ≫ _) ?_)))
      change ((αₗ a b n).inv ≫ (β_ a b).hom ⊵ₗ n) ≫ (β_ a b).inv ⊵ₗ n = (αₗ a b n).inv
      simp
    exact congrArg Iso.inv h
  triangle m n := (Iso.inv_comp_eq _).2 (Q.shift_unit m n).symm

theorem matchesLoops_balancedOfShift : MatchesLoops Γ Λ (balancedOfShift Q) := fun m a n =>
  have h : (Q.functor.obj m).map (Λ n a).hom ≫ (balancingOfShift Q m a n).symm.hom =
    (balancingOfShift Q m a n).symm.hom ≫ (Q.functor.map (Γ m a).hom).app n := Q.shift_loop m a n
  (CommSq.mk h).vert_inv.w

/-- The shift of a balanced functor that matches the loops. -/
def shiftOfBalanced (F : TensorCat.BalancedFunctor k A M N T)
    (hF : IsCocontinuousBilinear k F.functor) (h : MatchesLoops Γ Λ F) :
    MarkedShift (actionAttachments Γ Λ) k T where
  functor := F.functor
  bilinear := hF
  shift m a n := (F.balancing m a n).symm
  shift_natural_left {m m'} f a n :=
    have h : (F.functor.map (f ⊵ᵣ a)).app n ≫ (F.balancing m' a n).hom =
        (F.balancing m a n).hom ≫ (F.functor.map f).app (a ⊙ₗ n) := by
      simpa using F.balancing_naturality f (𝟙 a) (𝟙 n)
    (CommSq.mk h).vert_inv.w
  shift_natural_middle m a a' g n :=
    have h : (F.functor.map (m ⊴ᵣ g)).app n ≫ (F.balancing m a' n).hom =
        (F.balancing m a n).hom ≫ (F.functor.obj m).map (g ⊵ₗ n) := by
      simpa using F.balancing_naturality (𝟙 m) g (𝟙 n)
    (CommSq.mk h).vert_inv.w
  shift_natural_right m a n n' g :=
    have h : (F.functor.obj (m ⊙ᵣ a)).map g ≫ (F.balancing m a n').hom =
        (F.balancing m a n).hom ≫ (F.functor.obj m).map (a ⊴ₗ g) := by
      simpa using F.balancing_naturality (𝟙 m) (𝟙 a) g
    (CommSq.mk h).vert_inv.w
  shift_tensor m a b n := by
    have e : ((αₗ a b n).inv ≫ (β_ a b).hom ⊵ₗ n) ≫ (β_ a b).inv ⊵ₗ n = (αₗ a b n).inv := by simp
    have h : (F.functor.mapIso (αᵣ m a b)).app n ≪≫ F.balancing (m ⊙ᵣ a) b n ≪≫
        F.balancing m a (b ⊙ₗ n) =
      F.balancing m (a ⊗ b) n ≪≫ (F.functor.obj m).mapIso (αₗ a b n) := Iso.ext (F.pentagon m a b n)
    exact ((Category.assoc _ _ _).symm.trans (congrArg Iso.inv h)).trans
      (congrArg (fun t => (F.functor.obj m).map t ≫ _) e.symm)
  shift_unit m n := (Iso.inv_comp_eq _).2 (F.triangle m n).symm
  shift_loop m a n := (CommSq.mk (h m a n)).vert_inv.w

end Supplements

end
