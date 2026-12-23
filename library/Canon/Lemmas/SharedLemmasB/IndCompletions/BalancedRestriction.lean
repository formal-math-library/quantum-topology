/-
Restriction of cocontinuous balanced functors to compact objects.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.CompactObjects
import Canon.Lemmas.SharedLemmasB.IndCompletions.Bilinear
import Canon.Lemmas.Checks.PrTensor.CompactFunctors
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsIso

/-!
# Balanced functors and compact objects

Let a monoidal category `C` act on `M` from the right and on `N` from the left, all three locally
finitely presentable, with actions that take compact objects to compact objects.

* `natTrans₃_ext`: transformations out of a functor that is cocontinuous in each of three variables
  agree as soon as they agree at the completed objects.
* `IsCompactRightAction`, `IsCompactLeftAction`: an action preserves compact objects.
* `restrictBalanced`: the restriction of cocontinuous balanced functors to compact objects.
* `faithful_restrictBalanced`, `full_restrictBalanced`: it is fully faithful.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat
open HigherFusion.IsInvertibleBraidedCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace SharedLemmasB.IndCompletions

section Three

variable {M₀ : Type (u + 1)} [Category.{u} M₀] {M : Type (u + 1)} [Category.{u} M] {I : M₀ ⥤ M}
variable {C₀ : Type (u + 1)} [Category.{u} C₀] {C : Type (u + 1)} [Category.{u} C] {J : C₀ ⥤ C}
variable {N₀ : Type (u + 1)} [Category.{u} N₀] {N : Type (u + 1)} [Category.{u} N] {K : N₀ ⥤ N}
variable {L : Type (u + 1)} [Category.{u} L]

/-- Transformations out of a functor that is cocontinuous in each of three variables agree as soon
as they agree at the completed objects. -/
theorem natTrans₃_ext [EssentiallySmall.{u} M₀] [EssentiallySmall.{u} C₀] [EssentiallySmall.{u} N₀]
    (hI : IsIndCompletion I) (hJ : IsIndCompletion J) (hK : IsIndCompletion K) {S T : M ⥤ C ⥤ N ⥤ L}
    (hS₁ : ∀ c n, PreservesColimitsOfSize.{u, u} ((S.flip.obj c).flip.obj n))
    (hS₂ : ∀ m n, PreservesColimitsOfSize.{u, u} ((S.obj m).flip.obj n))
    (hS₃ : ∀ m c, PreservesColimitsOfSize.{u, u} ((S.obj m).obj c)) {α β : S ⟶ T}
    (h : ∀ x y z, ((α.app (I.obj x)).app (J.obj y)).app (K.obj z) =
      ((β.app (I.obj x)).app (J.obj y)).app (K.obj z)) : α = β := by
  have h₁ (x y) : (α.app (I.obj x)).app (J.obj y) = (β.app (I.obj x)).app (J.obj y) :=
    (whiskerLeft_bijective hK _ _).1 (NatTrans.ext (funext (h x y)))
  have h₂ (x) (n : N) : ((flipFunctor C N L).map (α.app (I.obj x))).app n =
      ((flipFunctor C N L).map (β.app (I.obj x))).app n :=
    have := hS₂ (I.obj x) n
    (whiskerLeft_bijective hJ ((S.obj (I.obj x)).flip.obj n) _).1
      (NatTrans.ext (funext fun y => congrArg (fun t => t.app n) (h₁ x y)))
  have h₃ (c : C) (n : N) :
      ((flipFunctor M N L).map (((flipFunctor M C (N ⥤ L)).map α).app c)).app n =
        ((flipFunctor M N L).map (((flipFunctor M C (N ⥤ L)).map β).app c)).app n :=
    have := hS₁ c n
    (whiskerLeft_bijective hI ((S.flip.obj c).flip.obj n) _).1
      (NatTrans.ext (funext fun x => congrArg (fun t => t.app c) (h₂ x n)))
  ext m c n
  exact congrArg (fun t => t.app m) (h₃ c n)

end Three

/-- The right action of a monoidal category on a category preserves compact objects. -/
class IsCompactRightAction (C M : Type (u + 1)) [Category.{u} C] [MonoidalCategory C]
    [Category.{u} M] [MonoidalRightAction C M] : Prop where
  isFinitelyPresentable_actionObj (m : M) (c : C) : IsFinitelyPresentable.{u} m →
    IsFinitelyPresentable.{u} c → IsFinitelyPresentable.{u} (m ⊙ᵣ c)

/-- The left action of a monoidal category on a category preserves compact objects. -/
class IsCompactLeftAction (C N : Type (u + 1)) [Category.{u} C] [MonoidalCategory C]
    [Category.{u} N] [MonoidalLeftAction C N] : Prop where
  isFinitelyPresentable_actionObj (c : C) (n : N) : IsFinitelyPresentable.{u} c →
    IsFinitelyPresentable.{u} n → IsFinitelyPresentable.{u} (c ⊙ₗ n)

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
variable [IsLocallyFinitelyPresentable.{u} M] [IsLocallyFinitelyPresentable.{u} N]
variable [(ObjectProperty.isFinitelyPresentable.{u} C).IsMonoidal] [IsCompactRightAction C M]
  [IsCompactLeftAction C N]

variable (C M) in
/-- The right action of compact objects on compact objects. -/
@[reducible]
def rightActionOnCompact : MonoidalRightAction (Compact C) (Compact M) :=
  compactRightAction IsCompactRightAction.isFinitelyPresentable_actionObj

variable (C N) in
/-- The left action of compact objects on compact objects. -/
@[reducible]
def leftActionOnCompact : MonoidalLeftAction (Compact C) (Compact N) :=
  compactLeftAction IsCompactLeftAction.isFinitelyPresentable_actionObj

attribute [local instance] rightActionOnCompact leftActionOnCompact

variable (C M N L) in
/-- Restriction of cocontinuous balanced functors to compact objects. -/
def restrictBalanced : (cocontinuousBalanced k C M N L).FullSubcategory ⥤
    BalancedFunctor k (Compact C) (Compact M) (Compact N) L where
  obj F :=
    { functor := compactι M ⋙ F.obj.functor ⋙ (Functor.whiskeringLeft _ N L).obj (compactι N)
      isRightExactBilinear := F.property.isRightExactBilinear.precomp
        ⟨inferInstance, inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance, inferInstance⟩
      balancing := fun m c n => F.obj.balancing m.obj c.obj n.obj
      balancing_naturality := fun f g h => F.obj.balancing_naturality f.hom g.hom h.hom
      pentagon := fun m c c' n => F.obj.pentagon m.obj c.obj c'.obj n.obj
      triangle := fun m n => F.obj.triangle m.obj n.obj }
  map η :=
    { natTrans := Functor.whiskerLeft (compactι M) (Functor.whiskerRight η.hom.natTrans
        ((Functor.whiskeringLeft _ N L).obj (compactι N)))
      comm := fun m c n => η.hom.comm m.obj c.obj n.obj }

/-- Restriction to compact objects is faithful on cocontinuous balanced functors. -/
theorem faithful_restrictBalanced : (restrictBalanced (k := k) C M N L).Faithful where
  map_injective {F G} γ γ' h := ObjectProperty.hom_ext _ (BalancedFunctor.Hom.ext (by
    have := fun m => (F.property.1 m).2.2
    have := fun n => (F.property.2 n).2.2
    exact (whiskerLeft₂_bijective (Checks.CompactFunctors.isIndCompletion_ι (C := M))
      (Checks.CompactFunctors.isIndCompletion_ι (C := N)) F.obj.functor G.obj.functor).1
        (congrArg (fun t => t.natTrans) h)))

variable [IsLocallyFinitelyPresentable.{u} C]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M c)]
  [∀ m : M, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C m)]

/-- Restriction to compact objects is full on cocontinuous balanced functors. -/
theorem full_restrictBalanced : (restrictBalanced (k := k) C M N L).Full where
  map_surjective {F G} τ := by
    have hM := Checks.CompactFunctors.isIndCompletion_ι (C := M)
    have hN := Checks.CompactFunctors.isIndCompletion_ι (C := N)
    have h₁ := fun m => (F.property.1 m).2.2
    have h₂ := fun n => (F.property.2 n).2.2
    obtain ⟨δ, hδ⟩ := (whiskerLeft₂_bijective hM hN F.obj.functor G.obj.functor).2 τ.natTrans
    have hδ' (m : Compact M) (n : Compact N) : (δ.app m.obj).app n.obj = (τ.natTrans.app m).app n :=
      congrArg (fun t => (t.app m).app n) hδ
    have key : F.obj.balancingNatTrans ≫
          (bifunctorComp₂₃Functor.map δ).app (MonoidalLeftAction.curriedAction C N) =
        (bifunctorComp₁₂Functor.obj (MonoidalRightAction.curriedAction C M).flip).map δ ≫
          G.obj.balancingNatTrans :=
      natTrans₃_ext hM (Checks.CompactFunctors.isIndCompletion_ι (C := C)) hN
        (fun c n => inferInstanceAs (PreservesColimitsOfSize.{u, u}
          (MonoidalRightAction.actionRight M c ⋙ F.obj.functor.flip.obj n)))
        (fun m n => inferInstanceAs (PreservesColimitsOfSize.{u, u}
          (MonoidalRightAction.actionLeft C m ⋙ F.obj.functor.flip.obj n)))
        (fun m c => h₁ (m ⊙ᵣ c)) fun m c n =>
          (congrArg (_ ≫ ·) (hδ' m (c ⊙ₗ n))).trans
            ((τ.comm m c n).trans (congrArg (· ≫ _) (hδ' (m ⊙ᵣ c) n).symm))
    exact ⟨ObjectProperty.homMk ⟨δ, fun m c n =>
      congrArg (fun t => ((t.app m).app c).app n) key⟩, BalancedFunctor.Hom.ext hδ⟩

end SharedLemmasB.IndCompletions
