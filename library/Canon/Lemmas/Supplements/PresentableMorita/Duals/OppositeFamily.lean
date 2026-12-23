import Canon.InfinityCat.OperadFibration.Sanity
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp
import Canon.Lemmas.Supplements.PresentableMorita.Duals.GivenFaces
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexOp

/-!
# The opposite of a simplicial infinity-category

We reverse the arrows and the 2-morphisms of a simplicial infinity-category with the Segal
condition.  Then composition with the arrows before an arrow becomes composition with those after
it, in the opposite infinity-category.

## Main definitions and results

* `Supplements.oppositeFamily Φ`: arrows and 2-morphisms reversed.
* `Supplements.IsSegalFamily.oppositeFamily`: it has the Segal condition.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SimplexCategory

noncomputable section

namespace Supplements

variable (Φ : SimplicialObject SSet.{u})

/-- The simplicial infinity-category with arrows and 2-morphisms reversed. -/
def oppositeFamily : SimplicialObject SSet.{u} :=
  SimplicialObject.opFunctor.obj Φ ⋙ SSet.opFunctor

variable {Φ}

/-- The operators of the opposite. -/
theorem oppositeFamily_map {j k : ℕ} (θ : ⦋j⦌ ⟶ ⦋k⦌) :
    (oppositeFamily Φ).map θ.op = SSet.opFunctor.map (Φ.map (rev.map θ).op) :=
  rfl

/-- The faces of the opposite. -/
theorem oppositeFamily_δ {n : ℕ} (i : Fin (n + 2)) :
    (oppositeFamily Φ).δ i = SSet.opFunctor.map (Φ.δ i.rev) :=
  congrArg (fun θ => SSet.opFunctor.map (Φ.map (Quiver.Hom.op θ))) (rev_map_δ i)

/-- Pairs of simplices of the opposite, in the other order. -/
def swapOp (X : SSet.{u}) : SSet.opFunctor.obj (X ⊗ X) ⟶
    (SSet.opFunctor.obj X ⊗ SSet.opFunctor.obj X : SSet.{u}) :=
  lift (SSet.opFunctor.map (snd X X)) (SSet.opFunctor.map (fst X X))

/-- The two orders are isomorphic. -/
theorem isIso_swapOp (X : SSet.{u}) : IsIso (swapOp X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  exact ⟨fun a b h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
    fun a => ⟨(a.2, a.1), rfl⟩⟩

/-- The ends of the opposite arrows. -/
theorem ends_oppositeFamily :
    segalFamilyEnds (oppositeFamily Φ) = SSet.opFunctor.map (segalFamilyEnds Φ) ≫ swapOp
      (Φ _⦋0⦌) := by
  rw [swapOp, comp_lift, ← Functor.map_comp, ← Functor.map_comp, lift_snd, lift_fst]
  exact congrArg₂ lift (oppositeFamily_δ 1) (oppositeFamily_δ 0)

/-- The first vertex becomes the last one. -/
theorem rev_map_const (j : ℕ) : rev.map (const ⦋0⦌ ⦋j⦌ 0) = const ⦋0⦌ ⦋j⦌ (Fin.last j) ∧
    rev.map (const ⦋0⦌ ⦋j⦌ (Fin.last j)) = const ⦋0⦌ ⦋j⦌ 0 := by
  constructor <;> ext a : 3
  · exact Fin.rev_zero _
  · exact Fin.rev_last _

/-- **The opposite has the Segal condition.** -/
theorem IsSegalFamily.oppositeFamily (hΦ : IsSegalFamily Φ) :
    IsSegalFamily (oppositeFamily Φ) where
  isIsofibration_ends := by
    have h := hΦ.isIsofibration_ends.op
    have := h.2.1
    have : IsIso (swapOp (Φ _⦋0⦌)) := isIso_swapOp _
    rw [ends_oppositeFamily]
    exact h.comp (isIsofibration_isoMap (swapOp (Φ _⦋0⦌)))
  rlp_faces i j K L e he := by
    have : Mono e := he
    have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    let A := SSet.opEquivalence.{u}.toAdjunction
    have nat {K X Y : SSet.{u}} (a : K ⟶ SSet.opFunctor.obj X) (b : X ⟶ Y) :
        (A.homEquiv K Y).symm (a ≫ SSet.opFunctor.map b) = (A.homEquiv K X).symm a ≫ b :=
      A.homEquiv_naturality_right_symm a b
    have nat' {K L X : SSet.{u}} (a : K ⟶ L) (b : L ⟶ SSet.opFunctor.obj X) :
        (A.homEquiv K X).symm (a ≫ b) = SSet.opFunctor.map a ≫ (A.homEquiv L X).symm b :=
      A.homEquiv_naturality_left_symm a b
    refine ⟨fun {u v} sq => ?_⟩
    have hf := congrArg (· ≫ pullback.fst _ _) sq.w
    have hg := congrArg (· ≫ pullback.snd _ _) sq.w
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at hf hg
    let u' : K ⟶ SSet.opFunctor.obj (Φ _⦋i + j⦌) := u
    let v₁ : L ⟶ SSet.opFunctor.obj (Φ _⦋i⦌) := v ≫ pullback.fst _ _
    let v₂ : L ⟶ SSet.opFunctor.obj (Φ _⦋j⦌) := v ≫ pullback.snd _ _
    have hv : v₁ ≫ SSet.opFunctor.map (Φ.map (const ⦋0⦌ ⦋i⦌ 0).op) =
        v₂ ≫ SSet.opFunctor.map (Φ.map (const ⦋0⦌ ⦋j⦌ (Fin.last j)).op) := by
      have h : v₁ ≫ SSet.opFunctor.map (Φ.map (rev.map (const ⦋0⦌ ⦋i⦌ (Fin.last i))).op) =
          v₂ ≫ SSet.opFunctor.map (Φ.map (rev.map (const ⦋0⦌ ⦋j⦌ 0)).op) :=
        (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) pullback.condition).trans
          (Category.assoc _ _ _).symm)
      rwa [(rev_map_const i).2, (rev_map_const j).1] at h
    obtain ⟨w, hw, hwf, hwg⟩ := hΦ.exists_lift_faces (i := j) (j := i) (n := i + j)
      (p := rev.map (subinterval i j le_rfl)) (q := rev.map (subinterval 0 i (by omega)))
      (by omega)
      (fun a => (show _ = i + j + 1 - ((j + 1 - ((a : ℕ) + 1)) + i + 1) from rfl).trans
        (by have : (a : ℕ) < j + 1 := a.2; omega))
      (fun a => (show _ = i + j + 1 - ((i + 1 - ((a : ℕ) + 1)) + 0 + 1) from rfl).trans
        (by have : (a : ℕ) < i + 1 := a.2; omega))
      (SSet.opFunctor.map e) ((A.homEquiv K (Φ _⦋i + j⦌)).symm u')
      ((A.homEquiv L (Φ _⦋j⦌)).symm v₂) ((A.homEquiv L (Φ _⦋i⦌)).symm v₁)
      ((nat v₂ _).symm.trans ((congrArg _ hv.symm).trans (nat v₁ _)))
      ((nat' e v₂).symm.trans ((congrArg _ hg.symm).trans (nat u' _)))
      ((nat' e v₁).symm.trans ((congrArg _ hf.symm).trans (nat u' _)))
    have nat₂ {X : SSet.{u}} (b : Φ _⦋i + j⦌ ⟶ X) :
        A.homEquiv L (Φ _⦋i + j⦌) w ≫ SSet.opFunctor.map b = A.homEquiv L X (w ≫ b) :=
      (A.homEquiv_naturality_right w b).symm
    refine ⟨⟨A.homEquiv L (Φ _⦋i + j⦌) w, ?_, pullback.hom_ext ?_ ?_⟩⟩
    · exact (A.homEquiv_naturality_left e w).symm.trans ((congrArg _ hw).trans
        (Equiv.apply_symm_apply _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      exact (nat₂ _).trans ((congrArg _ hwg).trans (Equiv.apply_symm_apply _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      exact (nat₂ _).trans ((congrArg _ hwf).trans (Equiv.apply_symm_apply _ _))

end Supplements

end
