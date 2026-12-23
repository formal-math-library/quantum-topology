import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage
import Mathlib.Data.Multiset.DershowitzManna

/-!
# Steps of cores

A core is a stage in an open set `O`. A core steps to another inside it when some map to the circle
on it has a lift on the inner core and none on its own edge. Where chains of stages are finite
this relation is well-founded, and so is its extension to finite families of cores.

A core may be replaced by one inside it to which all classes restrict bijectively; a step from the
replacement is a step from the core itself, in spaces where a class with a lift on the edge of a
side has one on the side.

## Main definitions

* `Canon.Sutured.CoreStep`
* `Canon.Sutured.IsShrunkCore`

## Main results

* `Canon.Sutured.wellFounded_coreStep`
* `Canon.Sutured.wellFounded_coreFamilies`
* `Canon.Sutured.CoreStep.of_shrunk`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {O : Set N}
  {h h' h'' : N → ℝ}

/-- The core `h'` lies inside the core `h`, and some class of `h` vanishes on it but not on the
edge of `h`. -/
def CoreStep (O : Set N) (h' h : N → ℝ) : Prop :=
  Chartwise.IsStage O h' ∧ Chartwise.IsStage O h ∧ {x | 0 ≤ h' x} ⊆ {x | 0 < h x} ∧
    ∃ g : N → Circle, ContinuousOn g {x | 0 ≤ h x} ∧ HasLiftOn g {x | 0 ≤ h' x} ∧
      ¬ HasLiftOn g {x | h x = 0}

/-- Where chains of stages are finite, core steps are well-founded. -/
theorem wellFounded_coreStep
    (hchain : ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle),
      ¬ ∀ n, Chartwise.IsStageChain O s g n) :
    WellFounded (CoreStep O) := by
  refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨s, hs⟩ => ?_⟩
  choose g hg hlift hno using fun j => (hs j).2.2.2
  refine hchain s g fun n => ?_
  exact
    { isCompactSide := fun j _ => (hs j).2.1.isCompactSide
      isConnected := fun j _ => (hs j).2.1.isConnected
      zero_subset := (hs 0).2.1.subset
      nested := fun j _ => (hs j).2.2.1
      exists_disc_in_edge := fun j _ f hf hfO hfz =>
        (hs j).2.1.discsRetreat.trans (hs j).2.1.hasInjectiveEdge.discsRetreat
          (fun x hx => Eq.ge hx) f hf hfO hfz
      not_sphere := fun j _ => (hs j).2.1.not_sphere
      continuousOn := fun j _ => hg j
      exists_lift_rim := fun j _ f hf hfO hfS =>
        (hs j).2.1.discsRetreat.exists_lift_rim (hg j) hf hfO hfS
      exists_lift_succ := fun j _ => hlift j
      not_exists_lift_edge := fun j _ => hno j }

/-- A family of cores made from another by replacing some, at least one, by finitely many cores to
which these step. -/
def CoreFamilyLT (O : Set N) (S T : Multiset (N → ℝ)) : Prop :=
  ∃ X Y Z, Z ≠ 0 ∧ S = X + Y ∧ T = X + Z ∧
    ∀ y ∈ Y, ∃ z ∈ Z, Relation.TransGen (CoreStep O) y z

/-- Where chains of stages are finite, the descent of families of cores is well-founded. -/
theorem wellFounded_coreFamilies
    (hchain : ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle),
      ¬ ∀ n, Chartwise.IsStageChain O s g n) :
    WellFounded (CoreFamilyLT O) := by
  have hwf := (wellFounded_coreStep hchain).transGen
  let : Preorder (N → ℝ) :=
    { le := Relation.ReflTransGen (CoreStep O)
      lt := Relation.TransGen (CoreStep O)
      le_refl := fun _ => .refl
      le_trans := fun _ _ _ => .trans
      lt_iff_le_not_ge := fun a b => ⟨fun hab => ⟨hab.to_reflTransGen, fun hba => ?_⟩,
        fun hab => ?_⟩ }
  · have : WellFoundedLT (N → ℝ) := ⟨hwf⟩
    exact Multiset.wellFounded_isDershowitzMannaLT
  · exact hwf.irrefl.irrefl a (hab.trans_left hba)
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1 hab.1 with rfl | h
    exacts [absurd .refl hab.2, h]

/-- The core `h'` lies inside the core `h`, and every class of `h'` extends to one of `h`. -/
def IsShrunkCore (h' h : N → ℝ) : Prop :=
  {x | 0 ≤ h' x} ⊆ {x | 0 ≤ h x} ∧ ∀ g : N → Circle, ContinuousOn g {x | 0 ≤ h' x} →
    ∃ G : N → Circle, ContinuousOn G {x | 0 ≤ h x} ∧
      HasLiftOn (fun x => G x / g x) {x | 0 ≤ h' x}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A core is a shrunk copy of itself. -/
theorem IsShrunkCore.refl (k : N → ℝ) : IsShrunkCore k k :=
  ⟨subset_rfl, fun g hg => ⟨g, hg, fun _ => 0, continuousOn_const, fun x _ => by simp⟩⟩

/-- A step from a shrunk core is a step from the core, when classes with a lift on the edge of the
core have one on the core. -/
theorem CoreStep.of_shrunk (hs : CoreStep O h'' h') (hk : IsShrunkCore h' h)
    (hh : Chartwise.IsStage O h) (hsub : {x | 0 < h' x} ⊆ {x | 0 < h x})
    (hedge : ∀ g : N → Circle, ContinuousOn g {x | 0 ≤ h x} →
      HasLiftOn g {x | h x = 0} → HasLiftOn g {x | 0 ≤ h x}) :
    CoreStep O h'' h := by
  obtain ⟨hs₂, -, hsub₂, g, hg, ⟨θ, hθ, hθg⟩, hno⟩ := hs
  obtain ⟨G, hG, ψ, hψ, hψg⟩ := hk.2 g hg
  have hle : {x | 0 ≤ h'' x} ⊆ {x | 0 ≤ h' x} :=
    hsub₂.trans fun x (hx : 0 < h' x) => hx.le
  refine ⟨hs₂, hh, hsub₂.trans hsub, G, hG, ⟨fun x => θ x + ψ x, hθ.add (hψ.mono hle),
    fun x hx => ?_⟩, fun hl => hno ?_⟩
  · rw [Circle.exp_add, hθg x hx, hψg x (hle hx), mul_comm, div_mul_cancel]
  · obtain ⟨Θ, hΘ, hΘG⟩ := hedge G hG hl
    have he : {x | h' x = 0} ⊆ {x | 0 ≤ h' x} := fun x hx => Eq.ge hx
    refine ⟨fun x => Θ x - ψ x, (hΘ.mono (he.trans hk.1)).sub (hψ.mono he), fun x hx => ?_⟩
    rw [Circle.exp_sub, hΘG x (hk.1 (he hx)), hψg x (he hx), div_div_cancel]

end Canon.Sutured

end
