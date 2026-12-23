/-
The conditions on a good perturbation over one atlas.
-/
import Canon.InstantonFloer.Webs.FloerComplex

/-!
# Good perturbations over the given charts

A perturbation is good if its critical points are non-degenerate and its trajectories regular on
every bifold bundle, over smaller charts too.  Then they are so on the bundles over the given
charts.

## Main definitions

* `Supplements.IsGoodAt`: the conditions at one connection on a marked bundle.
* `Supplements.IsGoodOver`: the conditions at the marked connections over the given charts.

## Main results

* `Supplements.isGoodOver`: a good perturbation satisfies them.
-/

open scoped Manifold
open Set InstantonWeb

noncomputable section

namespace InstantonWeb.Perturbation

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}

/-- A perturbation taken to one atlas and to another is that taken to the other. -/
theorem onAtlas_onAtlas (π : Perturbation A U w) (B C : BifoldAtlas n I M S) :
    (π.onAtlas B).onAtlas C = π.onAtlas C :=
  List.map_map

/-- A perturbation taken to its own atlas is the same. -/
theorem onAtlas_self (π : Perturbation A U w) : π.onAtlas A = π :=
  List.map_id _

end InstantonWeb.Perturbation

namespace Supplements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {π : Perturbation A U w} {k : ℤ}

variable (g π k) in
/-- If the connection `α` on a marked bundle is critical, it is non-degenerate, and the trajectories
from it of index at most `k` are regular. -/
def IsGoodAt {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) (α : FrameOneForm A) : Prop :=
  α ∈ criticalForms g π L → IsNondegenerate g π L α ∧ ∀ β ∈ criticalForms g π L,
    ∀ b : ℝ → FrameOneForm A, IsFlowLine g π L α β b →
      RegularUpTo k (HasIndex g π L b) (IsRegular g π L b)

variable (g π k) in
/-- All critical marked connections over the charts of the atlas are non-degenerate, and the
trajectories between them of index at most `k` are regular. -/
def IsGoodOver : Prop :=
  ∀ c : MarkedConnection A U w, IsGoodAt g π k c.spin c.form

/-- A good perturbation satisfies the conditions over the given charts. -/
theorem isGoodOver (h : IsGoodUpTo g π k) : IsGoodOver g π k := fun c hc => by
  have h1 := h A id g (fun _ => ⟨subset_rfl, fun _ _ => rfl⟩) fun _ _ _ => rfl
  rw [π.onAtlas_self] at h1
  exact h1 c hc

end Supplements
