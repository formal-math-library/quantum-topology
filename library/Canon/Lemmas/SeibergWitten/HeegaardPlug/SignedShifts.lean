/-
Actions on monopole Floer complexes with the signs of trajectories which pass a point.
-/
import Canon.Lemmas.MonopoleFloer.Lines.SectionActions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscCounts
import Canon.Lemmas.SeibergWitten.VortexSurface.GeneratorEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.SignedEntry

/-!
# Signed actions along trajectories that pass a point

For an exact one-form let the trajectories on which a component of the spinor vanishes at one point
be rigid ones from labels `(x, k + 1)` to `(x, k)`.  The action on the complexes of near regular
data leads from the generator with the label `(x, k + 1)` to that with the label `(x, k)`, and its
entry is the sign of the trajectory, times the signs of the two generators.

## Main definition

* `SeibergWitten.HeegaardPlug.HasSignedShifts`: actions with given signs.

## Main result

* `SeibergWitten.HeegaardPlug.hasSignedShifts_of_passageLine`: actions along trajectories have the
  signs of these.
-/

open Filter Finsupp FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten
open FurtherProofs.InstantonKnot (BorderFunction frameSign frameSign_mul_self)
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {A : E.spinGenerators s → ℝ} {a : ℝ} {Q : DataPath Y}
  {r : ℝ}
  {lab : GradedLabel (fun l : E.spinGenerators s × ℕ => A l.1 + l.2) → Set (MonopoleFloer.Field Y)}

/-- For admissible perturbations near the one-form `v` there are sections that define the action as
a map which leads from `(x, k + 1)` to `(x, k)`. Its entries are `e (k + 1) * e k`, times the signs
of the two generators. -/
def HasSignedShifts (Q : DataPath Y) (r : ℝ) (x : E.spinGenerators s) (v : Y → Fin 3 → ℝ)
    (lab : GradedLabel (fun l : E.spinGenerators s × ℕ => A l.1 + l.2) →
      Set (MonopoleFloer.Field Y)) (a : ℝ) (ρ : (Q.datum r).Limit → (Q.datum r).Limit →
      BorderFunction (Q.datum r).spinc.pairs.jets
        (Lp PairSpace 2 (Q.datum r).metric.cylinder.volume))
    (κ : (Q.datum r).LimitPath → ℤ) (e : ℕ → ℤˣ) : Prop :=
  let D := Q.datum r
  ∃ r₁ > 0, ∀ q, D.TendsToForm q v →
    (∀ i, IsAdmissiblePerturbation D.isLocalFrameOn D.field (q i)) → ∀ᶠ i in atTop,
      ∃ (p : Y) (τ : BlownUp Y → ℂ), IsGenericSection D.isLocalFrameOn D.field (q i) p τ ∧
        ∀ X : D.LabelledDatum lab a, X.perturbation = q i → X.point = p → X.cut.1 = τ →
          IsShiftMap A a X.label X.degree X.action ∧ ∀ (k : ℕ) (g g') (μ μ' : ℤ),
            A x + (k + 1) ≤ a → X.label g = (x, k + 1) → X.label g' = (x, k) →
              X.HasSign ρ κ r₁ v g μ → X.HasSign ρ κ r₁ v g' μ' →
                X.action (single g 1) g' = (e (k + 1) * e k : ℤˣ) * (μ * μ')

/-- **The action leads from `(x, k + 1)` to `(x, k)` with signs** if there are rigid trajectories
with these signs that do so and pass a point. -/
theorem hasSignedShifts_of_passageLine {x : E.spinGenerators s} {w : ℝ → Y → Fin 3 → ℝ} {κ : ℝ}
    {b : ℝ → ℝ} {η C : ℝ} (h : (Q.datum r).IsClusterLabelling lab w κ b a η C) (hκ : 0 < κ)
    (hη : 2 * η ≤ 1) (hC : 5 * ((a + 4) / κ) + 2 ≤ C) {t : ℝ} (ht : t ∈ Icc 0 1) {p : Y} {ψ : ℍ[ℝ]}
    {ξ : Y → Fin 3 → ℝ} (hξ : w t = exactForm (Q.datum r).isLocalFrameOn ξ)
    (hp : ∀ {l m z}, (Q.datum r).IsLabelledFlow lab (fun _ => (w t, 0)) C l m z →
      l.degree ≤ m.degree + 2 → (Q.datum r).component ψ (z 0) p = 0 →
        l.label = (m.label.1, m.label.2 + 1) ∧ l.degree = m.degree + 2)
    {ρ : (Q.datum r).Limit → (Q.datum r).Limit → BorderFunction (Q.datum r).spinc.pairs.jets
      (Lp PairSpace 2 (Q.datum r).metric.cylinder.volume)} (hρ : (Q.datum r).IsLimitLine ρ)
    {σ : (Q.datum r).LimitPath → ℤ} (hσ : SliceDatum.IsPathSign ρ σ) {e : ℕ → ℤˣ}
    (hS : ∀ k : ℕ, A x + (k + 1) ≤ a → ∃ S : (Q.datum r).PassageLine lab C p ψ ξ x k, ∀ s₀ s₁,
      (Q.datum r).IsLimitAt (w t) S.left s₀ → (Q.datum r).IsLimitAt (w t) S.right s₁ →
        (Q.datum r).HasClockSign ρ (fun i : Fin 2 => (S.weight i.castSucc).1)
          (fun i => S.test i.castSucc) s₀ s₁ S.path
            (frameSign (Pi.basisFun ℝ (Fin 2)) * (e (k + 1) * e k : ℤˣ))) :
    HasSignedShifts Q r x (w t) lab a ρ σ e := by
  have hfin : {k : ℕ | A x + (k + 1) ≤ a}.Finite := (finite_Iic ⌊a - A x⌋₊).subset
    fun k hk => Nat.le_floor (by linarith [show A x + (k + 1) ≤ a from hk])
  let D := Q.datum r
  have key (k : ℕ) : ∃ r₁ > 0, A x + (k + 1) ≤ a → ∀ {q}, D.TendsToForm q (w t) → ∀ {δ : ℕ → ℝ},
      Tendsto δ atTop (𝓝 0) → ∀ᶠ n in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q n →
      ∀ τ : {τ // IsGenericSection D.isLocalFrameOn D.field X.perturbation p τ},
        (∀ c, IsConfiguration D.frame c → ‖τ.1 c -
          spinorInner (direction D.isLocalFrameOn D.field p) (c.spinor p) ψ‖ ≤ δ n) →
        ∀ g g', X.label g = (x, k + 1) → X.label g' = (x, k) → ∀ μ μ',
          X.HasSign ρ σ r₁ (w t) g μ → X.HasSign ρ σ r₁ (w t) g' μ' →
            integralCut X.orientation τ g g' = (e (k + 1) * e k : ℤˣ) * (μ * μ') := by
    by_cases hk : A x + (k + 1) ≤ a
    swap
    · exact ⟨1, one_pos, fun h => (hk h).elim⟩
    obtain ⟨S, hS⟩ := hS k hk
    rw [hξ] at hS ⊢
    obtain ⟨s₀, h₀⟩ := S.isRigidLine.isNondegenerate_left.exists_isLimitAt
    obtain ⟨s₁, h₁⟩ := S.isRigidLine.isNondegenerate_right.exists_isLimitAt
    obtain ⟨r₀, hr₀, h1⟩ := S.exists_eventually_integralCut_eq hρ hσ h ht hξ rfl hk hκ hη hC h₀ h₁
      (hS s₀ s₁ h₀ h₁)
    refine ⟨r₀, hr₀, fun _ q hq δ hδ => (h1 (hξ ▸ hq) hδ).mono
      fun n h1 X hX τ hτ g g' hg hg' μ μ' h2 h3 => ?_⟩
    obtain ⟨s, h2, e₀, he₀, h4⟩ := h2.exists_hasEndSign hσ S.isOnlyPair_left hg
    obtain ⟨s', h3, e₁, he₁, h5⟩ := h3.exists_hasEndSign hσ S.isOnlyPair_right hg'
    rw [h2.eq h₀] at h4
    rw [h3.eq h₁, he₁.eq hρ he₀] at h5
    rw [h1 X hX τ hτ g g' hg hg' he₀ h4 h5]
    linear_combination μ * μ' * (e (k + 1) * e k : ℤˣ) *
      frameSign_mul_self (Pi.basisFun ℝ (Fin 2))
  choose r₁ hr₁ h1 using key
  obtain ⟨r₀, h2, hr₀⟩ := (((eventually_all_finite hfin).2 fun k _ => (eventually_le_nhds
    (hr₁ k)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ))
      (s := Ioi 0))).exists
  refine ⟨r₀, hr₀, fun q hq hadm => (h.eventually_exists_isGenericSection hκ hη hC ht hq hadm hp
    (Φ := fun k X g g' n => ∀ μ μ', X.HasSign ρ σ r₀ (w t) g μ → X.HasSign ρ σ r₀ (w t) g' μ' →
      n = (e (k + 1) * e k : ℤˣ) * (μ * μ')) fun k hk δ hδ => (h1 k hk hq hδ).mono
        fun n h1 X hX τ hτ g g' hg hg' μ μ' h3 h4 => ?_).mono fun i ⟨τ, hτ, h⟩ => ⟨p, τ, hτ,
          fun X hX hp hc => ⟨(h X hX hp hc).1, fun k g g' μ μ' hk hg hg' hμ hμ' =>
            (h X hX hp hc).2 k g g' hk hg hg' μ μ' hμ hμ'⟩⟩⟩
  exact h1 X hX τ hτ g g' hg hg' μ μ' (h3.mono (h2 k hk)) (h4.mono (h2 k hk))

end SeibergWitten.HeegaardPlug
