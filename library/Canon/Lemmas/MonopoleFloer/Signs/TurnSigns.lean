/-
The signs of turns.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceSigns
import Canon.Lemmas.MonopoleFloer.Lines.LateData
import Canon.Lemmas.MonopoleFloer.Lines.TurnLaws
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSigns

/-!
# The signs of turns

Normal maps lead from data near one one-form to data near another one, through data near a third.
Between two generators with the same label they have a sign, seen from the exact monopoles. If there
is one monopole with this label for each of the one-forms, then the signs of turns multiply, and
they are unique.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.HasTurnSign`: the sign of a turn.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.AreForms.hasOnly_hasSign`: one monopole with a label gives
  one generator and its sign.
* `FurtherProofs.MonopoleKnot.DataPath.HasTurnSign.symm`,
  `FurtherProofs.MonopoleKnot.DataPath.HasTurnSign.trans`,
  `FurtherProofs.MonopoleKnot.DataPath.HasTurnSign.eq`: the laws of turns.
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ} {Q : DataPath Y} {r : ℝ}

/-- The datum `X` as one of the data with the one-form at the time `r`. -/
private def SliceDatum.LabelledDatum.off {w : V → Y → Fin 3 → ℝ} {hw : Q.AreForms r w} {p : V}
    (X : (hw.toPath.datum p).LabelledDatum lab a) : (Q.datum r).LabelledDatum lab a where
  perturbation := X.perturbation
  isTame := X.isTame
  allowed := X.allowed
  gaugeField_mem := X.gaugeField_mem
  isAdmissible := X.isAdmissible
  isRegular := X.isRegular
  orientation := X.orientation
  point := X.point
  cut := X.cut
  label := X.label
  degree := X.degree
  hasClusters := X.hasClusters
  mem_allowed := X.mem_allowed

namespace DataPath

/-- Some late data near each one-form of the family have labels. -/
theorem AreForms.exists_labelledDatum {w : V → Y → Fin 3 → ℝ} {hw : Q.AreForms r w} {C : Set V}
    {κ γ η E i : ℝ} {b : V → ℝ} (h : hw.toPath.HasClusters C lab a κ b γ η E i) {p : V}
    (hp : p ∈ C) {v : Y → Fin 3 → ℝ} (hv : w p = v) : ∃ q, (Q.datum r).TendsTo q v ∧
      ∀ᶠ k in atTop, ∃ X : (Q.datum r).LabelledDatum lab a, X.perturbation = q k := by
  subst hv
  obtain ⟨q, hq, h1⟩ := h.exists_labelledDatum hp
  exact ⟨q, hq, h1.mono fun k ⟨X, hX⟩ => ⟨X.off, hX⟩⟩

variable {ρ : (Q.datum r).LimitSigns} {κ : (Q.datum r).LimitPath → ℤ} {v₀ v v' v'' : Y → Fin 3 → ℝ}
  {l : Λ}

/-- **One monopole with a label** gives one generator with it and its sign, for some late data. -/
theorem AreForms.hasOnly_hasSign {w : V → Y → Fin 3 → ℝ} {hw : Q.AreForms r w} {C : Set V}
    {δ γ η E i : ℝ} {b : V → ℝ} (h : hw.toPath.HasClusters C lab a δ b γ η E i) {p : V}
    (hp : p ∈ C) (hv : w p = v) (hl : A l ≤ a) {z : MonopoleFloer.Field Y}
    (hz : ∃ h, ((Q.datum r).perturb (q := fun _ => (v, 0)) h).IsNondegenerate z)
    (hzl : ∃ m, z ∈ lab m ∧ m.label = l)
    (hu : ∀ z', IsStationary (Q.datum r).isLocalFrameOn (Q.datum r).field (fun _ => (v, 0)) z' →
      ∀ m, z' ∈ lab m → m.label = l →
        ∃ g ∈ gaugeGroup Y, gaugeField (Q.datum r).isLocalFrameOn (Q.datum r).field g z = z')
    (hρ : (Q.datum r).IsLimitLine ρ) (hκ : SliceDatum.IsPathSign ρ κ) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    (Q.datum r).HasOnly v l fun (X : (Q.datum r).LabelledDatum lab a) g μ =>
      X.HasSign ρ κ r₁ v g μ := by
  subst hv
  obtain ⟨m, hzm, rfl⟩ := hzl
  obtain ⟨hz0, hz⟩ := hz
  obtain ⟨O, rfl, rfl⟩ := exists_officialLines _ hρ hκ
  obtain ⟨q, hq, h1⟩ := h.hasOnly hp (x := z) (m := m) hz hzm hu hl (σ := O.signs r₁ A a)
    fun hq => ((h.isClusterLabelling hp).eventually_exists_hasSign (t := 0) ⟨le_rfl, zero_le_one⟩
      hq.1 hz hzm hl (fun {y l} hy hyl hlm => by
        obtain ⟨g, hg, rfl⟩ := hu y hy l hyl hlm
        exact ⟨_, inv_mem_gaugeGroup hg, gaugeField_inv_gaugeField (Q.datum r).field_ne_zero hg z⟩)
      (O.isLimitLine _) (O.isPathSign _) hr₁).mono fun k h X hX g hg =>
        (h X hX g hg).imp fun μ hμ => ⟨w p, rfl, hμ⟩
  refine ⟨q, hq, h1.mono fun k h1 => ?_⟩
  obtain ⟨X, g, μ, hX, hg, v, hv, hμ⟩ := h1
  refine ⟨X.off, g, μ, hX, hg, ?_⟩
  obtain rfl : w p = v := congrArg Prod.fst (congrFun hv 0)
  have h1 : O.line (hw.toPath.datum p) = O.line (Q.datum r) :=
    O.line_perturb (Q.datum r) (hw.isTame p)
  have h2 : O.path (hw.toPath.datum p) = O.path (Q.datum r) :=
    O.path_perturb (Q.datum r) (hw.isTame p)
  rw [h1, h2] at hμ
  obtain ⟨x, s, e, h3, h4, h5, h6, h7⟩ := hμ
  refine ⟨x, s, e, h3, h4, h5, ⟨h6.mul_self, h6.smul, h6.eq_one, fun s t => ?_⟩, h7⟩
  have h8 := h6.isMultiple s t
  obtain x | β := s <;> obtain y | γ := t <;> exact h8

/-- The normal maps from data near the one-form `v` to data near `v'`, through data near `v₀`, have
the sign `c` between the only generators with the label `l`, beside their official signs. -/
def HasTurnSign (Q : DataPath Y) (r h : ℝ) (v₀ v v' : Y → Fin 3 → ℝ)
    (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (a : ℝ) (ρ : (Q.datum r).LimitSigns)
    (κ : (Q.datum r).LimitPath → ℤ) (l : Λ) (c : ℤ) : Prop :=
  ∃ r₁ > 0, Q.HasTurn r h v₀ v v' l
    (fun v (X : (Q.datum r).LabelledDatum lab a) g μ => X.HasSign ρ κ r₁ v g μ) c

namespace HasTurnSign

variable {h : ℝ} {c c' : ℤ}

/-- Smaller neighbourhoods of the monopoles. -/
private theorem mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (h1 : Q.HasTurn r h v₀ v v' l
    (fun v (X : (Q.datum r).LabelledDatum lab a) g μ => X.HasSign ρ κ r₂ v g μ) c) :
    Q.HasTurn r h v₀ v v' l
      (fun v (X : (Q.datum r).LabelledDatum lab a) g μ => X.HasSign ρ κ r₁ v g μ) c :=
  h1.mono fun _ _ _ _ ⟨x, s, e, h1, h2, h3, h4, h5⟩ => ⟨x, s, e, h1, h2, h3, h4, h5.mono hr⟩

/-- **The way back** has the same sign. -/
theorem symm (h1 : Q.HasTurnSign r h v₀ v v' lab a ρ κ l c) (hl : A l ≤ a)
    (s1 : Q.HasSegment r h v₀ v lab a) (s2 : Q.HasSegment r h v₀ v' lab a) :
    Q.HasTurnSign r h v₀ v' v lab a ρ κ l c :=
  let ⟨r₁, hr₁, h1⟩ := h1
  ⟨r₁, hr₁, h1.symm hl s1 s2⟩

/-- **One turn after the other.** -/
theorem trans (h1 : Q.HasTurnSign r h v₀ v v' lab a ρ κ l c)
    (h2 : Q.HasTurnSign r h v₀ v' v'' lab a ρ κ l c') (hl : A l ≤ a)
    (s1 : Q.HasSegment r h v₀ v lab a) (s2 : Q.HasSegment r h v₀ v' lab a)
    (s3 : Q.HasSegment r h v₀ v'' lab a)
    (h3 : ∀ {r₁}, 0 < r₁ → (Q.datum r).HasOnly v' l
      fun (X : (Q.datum r).LabelledDatum lab a) g μ => X.HasSign ρ κ r₁ v' g μ) :
    Q.HasTurnSign r h v₀ v v'' lab a ρ κ l (c * c') :=
  let ⟨r₁, hr₁, h1⟩ := h1
  let ⟨r₂, hr₂, h2⟩ := h2
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  ⟨min r₁ r₂, hr, (mono (min_le_left _ _) h1).trans hl (mono (min_le_right _ _) h2) s1 s2 s3
    (h3 hr)⟩

/-- **The sign of a turn** is unique. -/
theorem eq (h1 : Q.HasTurnSign r h v₀ v v' lab a ρ κ l c)
    (h2 : Q.HasTurnSign r h v₀ v v' lab a ρ κ l c') (s1 : Q.HasSegment r h v₀ v lab a)
    (s2 : Q.HasSegment r h v₀ v' lab a)
    (h0 : ∃ q₀, (Q.datum r).TendsTo q₀ v₀ ∧ ∀ᶠ k in atTop,
      ∃ X₀ : (Q.datum r).LabelledDatum lab a, X₀.perturbation = q₀ k)
    (h3 : ∀ {r₁}, 0 < r₁ → (Q.datum r).HasOnly v l
      fun (X : (Q.datum r).LabelledDatum lab a) g μ => X.HasSign ρ κ r₁ v g μ)
    (h4 : ∀ {r₁}, 0 < r₁ → (Q.datum r).HasOnly v' l
      fun (X : (Q.datum r).LabelledDatum lab a) g μ => X.HasSign ρ κ r₁ v' g μ) : c = c' :=
  let ⟨_, hr₁, h1⟩ := h1
  let ⟨_, hr₂, h2⟩ := h2
  (mono (min_le_left _ _) h1).eq (mono (min_le_right _ _) h2) s1 s2 h0 (h3 (lt_min hr₁ hr₂))
    (h4 (lt_min hr₁ hr₂))

end HasTurnSign

end DataPath

end FurtherProofs.MonopoleKnot
