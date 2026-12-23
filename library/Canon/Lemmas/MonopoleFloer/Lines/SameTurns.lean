/-
Turns between data near the same one-form.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MovingOperators
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceExists
import Canon.Lemmas.MonopoleFloer.Lines.FamilyLegs
import Canon.Lemmas.MonopoleFloer.Lines.FineNets
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSigns

/-!
# Out and back

Normal maps between data near the same one-form have the product of the signs of the generators as
their entry.  So a way out to data near another one-form and back has no sign of its own.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.exists_hasEntry_self`: the entries.
* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.exists_hasTurn_self`: **out and back**.
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath.HasClusters

open SliceDatum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a δ γ η E i : ℝ} {l : Λ}
  {z : MonopoleFloer.Field Y}

/-- **Data near the same one-form.**  The entries of normal maps are the products of the signs. -/
theorem exists_hasEntry_self {P : DataPath Y V} {C : Set V} {b : V → ℝ}
    (h : P.HasClusters C lab a δ b γ η E i) (hl : A l ≤ a) {p : V} (hp : p ∈ C)
    (hz : (P.datum p).IsNondegenerate z) (hzl : ∃ m, z ∈ lab m ∧ m.label = l)
    (hu : ∀ y, IsStationary (P.isLocalFrameOn p) (P.datum p).field (P.datum p).perturbation y →
      ∀ m, y ∈ lab m → m.label = l →
        ∃ g ∈ gaugeGroup Y, gaugeField (P.isLocalFrameOn p) (P.datum p).field g z = y)
    {ρ : (P.datum p).LimitSigns} {κ : (P.datum p).LimitPath → ℤ} (hρ : (P.datum p).IsLimitLine ρ)
    (hκ : IsPathSign ρ κ) :
    ∃ r₁ > 0, ∀ σ : SignSystem A a,
      (∀ {X g μ}, σ (P.datum p) lab X g μ → X.HasSign ρ κ r₁ (P.form p) g μ) →
        P.HasEntry C i lab l σ p p 1 := by
  obtain ⟨x, hx⟩ : ∃ x, (P.datum p).IsLimitAt (P.form p) z x :=
    IsNondegenerate.exists_isLimitAt (D := P.datum p) (h := (P.datum p).isTame) hz
  have h1 (W : Type) [TopologicalSpace W] : P.IsMovingLimit (fun _ : W => p) fun _ => x :=
    continuous_const (y := (P.sliceChange p 0).arrowCongr (P.sliceChange p 0) x.term)
  obtain ⟨u, h2⟩ := P.exists_isReferenceSign continuous_const (h1 Unit)
  obtain ⟨m, n, T, hT⟩ := P.exists_isMovingOperator continuous_const (h1 _) (h1 _)
  obtain ⟨τ, hτ⟩ := hρ.exists_isPathLine x.isInvertible_line
  -- the leg rests
  obtain ⟨r₁, hr₁, h3⟩ := h.exists_hasEntry_of_leg hl (s := fun _ => p) contDiff_const
    (fun _ _ => hp) (z := fun _ => z) (fun _ _ => ⟨hz, hzl, hu⟩)
    (fun t _ k => tendsto_const_nhds.congr fun _ => by
      rw [sub_self]
      exact (fieldNorm_zero_right (Y := (P.datum p).Slice) k).symm)
    (x := fun _ => x) (r := fun _ => x) (fun _ => hx) (h1 _)
    (h2.comp (W' := unitInterval) (ℓ := fun _ => ()) continuous_const) (T := fun _ => T 0)
    ⟨continuous_const, fun _ => hT.corner_mem 0, fun _ => hT.isInvertible 0⟩ hρ hκ hτ hρ hκ hτ
  refine ⟨r₁, hr₁, fun σ hσ => ?_⟩
  have h4 : τ x x (T 0) * τ x x (T 0) = 1 :=
    (hτ.isGreenLine.isSignedLine.orients x x).mul_self (by simpa using hT.corner_mem 0)
      (hT.isInvertible 0)
  convert h3 σ hσ hσ using 1
  linear_combination -u () ρ ^ 2 * κ (.const x) ^ 2 * h4 - κ (.const x) ^ 2 * h2.mul_self hρ -
    hκ.mul_self (.const x)

/-- **Out and back.**  The normal maps from data near the one-form `v` to data near `v₀`, and back
to data near `v`, have no sign. -/
theorem exists_hasTurn_self {Q : DataPath Y} {r : ℝ} {v₀ v : Y → Fin 3 → ℝ} {b : ℝ → ℝ}
    {hw : Q.AreForms r fun t : ℝ => v₀ + t • (v - v₀)}
    (h : hw.toPath.HasClusters (Icc 0 1) lab a δ b γ η E i) (hl : A l ≤ a)
    (hz : ∃ h, ((Q.datum r).perturb (q := fun _ => (v, 0)) h).IsNondegenerate z)
    (hzl : ∃ m, z ∈ lab m ∧ m.label = l)
    (hu : ∀ y, IsStationary (Q.datum r).isLocalFrameOn (Q.datum r).field (fun _ => (v, 0)) y →
      ∀ m, y ∈ lab m → m.label = l →
        ∃ g ∈ gaugeGroup Y, gaugeField (Q.datum r).isLocalFrameOn (Q.datum r).field g z = y)
    {ρ : (Q.datum r).LimitSigns} {κ : (Q.datum r).LimitPath → ℤ} (hρ : (Q.datum r).IsLimitLine ρ)
    (hκ : IsPathSign ρ κ) :
    ∃ r₁ > 0, Q.HasTurn r i v₀ v v l
      (fun v (X : (Q.datum r).LabelledDatum lab a) g μ => X.HasSign ρ κ r₁ v g μ) 1 := by
  obtain ⟨O, rfl, rfl⟩ := exists_officialLines (Q.datum r) hρ hκ
  have hv : v₀ + (1 : ℝ) • (v - v₀) = v := by rw [one_smul, add_sub_cancel]
  have h1 : (hw.toPath.datum 1).perturbation = fun _ => (v, 0) :=
    congrArg (fun v _ => ((v, 0) : MonopoleFloer.Field Y)) hv
  have h2 : (hw.toPath.datum 1).IsNondegenerate z := by
    unfold SliceDatum.IsNondegenerate
    rw [h1]
    exact hz.choose_spec
  obtain ⟨r₁, hr₁, h3⟩ := h.exists_hasEntry_self hl ⟨zero_le_one, le_rfl⟩ h2 hzl (h1 ▸ hu)
    (O.isLimitLine _) (O.isPathSign _)
  have h4 := h.hasWays isCompact_Icc (convex_Icc 0 1)
  have h5 : hw.IsSegment (Icc 0 1) i lab a v₀ v 0 1 id id :=
    ⟨contDiff_id, mapsTo_id _, rfl, rfl, contDiff_id, mapsTo_id _, rfl, rfl, fun _ => rfl, h4,
      hw, h4⟩
  refine ⟨r₁, hr₁, AreForms.hasTurn h4 h5 h5 hl (h3 (O.signs r₁ A a) fun {X g μ} ⟨w, hw', hX⟩ => ?_)
    (fun X g μ hX => O.signs_on (hv.symm ▸ hX)) fun X g μ hX => O.signs_on (hv.symm ▸ hX)⟩
  obtain rfl : hw.toPath.form 1 = w := congrArg Prod.fst (congrFun hw' 0)
  exact hX

end FurtherProofs.MonopoleKnot.DataPath.HasClusters
