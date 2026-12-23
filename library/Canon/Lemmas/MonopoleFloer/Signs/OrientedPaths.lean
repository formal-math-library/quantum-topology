/-
Paths that are oriented by borders have unique signs.
-/
import Canon.Lemmas.AdditionalLemmas.MonopoleSigns.TrajectoryBorders
import Canon.Lemmas.Supplements.Monopole.OrientedTrajectories
import Canon.Lemmas.MonopoleFloer.Signs.Independence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.MatchedPairs

/-!
# Paths that are oriented by borders have unique signs

The sign of a class of trajectories modulo gauge compares, at a member that runs between the chosen
representatives, a border of the operator with the framings of these representatives.  Members of
this kind differ by a translation, since gauge transformations act freely.  So the sign exists and
is unique if the allowed borders at a member and at its translates have the same orientation.

## Main definition

* `MonopoleFloer.IsOrientedBy`: the borders of a path and of its translates orient it in one way.

## Main result

* `MonopoleFloer.OrientationData.existsUnique_isSignOf`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.MonopoleKnot AdditionalLemmas
open Supplements (orientsTrajectory)
open SingularInstanton (Border)

noncomputable section

namespace MonopoleFloer

section Classes

variable {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (hu0 : ∀ x, u x ≠ 0)

include hu0

/-- Representatives of a class differ by a gauge transformation. -/
theorem CriticalClass.IsRepresentedBy.exists_gauge {a : CriticalClass he u q} {c c' : BlownUp Y}
    (hc : a.IsRepresentedBy he u q c) (hc' : a.IsRepresentedBy he u q c') :
    ∃ g ∈ gaugeGroup Y, c' = c.gauge (e := e) he u g := by
  obtain ⟨hc, rfl⟩ := hc
  obtain ⟨hc', h⟩ := hc'
  have h1 : Equivalence fun c c' : {c : BlownUp Y // IsCriticalPoint he u q c} =>
      AreGaugeEquivalent he u c.1 c'.1 := (equivalence_areGaugeEquivalent hu0).comap Subtype.val
  exact h1.eqvGen_iff.1 (Quot.eqvGen_exact h.symm)

/-- Gauge transformations act freely on configurations. -/
theorem eq_of_gauge_eq [PreconnectedSpace Y] {c : BlownUp Y} (hc : IsConfiguration e c)
    {g h : Y → ℂ} (hg : g ∈ gaugeGroup Y) (hh : h ∈ gaugeGroup Y)
    (H : c.gauge (e := e) he u g = c.gauge (e := e) he u h) : g = h :=
  eq_of_gaugeField_eq (he := he) hu0 hg hh (x := (c.form, c.spinor)) (spinor_ne_zero hc)
    (Prod.ext (congrArg (·.form) H) (congrArg (·.spinor) H))

end Classes

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

variable (he u q) in
/-- The borders that `B` allows orient the path `γ` and its translates by the times in `S` in one
way: a border `β` of `γ` is allowed, and the others have unknowns that can be moved to those of `β`
and equations that are positive on the same solutions. -/
def IsOrientedBy (B : (ℝ → BlownUp Y) → Border (ExtendedPath Y) (ExtendedPath Y) → Prop)
    (S : Set ℝ) (γ : ℝ → BlownUp Y) : Prop :=
  ∃ β, B γ β ∧ ∃ (k : ℕ) (w : Fin k → ExtendedPath Y),
    (∀ j, w j ∈ weightedPaths Y ∧ pathOperator he u q γ (fun _ => 0) (w j) = 0) ∧
      IsPositiveOn β w ∧ ∀ τ ∈ S, ∀ β', B (fun t => γ (t + τ)) β' → ∃ hm : β'.m = β.m,
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ weightedPaths Y, ∀ p : Fin β.m → ℝ,
          pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ((1 - s) • β.ψ j +
            s • shift τ (β'.ψ (Fin.cast hm.symm j))) = 0 → p = 0) ∧
        IsPositiveOn β' fun j => shift (-τ) (w j)

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (hq : IsTame he u q)
  (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) (d : OrientationData he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)

include hq hN hγ

/-- **Signs exist and are unique**: the classes of a trajectory modulo gauge and translations in a
group have one sign, if the allowed borders orient the gauge transforms of the trajectory. -/
theorem OrientationData.existsUnique_isSignOf
    {B : (ℝ → BlownUp Y) → Border (ExtendedPath Y) (ExtendedPath Y) → Prop}
    (hB : ∀ γ β, B γ β → β.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y)
      (weightedPaths Y) (evalForms Y)) (S : AddSubgroup ℝ)
    (H : ∀ g ∈ gaugeGroup Y, IsOrientedBy he u q B S fun t => (γ t).gauge (e := e) he u g) :
    ∃! s, d.IsSignOf B a b {κ | ∃ s ∈ S, κ ∈ gaugeOrbit (e := e) he u fun t => γ (t + s)} s := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hca := (d.isOrientation a).1.1
  have hcb := (d.isOrientation b).1.1
  -- the member that starts at the representative
  obtain ⟨c₀, hc₀, h₀⟩ := hγ.2.2.2.1
  obtain ⟨g₀, hg₀, h⟩ := hc₀.exists_gauge hu0 (d.isOrientation a).1
  replace h₀ := h ▸ h₀.gauge hn hg₀ (fun t => (hγ.2.1 t).1) hc₀.1.1.1
  replace H := H g₀ hg₀
  have hS := equivalence_gauge (he := he) hu0 S
  have hγ₀ : ∃ s ∈ S, ∃ g ∈ gaugeGroup Y, (fun t => (γ t).gauge (e := e) he u g₀) =
      fun t => (γ (t + s)).gauge (e := e) he u g := ⟨0, S.zero_mem, g₀, hg₀, by simp⟩
  replace hγ := hγ.gauge hu hu0 hq hg₀
  obtain ⟨β, hβ, k, w, hw, hβw, H⟩ := H
  set γ₁ := fun t => (γ t).gauge (e := e) he u g₀
  obtain ⟨c₁, hc₁, h₁⟩ := hγ.2.2.2.2
  obtain ⟨h, hh, rfl⟩ := (d.isOrientation b).1.exists_gauge hu0 hc₁
  have hf := (d.isOrientation a).2
  have hg := isFraming_endOperator_gauge hu hu0 hq hh hcb.1 (d.isOrientation b).2
  obtain ⟨ς, hς⟩ := exists_isGluingSign hu hu0 hq hγ (hN _ hca) (hN _ hc₁.1) h₀ h₁ (hB _ β hβ)
    hf hg
  refine ⟨ς, ⟨γ₁, hγ₀, h, hh, h₀, h₁, β, hβ,
    ((orientsTrajectory hq d hγ h₀ hh h₁ (hB _ β hβ)).isTrajectorySign_iff
      (isLeastBorder_of_isPositiveOn hu hu0 hq hN hγ (hB _ β hβ) hw hβw)).2 hς⟩, ?_⟩
  -- any other member that does is a translate of this one
  rintro σ' ⟨γ', hγ', g', hg', h₀', h₁', β', hβ', hs'⟩
  obtain ⟨τ, hτ, k, hk, rfl⟩ := hS.trans (hS.symm hγ₀) hγ'
  have hmove {l : Filter ℝ} {c : BlownUp Y} (hl : Tendsto (fun t => t + τ) l l)
      (h : TendsToPoint e l γ₁ c) : TendsToPoint e l (fun t => γ₁ (t + τ)) c :=
    ⟨fun w ε hε => hl.eventually (h.1 w ε hε), h.2.1.comp hl, fun w ε hε =>
      hl.eventually (h.2.2 w ε hε)⟩
  obtain rfl : k = fun _ => 1 := by
    refine eq_of_gauge_eq (he := he) hu0 hca.1 hk (const_mem_gaugeGroup norm_one) ?_
    rw [BlownUp.gauge_one]
    exact ((hmove (tendsto_atBot_add_const_right _ τ tendsto_id) h₀).gauge hn hk
      (fun t => (hγ.2.1 _).1) hca.1.1).unique h₀'
  simp only [BlownUp.gauge_one] at h₁' hβ' hs'
  obtain rfl : g' = h := eq_of_gauge_eq (he := he) hu0 hcb.1 hg' hh
    (h₁'.unique (hmove (tendsto_atTop_add_const_right _ τ tendsto_id) h₁))
  obtain ⟨hm, hψ, hp⟩ := H τ hτ β' hβ'
  obtain ⟨h1, ⟨c, hc, h2⟩, -⟩ := isGluingSign_of_isPositiveOn hu hu0 hq hγ (hN _ hca)
    (hN _ hc₁.1) h₀ h₁ (hB _ _ hβ) (hB _ _ hβ') hf hg hm hψ hw hβw hp hς
  have hw' (j : Fin k) : shift (-τ) (w j) ∈ weightedPaths Y ∧
      pathOperator he u q (fun t => γ₁ (t + τ)) (fun _ => 0) (shift (-τ) (w j)) = 0 := by
    obtain ⟨v, hv, -⟩ := (arePaths_slowSections (he := he)).exists_move (-τ) ⟨w j, (hw j).1⟩
    refine ⟨hv ▸ v.2, ?_⟩
    rw [pathOperator_shift]
    simp only [neg_add_cancel_right, (hw j).2]
    rfl
  exact (((hs'.1.isTrajectorySign_iff (isLeastBorder_of_isPositiveOn hu hu0 hq hN
    (hγ.comp_add_const τ) (hB _ _ hβ') hw' hp)).1 hs').2.2 c ς hc h1 h2).symm

end MonopoleFloer
