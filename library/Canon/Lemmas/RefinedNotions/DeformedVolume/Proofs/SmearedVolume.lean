/-
The volume of a small simplex smeared over a cone metric.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.SmearedMass
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.SmearedValues

/-!
# The volume of a smeared simplex

A small simplex is smeared over a cone metric, and the vertices near the singular locus are moved
to the axes.  The sum of the volumes is then a fixed multiple of the volume of the simplex times the
volume of the metric, up to the part near the singular locus.

## Main results

* `RefinedNotions.abs_sum_straightVolume_sub_le`
-/

noncomputable section

open MeasureTheory Measure Set Metric
open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace Manifold3.GromovThurston
open Canon.UpperHalfSpace3 (lorentzPoint straightVolume hyperbolicMeasure)
open Hyperbolic.UpperHalfSpace (toOther)
open scoped MatrixGroups

namespace RefinedNotions

attribute [local instance] Canon.UpperHalfSpace3.borelSpecialLinear

variable {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N] {K : Set N}
  {S : CompleteStructure ↥Kᶜ} {h : IsLiftCover (coverMap S)}
  {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace} {r r₁ r₂ η d : ℝ}
  {cell : LiftedSpace h → Set (LiftedSpace h)} {F : Set (LiftedSpace h)}
  {x : Fin 4 → Canon.UpperHalfSpace3} {T : Finset (Fin 4 → LiftedSpace h)}

/-- **The volume of a smeared simplex.** -/
theorem abs_sum_straightVolume_sub_le (hc : IsCellCover S.Γ (depth h) r η cell)
    (hD : IsDevelopedSpace S.Γ (fun p : LiftedSpace h => toOther (dev p)) (depth h))
    (htop : (μHE[3] : Measure N) univ ≠ ⊤) (hη : 0 < η) (hd : 0 < d) (hdr : d + 2 * η < r)
    (hr : r + d + 3 * η ≤ r₁) (hr₂ : r₁ + d + 2 * η ≤ r₂)
    (hF : ∀ e, ∃! γ : S.Γ, γ • e ∈ F) (hx : ∀ i j, dist (x i) (x j) ≤ d)
    (hT : ∀ κ, κ ∈ T ↔ κ 0 ∈ F ∧ IsNearTuple cell (d + 2 * η) κ) {c : ℝ} (hc0 : 0 < c)
    (hhaar : ∀ (A : Set Canon.UpperHalfSpace3) (q : Canon.UpperHalfSpace3), MeasurableSet A →
      (haar : Measure SL(2, ℂ)).real {g | g • q ∈ A} = c * hyperbolicMeasure.real A)
    {V ε C : ℝ} (hV : 0 ≤ V) (hε : 0 ≤ ε) (hC₀ : 0 ≤ C)
    (hnear : ∀ (g : SL(2, ℂ)) (y : Fin 4 → Canon.UpperHalfSpace3),
      ((∀ i, dist (g • x i) (y i) ≤ η) → |straightVolume (fun i => lorentzPoint (y i)) - V| ≤ ε) ∧
      ((∀ i, dist (g • mirror x i) (y i) ≤ η) →
        |straightVolume (fun i => lorentzPoint (y i)) + V| ≤ ε))
    (hC : ∀ v : Fin 4 → Canon.UpperHalfSpace3, (∀ i j, dist (v i) (v j) ≤ d + 2 * η + 2 * r₂) →
      |straightVolume fun i => lorentzPoint (v i)| ≤ C)
    {a : LiftedSpace h → Hyperbolic.UpperHalfSpace} (ha : ∀ p, r₂ ≤ depth h p → a p = dev p)
    (ha' : ∀ p, dist (a p) (dev p) ≤ r₂)
    (ha₀ : ∀ u : Fin 3 → LiftedSpace h, (∀ i, depth h (u i) < r₂) →
      (∀ i j, dist (u i) (u j) ≤ r₂) →
        ¬ LinearIndependent ℝ fun i => lorentzPoint (toOther (a (u i)))) :
    |∑ κ ∈ T, (cellWeight (fun e => (fun p : LiftedSpace h => toOther (dev p)) '' cell e) x κ -
        cellWeight (fun e => (fun p : LiftedSpace h => toOther (dev p)) '' cell e) (mirror x) κ) *
          straightVolume (fun i => lorentzPoint (toOther (a (κ i)))) -
      2 * c * V * (μHE[3] : Measure N).real Kᶜ| ≤
    2 * c * (ε * (μHE[3] : Measure N).real Kᶜ +
      (C + V) * (μHE[3] : Measure N).real (shell h (Iio (r₂ + 2 * (d + 2 * η))))) := by
  classical
  set R := d + 2 * η with hR
  set D : LiftedSpace h → Canon.UpperHalfSpace3 := fun p => toOther (dev p)
  obtain ⟨A, hA⟩ : ∃ A : Set (LiftedSpace h), ∀ e, e ∈ A ↔ r₂ + R ≤ depth h e :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (LiftedSpace h), ∀ e, e ∈ Z ↔ r₂ - R ≤ depth h e ∧
    depth h e < r₂ + R := ⟨_, fun _ => Iff.rfl⟩
  set v := (μHE[3] : Measure N).real Kᶜ
  set g := (μHE[3] : Measure N).real (shell h (Iio (r₂ + 2 * R)))
  have hηr : η ≤ r := by linarith
  have hdepth : ∀ κ ∈ T, ∀ i j, depth h (κ i) ≤ depth h (κ j) + R := fun κ hκ i j =>
    (hD.le_add_dist _ _).trans (add_le_add_right (((hT κ).1 hκ).2.2 i j) _)
  have hcell : ∀ {p e : LiftedSpace h}, p ∈ cell e →
      depth h p < depth h e + η ∧ depth h e < depth h p + η := fun {p e} hp => by
    have h1 := hc.dist_lt hp
    have h2 := hD.le_add_dist p e
    have h3 := hD.le_add_dist e p
    rw [dist_comm] at h3
    exact ⟨by linarith, by linarith⟩
  have key := hc.abs_sum_mul_sub_le hD (by linarith) hηr hr hF hx hT hhaar (A := A) (Z := Z)
    (fun γ e => by rw [hA, hA, hD.smul_eq]) (fun γ e => by rw [hZ, hZ, hD.smul_eq])
    (fun e he => le_trans (by linarith) ((hA e).1 he))
    (fun e he => le_trans (by linarith) ((hZ e).1 he).1) hC₀ (V := V) (ε := ε)
    (Ψ := fun κ => straightVolume fun i => lorentzPoint (toOther (a (κ i))))
    (fun κ hκ hκA => ?_) (fun κ hκ _ _ => ?_) fun κ hκ hκA hκZ => ?_
  · have hfin : ∀ B : Set N, (μHE[3] : Measure N) B ≠ ⊤ := fun B =>
      measure_ne_top_of_subset (subset_univ B) htop
    set μA := ∑ e ∈ (hc.finite_fundamental hF).toFinset with e ∈ A,
      hyperbolicMeasure.real (D '' cell e)
    set μZ := ∑ e ∈ (hc.finite_fundamental hF).toFinset with e ∈ Z,
      hyperbolicMeasure.real (D '' cell e)
    have h1 : μA ≤ v := by
      have h2 := hc.sum_measure_le hD hηr hF (B := A) (P := univ) (fun e _ => subset_univ _)
        (hfin _)
      rwa [image_univ, show range (base : LiftedSpace h → N) = Kᶜ from range_coverMap S] at h2
    have h2 : μZ ≤ g := hc.sum_measure_le hD hηr hF (B := Z)
      (P := {p | depth h p ∈ Iio (r₂ + 2 * R)}) (fun e he p hp =>
        (hcell hp).1.trans (by linarith [((hZ e).1 he).2])) (hfin _)
    have h3 : v ≤ μA + g := by
      refine le_trans ?_ (add_le_add_left (hc.le_sum_measure hD hηr hF (B := A)
        (P := {p | r₂ + 2 * R ≤ depth h p}) (fun γ e => by rw [hA, hA, hD.smul_eq])
          fun p hp => ?_) _)
      · refine le_trans (measureReal_mono ?_ (hfin _)) (measureReal_union_le _ _)
        rw [← range_coverMap S]
        rintro _ ⟨p, rfl⟩
        rcases lt_or_ge (depth h p) (r₂ + 2 * R) with hp | hp
        exacts [Or.inr ⟨p, hp, rfl⟩, Or.inl ⟨p, hp, rfl⟩]
      · have hp' : r₂ + 2 * R ≤ depth h p := hp
        obtain ⟨e, he⟩ := hc.exists_mem p (by linarith)
        exact ⟨e, (hA e).2 (by linarith [(hcell he).1]), he⟩
    have h4 : |2 * c * V * μA - 2 * c * V * v| ≤ 2 * c * (V * g) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hV) (by positivity)
      rw [abs_le]
      constructor <;> linarith
    refine (abs_sub_le _ (2 * c * V * μA) _).trans ((add_le_add key h4).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hε, mul_le_mul_of_nonneg_left h2 hC₀]
  · have h1 : ∀ i, a (κ i) = dev (κ i) := fun i =>
      ha _ (by linarith [hdepth κ hκ 0 i, (hA _).1 hκA])
    simp only [h1]
    refine ⟨fun hw => ?_, fun hw => ?_⟩ <;>
    obtain ⟨g, hg⟩ := hc.exists_dist_lt hD hηr hw
    exacts [(hnear g _).1 fun i => (hg i).le, (hnear g _).2 fun i => (hg i).le]
  · refine hC _ fun i j => ?_
    rw [toOther.dist_eq]
    have h1 : dist (dev (κ i)) (dev (κ j)) ≤ R := by
      have h2 := ((hT κ).1 hκ).2.2 i j
      refine (hD.dist_apply (e := κ j) (h2.trans_lt ?_) ?_).trans_le h2
      · exact hdr.trans_le (hc.le_of_nonempty _ (((hT κ).1 hκ).2.1 j))
      · rw [dist_self]
        exact hD.pos _
    have h2 := dist_triangle4 (a (κ i)) (dev (κ i)) (dev (κ j)) (a (κ j))
    have h3 := ha' (κ j)
    rw [dist_comm] at h3
    linarith [ha' (κ i)]
  · have h1 : depth h (κ 0) < r₂ - R := not_le.1 fun h1 =>
      hκZ ((hZ _).2 ⟨h1, not_le.1 fun h2 => hκA ((hA _).2 h2)⟩)
    have h2 : ∀ i, depth h (κ i) < r₂ := fun i => by linarith [hdepth κ hκ i 0]
    exact straightVolume_eq_zero fun hli => ha₀ (fun i => κ i.castSucc) (fun i => h2 _)
      (fun i j => (((hT κ).1 hκ).2.2 _ _).trans (by linarith))
      (hli.comp (Fin.castSucc : Fin 3 → Fin 4) (Fin.castSucc_injective 3))

end RefinedNotions
