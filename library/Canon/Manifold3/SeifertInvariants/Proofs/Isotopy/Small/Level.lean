/-
The image of an exceptional fibre goes into a regular level of the sweep-out.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Common
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ExtremumArc
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Blocks
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Loop
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Outermost
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Settle
import Canon.Lemmas.SimplyConnectedFour.Proofs.Boundary.Smoothing
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Assembly

/-!
# A fibre in a level

A core of the blocks with a band of index its multiplicity is carried by a diffeomorphism isotopic
to the given homeomorphism, and put in general position for the height by an isotopy. A placement
of least width is improved only by going into a regular level, so the image of the core is
isotopic into one, given the configurations of the band without a returning arc: a common end of
two arcs and a bypass round a whole period improve it, and the count of the faces of a level with
spanning arcs excludes the last.

## Main definitions

* `Manifold3.SeifertIsotopy.regularLevels`
* `Manifold3.SeifertIsotopy.IsPlaced`

## Main results

* `Manifold3.SeifertIsotopy.isImprovable_of_returns`
* `Manifold3.SeifertIsotopy.exists_isotopic_core_level`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- The regular levels of the sweep-out. -/
def regularLevels (ε : ℝ) : Set ℝ :=
  {t | t ∈ Ioo (-6 : ℝ) 6 ∧ t ≠ SeifertBlocks.Sweep.lowSaddle ε ∧
    t ≠ SeifertBlocks.Sweep.highSaddle ε}

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b} {ε : ℝ}

/-- A knot and band in general position for the height, the band being critical for it at none of
the levels between the circles of minima and maxima. -/
structure IsPlaced (B : SeifertBlocks o α β a b) (ε : ℝ) (γ : ℝ → M) (n : ℕ) (A : ℝ × ℝ → M) :
    Prop where
  band : IsBandMap γ n A
  position : IsGeneralPosition (B.height ε) γ A
  crossing : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) (A z) = 0 →
    B.height ε (A z) ∉ Ioo (-6 : ℝ) 6

omit [T2Space M] [ConnectedSpace M] in
/-- A knot in general position has its heights strictly between those of the extreme cores. -/
theorem range_height_subset (hs : B.IsSweep ε) {γ : ℝ → M} {n : ℕ} {A : ℝ × ℝ → M}
    (hP : IsPlaced B ε γ n A) : range (B.height ε ∘ γ) ⊆ Ioo (-6 : ℝ) 6 := by
  rintro _ ⟨r, rfl⟩
  obtain ⟨hI, hlo, hhi⟩ := hs.range_bounds (γ r)
  have hne : ∀ j t, B.torus j (t, 0) ≠ γ r := fun j t he =>
    hP.position.knot_regular r ((hs.mfderiv_eq_zero_iff _).2 (Or.inl ⟨j, t, he⟩))
  refine ⟨hI.1.lt_of_ne fun he => ?_, hI.2.lt_of_ne fun he => ?_⟩
  · obtain ⟨t, ht⟩ := hlo he.symm
    exact hne 0 t ht
  · obtain ⟨t, ht | ht⟩ := hhi he
    exacts [hne 1 t ht, hne 2 t ht]

omit [T2Space M] [ConnectedSpace M] in
/-- **The count excludes levels with spanning arcs only**: if some arc of the band returns at each
regular level that the knot meets, then the low and the high arcs are not apart. -/
theorem isImprovable_of_returns (hs : B.IsSweep ε) (i : Fin 3) {A₀ : ℝ × ℝ → M}
    {Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hP : IsPlaced B ε (Ψ ∘ B.coreCurve i) (β i).natAbs (Ψ ∘ A₀))
    (hcount : ∀ t ∈ regularLevels ε, t ∈ range (B.height ε ∘ Ψ ∘ B.coreCurve i) →
      IsRegularLevel (B.height ε ∘ Ψ ∘ A₀) t →
      ∃ w, IsBandArc (B.height ε ∘ Ψ ∘ A₀) t w ∧ (w (-1)).1 = (w 1).1) :
    ∀ t₀ v w t₁, t₀ < v → v < w → w < t₁ →
      HasLowArc (B.height ε ∘ Ψ ∘ A₀) ((β i).natAbs : ℝ)⁻¹ t₀ →
      HasLowArc (fun z => -(B.height ε ∘ Ψ ∘ A₀) z) ((β i).natAbs : ℝ)⁻¹ (-t₁) →
      (∀ t ∈ Icc t₀ t₁, t < v ∨ w < t →
        t ∈ regularLevels ε ∧ IsRegularLevel (B.height ε ∘ Ψ ∘ A₀) t) →
      (∀ t ∈ Ioo v w, t ∈ regularLevels ε → IsRegularLevel (B.height ε ∘ Ψ ∘ A₀) t →
        ¬HasLowArc (B.height ε ∘ Ψ ∘ A₀) ((β i).natAbs : ℝ)⁻¹ t ∧
          ¬HasLowArc (fun z => -(B.height ε ∘ Ψ ∘ A₀) z) ((β i).natAbs : ℝ)⁻¹ (-t)) →
      IsImprovable (B.height ε) (Ψ ∘ B.coreCurve i) (regularLevels ε) := by
  have hh := B.contMDiff_height ε
  set γ := Ψ ∘ B.coreCurve i
  set A := Ψ ∘ A₀
  have hrange := range_height_subset hs hP
  intro t₀ v w t₁ h₀v hvw hw₁ hL hH _ hnone
  -- between the extreme events some level would have spanning arcs only
  obtain ⟨t, ht, htX⟩ := (Ioo_infinite hvw).exists_notMem_finset
    ((hP.band.finite_eventValues hh hP.position).1.union (Set.toFinite
      ({SeifertBlocks.Sweep.lowSaddle ε, SeifertBlocks.Sweep.highSaddle ε} : Set ℝ))).toFinset
  simp only [Set.Finite.mem_toFinset, mem_union, mem_insert_iff, mem_singleton_iff, not_or]
    at htX
  obtain ⟨e, P, Q, u, hu, -⟩ := hL
  obtain ⟨e', P', Q', u', hu', -⟩ := hH
  obtain ⟨μ, hμ⟩ := hP.band.exists_edge_height hh hu.abs_edge
  obtain ⟨μ', hμ'⟩ := hP.band.exists_edge_height hh hu'.abs_edge
  have htr : t ∈ range (B.height ε ∘ γ) :=
    ((isPreconnected_range (hh.continuous.comp hP.band.knot_smooth.continuous)).ordConnected).out
      ⟨_, (hμ P).1.symm.trans hu.apply_ends.1⟩
      ⟨_, (hμ' P').1.symm.trans (neg_injective hu'.apply_ends.1)⟩
      ⟨(h₀v.trans ht.1).le, (ht.2.trans hw₁).le⟩
  have htU : t ∈ regularLevels ε := ⟨hrange htr, htX.2⟩
  have htreg := hP.band.isRegularLevel_of_notMem hh htX.1
  obtain ⟨u, hu, hret⟩ := hcount t htU htr htreg
  have hper : ∀ e θ : ℝ, |e| = 1 → (B.height ε ∘ A) (e, θ + ((β i).natAbs : ℝ)⁻¹) =
      (B.height ε ∘ A) (e, θ) := fun e θ he => by
    obtain ⟨ν, hν⟩ := hP.band.exists_edge_height hh he
    rw [(hν _).1, (hν θ).1]
    have hn : ((β i).natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hP.band.two_le; omega)
    rw [show (θ + ((β i).natAbs : ℝ)⁻¹ - ν) * ((β i).natAbs : ℝ) =
      (θ - ν) * ((β i).natAbs : ℝ) + 1 by field_simp; ring]
    exact (hP.band.knot_period.comp (B.height ε)) _
  obtain ⟨d, P'', Q'', z, hlt, hz | hz⟩ := IsBandArc.exists_isSideArc htreg
    (inv_pos.2 (Nat.cast_pos.2 (by have := hP.band.two_le; omega))) hper hu hret
  · exact absurd ⟨d, P'', Q'', z, hz, by linarith⟩ (hnone t ht htU htreg).1
  · exact absurd ⟨d, P'', Q'', z, hz, by linarith⟩ (hnone t ht htU htreg).2

omit [ConnectedSpace M] in
/-- **The image of a core goes into a regular level**, given the exceptional
configuration: low and high arcs apart with spanning arcs only between them. -/
theorem exists_isotopic_core_level (hs : B.IsSweep ε) (f : M ≃ₜ M) (i : Fin 3)
    {A₀ : ℝ × ℝ → M} (hA₀ : IsBandMap (B.coreCurve i) (β i).natAbs A₀)
    (hspanning : ∀ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ Ψ.toHomeomorph f →
      IsPlaced B ε (Ψ ∘ B.coreCurve i) (β i).natAbs (Ψ ∘ A₀) →
      ∀ t₀ v w t₁, t₀ < v → v < w → w < t₁ →
      HasLowArc (B.height ε ∘ Ψ ∘ A₀) ((β i).natAbs : ℝ)⁻¹ t₀ →
      HasLowArc (fun z => -(B.height ε ∘ Ψ ∘ A₀) z) ((β i).natAbs : ℝ)⁻¹ (-t₁) →
      (∀ t ∈ Icc t₀ t₁, t < v ∨ w < t →
        t ∈ regularLevels ε ∧ IsRegularLevel (B.height ε ∘ Ψ ∘ A₀) t) →
      (∀ t ∈ Ioo v w, t ∈ regularLevels ε → IsRegularLevel (B.height ε ∘ Ψ ∘ A₀) t →
        ¬HasLowArc (B.height ε ∘ Ψ ∘ A₀) ((β i).natAbs : ℝ)⁻¹ t ∧
          ¬HasLowArc (fun z => -(B.height ε ∘ Ψ ∘ A₀) z) ((β i).natAbs : ℝ)⁻¹ (-t)) →
      IsImprovable (B.height ε) (Ψ ∘ B.coreCurve i) (regularLevels ε)) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
      ∃ t ∈ Ioo (-6 : ℝ) 6, t ≠ SeifertBlocks.Sweep.lowSaddle ε ∧
        t ≠ SeifertBlocks.Sweep.highSaddle ε ∧ k '' (f '' coreSet B i) ⊆ B.height ε ⁻¹' {t} := by
  classical
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hcomp : ∀ {Ψ T : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}, Homeomorph.IsotopicThrough ⊤ Ψ.toHomeomorph f →
      Homeomorph.IsotopicThrough ⊤ T.toHomeomorph 1 →
      Homeomorph.IsotopicThrough ⊤ (Ψ.trans T).toHomeomorph f := fun {Ψ T} hΨ hT => by
    have h := hT.mul hΨ
    rw [one_mul] at h
    exact h
  have hcore : ∀ j t x, B.coreCurve j t = x → B.height ε x ∉ Ioo (-6 : ℝ) 6 := by
    rintro j t x rfl
    rw [SeifertBlocks.coreCurve, B.height_core]
    fin_cases j <;> simp [SeifertBlocks.coreValue]
  let W : Set ℕ := {n | ∃ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ Ψ.toHomeomorph f ∧
    IsPlaced B ε (Ψ ∘ B.coreCurve i) (β i).natAbs (Ψ ∘ A₀) ∧
    pairWidth (B.height ε ∘ Ψ ∘ B.coreCurve i) = n}
  have hW : W.Nonempty := by
    obtain ⟨Φ, hΦ⟩ := SimplyConnectedFour.exists_diffeomorph_isotopicB f
    obtain ⟨T, hT, hT0, hB, hG, hc⟩ := hs.exists_isGeneralPosition (hA₀.comp_diffeomorph Φ)
    refine ⟨_, Φ.trans (T 1), hcomp ((Sphere.isotopicThrough_top_iff).2 hΦ)
      (isotopicThrough_one_of_family hT hT0), ⟨hB, hG, fun z hz h0 => ?_⟩, rfl⟩
    obtain ⟨-, j, t, he, -⟩ := hc z hz h0
    exact hcore j t _ he
  obtain ⟨Ψ, hΨ, hP, hwidth⟩ := Nat.find_spec hW
  set γ := Ψ ∘ B.coreCurve i
  set A := Ψ ∘ A₀
  have hh := B.contMDiff_height ε
  have hrange := range_height_subset hs hP
  have hU : (range (B.height ε ∘ γ) \ regularLevels ε).Finite := by
    refine (Set.toFinite ({SeifertBlocks.Sweep.lowSaddle ε, SeifertBlocks.Sweep.highSaddle ε} :
      Set ℝ)).subset fun t ht => ?_
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    exact ht.2 ⟨hrange ht.1, hne⟩
  -- a bypass round a whole period puts the knot into a regular level
  have hloop : ∀ t₀ t₁ e P Q P' Q' w w', t₀ < t₁ →
      IsSideArc (B.height ε ∘ A) t₀ e P Q w →
      IsSideArc (fun z => -(B.height ε ∘ A) z) (-t₁) e P' Q' w' →
      (IsBypassed (B.height ε ∘ A) ((β i).natAbs : ℝ)⁻¹ e P Q P' Q' ∧
          StrictAntiOn (fun θ => B.height ε (A (e, θ)))
            (Icc Q' (P + ((β i).natAbs : ℝ)⁻¹)) ∨
        IsBypassed (fun z => -(B.height ε ∘ A) z) ((β i).natAbs : ℝ)⁻¹ e P' Q' P Q ∧
          StrictAntiOn (fun θ => -B.height ε (A (e, θ)))
            (Icc Q (P' + ((β i).natAbs : ℝ)⁻¹))) →
      IsImprovable (B.height ε) γ (regularLevels ε) := by
    intro t₀ t₁ e P Q P' Q' w w' _ hw _ hby
    have hkey : ∃ v ∈ range (B.height ε ∘ γ), ∀ᶠ t in 𝓝 v, ∃ T : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
        Homeomorph.IsotopicThrough ⊤ T.toHomeomorph 1 ∧
          range (T ∘ γ) ⊆ B.height ε ⁻¹' {t} := by
      rcases hby with ⟨hb, hspan⟩ | ⟨hb, hspan⟩
      · exact hP.band.exists_eventually_isotopic_level o hh
          (fun z hz hI h0 => hP.crossing z hz h0 (hrange hI)) hP.position.knot_morse hw.abs_edge hb
          hspan
      have hd : deriv ((fun x => -B.height ε x) ∘ γ) = fun s => -deriv (B.height ε ∘ γ) s :=
        funext fun s => deriv.neg
      obtain ⟨v, ⟨s, hs'⟩, hv⟩ := hP.band.exists_eventually_isotopic_level
        (h := fun x => -B.height ε x) o hh.neg
        (fun z hz ⟨s, hs'⟩ h0 => hP.crossing z hz
          (neg_eq_zero.1 (mfderiv_neg.symm.trans h0)) (hrange ⟨s, neg_injective hs'⟩))
        (fun s h0 => by
          rw [hd] at h0 ⊢
          show deriv (fun r => -deriv (B.height ε ∘ γ) r) s ≠ 0
          rw [deriv.fun_neg]
          exact neg_ne_zero.2 (hP.position.knot_morse s (neg_eq_zero.1 h0)))
        hw.abs_edge hb hspan
      refine ⟨-v, ⟨s, by simp [← hs']⟩, ?_⟩
      have hneg : Tendsto (fun t : ℝ => -t) (𝓝 (-v)) (𝓝 v) := by
        simpa using continuous_neg.tendsto (-v)
      filter_upwards [hneg.eventually hv] with t ⟨T, hT, hTt⟩
      exact ⟨T, hT, fun x hx => neg_injective (hTt hx)⟩
    obtain ⟨v, hv, hev⟩ := hkey
    have hlow : ∀ c : ℝ, ∀ᶠ t in 𝓝[≠] v, t ≠ c := fun c => by
      rcases eq_or_ne v c with rfl | hne
      · exact eventually_mem_nhdsWithin
      · exact (eventually_ne_nhds hne).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨T, hT, hTt⟩, htI, ht₁, ht₂⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
          ((isOpen_Ioo.eventually_mem (hrange hv)))).and
        ((hlow (SeifertBlocks.Sweep.lowSaddle ε)).and
          (hlow (SeifertBlocks.Sweep.highSaddle ε))))).exists
    exact ⟨T, hT, Or.inr ⟨t, ⟨htI, ht₁, ht₂⟩, hTt⟩⟩
  have hcommon : ∀ t ∈ regularLevels ε, IsRegularLevel (B.height ε ∘ A) t →
      ∀ e e' μ μ' P Q P' Q' w w', (∀ u : ℝ, A (e, ((β i).natAbs : ℝ)⁻¹ * u + μ) = γ u) →
      (∀ u : ℝ, A (e', ((β i).natAbs : ℝ)⁻¹ * u + μ') = γ u) →
      IsSideArc (B.height ε ∘ A) t e (((β i).natAbs : ℝ)⁻¹ * P + μ)
        (((β i).natAbs : ℝ)⁻¹ * Q + μ) w →
      IsSideArc (fun z => -(B.height ε ∘ A) z) (-t) e' (((β i).natAbs : ℝ)⁻¹ * P' + μ')
        (((β i).natAbs : ℝ)⁻¹ * Q' + μ') w' →
      Q < P + 1 → Q' < P' + 1 → ∀ x ∈ Icc P Q, ∀ y ∈ Icc P' Q', ∀ k : ℤ, x = y + k →
      IsImprovable (B.height ε) γ (regularLevels ε) :=
    fun t ht hreg e e' μ μ' P Q P' Q' w w' hμ hμ' hlow hhigh hQ hQ' x hx y hy k hk =>
      isImprovable_of_common_end o hh hP.band (hP.band.finite_eventValues hh hP.position).2
        hP.position.knot_regular ht (fun z hz he h0 => hP.crossing z hz h0 (he ▸ ht.1)) hreg hμ hμ'
        hlow hhigh hQ hQ' hx hy hk
  obtain ⟨T, hT, ⟨hfin, hlt, hnc⟩ | ⟨t, ht, hTt⟩⟩ := isImprovable_of_isGeneralPosition hh hP.band
    hP.position o hcommon (fun z hz hI h0 => hP.crossing z hz h0 (hrange hI)) hU
    (fun _ => eventually_hasLowArc_of_isLocalMin hh hP.band hP.position)
    (fun _ => eventually_hasLowArc_of_isLocalMax hh hP.band hP.position) hloop
    (hspanning Ψ hΨ hP)
  · obtain ⟨hcrit, hval⟩ := hs.criticalSet_cores
    obtain ⟨T', hT', hB', hav, hG', hle⟩ := exists_settled hh (hP.band.comp_diffeomorph T) hnc hfin
      (fun j => B.contMDiff_coreCurve j)
      (S := {B.pants (0, SeifertBlocks.Sweep.saddle),
        B.pants (Real.pi, SeifertBlocks.Sweep.saddle)})
      (fun x hx => hcrit x hx _ (by simp) (by simp)) hval
      fun j t ψ hψ z hz _ htr u hu => B.nondegenerate_of_isTransverseMeeting ε hψ hz htr hu
    refine absurd (hle.trans_lt hlt) (hwidth ▸ not_lt.2 (Nat.find_min' hW
      ⟨(Ψ.trans T).trans T', hcomp (hcomp hΨ hT) hT', ⟨hB', hG', fun z hz h0 => ?_⟩, rfl⟩))
    obtain ⟨-, -, j, t, he, -⟩ := hav.band_crossing z hz h0
    exact hcore j t _ he
  · refine ⟨T.toHomeomorph * (Ψ.toHomeomorph * f⁻¹), ?_, t, ht.1, ht.2.1, ht.2.2, ?_⟩
    · have h1 : Homeomorph.IsotopicThrough ⊤ (Ψ.toHomeomorph * f⁻¹) 1 := by
        simpa using hΨ.mul (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top f⁻¹))
      exact hT.mul_one h1
    · rintro _ ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, rfl⟩
      refine hTt ⟨r / (2 * Real.pi), ?_⟩
      show T (Ψ (B.coreCurve i _)) = T (Ψ (f.symm (f _)))
      rw [Homeomorph.symm_apply_apply, SeifertBlocks.coreCurve]
      congr 4
      field_simp

end Manifold3.SeifertIsotopy

end
