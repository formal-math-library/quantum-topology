/-
A pair of pants with a chosen hole at the origin, and the isotopy across it once that is filled.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.MOV.PlaneExchange
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.FloerAnalysis.Moves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Charts of a handleslide

The three boundary circles of the round pair of pants are interchanged by the reflection at the
point `1 / 2` and by an inversion, so each of them can be moved to the hole at the origin.  When
that hole is filled, the other two circles bound a round ring, across which one goes to the other
through round circles.

## Main results

* `Sutured.Slides.exists_slideChart`: the chart with a chosen hole at the origin.
* `Sutured.Slides.exists_nestedIsotopy`: the isotopy across the ring.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric FloerAnalysis

noncomputable section

namespace Sutured.Slides

/-- The part of a round disc about `o` outside the quarter disc about the origin and the disc
about `w`. -/
private def ringWithHole (o w : ℂ) (R r : ℝ) : Set ℂ :=
  {z | ‖z - o‖ ≤ R ∧ 1 / 4 ≤ ‖z‖ ∧ r ≤ ‖z - w‖}

/-- Of two triples with one common member the other members agree. -/
private theorem pair_eq_of_triple {α : Type*} {X Y Z B C : α} (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) (h : ({X, Y, Z} : Set α) = {X, B, C}) : ({Y, Z} : Set α) = {B, C} := by
  have hY : Y = B ∨ Y = C := by
    rcases h.subset (show Y ∈ ({X, Y, Z} : Set α) by simp) with e | e | e
    exacts [absurd e hXY.symm, Or.inl e, Or.inr e]
  have hZ : Z = B ∨ Z = C := by
    rcases h.subset (show Z ∈ ({X, Y, Z} : Set α) by simp) with e | e | e
    exacts [absurd e hXZ.symm, Or.inl e, Or.inr e]
  rcases hY with rfl | rfl <;> rcases hZ with rfl | rfl
  exacts [absurd rfl hYZ, rfl, pair_comm _ _, absurd rfl hYZ]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **A chart with the chosen hole at the origin.** -/
theorem exists_slideChart {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U)
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hPd : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) {A B C : Set S}
    (hbd : ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} : Set (Set S)) =
      {A, B, C}) {Z : Set S} (hdis : Disjoint (P '' Manifold3.discWithHoles 2) Z) :
    ∃ (U' : Set ℂ) (P' : ℂ → S) (o w : ℂ) (R r : ℝ), IsOpen U' ∧ InjOn P' U' ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P' U' ∧
      (∀ z ∈ U', Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P' z)) ∧ 0 < r ∧ ‖w - o‖ + r < R ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖z - o‖ < R ∧ r < ‖z - w‖) ∧
      {z | ‖z - o‖ ≤ R ∧ 1 / 4 ≤ ‖z‖ ∧ r ≤ ‖z - w‖} ⊆ U' ∧
      Disjoint (P' '' {z | ‖z - o‖ ≤ R ∧ 1 / 4 ≤ ‖z‖ ∧ r ≤ ‖z - w‖}) Z ∧
      P' '' sphere 0 (1 / 4) = A ∧
      ({P' '' sphere o R, P' '' sphere w r} : Set (Set S)) = {B, C} := by
  -- a change of coordinates that is its own inverse
  have key : ∀ (m : ℂ → ℂ) (D : Set ℂ) (o w : ℂ) (R r : ℝ), IsOpen D →
      (∀ z ∈ D, ContDiffAt ℝ ∞ m z) → (∀ z ∈ D, m z ∈ D ∧ m (m z) = z) →
      MapsTo m (ringWithHole o w R r) (Manifold3.discWithHoles 2) → ringWithHole o w R r ⊆ D →
      0 < r → ‖w - o‖ + r < R → (∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖z - o‖ < R ∧ r < ‖z - w‖) →
      P '' (m '' sphere 0 (1 / 4)) = A →
      ({P '' (m '' sphere o R), P '' (m '' sphere w r)} : Set (Set S)) = {B, C} →
      ∃ (U' : Set ℂ) (P' : ℂ → S) (o w : ℂ) (R r : ℝ), IsOpen U' ∧ InjOn P' U' ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P' U' ∧
        (∀ z ∈ U', Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P' z)) ∧ 0 < r ∧ ‖w - o‖ + r < R ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖z - o‖ < R ∧ r < ‖z - w‖) ∧ ringWithHole o w R r ⊆ U' ∧
        Disjoint (P' '' ringWithHole o w R r) Z ∧ P' '' sphere 0 (1 / 4) = A ∧
        ({P' '' sphere o R, P' '' sphere w r} : Set (Set S)) = {B, C} := by
    intro m D o w R r hD hm hmm hmap hRD hr hwo hball hA hBC
    have hU' : IsOpen (D ∩ m ⁻¹' U) :=
      ContinuousOn.isOpen_inter_preimage (fun z hz => (hm z hz).continuousAt.continuousWithinAt)
        hD hU
    refine ⟨D ∩ m ⁻¹' U, P ∘ m, o, w, R, r, hU', fun x hx y hy he => ?_, fun z hz => ?_,
      fun z hz => ?_, hr, hwo, hball, fun z hz => ⟨hRD hz, hsub (hmap hz)⟩, ?_,
      by rw [image_comp]; exact hA, by rw [image_comp, image_comp]; exact hBC⟩
    · rw [← (hmm x hx.1).2, ← (hmm y hy.1).2, hinj hx.2 hy.2 he]
    · exact ((hP.contMDiffAt (hU.mem_nhds hz.2)).comp z
        (hm z hz.1).contMDiffAt).contMDiffWithinAt
    · have hinv : m ∘ m =ᶠ[𝓝 z] id :=
        eventually_of_mem (hD.mem_nhds hz.1) fun y hy => (hmm y hy).2
      have h0 : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (m ∘ m) z) := by
        rw [hinv.mfderiv_eq, mfderiv_id]; exact fun _ _ h => h
      rw [mfderiv_comp z ((hm _ (hmm z hz.1).1).contMDiffAt.mdifferentiableAt (by simp))
        ((hm z hz.1).contMDiffAt.mdifferentiableAt (by simp))] at h0
      rw [mfderiv_comp z ((hP.contMDiffAt (hU.mem_nhds hz.2)).mdifferentiableAt (by simp))
        ((hm z hz.1).contMDiffAt.mdifferentiableAt (by simp))]
      exact (hPd _ hz.2).comp
        (Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) m (m z)) h0)
    · rw [image_comp]
      exact hdis.mono_left (image_mono hmap.image_subset)
  have hinvol : ∀ {m : ℂ → ℂ} {D T T' : Set ℂ}, (∀ z ∈ D, m z ∈ D ∧ m (m z) = z) → T ⊆ D →
      T' ⊆ D → MapsTo m T T' → MapsTo m T' T → m '' T = T' := fun hmm _ hT' h1 h2 =>
    h1.image_subset.antisymm fun y hy => ⟨_, h2 hy, (hmm y (hT' hy)).2⟩
  -- the three circles are different
  have hne : ∀ {T T' : Set ℂ} {x : ℂ}, x ∈ T → T ⊆ Manifold3.discWithHoles 2 →
      T' ⊆ Manifold3.discWithHoles 2 → x ∉ T' → P '' T ≠ P '' T' := fun hx hT hT' hx' e => by
    obtain ⟨y, hy, he⟩ := e.subset (mem_image_of_mem P hx)
    exact hx' (hinj (hsub (hT' hy)) (hsub (hT hx)) he ▸ hy)
  have h3sub : sphere (0 : ℂ) 3 ⊆ Manifold3.discWithHoles 2 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    exact mem_discWithHoles_two.2 ⟨hz.le, by linarith, by linarith⟩
  have h0sub : sphere (0 : ℂ) (1 / 4) ⊆ Manifold3.discWithHoles 2 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have := one_sub_norm_sub_one_le z
    exact mem_discWithHoles_two.2 ⟨by linarith, hz.ge, by linarith⟩
  have h1sub : sphere (1 : ℂ) (1 / 4) ⊆ Manifold3.discWithHoles 2 := fun z hz => by
    rw [mem_sphere_iff_norm] at hz
    have := one_sub_norm_sub_one_le z
    have := norm_le_norm_sub_add z 1
    rw [norm_one] at this
    exact mem_discWithHoles_two.2 ⟨by linarith, by linarith, hz.ge⟩
  have h30 : P '' sphere 0 3 ≠ P '' sphere 0 (1 / 4) :=
    hne (x := (3 : ℂ)) (by simp) h3sub h0sub (by norm_num)
  have h31 : P '' sphere 0 3 ≠ P '' sphere 1 (1 / 4) :=
    hne (x := (3 : ℂ)) (by simp) h3sub h1sub (by norm_num [mem_sphere_iff_norm])
  have h01 : P '' sphere 0 (1 / 4) ≠ P '' sphere 1 (1 / 4) :=
    hne (x := (1 / 4 : ℂ)) (by norm_num) h0sub h1sub (by norm_num [mem_sphere_iff_norm])
  rcases hbd.symm.subset (show A ∈ ({A, B, C} : Set (Set S)) by simp) with hA | hA | hA
  · -- the outer circle comes to the origin by an inversion
    subst hA
    set m : ℂ → ℂ := fun z => (3 / 4 : ℂ) / z
    have hmm : ∀ z ∈ ({0}ᶜ : Set ℂ), m z ∈ ({0}ᶜ : Set ℂ) ∧ m (m z) = z := fun z hz => by
      have hz' : z ≠ 0 := hz
      exact ⟨div_ne_zero (by norm_num) hz', by simp only [m]; field_simp⟩
    have hn : ∀ z, ‖m z‖ = 3 / 4 / ‖z‖ := fun z => by simp [m]
    have h1 : ∀ z, z ≠ 0 → (1 / 5 ≤ ‖z - 4 / 5‖ ↔ 1 / 4 ≤ ‖m z - 1‖) ∧
        (1 / 5 = ‖z - 4 / 5‖ ↔ 1 / 4 = ‖m z - 1‖) := fun z hz => by
      have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz
      have e1 : ‖m z - 1‖ = ‖3 / 4 - z‖ / ‖z‖ := by
        rw [← norm_div]; congr 1; simp only [m]; field_simp
      have e2 : (4 * ‖3 / 4 - z‖) ^ 2 - ‖z‖ ^ 2 = 15 * (‖z - 4 / 5‖ ^ 2 - (1 / 5) ^ 2) := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
        simp [Complex.normSq_apply]
        ring
      rw [e1, le_div_iff₀ hzp, eq_div_iff hzp.ne']
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      · nlinarith [norm_nonneg (3 / 4 - z), norm_nonneg (z - 4 / 5)]
      · nlinarith [norm_nonneg (3 / 4 - z), norm_nonneg (z - 4 / 5)]
      · nlinarith [norm_nonneg (3 / 4 - z), norm_nonneg (z - 4 / 5)]
      · nlinarith [norm_nonneg (3 / 4 - z), norm_nonneg (z - 4 / 5)]
    have hs : ∀ (T : ℂ) (a : ℝ), a ≠ ‖T‖ → sphere T a ⊆ ({0}ᶜ : Set ℂ) :=
      fun T a ha z hz h0 => by
      rw [mem_singleton_iff.1 h0, mem_sphere_iff_norm, zero_sub, norm_neg] at hz
      exact ha hz.symm
    refine key m {0}ᶜ 0 (4 / 5) 3 (1 / 5) isOpen_compl_singleton
      (fun z hz => by
        simp only [m, div_eq_mul_inv]
        exact contDiffAt_const.mul (contDiffAt_inv ℝ hz)) hmm (fun z hz => ?_)
      (fun z hz h0 => by
        have := hz.2.1; rw [mem_singleton_iff.1 h0, norm_zero] at this; linarith)
      (by norm_num) (by norm_num) (fun z hz => ⟨by rw [sub_zero]; linarith, by
        have := norm_sub_norm_le (4 / 5 : ℂ) z
        rw [norm_sub_rev] at this
        norm_num at this ⊢
        linarith⟩) ?_ ?_
    · obtain ⟨h3, h4, h5⟩ := hz
      rw [sub_zero] at h3
      have hzp : 0 < ‖z‖ := by linarith
      exact mem_discWithHoles_two.2 ⟨by rw [hn, div_le_iff₀ hzp]; linarith,
        by rw [hn, le_div_iff₀ hzp]; linarith, ((h1 z (norm_pos_iff.1 hzp)).1).1 h5⟩
    · congr 1
      refine hinvol hmm (hs _ _ (by norm_num)) (hs _ _ (by norm_num)) (fun z hz => ?_)
        fun z hz => ?_ <;>
      · rw [mem_sphere_zero_iff_norm] at hz ⊢
        rw [hn, hz]; norm_num
    · have hout : m '' sphere 0 3 = sphere 0 (1 / 4) := by
        refine hinvol hmm (hs _ _ (by norm_num)) (hs _ _ (by norm_num)) (fun z hz => ?_)
          fun z hz => ?_ <;>
        · rw [mem_sphere_zero_iff_norm] at hz ⊢
          rw [hn, hz]; norm_num
      have hin : m '' sphere (4 / 5) (1 / 5) = sphere 1 (1 / 4) := by
        refine hinvol hmm (hs _ _ (by norm_num)) (hs _ _ (by norm_num)) (fun z hz => ?_)
          fun z hz => ?_
        · have hz0 := hs _ _ (by norm_num) hz
          rw [mem_sphere_iff_norm] at hz ⊢
          exact (((h1 z hz0).2).1 hz.symm).symm
        · have hz0 := hs _ _ (by norm_num) hz
          rw [mem_sphere_iff_norm] at hz ⊢
          have := ((h1 (m z) (hmm z hz0).1).2).2 (by rw [(hmm z hz0).2, hz])
          exact this.symm
      rw [hout, hin]
      exact pair_eq_of_triple h30 h31 h01 hbd
  · -- the hole at the origin stays
    subst hA
    refine key id univ 0 1 3 (1 / 4) isOpen_univ (fun z _ => contDiffAt_id) (fun z _ => ⟨trivial,
      rfl⟩) (fun z hz => ?_) (subset_univ _) (by norm_num) (by norm_num)
      (fun z hz => ⟨by rw [sub_zero]; linarith, by
        have := one_sub_norm_sub_one_le z; linarith⟩) (by rw [image_id]) ?_
    · exact mem_discWithHoles_two.2 ⟨by simpa using hz.1, hz.2.1, hz.2.2⟩
    · rw [image_id, image_id]
      exact pair_eq_of_triple h30.symm h01 h31 (by rw [insert_comm]; exact hbd)
  · -- the other hole comes to the origin by a reflection
    rw [mem_singleton_iff] at hA
    subst hA
    set m : ℂ → ℂ := fun z => 1 - z
    have hmm : ∀ z ∈ (univ : Set ℂ), m z ∈ (univ : Set ℂ) ∧ m (m z) = z := fun z _ =>
      ⟨trivial, sub_sub_cancel 1 z⟩
    have hs : ∀ (T : ℂ) (a : ℝ), m '' sphere T a = sphere (1 - T) a := fun T a =>
      hinvol hmm (subset_univ _) (subset_univ _)
        (fun z hz => by
          rw [mem_sphere_iff_norm] at hz ⊢
          rw [← hz, ← norm_neg]; congr 1; simp only [m]; ring)
        fun z hz => by
          rw [mem_sphere_iff_norm] at hz ⊢
          rw [← hz, ← norm_neg]; congr 1; simp only [m]; ring
    refine key m univ 1 1 3 (1 / 4) isOpen_univ
      (fun z _ => contDiffAt_const.sub contDiffAt_id) hmm (fun z hz => ?_) (subset_univ _)
      (by norm_num) (by norm_num) (fun z hz => ⟨?_, ?_⟩) ?_ ?_
    · obtain ⟨h3, h4, h5⟩ := hz
      rw [norm_sub_rev] at h3 h5
      exact mem_discWithHoles_two.2
        ⟨h3, h5, by simp only [m, sub_sub_cancel_left, norm_neg]; exact h4⟩
    · have := norm_sub_le z 1; rw [norm_one] at this; linarith
    · have := one_sub_norm_sub_one_le z; linarith
    · rw [hs, sub_zero]
    · rw [hs, hs, sub_self]
      exact pair_eq_of_triple h31.symm h01.symm h30
        (by rw [← hbd, insert_comm, pair_comm (P '' sphere 0 (1 / 4)) (P '' sphere 1 (1 / 4)),
          insert_comm])

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [SigmaCompactSpace X]

/-- **The isotopy across a round ring**, supported in a given open set around it. -/
theorem exists_nestedIsotopy {Q : ℂ → X} {V : Set ℂ} (hV : IsOpen V) (hQi : InjOn Q V)
    (hQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q V)
    (hQd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z)) {o w : ℂ} {R r : ℝ} (hr : 0 < r)
    (hwo : ‖w - o‖ + r < R) (hsub : {z | ‖z - o‖ ≤ R ∧ r ≤ ‖z - w‖} ⊆ V)
    {W : Set X} (hW : IsOpen W) (hQW : Q '' {z | ‖z - o‖ ≤ R ∧ r ≤ ‖z - w‖} ⊆ W) :
    ∃ L : Set X, IsCompact L ∧ L ⊆ W ∧ ∃ Φ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      Φ.map 1 '' (Q '' sphere o R) = Q '' sphere w r := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := HeegaardFloer.SmoothEmbedding.isManifold_real X
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  set τ := Real.smoothTransition
  set e : ℝ → ℂ := fun t => o + (τ t) • (w - o)
  set ρ : ℝ → ℝ := fun t => R - τ t * (R - r)
  have hρpos : ∀ t, 0 < ρ t := fun t => by
    have := Real.smoothTransition.le_one t; have := norm_nonneg (w - o)
    have := Real.smoothTransition.nonneg t
    simp only [ρ, τ]; nlinarith
  have hnorm : ∀ t (u : Circle), ‖ρ t • (u : ℂ)‖ = ρ t := fun t u => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (hρpos t)]
  have hring : ∀ t (u : Circle), ‖e t + ρ t • (u : ℂ) - o‖ ≤ R ∧
      r ≤ ‖e t + ρ t • (u : ℂ) - w‖ := fun t u => ⟨?_, ?_⟩
  rotate_left
  · have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    calc ‖e t + ρ t • (u : ℂ) - o‖ = ‖τ t • (w - o) + ρ t • (u : ℂ)‖ := by
          simp only [e]; ring_nf
      _ ≤ τ t * ‖w - o‖ + ρ t := (norm_add_le _ _).trans_eq (by
          rw [hnorm, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0])
      _ ≤ R := by simp only [ρ, τ]; nlinarith
  · have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    have h2 : e t + ρ t • (u : ℂ) - w = ρ t • (u : ℂ) - (1 - τ t) • (w - o) := by
      simp only [e, sub_smul, one_smul]; abel
    have h3 := norm_sub_norm_le (ρ t • (u : ℂ)) ((1 - τ t) • (w - o))
    rw [hnorm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1), ← h2] at h3
    simp only [ρ, τ] at h3 ⊢
    nlinarith
  have hmem : ∀ t (u : Circle), e t + ρ t • (u : ℂ) ∈ V := fun t u => hsub (hring t u)
  set f : ℝ × Circle → ℂ := fun q => e q.1 + ρ q.1 • (q.2 : ℂ)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ f := by
    have he : ContDiff ℝ ∞ fun p : ℝ × ℂ => e p.1 + ρ p.1 • p.2 :=
      (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        contDiff_const)).add ((contDiff_const.sub ((Real.smoothTransition.contDiff.comp
          contDiff_fst).mul contDiff_const)).smul contDiff_snd)
    exact he.contMDiff.comp (f := fun q : ℝ × Circle => (q.1, (q.2 : ℂ)))
      (contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd))
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (Q ∘ f) := fun q =>
    (hQ.contMDiffAt (hV.mem_nhds (hmem q.1 q.2))).comp q (hf q)
  have hemb : ∀ t, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u => Q (f (t, u)) :=
      fun t => by
    refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (hF.comp (f := fun u : Circle => (t, u)) (contMDiff_const.prodMk contMDiff_id))
      (fun u u' h => Subtype.ext (smul_right_injective ℂ (hρpos t).ne'
        (add_left_cancel (hQi (hmem t u) (hmem t u') h)))) fun u => ?_
    have hψ : ContDiffAt ℝ ∞ (fun z : ℂ => e t + ρ t • z) (u : ℂ) :=
      contDiffAt_const.add (contDiffAt_id.const_smul _)
    have hψd : Injective (fderiv ℝ (fun z : ℂ => e t + ρ t • z) (u : ℂ)) := by
      have hd : HasFDerivAt (fun z : ℂ => e t + ρ t • z) (ρ t • ContinuousLinearMap.id ℝ ℂ)
          (u : ℂ) :=
        ((hasFDerivAt_id (u : ℂ)).const_smul (ρ t)).const_add (e t)
      rw [hd.fderiv]
      exact fun a b h => smul_right_injective ℂ (hρpos t).ne' (by simpa using h)
    have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => Q (e t + ρ t • z)) (u : ℂ) :=
      (hQ.contMDiffAt (hV.mem_nhds (hmem t u))).comp (f := fun z : ℂ => e t + ρ t • z) _
        hψ.contMDiffAt
    have hcoe : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) u) :=
      injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) u
    have hc : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) u
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) u) :=
      ((contMDiff_coe_sphere (m := ∞) u).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [show (fun u : Circle => Q (f (t, u))) = (fun z => Q (e t + ρ t • z)) ∘
      fun u : Circle => (u : ℂ) from rfl,
      HasMFDerivAt.mfderiv ((hcomp.mdifferentiableAt (by simp)).hasMFDerivAt.comp u hc)]
    exact (injective_mfderiv_comp_plane (ψ := fun z : ℂ => e t + ρ t • z) hψ hψd
      (hQ.contMDiffAt (hV.mem_nhds (hmem t u))) (hQd _ (hmem t u))).comp hcoe
  obtain ⟨L, hL, hQL, hLW⟩ := exists_compact_between
    ((isCompact_Icc.prod isCompact_univ).image hF.continuous :
      IsCompact (Q ∘ f '' (Icc (0 : ℝ) 1 ×ˢ univ))) hW
    (by rintro _ ⟨⟨t, u⟩, -, rfl⟩; exact hQW (mem_image_of_mem Q (hring t u)))
  have hiso : IsSmoothCircleIsotopy (interior L)ᶜ (fun _ : Fin 1 => fun u => Q (f (0, u)))
      (fun _ : Fin 1 => fun u => Q (f (1, u))) :=
    ⟨fun _ => Q ∘ f, fun _ => hF, rfl, rfl, fun t ht => ⟨fun _ => ⟨hemb t,
      disjoint_compl_right_iff_subset.2 <| by
        rintro _ ⟨u, rfl⟩
        exact hQL (mem_image_of_mem (Q ∘ f) (show (t, u) ∈ _ from ⟨ht, mem_univ u⟩))⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩⟩
  obtain ⟨A, hA, hA', hA0, hfix, hrange⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy
    isOpen_interior.isClosed_compl hL (by rw [compl_compl]; exact interior_subset) hiso
  refine ⟨L, hL, hLW,
    ⟨A, hA, hA', hA0, fun t z hz => hfix t z fun hzi => hz (interior_subset hzi)⟩, ?_⟩
  have hcirc : ∀ t, range (fun u => Q (f (t, u))) = Q '' sphere (e t) (ρ t) := fun t => by
    rw [show (fun u : Circle => Q (f (t, u))) =
      fun u : Circle => (fun z => Q (e t + z)) ((ρ t : ℂ) * u) from
        funext fun u => by simp [f, Complex.real_smul],
      range_comp_mul_circle (fun z => Q (e t + z)) (hρpos t), ← image_image Q (fun z => e t + z)]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hy
      simpa [mem_sphere_iff_norm] using hy
    · intro hx
      exact ⟨x - e t, by simpa [mem_sphere_iff_norm] using hx, add_sub_cancel (e t) x⟩
  obtain ⟨i, hi⟩ := hrange.subset (mem_range_self (0 : Fin 1))
  have hi' : range (fun u => Q (f (1, u))) = A 1 '' range (fun u => Q (f (0, u))) := hi
  rw [hcirc, hcirc] at hi'
  simpa [e, ρ, τ, Real.smoothTransition.zero, Real.smoothTransition.one] using hi'.symm

end Sutured.Slides

end
