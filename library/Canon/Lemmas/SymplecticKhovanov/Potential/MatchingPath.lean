import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.DeformedPath
import Canon.Lemmas.SymplecticKhovanov.Potential.CollisionPath
import Canon.Lemmas.SymplecticKhovanov.Potential.Extension
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatCycles
import Canon.Lemmas.SymplecticKhovanov.Potential.MoserMap
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Matching

/-!
# The Lagrangians of matchings for different potentials

A Lagrangian of a crossingless matching for an asymptotically homogeneous potential on the slices is
the end of a deformation of the Lagrangian for the flat potential: a path of submanifolds that are
exact for the potentials between the two.

## Main results

* `SymplecticKhovanov.IsSlicePotential.exists_isPotentialPath_along`: deformations follow paths.
* `SymplecticKhovanov.IsSlicePotential.exists_isPotentialPath_vanishingSet`
* `SymplecticKhovanov.IsSlicePotential.exists_isPotentialPath_matchingCycle`
* `SymplecticKhovanov.IsSlicePotential.exists_isPotentialPath_of_isNested`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SeidelSmith SeidelSmith.Transport
  FurtherProofs.SeidelSmith
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ}

section Family

variable {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × Slice n → W} {O : Set B}
  {b : ℝ → B} {d : ℕ} {K L : Set (Slice n)} {f f' : ℝ → Slice n → Slice n}
  (h : IsSlicePotential n α φ) (hn : 1 ≤ n) (hG : IsTameFamily G O) (hb : ContDiff ℝ ∞ b)
  (hO : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O) (hf : IsExactPath d (fun r => level G (b r)) K f)
  (hKL : ∃ j, IsPotentialPath d (fun _ => level G (b 0))
    (fun r => slicePotential n fun i => summandPath (α / (i + 1)) (φ i) r) K j ∧ j 1 '' K = L)
include h hn hG hb hO hf hKL

/-- Deformations of exact submanifolds follow paths of members. -/
theorem IsSlicePotential.exists_isPotentialPath_along
    (hf' : IsPotentialPath d (fun r => level G (b r)) (fun _ => slicePotential n φ) L f') :
    ∃ j, IsPotentialPath d (fun _ => level G (b 1))
      (fun r => slicePotential n fun i => summandPath (α / (i + 1)) (φ i) r) (f 1 '' K) j ∧
        j 1 '' (f 1 '' K) = f' 1 '' L := by
  obtain ⟨g, g', hg, hg0⟩ := h.exists_isMoserFamily hn hG hb isClosed_Icc hO
  rw [← slicePotential_summandPath_one α φ] at hf'
  exact hg.exists_isPotentialPath hG hO hb hg0 one_ne_zero hf hf' hKL

/-- Deformations of exact submanifolds follow rescaled transport. -/
theorem IsSlicePotential.exists_isPotentialPath_rescaled {c σ : ℝ} {U : Slice n → ℝ → Slice n}
    (hU : KahlerPotential.IsRescaledTransport (slicePotential n φ) (fun s => level G (b s)) c σ U)
    (hc : ∀ y ∈ L, slicePotential n φ y ≤ c) :
    ∃ j, IsPotentialPath d (fun _ => level G (b 1))
      (fun r => slicePotential n fun i => summandPath (α / (i + 1)) (φ i) r) (f 1 '' K) j ∧
        j 1 '' (f 1 '' K) = (fun y => U y (1 + σ)) '' L := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨j, hj, hjL⟩ := id hKL
  have hL := hj.member h1
  rw [hjL, slicePotential_summandPath_one] at hL
  obtain ⟨p, p', hp, hp', hpU⟩ := hU.exists_isPotentialPath hG hb hO h.isCompact_sublevel hL hc
  have h2 := h.exists_isPotentialPath_along hn hG (b := fun _ => b 1) contDiff_const
    (fun _ _ => hO 1 h1) (hf.member h1)
    (h.exists_isPotentialPath_along hn hG hb hO hf hKL hp) hp'
  rwa [image_id, image_image, image_congr fun y hy => (hpU y hy 1 h1).2, mul_one] at h2

end Family

/-- The potentials between the flat one and the given one depend smoothly on the time. -/
theorem IsSlicePotential.contDiff_summandPath (h : IsSlicePotential n α φ) (hn : 1 ≤ n) :
    ContDiff ℝ ∞
      (uncurry fun r => slicePotential n fun i => summandPath (α / (i + 1)) (φ i) r) := by
  obtain ⟨C, hC⟩ := h.exists_isSlowPath hn
  have h1 := hC.contDiff.sub (contDiff_const (c := C))
  simpa only [uncurry_def, add_sub_cancel_right] using h1

/-- The functions between the flat potential and the given one are Kähler potentials. -/
theorem IsSlicePotential.isKahlerPotential_summandPath (h : IsSlicePotential n α φ) (hn : 1 ≤ n)
    (r : ℝ) : KahlerPotential.IsKahlerPotential
      (slicePotential n fun i => summandPath (α / (i + 1)) (φ i) r) := by
  obtain ⟨C, hC⟩ := h.exists_isSlowPath hn
  have h1 := (h.contDiff_summandPath hn).comp (contDiff_prodMk_right r)
  refine ⟨h1, fun y v hv => ?_⟩
  rw [KahlerPotential.kahlerForm_self_smul_I (contDiff_infty.1 h1 2), ← levi_sub_const (-C)]
  simpa only [sub_neg_eq_add] using hC.levi_pos r y v hv

/-- The flat Lagrangian of the later arcs as matrices with a double eigenvalue. -/
theorem isExactPath_extendByZero_matchingCycle {δ : Fin (n + 1) → ℝ → ℂ}
    (hδ : IsCrossinglessMatching δ) : IsExactPath (2 * n) (fun _ => lociPath δ 0)
      (extendByZero n '' matchingCycle n fun k => δ k.succ) fun _ => id := by
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily hδ
  obtain ⟨f, hf, -⟩ := hε.succ.exists_isExactPath
  obtain ⟨g, hg, -⟩ := exists_isExactPath_extendByZero hf
  exact hg.start.congr fun _ _ => (lociPath_zero δ).symm

section Step

variable {δ : Fin (n + 1) → ℝ → ℂ} {K L V : Set (Slice (n + 1))} {s₀ : ℝ}
  (h : IsSlicePotential (n + 1) α φ) (hδ : IsCrossinglessMatching δ)
include h hδ

/-- **Vanishing cycles for different potentials**: a relative vanishing cycle of the collision for
the potential is a deformation of the one for the flat potential at the same time. -/
theorem IsSlicePotential.exists_isPotentialPath_vanishingSet
    (hKL : ∃ j, IsPotentialPath (2 * n) (fun _ => lociPath δ 1)
      (fun r => slicePotential (n + 1) fun i => summandPath (α / (i + 1)) (φ i) r) K j ∧
        j 1 '' K = L) (hK : IsExactPath (2 * n) (fun _ => lociPath δ 1) K fun _ => id)
    (hs₀ : 0 ≤ s₀) (hV : KahlerPotential.IsRelativeVanishingCycle (slicePotential (n + 1) φ)
      (fun s => fibre (n + 1) (collision δ s)) L s₀ V) :
    ∃ j, IsPotentialPath (2 * (n + 1)) (fun _ => fibre (n + 1) (collision δ s₀))
      (fun r => slicePotential (n + 1) fun i => summandPath (α / (i + 1)) (φ i) r)
      (vanishingSet (fun s => fibre (n + 1) (collision δ s)) K s₀) j ∧
        j 1 '' vanishingSet (fun s => fibre (n + 1) (collision δ s)) K s₀ = V := by
  have hn := Nat.le_add_left 1 n
  obtain ⟨j, hj, rfl⟩ := hKL
  obtain ⟨e, he, hcyc⟩ := KahlerPotential.exists_isPotentialPath_collision hδ
    (h.contDiff_summandPath hn) (fun r _ => h.isKahlerPotential_summandPath hn r)
    (by rw [slicePotential_summandPath_one]; exact h.isCompact_sublevel) hj hs₀
    (by rwa [slicePotential_summandPath_one])
  obtain ⟨ha, b, hb, hb'⟩ := hcyc e ⟨le_rfl, he.2⟩
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily hδ
  have hT := isTameFamily_fibreEquation hn
  have hβ : ContDiff ℝ ∞ (collision δ) := hε.contDiff_collision.comp (contDiff_prodMk_right 0)
  have hl : ∀ μ, level (fibreEquation (n + 1)) μ = fibre (n + 1) μ := level_fibreEquation hn
  have he0 := hs₀.trans he.1
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, e + r * (s₀ - e) ∈ Ico (0 : ℝ) 1 := fun r hr =>
    ⟨by nlinarith [hr.2, he.1], by nlinarith [hr.1, he.1, he.2]⟩
  -- at the time `e` the flat vanishing cycle is that of the flat potential
  have hflat : KahlerPotential.vanishingSet
      (slicePotential (n + 1) fun i => summandPath (α / (i + 1)) (φ i) 0)
      (fun s => fibre (n + 1) (collision δ s)) K e =
        vanishingSet (fun s => fibre (n + 1) (collision δ s)) K e := by
    rw [funext (slicePotential_summandPath_zero α φ)]
    have hs' : ∀ s ∈ Ico e 1, s ∈ Ico s₀ 1 := fun s hs => ⟨he.1.trans hs.1, hs.2⟩
    exact KahlerPotential.vanishingSet_flat fun s hs y hy =>
      ⟨_, hs' s hs, hV.isSmoothFamilyAt s (hs' s hs) y hy⟩
  rw [hflat, slicePotential_summandPath_one] at ha
  rw [slicePotential_summandPath_one] at hb hb'
  obtain ⟨q, hq, hq'⟩ := exists_isExactPath_collision hδ hK ⟨he0, he.2⟩ ⟨hs₀, hV.lt_one⟩
  have h1 := h.exists_isPotentialPath_along hn hT (b := fun r => collision δ (e + r * (s₀ - e)))
    (hβ.comp (by fun_prop)) (fun r hr => injective_collision hδ (hm r hr))
    (by simpa only [hl] using hq) (by simpa [hl] using ha) (by simpa only [hl] using hb)
  rwa [hl, one_mul, add_sub_cancel, hq', hb'] at h1

end Step

/-- **Lagrangians of matchings for different potentials.**  A Lagrangian of a crossingless matching
for an asymptotically homogeneous potential is the end of a path of submanifolds that are exact for
the potentials between the flat one and this one, and which begins with the flat Lagrangian. -/
theorem IsSlicePotential.exists_isPotentialPath_matchingCycle (h : IsSlicePotential n α φ)
    {δ : Fin n → ℝ → ℂ} {L : Set (Slice n)} (hL : KahlerPotential.IsMatchingLagrangian φ n δ L) :
    ∃ f, IsPotentialPath (2 * n) (fun _ => fibre n (endpoints δ))
      (fun r => slicePotential n fun i => summandPath (α / (i + 1)) (φ i) r) (matchingCycle n δ) f ∧
        f 1 '' matchingCycle n δ = L := by
  induction n with
  | zero =>
    obtain rfl : L = univ := hL
    rw [fibre_zero]
    exact ⟨_, isPotentialPath_univ _, image_id _⟩
  | succ n ih =>
    obtain ⟨hδ, L', c, σ, U, s₀, V, c', σ', U', hL', hU, hc, hs₀, hV, hU', hc', rfl⟩ := hL
    have hn := Nat.le_add_left 1 n
    -- the smaller Lagrangian as matrices with a double eigenvalue
    obtain ⟨f, hf, rfl⟩ := ih h.of_succ hL'
    obtain ⟨g, hg, hg'⟩ := exists_isPotentialPath_extendByZero
      (φ := fun r i => summandPath (α / (i + 1)) (φ i) r)
      (fun r _ => (h.isKahlerPotential_summandPath hn r).contDiff.differentiable (by simp)) hf
    rw [← lociPath_zero] at hg
    have hg1 : g 1 '' (extendByZero n '' matchingCycle n fun k => δ k.succ) =
        extendByZero n '' (f 1 '' matchingCycle n fun k => δ k.succ) := by
      simp only [image_image]
      exact image_congr (hg' 1)
    -- it is carried to the singular locus of the collision
    obtain ⟨W, _, _, _, G, O, hG, hβ, hO, hlev⟩ := exists_isTameFamily_lociPath hδ
    obtain ⟨p, hp, hpK⟩ := exists_isExactPath_carried_self hG hβ (fun s _ => hO s)
      ((isExactPath_extendByZero_matchingCycle hδ).congr fun _ _ => (congrFun hlev 0).symm)
    have hA := h.exists_isPotentialPath_rescaled hn hG hβ (fun s _ => hO s) hp
      ⟨g, by rwa [congrFun hlev 0], hg1⟩ (by rwa [hlev]) (forall_mem_image.2 hc)
    have hK := hp.member (right_mem_Icc.2 zero_le_one)
    rw [hpK, congrFun hlev 1, hlev] at hA hK
    rw [image_image] at hA
    -- its vanishing cycle is carried back
    have hB := h.exists_isPotentialPath_vanishingSet hδ hA hK hs₀ hV
    obtain ⟨ε, hε⟩ := exists_isMatchingFamily hδ
    have hT := isTameFamily_fibreEquation hn
    have hC : ContDiff ℝ ∞ (collision δ) := hε.contDiff_collision.comp (contDiff_prodMk_right 0)
    have hl : ∀ μ, level (fibreEquation (n + 1)) μ = fibre (n + 1) μ := level_fibreEquation hn
    obtain ⟨q, hq, hq'⟩ := exists_isExactPath_collision hδ hK ⟨hs₀, hV.lt_one⟩ ⟨le_rfl, one_pos⟩
    have hb : ∀ r : ℝ, s₀ + r * (0 - s₀) = s₀ * (1 - r) := fun r => by ring
    simp only [hb] at hq
    have h1 := h.exists_isPotentialPath_rescaled hn hT (b := fun r => collision δ (s₀ * (1 - r)))
      (hC.comp (by fun_prop)) (fun r hr => injective_collision hδ
        ⟨mul_nonneg hs₀ (by linarith [hr.2]), by nlinarith [hr.1, hV.lt_one]⟩)
      (by simpa only [hl] using hq) (by simpa [hl] using hB) (by simpa only [hl] using hU') hc'
    rwa [hl, sub_self, mul_zero, hq', collision_zero] at h1

/-- The Lagrangians of a matching for the potential are deformations of all the flat ones. -/
theorem IsSlicePotential.exists_isPotentialPath_of_isMatching (h : IsSlicePotential n α φ)
    {δ : Fin n → ℝ → ℂ} {K L : Set (Slice n)} (hK : IsMatchingLagrangian n δ K)
    (hL : KahlerPotential.IsMatchingLagrangian φ n δ L) :
    ∃ f, IsPotentialPath (2 * n) (fun _ => fibre n (endpoints δ))
      (fun r => slicePotential n fun i => summandPath (α / (i + 1)) (φ i) r) K f ∧
        f 1 '' K = L := by
  obtain ⟨f, hf, hf'⟩ := h.exists_isPotentialPath_matchingCycle hL
  obtain ⟨p, hp, hp'⟩ := areExactIsotopic_of_isMatching hK
  rcases n with - | n
  · obtain rfl : K = univ := hK
    exact ⟨f, hf, hf'⟩
  · have hn := Nat.le_add_left 1 n
    have h1 := hf.member (right_mem_Icc.2 zero_le_one)
    simp only [hf', slicePotential_summandPath_one, ← level_fibreEquation hn] at hf hp h1 ⊢
    have h2 := h.exists_isPotentialPath_along hn (isTameFamily_fibreEquation hn)
      (b := fun _ => endpoints δ) contDiff_const (fun _ _ => injective_endpoints hL.1) hp
      ⟨f, hf, hf'⟩ h1
    rwa [hp', image_id] at h2

/-- **The Lagrangians of the nested matching for different potentials** are deformations of each
other. -/
theorem IsSlicePotential.exists_isPotentialPath_of_isNested (h : IsSlicePotential n α φ)
    {t : Fin (2 * n) → ℝ} {K L : Set (Slice n)} (hK : IsNestedMatchingLagrangian n t K)
    (hL : KahlerPotential.IsNestedMatchingLagrangian φ n t L) :
    ∃ f, IsPotentialPath (2 * n) (fun _ => fibre n fun k => (t k : ℂ))
      (fun r => slicePotential n fun i => summandPath (α / (i + 1)) (φ i) r) K f ∧
        f 1 '' K = L := by
  rw [← fibre_endpoints_nestedArcs]
  exact h.exists_isPotentialPath_of_isMatching hK.2 hL.2

end SymplecticKhovanov
