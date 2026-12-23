import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.Taming
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel
import Canon.Other.Proofs.Manifold.SolidTorus

/-!
# Making the side of a bicollared torus regular

Where handles can be straightened, a side of a bicollared torus in the 3-sphere is carried by a
homeomorphism of the sphere to the side `0 ≤ f` of a smooth function regular at its zeros: the
collar is made regular on a slab about the middle, and `f` is a profile of its height there.

## Main results

* `Canon.exists_regular_side`
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon

open Smoothing SphereThree

/-- Where handles can be straightened, a closed side of a bicollared torus in the sphere is the
image under a homeomorphism of the sphere of the side `0 ≤ f` of a smooth function regular at its
zeros, the zeros going onto the torus. -/
theorem exists_regular_side (H : ∀ k ≤ 3, HandleStraightens k) {e : Torus × ℝ → SphereThree}
    (he : IsOpenEmbedding e) {V : Set SphereThree} (hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2)
    (hfr : frontier V = range fun x => e (x, 0)) :
    ∃ (h : SphereThree ≃ₜ SphereThree) (f : SphereThree → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y, f y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y ≠ 0) ∧
      (∀ y, f y = 0 ↔ h y ∈ range fun x => e (x, 0)) ∧ ∀ y, 0 ≤ f y ↔ h y ∈ V := by
  classical
  -- the collar squeezed, so that it misses a point, which becomes the pole
  let g : ℝ → ℝ := fun t => (orderIsoIooNegOneOne ℝ t : Ioo (-1 : ℝ) 1)
  have hg : IsOpenEmbedding g := isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
    (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding
  have hg0 : g 0 = 0 := by simp [g, orderIsoIooNegOneOne, Set.codRestrict]
  have hgm : StrictMono g := fun a b hab => (orderIsoIooNegOneOne ℝ).strictMono hab
  let e₁ : Torus × ℝ → SphereThree := e ∘ Prod.map id g
  have he₁ : IsOpenEmbedding e₁ := he.comp (IsOpenEmbedding.id.prodMap hg)
  have hside₁ : ∀ p, e₁ p ∈ V ↔ 0 ≤ p.2 := fun p => (hside _).trans
    (show 0 ≤ g p.2 ↔ 0 ≤ p.2 by simpa only [hg0] using hgm.le_iff_le (a := 0) (b := p.2))
  have hmid : (range fun x => e (x, 0)) = range fun x => e₁ (x, 0) := by simp [e₁, hg0]
  rw [hmid] at hfr ⊢
  obtain ⟨Ψ, -, hΨ⟩ := exists_areIsotopic_apply_eq_northPole (e ((1, 1), 2))
  obtain ⟨Φ, -, -, hreg⟩ := exists_areIsotopic_regular_collar H
    (Ψ.isOpenEmbedding.comp he₁) (fun p hp => by
      have h : g p.2 = 2 := congrArg Prod.snd (he.injective (Ψ.injective (hp.trans hΨ.symm)))
      linarith [(orderIsoIooNegOneOne ℝ p.2).2.2, h.symm.le]) 1
  set h := (Ψ.trans Φ).symm
  let u : Torus × ℝ → SphereThree := fun p => Φ (Ψ (e₁ p))
  have hu : IsOpenEmbedding u := Φ.isOpenEmbedding.comp (Ψ.isOpenEmbedding.comp he₁)
  have hhu : ∀ p, h (u p) = e₁ p := fun p => (Ψ.trans Φ).symm_apply_apply _
  -- the profile of the height
  obtain ⟨σ, hσc, hσid, hσ1, hσn1, -, hσpos, hσzero⟩ := exists_signProfile
  let π₂ : SphereThree → ℝ := fun y => ((hu.toOpenPartialHomeomorph u).symm y).2
  have hπu : ∀ p, π₂ (u p) = p.2 := fun p => by
    simp [π₂, hu.toOpenPartialHomeomorph_left_inv]
  set T := u '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  set T' := u '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  have hTo : IsOpen T := hu.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hT'c : IsClosed T' :=
    ((isCompact_univ.prod isCompact_Icc).image hu.continuous).isClosed
  let f : SphereThree → ℝ := fun y =>
    if y ∈ T then σ (2 * π₂ y) else if h y ∈ V then 1 else -1
  have hfT : ∀ p : Torus × ℝ, |p.2| < 1 → f (u p) = σ (2 * p.2) := fun p hp => by
    simp only [f, if_pos (show u p ∈ T from ⟨p, ⟨trivial, abs_lt.1 hp⟩, rfl⟩), hπu]
  have hout : ∀ y ∉ T', f y = if h y ∈ V then 1 else -1 := fun y hy => by
    by_cases hyT : y ∈ T
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hyT
      have hp' : 1 / 2 < |p.2| := not_le.1 fun hle => hy ⟨p, ⟨trivial, abs_le.1 hle⟩, rfl⟩
      simp only [hfT p (abs_lt.2 hp), hhu, hside₁]
      rcases lt_abs.1 hp' with h1 | h1
      · rw [if_pos (by linarith), hσ1 _ (by linarith)]
      · rw [if_neg (by linarith), hσn1 _ (by linarith)]
    · simp [f, hyT]
  have hzero : ∀ y, f y = 0 ↔ h y ∈ range fun x => e₁ (x, 0) := fun y => by
    by_cases hyT : y ∈ T
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hyT
      rw [hfT p (abs_lt.2 hp), hσzero, mul_eq_zero, or_iff_right two_ne_zero, hhu]
      exact ⟨fun h0 => ⟨p.1, congrArg e₁ (Prod.ext rfl h0.symm)⟩,
        fun ⟨x, hx⟩ => (congrArg Prod.snd (he₁.injective hx)).symm⟩
    · refine iff_of_false ?_ fun ⟨x, hx⟩ => hyT ⟨(x, 0), ⟨trivial, by norm_num⟩,
        h.injective ((hhu _).trans hx)⟩
      simp only [f, if_neg hyT]
      split <;> norm_num
  have hsmoothT : ∀ p : Torus × ℝ, |p.2| < 1 →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (u p) := fun p hp => by
    obtain ⟨D, hpD, hD⟩ := hreg p hp.le
    have hupD : u p ∈ D.target := by
      show Φ (Ψ (e₁ p)) ∈ _
      rw [show Φ (Ψ (e₁ p)) = D p from hD hpD]
      exact D.map_source hpD
    refine (hσc.contMDiff.contMDiffAt.comp (u p) ((contMDiffAt_const (c := (2 : ℝ))).mul
      (contMDiffAt_snd.comp (u p) (D.contMDiffOn_invFun.contMDiffAt
        (D.open_target.mem_nhds hupD))))).congr_of_eventuallyEq
      (eventually_of_mem ((hTo.inter D.open_target).mem_nhds
        ⟨⟨p, ⟨trivial, abs_lt.1 hp⟩, rfl⟩, hupD⟩) fun z hz => ?_)
    have hz' : u (D.symm z) = z := (hD (D.map_target hz.2)).trans (D.right_inv hz.2)
    show f z = σ (2 * (D.symm z).2)
    simp only [f, if_pos hz.1]
    rw [← hπu (D.symm z), hz']
  refine ⟨h, f, fun y => ?_, fun y hy hd => ?_, hzero, fun y => ?_⟩
  · by_cases hyT' : y ∈ T'
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hyT'
      exact hsmoothT p (lt_of_le_of_lt (abs_le.2 hp) (by norm_num))
    · -- off the band the two sides are open
      have hfront : ∀ z ∉ T', h z ∉ frontier V := fun z hz hzf => by
        obtain ⟨x, hx⟩ := hfr.subset hzf
        exact hz ⟨(x, 0), ⟨trivial, by norm_num⟩, h.injective ((hhu _).trans hx)⟩
      by_cases hyV : h y ∈ V
      · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (eventually_of_mem
          ((hT'c.isOpen_compl.inter ((isOpen_interior (s := V)).preimage h.continuous)).mem_nhds
            ⟨hyT', ?_⟩) fun z hz => ?_)
        · exact by_contra fun hn => hfront y hyT' ⟨subset_closure hyV, hn⟩
        · rw [hout z hz.1, if_pos (interior_subset (show h z ∈ interior V from hz.2))]
      · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq (eventually_of_mem
          ((hT'c.isOpen_compl.inter
            ((isClosed_closure (s := V)).isOpen_compl.preimage h.continuous)).mem_nhds
            ⟨hyT', ?_⟩) fun z hz => ?_)
        · exact fun hc => hfront y hyT' ⟨hc, fun hi => hyV (interior_subset hi)⟩
        · rw [hout z hz.1, if_neg fun hc => hz.2 (subset_closure hc)]
  · -- along the collar lines the function has slope two at the middle
    obtain ⟨x, hx⟩ := (hzero y).1 hy
    obtain rfl : u (x, 0) = y := h.injective ((hhu _).trans hx)
    let c : ℝ → SphereThree := fun s => u (x, s)
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 := by
      refine (ContMDiffAt.comp (g := u) (f := fun s : ℝ => (x, s)) (0 : ℝ)
        (hreg (x, 0) (by norm_num)).contMDiffAt
        (contMDiff_const.prodMk contMDiff_id).contMDiffAt).mdifferentiableAt (by simp)
    have hev : (fun s => f (c s)) =ᶠ[𝓝 0] fun s => 2 * s := by
      filter_upwards [Ioo_mem_nhds (show (-(1 / 4) : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
      rw [show f (c s) = σ (2 * s) from hfT (x, s) (abs_lt.2 ⟨by linarith [hs.1], by
        linarith [hs.2]⟩)]
      exact hσid _ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hder : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (c 0) :=
      (hsmoothT (x, 0) (by norm_num)).mdifferentiableAt (by simp)
    have hcomp := (hfd.hasMFDerivAt.comp 0 hcd.hasMFDerivAt).congr_of_eventuallyEq hev.symm
    have h0 := DFunLike.congr_fun
      (hasMFDerivAt_unique hcomp hder.hasFDerivAt.hasMFDerivAt) (1 : ℝ)
    have hd' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (c 0) = 0 := hd
    rw [hd'] at h0
    have h2 : (0 : ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ) (1 : ℝ) := h0
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
    exact two_ne_zero h2.symm
  · by_cases hyT : y ∈ T
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hyT
      rw [hfT p (abs_lt.2 hp), hhu, hside₁, le_iff_lt_or_eq, hσpos, eq_comm (a := (0 : ℝ)), hσzero,
        le_iff_lt_or_eq (a := (0 : ℝ)) (b := p.2), mul_pos_iff_of_pos_left two_pos, mul_eq_zero,
        or_iff_right two_ne_zero, eq_comm]
    · simp only [f, if_neg hyT]
      split <;> simp_all

end Canon

end
