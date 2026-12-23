import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.CutTorus
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.Taming
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SideDisc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ThickDisc
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedKernel

/-!
# Alexander's torus theorem

A bicollared torus in the three-sphere bounds a solid torus. It is made regular by a motion of the
sphere; since the sphere is simply connected and the torus is not, an essential loop of the torus
dies on one of its sides, and the loop theorem gives a thick disc whose rim is essential, so that
the solid torus theorem applies.

## Main results

* `Canon.exists_thickDisc_of_regular_bicollar`
* `Canon.exists_tube_of_bicollared_torus`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval

namespace Canon

open SphereThree (northPole)

/-- A bicollared torus in the three-sphere that is regular on `|t| ≤ 1` has a thick disc with
essential rim on one of its sides. -/
theorem exists_thickDisc_of_regular_bicollar {e : Torus × ℝ → SphereThree} (he : IsOpenEmbedding e)
    (hreg : ∀ x : Torus × ℝ, |x.2| ≤ 1 →
      IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e x) :
    ∃ (d : ℂ × ℝ → SphereThree) (δ : C(Circle, Torus)), IsOpenEmbedding d ∧
      (∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) ∧
      (∀ z : Circle, e (δ z, 0) = d ((z : ℂ), 0)) ∧ ¬ δ.Nullhomotopic := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : Nonempty (Torus × ℝ) := ⟨((1, 1), 0)⟩
  let c : Torus × Ioo (-1 : ℝ) 1 → SphereThree := fun p => e (p.1, (p.2 : ℝ))
  have hc : IsOpenEmbedding c :=
    he.comp (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hslab : ∀ a : ℝ, IsClosed (e '' {p | |p.2| ≤ a}) := fun a => by
    refine (IsCompact.image ?_ he.continuous).isClosed
    convert (isCompact_univ (X := Torus)).prod (isCompact_Icc (a := -a) (b := a)) using 1
    ext p
    simp [abs_le]
  have hc2 : IsClosed (c '' {p | |(p.2 : ℝ)| ≤ 1 / 2}) := by
    convert hslab (1 / 2) using 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, (p.2 : ℝ)), hp, rfl⟩
    · rintro ⟨⟨x, s⟩, hs, rfl⟩
      exact ⟨(x, ⟨s, abs_lt.1 (lt_of_le_of_lt hs (by norm_num))⟩), hs, rfl⟩
  let f : C(Torus, SphereThree) := ⟨fun x => e (x, 0), by fun_prop⟩
  -- the torus is not injective into the simply connected sphere
  have hf : ¬ Function.Injective (FundamentalGroup.map f ((1, 1) : Torus)) := fun h => by
    let a : C(Circle, Torus) := ⟨fun z => (z, 1), by fun_prop⟩
    have hnull := nullhomotopic_of_injective f a h (nullhomotopic_of_simplyConnectedSpace _)
    exact one_ne_zero (Circle.eq_zero_of_nullhomotopic_zpow (n := 1) (fun z => by simp [a])
      (hnull.comp_right ContinuousMap.fst))
  obtain ⟨y, ε, hε, hside⟩ := exists_side_not_injective hc hc2 (fun x O hO => by
    obtain ⟨N, hNO, hN, hxN, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡 3) x O hO
    exact ⟨N, hN, hxN, hNO, hs.simplyConnectedSpace⟩) f (fun x => rfl) hf
  have hεε : ε * ε = 1 := by
    rw [← abs_mul_abs_self ε, hε, one_mul]
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hεε
  let t : Ioo (-1 : ℝ) 1 := ⟨ε / 2, abs_lt.1 (by rw [abs_div, hε]; norm_num)⟩
  have htabs : |(t : ℝ)| = 1 / 2 := by simp [t, abs_div, hε]
  have hεt : ε * (t : ℝ) = 1 / 2 := by
    show ε * (ε / 2) = 1 / 2
    rw [mul_div_assoc', hεε]
  let P : C(Torus, ↥(c '' {p | |(p.2 : ℝ)| < |(t : ℝ)|})ᶜ) :=
    ⟨fun x => ⟨c (x, t), fun ⟨p, hp, h⟩ => by
      rw [hc.injective h] at hp
      exact lt_irrefl _ (show |(t : ℝ)| < |(t : ℝ)| from hp)⟩,
      (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨γ, -, hγ, hPγ⟩ := exists_circleMap_of_not_injective P
    (hside t (by linarith) hεt.le P fun x => rfl)
  obtain ⟨F₀, hF₀⟩ := exists_disc_extension_of_nullhomotopic hPγ
  -- the level function
  obtain ⟨g, hg, hgid, hg1, hgpos⟩ := exists_levelProfile
  let Ω : Set SphereThree := e '' {p | |p.2| < 1}
  have hΩ : IsOpen Ω := he.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  let H : SphereThree → ℝ := Function.extend e (fun p => g (ε * p.2)) fun _ => 1
  have hHe : ∀ p, H (e p) = g (ε * p.2) := fun p => he.injective.extend_apply _ _ p
  have hH1 : ∀ q ∉ e '' {p | |p.2| ≤ 1 / 4}, H q = 1 := fun q hq => by
    by_cases h : ∃ p, e p = q
    · obtain ⟨p, rfl⟩ := h
      rw [hHe, hg1]
      rw [abs_mul, hε, one_mul]
      exact le_of_not_ge fun h' => hq ⟨p, h', rfl⟩
    · exact Function.extend_apply' _ _ _ h
  let W : Set SphereThree :=
    e '' {p | -(1 / 8) < ε * p.2 ∧ |p.2| < 1} ∪ (e '' {p | |p.2| ≤ 1 / 4})ᶜ
  have hW : IsOpen W := (he.isOpenMap _
    ((isOpen_lt (g := fun p : Torus × ℝ => ε * p.2) continuous_const (by fun_prop)).inter
      (isOpen_lt (f := fun p : Torus × ℝ => |p.2|) (by fun_prop) continuous_const))).union
    (hslab _).isOpen_compl
  have hzero : ∀ q, q ∈ W ∧ H q = 0 ↔ ∃ x, e (x, 0) = q := by
    refine fun q => ⟨?_, ?_⟩
    · rintro ⟨hqW | hqW, hq⟩
      · obtain ⟨⟨x, s⟩, ⟨h1, -⟩, rfl⟩ := hqW
        rw [hHe] at hq
        refine ⟨x, ?_⟩
        have hs : ε * s = 0 := by
          rcases le_or_gt (ε * s) (1 / 16) with h | h
          · rwa [hgid _ ⟨by linarith, h⟩] at hq
          · linarith [hgpos _ h.le]
        rw [(mul_eq_zero.1 hs).resolve_left hε0]
      · rw [hH1 q hqW] at hq
        norm_num at hq
    · rintro ⟨x, rfl⟩
      exact ⟨Or.inl ⟨(x, 0), ⟨by norm_num, by norm_num⟩, rfl⟩,
        by rw [hHe, hgid _ ⟨by norm_num, by norm_num⟩, mul_zero]⟩
  have hHs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W := fun q _ => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hq : q ∈ e '' {p | |p.2| ≤ 1 / 4}
    · obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨Φ, hpΦ, hΦ⟩ := hreg p (le_trans (show |p.2| ≤ 1 / 4 from hp) (by norm_num))
      have hmem : e p ∈ Φ.target := hΦ hpΦ ▸ Φ.map_source hpΦ
      have hgs : ContDiff ℝ ∞ fun u : ℝ => g (ε * u) := hg.comp (contDiff_const.mul contDiff_id)
      refine (hgs.contMDiff.contMDiffAt.comp (e p)
        ((Φ.contMDiffOn_invFun.contMDiffAt
          (Φ.open_target.mem_nhds hmem)).snd)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hmem) fun v hv => ?_)
      show H v = g (ε * (Φ.symm v).2)
      conv_lhs => rw [← Φ.right_inv hv, ← hΦ (Φ.map_target hv)]
      rw [hHe]
      rfl
    · exact contMDiffAt_const.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((hslab _).isOpen_compl.mem_nhds hq) fun v hv => hH1 v hv)
  have hHd : ∀ q ∈ W, H q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H q ≠ 0 := by
    intro q hqW hq h0
    obtain ⟨x, rfl⟩ := (hzero q).1 ⟨hqW, hq⟩
    let line : ℝ → SphereThree := fun s => e (x, s)
    have hline : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) line 0 :=
      ((hreg (x, 0) (by simp)).contMDiffAt.mdifferentiableAt (by simp)).comp 0
        ((contMDiff_const.prodMk contMDiff_id : ContMDiff 𝓘(ℝ, ℝ)
          (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ fun s => ((x, s) : Torus × ℝ)).mdifferentiable
            (by simp) 0)
    have heq : H ∘ line =ᶠ[𝓝 0] fun s => ε * s := by
      refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 16 by
        norm_num)) fun s hs => ?_
      have hs' : |ε * s| < 1 / 16 := by
        rw [abs_mul, hε, one_mul]; simpa using hs
      rw [abs_lt] at hs'
      exact (hHe _).trans (hgid _ ⟨by linarith [hs'.1], hs'.2.le⟩)
    have hd0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (H ∘ line) 0 = 0 := by
      rw [mfderiv_comp 0 (((hHs (e (x, 0)) hqW).contMDiffAt (hW.mem_nhds hqW)).mdifferentiableAt
        (by simp)) hline, h0, ContinuousLinearMap.zero_comp]
    rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at hd0
    have h1 := congrArg (fun L => L (1 : ℝ)) hd0
    rw [fderiv_const_mul differentiableAt_id, fderiv_fun_id] at h1
    exact hε0 ((mul_one ε).symm.trans h1)
  -- the disc, carried down to the torus
  let L := Complex.orthonormalBasisOneI.repr
  let dir : EuclideanSpace ℝ (Fin 2) → Circle := fun v =>
    Manifold.CollaredDisc.direction (L.symm v)
  let F : EuclideanSpace ℝ (Fin 2) → SphereThree := fun v =>
    if ‖v‖ ≤ 1 / 2 then F₀ ⟨(max (1 / 2) ‖v‖)⁻¹ • v, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
        Real.norm_of_nonneg (le_max_of_le_left (by norm_num)),
        inv_mul_le_one₀ (lt_max_of_lt_left (by norm_num))]
      exact le_max_right _ _⟩
    else e (γ (dir v), ε * (1 - ‖v‖))
  have hdir : ContinuousOn dir {v | v ≠ 0} :=
    SolidTorus.continuousOn_direction.comp L.symm.continuous.continuousOn fun v hv => by
      simpa using hv
  have hdir1 : ∀ v, ‖v‖ ≠ 0 → L (dir v : ℂ) = ‖v‖⁻¹ • v := fun v hv => by
    rw [Manifold.CollaredDisc.coe_direction (by simpa using hv), map_smul,
      L.symm.norm_map, L.apply_symm_apply]
  have hFc : ContinuousOn F (closedBall 0 1) := by
    refine ContinuousOn.if (fun v hv => ?_) ?_ ?_
    · have h1 : ‖v‖ = 1 / 2 := by
        have := hv.2
        rw [(isClosed_le continuous_norm continuous_const).frontier_eq] at this
        refine le_antisymm this.1 ?_
        by_contra hlt
        exact this.2 (interior_maximal (fun q (hq : ‖q‖ < 1 / 2) => hq.le)
          (isOpen_lt continuous_norm continuous_const) (not_le.1 hlt))
      have key : (max (1 / 2) ‖v‖)⁻¹ • v = L (dir v : ℂ) := by
        rw [hdir1 v (by rw [h1]; norm_num), h1, max_self]
      simp only [key]
      refine (congrArg Subtype.val (hF₀ (dir v) _)).trans ?_
      show e (γ (dir v), (t : ℝ)) = _
      rw [h1]
      norm_num [t]
      ring_nf
    · refine Continuous.continuousOn (continuous_subtype_val.comp (F₀.continuous.comp
        (Continuous.subtype_mk ?_ _)))
      exact ((continuous_const.max continuous_norm).inv₀
        fun v => ne_of_gt (lt_max_of_lt_left (by norm_num))).smul continuous_id
    · refine he.continuous.comp_continuousOn ((γ.continuous.comp_continuousOn
        (hdir.mono fun v hv h0 => ?_)).prodMk (by fun_prop))
      have : (1 / 2 : ℝ) ≤ ‖v‖ := closure_minimal (fun q hq => (not_le.1 hq).le)
        (isClosed_le continuous_const continuous_norm) hv.2
      rw [h0, norm_zero] at this
      linarith
  have hFW : MapsTo F (closedBall 0 1) {q | q ∈ W ∧ 0 ≤ H q} := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv
    show F v ∈ W ∧ 0 ≤ H (F v)
    simp only [F]
    split_ifs with h
    · generalize F₀ _ = w
      have hw : (w : SphereThree) ∉ e '' {p | |p.2| ≤ 1 / 4} := by
        rintro ⟨p, hp, hpw⟩
        refine w.2 ⟨(p.1, ⟨p.2, abs_lt.1 (lt_of_le_of_lt hp (by norm_num))⟩),
          show |p.2| < |(t : ℝ)| from lt_of_le_of_lt hp (by rw [htabs]; norm_num), hpw⟩
      exact ⟨Or.inr hw, by rw [hH1 _ hw]; norm_num⟩
    · rw [hHe, ← mul_assoc, hεε, one_mul]
      refine ⟨Or.inl ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · show -(1 / 8) < ε * (ε * (1 - ‖v‖))
        rw [← mul_assoc, hεε, one_mul]
        linarith
      · show |ε * (1 - ‖v‖)| < 1
        rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith)]
        linarith [not_le.1 h]
      · rcases le_or_gt (1 - ‖v‖) (1 / 16) with h' | h'
        · rw [hgid _ ⟨by linarith, h'⟩]; linarith
        · linarith [hgpos _ h'.le]
  let pr : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Circle := fun v =>
    ⟨L.symm v, mem_sphere_zero_iff_norm.2 (by
      rw [L.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 v.2)⟩
  let γ' : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {q // q ∈ W ∧ H q = 0}) :=
    ⟨fun v => ⟨e (γ (pr v), 0), (hzero _).2 ⟨_, rfl⟩⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hrange : ∀ q : {q // q ∈ W ∧ H q = 0}, (q : SphereThree) ∈ range e := fun q =>
    let ⟨x, hx⟩ := (hzero q).1 q.2; ⟨_, hx⟩
  let ρ : C({q // q ∈ W ∧ H q = 0}, Torus) :=
    ⟨fun q => ((he.toOpenPartialHomeomorph e).symm q).1, continuous_fst.comp
      ((he.toOpenPartialHomeomorph e).continuousOn_symm.comp_continuous continuous_subtype_val
        fun q => by simpa using hrange q)⟩
  have hρ : ∀ q, e (ρ q, 0) = (q : SphereThree) := fun q => by
    obtain ⟨x, hx⟩ := (hzero q).1 q.2
    show e (((he.toOpenPartialHomeomorph e).symm q).1, 0) = _
    rw [← hx, he.toOpenPartialHomeomorph_left_inv]
  obtain ⟨d, δ, hd, hdW, hdlev, -, hδ, hδn⟩ := exists_thickDisc hW hHs hHd hFc hFW γ' (fun v => by
      have hv := mem_sphere_zero_iff_norm.1 v.2
      show e (γ (pr v), 0) = F v
      have hdv : dir (v : EuclideanSpace ℝ (Fin 2)) = pr v := Circle.ext (L.injective (by
        rw [hdir1 v (by rw [hv]; norm_num), hv, inv_one, one_smul]
        exact (L.apply_symm_apply _).symm))
      simp only [F, hv, hdv]
      rw [if_neg (by norm_num), sub_self, mul_zero]) ρ (fun hn => hγ (by
      let ι : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        ⟨fun z => ⟨L z, mem_sphere_zero_iff_norm.2 (by
          rw [L.norm_map, Circle.norm_coe])⟩, by fun_prop⟩
      have h := hn.comp_left ι
      convert h using 1
      refine ContinuousMap.ext fun z => ?_
      have : pr (ι z) = z := Circle.ext (L.symm_apply_apply _)
      show γ z = ((he.toOpenPartialHomeomorph e).symm (e (γ (pr (ι z)), 0))).1
      rw [he.toOpenPartialHomeomorph_left_inv, this]))
  refine ⟨d, ρ.comp δ, hd, fun p => ?_, fun z => (hρ _).trans (hδ z), hδn⟩
  constructor
  · rintro ⟨x, hx⟩
    exact (hdlev p).1 ((hzero _).2 ⟨x, hx⟩).2
  · exact fun hp => (hzero _).1 ⟨hdW (mem_range_self p), (hdlev p).2 hp⟩

/-- Alexander's torus theorem: a bicollared torus in the three-sphere bounds a solid torus. -/
theorem exists_tube_of_bicollared_torus (hH : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    {e : Torus × ℝ → SphereThree} (he : IsOpenEmbedding e) :
    ∃ τ : SolidTorus → SphereThree, IsTube τ ∧
      τ '' range SolidTorus.boundaryMap = range fun x => e (x, 0) := by
  -- shrink the collar, move a point off it to the pole, and make it regular
  let e₀ : Torus × ℝ → SphereThree := fun p =>
    e (p.1, ((orderIsoIooNegOneOne ℝ p.2 : Ioo (-1 : ℝ) 1) : ℝ))
  have he₀ : IsOpenEmbedding e₀ := he.comp (IsOpenEmbedding.id.prodMap
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding))
  obtain ⟨Φ₁, -, hΦ₁⟩ := exists_areIsotopic_apply_eq_northPole (e ((1, 1), 2))
  obtain ⟨Φ₂, -, -, hreg⟩ := exists_areIsotopic_regular_collar hH
    (Φ₁.isOpenEmbedding.comp he₀) (fun x hx => by
      have h := congrArg Prod.snd (he.injective (Φ₁.injective (hx.trans hΦ₁.symm)))
      have := (orderIsoIooNegOneOne ℝ x.2).2.2
      simp only at h
      linarith) 1
  let Φ : SphereThree ≃ₜ SphereThree := Φ₁.trans Φ₂
  have hreg' : ∀ x : Torus × ℝ, |x.2| ≤ 1 →
      IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (Φ ∘ e₀) x := hreg
  obtain ⟨d, δ, hd, hmeet, hδ, hess⟩ :=
    exists_thickDisc_of_regular_bicollar (Φ.isOpenEmbedding.comp he₀) hreg'
  obtain ⟨τ, hτ, hτb, -⟩ :=
    exists_tube_of_thickDisc (Φ.isOpenEmbedding.comp he₀) hd hmeet δ hδ hess
  refine ⟨Φ.symm ∘ τ, hτ.homeomorph_comp Φ.symm, ?_⟩
  rw [image_comp, hτb, ← range_comp]
  exact congrArg range (funext fun x => by simp [Φ, e₀, orderIsoIooNegOneOne, codRestrict])

end Canon

end
