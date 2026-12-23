import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipRegion
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FoldedFace
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Isotopy
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs

/-!
# The inner edge of a self-folded face cannot be exchanged

A homeomorphism of the closed disc that keeps the centre and the point `1` agrees along the radius
to that point with one that is the identity on the circle. So by the Alexander trick two arcs from
the centre of the disc of a self-folded face to its marked point on the circle are isotopic, and
any edge that may replace the inner edge of such a face is isotopic to it.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold unitInterval

namespace Canon

/-- The open disc less its centre is dense in the closed disc. -/
lemma closedBall_subset_closure_punctured :
    closedBall (0 : ℂ) 1 ⊆ closure (ball 0 1 \ {0}) := by
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  refine closure_minimal (fun z hz => ?_) isClosed_closure
  exact (isOpen_ball (x := (0 : ℂ)) (ε := 1)).inter_closure
    ⟨hz, dense_compl_singleton (0 : ℂ) z⟩

/-- A disc about the centre, less the centre, is connected. -/
lemma isPreconnected_punctured_ball (r : ℝ) : IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  have e : ball (0 : ℂ) r \ {0} = (fun p : ℝ × ℝ => (p.1 : ℂ) * (Circle.exp p.2 : ℂ)) ''
      (Ioo 0 r ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      exact ⟨(‖z‖, z.arg), ⟨⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩, trivial⟩, by
        simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
      refine ⟨by simp [abs_of_pos hs.1, hs.2], ?_⟩
      simp [hs.1.ne']
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- Small neighbourhoods in the closed disc meet the punctured open disc in connected sets. -/
lemma exists_nhds_isPreconnected_punctured (z : closedBall (0 : ℂ) 1)
    {N : Set (closedBall (0 : ℂ) 1)}
    (hN : N ∈ 𝓝 z) :
    ∃ M ⊆ N, M ∈ 𝓝 z ∧ IsPreconnected (M ∩ Subtype.val ⁻¹' (ball (0 : ℂ) 1 \ {0})) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨ρ, hρ, hρr, hpre⟩ : ∃ ρ > 0, ρ ≤ r ∧
      IsPreconnected (ball (z : ℂ) ρ ∩ (ball (0 : ℂ) 1 \ {0})) := by
    rcases eq_or_ne (z : ℂ) 0 with h | h
    · refine ⟨min r 1, lt_min hr one_pos, min_le_left _ _, ?_⟩
      rw [h, ← inter_sdiff_assoc, inter_eq_left.2 (ball_subset_ball (min_le_right _ _))]
      exact isPreconnected_punctured_ball _
    · refine ⟨min r ‖(z : ℂ)‖, lt_min hr (norm_pos_iff.2 h), min_le_left _ _, ?_⟩
      rw [← inter_sdiff_assoc, sdiff_singleton_eq_self fun hm => ?_]
      · exact ((convex_ball _ _).inter (convex_ball (0 : ℂ) 1)).isPreconnected
      · have h' : ‖(z : ℂ)‖ < min r ‖(z : ℂ)‖ := by simpa [mem_ball, dist_eq_norm] using hm.1
        exact absurd h' (min_le_right _ _).not_gt
  refine ⟨ball z ρ, (ball_subset_ball hρr).trans hsub, ball_mem_nhds z hρ, ?_⟩
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  convert hpre using 1
  ext w
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · exact fun hw => ⟨⟨w, ball_subset_closedBall hw.2.1⟩, hw, rfl⟩

/-- A homeomorphism of the closed disc that keeps the circle, the centre and the point `1` agrees
on the radius to `1` with a homeomorphism of the plane that is the identity off the open disc. -/
theorem exists_homeomorph_radius {ψ : ℂ → ℂ} (hc : ContinuousOn ψ (closedBall 0 1))
    (hb : BijOn ψ (closedBall 0 1) (closedBall 0 1)) (hs : BijOn ψ (sphere 0 1) (sphere 0 1))
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ z, 1 ≤ ‖z‖ → h z = z) ∧ h 0 = 0 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, h (s : ℂ) = ψ (s : ℂ) := by
  classical
  set τ : ℂ → ℂ := Function.invFunOn ψ (sphere 0 1)
  have hτc : ContinuousOn τ (sphere 0 1) := by
    have := continuousOn_invFunOn_of_isCompact (isCompact_sphere (0 : ℂ) 1)
      (hc.mono sphere_subset_closedBall) hs.injOn
    rwa [hs.image_eq] at this
  have hτ : MapsTo τ (sphere 0 1) (sphere 0 1) := hs.surjOn.mapsTo_invFunOn
  have hψτ : ∀ e ∈ sphere (0 : ℂ) 1, ψ (τ e) = e := fun e he => hs.invOn_invFunOn.2 he
  have hτψ : ∀ e ∈ sphere (0 : ℂ) 1, τ (ψ e) = e := fun e he => hs.invOn_invFunOn.1 he
  set E : ℂ → ℂ := fun z => (‖z‖ : ℂ) * τ ((‖z‖ : ℂ)⁻¹ * z)
  have hunit : ∀ z : ℂ, z ≠ 0 → (‖z‖ : ℂ)⁻¹ * z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  have hEn : ∀ z, ‖E z‖ = ‖z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [E]
    · simp only [E]
      rw [norm_mul, Complex.norm_real, norm_norm,
        mem_sphere_zero_iff_norm.1 (hτ (hunit z hz)), mul_one]
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, show E 0 = 0 by simp [E]]
      refine squeeze_zero_norm (fun w => (hEn w).le) ?_
      simpa using (continuous_norm (E := ℂ)).tendsto 0
    · have hn : ContinuousAt (fun w : ℂ => (‖w‖ : ℂ)) z :=
        (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      refine hn.mul ((hτc _ (hunit z hz)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(hn.inv₀ (by simpa using hz)).mul continuousAt_id, ?_⟩))
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw using hunit w hw
  have hE : ∀ e ∈ sphere (0 : ℂ) 1, E e = τ e := fun e he => by
    simp [E, mem_sphere_zero_iff_norm.1 he]
  have hEi : Function.Injective E := fun v w e => by
    have hn : ‖v‖ = ‖w‖ := by rw [← hEn v, e, hEn w]
    rcases eq_or_ne w 0 with rfl | hw
    · exact norm_eq_zero.1 (hn.trans norm_zero)
    · have hv : v ≠ 0 := fun h => hw (norm_eq_zero.1 (by rw [← hn, h, norm_zero]))
      simp only [E, hn] at e
      have e' := congrArg ψ (mul_left_cancel₀ (by simpa using hw) e)
      rw [hψτ _ (hn ▸ hunit v hv), hψτ _ (hunit w hw)] at e'
      exact mul_left_cancel₀ (inv_ne_zero (by simpa using hw)) e'
  have hEs : ∀ w ∈ closedBall (0 : ℂ) 1, ∃ z ∈ closedBall (0 : ℂ) 1, E z = w := fun w hw => by
    rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨0, by simp, by simp [E]⟩
    · set u := (‖w‖ : ℂ)⁻¹ * w
      have hψu : ψ u ∈ sphere (0 : ℂ) 1 := hs.mapsTo (hunit w hw0)
      have hn : ‖(‖w‖ : ℂ) * ψ u‖ = ‖w‖ := by
        rw [norm_mul, Complex.norm_real, norm_norm, mem_sphere_zero_iff_norm.1 hψu, mul_one]
      refine ⟨(‖w‖ : ℂ) * ψ u, by rwa [mem_closedBall_zero_iff, hn, ← mem_closedBall_zero_iff], ?_⟩
      have hw' : (‖w‖ : ℂ) ≠ 0 := by simpa using hw0
      simp only [E]
      rw [hn, inv_mul_cancel_left₀ hw', hτψ u (hunit w hw0), mul_inv_cancel_left₀ hw']
  have hEb : ∀ z ∈ closedBall (0 : ℂ) 1, E z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rwa [mem_closedBall_zero_iff, hEn, ← mem_closedBall_zero_iff]
  set g : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then ψ (E z) else z
  have hin : ∀ z ∈ closedBall (0 : ℂ) 1, g z = ψ (E z) := fun z hz =>
    if_pos (mem_closedBall_zero_iff.1 hz)
  have hout : ∀ z, 1 ≤ ‖z‖ → g z = z := fun z hz => by
    rcases hz.eq_or_lt with h | h
    · rw [hin z (mem_closedBall_zero_iff.2 h.ge), hE z (mem_sphere_zero_iff_norm.2 h.symm),
        hψτ z (mem_sphere_zero_iff_norm.2 h.symm)]
    · exact if_neg h.not_ge
  have hgc : Continuous g := by
    rw [← continuousOn_univ, show (univ : Set ℂ) = closedBall 0 1 ∪ {z | 1 ≤ ‖z‖} from
      (eq_univ_of_forall fun z => (le_total ‖z‖ 1).imp mem_closedBall_zero_iff.2 id).symm]
    exact ((hc.comp hEc.continuousOn hEb).congr hin).union_of_isClosed
      (continuousOn_id.congr hout) isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
  have hgb : Function.Bijective g := by
    refine ⟨fun v w e => ?_, fun w => ?_⟩
    · rcases le_or_gt ‖v‖ 1 with hv | hv <;> rcases le_or_gt ‖w‖ 1 with hw | hw
      · rw [hin v (mem_closedBall_zero_iff.2 hv), hin w (mem_closedBall_zero_iff.2 hw)] at e
        exact hEi (hb.injOn (hEb v (mem_closedBall_zero_iff.2 hv))
          (hEb w (mem_closedBall_zero_iff.2 hw)) e)
      · rw [hin v (mem_closedBall_zero_iff.2 hv), hout w hw.le] at e
        exact absurd (mem_closedBall_zero_iff.1 (e ▸ hb.mapsTo (hEb v
          (mem_closedBall_zero_iff.2 hv)))) hw.not_ge
      · rw [hout v hv.le, hin w (mem_closedBall_zero_iff.2 hw)] at e
        exact absurd (mem_closedBall_zero_iff.1 (e ▸ hb.mapsTo (hEb w
          (mem_closedBall_zero_iff.2 hw)))) hv.not_ge
      · rwa [hout v hv.le, hout w hw.le] at e
    · rcases le_or_gt ‖w‖ 1 with hw | hw
      · obtain ⟨u, hu, rfl⟩ := hb.surjOn (mem_closedBall_zero_iff.2 hw)
        obtain ⟨z, hz, rfl⟩ := hEs u hu
        exact ⟨z, hin z hz⟩
      · exact ⟨w, hout w hw.le⟩
  have hgo : IsOpenMap g := fun U hU =>
    isOpen_image_of_continuousOn_injOn (E := ℂ) hU hgc.continuousOn hgb.injective.injOn
  refine ⟨(Equiv.ofBijective g hgb).toHomeomorphOfContinuousOpen hgc hgo, hout, ?_, fun s hs' => ?_⟩
  · show g 0 = 0
    rw [hin 0 (by simp), show E 0 = 0 by simp [E], h0]
  · show g s = _
    have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs'.1]
    rw [hin _ (by rw [mem_closedBall_zero_iff, hsn]; exact hs'.2)]
    congr 1
    simp only [E, hsn]
    rcases hs'.1.eq_or_lt with rfl | h
    · simp
    · rw [inv_mul_cancel₀ (by exact_mod_cast h.ne'),
        show τ 1 = 1 by simpa [h1] using hτψ 1 (by simp), mul_one]

namespace IdealTriangulation

variable {S : MarkedSurface} {T U : IdealTriangulation S} {a : Fin T.numEdges}
  {π : Fin T.numEdges ≃ Fin U.numEdges} {φ : S.carrier ≃ₜ S.carrier}

/-- **No exchange inside a self-folded face**: an edge in place of its inner edge is isotopic to
that edge. -/
theorem MatchesOff.isIsotopic_of_folded (h : T.MatchesOff U a π φ) {f : Fin T.numFaces}
    {n : Fin 3} (h₀ : T.side f n = a) (h₁ : T.side f (n + 1) = a) :
    (T.edge a).IsIsotopic (U.edge (π a)) := by
  classical
  obtain ⟨g, m, k₀, k₁⟩ := h.exists_folded h₀ h₁
  obtain ⟨C, hC⟩ := T.exists_foldedChart (h₁.trans h₀.symm)
  obtain ⟨C', hC'⟩ := U.exists_foldedChart (k₁.trans k₀.symm)
  have hreg : ∀ (V : IdealTriangulation S) (f : Fin V.numFaces) (n : Fin 3) {b : Fin V.numEdges},
      V.side f n = b → V.side f (n + 1) = b →
        V.edgeRegion b = V.openFace f ∪ (V.edge b).inner := fun V f n b e₀ e₁ => by
    rw [edgeRegion_eq_of_sides e₀ e₁ fun e =>
      (show ∀ k : Fin 3, k ≠ k + 1 by decide) n (congrArg Prod.snd e), union_self]
  set B := closedBall (0 : ℂ) 1
  set D := ball (0 : ℂ) 1 \ {0}
  have hDB : D ⊆ B := fun z hz => ball_subset_closedBall hz.1
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have himg : C '' D = (φ.symm ∘ C') '' D := by
    rw [image_comp, hC.image_punctured, hC'.image_punctured, k₀, ← hreg U g m k₀ k₁,
      h₀, ← hreg T f n h₀ h₁, ← h.image_edgeRegion]
    exact (φ.symm_image_image _).symm
  have hval : ∀ (G : ℂ → S.carrier), (fun z : B => G z) '' (Subtype.val ⁻¹' D) = G '' D :=
    fun G => Set.ext fun y => ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, e⟩,
      fun ⟨z, hz, e⟩ => ⟨⟨z, hDB hz⟩, hz, e⟩⟩
  have hdense : Dense (Subtype.val ⁻¹' D : Set B) := by
    rw [Subtype.dense_iff, Subtype.image_preimage_coe, inter_eq_right.2 hDB]
    exact closedBall_subset_closure_punctured
  obtain ⟨Ψ, hΨ, hΨD⟩ := exists_homeomorph_of_finite_fibres (f := fun z : B => C z)
    (g := fun z : B => φ.symm (C' z)) (D := Subtype.val ⁻¹' D) (E := Subtype.val ⁻¹' D)
    hC.continuousOn.domRestrict (φ.symm.continuous.comp hC'.continuousOn.domRestrict)
    (fun y => ((hC.finite_fibre y).preimage Subtype.val_injective.injOn).subset
      fun z hz => ⟨z.2, hz⟩)
    (fun y => ((hC'.finite_fibre (φ y)).preimage Subtype.val_injective.injOn).subset
      fun z hz => ⟨z.2, φ.symm_apply_eq.1 hz⟩)
    (fun x hx x' e => Subtype.ext (hC.eq_of_apply_eq x hx x' x'.2 e))
    (fun x hx x' e => Subtype.ext (hC'.eq_of_apply_eq x hx x' x'.2 (φ.symm.injective e)))
    hdense hdense (by rw [hval, show (fun z : B => φ.symm (C' z)) = fun z : B => (φ.symm ∘ C') z
      from rfl, hval, himg])
    (fun x _ hN => exists_nhds_isPreconnected_punctured x hN)
    (fun x _ hN => exists_nhds_isPreconnected_punctured x hN)
  let ψ : ℂ → ℂ := fun z => if hz : z ∈ B then Ψ ⟨z, hz⟩ else z
  have hψ : ∀ z (hz : z ∈ B), ψ z = Ψ ⟨z, hz⟩ := fun z hz => dif_pos hz
  have hψc : ContinuousOn ψ B := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    rw [show B.domRestrict ψ = fun z => (Ψ z : ℂ) from funext fun z => hψ z z.2]
    fun_prop
  have hψb : BijOn ψ B B := by
    refine ⟨fun z hz => hψ z hz ▸ (Ψ _).2, fun x hx y hy e => ?_, fun x hx => ?_⟩
    · rw [hψ x hx, hψ y hy] at e
      exact congrArg Subtype.val (Ψ.injective (Subtype.ext e))
    · refine ⟨Ψ.symm ⟨x, hx⟩, (Ψ.symm _).2, ?_⟩
      rw [hψ _ (Ψ.symm _).2, Subtype.coe_eta, Ψ.apply_symm_apply]
  have hψD : ∀ z ∈ B, ψ z ∈ D ↔ z ∈ D := fun z hz => by
    have hm := Ψ.injective.mem_set_image (s := Subtype.val ⁻¹' D) (a := ⟨z, hz⟩)
    rw [hΨD] at hm
    simpa [hψ z hz] using hm
  have hψe : ∀ z ∈ B, C (ψ z) = φ.symm (C' z) := fun z hz => by rw [hψ z hz]; exact hΨ ⟨z, hz⟩
  -- the boundary circle goes to the circle and the centre to the centre
  have hcases : ∀ z ∈ B, z ∉ D → z = 0 ∨ ‖z‖ = 1 := fun z hz hn => by
    rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with e | e
    · exact .inr e
    · exact .inl (by_contra fun h0 => hn ⟨mem_ball_zero_iff.2 e, h0⟩)
  have hnorm : ∀ z ∈ sphere (0 : ℂ) 1, ‖ψ z‖ = 1 := by
    intro z hz
    have hS : sphere (0 : ℂ) 1 ⊆ B := sphere_subset_closedBall
    have hnD : ∀ w ∈ sphere (0 : ℂ) 1, ψ w ∉ D := fun w hw hm =>
      ((hψD w (hS hw)).1 hm).1.ne' (mem_sphere_zero_iff_norm.1 hw ▸ (dist_zero_right w).symm)
    have hmaps : MapsTo (fun w => ‖ψ w‖) (sphere (0 : ℂ) 1) {0, 1} := fun w hw => by
      rcases hcases _ (hψb.mapsTo (hS hw)) (hnD w hw) with e | e <;> simp [e]
    have hconst : ∀ w ∈ sphere (0 : ℂ) 1, ‖ψ w‖ = ‖ψ z‖ := fun w hw =>
      (isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ) 1)
        |>.constant_of_mapsTo (T := {0, 1}) (Set.toFinite _).isDiscrete
          ((hψc.mono hS).norm) hmaps hw hz
    rcases hmaps hz with e | e
    · exfalso
      have h₁ : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
      have h₂ : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
      have := hψb.injOn (hS h₁) (hS h₂) ((norm_eq_zero.1 ((hconst 1 h₁).trans e)).trans
        (norm_eq_zero.1 ((hconst (-1) h₂).trans e)).symm)
      norm_num at this
    · exact e
  have hψ0 : ψ 0 = 0 := by
    have h0B : (0 : ℂ) ∈ B := by simp [B]
    rcases hcases _ (hψb.mapsTo h0B) (fun hm => ((hψD 0 h0B).1 hm).2 rfl) with e | e
    · exact e
    · exfalso
      -- the circle would go onto two different sets
      obtain ⟨z, hz, hze⟩ := hψb.surjOn h0B
      rcases hcases z hz (fun hm => ((hψD z hz).2 hm).2 hze) with rfl | hzn
      · rw [hze] at e; simp at e
      · have := hnorm z (mem_sphere_zero_iff_norm.2 hzn)
        rw [hze] at this; simp at this
  have hψs : BijOn ψ (sphere 0 1) (sphere 0 1) := by
    refine ⟨fun z hz => mem_sphere_zero_iff_norm.2 (hnorm z hz),
      hψb.injOn.mono sphere_subset_closedBall, fun w hw => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hψb.surjOn (sphere_subset_closedBall hw)
    rcases hcases z hz (fun hm => ((hψD z hz).2 hm).1.ne'
      (mem_sphere_zero_iff_norm.1 hw ▸ (dist_zero_right _).symm)) with rfl | hzn
    · rw [hψ0] at hw; simp at hw
    · exact ⟨z, mem_sphere_zero_iff_norm.2 hzn, rfl⟩
  have hψ1 : ψ 1 = 1 := by
    have h1B : (1 : ℂ) ∈ B := by simp [B]
    have hm : C (ψ 1) ∈ S.marked := by
      rw [hψe 1 h1B]
      exact (apply_mem_marked_iff h.isotopic.symm).2 ((hC'.mem_marked_iff 1 h1B).2 (.inr rfl))
    refine ((hC.mem_marked_iff _ (hψb.mapsTo h1B)).1 hm).resolve_left fun e => ?_
    have := hnorm 1 (by simp)
    rw [e] at this
    simp at this
  obtain ⟨k, hkout, hk0, hks⟩ := exists_homeomorph_radius hψc hψb hψs hψ0 hψ1
  obtain ⟨H, hHc, hHb, hH0, hH1, hHout, hHcentre⟩ := exists_alexander_center k hkout
  have hC0 : C 0 ∈ S.marked := (hC.mem_marked_iff 0 (by simp)).2 (.inl rfl)
  have hopen : IsOpen (C '' ball 0 1) := by
    set L : EuclideanPlane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    have e : C '' ball 0 1 = (C ∘ L) '' (L ⁻¹' ball 0 1) := by
      rw [image_comp, image_preimage_eq _ L.surjective]
    rw [e]
    exact isOpen_image_of_plane_injOn (isOpen_ball.preimage L.continuous)
      ((hC.continuousOn.mono ball_subset_closedBall).comp L.continuous.continuousOn
        fun z hz => hz) (hC.injOn.comp L.injective.injOn fun z hz => hz)
  have hoff : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → C z ∉ C '' ball 0 1 := by
    rintro z hz hz1 ⟨w, hw, e⟩
    have hn := mem_sphere_zero_iff_norm.1 hz
    rcases eq_or_ne w 0 with rfl | hw0
    · rcases (hC.mem_marked_iff z (sphere_subset_closedBall hz)).1 (e ▸ hC0) with rfl | rfl
      · simp at hn
      · exact hz1 rfl
    · have he : z = w := hC.eq_of_apply_eq w ⟨hw, hw0⟩ z (sphere_subset_closedBall hz) e.symm
      exact (mem_ball_zero_iff.1 hw).ne (he ▸ hn)
  -- the centre and the corner on the circle are different marked points
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, C z ∉ C '' ball 0 1 := by
    intro z hz
    rcases eq_or_ne z 1 with rfl | hz1
    swap
    · exact hoff z hz hz1
    intro hm
    have hmem : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ sphere (0 : ℂ) 1 := fun t => by simp
    have hc₁ : ContinuousAt (fun t : ℝ => C (Circle.exp t)) 0 :=
      ((hC.continuousOn.comp_continuous (by fun_prop)
        fun t => sphere_subset_closedBall (hmem t))).continuousAt
    have hnhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), C (Circle.exp t) ∈ C '' ball 0 1 :=
      nhdsWithin_le_nhds (hc₁.preimage_mem_nhds (hopen.mem_nhds (by simpa using hm)))
    obtain ⟨t, ht, htI⟩ := (hnhds.and (Ioo_mem_nhdsGT Real.two_pi_pos)).exists
    refine hoff _ (hmem t) (fun e => ?_) ht
    obtain ⟨j, hj⟩ := Circle.exp_eq_one.1 (Subtype.ext e)
    have h₁ : (0 : ℝ) < j := by nlinarith [htI.1, Real.two_pi_pos]
    have h₂ : (j : ℝ) < 1 := by nlinarith [htI.2, Real.two_pi_pos]
    have : 0 < j ∧ j < 1 := ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    omega
  obtain ⟨φ₁, hφ₁, -, hmove⟩ := exists_isIsotopicToId_of_supported (isCompact_closedBall 0 1)
    ball_subset_closedBall hC.continuousOn hC.injOn hopen
    (fun z hz hn => hsph z ((ball_union_sphere (x := (0 : ℂ)) ▸ hz).resolve_left hn))
    hHc hHb hH0 (fun t x hx => hHout t x (not_lt.1 (mt mem_ball_zero_iff.2 hx)))
    fun t z hz hm => by
      rcases (hC.mem_marked_iff z (ball_subset_closedBall hz)).1 hm with rfl | rfl
      · exact hHcentre hk0 t
      · simp at hz
  refine IdealArc.IsIsotopic.of_isotopicToId (φ := φ₁.trans φ) (hφ₁.trans h.isotopic) ?_
  rw [← h₀, ← hC.image_radius, h₀, ← k₀, ← hC'.image_radius, image_image, image_image]
  rw [image_image]
  refine image_congr fun s hs => ?_
  have hsI := Ioo_subset_Icc_self hs
  have hsB : (s : ℂ) ∈ B := by
    simpa [B, mem_closedBall_zero_iff, abs_of_nonneg hsI.1] using hsI.2
  show φ (φ₁ (C s)) = C' s
  rw [hmove _ hsB, hH1, hks s hsI, hψe _ hsB, φ.apply_symm_apply]

end IdealTriangulation

end Canon

end
