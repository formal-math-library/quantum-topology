import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Finger
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafShape
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Mirror
import Canon.Other.Proofs.Lemmas.Knot.BridgeSum.Subadditive

/-!
# Making a leaf outer

By induction on the critical values below it, every point off the placed sphere gets a descent to
the origin by fingers inside its distance from the origin. Applied just above the summit of a leaf
below, this puts the twin of the leaf on the side of the origin. A leaf above is first turned into
one below by passing to the mirror.

## Main statements

* `Canon.BridgeSphere.exists_descends_move`;
* `Canon.BridgeSphere.exists_isOuter_down`;
* `Canon.BridgeSphere.exists_outer`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A point that an isotopy fixes at time one lies in the image of a set exactly when it lies in
the set. -/
lemma mem_image_toFun_of_fixed {θ : AmbientIsotopy} {S : Set E} {p : E}
    (h : θ.toFun 1 p = p) : p ∈ θ.toFun 1 '' S ↔ p ∈ S :=
  ⟨fun ⟨_, hq, hqp⟩ => θ.injective_at 1 (hqp.trans h.symm) ▸ hq, fun hp => ⟨p, hp, h⟩⟩

/-- A descent outside a ball survives a move that fixes the points outside it. -/
lemma Descends.move {φ θ : AmbientIsotopy} {y z : E}
    (h : Descends (φ.toFun 1 '' Metric.sphere 0 1) y z)
    (hθ : ∀ p : E, ‖z‖ ≤ ‖p‖ → θ.toFun 1 p = p) :
    Descends ((φ.trans θ).toFun 1 '' Metric.sphere 0 1) y z := by
  refine h.congr fun p hp hn => ?_
  rw [show (φ.trans θ).toFun 1 '' Metric.sphere 0 1 =
    θ.toFun 1 '' (φ.toFun 1 '' Metric.sphere 0 1) by rw [image_image]; rfl] at hp
  exact (mem_image_toFun_of_fixed (hθ p hn.1)).1 hp

/-- The distance from the origin of the point over the centre of a bowl. -/
lemma norm_symm_axis (e : E ≃ₗᵢ[ℝ] E) {r : ℝ} (hr : 0 ≤ r) : ‖e.symm !₂[0, 0, r]‖ = r := by
  rw [LinearIsometryEquiv.norm_map, ← pow_left_inj₀ (norm_nonneg _) hr two_ne_zero,
    norm_vec_sq (0, 0)]
  simp [footSq]

/-- A bowl shrinks into every neighbourhood of its bottom, the window as narrow as wished. -/
lemma IsBowl.exists_shrink {φ : AmbientIsotopy} {x : E} {e : E ≃ₗᵢ[ℝ] E} {a δ η μ C : ℝ}
    {P : ℝ × ℝ → ℝ} (h : IsBowl φ x e a δ η μ C P) {U : Set E} (hU : U ∈ 𝓝 (φ.toFun 1 x))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ' η', IsBowl φ x e a δ' η' μ C P ∧ η' ≤ κ ∧ η' ≤ η ∧ δ' ≤ δ ∧
      ∀ p : E, footSq (foot (e p)) < δ' ^ 2 → |e p 2 - a| < η' → p ∈ U := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  set η' := min (r / 2) (min κ η)
  have hη' : 0 < η' := lt_min (half_pos hr) (lt_min hκ h.height_pos)
  have h0 : footSq (0 : ℝ × ℝ) < δ ^ 2 := by simpa [footSq] using pow_pos h.radius_pos 2
  have hc := ((h.smooth.continuousOn.continuousAt ((isOpen_disc δ).mem_nhds h0)).sub
    (continuousAt_const (y := a))).abs.preimage_mem_nhds
      (Iio_mem_nhds (by simp [h.apply_zero, hη'] : |P 0 - a| < η'))
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 hc
  set δ' := min (r / 2) (min s δ)
  have hδ' : 0 < δ' := lt_min (half_pos hr) (lt_min hs h.radius_pos)
  have hsub : ∀ u, footSq u < δ' ^ 2 → footSq u < δ ^ 2 := fun u hu =>
    hu.trans_le (pow_le_pow_left₀ hδ'.le ((min_le_right _ _).trans (min_le_right _ _)) 2)
  refine ⟨δ', η',
    { h with
      radius_pos := hδ'
      height_pos := hη'
      height_lt := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt h.height_lt
      smooth := h.smooth.mono hsub
      window := fun u hu => hs' ?_
      graph := fun p hp hp' => h.graph p (hsub _ hp)
        (hp'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rises := fun u hu => h.rises u (hsub u hu)
      bound := fun u hu => h.bound u (hsub u hu) },
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_right _ _), fun p hp hp' => hball ?_⟩
  · rw [mem_ball_zero_iff]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hs.le two_ne_zero).1
      ((sq_norm_le_footSq u).trans_lt (hu.trans_le
        (pow_le_pow_left₀ hδ'.le ((min_le_right _ _).trans (min_le_left _ _)) 2)))
  · rw [Metric.mem_ball, ← e.dist_map, h.apply_eq, dist_eq_norm]
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 ?_
    have hf : foot (e p - !₂[0, 0, a]) = foot (e p) := by simp [foot]
    rw [norm_sq_eq_foot, hf]
    have h1 : (e p 2 - a) ^ 2 < η' ^ 2 := by
      rw [← sq_abs (e p 2 - a)]
      exact pow_lt_pow_left₀ hp' (abs_nonneg _) two_ne_zero
    have h2 : η' ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ hη'.le (min_le_left _ _) 2
    have h3 : δ' ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ hδ'.le (min_le_left _ _) 2
    simp only [PiLp.sub_apply, Matrix.cons_val]
    nlinarith

/-- Every point off the placed sphere descends to the origin after a move that fixes the knot and
what is no nearer the origin, keeping the critical points on the sphere. -/
theorem exists_descends_move {M : Knot} {φ : AmbientIsotopy} (hpos : IsPosition M φ) {y : E}
    (hy : y ∉ φ.toFun 1 '' Metric.sphere 0 1) :
    ∃ θ : AmbientIsotopy, (∀ t, θ.toFun 1 (φ.toFun 1 (M.curve t)) = φ.toFun 1 (M.curve t)) ∧
      (∀ p : E, ‖y‖ ≤ ‖p‖ → θ.toFun 1 p = p) ∧ IsPosition M (φ.trans θ) ∧
      sphereCritical (radialHeight (φ.trans θ)) = sphereCritical (radialHeight φ) ∧
      Descends ((φ.trans θ).toFun 1 '' Metric.sphere 0 1) y 0 := by
  induction hn : {x ∈ sphereCritical (radialHeight φ) | radialHeight φ x < ‖y‖ ^ 2}.ncard
    using Nat.strong_induction_on generalizing φ y with
  | _ n ih =>
  rcases exists_descends_zero_or_bowl hpos.ne_zero hpos.morse hy with h0 |
    ⟨x, e, a, δ₀, η₀, μ, C, P, hb₀, hx, hay, hdesc⟩
  · exact ⟨.refl, fun _ => rfl, fun _ _ => rfl, hpos, rfl, h0⟩
  set γ : ℝ → E := fun t => φ.toFun 1 (M.curve t)
  have hγc : IsCompact (range γ) := by
    rw [show range γ = φ.toFun 1 '' range M.curve from range_comp _ _]
    exact (M.1.isCompact_range_curve _).image (φ.smooth_at 1).continuous
  have hxγ : φ.toFun 1 x ∉ range γ := by
    rintro ⟨t, ht⟩
    have hxt : M.curve t = x := φ.injective_at 1 ht
    exact hpos.regular t (by rw [hxt]; exact hb₀.norm_eq) x hx (by rw [hxt])
  obtain ⟨δ₁, η₁, hb₁, -, -, -, hbox₁⟩ :=
    hb₀.exists_shrink (hγc.isClosed.isOpen_compl.mem_nhds hxγ) hb₀.height_pos
  obtain ⟨δ₂, η₂, hb₂, hη₂₁, -, hδ₂₁, -⟩ := hb₁.exists_shrink univ_mem (half_pos hb₁.height_pos)
  obtain ⟨k, ⟨hk0, hkη⟩, hdk⟩ := hdesc η₂ hb₂.height_pos
  set b := a - η₂ with hbdef
  have hη₂ : η₂ < η₁ := hη₂₁.trans_lt (half_lt_self hb₁.height_pos)
  have hb0 : 0 < b := sub_pos.2 hb₂.height_lt
  have hba : b < a := sub_lt_self a hb₂.height_pos
  set X := φ.toFun 1 '' Metric.sphere 0 1
  have haxis : ∀ r ∈ Ico b a, e.symm !₂[0, 0, r] ∉ X ∪ range γ := by
    intro r hr
    set p := e.symm !₂[0, 0, r]
    have hep : e p = !₂[0, 0, r] := e.apply_symm_apply _
    have hfoot : foot (e p) = 0 := by rw [hep]; simp [foot]
    have h1 : footSq (foot (e p)) < δ₁ ^ 2 := by
      simpa [hfoot, footSq] using pow_pos hb₁.radius_pos 2
    have h2 : |e p 2 - a| < η₁ := by
      rw [hep]
      simp only [Matrix.cons_val]
      rw [abs_lt]
      constructor <;> linarith [hr.1, hr.2, hb₁.height_pos]
    rintro (h | h)
    · have := (hb₁.graph p h1 h2).1 h
      rw [hfoot, hb₁.apply_zero, hep] at this
      simp only [Matrix.cons_val] at this
      linarith [hr.2]
    · exact hbox₁ p h1 h2 h
  have hy' : e.symm !₂[0, 0, b] ∉ X := fun h => haxis b ⟨le_rfl, hba⟩ (.inl h)
  have hfew : {z ∈ sphereCritical (radialHeight φ) |
      radialHeight φ z < ‖e.symm !₂[0, 0, b]‖ ^ 2}.ncard < n := by
    rw [← hn, norm_symm_axis e hb0.le]
    have hxa : radialHeight φ x = a ^ 2 := by
      rw [radialHeight, ← e.norm_map, hb₀.apply_eq, norm_vec_sq (0, 0)]
      simp [footSq]
    refine ncard_lt_ncard ⟨fun z hz => ⟨hz.1, hz.2.trans (pow_lt_pow_left₀ (hba.trans hay) hb0.le
      two_ne_zero)⟩, fun hsub => ?_⟩
      ((hpos.morse.finite_sphereCritical (contDiff_radialHeight φ)).subset fun z hz => hz.1)
    have hxin := hsub ⟨hx, by rw [hxa]; exact pow_lt_pow_left₀ hay (by linarith) two_ne_zero⟩
    have := hxin.2
    rw [hxa] at this
    linarith [pow_le_pow_left₀ hb0.le hba.le 2]
  obtain ⟨θ₁, hk₁, hf₁, hpos₁, hcrit₁, hd₁⟩ := ih _ hfew hpos hy' rfl
  rw [norm_symm_axis e hb0.le] at hf₁
  set φ₁ := φ.trans θ₁
  have himg : φ₁.toFun 1 '' Metric.sphere 0 1 = θ₁.toFun 1 '' X := by rw [image_image]; rfl
  have hsame : ∀ p : E, b ≤ ‖p‖ → (p ∈ φ₁.toFun 1 '' Metric.sphere 0 1 ↔ p ∈ X) := fun p hp => by
    rw [himg]; exact mem_image_toFun_of_fixed (hf₁ p hp)
  have hγ₁ : (fun t => φ₁.toFun 1 (M.curve t)) = γ := funext hk₁
  have hfix₁ : θ₁.toFun 1 (φ.toFun 1 x) = φ.toFun 1 x := hf₁ _ (by
    rw [← e.norm_map, hb₀.apply_eq, ← LinearIsometryEquiv.norm_map e.symm,
      norm_symm_axis e (by linarith)]
    exact hba.le)
  have hbig : ∀ p : E, |e p 2 - a| < η₂ → b ≤ ‖p‖ := fun p hp => by
    rw [← e.norm_map p]
    have h1 : |e p 2| ≤ ‖e p‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (e p) 2)
    linarith [(abs_lt.1 hp).1, le_abs_self (e p 2)]
  have hb₂' : IsBowl φ₁ x e a δ₂ η₂ μ C P :=
    { hb₂ with
      apply_eq := by
        show e (θ₁.toFun 1 (φ.toFun 1 x)) = _
        rw [hfix₁, hb₂.apply_eq]
      graph := fun p hp hp' => (hsame p (hbig p hp')).trans (hb₂.graph p hp hp') }
  have hknot : ∀ p : E, footSq (foot (e p)) < δ₂ ^ 2 → |e p 2 - a| < η₂ →
      p ∉ range fun t => φ₁.toFun 1 (M.curve t) := fun p hp hp' => by
    rw [hγ₁]
    exact hbox₁ p (hp.trans_le (pow_le_pow_left₀ hb₂.radius_pos.le hδ₂₁ 2)) (hp'.trans hη₂)
  have hfree : ∀ r ∈ Ico b a, e.symm !₂[0, 0, r] ∉
      φ₁.toFun 1 '' Metric.sphere 0 1 ∪ range fun t => φ₁.toFun 1 (M.curve t) := by
    intro r hr
    rw [hγ₁]
    rintro (h | h)
    · exact haxis r hr (.inl ((hsame _ (by rw [norm_symm_axis e (hb0.le.trans hr.1)]; exact hr.1)).1 h))
    · exact haxis r hr (.inr h)
  obtain ⟨θ₂, hk₂, hf₂, hpos₂, hcrit₂, hd₂⟩ :=
    exists_finger hpos₁ hb₂' (hcrit₁ ▸ hx) hknot hb0 hba hfree hd₁ hk0 hkη
  have hnk : ‖e.symm !₂[0, 0, a + k]‖ = a + k := norm_symm_axis e (by linarith)
  have hky : a + k ≤ ‖y‖ := hnk ▸ hdk.1
  refine ⟨θ₁.trans θ₂, fun t => ?_, fun p hp => ?_, hpos₂, hcrit₂.trans hcrit₁, ?_⟩
  · show θ₂.toFun 1 (θ₁.toFun 1 (φ.toFun 1 (M.curve t))) = _
    rw [hk₁]
    have := hk₂ t
    rwa [show φ₁.toFun 1 (M.curve t) = γ t from congrFun hγ₁ t] at this
  · show θ₂.toFun 1 (θ₁.toFun 1 p) = p
    rw [hf₁ p (by linarith), hf₂ p (by linarith)]
  · exact ((hdk.move fun p hp => hf₁ p (by rw [hnk] at hp; linarith)).move
      fun p hp => hf₂ p (by rw [hnk] at hp; exact hp)).trans hd₂

variable {M : Knot} {φ : AmbientIsotopy} {σ m : E} {D : Set E}

/-- A leaf below becomes outer after fingers inside the level of its saddle, which fix the knot and
every point at least as high as the saddle: the twin is joined to a point off the placed sphere,
from which a descent to the origin is made. -/
theorem exists_isOuter_down (hpos : IsPosition M φ)
    (hl : IsLeaf (directedHeight true φ) σ m D) :
    ∃ φ', IsPosition M φ' ∧
      sphereCritical (radialHeight φ') = sphereCritical (radialHeight φ) ∧
      maxima φ' M = maxima φ M ∧ IsLeaf (directedHeight true φ') σ m D ∧
      IsOuter true φ' σ D ∧
      (∀ t, φ'.toFun 1 (M.curve t) = φ.toFun 1 (M.curve t)) ∧
      (∀ x, radialHeight φ σ ≤ radialHeight φ x → φ'.toFun 1 x = φ.toFun 1 x) ∧
      ∀ x, radialHeight φ' x < radialHeight φ σ ↔ radialHeight φ x < radialHeight φ σ := by
  have hg : ContDiff ℝ ∞ (directedHeight true φ) := contDiff_const.mul (contDiff_radialHeight φ)
  have hdir : ∀ (ψ : AmbientIsotopy) x, directedHeight true ψ x = -radialHeight ψ x := fun ψ x => by
    simp [directedHeight, sign]
  obtain ⟨y, hyD, hy1, hyσ, hyc⟩ := hl.twin
  set R := ‖φ.toFun 1 σ‖
  have hσ : radialHeight φ σ = R ^ 2 := rfl
  have hyR : ‖φ.toFun 1 y‖ < R := by
    rw [hdir, hdir, neg_lt_neg_iff] at hyσ
    exact pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 hyσ
  have hycl : y ∉ closure D := fun h => by
    rcases (hl.mem_closure_imp hg.continuous h).2 with h | h
    exacts [hyD h, hyσ.ne' h]
  -- a point off the sphere joined to the twin off the leaf
  set O := Metric.ball (0 : E) R ∩ (φ.toFun 1 '' closure D)ᶜ
  have hO : O ∈ 𝓝 (φ.toFun 1 y) := (Metric.isOpen_ball.inter
    (hl.isCompact_closure.image (φ.smooth_at 1).continuous).isClosed.isOpen_compl).mem_nhds
      ⟨mem_ball_zero_iff.2 hyR, fun h => hycl ((φ.injective_at 1).mem_set_image.1 h)⟩
  obtain ⟨sd, y₀, -, rfl⟩ := exists_mem_closedBall_sphereChart_eq hy1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((contDiff_thickChart φ sd).continuous.continuousAt.preimage_mem_nhds
      (x := (y₀, (0 : ℝ))) (by rw [thickChart_zero]; exact hO))
  set t := min (r / 2) 1
  have ht : 0 < t := lt_min (half_pos hr) one_pos
  set T := (fun w : ℝ => thickChart φ sd (y₀, w)) '' Icc 0 t
  have hT : IsPreconnected T := isPreconnected_Icc.image _
    ((contDiff_thickChart φ sd).continuous.comp (by fun_prop)).continuousOn
  have hTO : T ⊆ O := image_subset_iff.2 fun w hw => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_0_eq_abs, abs_of_nonneg hw.1]
    exact max_lt hr ((hw.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr)))
  set q := thickChart φ sd (y₀, t)
  have hqT : q ∈ T := ⟨t, right_mem_Icc.2 ht.le, rfl⟩
  have hq : q ∉ φ.toFun 1 '' Metric.sphere 0 1 := fun h =>
    ht.ne' ((thickChart_mem_sphere_iff (z := (y₀, t)) (by dsimp only; linarith)).1 h)
  have hqR : ‖q‖ < R := mem_ball_zero_iff.1 (hTO hqT).1
  obtain ⟨θ, hk, hf, hpos', hcrit, hd⟩ := exists_descends_move hpos hq
  set φ' := φ.trans θ
  have hfar : ∀ p : E, R ≤ ‖p‖ → θ.toFun 1 p = p := fun p hp => hf p (by linarith)
  have hin : ∀ p : E, ‖θ.toFun 1 p‖ < R ↔ ‖p‖ < R := fun p => by
    constructor <;> intro h <;> by_contra hp
    · rw [hfar p (not_lt.1 hp)] at h
      exact hp h
    · have := hfar _ (not_lt.1 hp)
      rw [θ.injective_at 1 this] at hp
      exact hp h
  have hσ' : radialHeight φ' σ = radialHeight φ σ := by
    show ‖θ.toFun 1 (φ.toFun 1 σ)‖ ^ 2 = _
    rw [hfar _ le_rfl]
    rfl
  have habove : ∀ x, directedHeight true φ' σ < directedHeight true φ' x ↔
      directedHeight true φ σ < directedHeight true φ x := fun x => by
    simp only [hdir, neg_lt_neg_iff, hσ']
    show ‖θ.toFun 1 (φ.toFun 1 x)‖ ^ 2 < R ^ 2 ↔ ‖φ.toFun 1 x‖ ^ 2 < R ^ 2
    rw [pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
    exact hin _
  have hcrit' : sphereCritical (directedHeight true φ') = sphereCritical (directedHeight true φ) := by
    rw [sphereCritical_directedHeight, sphereCritical_directedHeight, hcrit]
  have hleaf : IsLeaf (directedHeight true φ') σ m D := by
    refine ⟨hcrit' ▸ hl.saddle, ?_, hcrit' ▸ hl.critical, hl.mem_closure, ?_⟩
    · simpa only [habove] using hl.component
    · simpa only [habove] using hl.twin
  refine ⟨φ', hpos', hcrit, ?_, hleaf,
    ⟨sphereChart sd y₀, hyD, hy1, (habove _).2 hyσ, by simpa only [habove] using hyc, ?_⟩,
    hk, fun x hx => hfar _ ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (hσ ▸ hx : R ^ 2 ≤ ‖φ.toFun 1 x‖ ^ 2)), fun x => by
        have := habove x
        simp only [hdir, neg_lt_neg_iff, hσ'] at this
        exact this⟩
  · simp only [maxima]
    congr 2
    funext u
    show ‖θ.toFun 1 (φ.toFun 1 (M.curve u))‖ ^ 2 = _
    rw [hk]
    rfl
  -- the twin reaches the origin
  obtain ⟨S, hS, hqS, h0S, hSmem⟩ := hd.isPreconnected_image
  have hθq : θ.toFun 1 q = q := hf q le_rfl
  have hb : ∀ z, ‖z‖ < R → z ∉ φ'.toFun 1 '' D → z ∈ beyond true φ' σ D := fun z hz hzD => by
    refine ⟨?_, hzD⟩
    show directedHeight true φ' σ < sign true * ‖z‖ ^ 2
    rw [hdir, hσ', hσ]
    simp only [sign, if_true, neg_one_mul, neg_lt_neg_iff]
    exact pow_lt_pow_left₀ hz (norm_nonneg z) two_ne_zero
  have hT' : θ.toFun 1 '' T ⊆ beyond true φ' σ D := by
    rintro _ ⟨z, hz, rfl⟩
    refine hb _ ((hin z).2 (mem_ball_zero_iff.1 (hTO hz).1)) fun ⟨d, hd', hde⟩ => ?_
    exact (hTO hz).2 ⟨d, subset_closure hd', θ.injective_at 1 hde⟩
  have hS' : S ⊆ beyond true φ' σ D := fun z hz => by
    obtain ⟨hn, hzX⟩ := hSmem z hz
    refine hb z (hn.2.trans_lt hqR) fun h => hzX (image_mono ?_ h)
    exact fun x hx => mem_sphere_zero_iff_norm.2 (hl.of_mem hx).1
  have hpT : φ'.toFun 1 (sphereChart sd y₀) ∈ θ.toFun 1 '' T :=
    ⟨_, ⟨0, left_mem_Icc.2 ht.le, rfl⟩, by simp [φ', thickChart_zero, AmbientIsotopy.trans]⟩
  have hunion : IsPreconnected (θ.toFun 1 '' T ∪ S) :=
    (hT.image _ (θ.smooth_at 1).continuous.continuousOn).union q ⟨q, hqT, hθq⟩ hqS hS
  show (0 : E) ∈ closure _
  exact subset_closure (hunion.subset_connectedComponentIn (mem_union_left _ hpT)
    (union_subset hT' hS') (mem_union_right _ h0S))

variable {A B : Knot} {down : Bool}

/-- Every leaf gives an outer leaf below, for a sphere sum of the same bridge numbers in a
position with no more critical points and maxima, and with the same punctures on the closed leaf
up to a homeomorphism of the sphere. -/
theorem exists_outer (hM : IsSphereSum A B M) (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight down φ) σ m D) (hp : (range M.curve ∩ closure D).Subsingleton) :
    ∃ (A' B' M' : Knot) (φ' : AmbientIsotopy) (σ' m' : E) (D' : Set E), IsSphereSum A' B' M' ∧
      A'.bridgeNumber + B'.bridgeNumber = A.bridgeNumber + B.bridgeNumber ∧ IsPosition M' φ' ∧
      (sphereCritical (radialHeight φ')).ncard ≤ (sphereCritical (radialHeight φ)).ncard ∧
      maxima φ' M' ≤ maxima φ M ∧ IsLeaf (directedHeight true φ') σ' m' D' ∧
      IsOuter true φ' σ' D' ∧ (range M'.curve ∩ closure D').Subsingleton ∧
      ((∀ t, M.curve t ∉ closure D) → ∀ t, M'.curve t ∉ closure D') := by
  cases down
  · obtain ⟨A', B', M', φ', μ, μ', hM', hiso, -, h', hmax, hmir⟩ := exists_mirror hM h
    obtain ⟨φ'', h'', hc, hmax', hl', ho, -⟩ := exists_isOuter_down h' (hmir.isLeaf hl)
    have hcl : μ' '' (closure D ∩ range M.curve) = closure (μ' '' D) ∩ range M'.curve :=
      hmir.image_closure_inter fun x hx => mem_sphere_zero_iff_norm.2 (hl.of_mem hx).1
    refine ⟨A', B', M', φ'', μ' σ, μ' m, μ' '' D, hM', ?_, h'', ?_, (hmax'.trans hmax).le, hl', ho,
      ?_, fun hfree t ht => ?_⟩
    · rcases hiso with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · rw [Knot.bridgeNumber_eq_of_isIsotopic e₁, Knot.bridgeNumber_eq_of_isIsotopic e₂]
      · rw [Knot.bridgeNumber_eq_of_isIsotopic e₁, Knot.bridgeNumber_eq_of_isIsotopic e₂,
          add_comm]
    · have himg : sphereCritical (radialHeight φ') = μ' '' sphereCritical (radialHeight φ) := by
        ext x
        refine ⟨fun hx => ⟨μ x, hmir.mem_sphereCritical_iff.1 hx, hmir.left_inv x⟩, ?_⟩
        rintro ⟨z, hz, rfl⟩
        exact hmir.mem_sphereCritical_iff.2 (by rwa [hmir.right_inv])
      rw [hc, himg, ncard_image_of_injective _ (LeftInverse.injective hmir.right_inv)]
    · rw [inter_comm, ← hcl, inter_comm]
      exact hp.image _
    · have hmem : M'.curve t ∈ μ' '' (closure D ∩ range M.curve) := by
        rw [hcl]; exact ⟨ht, t, rfl⟩
      obtain ⟨_, ⟨hz, u, rfl⟩, -⟩ := hmem
      exact hfree u hz
  · obtain ⟨φ', h', hc, hmax, hl', ho, -⟩ := exists_isOuter_down h hl
    exact ⟨A, B, M, φ', σ, m, D, hM, rfl, h', hc ▸ le_rfl, hmax.le, hl', ho, hp, id⟩

end Canon.BridgeSphere
