/-
A cocycle trivial on the meridian loop of a string is trivial near the top end of the string.
-/
import Canon.Lemmas.FundamentalGroup.TubeLoops
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.Kontsevich.MilnorFiniteType.Graph
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Lemmas.Tangle.Tube.ExtendedRings
import Canon.Lemmas.Tangle.Tube.MeridianLasso
import Canon.Lemmas.Topology.CurveChart

/-!
# The seed at the top end of a strand

A strand of a singular string link may leave the top face tangentially.  Rings around the
prolonged strand, pushed onto the box, connect the small circle around its upper end in the face
with small loops around each of its points before the first double point, so a cocycle on the
space around the graph that is trivial on the meridian loop of the string is trivial near all
these points.

## Main statements

* `TangleB.SingularStringLink.apply_topCircle_eq_one`: a cocycle trivial on the meridian loop
  is trivial on the small circles around the upper end of the string.
* `TangleB.SingularStringLink.eventually_isTrivialNear_top`: the seed.
-/

open Set Filter unitInterval

open scoped Topology Real

noncomputable section

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H] {s : Set X}
  {Φ : ∀ a b : X, Path a b → H}

/-- A cocycle on the paths inside `s` takes the same value on two paths of the subspace `s`
that are homotopic there. -/
theorem IsCocycleOn.map_val_eq (h : IsCocycleOn s Φ) {a b : s} {p q : Path a b}
    (hpq : p.Homotopic q) :
    Φ _ _ (p.map continuous_subtype_val) = Φ _ _ (q.map continuous_subtype_val) :=
  h.2 _ _ (fun t => (p t).2) (fun t => (q t).2)
    (Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) hpq)

/-- The value of a cocycle on a loop of the subspace conjugated by a path. -/
theorem IsCocycleOn.map_val_conj (h : IsCocycleOn s Φ) {a b : s} (c : Path a b) (l : Path b b) :
    Φ _ _ (((c.trans l).trans c.symm).map continuous_subtype_val) =
      Φ _ _ (c.map continuous_subtype_val) * Φ _ _ (l.map continuous_subtype_val) *
        (Φ _ _ (c.map continuous_subtype_val))⁻¹ := by
  rw [Path.map_trans, Path.map_trans,
    h.1 _ _ (Path.trans_mem (fun t => (c t).2) fun t => (l t).2) (fun t => (c.symm t).2),
    h.1 _ _ (fun t => (c t).2) (fun t => (l t).2), ← h.symm _ (fun t => (c t).2), Path.map_symm]

end VanKampen

namespace TangleB

namespace SingularStringLink

variable {n k : ℕ} {p : Fin n → ℝ} {K : SingularStringLink p k} {H : Type*} [Group H]
  {Φ : ∀ a b : ℝ × ℝ × ℝ, Path a b → H} {T : TangleB n 0}

/-- A cocycle on the space around the graph that is trivial on the meridian loop of a string of
some string link over the same points in a box of the same height is trivial on the small circles
around the upper end of the string. -/
theorem apply_topCircle_eq_one (hΦ : VanKampen.IsCocycleOn K.space Φ) (hT : T.IsStringLink p)
    (hTh : T.height = K.height) {i : Fin n}
    (hmer : Φ _ _ ((hT.meridianLoop i).map continuous_subtype_val) = 1) {r : ℝ} (hr : 0 < r)
    (hrg : r < gap p i) :
    Φ _ _ ((hT.faceCircle i hr hrg (Or.inr rfl)).map continuous_subtype_val) = 1 := by
  -- the vertical string link, whose complement projects to the punctured top face
  have hinj := hT.point_injective
  let T₀ : TangleB n 0 := verticalStrands 1 K.height one_pos K.height_pos p hinj K.point_mem
  have harc : ∀ l t, T₀.arc l t = (p l, 0, K.height * (1 - t)) :=
    verticalStrands_arc 1 K.height one_pos K.height_pos p hinj K.point_mem
  have hT₀ : T₀.IsStringLink p := ⟨rfl, fun l => ⟨by
    simp only [harc, sub_zero, mul_one]; rfl, by simp [harc]⟩⟩
  have hproj : ∀ q : T₀.complement, ((q.1.1, q.1.2.1, K.height) : ℝ × ℝ × ℝ) ∈ K.space := by
    intro q
    obtain ⟨⟨x, y, z⟩, ⟨hx, hy, hz⟩, hq⟩ := q
    refine ⟨⟨hx, hy, K.height_pos.le, le_rfl⟩, fun hgr => hq (Or.inl ?_)⟩
    obtain ⟨l, t, ht, htq⟩ := mem_iUnion.1 hgr
    obtain rfl : t = 0 := by
      by_contra hne
      rcases ht.2.eq_or_lt with rfl | h1
      · rw [K.strand_one] at htq
        exact K.height_pos.ne (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) htq)
      · have hb := K.strand_mem_openBox l t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), h1⟩
        rw [htq] at hb
        exact lt_irrefl _ hb.2.2.2.2.2
    rw [K.strand_zero] at htq
    obtain ⟨rfl, rfl⟩ : p l = x ∧ (0 : ℝ) = y :=
      ⟨congrArg Prod.fst htq, congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) htq⟩
    refine mem_iUnion.2 ⟨l, 1 - z / K.height, ⟨?_, ?_⟩, ?_⟩
    · rw [sub_nonneg, div_le_one K.height_pos]
      exact hz.2
    · exact sub_le_self _ (div_nonneg hz.1 K.height_pos.le)
    · rw [harc, sub_sub_cancel, mul_div_cancel₀ _ K.height_pos.ne']
  let g : C(T₀.complement, K.space) :=
    ⟨fun q => ⟨(q.1.1, q.1.2.1, K.height), hproj q⟩, Continuous.subtype_mk (by fun_prop) hproj⟩
  have hzero : ∀ {x : T₀.complement}, x.1.2.2 = T₀.height → (g x).1 = x.1 := by
    rintro ⟨⟨a, b, c⟩, -⟩ (rfl : c = T₀.height)
    rfl
  -- the meridian loop is the circle conjugated by a path of the front half
  have hr1 := hT.le_one_of_lt_gap i hrg
  let a : Path T₀.basePoint
      ⟨(p i, -r, T₀.height), hT₀.frontPoint_mem_complement i hr hr1 (Or.inr rfl)⟩ :=
    segPath (T₀.width / 2, -1, T₀.height) (p i, -r, T₀.height) fun t =>
      T₀.frontHalf_subset_complement (Or.inr rfl) (segPoint_mem_of_convex
        (T₀.convex_frontHalf _) (T₀.frontPoint_mem_frontHalf ⟨T₀.height_pos.le, le_rfl⟩)
        (hT₀.frontPoint_mem_frontHalf i hr hr1 (Or.inr rfl)) t)
  have hhom := (hT₀.meridianLoop_homotopic_lasso i hr hr1 hr hrg a fun t =>
    segPoint_mem_of_convex (T₀.convex_frontHalf _)
      (T₀.frontPoint_mem_frontHalf ⟨T₀.height_pos.le, le_rfl⟩)
      (hT₀.frontPoint_mem_frontHalf i hr hr1 (Or.inr rfl)) t).map g
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at hhom
  have h1 := hΦ.map_val_eq hhom
  have hlhs : Φ _ _ (((hT₀.meridianLoop i).map g.continuous).map continuous_subtype_val) =
      Φ _ _ ((hT.meridianLoop i).map continuous_subtype_val) := by
    refine VanKampen.congr_of_forall_eq Φ _ _ fun t => ?_
    obtain ⟨h₁, h₂, h₃, h₄, h₅, e⟩ := hT.exists_meridianLoop_eq i
    obtain ⟨h₁', h₂', h₃', h₄', h₅', e'⟩ := hT₀.exists_meridianLoop_eq i
    show (g (hT₀.meridianLoop i t)).1 = (hT.meridianLoop i t).1
    have hw : T.width = T₀.width := hT.1
    have hh : T.height = T₀.height := hTh
    have hz : (hT₀.meridianLoop i t).1.2.2 = T₀.height := by
      rw [e']
      have hseg : ∀ {x y : ℝ × ℝ × ℝ}, x.2.2 = T₀.height → y.2.2 = T₀.height →
          ∀ u : I, (segPoint x y u).2.2 = T₀.height := fun hx hy u => segPoint_height hx hy u
      exact Path.trans_mem (s := {q : T₀.complement | q.1.2.2 = T₀.height}) (hseg rfl rfl)
        (Path.trans_mem (hseg rfl rfl) (Path.trans_mem (hseg rfl rfl)
          (Path.trans_mem (hseg rfl rfl) (hseg rfl rfl)))) t
    have key : ∀ {a b c : T₀.complement} {a' b' c' : T.complement} (γ : Path a b) (γ' : Path b c)
        (δ : Path a' b') (δ' : Path b' c'), (∀ u, (γ u).1 = (δ u).1) →
        (∀ u, (γ' u).1 = (δ' u).1) → ∀ u, ((γ.trans γ') u).1 = ((δ.trans δ') u).1 := by
      intro a b c a' b' c' γ γ' δ δ' hγ hγ' u
      simp only [Path.trans_apply]
      split_ifs
      · exact hγ _
      · exact hγ' _
    have hs : ∀ {x y x' y' : ℝ × ℝ × ℝ} (hx : ∀ u : I, segPoint x y u ∈ T₀.complement)
        (hx' : ∀ u : I, segPoint x' y' u ∈ T.complement), x = x' → y = y' →
        ∀ u, (segPath x y hx u).1 = (segPath x' y' hx' u).1 := by
      rintro x y _ _ _ _ rfl rfl u
      rfl
    rw [hzero hz, e, e']
    refine key _ _ _ _ (hs _ _ ?_ ?_) (key _ _ _ _ (hs _ _ ?_ ?_) (key _ _ _ _ (hs _ _ ?_ ?_)
      (key _ _ _ _ (hs _ _ ?_ ?_) (hs _ _ ?_ ?_)))) t <;> simp only [hw, hh]
  rw [hlhs, hmer, hΦ.map_val_conj] at h1
  have h2 := mul_eq_left.1 (mul_inv_eq_one.1 h1.symm)
  -- the lasso is the circle
  set stem := hT₀.faceStem i hr hr1 hr (hT₀.le_one_of_lt_gap i hrg) (Or.inr rfl) with hstem
  have hst : Φ _ _ ((stem.map g.continuous).map continuous_subtype_val) = 1 :=
    hΦ.of_forall_eq_const (g ⟨_, hT₀.frontPoint_mem_complement i hr hr1 (Or.inr rfl)⟩).2 _
      fun t => by
        show (g (stem t)).1 = (g ⟨(p i, -r, T₀.height), _⟩).1
        congr 2
        refine Subtype.ext ?_
        show segPoint (p i, -r, T₀.height) (p i, -r, T₀.height) t = (p i, -r, T₀.height)
        simp [segPoint]
        ring_nf
        trivial
  unfold IsStringLink.lasso at h2
  rw [Path.map_trans, Path.map_trans, Path.map_trans, Path.map_trans, ← Path.map_symm,
    ← Path.map_symm,
    hΦ.1 _ _ (fun t => Subtype.prop _) (Path.trans_mem (fun t => Subtype.prop _) fun t =>
      Subtype.prop _), hΦ.1 _ _ (fun t => Subtype.prop _) (fun t => Subtype.prop _),
    hΦ.symm _ (fun t => Subtype.prop _), hst, inv_one, mul_one, one_mul] at h2
  refine Eq.trans (VanKampen.congr_of_forall_eq Φ _ _ fun t => ?_) h2
  show facePoint (p i) r T.height t = (g (hT₀.faceCircle i hr hrg (Or.inr rfl) t)).1
  rw [hzero rfl, hTh]
  rfl

/-- **The seed at the top end.**  A cocycle on the space around the graph that is trivial on the
meridian loop of a string is trivial near the points of the string just below its upper end. -/
theorem eventually_isTrivialNear_top (hΦ : VanKampen.IsCocycleOn K.space Φ)
    (hT : T.IsStringLink p) (hTh : T.height = K.height) {i : Fin n}
    (hmer : Φ _ _ ((hT.meridianLoop i).map continuous_subtype_val) = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), K.IsTrivialNear Φ i t := by
  have hbr : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j b, t < (K.branch j b).2 :=
    eventually_all.2 fun j => eventually_all.2 fun b =>
      (eventually_lt_nhds (K.branch_mem j b).1).filter_mono nhdsWithin_le_nhds
  filter_upwards [hbr, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t htb ht
  have hS := Tube.IsStrands.of_singularStringLink K
  obtain ⟨cA, η, -, hη, hmono⟩ := Tube.exists_extAxis hS i
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(2 * η) := ⟨_, rfl⟩
  let A := Tube.extAxis K.strand i cA η
  have hAc : Continuous A := Tube.continuous_extAxis hS i cA η
  have hAa : A a = (0, 0, -1) := Tube.extAxis_eq_down hη i cA (Or.inl ha.le)
  obtain ⟨N, hNc, hNa, hN⟩ := Tube.exists_perp_field hAc (Tube.extAxis_ne_zero hη hmono)
    (N₀ := (0, -1, 0)) (by simp) (a := a) (by rw [hAa]; simp [Tube.dot]) t
  -- up to `t` the prolonged strand meets nothing
  have hinj : ∀ l, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc a t,
      K.strand l τ = K.strand i (Tube.unitClamp u) → l = i ∧ τ = Tube.unitClamp u := by
    intro l τ hτ u hu heq
    rcases (K.strand_eq_iff (l, τ) (i, Tube.unitClamp u) hτ (Tube.unitClamp_mem u)).1 heq with
      h | ⟨j, b, -, h⟩
    · exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · have h1 := (Tube.unitClamp_mono hu.2).1
      rw [Tube.unitClamp_of_mem ⟨ht.1.le, ht.2.le⟩] at h1
      have h2 : Tube.unitClamp u = (K.branch j !b).2 := congrArg Prod.snd h
      linarith [htb j !b]
  obtain ⟨ε, hε, hsep⟩ := Tube.exists_extString_separation hS i hη hinj
  -- a chart at the point
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hat : a ≤ t := by linarith [ht.1]
  obtain ⟨hNt, hNt0⟩ := hN t ⟨hat, le_rfl⟩
  have hA0 : A t ≠ 0 := Tube.extAxis_ne_zero hη hmono t
  have hvn : dotL (A t) (N t) = 0 := by
    simp only [Tube.dot] at hNt
    rw [dotL_apply]
    linear_combination hNt
  have hw : dotL (cross (N t) (A t)) (cross (N t) (A t)) ≠ 0 := by
    have hLag : dotL (cross (N t) (A t)) (cross (N t) (A t)) =
        dotL (N t) (N t) * dotL (A t) (A t) - dotL (A t) (N t) ^ 2 := by
      simp [dotL_apply, cross]
      ring
    rw [hLag, hvn]
    simpa using mul_ne_zero (dotL_self_ne_zero hNt0) (dotL_self_ne_zero hA0)
  let e := frameEquiv (dotL_self_ne_zero hA0) (dotL_self_ne_zero hNt0) hvn hw
  have hfst : ∀ x, (e.symm x).1 * Tube.dot (A t) (A t) = Tube.dot x (A t) := by
    intro x
    obtain ⟨q, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    simp only [e, frameEquiv_apply, Tube.dot, cross,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    simp only [Tube.dot] at hNt
    linear_combination -q.2.re * hNt
  obtain ⟨δ, hδ, hδη, hδ0, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ 0 ≤ t - δ ∧ t + δ ≤ 1 :=
    ⟨min η (min t (1 - t)), lt_min hη (lt_min ht.1 (by linarith [ht.2])), min_le_left _ _,
      by linarith [(min_le_right η _).trans (min_le_left t (1 - t))],
      by linarith [(min_le_right η _).trans (min_le_right t (1 - t))]⟩
  let f : ℝ → ℝ := fun u => (e.symm (K.strand i u)).1
  have hf : StrictMonoOn f (Icc (t - δ) (t + δ)) := by
    intro u hu v hv huv
    have h1 := hmono t (a := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      (b := v) ⟨by linarith [hv.1], by linarith [hv.2]⟩ huv
    simp only [Tube.extString_of_mem i (show u ∈ Icc (0 : ℝ) 1 from
        ⟨hδ0.trans hu.1, hu.2.trans hδ1⟩),
      Tube.extString_of_mem i (show v ∈ Icc (0 : ℝ) 1 from ⟨hδ0.trans hv.1, hv.2.trans hδ1⟩)] at h1
    rw [← hfst (K.strand i u), ← hfst (K.strand i v)] at h1
    exact lt_of_mul_lt_mul_right h1 (Tube.dot_self_pos hA0).le
  have hδt : t - δ ≤ t + δ := by linarith
  obtain ⟨g, hg1, hg2⟩ := exists_curveChart e hδt (K.strand_contDiff i).continuous.continuousOn hf
  let ψ := shearChart e g
  have hmid : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hψt : ψ (f t, 0) = K.strand i t := by
    rw [← hg1 t hmid]
    exact ψ.apply_symm_apply _
  have hft : f t ∈ Ioo (f (t - δ)) (f (t + δ)) :=
    ⟨hf (left_mem_Icc.2 hδt) hmid (by linarith), hf hmid (right_mem_Icc.2 hδt) (by linarith)⟩
  -- the part of the graph away from the point
  let F : Set (ℝ × ℝ × ℝ) :=
    ⋃ l, K.strand l '' {u ∈ Icc (0 : ℝ) 1 | l ≠ i ∨ u ∉ Ioo (t - δ) (t + δ)}
  have hFc : IsClosed F := isClosed_iUnion_of_finite fun l => by
    have hcl : IsClosed {u : ℝ | l ≠ i ∨ u ∉ Ioo (t - δ) (t + δ)} := by
      by_cases hl : l = i
      · rw [show {u : ℝ | l ≠ i ∨ u ∉ Ioo (t - δ) (t + δ)} =
            (Ioo (t - δ) (t + δ))ᶜ by ext; simp [hl]]
        exact isOpen_Ioo.isClosed_compl
      · simp [hl]
    exact ((isCompact_Icc.inter_right hcl).image (K.strand_contDiff l).continuous).isClosed
  have htF : K.strand i t ∉ F := by
    rintro h
    obtain ⟨l, u, ⟨hu, hor⟩, heq⟩ := mem_iUnion.1 h
    obtain ⟨rfl, rfl⟩ := hinj l u hu t ⟨hat, le_rfl⟩ (by rwa [Tube.unitClamp_of_mem htI])
    rw [Tube.unitClamp_of_mem htI] at hor
    rcases hor with h | h
    · exact h rfl
    · exact h ⟨by linarith, by linarith⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (((K.isOpen_openBox.sdiff hFc).preimage ψ.continuous).inter
      (isOpen_Ioo.preimage continuous_fst) |>.mem_nhds (show (f t, (0 : ℂ)) ∈
        ψ ⁻¹' (openBox 1 K.height \ F) ∩ Prod.fst ⁻¹' Ioo (f (t - δ)) (f (t + δ)) from
          ⟨by rw [mem_preimage, hψt]; exact ⟨K.strand_mem_openBox i t ht, htF⟩, hft⟩))
  let S := Ioo (f t - ρ) (f t + ρ)
  have hWball : ∀ q : ℝ × ℂ, q.1 ∈ S → ‖q.2‖ < ρ → q ∈ Metric.ball (f t, (0 : ℂ)) ρ := by
    intro q h1 h2
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_zero_right]
    exact max_lt (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) h2
  have haxis : ∀ q ∈ Metric.ball (f t, (0 : ℂ)) ρ, ψ q ∈ K.graph → q.2 = 0 := by
    intro q hq hgr
    obtain ⟨l, u, hu, hx⟩ := mem_iUnion.1 hgr
    by_cases h : l ≠ i ∨ u ∉ Ioo (t - δ) (t + δ)
    · exact absurd (mem_iUnion_of_mem l ⟨u, ⟨hu, h⟩, hx⟩ : ψ q ∈ F) (hball hq).1.2
    · push Not at h
      obtain ⟨rfl, hu'⟩ := h
      rw [← ψ.symm_apply_apply q, ← hx, hg1 u (Ioo_subset_Icc_self hu')]
  have haxis' : ∀ q ∈ Metric.ball (f t, (0 : ℂ)) ρ, q.2 = 0 → ψ q ∈ K.graph := by
    rintro ⟨s, z⟩ hq (rfl : z = 0)
    obtain ⟨u, hu, -, hx⟩ := hg2 s (Ioo_subset_Icc_self (hball hq).2)
    rw [show ψ (s, 0) = _ from hx]
    exact K.strand_mem_graph i ⟨hδ0.trans hu.1, hu.2.trans hδ1⟩
  have htube : FundamentalGroup.puncturedTube S ρ ⊆ ψ ⁻¹' K.space := by
    rintro q ⟨h1, h2, h3⟩
    exact ⟨openBox_subset_closedBox _ _ (hball (hWball q h1 h3)).1.1,
      fun hgr => h2 (haxis q (hWball q h1 h3) hgr)⟩
  -- the rings from the top face down to the point
  let φ : C(I, ℝ) := ⟨fun u => a + (u : ℝ) * (t - a), by fun_prop⟩
  have hφ : ∀ u, φ u ∈ Icc a t := fun u =>
    ⟨le_add_of_nonneg_right (mul_nonneg u.2.1 (by linarith)),
      by show a + (u : ℝ) * (t - a) ≤ t; nlinarith [u.2.2]⟩
  let v : I × I → ℝ × ℝ × ℝ := fun x => Tube.ringPoint 0 (N (φ x.1)) (A (φ x.1)) x.2
  have hvc : Continuous v := Tube.continuous_ringPoint continuous_const
    (hNc.comp (φ.continuous.comp continuous_fst)) (hAc.comp (φ.continuous.comp continuous_fst))
    (by fun_prop)
  have hv : ∀ x, v x ≠ 0 ∧ Tube.dot (v x) (A (φ x.1)) = 0 := by
    intro x
    obtain ⟨h1, h2⟩ := hN _ (hφ x.1)
    have h1' : Tube.dot (N (φ x.1) - 0) (A (φ x.1)) = 0 := by rwa [sub_zero]
    refine ⟨fun h => h2 (Tube.eq_of_ringPoint_eq (Tube.extAxis_ne_zero hη hmono _) h1' h), ?_⟩
    have h3 := Tube.dot_ringPoint_sub h1' (x.2 : ℝ)
    rw [Tube.dot_sub_left, h1, sub_zero] at h3
    exact h3
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hvc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0) trivial)
  obtain ⟨r, hr, hrε, hrg, hrρ⟩ : ∃ r : ℝ, 0 < r ∧ r * C < ε ∧ r < gap p i ∧ r < ρ := by
    have hev : ∀ {c : ℝ}, 0 < c → ∀ᶠ r in 𝓝[>] (0 : ℝ), r < c := fun hc =>
      (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, h0, h1, h2, h3⟩ := (eventually_mem_nhdsWithin.and
      ((hev (show 0 < ε / (C + 1) by positivity)).and
        ((hev (gap_pos hT.point_injective hT.point_mem i)).and (hev hρ)))).exists
    refine ⟨r, h0, ?_, h2, h3⟩
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [mem_Ioi.1 h0]
  let G : C(I × I, ℝ × ℝ × ℝ) := ⟨fun x => Tube.clampBox K.height
    (Tube.extString K.strand i (φ x.1) + r • v x),
    (Tube.continuous_clampBox _).comp (((Tube.continuous_extString hS i).comp
      (φ.continuous.comp continuous_fst)).add (hvc.const_smul r))⟩
  have hG : ∀ x, G x ∈ K.space := by
    intro x
    obtain ⟨h1, h2⟩ := Tube.clampBox_notMem_image hS fun l τ => Tube.extString_add_smul_ne hη
      hmono (fun l τ => hsep l _ (hφ x.1) τ) (hv x).1 (hv x).2 hr.ne' (by
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact (mul_le_mul_of_nonneg_left (hC x trivial) hr.le).trans_lt hrε) l τ
    refine ⟨h1, fun hgr => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hgr
    exact h2 l hl
  let M : C(I × I, K.space) := ⟨fun x => ⟨G x, hG x⟩, G.continuous.subtype_mk hG⟩
  have htop : ∀ θ : I, (M (0, θ)).1 = facePoint (p i) r T.height θ := by
    intro θ
    have hf' := (hT.facePoint_mem_complement i hr hrg (Or.inr rfl) θ).1
    rw [hT.1, hTh] at hf'
    have hv0 : v (0, θ) = facePoint 0 1 0 θ := by
      simp only [v, show φ 0 = a by simp [φ], hNa, hAa]
      exact Tube.ringPoint_down 0 0 1 θ
    show Tube.clampBox K.height (Tube.extString K.strand i (φ 0) + r • v (0, θ)) = _
    rw [hv0, show φ 0 = a by simp [φ], Tube.extString,
      Tube.unitClamp_of_le (show a ≤ 0 by linarith), K.strand_zero, hTh,
      show ((p i, 0, K.height) + (0, 0, 0 - a) + r • facePoint 0 1 0 θ : ℝ × ℝ × ℝ) =
        facePoint (p i) r K.height θ + (0, 0, Tube.unitClamp a - a) by
        rw [Tube.unitClamp_of_le (show a ≤ 0 by linarith)]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [facePoint]
        ring]
    exact Tube.clampBox_add_vertical hf' (fun _ => rfl) fun h => by linarith
  have hq₀ : ((f t, (r : ℂ)) : ℝ × ℂ) ∈ FundamentalGroup.puncturedTube S ρ :=
    ⟨⟨by linarith, by linarith⟩, by simpa using hr.ne', by
      rwa [Complex.norm_real, Real.norm_of_nonneg hr.le]⟩
  have hbot : ∀ θ : I,
      (M (1, θ)).1 = ψ (FundamentalGroup.tubeCircle (f t, (r : ℂ)) (unitInterval.symm θ)) := by
    intro θ
    have hmem := FundamentalGroup.tubeCircle_mem hq₀ (unitInterval.symm θ)
    have hbox := (hball (hWball _ hmem.1 hmem.2.2)).1.1
    show Tube.clampBox K.height (Tube.extString K.strand i (φ 1) + r • v (1, θ)) = _
    have hval : ψ (FundamentalGroup.tubeCircle (f t, (r : ℂ)) (unitInterval.symm θ)) =
        Tube.extString K.strand i (φ 1) + r • v (1, θ) := by
      rw [show φ 1 = t by simp [φ], Tube.extString_of_mem i htI, ← hψt]
      simp only [ψ, shearChart_apply, FundamentalGroup.tubeCircle_apply, v, zero_add,
        show φ 1 = t by simp [φ]]
      rw [show ((f t, Complex.exp (2 * π * (unitInterval.symm θ : ℝ) * Complex.I) * r + g (f t)) :
          ℝ × ℂ) = (f t, g (f t)) +
            (0, Complex.exp (2 * π * (unitInterval.symm θ : ℝ) * Complex.I) * r) by
          simp [add_comm], map_add]
      refine congrArg (_ + ·) ?_
      rw [frameEquiv_apply, coe_symm_eq,
        show (2 * π * ((1 - (θ : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((2 * π - 2 * π * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, Real.cos_two_pi_sub,
        Real.sin_two_pi_sub, Tube.ringPoint, sub_zero, zero_add, zero_smul, mul_zero]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [cross, Tube.cross] <;> ring
    rw [← hval]
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox
    simp [Tube.clampBox, b1.le, b2.le, b3.le, b4.le, b5.le, b6.le]
  have hends : ∀ u, M (u, 0) = M (u, 1) := fun u => Subtype.ext (by simp [M, G, v])
  let L₀ : Path (M (0, 0)) (M (0, 0)) :=
    { toFun := fun θ => M (0, θ)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := (hends 0).symm }
  let L₁ : Path (M (1, 0)) (M (1, 0)) :=
    { toFun := fun θ => M (1, θ)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := (hends 1).symm }
  let c : Path (M (0, 0)) (M (1, 0)) :=
    { toFun := fun u => M (u, 0)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  have h1 := hΦ.map_val_eq (Path.Homotopic.conj_of_continuous_family M (c := c) (L₀ := L₀)
    (L₁ := L₁) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun u => (hends u).symm)
  rw [hΦ.map_val_conj, VanKampen.congr_of_forall_eq Φ (L₀.map continuous_subtype_val)
    ((hT.faceCircle i hr hrg (Or.inr rfl)).map continuous_subtype_val) htop,
    apply_topCircle_eq_one hΦ hT hTh hmer hr hrg, eq_comm, mul_inv_eq_one, mul_eq_left] at h1
  -- loops around the point are powers of the circle
  have hΨ := (hΦ.comap ψ.continuous).mono (subset_refl _)
  have hconv : Convex ℝ S := convex_Ioo _ _
  have hcirc₀ : Φ _ _ ((FundamentalGroup.tubeCircle (f t, (r : ℂ))).map ψ.continuous) = 1 := by
    rw [← inv_eq_one, ← hΦ.symm _ fun u => htube (FundamentalGroup.tubeCircle_mem hq₀ u)]
    exact (VanKampen.congr_of_forall_eq Φ _ _ fun θ => (hbot θ).symm).trans h1
  refine ⟨ψ '' (Metric.ball (f t, (0 : ℂ)) ρ), ψ.isOpenMap _ Metric.isOpen_ball,
    ⟨(f t, 0), Metric.mem_ball_self hρ, hψt⟩, fun x q hq => ?_⟩
  have hqt : ∀ s, ψ.symm (q s) ∈ FundamentalGroup.puncturedTube S ρ := by
    intro s
    obtain ⟨⟨-, y, hy, hyq⟩, hnot⟩ := hq s
    rw [← hyq, ψ.symm_apply_apply]
    refine ⟨?_, fun h0 => hnot (hyq ▸ haxis' y hy h0), ?_⟩
    all_goals rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right] at hy
    · obtain ⟨l1, l2⟩ := abs_lt.1 hy.1
      exact ⟨by linarith, by linarith⟩
    · exact hy.2
  have hq1 : ψ.symm x ∈ FundamentalGroup.puncturedTube S ρ := by simpa using hqt 0
  obtain ⟨X, hX, hXe⟩ := VanKampen.exists_tubeLog hq₀
  obtain ⟨Y, hY, hYe⟩ := VanKampen.exists_tubeLog hq1
  have hconj := hΨ.tubeCircle_eq_conj hconv htube ((VanKampen.tubeSeg Y X).cast hYe.symm hXe.symm)
    fun u => by
      rw [Path.cast_coe, VanKampen.tubeSeg_apply]
      exact VanKampen.tubeExp_mem hρ ((VanKampen.convex_tubeLog hconv).lineMap_mem hY hX u.2)
  rw [hcirc₀, mul_one, mul_inv_cancel] at hconj
  obtain ⟨m, hm⟩ := hΨ.loop_mem_zpowers_tubeCircle hconv htube (q.map ψ.symm.continuous) hqt
  simp only [hconj, one_zpow] at hm
  rw [hm]
  exact VanKampen.congr_of_forall_eq Φ _ _ fun s => (ψ.apply_symm_apply _).symm

end SingularStringLink

end TangleB

end
