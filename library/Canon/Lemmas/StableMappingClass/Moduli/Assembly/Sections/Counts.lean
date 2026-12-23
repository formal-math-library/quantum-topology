/-
Counting points by pointed tori.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.CollisionPoints
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Images
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetLaws

/-!
# The points counted by pointed tori

A small ball of parameters of pointed tori counts its centre with the order of the automorphism
group there.  A small ball through the collision of two points counts its centre with the number
of parameters of a nearby smooth curve: two when the two points can be exchanged, one otherwise.

## Main results

* `countsPoint_torusClass_one`, `countsPoint_torusClass_two`: tori with one and two points.
* `countsPoint_collision_two`, `countsPoint_collision_three`: through the collision.
-/

open Filter Topology Set Metric Function ModuliIntersectionData
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- The points `v₀ + r • b` of the unit ball are eventually where a property holds near `v₀`. -/
theorem eventually_forall_ball {d : ℕ} {P : (Fin d → ℂ) → Prop} {v₀ : Fin d → ℂ}
    (h : ∀ᶠ v in 𝓝 v₀, P v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ b ∈ ball (0 : Fin d → ℂ) 1, P (v₀ + (r : ℂ) • b) := by
  obtain ⟨δ, hδ, hP⟩ := eventually_nhds_iff_ball.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr b hb
  refine hP _ ?_
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hr.1.le]
  exact (mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.1 hb)).trans hr.2

/-- A value of a separating gluing is not the class of a torus with distinct points. -/
theorem glueSepMap_ne_torusClass {n g₁ n₁ g₂ n₂ : ℕ} {τ : ℂ} {a : Fin (n + 1) → ℂ}
    (ha : IsAdmissibleTorus τ a) (h : g₁ + g₂ = 1) (h' : n₁ + n₂ = n + 1)
    (p : StableNodalCurve.Moduli g₁ (n₁ + 1) × StableNodalCurve.Moduli g₂ (n₂ + 1)) :
    glueSepMap h h' p ≠ torusClass τ a := fun he => by
  obtain ⟨C, hC⟩ := exists_mk_eq (glueSepMap h h' p)
  exact nodes_ne_zero_of_mk_eq_glueSepMap hC (nodes_eq_zero_of_mk_eq_torusClass ha (hC.trans he))

/-- The first section is injective. -/
theorem injective_sectionFst (B : StableNodalCurve 0 3) : Injective (sectionFst B) := by
  obtain ⟨B', hB, hBc, hB0⟩ := exists_threePointedSphere
  have := subsingleton_moduli_zero_three
  refine Function.HasLeftInverse.injective ⟨fun y =>
    forgetClass (show 2 < 2 * 1 + 1 by norm_num) (relabelMap 1 (Equiv.swap 0 1) y), fun x => ?_⟩
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  refine Eq.trans ?_ (forgetClass_relabelMap_glueSepMap (by norm_num) C hB hBc hB0)
  simp only [sectionFst, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
    ContinuousMap.id_apply, ContinuousMap.const_apply,
    Subsingleton.elim (StableNodalCurve.Moduli.mk B) (StableNodalCurve.Moduli.mk B')]

/-- The second section is injective. -/
theorem injective_sectionSnd (B : StableNodalCurve 0 3) : Injective (sectionSnd B) := by
  obtain ⟨B', hB, hBc, hB0⟩ := exists_threePointedSphere
  have := subsingleton_moduli_zero_three
  refine Function.HasLeftInverse.injective ⟨forgetClass (show 2 < 2 * 1 + (1 + 1) by norm_num),
    fun x => ?_⟩
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  refine Eq.trans ?_ (forgetClass_glueSepMap_sphere (m := 1) (by norm_num) C hB hBc hB0)
  simp only [sectionSnd, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
    ContinuousMap.id_apply, ContinuousMap.const_apply,
    Subsingleton.elim (StableNodalCurve.Moduli.mk B) (StableNodalCurve.Moduli.mk B')]

section Atlas

variable {n d : ℕ} {weight : StableNodalCurve.Moduli 1 (n + 1) → ℕ}
  {chart : StableNodalCurve.Moduli 1 (n + 1) → OrbifoldChart d (StableNodalCurve.Moduli 1 (n + 1))}

/-- The weight of the class of a torus with a mark at the origin counts its multiplications. -/
theorem weight_torusClass {τ : ℂ} {a : Fin (n + 1) → ℂ}
    (hweight : ∀ C : StableNodalCurve 1 (n + 1), C.nodes = 0 →
      weight (.mk C) = C.automorphismCount)
    (ha : IsAdmissibleTorus τ a) {i : Fin (n + 1)} (hi : a i = 0) :
    weight (torusClass τ a) =
      {c : ℂ | MapsPeriods c τ τ ∧ ∀ j, IsPeriod τ (c * a j - a j)}.ncard := by
  obtain ⟨C, hC⟩ := ha.exists_isPointedTorus
  rw [torusClass_eq hC, hweight C hC.1, hC.automorphismCount_eq hi, ← Nat.card_coe_set_eq]
  rfl

variable [T2Space (StableNodalCurve.Moduli 1 (n + 1))]
  [CompactSpace (StableNodalCurve.Moduli 1 (n + 1))] {t : (Fin d → ℂ) → ℂ}
  {p : (Fin d → ℂ) → Fin (n + 1) → ℂ}

/-- **Small balls of tori count their centres** with the weight there. -/
theorem countsPoint_torusClass (h : IsOrbifoldAtlas weight chart)
    (hlift : ∀ x, LiftsFamilies (chart x)) (ht : ContDiff ℂ ω t)
    (hp : ∀ j, ContDiff ℂ ω fun b => p b j) {b₀ : Fin d → ℂ}
    (had : ∀ᶠ b in 𝓝 b₀, IsAdmissibleTorus (t b) (p b))
    (hinj : ∀ᶠ q : (Fin d → ℂ) × (Fin d → ℂ) in 𝓝 (b₀, b₀),
      torusClass (t q.1) (p q.1) = torusClass (t q.2) (p q.2) → q.2 = q.1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsOpenEmbedding (fun b : ball (0 : Fin d → ℂ) 1 =>
        torusClass (t (b₀ + (r : ℂ) • b.1)) (p (b₀ + (r : ℂ) • b.1))) ∧
      CountsPoint (fun b : ball (0 : Fin d → ℂ) 1 =>
        torusClass (t (b₀ + (r : ℂ) • b.1)) (p (b₀ + (r : ℂ) • b.1)))
        (weight (torusClass (t b₀) (p b₀))) h.integral := by
  obtain ⟨δ, hδ, hδ₁⟩ := eventually_nhds_iff_ball.1 had
  obtain ⟨ε, hε, hε₁⟩ := eventually_nhds_iff_ball.1 hinj
  have hi : InjOn (fun b => torusClass (t b) (p b)) (ball b₀ (min δ ε)) := fun x hx y hy hxy =>
    (hε₁ (x, y) (by rw [← ball_prod_same]; exact ⟨ball_subset_ball (min_le_right _ _) hx,
      ball_subset_ball (min_le_right _ _) hy⟩) hxy).symm
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hε)] with r hr
  obtain ⟨hemb, U, f, hU, h0, hUb, hf, hfs, heq⟩ := exists_openEmbedding_torusClass h hlift
    isOpen_ball ht.contDiffOn (fun j => (hp j).contDiffOn)
    (fun b hb => hδ₁ b (ball_subset_ball (min_le_left _ _) hb)) hi hr.1
    (ball_subset_ball hr.2.le)
  refine ⟨hemb, ?_⟩
  have h00 : torusClass (t (b₀ + (r : ℂ) • (0 : Fin d → ℂ))) (p (b₀ + (r : ℂ) • 0)) =
      torusClass (t b₀) (p b₀) := by rw [smul_zero, add_zero]
  rw [← h00] at hfs heq ⊢
  exact h.countsPoint_integral hemb hU h0 hUb hf hfs fun b hb => heq b hb

omit [T2Space (StableNodalCurve.Moduli 1 (n + 1))]
  [CompactSpace (StableNodalCurve.Moduli 1 (n + 1))] in
/-- **A sheet of tori**: near parameters where the classes are injective they form an open
embedded sheet with a holomorphic lift. -/
theorem exists_sheet (h : IsOrbifoldAtlas weight chart) (hlift : ∀ x, LiftsFamilies (chart x))
    (ht : ContDiff ℂ ω t) (hp : ∀ j, ContDiff ℂ ω fun b => p b j) {Ω : Set (Fin d → ℂ)}
    (hΩ : IsOpen Ω) (had : ∀ v ∈ Ω, IsAdmissibleTorus (t v) (p v))
    (hinj : InjOn (fun v => torusClass (t v) (p v)) Ω) {v₁ : Fin d → ℂ} (hv₁ : v₁ ∈ Ω) :
    ∃ W ⊆ Ω, IsOpen W ∧ v₁ ∈ W ∧ IsOpenEmbedding (fun v : W => torusClass (t v) (p v)) ∧
      ∃ f : (Fin d → ℂ) → Fin d → ℂ, DifferentiableOn ℂ f W ∧
        MapsTo f W (chart (torusClass (t v₁) (p v₁))).source ∧
        ∀ v ∈ W, (chart (torusClass (t v₁) (p v₁))).toFun (f v) = torusClass (t v) (p v) := by
  have hchart : ∀ x : StableNodalCurve.Moduli 1 (n + 1),
      ∃ c : OrbifoldChart d (StableNodalCurve.Moduli 1 (n + 1)),
        x ∈ c.target ∧ LiftsFamilies c :=
    fun x => ⟨chart x, ⟨0, (chart x).zero_mem, h.apply_zero x⟩, hlift x⟩
  obtain ⟨ρ, hρ, hρΩ, f, hf, hfs, -, hfe⟩ := exists_torusClass_lift (hlift _) hΩ ht.contDiffOn
    (fun j => (hp j).contDiffOn) had hv₁ (chart _).zero_mem
    (h.apply_zero (torusClass (t v₁) (p v₁)))
  refine ⟨ball v₁ ρ, hρΩ, isOpen_ball, mem_ball_self hρ,
    .of_continuous_injective_isOpenMap
      ((continuousOn_torusClass hchart hΩ ht.contDiffOn (fun j => (hp j).contDiffOn)
        had).comp_continuous continuous_subtype_val fun v => hρΩ v.2)
      (fun a b hab => Subtype.ext (hinj (hρΩ a.2) (hρΩ b.2) hab)) fun U hU => ?_, f, hf, hfs, hfe⟩
  simpa only [image_image] using isOpen_image_torusClass hchart hΩ ht.contDiffOn
    (fun j => (hp j).contDiffOn) had hinj ((Subtype.coe_image_subset _ _).trans hρΩ)
    (isOpen_ball.isOpenMap_subtype_val U hU)

/-- **A collision counts its centre with its sheets**: `ψ` is continuous near `v₀`, agrees off
the hyperplane `v i = 0` with classes of tori of weight one, and takes the same value only at
parameters differing by one of the multiplications `S` of the coordinate `i`. -/
theorem countsPoint_collision (h : IsOrbifoldAtlas weight chart)
    (hlift : ∀ x, LiftsFamilies (chart x)) (ht : ContDiff ℂ ω t)
    (hp : ∀ j, ContDiff ℂ ω fun b => p b j) {ψ : (Fin d → ℂ) → StableNodalCurve.Moduli 1 (n + 1)}
    {v₀ : Fin d → ℂ} {i : Fin d} (hv₀ : v₀ i = 0)
    (hψ : ∀ v, v i ≠ 0 → ψ v = torusClass (t v) (p v))
    (hcont : ∀ᶠ v in 𝓝 v₀, ContinuousAt ψ v)
    (had : ∀ᶠ v in 𝓝 v₀, v i ≠ 0 →
      IsAdmissibleTorus (t v) (p v) ∧ weight (torusClass (t v) (p v)) = 1)
    {S : Finset ℂ} (hS : 1 ∈ S) (hS₁ : ∀ e ∈ S, ‖e‖ = 1)
    (hsym : ∀ᶠ v in 𝓝 v₀, v i ≠ 0 → ∀ e ∈ S, ψ (update v i (e * v i)) = ψ v)
    (hinj : ∀ᶠ q : (Fin d → ℂ) × (Fin d → ℂ) in 𝓝 (v₀, v₀),
      ψ q.1 = ψ q.2 → ∃ e ∈ S, q.2 = update q.1 i (e * q.1 i)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      Continuous (fun b : ball (0 : Fin d → ℂ) 1 => ψ (v₀ + (r : ℂ) • b.1)) ∧
      (∀ b : ball (0 : Fin d → ℂ) 1, ψ (v₀ + (r : ℂ) • b.1) = ψ v₀ → b.1 = 0) ∧
      CountsPoint (fun b : ball (0 : Fin d → ℂ) 1 => ψ (v₀ + (r : ℂ) • b.1)) S.card
        h.integral := by
  obtain ⟨δ, hδ, hN⟩ := eventually_nhds_iff_ball.1 ((hcont.and had).and hsym)
  obtain ⟨ε, hε, hε₁⟩ := eventually_nhds_iff_ball.1 hinj
  have hpair : ∀ v ∈ ball v₀ ε, ∀ w ∈ ball v₀ ε, ψ v = ψ w →
      ∃ e ∈ S, w = update v i (e * v i) := fun v hv w hw =>
    hε₁ (v, w) (by rw [← ball_prod_same]; exact ⟨hv, hw⟩)
  filter_upwards [eventually_forall_ball (ball_mem_nhds v₀ (lt_min hδ hε)),
    self_mem_nhdsWithin] with r hball hr
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mem_Ioi.1 hr).ne'
  set A : (Fin d → ℂ) → Fin d → ℂ := fun b => v₀ + (r : ℂ) • b with hA
  have hAi : Injective A := fun a b hab => smul_right_injective _ hr' (add_left_cancel hab)
  have hAc : Continuous A := by fun_prop
  have hAd : Differentiable ℂ A := ((differentiable_id.fun_const_smul (r : ℂ)).const_add v₀)
  have hAo : IsOpenMap A := (Homeomorph.addLeft v₀).isOpenMap.comp (isOpenMap_smul₀ hr')
  have hA' : ∀ b : Fin d → ℂ, A b i = r * b i := fun b => by simp [hA, hv₀]
  have hδb : ∀ b ∈ ball (0 : Fin d → ℂ) 1, A b ∈ ball v₀ δ := fun b hb =>
    ball_subset_ball (min_le_left _ _) (hball b hb)
  have hεb : ∀ b ∈ ball (0 : Fin d → ℂ) 1, A b ∈ ball v₀ ε := fun b hb =>
    ball_subset_ball (min_le_right _ _) (hball b hb)
  have hφ : Continuous fun b : ball (0 : Fin d → ℂ) 1 => ψ (A b.1) :=
    continuous_iff_continuousAt.2 fun b => ((hN _ (hδb _ b.2)).1.1).comp
      (f := fun b : ball (0 : Fin d → ℂ) 1 => A b.1) (hAc.comp continuous_subtype_val).continuousAt
  have hA0 : A 0 = v₀ := by simp [hA]
  have hfib : ∀ b : ball (0 : Fin d → ℂ) 1, ψ (A b.1) = ψ v₀ → b.1 = 0 := fun b hb => by
    obtain ⟨e, -, he⟩ := hpair _ (mem_ball_self hε) _ (hεb _ b.2) hb.symm
    refine hAi (he.trans ?_)
    rw [hA0, hv₀, mul_zero, ← hv₀, update_eq_self]
  refine ⟨hφ, hfib, h.countsPoint_integral_of_branched hφ (fun b hb => hfib b
    (hb.trans (congrArg ψ hA0))) fun O hO hφO => ?_⟩
  -- a nearby smooth point
  obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.1 (hO.preimage hφ) _ hφO
  set s : ℝ := min (η / 2) (1 / 2)
  have hs : 0 < s := lt_min (half_pos hη) one_half_pos
  let pt : ℂ → Fin d → ℂ := fun e => Pi.single i (e * s)
  have hpt : ∀ e, pt e = Pi.single i (e * s) := fun _ => rfl
  have hsingle : ∀ e ∈ S, pt e ∈ closedBall 0 s :=
    fun e he => by
      rw [mem_closedBall_zero_iff, hpt, Pi.norm_single, norm_mul, hS₁ e he, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hmem : ∀ e ∈ S, pt e ∈ ball 0 1 := fun e he =>
    closedBall_subset_ball ((min_le_right _ _).trans_lt one_half_lt_one) (hsingle e he)
  set b₁ : Fin d → ℂ := pt 1
  set v₁ := A b₁
  have hvi : v₁ i = r * s := by simp [v₁, b₁, pt, hA']
  have hv0 : v₁ i ≠ 0 := hvi ▸ mul_ne_zero hr' (Complex.ofReal_ne_zero.2 hs.ne')
  have hsheet : ∀ e : ℂ, A (pt e) = update v₁ i (e * v₁ i) := fun e => by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [update_self, hvi, hA', hpt, Pi.single_eq_same]
      ring
    · simp [v₁, b₁, pt, hA, hj]
  classical
  have hb₁ : (⟨b₁, hmem 1 hS⟩ : ball (0 : Fin d → ℂ) 1) ∈
      ball (⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin d → ℂ) 1) η := by
    rw [mem_ball, Subtype.dist_eq, dist_zero_right]
    exact ((mem_closedBall_zero_iff.1 (hsingle 1 hS)).trans (min_le_left _ _)).trans_lt
      (half_lt_self hη)
  have hxO : ψ v₁ ∈ O := hηO hb₁
  let g : {e : ℂ // e ∈ S} → ball (0 : Fin d → ℂ) 1 := fun e => ⟨pt e.1, hmem e.1 e.2⟩
  have hg : ∀ e, g e = ⟨pt e.1, hmem e.1 e.2⟩ := fun _ => rfl
  refine ⟨ψ v₁, hxO, S.attach.image g, fun b => ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, hg]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨(congrArg ψ (hsheet e)).trans ((hN v₁ (hδb _ (hmem 1 hS))).2 hv0 e he),
        (mem_closedBall_zero_iff.1 (hsingle e he)).trans (min_le_right _ _)⟩
    · rintro ⟨hb, -⟩
      obtain ⟨e, he, hbe⟩ := hpair _ (hεb _ (hmem 1 hS)) _ (hεb _ b.2) hb.symm
      exact ⟨e, he, Subtype.ext (hAi ((hsheet e).trans hbe.symm))⟩
  · have hinjb : Injective g := fun e e' hee => Subtype.ext (mul_right_cancel₀
      (Complex.ofReal_ne_zero.2 hs.ne') (Pi.single_injective (M := fun _ : Fin d => ℂ) i
        (congrArg Subtype.val hee)))
    rw [hψ _ hv0, ((hN v₁ (hδb _ (hmem 1 hS))).1.2 hv0).2, mul_one,
      Finset.card_image_of_injective _ hinjb, Finset.card_attach]
  -- the sheets
  simp only [Finset.mem_image, Finset.mem_attach, true_and, forall_exists_index, Subtype.forall, hg]
  intro b hb e he hbe
  obtain rfl : pt e = b := congrArg Subtype.val hbe
  set w := A (pt e)
  have hwv : ψ w = ψ v₁ := (congrArg ψ (hsheet e)).trans ((hN v₁ (hδb _ (hmem 1 hS))).2 hv0 e he)
  have he0 : e ≠ 0 := norm_pos_iff.1 ((hS₁ e he).symm ▸ one_pos)
  have hwi : w i ≠ 0 := by
    rw [show w = update v₁ i (e * v₁ i) from hsheet e, update_self]
    exact mul_ne_zero he0 hv0
  have hfar : ∀ᶠ q : (Fin d → ℂ) × (Fin d → ℂ) in 𝓝 (w, w),
      ∀ e' ∈ S, e' ≠ 1 → q.2 i ≠ e' * q.1 i := by
    rw [Finset.eventually_all]
    intro e' _
    rcases eq_or_ne e' 1 with rfl | he'
    · exact Eventually.of_forall fun q h1 => absurd rfl h1
    filter_upwards [((by fun_prop : Continuous fun q : (Fin d → ℂ) × (Fin d → ℂ) =>
      q.2 i - e' * q.1 i).tendsto (w, w)).eventually_ne
        (show w i - e' * w i ≠ 0 by
          rw [← one_sub_mul]; exact mul_ne_zero (sub_ne_zero.2 he'.symm) hwi)] with q hq _
    exact sub_ne_zero.1 hq
  obtain ⟨η', hη', hη₁⟩ := eventually_nhds_iff_ball.1 hfar
  set Ω : Set (Fin d → ℂ) :=
    ball w η' ∩ (ball v₀ (min δ ε) ∩ {v | v i ≠ 0}) with hΩdef
  have hΩ : IsOpen Ω := isOpen_ball.inter
    (isOpen_ball.inter (isOpen_ne.preimage (continuous_apply i)))
  have hΩ' : ∀ v ∈ Ω, IsAdmissibleTorus (t v) (p v) := fun v hv =>
    ((hN v (ball_subset_ball (min_le_left _ _) hv.2.1)).1.2 hv.2.2).1
  have hΩi : InjOn (fun v => torusClass (t v) (p v)) Ω := fun x hx y hy hxy => by
    obtain ⟨e', he', hye⟩ := hpair x (ball_subset_ball (min_le_right _ _) hx.2.1) y
      (ball_subset_ball (min_le_right _ _) hy.2.1)
      (by rw [hψ x hx.2.2, hψ y hy.2.2]; exact hxy)
    by_cases h1 : e' = 1
    · rw [hye, h1, one_mul, update_eq_self]
    · refine absurd ?_ (hη₁ (x, y) (by rw [← ball_prod_same]; exact ⟨hx.1, hy.1⟩) e' he' h1)
      rw [hye]; exact update_self i _ x
  obtain ⟨W, hWΩ, hW, hwW, hemb, f, hf, hfs, hfe⟩ := exists_sheet h hlift ht hp hΩ hΩ' hΩi
    (v₁ := w) ⟨mem_ball_self hη', hball _ (hmem e he), hwi⟩
  rw [← hψ w hwi, hwv] at hfs hfe
  refine ⟨A ⁻¹' W ∩ ball 0 1, inter_subset_right, (hW.preimage hAc).inter isOpen_ball,
    ⟨hwW, hb⟩, ?_, f ∘ A, hf.comp hAd.differentiableOn fun v hv => hv.1,
    fun v hv => hfs hv.1, fun v hv => (hfe _ hv.1).trans (hψ _ (hWΩ hv.1).2.2).symm⟩
  have hVo : IsOpenEmbedding fun v : (A ⁻¹' W ∩ ball 0 1 : Set (Fin d → ℂ)) =>
      (⟨A v, v.2.1⟩ : W) :=
    .of_continuous_injective_isOpenMap ((hAc.comp continuous_subtype_val).subtype_mk _)
      (fun a b hab => Subtype.ext (hAi (congrArg Subtype.val hab))) fun U hU => by
        rw [hW.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, image_image]
        simpa only [image_image] using
          hAo _ (((hW.preimage hAc).inter isOpen_ball).isOpenMap_subtype_val U hU)
  exact (funext fun v => (hψ _ (hWΩ v.2.1).2.2).symm : (fun v :
    (A ⁻¹' W ∩ ball 0 1 : Set (Fin d → ℂ)) => torusClass (t (A v)) (p (A v))) = _) ▸
      hemb.comp hVo

end Atlas

variable {τ₀ u₀ : ℂ}

/-- The only multiplications of a generic modulus are the signs. -/
theorem setOf_mapsPeriods_eq (h₀ : 0 < τ₀.im) (hgen : IsGenericModulus τ₀) :
    {c : ℂ | MapsPeriods c τ₀ τ₀} = {1, -1} := by
  ext c
  refine ⟨fun hc => ((eventually_eq_of_mapsPeriods h₀ hgen).self_of_nhds c hc).1, ?_⟩
  rintro (rfl | rfl)
  exacts [mapsPeriods_one τ₀, mapsPeriods_neg_one τ₀]

section One

variable [T2Space (StableNodalCurve.Moduli 1 1)] [CompactSpace (StableNodalCurve.Moduli 1 1)]
  {weight : StableNodalCurve.Moduli 1 1 → ℕ}
  {chart : StableNodalCurve.Moduli 1 1 → OrbifoldChart 1 (StableNodalCurve.Moduli 1 1)}

/-- **Tori with one point near a generic modulus** count with one half. -/
theorem countsPoint_torusClass_one (h : IsOrbifoldAtlas weight chart)
    (hweight : ∀ C : StableNodalCurve 1 1, C.nodes = 0 → weight (.mk C) = C.automorphismCount)
    (hlift : ∀ x, LiftsFamilies (chart x)) (h₀ : 0 < τ₀.im) (hgen : IsGenericModulus τ₀) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsOpenEmbedding (fun b : ball (0 : Fin 1 → ℂ) 1 =>
        torusClass (τ₀ + (r : ℂ) * b.1 0) ![0]) ∧
      CountsPoint (fun b : ball (0 : Fin 1 → ℂ) 1 => torusClass (τ₀ + (r : ℂ) * b.1 0) ![0]) 2
        h.integral := by
  have hb : Tendsto (fun b : Fin 1 → ℂ => b 0) (𝓝 ![τ₀]) (𝓝 τ₀) :=
    (continuous_apply (0 : Fin 1)).tendsto' _ _ rfl
  have hw : weight (torusClass τ₀ ![0]) = 2 := by
    rw [weight_torusClass hweight (isAdmissibleTorus_one h₀) (i := 0) rfl,
      show {c : ℂ | MapsPeriods c τ₀ τ₀ ∧ ∀ j, IsPeriod τ₀ (c * ![0] j - ![0] j)} =
        {c : ℂ | MapsPeriods c τ₀ τ₀} from Set.ext fun c =>
          and_iff_left fun j => by fin_cases j; simpa using isPeriod_zero τ₀,
      setOf_mapsPeriods_eq h₀ hgen, ncard_pair (by norm_num : (1 : ℂ) ≠ -1)]
  filter_upwards [countsPoint_torusClass (p := fun _ => ![0]) h hlift
    (contDiff_apply ℂ ℂ (0 : Fin 1))
    (fun _ => contDiff_const)
    (hb.eventually ((isOpen_lt continuous_const Complex.continuous_im).eventually_mem
      (show τ₀ ∈ {z : ℂ | 0 < z.im} from h₀)) |>.mono fun b hb => isAdmissibleTorus_one hb)
    (((hb.comp (continuous_fst.tendsto _)).prodMk_nhds (hb.comp (continuous_snd.tendsto _))
      |>.eventually (eventually_eq_of_torusClass_one h₀ hgen)).mono
      fun q hq he => funext fun j => by fin_cases j; exact hq he)] with r hr
  simpa [hw] using hr

end One

section Two

variable [T2Space (StableNodalCurve.Moduli 1 2)] [CompactSpace (StableNodalCurve.Moduli 1 2)]
  {weight : StableNodalCurve.Moduli 1 2 → ℕ}
  {chart : StableNodalCurve.Moduli 1 2 → OrbifoldChart 2 (StableNodalCurve.Moduli 1 2)}

/-- **Tori with two points near a rigid point** count with one. -/
theorem countsPoint_torusClass_two (h : IsOrbifoldAtlas weight chart)
    (hweight : ∀ C : StableNodalCurve 1 2, C.nodes = 0 → weight (.mk C) = C.automorphismCount)
    (hlift : ∀ x, LiftsFamilies (chart x)) (h₀ : 0 < τ₀.im) (hu : IsRigidPoint τ₀ u₀) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsOpenEmbedding (fun b : ball (0 : Fin 2 → ℂ) 1 =>
        torusClass (τ₀ + (r : ℂ) * b.1 0) ![u₀ + (r : ℂ) * b.1 1, 0]) ∧
      CountsPoint (fun b : ball (0 : Fin 2 → ℂ) 1 =>
        torusClass (τ₀ + (r : ℂ) * b.1 0) ![u₀ + (r : ℂ) * b.1 1, 0]) 1 h.integral := by
  have hb : Tendsto (fun b : Fin 2 → ℂ => (b 0, b 1)) (𝓝 ![τ₀, u₀]) (𝓝 (τ₀, u₀)) :=
    ((continuous_apply (0 : Fin 2)).prodMk (continuous_apply 1)).tendsto' _ _ rfl
  have hw : weight (torusClass τ₀ ![u₀, 0]) = 1 := by
    rw [weight_torusClass hweight (isAdmissibleTorus_two h₀ hu.1) (i := 1) rfl, ncard_eq_one]
    refine ⟨1, Set.ext fun c => ⟨fun hc => hu.2 c hc.1 (hc.2 0), ?_⟩⟩
    rintro rfl
    exact ⟨mapsPeriods_one τ₀, fun j => by simpa using isPeriod_zero τ₀⟩
  filter_upwards [countsPoint_torusClass (p := fun b : Fin 2 → ℂ => ![b 1, 0]) h hlift
    (contDiff_apply ℂ ℂ (0 : Fin 2))
    (fun j => by fin_cases j; exacts [contDiff_apply ℂ ℂ (1 : Fin 2), contDiff_const])
    (hb.eventually (isOpen_notPeriod.eventually_mem (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩))
      |>.mono fun b hb => isAdmissibleTorus_two hb.1 hb.2)
    (((hb.comp (continuous_fst.tendsto _)).prodMk_nhds (hb.comp (continuous_snd.tendsto _))
      |>.eventually (eventually_eq_of_torusClass_two h₀ hu)).mono
      fun q hq he => funext fun j => by
        have := Prod.ext_iff.1 (hq he)
        fin_cases j
        exacts [this.1, this.2])] with r hr
  simpa [hw] using hr

/-- **Tori with two nearly coinciding points** count the point of the section with one half. -/
theorem countsPoint_collision_two (B : StableNodalCurve 0 3) (h : IsOrbifoldAtlas weight chart)
    (hweight : ∀ C : StableNodalCurve 1 2, C.nodes = 0 → weight (.mk C) = C.automorphismCount)
    (hlift : ∀ x, LiftsFamilies (chart x)) (h₀ : 0 < τ₀.im) (hgen : IsGenericModulus τ₀)
    (hcont : ∀ᶠ v in 𝓝 ![0, τ₀], ContinuousAt (collision₂ B) v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      Continuous (fun b : ball (0 : Fin 2 → ℂ) 1 =>
        collision₂ B ![(r : ℂ) * b.1 0, τ₀ + (r : ℂ) * b.1 1]) ∧
      (∀ b : ball (0 : Fin 2 → ℂ) 1,
        collision₂ B ![(r : ℂ) * b.1 0, τ₀ + (r : ℂ) * b.1 1] = collision₂ B ![0, τ₀] →
          b.1 = 0) ∧
      CountsPoint (fun b : ball (0 : Fin 2 → ℂ) 1 =>
        collision₂ B ![(r : ℂ) * b.1 0, τ₀ + (r : ℂ) * b.1 1]) 2 h.integral := by
  have hv : ∀ e : ℂ, Tendsto (fun v : Fin 2 → ℂ => (v 1, e * v 0)) (𝓝 ![0, τ₀]) (𝓝 (τ₀, 0)) :=
    fun e => ((continuous_apply (1 : Fin 2)).prodMk
      ((continuous_apply 0).const_mul e)).tendsto' ![0, τ₀] (τ₀, 0) (by simp)
  have hv₁ : Tendsto (fun v : Fin 2 → ℂ => (v 1, v 0)) (𝓝 ![0, τ₀]) (𝓝 (τ₀, 0)) := by
    simpa using hv 1
  have hadm : ∀ᶠ v in 𝓝 ![0, τ₀], v (0 : Fin 2) ≠ 0 →
      IsAdmissibleTorus (v 1) ![v 0, 0] ∧ IsAdmissibleTorus (v 1) ![-v 0, 0] := by
    filter_upwards [hv₁.eventually (eventually_eq_zero_of_isPeriod h₀),
      (continuous_apply (1 : Fin 2)).tendsto' ![0, τ₀] τ₀ rfl |>.eventually
        ((isOpen_lt continuous_const Complex.continuous_im).eventually_mem
          (show τ₀ ∈ {z : ℂ | 0 < z.im} from h₀))] with v h₁ h₂ hne
    exact ⟨isAdmissibleTorus_two h₂ fun hp => hne (h₁ hp),
      isAdmissibleTorus_two h₂ fun hp => hne (h₁ (isPeriod_neg_iff.1 hp))⟩
  have hwt : ∀ᶠ v in 𝓝 ![0, τ₀], v (0 : Fin 2) ≠ 0 →
      IsAdmissibleTorus (v 1) ![v 0, 0] ∧ weight (torusClass (v 1) ![v 0, 0]) = 1 := by
    filter_upwards [hadm, (hv (-2)).eventually (eventually_eq_zero_of_isPeriod h₀),
      (((continuous_apply (1 : Fin 2)).prodMk (continuous_apply 1)).tendsto' ![0, τ₀] (τ₀, τ₀)
        rfl).eventually (eventually_eq_of_mapsPeriods h₀ hgen)] with v h₁ h₂ h₃ hne
    refine ⟨(h₁ hne).1, ?_⟩
    rw [weight_torusClass hweight (h₁ hne).1 (i := 1) rfl, ncard_eq_one]
    refine ⟨1, Set.ext fun c => ⟨fun hc => ?_, ?_⟩⟩
    · rcases (h₃ c hc.1).1 with rfl | rfl
      · rfl
      · refine absurd (h₂ ?_) (mul_ne_zero (by norm_num) hne)
        convert hc.2 0 using 1
        simp only [Matrix.cons_val_zero]
        ring
    · rintro rfl
      exact ⟨mapsPeriods_one _, fun j => by simpa using isPeriod_zero _⟩
  have hinj : ∀ᶠ q : (Fin 2 → ℂ) × (Fin 2 → ℂ) in 𝓝 (![0, τ₀], ![0, τ₀]),
      collision₂ B q.1 = collision₂ B q.2 →
        ∃ e ∈ ({1, -1} : Finset ℂ), q.2 = update q.1 0 (e * q.1 0) := by
    have hs := (hv₁.comp (continuous_fst.tendsto _)).prodMk_nhds
      (hv₁.comp (continuous_snd.tendsto (![0, τ₀], ![0, τ₀])))
    filter_upwards [hs.eventually (eventually_eq_or_eq_neg_of_torusClass_two h₀ hgen),
      (((continuous_apply (1 : Fin 2)).comp continuous_fst).prodMk
        ((continuous_apply (1 : Fin 2)).comp continuous_snd)).tendsto' (![0, τ₀], ![0, τ₀])
          (τ₀, τ₀) rfl |>.eventually (eventually_eq_of_torusClass_one h₀ hgen),
      (continuous_fst.tendsto _).eventually hadm, (continuous_snd.tendsto _).eventually hadm]
      with ⟨v, w⟩ h₂ h₁ hav haw he
    dsimp only at h₁ h₂ hav haw he ⊢
    by_cases hv0 : v 0 = 0 <;> by_cases hw0 : w 0 = 0
    · refine ⟨1, by simp, funext fun j => ?_⟩
      simp only [collision₂, hv0, hw0, if_true] at he
      fin_cases j
      · simp [hv0, hw0]
      · simpa using h₁ (injective_sectionFst B he)
    · simp only [collision₂, hv0, hw0, if_true, if_false] at he
      exact absurd he (glueSepMap_ne_torusClass (haw hw0).1 (g₁ := 1) (n₁ := 0) (g₂ := 0) (n₂ := 2)
        (Nat.add_zero 1) rfl (_, _))
    · simp only [collision₂, hv0, hw0, if_true, if_false] at he
      exact absurd he.symm (glueSepMap_ne_torusClass (hav hv0).1
        (g₁ := 1) (n₁ := 0) (g₂ := 0) (n₂ := 2)
        (Nat.add_zero 1) rfl (_, _))
    · simp only [collision₂, hv0, hw0, if_false] at he
      obtain ⟨h₁', h₂' | h₂'⟩ := h₂ hv0 hw0 he
      · refine ⟨1, by simp, funext fun j => ?_⟩
        fin_cases j
        exacts [by simpa using h₂', by simpa using h₁']
      · refine ⟨-1, by simp, funext fun j => ?_⟩
        fin_cases j
        exacts [by simpa using h₂', by simpa using h₁']
  have hsym : ∀ᶠ v in 𝓝 ![0, τ₀], v (0 : Fin 2) ≠ 0 → ∀ e ∈ ({1, -1} : Finset ℂ),
      collision₂ B (update v 0 (e * v 0)) = collision₂ B v := by
    filter_upwards [hadm] with v h₁ hne e he
    obtain rfl | rfl : e = 1 ∨ e = -1 := by simpa using he
    · simp
    simp only [collision₂, update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      neg_one_mul, neg_eq_zero, hne, if_false]
    exact (torusClass_eq_of_affine (h₁ hne).2 (mapsPeriods_neg_one _) 0 fun j => by
      fin_cases j <;> simpa using isPeriod_zero (v 1)).symm
  have hA : ∀ (r : ℝ) (b : Fin 2 → ℂ), (![0, τ₀] : Fin 2 → ℂ) + (r : ℂ) • b =
      ![(r : ℂ) * b 0, τ₀ + (r : ℂ) * b 1] := fun r b => funext fun j => by
    fin_cases j <;> simp
  filter_upwards [countsPoint_collision (ψ := collision₂ B) (i := 0)
    (t := fun v : Fin 2 → ℂ => v 1) (p := fun v => ![v 0, 0]) (v₀ := ![0, τ₀]) h hlift
    (contDiff_apply ℂ ℂ 1)
    (fun j => by fin_cases j; exacts [contDiff_apply ℂ ℂ (0 : Fin 2), contDiff_const]) rfl
    (fun v hv => if_neg hv) hcont hwt (S := {1, -1}) (by simp) (by simp) hsym hinj] with r hr
  simp only [hA, Finset.card_pair (by norm_num : (1 : ℂ) ≠ -1)] at hr
  exact hr

end Two

section Three

variable [T2Space (StableNodalCurve.Moduli 1 3)] [CompactSpace (StableNodalCurve.Moduli 1 3)]
  {weight : StableNodalCurve.Moduli 1 3 → ℕ}
  {chart : StableNodalCurve.Moduli 1 3 → OrbifoldChart 3 (StableNodalCurve.Moduli 1 3)}

/-- **Tori with two of three points nearly coinciding** count the point of the section with
one. -/
theorem countsPoint_collision_three (B : StableNodalCurve 0 3) (h : IsOrbifoldAtlas weight chart)
    (hweight : ∀ C : StableNodalCurve 1 3, C.nodes = 0 → weight (.mk C) = C.automorphismCount)
    (hlift : ∀ x, LiftsFamilies (chart x)) (h₀ : 0 < τ₀.im) (hu : IsRigidPoint τ₀ u₀)
    (hcont : ∀ᶠ v in 𝓝 ![0, τ₀, u₀], ContinuousAt (collision₃ B) v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      Continuous (fun b : ball (0 : Fin 3 → ℂ) 1 =>
        collision₃ B ![(r : ℂ) * b.1 0, τ₀ + (r : ℂ) * b.1 1, u₀ + (r : ℂ) * b.1 2]) ∧
      (∀ b : ball (0 : Fin 3 → ℂ) 1,
        collision₃ B ![(r : ℂ) * b.1 0, τ₀ + (r : ℂ) * b.1 1, u₀ + (r : ℂ) * b.1 2] =
          collision₃ B ![0, τ₀, u₀] → b.1 = 0) ∧
      CountsPoint (fun b : ball (0 : Fin 3 → ℂ) 1 =>
        collision₃ B ![(r : ℂ) * b.1 0, τ₀ + (r : ℂ) * b.1 1, u₀ + (r : ℂ) * b.1 2]) 1
        h.integral := by
  have h12 : Tendsto (fun v : Fin 3 → ℂ => (v 1, v 2)) (𝓝 ![0, τ₀, u₀]) (𝓝 (τ₀, u₀)) :=
    ((continuous_apply (1 : Fin 3)).prodMk (continuous_apply 2)).tendsto' _ _ rfl
  have hadm : ∀ᶠ v in 𝓝 ![0, τ₀, u₀], 0 < (v (1 : Fin 3)).im ∧ ¬IsPeriod (v 1) (v 2) ∧
      (v 0 ≠ 0 → IsAdmissibleTorus (v 1) ![v 2, 0, -v 0]) := by
    filter_upwards [h12.eventually (isOpen_notPeriod.eventually_mem
        (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩)),
      (((continuous_apply (1 : Fin 3)).prodMk (continuous_apply 0)).tendsto' ![0, τ₀, u₀] (τ₀, 0)
        rfl).eventually (eventually_eq_zero_of_isPeriod h₀),
      (((continuous_apply (1 : Fin 3)).prodMk
        ((continuous_apply 0).add (continuous_apply 2))).tendsto' ![0, τ₀, u₀] (τ₀, u₀)
          (by simp)).eventually (isOpen_notPeriod.eventually_mem
            (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩))] with v h₁ h₂ h₃
    refine ⟨h₁.1, h₁.2, fun hne => isAdmissibleTorus_three h₁.1 h₁.2
      (fun hp => hne (h₂ (isPeriod_neg_iff.1 hp))) fun hp => h₃.2 ?_⟩
    simp only [Pi.add_apply]
    rw [show v 0 + v 2 = -(-v 0 - v 2) by ring, isPeriod_neg_iff]
    exact hp
  have hwt : ∀ᶠ v in 𝓝 ![0, τ₀, u₀], v (0 : Fin 3) ≠ 0 →
      IsAdmissibleTorus (v 1) ![v 2, 0, -v 0] ∧
        weight (torusClass (v 1) ![v 2, 0, -v 0]) = 1 := by
    filter_upwards [hadm, (h12.prodMk_nhds h12).eventually
      (eventually_eq_one_of_mapsPeriods h₀ hu)] with v h₁ h₂ hne
    refine ⟨h₁.2.2 hne, ?_⟩
    rw [weight_torusClass hweight (h₁.2.2 hne) (i := 1) rfl, ncard_eq_one]
    refine ⟨1, Set.ext fun c => ⟨fun hc => (h₂ c hc.1 (hc.2 0)).1, ?_⟩⟩
    rintro rfl
    exact ⟨mapsPeriods_one _, fun j => by simpa using isPeriod_zero _⟩
  have hinj : ∀ᶠ q : (Fin 3 → ℂ) × (Fin 3 → ℂ) in 𝓝 (![0, τ₀, u₀], ![0, τ₀, u₀]),
      collision₃ B q.1 = collision₃ B q.2 →
        ∃ e ∈ ({1} : Finset ℂ), q.2 = update q.1 0 (e * q.1 0) := by
    have hs := (h12.comp (continuous_fst.tendsto _)).prodMk_nhds
      (h12.comp (continuous_snd.tendsto (![0, τ₀, u₀], ![0, τ₀, u₀])))
    filter_upwards [hs.eventually (eventually_eq_of_torusClass_two h₀ hu),
      hs.eventually (eventually_eq_one_of_mapsPeriods h₀ hu),
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).prodMk
        (((continuous_apply (0 : Fin 3)).comp continuous_snd).sub
          ((continuous_apply (0 : Fin 3)).comp continuous_fst))).tendsto'
            (![0, τ₀, u₀], ![0, τ₀, u₀]) (τ₀, 0) (by simp) |>.eventually
              (eventually_eq_zero_of_isPeriod h₀),
      (continuous_fst.tendsto _).eventually hadm, (continuous_snd.tendsto _).eventually hadm]
      with ⟨v, w⟩ h₂ hone hper hav haw he
    dsimp only [comp_apply, Pi.sub_apply] at h₂ hone hper hav haw he ⊢
    refine ⟨1, Finset.mem_singleton_self _, ?_⟩
    rw [one_mul, update_eq_self]
    suffices w 0 = v 0 ∧ (w 1, w 2) = (v 1, v 2) by
      funext j
      fin_cases j
      exacts [this.1, (Prod.ext_iff.1 this.2).1, (Prod.ext_iff.1 this.2).2]
    by_cases hv0 : v 0 = 0 <;> by_cases hw0 : w 0 = 0
    · simp only [collision₃, hv0, hw0, if_true] at he
      exact ⟨hw0.trans hv0.symm, h₂ (injective_sectionSnd B he)⟩
    · simp only [collision₃, hv0, hw0, if_true, if_false] at he
      exact absurd he (glueSepMap_ne_torusClass (haw.2.2 hw0) (g₁ := 1) (n₁ := 1) (g₂ := 0)
        (n₂ := 2) (Nat.add_zero 1) rfl (_, _))
    · simp only [collision₃, hv0, hw0, if_true, if_false] at he
      exact absurd he.symm (glueSepMap_ne_torusClass (hav.2.2 hv0) (g₁ := 1) (n₁ := 1) (g₂ := 0)
        (n₂ := 2) (Nat.add_zero 1) rfl (_, _))
    · simp only [collision₃, hv0, hw0, if_false] at he
      obtain ⟨c, hc, hcj⟩ := exists_mul_of_torusClass_eq (hav.2.2 hv0) (haw.2.2 hw0) he
        (i := 1) rfl rfl
      obtain ⟨rfl, heq⟩ := hone c hc (hcj 0)
      refine ⟨sub_eq_zero.1 (hper ?_), heq⟩
      convert hcj 2 using 1
      simp only [Matrix.cons_val]
      ring
  have hA : ∀ (r : ℝ) (b : Fin 3 → ℂ), (![0, τ₀, u₀] : Fin 3 → ℂ) + (r : ℂ) • b =
      ![(r : ℂ) * b 0, τ₀ + (r : ℂ) * b 1, u₀ + (r : ℂ) * b 2] := fun r b => funext fun j => by
    fin_cases j <;> simp
  filter_upwards [countsPoint_collision (ψ := collision₃ B) (i := 0)
    (t := fun v : Fin 3 → ℂ => v 1) (p := fun v => ![v 2, 0, -v 0]) (v₀ := ![0, τ₀, u₀]) h hlift
    (contDiff_apply ℂ ℂ 1)
    (fun j => by
      fin_cases j
      exacts [contDiff_apply ℂ ℂ (2 : Fin 3), contDiff_const,
        (contDiff_apply ℂ ℂ (0 : Fin 3)).neg]) rfl
    (fun v hv => if_neg hv) hcont hwt (S := {1}) (by simp) (by simp)
    (Eventually.of_forall fun v _ e he => by simp [Finset.mem_singleton.1 he]) hinj] with r hr
  simp only [hA, Finset.card_singleton] at hr
  exact hr

end Three

end StableMappingClass.Moduli
