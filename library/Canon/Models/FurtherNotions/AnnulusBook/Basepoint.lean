/-
Basepoints of the diagram of the annulus book in a bigon.
-/
import Canon.Models.FloerAnalysis.SphereCircleFingerData
import Canon.Models.InvarianceOfDomain.Final

/-!
# A strip about an arc and the bigons of two circles

A strip about an arc of a page lies on both sides of the arc and of its push, and off them the page
is connected to the two corners of the strip at the crossing that lie on the sides of the
basepoint.  A bigon has one corner at a crossing.  So no strip has its basepoint in a bigon.

## Main results

* `HeegaardFloer.AnnulusBook.strip_mem_region`: a region that is joined to the strip off the two
  arcs contains both corners.
* `HeegaardFloer.AnnulusBook.false_of_strip_mem_bigon`: a bigon does not.
-/

open Set Filter Topology
open scoped Real

noncomputable section

namespace HeegaardFloer.AnnulusBook

/-- The sign of one of the two halves of a strip. -/
def halfSign (b : Bool) : ℝ := if b then 1 else -1

/-- The part of a strip on one side of its middle line and of its diagonal. -/
def corner (b : Bool) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Ioo 0 1 ∧ halfSign b * q.2 ∈ Ioc 0 1 ∧ 0 < halfSign b * (q.2 - (2 * q.1 - 1))}

/-- The part is convex. -/
theorem convex_corner (b : Bool) : Convex ℝ (corner b) := by
  have h : corner b = LinearMap.fst ℝ ℝ ℝ ⁻¹' Ioo 0 1 ∩
      ((halfSign b • LinearMap.snd ℝ ℝ ℝ) ⁻¹' Ioc 0 1 ∩
        (halfSign b • (LinearMap.snd ℝ ℝ ℝ - (2 : ℝ) • LinearMap.fst ℝ ℝ ℝ)) ⁻¹'
          Ioi (-halfSign b)) := by
    ext q
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    simp only [mem_preimage, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [h]
  exact ((convex_Ioo 0 1).linear_preimage _).inter
    (((convex_Ioc 0 1).linear_preimage _).inter ((convex_Ioi _).linear_preimage _))

/-- A connected surface `U` that contains the inside of a strip without its middle line, a region
`B` whose frontier in `U` is on the diagonal of the strip, and a point of `B` off the strip: then
the strip is in `B` on both sides of the middle point. -/
theorem strip_mem_region {S : Type*} [TopologicalSpace S] [T2Space S] {f : ℝ × ℝ → S} {U B : Set S}
    (hc : ContinuousOn f (Icc 0 1 ×ˢ Icc (-1) 1)) (hi : InjOn f (Icc 0 1 ×ˢ Icc (-1) 1))
    (ho : IsOpen (f '' (Ioo 0 1 ×ˢ Ioo (-1) 1))) (hU : IsPreconnected U)
    (hf : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, f q ∈ U ↔ q.1 ∈ Ioo 0 1 ∧ q.2 ≠ 0)
    (hB : IsOpen B) (hBU : ∀ q ∈ U, q ∈ closure B → (∀ s ∈ Icc (0 : ℝ) 1, f (s, 2 * s - 1) ≠ q) →
      q ∈ B) {z : S} (hzU : z ∈ U) (hzB : z ∈ B) (hzf : z ∉ f '' (Icc 0 1 ×ˢ Icc (-1) 1))
    {v : ℝ} (hv : v ∈ Icc (-1) 1) (hv0 : v ≠ 0) : f (1 / 2, v) ∈ B := by
  set Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1
  set O := f '' (Ioo 0 1 ×ˢ Ioo (-1) 1)
  have hs : ∀ b, halfSign b = 1 ∨ halfSign b = -1 := fun b => by cases b <;> simp [halfSign]
  let R : Bool → Set S := fun b => f '' (Q ∩ {q | 0 ≤ halfSign b * q.2})
  have hR : ∀ b, IsClosed (R b) := fun b =>
    (((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (by fun_prop))).image_of_continuousOn
        (hc.mono inter_subset_left)).isClosed
  have hQ : ∀ b, corner b ⊆ Q := fun b q hq => by
    obtain ⟨h1, h2, -⟩ := hq
    refine ⟨Ioo_subset_Icc_self h1, ?_⟩
    rcases hs b with h | h <;> rw [h] at h2 <;> constructor <;> linarith [h2.1, h2.2]
  have hdiag : ∀ b, ∀ q ∈ corner b, ∀ s ∈ Icc (0 : ℝ) 1, f (s, 2 * s - 1) ≠ f q :=
    fun b q hq s hs' h => by
      have h' := hi (x₁ := (s, 2 * s - 1)) ⟨hs', by constructor <;> linarith [hs'.1, hs'.2]⟩
        (hQ b hq) h
      simpa [← h'] using hq.2.2
  have hcU : ∀ b, ∀ q ∈ corner b, f q ∈ U := fun b q hq =>
    (hf q (hQ b hq)).2 ⟨hq.1, fun h => by simpa [h] using hq.2.1.1⟩
  have hcB : ∀ b, ∀ q ∈ corner b, f q ∈ B → ∀ q' ∈ corner b, f q' ∈ B := fun b q hq h q' hq' =>
    ((convex_corner b).isPreconnected.image f (hc.mono (hQ b))).subset_of_closure_inter_subset hB
      ⟨_, ⟨q, hq, rfl⟩, h⟩ (by
        rintro _ ⟨hcl, p, hp, rfl⟩
        exact hBU _ (hcU b p hp) hcl (hdiag b p hp)) ⟨q', hq', rfl⟩
  have hedge : ∀ b, ∀ x ∈ U, x ∈ R b → x ∉ O → ∃ q ∈ corner b, f q = x := by
    rintro b _ hxU ⟨q, ⟨hq, hq0⟩, rfl⟩ hO
    obtain ⟨h1, h2⟩ := (hf q hq).1 hxU
    have h3 : halfSign b * q.2 = 1 := by
      have h3 : ¬ (-1 < q.2 ∧ q.2 < 1) := fun h => hO ⟨q, ⟨h1, h⟩, rfl⟩
      have h4 : 0 ≤ halfSign b * q.2 := hq0
      have h5 := hq.2
      by_contra h6
      rcases hs b with h | h <;> rw [h] at h4 h6
      · exact h3 ⟨by linarith, lt_of_le_of_ne h5.2 fun h => h6 (by linarith)⟩
      · exact h3 ⟨lt_of_le_of_ne h5.1 fun h => h6 (by linarith), by linarith⟩
    refine ⟨q, ⟨h1, by rw [h3]; simp, ?_⟩, rfl⟩
    rw [mul_sub, h3]
    rcases hs b with h | h <;> rw [h] <;> linarith [h1.1, h1.2]
  let P : Bool → Prop := fun b => ∀ q ∈ corner b, f q ∈ B
  have hends : ∀ b, (1 / 2, halfSign b) ∈ corner b := fun b => by
    rcases hs b with h | h <;> simp [corner, h] <;> norm_num
  have hO : ∀ b, f (1 / 2, halfSign b) ∉ O := by
    rintro b ⟨q, hq, h⟩
    have h' := hi (x₁ := q) ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
      (hQ b (hends b)) h
    subst h'
    rcases hs b with h | h <;> simp [h] at hq
  have hall : ∀ b, P b := by
    have key := isPreconnected_iff_subset_of_disjoint_closed.1 hU
      ((closure B \ O) ∪ ⋃ b, {x | P b ∧ x ∈ R b}) ((Bᶜ \ O) ∪ ⋃ b, {x | ¬ P b ∧ x ∈ R b})
      ((isClosed_closure.sdiff ho).union (isClosed_iUnion_of_finite fun b =>
        isClosed_const.inter (hR b)))
      ((hB.isClosed_compl.sdiff ho).union (isClosed_iUnion_of_finite fun b =>
        isClosed_const.inter (hR b))) (fun x hx => ?_) (eq_empty_of_forall_notMem ?_)
    · have hzR : ∀ b, z ∉ R b := fun b h => hzf (image_mono inter_subset_left h)
      have h := key.resolve_right fun h => by
        rcases h hzU with h | h
        · exact h.1 hzB
        · obtain ⟨b, hb⟩ := mem_iUnion.1 h
          exact hzR b hb.2
      intro b
      have hmem : f (1 / 2, halfSign b) ∈ B := by
        rcases h (hcU b _ (hends b)) with h | h
        · exact hBU _ (hcU b _ (hends b)) h.1 (hdiag b _ (hends b))
        · obtain ⟨b', hb, hx⟩ := mem_iUnion.1 h
          obtain ⟨q, hq, hqx⟩ := hedge b' _ (hcU b _ (hends b)) hx (hO b)
          exact hqx ▸ hb q hq
      exact hcB b _ (hends b) hmem
    · by_cases hO : x ∈ O
      · obtain ⟨q, hq, rfl⟩ := hO
        obtain ⟨b, hb⟩ : ∃ b, f q ∈ R b := by
          have hqQ : q ∈ Q := ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
          rcases le_total 0 q.2 with h | h
          · exact ⟨true, q, ⟨hqQ, by simpa [halfSign] using h⟩, rfl⟩
          · exact ⟨false, q, ⟨hqQ, by simpa [halfSign] using h⟩, rfl⟩
        by_cases h : P b
        · exact .inl (.inr (mem_iUnion.2 ⟨b, h, hb⟩))
        · exact .inr (.inr (mem_iUnion.2 ⟨b, h, hb⟩))
      · by_cases h : x ∈ B
        · exact .inl (.inl ⟨subset_closure h, hO⟩)
        · exact .inr (.inl ⟨h, hO⟩)
    · rintro x ⟨hx, ⟨h1, hO⟩ | h1, ⟨h2, hO'⟩ | h2⟩
      · refine h2 (hBU x hx h1 fun s hs h => hO' ?_)
        have hs' := ((hf (s, 2 * s - 1) ⟨hs, by constructor <;> linarith [hs.1, hs.2]⟩).1
          (h ▸ hx)).1
        exact ⟨_, ⟨hs', by constructor <;> linarith [hs'.1, hs'.2]⟩, h⟩
      · obtain ⟨b, hb, hxb⟩ := mem_iUnion.1 h2
        obtain ⟨q, hq, rfl⟩ := hedge b x hx hxb hO
        exact hb (hcB b q hq (hBU _ hx h1 (hdiag b q hq)))
      · obtain ⟨b, hb, hxb⟩ := mem_iUnion.1 h1
        obtain ⟨q, hq, rfl⟩ := hedge b x hx hxb hO'
        exact h2 (hb q hq)
      · obtain ⟨b, hb, q, hq, rfl⟩ := mem_iUnion.1 h1
        obtain ⟨b', hb', q', hq', h⟩ := mem_iUnion.1 h2
        obtain rfl := hi hq'.1 hq.1 h
        have h3 : 0 ≤ halfSign b * q'.2 := hq.2
        have h4 : 0 ≤ halfSign b' * q'.2 := hq'.2
        refine ((hf q' hq.1).1 hx).2 ?_
        cases b <;> cases b' <;> first | exact absurd hb hb' | skip
        all_goals simp only [halfSign] at h3 h4; norm_num at h3 h4; linarith
  rcases hv0.lt_or_gt with h | h
  · exact hall false _ ⟨by norm_num, by simp [halfSign]; constructor <;> linarith [hv.1], by
      simp [halfSign]; linarith⟩
  · exact hall true _ ⟨by norm_num, by simp [halfSign]; exact ⟨h, hv.2⟩, by
      simp [halfSign]; linarith⟩

open FloerAnalysis.SphereCircleFinger Manifold3.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The point of the Heegaard torus over two angles. -/
def torusPoint (q : ℝ × ℝ) : AngleTorus :=
  AngleTorus.mk (Circle.exp q.1 * half) (Circle.exp (-q.2))

/-- The point in the manifold. -/
theorem inclusion_torusPoint (q : ℝ × ℝ) :
    FloerAnalysis.SphereCircleFinger.inclusion (torusPoint q) =
      equator (Circle.exp q.2) (Circle.exp q.1) := by
  simp [FloerAnalysis.SphereCircleFinger.inclusion, torusPoint, AngleTorus.mk, mul_assoc,
    half_mul_half, ← Circle.exp_neg]

/-- The point depends continuously on the angles. -/
theorem continuous_torusPoint : Continuous torusPoint :=
  AngleTorus.continuous_mk (by fun_prop) (by fun_prop)

/-- The angles of a point on the torus. -/
theorem exp_eq_of_torusPoint {q q' : ℝ × ℝ} (h : torusPoint q = torusPoint q') :
    Circle.exp q.1 = Circle.exp q'.1 ∧ Circle.exp q.2 = Circle.exp q'.2 := by
  refine ⟨mul_right_cancel (congrArg Prod.fst h), ?_⟩
  have h2 : Circle.exp (-q.2) = Circle.exp (-q'.2) := congrArg Prod.snd h
  rwa [Circle.exp_neg, Circle.exp_neg, inv_inj] at h2

/-- Close angles are determined by the point. -/
theorem torusPoint_inj {q q' : ℝ × ℝ} (h : torusPoint q = torusPoint q')
    (h1 : |q.1 - q'.1| < 2 * π) (h2 : |q.2 - q'.2| < 2 * π) : q = q' :=
  Prod.ext (eq_of_exp_eq (exp_eq_of_torusPoint h).1 h1) (eq_of_exp_eq (exp_eq_of_torusPoint h).2 h2)

/-- An embedded open set of the plane is open on the torus. -/
theorem isOpen_image {g : ℝ × ℝ → AngleTorus} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) : IsOpen (g '' U) :=
  InvarianceOfDomain.isOpen_image_of_charted (E := ℝ × ℝ) (F := ℂ) (by simp) hU hc hi

/-- The bigon between the two circles in which the heights are positive. -/
def bigon : Set AngleTorus := torusPoint '' {q | q.1 ∈ Ioo 0 π ∧ 0 < q.2 ∧ q.2 < Real.sin q.1}

/-- The bigon is open. -/
theorem isOpen_bigon : IsOpen bigon := by
  refine isOpen_image ((isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (by fun_prop)))) continuous_torusPoint.continuousOn ?_
  rintro q ⟨hq, hq0, hq1⟩ q' ⟨hq', hq0', hq1'⟩ h
  have h1 := Real.sin_le_one q.1
  have h2 := Real.sin_le_one q'.1
  refine torusPoint_inj h ?_ ?_ <;> rw [abs_lt] <;> constructor <;>
    linarith [hq.1, hq.2, hq'.1, hq'.2, Real.pi_gt_three]

/-- The closure of the bigon. -/
theorem closure_bigon : closure bigon ⊆
    torusPoint '' {q | q.1 ∈ Icc 0 π ∧ 0 ≤ q.2 ∧ q.2 ≤ Real.sin q.1} := by
  refine closure_minimal (image_mono fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩)
    (IsCompact.isClosed ?_)
  refine IsCompact.image ?_ continuous_torusPoint
  refine (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (by fun_prop)))) fun q hq => ⟨hq.1, hq.2.1, hq.2.2.trans ?_⟩
  exact Real.sin_le_one _

/-- No strip about an arc of the upper circle has the bigon on both sides of a crossing. -/
theorem false_of_strip_mem_bigon {f : ℝ × ℝ → AngleTorus}
    (hc : ContinuousOn f (Icc 0 1 ×ˢ Icc (-1) 1)) (hi : InjOn f (Icc 0 1 ×ˢ Icc (-1) 1))
    {φ₀ : ℝ} (hφ : Real.sin φ₀ = 0) (h0 : f (1 / 2, 0) = torusPoint (φ₀, 0))
    (harc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ φ, f (s, 0) = torusPoint (φ, Real.sin φ))
    (hB : ∀ v ∈ Icc (-1 : ℝ) 1, v ≠ 0 → f (1 / 2, v) ∈ bigon) : False := by
  let g : ℝ × ℝ → AngleTorus := fun q => torusPoint (q.1, Real.sin q.1 + q.2)
  have hg : Continuous g := continuous_torusPoint.comp (by fun_prop)
  have hsin : ∀ {x y : ℝ}, Circle.exp x = Circle.exp y → Real.sin x = Real.sin y := fun h => by
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using
      congrArg (fun u : Circle => (u : ℂ).im) h
  have hopen : ∀ {V : Set (ℝ × ℝ)}, IsOpen V → V ⊆ Icc 0 1 ×ˢ Icc (-1) 1 → IsOpen (f '' V) :=
    fun hV h => isOpen_image hV (hc.mono h) (hi.mono h)
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have h0' : g (φ₀, 0) = f (1 / 2, 0) := by
    rw [h0]
    show torusPoint (φ₀, Real.sin φ₀ + 0) = _
    rw [hφ, add_zero]
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 (hg.continuousAt.preimage_mem_nhds
    ((hopen (isOpen_Ioo.prod isOpen_Ioo) hsub).mem_nhds
      (h0' ▸ ⟨(1 / 2, 0), ⟨by norm_num, by norm_num⟩, rfl⟩ :
        g (φ₀, 0) ∈ f '' (Ioo 0 1 ×ˢ Ioo (-1) 1))))
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, δ ≤ ε ∧ δ ≤ 1 := ⟨min ε 1, by positivity, min_le_left _ _,
    min_le_right _ _⟩
  have hV : ∀ q ∈ Ioo (φ₀ - δ) (φ₀ + δ) ×ˢ Ioo (-δ) δ, g q ∈ f '' (Ioo 0 1 ×ˢ Ioo (-1) 1) := by
    intro q hq
    refine hεO (Metric.mem_ball.2 (max_lt ?_ ?_)) <;> rw [Real.dist_eq, abs_lt] <;> constructor <;>
      simp only <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  have hN : IsOpen (g '' (Ioo (φ₀ - δ) (φ₀ + δ) ×ˢ Ioo (-δ) δ)) := by
    refine isOpen_image (isOpen_Ioo.prod isOpen_Ioo) hg.continuousOn fun q hq q' hq' h => ?_
    obtain ⟨h1, h2⟩ := exp_eq_of_torusPoint h
    have h3 := hsin h1
    refine Prod.ext (eq_of_exp_eq h1 ?_) ?_
    · rw [abs_lt]; constructor <;> linarith [hq.1.1, hq.1.2, hq'.1.1, hq'.1.2, Real.pi_gt_three]
    · have := eq_of_exp_eq h2 (by
        simp only [h3, add_sub_add_left_eq_sub, abs_lt]
        constructor <;> linarith [hq.2.1, hq.2.2, hq'.2.1, hq'.2.2, Real.pi_gt_three])
      simp only [h3] at this
      linarith
  have hlow : ∀ v ∈ Icc (-1 : ℝ) 1, v ≠ 0 →
      f (1 / 2, v) ∈ g '' (Ioo (φ₀ - δ) (φ₀ + δ) ×ˢ Ioo (-δ) δ) →
        f (1 / 2, v) ∈ g '' (Ioo (φ₀ - δ) (φ₀ + δ) ×ˢ Ioo (-δ) 0) := by
    rintro v hv hv0 ⟨q, hq, h⟩
    obtain ⟨q', ⟨-, h0, h1⟩, h'⟩ := hB v hv hv0
    obtain ⟨h2, h3⟩ := exp_eq_of_torusPoint (h.trans h'.symm)
    have h4 := hsin h2
    have h5 := eq_of_exp_eq h3 (by
      simp only [abs_lt]
      constructor <;> linarith [hq.2.1, hq.2.2, Real.pi_gt_three, Real.sin_le_one q'.1])
    simp only at h5
    exact ⟨q, ⟨hq.1, hq.2.1, by linarith⟩, h⟩
  have hsides := IsPreconnected.subset_or_subset (u := f '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (v := f '' (Ioo 0 1 ×ˢ Ioo (-1) 0)) (s := g '' (Ioo (φ₀ - δ) (φ₀ + δ) ×ˢ Ioo (-δ) 0))
    (hopen (isOpen_Ioo.prod isOpen_Ioo) fun q hq => hsub ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩)
    (hopen (isOpen_Ioo.prod isOpen_Ioo) fun q hq => hsub ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩)
    (disjoint_left.2 fun _ ⟨p, hp, hx⟩ ⟨p', hp', hx'⟩ => by
      have h := hi (hsub ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩)
        (hsub ⟨hp'.1, hp'.2.1, by linarith [hp'.2.2]⟩) (hx.trans hx'.symm)
      linarith [hp.2.1, hp'.2.2, congrArg Prod.snd h])
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p, hp, h⟩ := hV q ⟨hq.1, hq.2.1, hq.2.2.trans hδ⟩
      rw [← h]
      rcases lt_trichotomy p.2 0 with h0 | h0 | h0
      · exact .inr ⟨p, ⟨hp.1, hp.2.1, h0⟩, rfl⟩
      · obtain ⟨φ, hφ⟩ := harc p.1 (Ioo_subset_Icc_self hp.1)
        rw [← h0] at hφ
        obtain ⟨h1, h2⟩ := exp_eq_of_torusPoint (h.symm.trans hφ)
        have h3 := hsin h1
        have h4 := eq_of_exp_eq h2 (by
          simp only [h3, add_sub_cancel_left, abs_lt]
          constructor <;> linarith [hq.2.1, hq.2.2, Real.pi_gt_three])
        simp only [h3] at h4
        linarith [hq.2.2]
      · exact .inl ⟨p, ⟨hp.1, h0, hp.2.2⟩, rfl⟩)
    (((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _ hg.continuousOn)
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), f (1 / 2, v) ∈ g '' (Ioo (φ₀ - δ) (φ₀ + δ) ×ˢ Ioo (-δ) δ) := by
    refine ContinuousAt.preimage_mem_nhds (f := fun v : ℝ => f (1 / 2, v)) ?_ (hN.mem_nhds
      ⟨(φ₀, 0), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, h0'⟩)
    exact ContinuousAt.comp (f := fun v : ℝ => ((1 / 2 : ℝ), v))
      (hc.continuousAt (prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
        (Icc_mem_nhds (by norm_num) (by norm_num)))) (by fun_prop)
  obtain ⟨r, hr, hrv⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨η, hη, hηr, hη1⟩ : ∃ η > 0, η < r ∧ η < 1 := ⟨min r 1 / 2, by positivity, by
    linarith [min_le_left r 1, lt_min hr one_pos], by
    linarith [min_le_right r 1, lt_min hr one_pos]⟩
  have hp := hlow η ⟨by linarith, hη1.le⟩ hη.ne' (hrv (by simpa [abs_of_pos hη] using hηr))
  have hm := hlow (-η) ⟨by linarith, by linarith⟩ (neg_ne_zero.2 hη.ne')
    (hrv (by simpa [abs_of_pos hη] using hηr))
  have hQ : ∀ v ∈ Ioo (-1 : ℝ) 1, ((1 / 2 : ℝ), v) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun v hv =>
    hsub ⟨by norm_num, hv⟩
  rcases hsides with h | h
  · obtain ⟨p, hp, hx⟩ := h hm
    have h' := hi (hsub ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩)
      (hQ (-η) ⟨by linarith, by linarith⟩) hx
    linarith [hp.2.1, congrArg Prod.snd h']
  · obtain ⟨p, hp, hx⟩ := h hp
    have h' := hi (hsub ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩)
      (hQ η ⟨by linarith, by linarith⟩) hx
    linarith [hp.2.2, congrArg Prod.snd h']

end HeegaardFloer.AnnulusBook

end
