import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.EllipseMap
import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianCircleMap
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.HomologySphere
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryDehn
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedHomology
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Reparametrisation
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Surgery on Y-graphs in the sphere gives homology spheres

Take any family of disjoint Y-graphs in the sphere, whatever the knotting, linking and framings
of their leaves. The longitude of an ellipse winds once about its leaf and not about any other
curve of the link, so the windings form a unimodular matrix.

## Main results

* `Canon.YGraphSurgery.exists_homologySphere_surgery`
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Canon.YGraphSurgery

open BorromeanTubes
open UnknotTube (V)
open LensGluing (phase)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ι : Type*} {e : ι → V → M}

/-- The standard tubes carried into the manifold by each Y-graph of a family. -/
def familyTubes (e : ι → V → M) (c : ι × Bool × Fin 3) : Circle × ℂ → M :=
  e c.1 ∘ standardTubes c.2

variable (h : IsStandardYGraphTubes standardTubes)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
include h in
theorem coreCircle_familyTubes (e : ι → V → M) (c : ι × Bool × Fin 3) :
    coreCircle (familyTubes e c) = e c.1 '' yGraphComponent c.2 := by
  obtain ⟨ht, -⟩ := (h.1 c.2).1
  rw [← ht.range_core, ← range_comp]
  rfl

theorem injOn_yGraph {f : V → M} (hf : IsYGraph o f) : InjOn f yGraphDomain := fun p hp q hq he =>
  congrArg Subtype.val (hf.isOpenEmbedding.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) he)

include h in
theorem component_subset_domain (c : Bool × Fin 3) : yGraphComponent c ⊆ yGraphDomain := by
  obtain ⟨ht, -⟩ := (h.1 c).1
  rw [← ht.range_core]
  rintro _ ⟨z, rfl⟩
  exact (h.1 c).2 ⟨_, rfl⟩

include h in
theorem isFramedLinkTubes_familyTubes [Finite ι] (he : IsYGraphFamily o e) :
    IsFramedLinkTubes o (familyTubes e) where
  tube c := (h.1 c.2).1.1.comp_of_subset (h.1 c.2).2 (injOn_yGraph (he.yGraph c.1))
    (he.yGraph c.1).isLocalDiffeomorphAt (he.yGraph c.1).orientation
  disjoint c c' hc := by
    show Disjoint (range (e c.1 ∘ standardTubes c.2)) (range (e c'.1 ∘ standardTubes c'.2))
    rw [range_comp, range_comp]
    by_cases h1 : c.1 = c'.1
    · rw [h1]
      exact disjoint_image_image fun a ha b hb e' =>
        disjoint_left.1 (h.2 fun q => hc (Prod.ext h1 q)) ha
          ((injOn_yGraph (he.yGraph c'.1)) ((h.1 c.2).2 ha) ((h.1 c'.2).2 hb) e' ▸ hb)
    · exact (he.disjoint h1).mono (image_mono (h.1 c.2).2) (image_mono (h.1 c'.2).2)
  finite := inferInstance

include h in
/-- A point of the handlebody of one Y-graph is on a curve of the link only if it is on that
curve of the same Y-graph. -/
theorem notMem_image_component (he : IsYGraphFamily o e) {g g' : ι} {c : Bool × Fin 3} {p : V}
    (hp : p ∈ yGraphDomain) (hc : g ≠ g' ∨ p ∉ yGraphComponent c) :
    e g p ∉ e g' '' yGraphComponent c := by
  rintro ⟨q, hq, hqp⟩
  have hq' := component_subset_domain h c hq
  by_cases hg : g = g'
  · subst hg
    exact (hc.resolve_left fun h => h rfl) (injOn_yGraph (he.yGraph g) hq' hp hqp ▸ hq)
  · exact disjoint_left.1 (he.disjoint hg) ⟨p, hp, rfl⟩ ⟨q, hq', hqp⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A map to the circle on a subspace, extended to all points. -/
theorem exists_extend {K : Set M} (θ : C(↥Kᶜ, Circle)) :
    ∃ Θ : M → Circle, ContinuousOn Θ Kᶜ ∧ ∀ q : ↥Kᶜ, Θ q = θ q := by
  classical
  refine ⟨fun q => if hq : q ∈ Kᶜ then θ ⟨q, hq⟩ else 1, ?_, fun q => dif_pos q.2⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine θ.continuous.congr fun q => ?_
  show θ q = dite _ _ _
  rw [dif_pos q.2]

/-! ### Points of the disc of an ellipse -/

theorem curvePoint_ellipse (j : Fin 3) (t : ℝ) : curvePoint (false, j) t j = 2 * Real.cos t ∧
    curvePoint (false, j) t (j + 1) = Real.sin t ∧ curvePoint (false, j) t (j + 2) = 0 := by
  rw [curvePoint_eq]
  fin_cases j <;> simp [componentCentre, componentMap, ellipseMap]

theorem curvePoint_two_pi (c : Bool × Fin 3) (x : ℝ) :
    curvePoint c (2 * Real.pi + x) = curvePoint c x := by
  simp [curvePoint, Circle.exp_add]

/-- A point of the disc of an ellipse lies in the handlebody, off the next ellipse and off the
leaves of the others. -/
theorem disc_point {j : Fin 3} {p : V} (h₁ : p j ^ 2 / 4 + p (j + 1) ^ 2 ≤ 1)
    (h₂ : p (j + 2) = 0) : p ∈ yGraphDomain ∧ p ∉ yGraphComponent (false, j + 1) ∧
      (∀ k, k ≠ j → p ∉ yGraphComponent (true, k)) ∧
      (p ∈ yGraphComponent (true, j) → p j = 3 / 2 ∧ p (j + 1) = 0) := by
  refine ⟨fun i ⟨h₃, h₄⟩ => ?_, fun ⟨h₃, h₄⟩ => ?_, fun k hk ⟨h₃, h₄⟩ => ?_, fun ⟨h₃, h₄⟩ => ?_⟩
  · fin_cases j <;> fin_cases i <;> simp at h₁ h₂ h₃ h₄ <;>
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  · fin_cases j <;> simp at h₁ h₂ h₃ h₄ <;> simp [h₂, h₄] at h₁ h₃ <;>
      nlinarith [sq_abs (p 0), sq_abs (p 1), sq_abs (p 2), abs_nonneg (p 0), abs_nonneg (p 1),
        abs_nonneg (p 2)]
  · fin_cases j <;> fin_cases k <;> simp at hk h₁ h₂ h₃ h₄ <;> (try rw [h₄] at h₁) <;>
      (try rw [h₂] at h₃) <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  · refine ⟨?_, h₄⟩
    rw [h₄] at h₁
    rw [h₂] at h₃
    have ha : p j ≤ 2 := by nlinarith
    have h0 : (p j - 3 / 2) * (p j - 5 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h0 | h0 <;> linarith

theorem smul_curvePoint_mem_disc (j : Fin 3) (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s • curvePoint (false, j) t) j ^ 2 / 4 + (s • curvePoint (false, j) t) (j + 1) ^ 2 ≤ 1 ∧
      (s • curvePoint (false, j) t) (j + 2) = 0 := by
  obtain ⟨e₁, e₂, e₃⟩ := curvePoint_ellipse j t
  refine ⟨?_, by simp [e₃]⟩
  simp only [PiLp.smul_apply, smul_eq_mul, e₁, e₂]
  calc (s * (2 * Real.cos t)) ^ 2 / 4 + (s * Real.sin t) ^ 2
      = s ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    _ ≤ 1 := by rw [Real.sin_sq_add_cos_sq]; nlinarith [hs.1, hs.2]

/-- The meridian of a leaf at the point where it pierces the disc of its ellipse. -/
def meridianPoint (j : Fin 3) (t : ℝ) : V :=
  standardTubes (true, j) (Circle.exp (-(Real.pi / 2)), (Circle.exp t : ℂ))

/-- That meridian in coordinates. -/
theorem meridianPoint_eq (j : Fin 3) (t : ℝ) : ∃ r D : ℝ, 0 < r ∧ r ≤ 1 / 100 ∧
    D = Real.sqrt (1 + r ^ 2) - r * Real.sin t ∧ meridianPoint j t j = 2 - 1 / (2 * D) ∧
      meridianPoint j t (j + 1) = r * Real.cos t / (2 * D) ∧
        meridianPoint j t (j + 2) = 0 := by
  set r : ℝ := 1 / 100 * (Real.sqrt 2)⁻¹ with hr
  have h2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hsq : squeeze (1 / 100) (Circle.exp t : ℂ) = (r : ℂ) * (Circle.exp t : ℂ) := by
    rw [BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply, Circle.norm_coe,
      smul_smul, Complex.real_smul, hr]
    norm_num
  have hr0 : 0 < r := by positivity
  refine ⟨r, _, hr0, ?_, rfl, ?_⟩
  · rw [hr]
    exact mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ h2)
  · simp only [meridianPoint, standardTubes, affineTube, hsq, UnknotTube.tube,
      UnknotTube.tubeMap, UnknotTube.den, UnknotTube.point, norm_mul, Complex.norm_real,
      Circle.norm_coe, mul_one, Real.norm_of_nonneg hr0.le]
    fin_cases j <;>
      simp [componentCentre, componentMap, leafMap, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
      generalize Real.sqrt (1 + r ^ 2) - r * Real.sin t = D <;>
      refine ⟨?_, ?_⟩ <;> ring

/-- In coordinates the segment from the meridian to the ellipse lies in the disc and does not
pass through the point where the leaf pierces it. -/
theorem segment_coordinates {r D u s : ℝ} (t : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (hD : D = Real.sqrt (1 + r ^ 2) - r * Real.sin t) (hDu : D * u = 1 / 2)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ((1 - s) * (2 - u) + s * (2 * -Real.sin t)) ^ 2 / 4 +
        ((1 - s) * (r * Real.cos t * u) + s * Real.cos t) ^ 2 ≤ 1 ∧
      ¬((1 - s) * (2 - u) + s * (2 * -Real.sin t) = 3 / 2 ∧
        (1 - s) * (r * Real.cos t * u) + s * Real.cos t = 0) := by
  have hs1 := Real.neg_one_le_sin t
  have hs2 := Real.sin_le_one t
  have hc1 := Real.neg_one_le_cos t
  have hc2 := Real.cos_le_one t
  have hq1 : 1 ≤ Real.sqrt (1 + r ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have hq2 : Real.sqrt (1 + r ^ 2) ≤ 1 + r ^ 2 :=
      (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have hDlo : 99 / 100 ≤ D := by rw [hD]; nlinarith
  have hDhi : D ≤ 102 / 100 := by rw [hD]; nlinarith
  have hu0 : 0 < u := pos_of_mul_pos_right (by linarith) (show 0 ≤ D by linarith)
  have hu1 : 49 / 100 ≤ u := by nlinarith
  have hu2 : u ≤ 51 / 100 := by nlinarith
  have hru : |r * Real.cos t * u| ≤ 1 / 100 := by
    rw [abs_mul, abs_mul, abs_of_pos hr0, abs_of_pos hu0]
    calc r * |Real.cos t| * u ≤ r * 1 * 1 := by
          gcongr
          exacts [Real.abs_cos_le_one t, by linarith]
      _ ≤ 1 / 100 := by linarith
  have hA : (2 - u) ^ 2 / 4 + (r * Real.cos t * u) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hru 2
    rw [sq_abs] at this
    nlinarith
  refine ⟨?_, fun ⟨ha, hb⟩ => ?_⟩
  · calc _ ≤ (1 - s) * ((2 - u) ^ 2 / 4 + (r * Real.cos t * u) ^ 2) +
          s * ((2 * -Real.sin t) ^ 2 / 4 + Real.cos t ^ 2) := by
          have h0 := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
          linear_combination (mul_nonneg h0 (sq_nonneg (2 - u - 2 * -Real.sin t))) / 4 +
            mul_nonneg h0 (sq_nonneg (r * Real.cos t * u - Real.cos t))
      _ ≤ (1 - s) * 1 + s * 1 := by
          gcongr
          · exact sub_nonneg.2 hs.2
          · exact hs.1
          · linarith [Real.sin_sq_add_cos_sq t,
                show (2 * -Real.sin t) ^ 2 / 4 = Real.sin t ^ 2 by ring]
      _ = 1 := by ring
  have hpos : 0 < (1 - s) * (r * u) + s := by
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa using mul_pos hr0 hu0
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hr0.le hu0.le)]
  have hcos : Real.cos t = 0 := (mul_eq_zero.1 (show Real.cos t * ((1 - s) * (r * u) + s) = 0 by
    linear_combination hb)).resolve_right hpos.ne'
  have hsin : Real.sin t = 1 ∨ Real.sin t = -1 := by
    have := Real.sin_sq_add_cos_sq t
    rw [hcos] at this
    exact sq_eq_one_iff.1 (by linarith)
  have hrr : r ^ 2 < r := by
    calc r ^ 2 = r * r := sq r
      _ < r * 1 := mul_lt_mul_of_pos_left (by linarith) hr0
      _ = r := mul_one r
  have hsu := mul_nonneg hs.1 (show 0 ≤ 2 - u by linarith)
  rcases hsin with h1 | h1 <;> rw [h1] at ha hD
  · have : D * u < 1 * u := mul_lt_mul_of_pos_right (by linarith) hu0
    linarith [hs.1]
  · have : 1 * u < D * u := mul_lt_mul_of_pos_right (by linarith) hu0
    linarith [mul_nonneg hs.1 hu0.le]

/-- The segment from the meridian to the ellipse stays in the disc and misses the leaf. -/
theorem segment_meridian (j : Fin 3) (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    let p := (1 - s : ℝ) • meridianPoint j t + s • curvePoint (false, j) (t + Real.pi / 2)
    p ∈ yGraphDomain ∧ p ∉ yGraphComponent (true, j) := by
  intro p
  obtain ⟨e₁, e₂, e₃⟩ := curvePoint_ellipse j (t + Real.pi / 2)
  rw [Real.cos_add_pi_div_two] at e₁
  rw [Real.sin_add_pi_div_two] at e₂
  obtain ⟨r, D, hr0, hr1, hD, m₁, m₂, m₃⟩ := meridianPoint_eq j t
  have hD0 : 0 < D := by
    have : 1 ≤ Real.sqrt (1 + r ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
    rw [hD]
    nlinarith [Real.sin_le_one t]
  have hm2 : meridianPoint j t (j + 1) = r * Real.cos t * (1 / (2 * D)) := by rw [m₂]; ring
  have pj : p j = (1 - s) * (2 - 1 / (2 * D)) + s * (2 * -Real.sin t) := by simp [p, e₁, m₁]
  have pj1 : p (j + 1) = (1 - s) * (r * Real.cos t * (1 / (2 * D))) + s * Real.cos t := by
    simp [p, e₂, hm2]
  have pj2 : p (j + 2) = 0 := by simp [p, e₃, m₃]
  obtain ⟨hp, hne⟩ := segment_coordinates t hr0 hr1 hD
    (show D * (1 / (2 * D)) = 1 / 2 by field_simp) hs
  rw [← pj, ← pj1] at hp hne
  obtain ⟨hdom, -, -, hq⟩ := disc_point hp pj2
  exact ⟨hdom, fun hm => hne (hq hm)⟩

/-! ### The windings -/

/-- The loop at radius one about a core winds like the core. -/
theorem winds_longitude {i k : ι × Bool × Fin 3} (hl : IsFramedLinkTubes o (familyTubes e))
    (hik : i ≠ k) {Θ : M → Circle} (hΘ : ContinuousOn Θ (coreCircle (familyTubes e k))ᶜ) {n : ℤ}
    (hn : Winds (fun t => Θ (e i.1 (curvePoint i.2 t))) n) :
    Winds (fun t => Θ (familyTubes e i (Circle.exp t, 1))) n := by
  refine Winds.of_homotopy (fun v : ℝ × ℝ => Θ (familyTubes e i (Circle.exp v.1, (v.2 : ℂ))))
    (hΘ.comp_continuous ((hl.tube i).isOpenEmbedding.continuous.comp (by fun_prop)) fun v hm =>
      disjoint_left.1 (hl.disjoint hik) ⟨_, rfl⟩ (coreCircle_subset_range _ hm)) (fun r => by simp)
    (f := fun t => Θ (e i.1 (curvePoint i.2 t))) (fun t => ?_) (fun t => by simp) hn
  simp [familyTubes, curvePoint]

include h in
/-- A map to the circle off a curve that misses the disc of an ellipse does not wind on it. -/
theorem winds_disc (he : IsYGraphFamily o e) {g : ι} {j : Fin 3} {k : ι × Bool × Fin 3}
    (hk : g ≠ k.1 ∨ (k.2.1 = true ∧ k.2.2 ≠ j) ∨ (k.2.1 = false ∧ k.2.2 = j + 1))
    {Θ : M → Circle} (hΘ : ContinuousOn Θ (coreCircle (familyTubes e k))ᶜ) :
    Winds (fun t => Θ (e g (curvePoint (false, j) t))) 0 := by
  let cl : ℝ → ℝ := fun r => max 0 (min 1 r)
  have hcl : ∀ r, cl r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hd : ∀ t r, (cl r • curvePoint (false, j) t) ∈ yGraphDomain := fun t r =>
    (disc_point (smul_curvePoint_mem_disc j t (hcl r)).1 (smul_curvePoint_mem_disc j t (hcl r)).2).1
  have hoff : ∀ t r, e g (cl r • curvePoint (false, j) t) ∈ (coreCircle (familyTubes e k))ᶜ :=
    fun t r => by
      obtain ⟨-, h₁, h₂, -⟩ := disc_point (smul_curvePoint_mem_disc j t (hcl r)).1
        (smul_curvePoint_mem_disc j t (hcl r)).2
      rw [mem_compl_iff, coreCircle_familyTubes h]
      refine notMem_image_component h he (hd t r) (hk.imp_right ?_)
      obtain ⟨kg, kb, kj⟩ := k
      rintro (⟨rfl, hkj⟩ | ⟨rfl, rfl⟩)
      exacts [h₂ kj hkj, h₁]
  refine Winds.of_homotopy (fun v : ℝ × ℝ => Θ (e g (cl v.2 • curvePoint (false, j) v.1))) ?_
    (fun r => by rw [← add_zero (2 * Real.pi), curvePoint_two_pi])
    (f := fun _ => Θ (e g 0)) (fun t => by simp [cl]) (fun t => by simp [cl]) (winds_const _)
  refine hΘ.comp_continuous ?_ fun v => hoff _ _
  refine continuous_iff_continuousAt.2 fun v => ContinuousAt.comp (g := e g)
    ((he.yGraph g).isLocalDiffeomorphAt _ (hd _ _)).contMDiffAt.continuousAt ?_
  have hclc : Continuous cl := by fun_prop
  exact ((hclc.comp continuous_snd).smul
    ((continuous_curvePoint _).comp continuous_fst)).continuousAt

include h in
/-- On an ellipse a map that winds once on the meridian of its leaf winds once. -/
theorem winds_leafMap (he : IsYGraphFamily o e) [Finite ι] {g : ι} {j : Fin 3} {Θ : M → Circle}
    (hΘ : ContinuousOn Θ (coreCircle (familyTubes e (g, true, j)))ᶜ)
    (hm : Winds (fun t => Θ (familyTubes e (g, true, j) (1, (Circle.exp t : ℂ)))) 1) :
    Winds (fun t => Θ (e g (curvePoint (false, j) t))) 1 := by
  have hl := isFramedLinkTubes_familyTubes h he
  have ht := (hl.tube (g, true, j)).isOpenEmbedding
  have h1 : Winds (fun t => Θ (e g (meridianPoint j t))) 1 := by
    refine Winds.of_homotopy (fun v : ℝ × ℝ => Θ (familyTubes e (g, true, j)
      (Circle.exp (-(Real.pi / 2) * v.2), (Circle.exp v.1 : ℂ)))) ?_ (fun r => by simp)
      (fun t => by simp) (fun t => by simp [familyTubes, meridianPoint]) hm
    refine hΘ.comp_continuous (ht.continuous.comp (by fun_prop)) fun v ⟨z, hz⟩ => ?_
    exact Circle.coe_ne_zero _ (congrArg Prod.snd (ht.injective hz)).symm
  let cl : ℝ → ℝ := fun r => max 0 (min 1 r)
  have hcl : ∀ r, cl r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclc : Continuous cl := by fun_prop
  have h2 : Winds (fun t => Θ (e g (curvePoint (false, j) (t + Real.pi / 2)))) 1 := by
    refine Winds.of_homotopy (fun v : ℝ × ℝ => Θ (e g ((1 - cl v.2 : ℝ) • meridianPoint j v.1 +
      cl v.2 • curvePoint (false, j) (v.1 + Real.pi / 2)))) ?_ (fun r => ?_)
      (fun t => by simp [cl]) (fun t => by simp [cl]) h1
    · refine hΘ.comp_continuous (continuous_iff_continuousAt.2 fun v =>
        ContinuousAt.comp (g := e g) ((he.yGraph g).isLocalDiffeomorphAt _
          (segment_meridian j _ (hcl _)).1).contMDiffAt.continuousAt ?_) fun v => ?_
      · have hmc : Continuous (meridianPoint j) :=
          (isLocalDiffeomorph_affineTube (by norm_num) _ _).contMDiff.continuous.comp
            (continuous_const.prodMk (continuous_subtype_val.comp Circle.exp.continuous))
        exact (((continuous_const.sub (hclc.comp continuous_snd)).smul
          (hmc.comp continuous_fst)).add ((hclc.comp continuous_snd).smul
            ((continuous_curvePoint _).comp
              (continuous_fst.add continuous_const)))).continuousAt
      · rw [mem_compl_iff, coreCircle_familyTubes h]
        exact notMem_image_component h he (segment_meridian j _ (hcl _)).1
          (.inr (segment_meridian j _ (hcl _)).2)
    · rw [curvePoint_two_pi, zero_add]
      simp [meridianPoint]
  refine Winds.of_homotopy (fun v : ℝ × ℝ =>
    Θ (e g (curvePoint (false, j) (v.1 + (1 - v.2) * (Real.pi / 2))))) ?_
    (fun r => by rw [curvePoint_two_pi, zero_add]) (fun t => by simp) (fun t => by simp) h2
  refine hΘ.comp_continuous (continuous_iff_continuousAt.2 fun v =>
    ContinuousAt.comp (g := e g) ((he.yGraph g).isLocalDiffeomorphAt _
      (component_subset_domain h _ (curvePoint_mem _ _))).contMDiffAt.continuousAt ?_) fun v => ?_
  · exact ((continuous_curvePoint _).comp (by fun_prop)).continuousAt
  · rw [mem_compl_iff, coreCircle_familyTubes h]
    refine notMem_image_component h he (component_subset_domain h _ (curvePoint_mem _ _))
      (.inr fun hm' => ?_)
    obtain ⟨h₁, h₂⟩ := curvePoint_mem (false, j) (v.1 + (1 - v.2) * (Real.pi / 2))
    obtain ⟨h₃, h₄⟩ := hm'
    fin_cases j <;> simp at h₁ h₂ h₃ h₄ <;> simp [h₂, h₄] at h₁ h₃ <;> nlinarith

include h in
/-- On the longitudes of the link the map of an ellipse winds once along its leaf, in the negative
sense, and along no other curve; it is constant outside the handlebody of its Y-graph. -/
theorem exists_ellipse_windings (he : IsYGraphFamily o e) [Finite ι] [DecidableEq ι] [T2Space M]
    (k : ι × Fin 3) :
    ∃ Θ : M → Circle, ContinuousOn Θ (coreCircle (familyTubes e (k.1, false, k.2)))ᶜ ∧
      (∀ q, q ∉ e k.1 '' yGraphDomain → Θ q = 1) ∧
      (∀ p ∈ yGraphDomain, p ∉ yGraphComponent (false, k.2) → Θ (e k.1 p) = discAngle k.2 p) ∧
      ∀ i, Winds (fun t => Θ (familyTubes e i (Circle.exp t, 1)))
        (if i.2.1 = true ∧ i.1 = k.1 ∧ i.2.2 = k.2 then -1 else 0) := by
  obtain ⟨g', j'⟩ := k
  have hl := isFramedLinkTubes_familyTubes h he
  obtain ⟨θ, hθ, hθ1⟩ := exists_ellipseMap (he.yGraph g') j'
  obtain ⟨Θ, hΘc, hΘ⟩ := exists_extend θ
  have hK : coreCircle (familyTubes e (g', false, j')) = e g' '' yGraphComponent (false, j') :=
    coreCircle_familyTubes h e _
  have hdisc : ∀ p ∈ yGraphDomain, p ∉ yGraphComponent (false, j') →
      Θ (e g' p) = discAngle j' p := fun p hp hpk =>
    (hΘ ⟨_, notMem_image_component h he hp (.inr hpk)⟩).trans (hθ p hp _ rfl)
  have hone : ∀ q, q ∉ e g' '' discRegion j' → Θ q = 1 := fun q hq =>
    (hΘ ⟨q, fun ⟨p, hp, hpq⟩ => hq ⟨p, component_subset_discRegion j' hp, hpq⟩⟩).trans (hθ1 _ hq)
  refine ⟨Θ, hK ▸ hΘc,
    fun q hq => hone q fun hm => hq (image_mono (discRegion_subset_domain j') hm), hdisc,
    fun ⟨g, b, j⟩ => ?_⟩
  by_cases hown : (g, b, j) = (g', false, j')
  · obtain ⟨rfl, rfl, rfl⟩ : g = g' ∧ b = false ∧ j = j' := by simpa using hown
    rw [if_neg (by simp)]
    obtain ⟨ht, hnull⟩ := (h.1 (false, j)).1
    let π : C(↥(yGraphComponent (false, j))ᶜ, Circle) :=
      ⟨fun p => discAngle j p.1, continuous_iff_continuousAt.2 fun p =>
        (continuousAt_discAngle p.2).comp continuous_subtype_val.continuousAt⟩
    obtain ⟨l, hl'⟩ := exists_lift_of_isNullHomologousCurve hnull π
    refine ⟨⟨fun t => l (Circle.exp t), by fun_prop⟩, fun t => ?_, by simp⟩
    exact (hl' _).trans
      (hdisc _ ((h.1 (false, j)).2 ⟨_, rfl⟩) (ht.longitude (Circle.exp t)).2).symm
  refine winds_longitude hl hown (hK ▸ hΘc) ?_
  have hdom : ∀ t, curvePoint (b, j) t ∈ yGraphDomain := fun t =>
    component_subset_domain h _ (curvePoint_mem _ t)
  by_cases hg : g = g'
  swap
  · rw [if_neg (by simp [hg])]
    have : ∀ t, Θ (e g (curvePoint (b, j) t)) = 1 := fun t => hone _ fun ⟨p, hp, hpq⟩ =>
      disjoint_left.1 (he.disjoint hg) ⟨_, hdom t, rfl⟩ ⟨p, discRegion_subset_domain j' hp, hpq⟩
    simp only [this]
    exact winds_const 1
  subst hg
  have hfar : (b = true ∧ j ≠ j' ∨ b = false ∧ j = j' + 1) →
      ∀ t, Θ (e g (curvePoint (b, j) t)) = 1 := fun hb t => hone _ fun ⟨p, hp, hpq⟩ =>
    notMem_discRegion (curvePoint_mem (b, j) t) hb
      (injOn_yGraph (he.yGraph g) (discRegion_subset_domain j' hp) (hdom t) hpq ▸ hp)
  cases b
  · rw [if_neg (by simp)]
    by_cases hj : j = j' + 1
    · simp only [hfar (.inr ⟨rfl, hj⟩)]
      exact winds_const 1
    · refine winds_disc h he (k := (g, false, j')) (.inr (.inr ⟨rfl, ?_⟩)) (hK ▸ hΘc)
      have key : ∀ a b : Fin 3, a ≠ b → a ≠ b + 1 → b = a + 1 := by decide
      exact key j j' (fun e => hown (by rw [e])) hj
  · by_cases hj : j = j'
    · subst hj
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      obtain ⟨L, hL, hd⟩ := winds_discAngle_leaf j
      refine ⟨L, fun t => (hL t).trans (hdisc _ (hdom t) ?_).symm, hd⟩
      intro hm'
      obtain ⟨h₁, h₂⟩ := curvePoint_mem (true, j) t
      obtain ⟨h₃, h₄⟩ := hm'
      fin_cases j <;> simp at h₁ h₂ h₃ h₄ <;> simp [h₂, h₄] at h₁ h₃ <;> nlinarith
    · rw [if_neg (by simp [hj])]
      simp only [hfar (.inl ⟨rfl, hj⟩)]
      exact winds_const 1

/-! ### In the sphere -/

variable {e : ι → V → SphereThree}

include h in
/-- In the sphere the map of a leaf can be chosen to wind once on its ellipse and on no other. -/
theorem exists_leaf_windings (he : IsYGraphFamily (ManifoldOrientation.sphere 3) e) [Finite ι]
    [DecidableEq ι] (k : ι × Fin 3) :
    ∃ Θ : SphereThree → Circle, ContinuousOn Θ (coreCircle (familyTubes e (k.1, true, k.2)))ᶜ ∧
      ∀ g j, Winds (fun t => Θ (familyTubes e (g, false, j) (Circle.exp t, 1)))
        (if g = k.1 ∧ j = k.2 then 1 else 0) := by
  obtain ⟨g', j'⟩ := k
  have hl := isFramedLinkTubes_familyTubes h he
  have ht := hl.tube (g', true, j')
  let T : SolidTorus → SphereThree := closedUnitTube (familyTubes e (g', true, j'))
  have hT : IsTube T := ⟨_, ht.isOpenEmbedding, fun _ => rfl⟩
  have hK : tubeCore T = coreCircle (familyTubes e (g', true, j')) := ht.tubeCore_eq
  obtain ⟨θ, L, hL, hd⟩ := hT.exists_circleMap_meridian
  obtain ⟨Θ, hΘc, hΘ⟩ := exists_extend θ
  rw [hK] at hΘc
  refine ⟨Θ, hΘc, fun g j => winds_longitude hl (by simp) hΘc ?_⟩
  by_cases hc : g = g' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := hc
    rw [if_pos ⟨rfl, rfl⟩]
    refine winds_leafMap h he hΘc ⟨L, fun t => ?_, by rw [hd]; simp⟩
    exact (hL t).trans (hΘ (hT.torusToCompl (1, Circle.exp t))).symm
  · rw [if_neg hc]
    refine winds_disc h he (k := (g', true, j')) ?_ hΘc
    by_cases hg : g = g'
    · exact .inr (.inl ⟨rfl, fun e => hc ⟨hg, e.symm⟩⟩)
    · exact .inl hg

include h in
/-- Surgery on any family of disjoint Y-graphs in the sphere gives an integral homology
sphere. -/
theorem exists_homologySphere_surgery [Fintype ι] [DecidableEq ι]
    (he : IsYGraphFamily (ManifoldOrientation.sphere 3) e) :
    ∃ N : ClosedOrientedManifold 3, IsIntegralHomologySphere N.carrier ∧
      IsFramedSurgery (ManifoldOrientation.sphere 3) N.orientation (familyTubes e) := by
  have hl := isFramedLinkTubes_familyTubes h he
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨{ carrier := SphereThree, orientation := ManifoldOrientation.sphere 3 },
      isIntegralHomologySphere_sphereThree, fun c => isEmptyElim c.1, id, hl,
      fun c => isEmptyElim c.1, fun c => isEmptyElim c.1, fun c => isEmptyElim c.1, contMDiffOn_id,
      Set.injOn_id _, by simp, fun p _ => isOrientationPreserving_id _ p, fun c => isEmptyElim c.1,
      fun p _ hb => absurd hb (not_isBoundaryPoint p)⟩
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨N, hN⟩ := hl.exists_isFramedSurgery
  refine ⟨N, ?_, hN⟩
  obtain ⟨σ, ψ, g⟩ := hN
  have : T2Space N.carrier := N.t2Space
  have : CompactSpace N.carrier := N.compactSpace
  choose E hE _ _ hEw using exists_ellipse_windings h he
  choose F hF hFw using exists_leaf_windings h he
  let Θ : ι × Bool × Fin 3 → SphereThree → Circle := fun c =>
    if c.2.1 = true then F (c.1, c.2.2) else E (c.1, c.2.2)
  have hΘ : ∀ c, ContinuousOn (Θ c) (coreCircle (familyTubes e c))ᶜ := by
    rintro ⟨i, _ | _, j⟩
    exacts [hE (i, j), hF (i, j)]
  let θ : (ι × Bool × Fin 3) → C(↥(⋃ k, coreCircle (familyTubes e k))ᶜ, Circle) := fun c =>
    ⟨fun q => Θ c q.1, (hΘ c).comp_continuous continuous_subtype_val fun q hq =>
      q.2 (mem_iUnion.2 ⟨c, hq⟩)⟩
  have hper : ∀ i k, ∃ n, Winds (fun t => Θ k (familyTubes e i (Circle.exp t, 1))) n :=
      fun i k => by
    obtain ⟨n, L, h1, h2⟩ := exists_winding ⟨fun t => Θ k (familyTubes e i (Circle.exp t, 1)),
      (hΘ k).comp_continuous ((hl.tube i).isOpenEmbedding.continuous.comp (by fun_prop)) fun t hm =>
        g.tube_notMem_cores i one_ne_zero (mem_iUnion.2 ⟨k, hm⟩)⟩ (by simp)
    exact ⟨n, L, h1, h2⟩
  choose K hK using hper
  let A : Matrix (ι × Bool × Fin 3) (ι × Bool × Fin 3) ℤ := Matrix.of fun i k =>
    if i.2.1 = true ∧ k.2.1 = true then K i k else
      if i.1 = k.1 ∧ i.2.2 = k.2.2 ∧ i.2.1 ≠ k.2.1 then (if i.2.1 = true then -1 else 1) else 0
  let B : Matrix (ι × Bool × Fin 3) (ι × Bool × Fin 3) ℤ := Matrix.of fun i k =>
    if i.2.1 = false ∧ k.2.1 = false then K (i.1, true, i.2.2) (k.1, true, k.2.2) else
      if i.1 = k.1 ∧ i.2.2 = k.2.2 ∧ i.2.1 ≠ k.2.1 then (if i.2.1 = true then 1 else -1) else 0
  have hAB : A * B = 1 := by
    ext ⟨a, b, j⟩ ⟨a', b', j'⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, A, B, Matrix.of_apply,
      Matrix.one_apply]
    cases b <;> cases b' <;> by_cases ha : a = a' <;> by_cases hj : j = j' <;>
      simp [ha, hj, ite_and, Finset.sum_add_distrib, ite_mul, mul_ite, Finset.sum_ite_eq,
        Finset.sum_ite_eq']
  refine g.isIntegralHomologySphere_of_windings θ A (Matrix.isUnit_det_of_right_inverse hAB)
    fun i k => ?_
  show Winds (fun t => Θ k (familyTubes e i (Circle.exp t, 1))) (A i k)
  obtain ⟨a, b, j⟩ := i
  obtain ⟨a', b', j'⟩ := k
  cases b' <;> cases b
  all_goals simp only [A, Θ, Matrix.of_apply, Bool.false_eq_true, if_false, if_true, ne_eq]
  · convert hEw (a', j') (a, false, j) using 1; simp
  · convert hEw (a', j') (a, true, j) using 1; simp
  · convert hFw (a', j') a j using 1; simp
  · exact hK (a, true, j) (a', true, j')

end Canon.YGraphSurgery

end
