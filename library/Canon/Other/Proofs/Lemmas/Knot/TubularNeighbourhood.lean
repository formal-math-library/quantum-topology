import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Knot.Sphere.Tame
import Canon.Other.Proofs.Lemmas.Knot.SmoothKnotInSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Smooth knots and links have tubular neighbourhoods

A vector field nowhere parallel to the velocity of a smooth regular closed curve and its cross
product with the velocity frame the normal planes, and the inverse function theorem with
compactness makes a thin tube about finitely many disjoint curves an open embedding. Some constant
vector is such a field, hence smooth links in space and smooth knots in the sphere are tame.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Some constant vector is nowhere parallel to the velocity of a smooth curve. -/
lemma exists_forall_ne_smul_deriv {γ : ℝ → E} (h : ContDiff ℝ ∞ γ) :
    ∃ v : E, ∀ t c : ℝ, v ≠ c • deriv γ t := by
  have hd : ContDiff ℝ 1 fun p : ℝ × ℝ => p.2 • deriv γ p.1 :=
    contDiff_snd.smul (((contDiff_infty_iff_deriv.1 h).2.of_le (by simp)).comp contDiff_fst)
  obtain ⟨v, hv⟩ := (hd.dense_compl_range_of_finrank_lt_finrank (by simp)).nonempty
  exact ⟨v, fun t c e => hv ⟨(t, c), e.symm⟩⟩

/-- The cross product, as an operation on Euclidean vectors. -/
def normalVector (a b : E) : E :=
  WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

lemma frame_independent {T v : E} (hT : T ≠ 0) (hv : ∀ c : ℝ, v ≠ c • T) {a b c : ℝ}
    (h : a • T + b • v + c • normalVector T v = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e : ∀ i, a * T i + b * v i + c * normalVector T v i = 0 := fun i => by
    simpa using congrArg (fun x : E => x i) h
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp [normalVector, cross_apply] at e0 e1 e2
  have hc : c = 0 := by
    by_contra hc
    have hn : (T 1 * v 2 - T 2 * v 1) ^ 2 + (T 2 * v 0 - T 0 * v 2) ^ 2 +
        (T 0 * v 1 - T 1 * v 0) ^ 2 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left hc
      linear_combination (T 1 * v 2 - T 2 * v 1) * e0 + (T 2 * v 0 - T 0 * v 2) * e1 +
        (T 0 * v 1 - T 1 * v 0) * e2
    have h0 : T 1 * v 2 - T 2 * v 1 = 0 := by nlinarith
    have h1 : T 2 * v 0 - T 0 * v 2 = 0 := by nlinarith
    have h2 : T 0 * v 1 - T 1 * v 0 = 0 := by nlinarith
    obtain ⟨i, hi⟩ : ∃ i, T i ≠ 0 := by
      by_contra hn'
      exact hT (by ext i; simpa using not_not.1 (not_exists.1 hn' i))
    refine hv (v i / T i) ?_
    ext j
    fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> field_simp <;> linarith
  subst hc
  have hb : b = 0 := by
    by_contra hb
    refine hv (-a / b) ?_
    ext i
    have := e i
    simp at this ⊢
    field_simp
    linarith
  subst hb
  simp at h
  exact ⟨h.resolve_right hT, rfl, rfl⟩

/-- The framed coordinates about a curve `γ`: `(t, w) ↦ γ t + Re w v + Im w (γ' t × v)`. -/
def tubeCoordinates (γ v : ℝ → E) (p : ℝ × ℂ) : E :=
  γ p.1 + p.2.re • v p.1 + p.2.im • normalVector (deriv γ p.1) (v p.1)

lemma contDiff_normalVector {γ v : ℝ → E} (h : ContDiff ℝ ∞ γ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun t => normalVector (deriv γ t) (v t) := by
  have hd := contDiff_euclidean.1 (contDiff_infty_iff_deriv.1 h).2
  have hc := contDiff_euclidean.1 hv
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [normalVector, cross_apply]
  · exact ((hd 1).mul (hc 2)).sub ((hd 2).mul (hc 1))
  · exact ((hd 2).mul (hc 0)).sub ((hd 0).mul (hc 2))
  · exact ((hd 0).mul (hc 1)).sub ((hd 1).mul (hc 0))

lemma continuous_tubeCoordinates {γ v : ℝ → E} (h : ContDiff ℝ ∞ γ) (hv : ContDiff ℝ ∞ v) :
    Continuous (tubeCoordinates γ v) :=
  ((h.continuous.comp continuous_fst).add
    ((Complex.continuous_re.comp continuous_snd).smul (hv.continuous.comp continuous_fst))).add
    ((Complex.continuous_im.comp continuous_snd).smul
      ((contDiff_normalVector h hv).continuous.comp continuous_fst))

/-- The strict derivative of the framed coordinates at a point of the curve. -/
lemma hasStrictFDerivAt_tubeCoordinates {γ v : ℝ → E} (h : ContDiff ℝ ∞ γ)
    (hv : ContDiff ℝ ∞ v) (t : ℝ) :
    HasStrictFDerivAt (tubeCoordinates γ v)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv γ t) +
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (v t) +
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
          (normalVector (deriv γ t) (v t))) (t, 0) := by
  let R : ℝ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let I : ℝ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have h1 : HasStrictFDerivAt (fun p : ℝ × ℂ => γ p.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv γ t)) (t, 0) := by
    refine ((h.contDiffAt (x := t)).hasStrictDerivAt (by simp)).hasStrictFDerivAt.comp
      ((t, 0) : ℝ × ℂ) (hasStrictFDerivAt_fst (𝕜 := ℝ)) |>.congr_fderiv ?_
    ext p <;> simp [ContinuousLinearMap.toSpanSingleton_apply]
  have h2 : HasStrictFDerivAt (fun p : ℝ × ℂ => p.2.re • v p.1)
      (R.smulRight (v t)) (t, 0) := by
    refine (R.hasStrictFDerivAt.smul
      (((hv.contDiffAt (x := t)).hasStrictDerivAt
        (by simp)).hasStrictFDerivAt.comp ((t, 0) : ℝ × ℂ)
        (hasStrictFDerivAt_fst (𝕜 := ℝ)))).congr_fderiv ?_
    simp [R]
  have h3 : HasStrictFDerivAt (fun p : ℝ × ℂ => p.2.im • normalVector (deriv γ p.1) (v p.1))
      (I.smulRight (normalVector (deriv γ t) (v t))) (t, 0) := by
    refine (I.hasStrictFDerivAt.smul
      ((((contDiff_normalVector h hv).contDiffAt (x := t)).hasStrictDerivAt
        (by simp)).hasStrictFDerivAt.comp ((t, 0) : ℝ × ℂ)
        (hasStrictFDerivAt_fst (𝕜 := ℝ)))).congr_fderiv ?_
    simp [I]
  exact (h1.add h2).add h3

/-- At a point of the curve the framed coordinates have an invertible strict derivative. -/
lemma exists_hasStrictFDerivAt_tubeCoordinates {γ v : ℝ → E} (h : ContDiff ℝ ∞ γ)
    (hvs : ContDiff ℝ ∞ v) (t : ℝ) (hT : deriv γ t ≠ 0) (hv : ∀ c : ℝ, v t ≠ c • deriv γ t) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] E,
      HasStrictFDerivAt (tubeCoordinates γ v) (e : ℝ × ℂ →L[ℝ] E) (t, 0) := by
  let L : ℝ × ℂ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv γ t) +
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (v t) +
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
      (normalVector (deriv γ t) (v t))
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).2 fun p hp => by
    obtain ⟨h1, h2, h3⟩ := frame_independent hT hv
      (a := p.1) (b := p.2.re) (c := p.2.im) (by simpa [L] using hp)
    exact Prod.ext h1 (Complex.ext h2 h3)
  refine ⟨(L.toLinearMap.linearEquivOfInjective hi
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv, ?_⟩
  exact (hasStrictFDerivAt_tubeCoordinates h hvs t).congr_fderiv (by ext p <;> simp [L])

lemma contDiff_tubeCoordinates {γ v : ℝ → E} (h : ContDiff ℝ ∞ γ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (tubeCoordinates γ v) :=
  ((h.comp contDiff_fst).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul (hv.comp contDiff_fst))).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul
      ((contDiff_normalVector h hv).comp contDiff_fst))

/-- A smooth link has disjoint tubes framed by given periodic vector fields that are nowhere
parallel to the velocities, of any sufficiently small radius. -/
theorem Link.exists_tubeMaps_along (L : Link) {v : Fin L.numComponents → ℝ → E}
    (hvs : ∀ i, ContDiff ℝ ∞ (v i)) (hvp : ∀ i, Function.Periodic (v i) 1)
    (hv : ∀ i, ∀ t c : ℝ, v i t ≠ c • deriv (L.curve i) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (f : Fin L.numComponents → Circle × ℂ → E), 0 < δ ∧ δ ≤ ε ∧
      IsOpenEmbedding (fun p : Fin L.numComponents × Circle × ℂ => f p.1 p.2) ∧
      (∀ i, ∀ a : ℝ × ℂ, f i (Circle.exp (2 * π * a.1), a.2) =
        tubeCoordinates (L.curve i) (v i) (a.1, OpenPartialHomeomorph.univBall (0 : ℂ) δ a.2)) ∧
      (∀ i, range (fun z => f i (z, 0)) = range (L.curve i)) ∧
      ∀ i, ∃ g : ℝ × ℂ → E, ContDiff ℝ ∞ g ∧
        (∀ a : ℝ × ℂ, f i (Circle.exp (2 * π * a.1), a.2) = g a) ∧
        ∀ a, Function.Bijective (fderiv ℝ g a) := by
  let G : Fin L.numComponents → ℝ × ℂ → E := fun i => tubeCoordinates (L.curve i) (v i)
  let F : Fin L.numComponents × Circle × ℂ → E := fun p =>
    G p.1 ((p.2.1 : ℂ).arg / (2 * π), p.2.2)
  let q : Fin L.numComponents → ℝ × ℂ → Fin L.numComponents × Circle × ℂ := fun i a =>
    (i, Circle.exp (2 * π * a.1), a.2)
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have hper : ∀ i (x : ℝ) (k : ℤ) w, G i (x + k, w) = G i (x, w) := fun i x k w => by
    have h1 : L.curve i (x + k) = L.curve i x := by
      simpa using (L.periodic i).int_mul k x
    have h2 : deriv (L.curve i) (x + k) = deriv (L.curve i) x := by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f x)
        (funext fun y => by simpa using (L.periodic i).int_mul k y)
    have h3 : v i (x + k) = v i x := by
      simpa using (hvp i).int_mul k x
    simp [G, tubeCoordinates, h1, h2, h3]
  have hFq : ∀ i a, F (q i a) = G i a := by
    rintro i ⟨x, w⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * x)))
    show G i (((Circle.exp (2 * π * x) : Circle) : ℂ).arg / (2 * π), w) = G i (x, w)
    rw [hm, show (2 * π * x + m * (2 * π)) / (2 * π) = x + m by field_simp]
    exact hper i x m w
  have hq0 : IsOpenQuotientMap fun a : ℝ × ℂ => (Circle.exp (2 * π * a.1), a.2) :=
    { surjective := fun p => ⟨((p.1 : ℂ).arg / (2 * π), p.2), by
        simp [mul_div_cancel₀ _ hπ, Circle.exp_arg]⟩
      continuous := by fun_prop
      isOpenMap := (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
        (Homeomorph.mulLeft₀ _ hπ).isOpenMap).prodMap IsOpenMap.id }
  have hqo : ∀ i, IsOpenMap (q i) := fun i s hs => by
    convert (isOpen_discrete ({i} : Set (Fin L.numComponents))).prod (hq0.isOpenMap _ hs) using 1
    ext ⟨j, p⟩
    simp [q, Prod.ext_iff, eq_comm, and_left_comm]
  have hG : ∀ i, Continuous (G i) := fun i => continuous_tubeCoordinates (L.smooth i) (hvs i)
  have hFc : Continuous F := continuous_prod_of_discrete_left.2 fun i => by
    rw [hq0.isQuotientMap.continuous_iff]
    show Continuous fun a => F (q i a)
    simp only [hFq]
    exact hG i
  let C : Set (Fin L.numComponents × Circle × ℂ) := univ ×ˢ univ ×ˢ {0}
  have hC : IsCompact C := isCompact_univ.prod (isCompact_univ.prod isCompact_singleton)
  have hlift : ∀ p ∈ C, ∃ t : ℝ, p = q p.1 (t, 0) := by
    rintro ⟨i, z, w⟩ ⟨-, -, hw⟩
    exact ⟨(z : ℂ).arg / (2 * π), by simp_all [q, mul_div_cancel₀ _ hπ, Circle.exp_arg]⟩
  have hinj : InjOn F C := by
    intro p hp p' hp' e
    obtain ⟨t, ht⟩ := hlift p hp
    obtain ⟨s, hs⟩ := hlift p' hp'
    rw [ht, hs, hFq, hFq] at e
    simp [G, tubeCoordinates] at e
    obtain ⟨hij, k, hk⟩ := L.eq_imp _ _ _ _ e
    rw [ht, hs, ← hij, hk]
    refine Prod.ext rfl (Prod.ext (Circle.exp_eq_exp.2 ⟨-k, ?_⟩) rfl)
    push_cast; ring
  have hloc : ∀ p ∈ C, ∃ u ∈ 𝓝 p, InjOn F u ∧ ∀ x ∈ u, 𝓝 (F x) ≤ map F (𝓝 x) := by
    intro p hp
    obtain ⟨t, ht⟩ := hlift p hp
    obtain ⟨e, he⟩ := exists_hasStrictFDerivAt_tubeCoordinates (L.smooth p.1) (hvs p.1) t
      (L.deriv_ne_zero _ t) (hv p.1 t)
    set P := he.toOpenPartialHomeomorph (tubeCoordinates (L.curve p.1) (v p.1))
    have hP : (t, (0 : ℂ)) ∈ P.source := he.mem_toOpenPartialHomeomorph_source
    refine ⟨q p.1 '' P.source, (hqo p.1 _ P.open_source).mem_nhds ⟨_, hP, ht.symm⟩, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [hFq, hFq] at hab
      rw [P.injOn ha hb hab]
    · rintro _ ⟨a, ha, rfl⟩
      rw [hFq, show G p.1 a = P a from rfl, ← P.map_nhds_eq ha,
        show (P : ℝ × ℂ → E) = F ∘ q p.1 from funext fun b => (hFq _ b).symm, ← map_map]
      exact map_mono ((continuous_const.prodMk
        ((Circle.exp.continuous.comp (by fun_prop)).prodMk continuous_snd)).tendsto a)
  obtain ⟨U₁, hU₁, hinjU⟩ := hinj.exists_mem_nhdsSet hC (fun p _ => hFc.continuousAt)
    fun p hp => (hloc p hp).imp fun u hu => ⟨hu.1, hu.2.1⟩
  have hU₂ : {x | 𝓝 (F x) ≤ map F (𝓝 x)} ∈ 𝓝ˢ C := mem_nhdsSet_iff_forall.2 fun p hp => by
    obtain ⟨u, hu, -, hu'⟩ := hloc p hp
    exact mem_of_superset hu hu'
  let good : Fin L.numComponents → Set (ℝ × ℂ) := fun i =>
    fderiv ℝ (G i) ⁻¹' range ContinuousLinearEquiv.toContinuousLinearMap
  have hgood : ∀ i, IsOpen (good i) := fun i => ContinuousLinearEquiv.isOpen.preimage
    ((contDiff_tubeCoordinates (L.smooth i) (hvs i)).continuous_fderiv (by simp))
  -- the differential is invertible near the core, at every lift
  have hU₃ : {x : Fin L.numComponents × Circle × ℂ | ∀ t : ℝ,
      Circle.exp (2 * π * t) = x.2.1 → (t, x.2.2) ∈ good x.1} ∈ 𝓝ˢ C := by
    refine mem_nhdsSet_iff_forall.2 fun p hp => ?_
    obtain ⟨t, ht⟩ := hlift p hp
    obtain ⟨e, he⟩ := exists_hasStrictFDerivAt_tubeCoordinates (L.smooth p.1) (hvs p.1) t
      (L.deriv_ne_zero _ t) (hv p.1 t)
    refine mem_of_superset ((hqo p.1 _ (hgood p.1)).mem_nhds
      ⟨(t, 0), ⟨e, he.hasFDerivAt.fderiv.symm⟩, ht.symm⟩) ?_
    rintro _ ⟨a, ha, rfl⟩ s hs
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hs : Circle.exp (2 * π * s) = Circle.exp (2 * π * a.1))
    have hsa : (s, a.2) = a + ((k : ℝ), (0 : ℂ)) := Prod.ext
      (by show s = a.1 + k; exact mul_left_cancel₀ hπ (by linear_combination hk)) (by simp)
    show (s, a.2) ∈ good p.1
    simp only [good, mem_preimage]
    rw [hsa, ← fderiv_comp_add_right, show (fun z => G p.1 (z + ((k : ℝ), (0 : ℂ)))) = G p.1 from
      funext fun z => by rw [Prod.add_def, add_zero]; exact hper p.1 z.1 k z.2]
    exact ha
  obtain ⟨O, hO, hCO, hOs⟩ := mem_nhdsSet_iff_exists.1 (inter_mem (inter_mem hU₁ hU₂) hU₃)
  obtain ⟨u, u', -, hu', hu, h0, huu⟩ := generalized_tube_lemma
    (isCompact_univ (X := Fin L.numComponents × Circle)) (isCompact_singleton (x := (0 : ℂ)))
    (hO.preimage (Homeomorph.prodAssoc (Fin L.numComponents) Circle ℂ).continuous)
    fun x hx => hCO ⟨trivial, trivial, hx.2⟩
  obtain ⟨δ₀, hδ₀, hδu₀⟩ := Metric.isOpen_iff.1 hu' 0 (h0 rfl)
  obtain ⟨δ, hδ, hδε, hδu⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ Metric.ball (0 : ℂ) δ ⊆ u' :=
    ⟨min δ₀ ε, lt_min hδ₀ hε, min_le_right _ _,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hδu₀⟩
  set b := OpenPartialHomeomorph.univBall (0 : ℂ) δ with hb
  have hbo : IsOpenEmbedding b := b.isOpenEmbedding (by simp [hb])
  have hbm : ∀ i z w, ((i, z, b w) : Fin L.numComponents × Circle × ℂ) ∈ O := fun i z w => by
    have hmem := b.map_source (x := w) (by simp [hb])
    rw [hb, OpenPartialHomeomorph.univBall_target _ hδ] at hmem
    exact huu (show ((i, z), b w) ∈ u ×ˢ u' from ⟨hu trivial, hδu hmem⟩)
  have hf : IsOpenEmbedding (F ∘ Prod.map id (Prod.map id b)) := by
    refine .of_continuous_injective_isOpenMap
      (hFc.comp (continuous_id.prodMap (continuous_id.prodMap hbo.continuous))) ?_ ?_
    · rintro ⟨i, z, w⟩ ⟨j, z', w'⟩ e
      have := hinjU (hOs (hbm i z w)).1.1 (hOs (hbm j z' w')).1.1 e
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2.1, hbo.injective this.2.2]
    · refine isOpenMap_iff_nhds_le.2 fun ⟨i, z, w⟩ => ?_
      rw [← map_map]
      exact (hOs (hbm i z w)).1.2.trans (map_mono
        ((IsOpenMap.id.prodMap (IsOpenMap.id.prodMap hbo.isOpenMap)).nhds_le _))
  refine ⟨δ, fun i p => F (i, p.1, b p.2), hδ, hδε, hf, fun i a => hFq i (a.1, b a.2),
    fun i => ?_, fun i =>
    ⟨G i ∘ Prod.map id b, (contDiff_tubeCoordinates (L.smooth i) (hvs i)).comp
      (contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)),
      fun a => hFq i (a.1, b a.2), fun a => ?_⟩⟩
  · have hb0 : b (0 : ℂ) = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
    ext x
    simp only [mem_range, hb0]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(z : ℂ).arg / (2 * π), ?_⟩
      simp [F, G, tubeCoordinates]
    · rintro ⟨t, rfl⟩
      refine ⟨Circle.exp (2 * π * t), ?_⟩
      rw [show (i, Circle.exp (2 * π * t), (0 : ℂ)) = q i (t, 0) from rfl, hFq]
      simp [G, tubeCoordinates]
  · obtain ⟨e, he⟩ := (hOs (hbm i (Circle.exp (2 * π * a.1)) a.2)).2 a.1 rfl
    have hbd : DifferentiableAt ℝ b a.2 :=
      (OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero a.2
    have hm : b a.2 ∈ Metric.ball (0 : ℂ) δ := by
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hδ]
      exact b.map_source (by simp [hb])
    have hsd : DifferentiableAt ℝ b.symm (b a.2) :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
        (Metric.isOpen_ball.mem_nhds hm)).differentiableAt one_ne_zero
    have hinjb : Function.Injective (fderiv ℝ b a.2) := by
      have h := fderiv_comp a.2 hsd hbd
      rw [show (b.symm : ℂ → ℂ) ∘ b = id from funext fun w => b.left_inv (by simp [hb]),
        fderiv_id] at h
      intro x y hxy
      have hx := congrArg (fun T => T x) h
      have hy := congrArg (fun T => T y) h
      exact hx.trans ((congrArg _ hxy).trans hy.symm)
    have hd : HasFDerivAt (fun z : ℝ × ℂ => (z.1, b z.2))
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ b a.2)) a :=
      (hasFDerivAt_id a.1).prodMap a hbd.hasFDerivAt
    have hG' : HasFDerivAt (G i) (e : ℝ × ℂ →L[ℝ] E) (a.1, b a.2) := by
      rw [show ((e : ℝ × ℂ →L[ℝ] E)) = fderiv ℝ (G i) (a.1, b a.2) from he]
      exact ((contDiff_tubeCoordinates (L.smooth i) (hvs i)).differentiable (by simp) _).hasFDerivAt
    rw [show G i ∘ Prod.map id b = G i ∘ fun z : ℝ × ℂ => (z.1, b z.2) from rfl,
      (HasFDerivAt.comp (f := fun z : ℝ × ℂ => (z.1, b z.2)) a hG' hd).fderiv]
    exact e.bijective.comp ⟨Prod.map_injective.2 ⟨fun _ _ h => h, hinjb⟩,
      Prod.map_surjective.2 ⟨fun x => ⟨x, rfl⟩,
        LinearMap.surjective_of_injective (f := (fderiv ℝ b a.2).toLinearMap) hinjb⟩⟩

/-- A smooth link in space has disjoint tubes about its components that are smooth with invertible
differential when read on `ℝ × ℂ`. -/
theorem Link.exists_tubeMaps (L : Link) :
    ∃ f : Fin L.numComponents → Circle × ℂ → E,
      IsOpenEmbedding (fun p : Fin L.numComponents × Circle × ℂ => f p.1 p.2) ∧
      (∀ i, range (fun z => f i (z, 0)) = range (L.curve i)) ∧
      ∀ i, ∃ g : ℝ × ℂ → E, ContDiff ℝ ∞ g ∧
        (∀ a : ℝ × ℂ, f i (Circle.exp (2 * π * a.1), a.2) = g a) ∧
        ∀ a, Function.Bijective (fderiv ℝ g a) := by
  choose v hv using fun i => exists_forall_ne_smul_deriv (L.smooth i)
  obtain ⟨-, f, -, -, hf, -, hc, hg⟩ :=
    L.exists_tubeMaps_along (v := fun i _ => v i) (fun _ => contDiff_const) (fun _ _ => rfl) hv
      one_pos
  exact ⟨f, hf, hc, hg⟩

/-- A smooth link in space has disjoint tubes about its components. -/
theorem Link.exists_isTubeFamily (L : Link) :
    ∃ τ : Fin L.numComponents → SolidTorus → E,
      IsTubeFamily τ ∧ ∀ i, tubeCore (τ i) = range (L.curve i) := by
  obtain ⟨f, hf, hc, -⟩ := L.exists_tubeMaps
  refine ⟨fun i p => f i (p.1, p.2), ⟨fun i => ?_, fun i j hij => ?_⟩, fun i => hc i⟩
  · refine ⟨f i, hf.comp (f := fun p => (i, p)) ?_, fun _ => rfl⟩
    refine .of_continuous_injective_isOpenMap (by fun_prop)
      (fun _ _ e => (Prod.ext_iff.1 e).2) fun s hs => ?_
    convert (isOpen_discrete ({i} : Set (Fin L.numComponents))).prod hs using 1
    ext ⟨j, z, w⟩
    simp [eq_comm, and_comm]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', e⟩
    exact hij (congrArg Prod.fst (hf.injective (a₁ := (i, p.1, (p.2 : ℂ)))
      (a₂ := (j, p'.1, (p'.2 : ℂ))) e.symm))

theorem Link.isTameLink_sphereImage (L : Link) : IsTameLink L.sphereImage := by
  obtain ⟨τ, hτ, hc⟩ := L.exists_isTubeFamily
  refine ⟨_, fun i => toSphereThree ∘ τ i, ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
  · obtain ⟨f, hf, he⟩ := hτ.isTube i
    exact ⟨toSphereThree ∘ f, isOpenEmbedding_toSphereThree.comp hf,
      fun p => congrArg toSphereThree (he p)⟩
  · simp only [Set.range_comp]
    exact (disjoint_image_iff toSphereThree_injective).2 (hτ.disjoint hij)
  · simp only [tubeCore, Function.comp_assoc, Set.range_comp toSphereThree]
    rw [← image_iUnion, Link.sphereImage, Link.image]
    exact congrArg _ (iUnion_congr hc)

theorem Link.isTameKnot_component (L : Link) (i : Fin L.numComponents) :
    IsTameKnot (toSphereThree '' range (L.curve i)) := by
  obtain ⟨τ, hτ, hc⟩ := L.exists_isTubeFamily
  exact IsTameKnot.image ⟨τ i, hτ.isTube i, hc i⟩ isOpenEmbedding_toSphereThree

theorem Link.IsKnot.isTameKnot_sphereImage {L : Link} (hL : L.IsKnot) :
    IsTameKnot L.sphereImage := by
  have : Subsingleton (Fin L.numComponents) := by rw [hL]; infer_instance
  have i : Fin L.numComponents := ⟨0, by rw [hL]; exact one_pos⟩
  rw [Link.sphereImage, Link.image, (Set.iUnion_congr fun j => by
    rw [Subsingleton.elim j i] :
      ⋃ j, range (L.curve j) = ⋃ _ : Fin L.numComponents, range (L.curve i))]
  have : Nonempty (Fin L.numComponents) := ⟨i⟩
  rw [iUnion_const]
  exact L.isTameKnot_component i

open SphereThree

/-- A rotation of the sphere carries a smooth knot to the image of a knot in space. -/
theorem IsSmoothKnot.exists_link_image {K : Set SphereThree} (hK : IsSmoothKnot K) :
    ∃ (h : SphereThree ≃ₜ SphereThree) (L : Link), L.IsKnot ∧ L.sphereImage = h '' K := by
  obtain ⟨⟨L, hL⟩, h, -, hh⟩ := hK.exists_knot_areAmbientIsotopic
  exact ⟨h, L, hL, hh.symm⟩

/-- A smooth knot of the sphere is tame. -/
theorem IsSmoothKnot.isTameKnot {K : Set SphereThree} (hK : IsSmoothKnot K) : IsTameKnot K := by
  obtain ⟨h, L, hL, hLK⟩ := hK.exists_link_image
  have := (hL.isTameKnot_sphereImage).image h.symm.isOpenEmbedding
  rwa [hLK, ← image_comp, h.symm_comp_self, image_id] at this

end Canon

end
