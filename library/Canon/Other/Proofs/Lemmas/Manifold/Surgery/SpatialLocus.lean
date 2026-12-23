import Canon.Other.Proofs.Lemmas.Analysis.RegularValue
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StrandSlide
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Basic
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfTangentField
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# The locus of dependence of two fields of space

Two continuous fields of space, the first without zeros, that are independent off a compact set are
changed inside a compact set so that the points of dependence form an oriented link, on which the
second field vanishes with positive index for the planes across the first.

## Main results

* `Canon.exists_link_eq_zeroSet`: a regular zero set of a section of the planes orthogonal to a
  field is a link, oriented by the field.
* `Canon.exists_transverseLocus`: the change of the two fields.
-/

noncomputable section

open Set Filter Function Module
open scoped Topology ContDiff Manifold RealInnerProductSpace

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vector `V` with `tripleProduct a (T h) (T k) = tripleProduct V h k` for all `h` and `k`. -/
def tripleKernelVector (a : E3) (T : E3 →L[ℝ] E3) : E3 :=
  !₂[tripleProduct a (T (EuclideanSpace.single 1 1)) (T (EuclideanSpace.single 2 1)),
    tripleProduct a (T (EuclideanSpace.single 2 1)) (T (EuclideanSpace.single 0 1)),
    tripleProduct a (T (EuclideanSpace.single 0 1)) (T (EuclideanSpace.single 1 1))]

/-- The defining property of the kernel vector. -/
theorem tripleProduct_map_eq_tripleKernelVector (a : E3) (T : E3 →L[ℝ] E3) (h k : E3) :
    tripleProduct a (T h) (T k) = tripleProduct (tripleKernelVector a T) h k := by
  have e : ∀ v : E3, v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := fun v => by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [e h, e k]
  simp only [map_add, map_smul, tripleKernelVector, tripleProduct, Matrix.det_fin_three]
  simp
  ring

/-- The kernel vector depends smoothly on the field and the map. -/
theorem contDiffOn_tripleKernelVector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X}
    {a : X → E3} {T : X → E3 →L[ℝ] E3} (ha : ContDiffOn ℝ ∞ a s) (hT : ContDiffOn ℝ ∞ T s) :
    ContDiffOn ℝ ∞ (fun x => tripleKernelVector (a x) (T x)) s := by
  have hi : ∀ {f : X → E3}, ContDiffOn ℝ ∞ f s → ∀ i, ContDiffOn ℝ ∞ (fun x => f x i) s :=
    fun hf i => (contDiffOn_piLp 2).1 hf i
  have ht : ∀ {f g : X → E3}, ContDiffOn ℝ ∞ f s → ContDiffOn ℝ ∞ g s →
      ContDiffOn ℝ ∞ (fun x => tripleProduct (a x) (f x) (g x)) s := fun hf hg => by
    simp only [tripleProduct, Matrix.det_fin_three]
    have := hi ha 0; have := hi ha 1; have := hi ha 2
    have := hi hf 0; have := hi hf 1; have := hi hf 2
    have := hi hg 0; have := hi hg 1; have := hi hg 2
    simp
    fun_prop
  have hc : ∀ v : E3, ContDiffOn ℝ ∞ (fun x => T x v) s := fun v => hT.clm_apply contDiffOn_const
  refine (contDiffOn_piLp 2).2 fun i => ?_
  fin_cases i <;> exact ht (hc _) (hc _)

variable {a : E3} {T : E3 →L[ℝ] E3}

/-- When the image of `T` is orthogonal to `a` and spans the plane, the kernel vector is in the
kernel, is not zero, and only its multiples are in the kernel. -/
theorem tripleKernelVector_facts (horth : ∀ h, ⟪T h, a⟫ = 0)
    (hrank : ∃ h k, tripleProduct a (T h) (T k) ≠ 0) :
    T (tripleKernelVector a T) = 0 ∧ tripleKernelVector a T ≠ 0 ∧
      ∀ v, T v = 0 → ⟪tripleKernelVector a T, v⟫ = 0 → v = 0 := by
  obtain ⟨h, k, hhk⟩ := hrank
  set V := tripleKernelVector a T
  have hV : V ≠ 0 := fun e => hhk (by
    rw [tripleProduct_map_eq_tripleKernelVector]
    show tripleProduct V h k = 0
    rw [e]; simp [tripleProduct, Matrix.det_fin_three])
  refine ⟨?_, hV, fun v hv hVv => ?_⟩
  · have key : ∀ w, tripleProduct a (T V) (T w) = 0 ∧ tripleProduct a (T w) (T V) = 0 := fun w => by
      constructor <;>
      · rw [tripleProduct_map_eq_tripleKernelVector]
        simp [V, tripleProduct, Matrix.det_fin_three]
        ring
    let b := basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_of_tripleProduct_ne_zero hhk) (by simp)
    have hw := b.sum_repr (T V)
    simp only [Fin.sum_univ_three, b, coe_basisOfLinearIndependentOfCardEqFinrank] at hw
    set x := b.repr (T V) 0
    set y := b.repr (T V) 1
    set z := b.repr (T V) 2
    have hw' : T V = x • a + y • T h + z • T k := by simpa [x, y, z, b] using hw.symm
    have hy : y = 0 := by
      have h1 := (key k).1
      rw [hw'] at h1
      have : tripleProduct a (x • a + y • T h + z • T k) (T k) =
          y * tripleProduct a (T h) (T k) := by
        simp [tripleProduct, Matrix.det_fin_three]; ring
      rw [this] at h1
      exact (mul_eq_zero.1 h1).resolve_right hhk
    have hz : z = 0 := by
      have h1 := (key h).2
      rw [hw'] at h1
      have : tripleProduct a (T h) (x • a + y • T h + z • T k) =
          z * tripleProduct a (T h) (T k) := by
        simp [tripleProduct, Matrix.det_fin_three]; ring
      rw [this] at h1
      exact (mul_eq_zero.1 h1).resolve_right hhk
    have ha : a ≠ 0 := fun e => hhk (by simp [e, tripleProduct, Matrix.det_fin_three])
    have h0 := horth V
    rw [hw', hy, hz] at h0
    simp [real_inner_smul_left, ha] at h0
    simp [hw', hy, hz, h0]
  · have hz : ∀ w, tripleProduct V v w = 0 := fun w => by
      show tripleProduct (tripleKernelVector a T) v w = 0
      rw [← tripleProduct_map_eq_tripleKernelVector, hv]
      simp [tripleProduct, Matrix.det_fin_three]
    have e0 := hz (EuclideanSpace.single 0 1)
    have e1 := hz (EuclideanSpace.single 1 1)
    have e2 := hz (EuclideanSpace.single 2 1)
    simp [tripleProduct, Matrix.det_fin_three] at e0 e1 e2
    have hi : V 0 * v 0 + V 1 * v 1 + V 2 * v 2 = 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_three, mul_comm] using hVv
    have hsq : ‖V‖ ^ 2 * ‖v‖ ^ 2 = 0 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      linear_combination (V 0 * v 0 + V 1 * v 1 + V 2 * v 2) * hi +
        (V 1 * v 2 - V 2 * v 1) * e0 + (V 2 * v 0 - V 0 * v 2) * e1 +
        (V 0 * v 1 - V 1 * v 0) * e2
    simpa [hV] using hsq

variable {W : Set E3}

/-- A regular zero set of a smooth section of the planes orthogonal to a smooth field without
zeros is a link, running so that the index of the section along it is positive. -/
theorem exists_link_eq_zeroSet (hW : IsOpen W) {a R : E3 → E3} (ha : ContDiffOn ℝ ∞ a W)
    (hR : ContDiffOn ℝ ∞ R W) (horth : ∀ x ∈ W, ⟪R x, a x⟫ = 0)
    {S : Set E3} (hS : IsCompact S) (hSW : S ⊆ W) (hzero : ∀ x ∈ W, x ∈ S ↔ R x = 0)
    (hrank : ∀ x ∈ S, ∃ h k, tripleProduct (a x) (fderiv ℝ R x h) (fderiv ℝ R x k) ≠ 0) :
    ∃ C : Link, C.image = S ∧ ∀ j t h k, 0 < tripleProduct (deriv (C.curve j) t) h k →
      0 < tripleProduct (a (C.curve j t)) (fderiv ℝ R (C.curve j t) h)
        (fderiv ℝ R (C.curve j t) k) := by
  have hT : ∀ x ∈ W, HasFDerivAt R (fderiv ℝ R x) x := fun x hx =>
    ((hR.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hTorth : ∀ x ∈ S, ∀ h, ⟪fderiv ℝ R x h, a x⟫ = 0 := fun x hx h => by
    have hd := (hT x (hSW hx)).inner ℝ
      ((ha.contDiffAt (hW.mem_nhds (hSW hx))).differentiableAt (by simp)).hasFDerivAt
    have h0 : HasFDerivAt (fun y => ⟪R y, a y⟫) (0 : E3 →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (eventually_of_mem (hW.mem_nhds (hSW hx)) horth)
    have := DFunLike.congr_fun (hd.unique h0) h
    simpa [(hzero x (hSW hx)).1 hx] using this
  have hfacts := fun x hx => tripleKernelVector_facts (hTorth x hx) (hrank x hx)
  let V₀ : E3 → E3 := fun x => tripleKernelVector (a x) (fderiv ℝ R x)
  have hV₀ : ContDiffOn ℝ ∞ V₀ W :=
    contDiffOn_tripleKernelVector ha (hR.fderiv_of_isOpen hW (by simp))
  -- cut the field off outside the domain
  obtain ⟨S', hS', hSS', hS'W⟩ := exists_compact_between hS hW hSW
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E3)
    (n := (⊤ : ℕ∞)) hS.isClosed hSS'
  have hχS : ∀ x ∈ S, χ x = 1 := fun x hx => hχ1.self_of_nhdsSet x hx
  have hV : ContDiff ℝ ∞ fun x => χ x • V₀ x := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ W
    · exact χ.contMDiff.contDiff.contDiffAt.smul (hV₀.contDiffAt (hW.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq ?_
      filter_upwards [hS'.isClosed.isOpen_compl.mem_nhds fun h => hx (hS'W h)] with y hy
      simp [hχ0 y hy]
  have hVc : HasCompactSupport fun x => χ x • V₀ x :=
    HasCompactSupport.intro hS' fun x hx => by simp [hχ0 x hx]
  have hchart : ∀ x ∈ S, ∃ ψ : OpenPartialHomeomorph E3 (ℝ × (ℝ × ℝ)),
      x ∈ ψ.source ∧ IsTangentChart (fun x => χ x • V₀ x) S ψ := by
    intro x hx
    obtain ⟨h₀, k₀, hhk⟩ := hrank x hx
    set p := fderiv ℝ R x h₀
    set q := fderiv ℝ R x k₀
    have hind := linearIndependent_of_tripleProduct_ne_zero hhk
    set N := {y ∈ W | tripleProduct (a y) p q ≠ 0}
    have hN : IsOpen N := by
      have hc : ContinuousOn (fun y => tripleProduct (a y) p q) W := by
        have : Continuous fun v : E3 => tripleProduct v p q := by
          simp only [tripleProduct, Matrix.det_fin_three]; simp; fun_prop
        exact this.comp_continuousOn ha.continuousOn
      exact hc.isOpen_inter_preimage hW isOpen_compl_singleton
    have hxN : x ∈ N := ⟨hSW hx, hhk⟩
    let g : E3 → ℝ × (ℝ × ℝ) := fun y => (⟪V₀ x, y⟫, (⟪p, R y⟫, ⟪q, R y⟫))
    let D : E3 → E3 →L[ℝ] ℝ × (ℝ × ℝ) := fun y => (innerSL ℝ (V₀ x)).prod
      (((innerSL ℝ p).comp (fderiv ℝ R y)).prod ((innerSL ℝ q).comp (fderiv ℝ R y)))
    have hgd : ∀ y ∈ N, HasFDerivAt g (D y) y := fun y hy =>
      (innerSL ℝ (V₀ x)).hasFDerivAt.prodMk
        (((innerSL ℝ p).hasFDerivAt.comp y (hT y hy.1)).prodMk
          ((innerSL ℝ q).hasFDerivAt.comp y (hT y hy.1)))
    have hg : ContDiffOn ℝ ∞ g N :=
      (contDiff_const.inner ℝ contDiff_id).contDiffOn.prodMk
        ((contDiffOn_const.inner ℝ (hR.mono fun y hy => hy.1)).prodMk
          (contDiffOn_const.inner ℝ (hR.mono fun y hy => hy.1)))
    -- the vectors orthogonal to `a y`, `p` and `q` vanish
    have hdet : ∀ y ∈ N, ∀ w, ⟪a y, w⟫ = 0 → ⟪p, w⟫ = 0 → ⟪q, w⟫ = 0 → w = 0 := by
      intro y hy w h1 h2 h3
      let b := basisOfLinearIndependentOfCardEqFinrank
        (linearIndependent_of_tripleProduct_ne_zero hy.2) (by simp)
      have hall : ∀ i, ⟪b i, w⟫ = 0 := fun i => by
        fin_cases i <;> simp [b, h1, h2, h3]
      have hw : ⟪∑ i, b.repr w i • b i, w⟫ = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_left, hall, mul_zero]
      rw [b.sum_repr] at hw
      exact inner_self_eq_zero.1 hw
    have hinj : Injective (fderiv ℝ g x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [(hgd x hxN).fderiv] at hv
      refine (hfacts x hx).2.2 v (hdet x hxN _ ?_ (congrArg (fun w => w.2.1) hv)
        (congrArg (fun w => w.2.2) hv)) (congrArg Prod.fst hv)
      rw [real_inner_comm]
      exact hTorth x hx v
    obtain ⟨ψ, hxψ, hψN, heq, h1, h2⟩ := exists_smoothChart hN hg hxN ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ g x).toLinearMap) (by simp)).1 hinj⟩
    refine ⟨ψ, hxψ, h1, h2, fun y hy => ?_, fun y hy hyS => ?_⟩
    · rw [heq hy, hzero y (hψN hy).1]
      refine ⟨fun e => by simp [g, e], fun e => hdet y (hψN hy) _ ?_ (congrArg Prod.fst e)
        (congrArg Prod.snd e)⟩
      rw [real_inner_comm]
      exact horth y (hψN hy).1
    · have hd : fderiv ℝ ψ y = fderiv ℝ g y :=
        (show ψ =ᶠ[𝓝 y] g from
          eventually_of_mem (ψ.open_source.mem_nhds hy) fun z hz => heq hz).fderiv_eq
      rw [hd, (hgd y (hψN hy)).fderiv, hχS y hyS, one_smul]
      simp [D, V₀, (hfacts y hyS).1]
  obtain ⟨C, hC, hCd⟩ := Link.exists_of_tangentField hS hV hVc
    (fun x hx => by simpa [hχS x hx] using (hfacts x hx).2.1) hchart
  refine ⟨C, hC, fun j t h k hpos => ?_⟩
  obtain ⟨r, hr, hrd⟩ := hCd j t
  have hmem : C.curve j t ∈ S := hC ▸ mem_iUnion.2 ⟨j, t, rfl⟩
  rw [tripleProduct_map_eq_tripleKernelVector]
  have e : tripleProduct (deriv (C.curve j) t) h k = r * tripleProduct (V₀ (C.curve j t)) h k := by
    rw [hrd, hχS _ hmem, one_smul]
    simp [tripleProduct, Matrix.det_fin_three]; ring
  rw [e] at hpos
  exact pos_of_mul_pos_right hpos hr.le

/-- Independence of pairs is open, uniformly on a compact set. -/
theorem exists_pos_linearIndependent_near {K : Set E3} (hK : IsCompact K) {A B : E3 → E3}
    (hA : ContinuousOn A K) (hB : ContinuousOn B K)
    (h : ∀ x ∈ K, LinearIndependent ℝ ![A x, B x]) :
    ∃ δ > 0, ∀ x ∈ K, ∀ a b, ‖a - A x‖ < δ → ‖b - B x‖ < δ → LinearIndependent ℝ ![a, b] := by
  let G : E3 × E3 → Fin 2 → E3 := fun q => ![q.1, q.2]
  have hG : Continuous G := continuous_pi fun i => by
    fin_cases i
    exacts [continuous_fst, continuous_snd]
  have hO : IsOpen {q : E3 × E3 | LinearIndependent ℝ (G q)} :=
    IsOpen.preimage hG isOpen_setOfPred_linearIndependent
  have hsubK : (fun x => (A x, B x)) '' K ⊆ {q | LinearIndependent ℝ (G q)} := by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  have hc : IsCompact ((fun x => (A x, B x)) '' K) := hK.image_of_continuousOn (hA.prodMk hB)
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open hO hsubK
  refine ⟨δ, hδ, fun x hx a b ha hb =>
    (show (a, b) ∈ {q : E3 × E3 | LinearIndependent ℝ (G q)} from hsub ?_)⟩
  refine Metric.mem_thickening_iff.2 ⟨(A x, B x), mem_image_of_mem _ hx, ?_⟩
  rw [dist_eq_norm, Prod.norm_def]
  exact max_lt ha hb

/-- Independent pairs stay independent when a multiple of the first is added to the second. -/
theorem linearIndependent_pair_sub_smul {a b : E3} (h : LinearIndependent ℝ ![a, b]) (c : ℝ) :
    LinearIndependent ℝ ![a, b - c • a] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have := h (s - t * c) t (by rw [← hst]; module)
  exact ⟨by simpa [this.2] using this.1, this.2⟩

/-- A continuous map on an open set is approximated on a compact subset by a smooth one. -/
theorem exists_contDiff_near_of_continuousOn {U K : Set E3} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U)
    {f : E3 → E3} (hf : ContinuousOn f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E3 → E3, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E3)
    (n := (⊤ : ℕ∞)) hK.isClosed hKK'
  have hc : Continuous fun x => χ x • f x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact χ.contMDiff.continuous.continuousAt.smul (hf.continuousAt (hU.mem_nhds hx))
    · refine (continuousAt_const (y := (0 : E3))).congr ?_
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds fun h => hx (hK'U h)] with y hy
      simp [hχ0 y hy]
  obtain ⟨g, hg, hgε, -⟩ := hc.exists_contDiff_approx (⊤ : ℕ∞) (continuous_const (y := ε))
    fun _ => hε
  refine ⟨g, hg, fun x hx => ?_⟩
  have := hgε x
  rwa [hχ1.self_of_nhdsSet x hx, one_smul, dist_eq_norm] at this

/-- Two fields of space, the first without zeros, independent off a compact set are changed inside
a compact set so that they are dependent exactly along a link, where the second vanishes with
positive index. The first is changed through fields without zeros. -/
theorem exists_transverseLocus {U : Set E3} (hU : IsOpen U) {A B : E3 → E3}
    (hA : ContinuousOn A U) (hB : ContinuousOn B U) (hA0 : ∀ x ∈ U, A x ≠ 0) {K : Set E3}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hind : ∀ x ∈ U, x ∉ K → LinearIndependent ℝ ![A x, B x]) :
    ∃ (K' : Set E3) (A' B' : E3 → E3) (C : Link), IsCompact K' ∧ K' ⊆ U ∧
      EqOn A' A K'ᶜ ∧ EqOn B' B K'ᶜ ∧ ContinuousOn A' U ∧ ContinuousOn B' U ∧
      (∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • A x + s • A' x ≠ 0) ∧ C.image ⊆ K' ∧
      (∀ x ∈ U, x ∉ C.image → LinearIndependent ℝ ![A' x, B' x]) ∧
      ∀ j t, B' (C.curve j t) = 0 ∧ DifferentiableAt ℝ B' (C.curve j t) ∧
        ∀ h k, 0 < tripleProduct (deriv (C.curve j) t) h k →
          0 < tripleProduct (A' (C.curve j t)) (fderiv ℝ B' (C.curve j t) h)
            (fderiv ℝ B' (C.curve j t) k) := by
  obtain ⟨K₂, hK₂, hKK₂, hK₂U⟩ := exists_compact_between hK hU hKU
  obtain ⟨K₁, hK₁, hK₂₁, hK₁U⟩ := exists_compact_between hK₂ hU hK₂U
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E3)
    (n := (⊤ : ℕ∞)) hK₂.isClosed hK₂₁
  have hχ₂ : ∀ x ∈ K₂, χ x = 1 := fun x hx => hχ1.self_of_nhdsSet x hx
  have hχc : Continuous χ := χ.contMDiff.continuous
  -- the margins
  obtain ⟨δ, hδ, hδi⟩ := exists_pos_linearIndependent_near (hK₁.diff isOpen_interior)
    (hA.mono fun x hx => hK₁U hx.1) (hB.mono fun x hx => hK₁U hx.1)
    fun x hx => hind x (hK₁U hx.1) fun h => hx.2 (hKK₂ h)
  obtain ⟨m, hm, hmA⟩ : ∃ m > 0, ∀ x ∈ K₁, m ≤ ‖A x‖ := by
    rcases K₁.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => absurd hx (by simp [h])⟩
    · obtain ⟨z, hz, hzm⟩ := hK₁.exists_isMinOn h (hA.mono hK₁U).norm
      exact ⟨‖A z‖, norm_pos_iff.2 (hA0 z (hK₁U hz)), fun x hx => hzm hx⟩
  obtain ⟨a, ha, haA⟩ := exists_contDiff_near_of_continuousOn hU hK₁ hK₁U hA (lt_min hδ hm)
  obtain ⟨b, hb, hbB⟩ := exists_contDiff_near_of_continuousOn hU hK₁ hK₁U hB (half_pos hδ)
  let A' : E3 → E3 := fun x => A x + χ x • (a x - A x)
  have hA'c : ContinuousOn A' U :=
    hA.add (hχc.continuousOn.smul (ha.continuous.continuousOn.sub hA))
  have hA'out : ∀ x, x ∉ K₁ → A' x = A x := fun x hx => by simp [A', hχ0 x hx]
  have hA'near : ∀ x ∈ K₁, ‖A' x - A x‖ < min δ m := fun x hx => by
    have : A' x - A x = χ x • (a x - A x) := by simp [A']
    rw [this, norm_smul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) (haA x hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (hχI x).1]
    exact (hχI x).2
  have hseg : ∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • A x + s • A' x ≠ 0 := fun x hx s hs h0 => by
    by_cases hx1 : x ∈ K₁
    · have e : A x = -(s • (A' x - A x)) :=
        eq_neg_of_add_eq_zero_left (by rw [← h0]; module)
      have : ‖A x‖ ≤ ‖A' x - A x‖ := by
        conv_lhs => rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs.2
      linarith [hmA x hx1, (hA'near x hx1).trans_le (min_le_right δ m)]
    · refine hA0 x hx ?_
      rw [hA'out x hx1] at h0
      rw [← h0]; module
  have hA'0 : ∀ x ∈ U, A' x ≠ 0 := fun x hx e => hseg x hx 1 ⟨zero_le_one, le_rfl⟩ (by simp [e])
  -- a generic second field
  let G : E3 × ℝ → E3 := fun q => q.2 • a q.1 - b q.1
  obtain ⟨c, hc, hreg⟩ := exists_mem_regularValue isOpen_univ
    (G := G) ((contDiff_snd.smul (ha.comp contDiff_fst)).sub (hb.comp contDiff_fst)).contDiffOn
    (Metric.ball_mem_nhds (0 : E3) (half_pos hδ))
  let B₁ : E3 → E3 := fun x => B x + χ x • (b x + c - B x)
  let l : E3 → ℝ := fun x => ⟪B₁ x, A' x⟫ / ⟪A' x, A' x⟫
  let B' : E3 → E3 := fun x => B₁ x - (χ x * l x) • A' x
  have hB₁c : ContinuousOn B₁ U :=
    hB.add (hχc.continuousOn.smul ((hb.continuous.continuousOn.add continuousOn_const).sub hB))
  have hlc : ContinuousOn l U := (hB₁c.inner hA'c).div (hA'c.inner hA'c) fun x hx e =>
    hA'0 x hx (inner_self_eq_zero.1 e)
  have hB'c : ContinuousOn B' U := hB₁c.sub ((hχc.continuousOn.mul hlc).smul hA'c)
  set W := interior K₂
  have hWU : W ⊆ U := interior_subset.trans hK₂U
  have hWA : ∀ x ∈ W, A' x = a x := fun x hx => by simp [A', hχ₂ x (interior_subset hx)]
  have hWB : ∀ x ∈ W, B₁ x = b x + c := fun x hx => by simp [B₁, hχ₂ x (interior_subset hx)]
  let l₂ : E3 → ℝ := fun x => ⟪b x + c, a x⟫ / ⟪a x, a x⟫
  let R : E3 → E3 := fun x => b x + c - l₂ x • a x
  have haW : ∀ x ∈ W, a x ≠ 0 := fun x hx => hWA x hx ▸ hA'0 x (hWU hx)
  have hWR : ∀ x ∈ W, B' x = R x := fun x hx => by
    simp [B', R, l, l₂, hWA x hx, hWB x hx, hχ₂ x (interior_subset hx)]
  have hl₂ : ContDiffOn ℝ ∞ l₂ W :=
    ((hb.add contDiff_const).contDiffOn.inner ℝ ha.contDiffOn).div
      (ha.contDiffOn.inner ℝ ha.contDiffOn) fun x hx e => haW x hx (inner_self_eq_zero.1 e)
  have hR : ContDiffOn ℝ ∞ R W :=
    (hb.add contDiff_const).contDiffOn.sub (hl₂.smul ha.contDiffOn)
  have horth : ∀ x ∈ W, ⟪R x, a x⟫ = 0 := fun x hx => by
    simp only [R, l₂, inner_sub_left, real_inner_smul_left]
    rw [div_mul_cancel₀ _ fun e => haW x hx (inner_self_eq_zero.1 e), sub_self]
  -- off the inner compact set the pair is independent
  have hdep : ∀ x ∈ U, x ∉ W → LinearIndependent ℝ ![A' x, B₁ x] := fun x hx hxW => by
    by_cases hx1 : x ∈ K₁
    · refine hδi x ⟨hx1, hxW⟩ _ _ ((hA'near x hx1).trans_le (min_le_left _ _)) ?_
      have : B₁ x - B x = χ x • ((b x - B x) + c) := by simp [B₁]; module
      rw [this, norm_smul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (hχI x).1]
        exact (hχI x).2
      · have := norm_add_le (b x - B x) c
        have := hbB x hx1
        have := mem_ball_zero_iff.1 hc
        linarith
    · rw [hA'out x hx1, show B₁ x = B x by simp [B₁, hχ0 x hx1]]
      exact hind x hx fun h => hxW (hKK₂ h)
  set S := {x ∈ K₂ | ¬LinearIndependent ℝ ![A' x, B₁ x]}
  have hSW : S ⊆ W := fun x hx => by_contra fun h => hx.2 (hdep x (hK₂U hx.1) h)
  have hS : IsCompact S := by
    have hpair : ContinuousOn (fun x => (![A' x, B₁ x] : Fin 2 → E3)) K₂ :=
      continuousOn_pi.2 fun i => by
        fin_cases i
        exacts [hA'c.mono hK₂U, hB₁c.mono hK₂U]
    exact hK₂.of_isClosed_subset (hpair.preimage_isClosed_of_isClosed hK₂.isClosed
      isOpen_setOfPred_linearIndependent.isClosed_compl) fun x hx => hx.1
  have hzero : ∀ x ∈ W, x ∈ S ↔ R x = 0 := fun x hx => by
    constructor
    · intro hxS
      by_contra hne
      refine hxS.2 ?_
      rw [hWA x hx, hWB x hx]
      have hpair : LinearIndependent ℝ ![a x, R x] := LinearIndependent.pair_iff.2 fun s t hst => by
        have h1 := congrArg (fun v => ⟪v, a x⟫) hst
        simp [inner_add_left, real_inner_smul_left, horth x hx, haW x hx] at h1
        exact ⟨h1, by simpa [h1, hne] using hst⟩
      simpa [R] using linearIndependent_pair_sub_smul hpair (-l₂ x)
    · refine fun h0 => ⟨interior_subset hx, fun hli => ?_⟩
      have := linearIndependent_pair_sub_smul hli (l₂ x)
      rw [hWA x hx, hWB x hx, show b x + c - l₂ x • a x = R x from rfl, h0] at this
      simpa using this.ne_zero 1
  have hrank : ∀ x ∈ S, ∃ h k,
      tripleProduct (a x) (fderiv ℝ R x h) (fderiv ℝ R x k) ≠ 0 := fun x hx => by
    have hxW := hSW hx
    have h0 : b x + c = l₂ x • a x := sub_eq_zero.1 ((hzero x hxW).1 hx)
    have hs := hreg (x, l₂ x) (mem_univ _) (by simp [G, ← h0])
    have hla : HasFDerivAt l₂ (fderiv ℝ l₂ x) x :=
      ((hl₂.contDiffAt (isOpen_interior.mem_nhds hxW)).differentiableAt (by simp)).hasFDerivAt
    have hda := (ha.differentiable (by simp) x).hasFDerivAt
    have hdb := (hb.differentiable (by simp) x).hasFDerivAt
    have hRd : ∀ h, fderiv ℝ R x h =
        fderiv ℝ b x h - l₂ x • fderiv ℝ a x h - fderiv ℝ l₂ x h • a x := fun h => by
      rw [show R = (fun y => b y + c) - l₂ • a from rfl,
        ((hdb.add_const c).sub (hla.smul hda)).fderiv]
      simp; module
    have hGd : ∀ h μ, fderiv ℝ G (x, l₂ x) (h, μ) =
        (μ - fderiv ℝ l₂ x h) • a x - fderiv ℝ R x h := fun h μ => by
      have hd : HasFDerivAt G _ (x, l₂ x) :=
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, l₂ x))).smul
          (hda.comp (x, l₂ x) hasFDerivAt_fst)).sub (hdb.comp (x, l₂ x) hasFDerivAt_fst)
      rw [hd.fderiv, hRd]
      simp; module
    -- a vector across the plane and two spanning it
    by_contra! hall
    have hsub : ∀ y, ∃ h, ∃ r : ℝ, y = r • a x - fderiv ℝ R x h := fun y => by
      obtain ⟨⟨h, μ⟩, hh⟩ := hs y
      exact ⟨h, _, hh.symm.trans (hGd h μ)⟩
    choose H r hH using hsub
    obtain ⟨p, q, hpq⟩ := exists_tripleProduct_pos (haW x hxW)
    refine hpq.ne' ?_
    rw [hH p, hH q]
    have := hall (H p) (H q)
    simp [tripleProduct, Matrix.det_fin_three] at this ⊢
    linear_combination this
  obtain ⟨C, hC, hCd⟩ := exists_link_eq_zeroSet isOpen_interior ha.contDiffOn hR horth hS hSW
    hzero hrank
  refine ⟨K₁, A', B', C, hK₁, hK₁U, hA'out, fun x hx => ?_, hA'c, hB'c, hseg, ?_,
    fun x hx hxC => ?_,
    fun j t => ?_⟩
  · simp [B', B₁, hχ0 x hx]
  · rw [hC]; exact fun x hx => interior_subset (hK₂₁ hx.1)
  · refine linearIndependent_pair_sub_smul ?_ _
    by_cases hxW : x ∈ W
    · exact by_contra fun h => hxC (hC ▸ ⟨interior_subset hxW, h⟩)
    · exact hdep x hx hxW
  · have hmem : C.curve j t ∈ S := hC ▸ mem_iUnion.2 ⟨j, t, rfl⟩
    have hxW := hSW hmem
    have hev : B' =ᶠ[𝓝 (C.curve j t)] R :=
      eventually_of_mem (isOpen_interior.mem_nhds hxW) hWR
    refine ⟨by rw [hWR _ hxW]; exact (hzero _ hxW).1 hmem,
      ((hR.contDiffAt (isOpen_interior.mem_nhds hxW)).differentiableAt (by simp)
        ).congr_of_eventuallyEq hev, fun h k hpos => ?_⟩
    rw [hWA _ hxW, hev.fderiv_eq]
    exact hCd j t h k hpos

end Canon

end
