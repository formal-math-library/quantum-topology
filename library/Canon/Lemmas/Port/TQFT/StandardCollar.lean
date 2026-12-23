import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.Port.TQFT.Handlebody.Profile
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Notions.TQFT.BHMV.StateSpace

/-!
# A closed surface bounding the standard handlebody of each genus

The boundary of the rounded standard handlebody, pushed inwards along the gradient of its profile
to the lower levels of the profile and squeezed, is a boundary collar of the open standard
handlebody whose slices are levels of the rounded profile. So for every genus some closed oriented
surface bounds the standard handlebody.
-/

noncomputable section

open Set Filter Module
open scoped Manifold Topology ContDiff

namespace Port.StandardCollar

open HandlebodyProfile RegularFunction

variable (g : ℕ)

/-- The gradient of the rounded profile. -/
def gradient (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => fderiv ℝ (rounded g) q (EuclideanSpace.single i 1)

/-- The gradient is smooth. -/
theorem contDiff_gradient : ContDiff ℝ ∞ (gradient g) :=
  contDiff_piLp' 2 fun i => ((contDiff_rounded g).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiff_const

/-- The derivative along the gradient is its squared norm. -/
theorem fderiv_gradient (q : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (rounded g) q (gradient g q) = ‖gradient g q‖ ^ 2 := by
  have e : gradient g q = ∑ i, gradient g q i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_sum, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, smul_eq_mul, sq, show fderiv ℝ (rounded g) q (EuclideanSpace.single i 1) =
      gradient g q i from rfl]

/-- The gradient vanishes nowhere on the surface. -/
theorem gradient_ne_zero (x : Surface g) : gradient g (incl x) ≠ 0 := fun h =>
  fderiv_rounded_ne_zero (toFun_incl x) <| by
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_)
    simpa [gradient] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h

/-- The lines through the surface along the gradient. -/
def normalMap (q : Surface g × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  incl q.1 + q.2 • gradient g (incl q.1)

/-- The normal map is smooth. -/
theorem contMDiff_normalMap : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (normalMap g) :=
  (contMDiff_incl.comp contMDiff_fst).add
    (contMDiff_snd.smul ((contDiff_gradient g).contMDiff.comp
      (contMDiff_incl.comp contMDiff_fst)))

/-- The profile has vanishing derivative along the surface. -/
theorem fderiv_rounded_differential_incl (x : Surface g) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (rounded g) (incl x) (differential (𝓡 2) (𝓡 3) incl x v) = 0 := by
  have h : HasMFDerivAt (𝓡 2) 𝓘(ℝ) (rounded g ∘ incl) x
      ((fderiv ℝ (rounded g) (incl x)).comp (differential (𝓡 2) (𝓡 3) incl x)) :=
    (((contDiff_rounded g).differentiable (by simp)) (incl x)).hasFDerivAt.hasMFDerivAt.comp x
      (contMDiff_incl.mdifferentiableAt (by simp)).hasMFDerivAt
  have h0 : HasMFDerivAt (𝓡 2) 𝓘(ℝ) (rounded g ∘ incl) x
      (0 : TangentSpace (𝓡 2) x →L[ℝ] ℝ) :=
    (hasMFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (.of_forall fun y => toFun_incl y)
  exact DFunLike.congr_fun (hasMFDerivAt_unique h h0) v

/-- At the surface the differential of the normal map is bijective. -/
theorem bijective_mfderiv_normalMap (x : Surface g) :
    Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalMap g) (x, (0 : ℝ))) := by
  have hn := (contMDiff_normalMap g).mdifferentiableAt (x := (x, (0 : ℝ))) (by simp)
  have hl : (fun y => normalMap g (y, (0 : ℝ))) = incl := by funext y; simp [normalMap]
  have hr : (fun t => normalMap g (x, t)) = fun t => incl x + t • gradient g (incl x) := rfl
  have key : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalMap g) (x, (0 : ℝ)) p =
        differential (𝓡 2) (𝓡 3) incl x p.1 + p.2 • gradient g (incl x) := fun p => by
    erw [mfderiv_prod_eq_add_apply hn, hl, hr, mfderiv_eq_fderiv,
      ((hasDerivAt_id (0 : ℝ)).smul_const (gradient g (incl x)) |>.const_add
        (incl x)).hasFDerivAt.fderiv]
    simp [differential]
    rfl
  have hinj : Function.Injective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalMap g) (x, (0 : ℝ))) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have hp' := (key p).symm.trans hp
    have h2 := congrArg (fderiv ℝ (rounded g) (incl x)) hp'
    erw [map_add, fderiv_rounded_differential_incl, map_smul, fderiv_gradient, map_zero] at h2
    simp [gradient_ne_zero] at h2
    have h1 : differential (𝓡 2) (𝓡 3) incl x p.1 = 0 := by
      have := hp'
      rw [h2, zero_smul, add_zero] at this
      exact this
    exact Prod.ext ((injective_iff_map_eq_zero _).1 (injective_differential_incl x) _ h1) h2
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])
    (f := (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalMap g) (x, (0 : ℝ))).toLinearMap)).1 hinj⟩

/-- About each point of the surface the normal map is injective with bijective differential. -/
theorem exists_local_normalMap (x : Surface g) :
    ∃ u : Set (Surface g × ℝ), IsOpen u ∧ (x, (0 : ℝ)) ∈ u ∧ InjOn (normalMap g) u ∧
      ∀ y ∈ u, Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalMap g) y) := by
  let e := extChartAt ((𝓡 2).prod 𝓘(ℝ)) (x, (0 : ℝ))
  let h : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) := normalMap g ∘ e.symm
  have hex : (x, (0 : ℝ)) ∈ e.source := mem_extChartAt_source (x, (0 : ℝ))
  have htgt : IsOpen e.target := isOpen_extChartAt_target (x, (0 : ℝ))
  have hh : ContDiffOn ℝ ∞ h e.target :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiff_normalMap g).comp_contMDiffOn (contMDiffOn_extChartAt_symm (x, (0 : ℝ))))
  have hchain : ∀ y ∈ e.source, Function.Bijective (fderiv ℝ h (e y)) ↔
      Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalMap g) y) := fun y hy => by
    have hy' : y ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (x, (0 : ℝ))).source := by
      rwa [← extChartAt_source ((𝓡 2).prod 𝓘(ℝ))]
    have hd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) e y :=
      mdifferentiableAt_extChartAt hy'
    have hh' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3) h (e y) :=
      ((hh.contDiffAt (htgt.mem_nhds (e.map_source hy))).differentiableAt
        (by simp)).mdifferentiableAt
    have e1 : mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalMap g) y =
        (fderiv ℝ h (e y)).comp
          (mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) e y) := by
      rw [← mfderiv_eq_fderiv]
      refine Eq.trans ?_ (mfderiv_comp y hh' hd)
      refine EventuallyEq.mfderiv_eq ?_
      filter_upwards [(isOpen_extChartAt_source (x, (0 : ℝ))).mem_nhds hy] with z hz
      exact congrArg (normalMap g) (e.left_inv hz).symm
    have hb : Function.Bijective
        (mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) e y) :=
      (isInvertible_mfderiv_extChartAt hy).bijective
    rw [e1]
    exact (Function.Bijective.of_comp_iff _ hb).symm
  have hb0 : Function.Bijective (fderiv ℝ h (e (x, (0 : ℝ)))) :=
    (hchain _ hex).2 (bijective_mfderiv_normalMap g x)
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofBijective (fderiv ℝ h (e (x, (0 : ℝ)))).toLinearMap hb0).toContinuousLinearEquiv
  have h0 : ContDiffAt ℝ ∞ h (e (x, (0 : ℝ))) := hh.contDiffAt (htgt.mem_nhds (e.map_source hex))
  have hL : HasFDerivAt h (L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (e (x, (0 : ℝ))) := (h0.differentiableAt (by simp)).hasFDerivAt
  let φ := h0.toOpenPartialHomeomorph h hL (by simp)
  let S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    φ.source ∩ (e.target ∩ fderiv ℝ h ⁻¹' Set.range
      fun L' : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) =>
        (L' : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
  have hS : IsOpen S := φ.open_source.inter
    ((hh.continuousOn_fderiv_of_isOpen htgt (by simp)).isOpen_inter_preimage htgt
      ContinuousLinearEquiv.isOpen)
  refine ⟨e.source ∩ e ⁻¹' S,
    (continuousOn_extChartAt (x, (0 : ℝ))).isOpen_inter_preimage (isOpen_extChartAt_source _) hS,
    ⟨hex, ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, e.map_source hex, L, rfl⟩,
    fun y hy z hz hyz => ?_, fun y hy => ?_⟩
  · refine e.injOn hy.1 hz.1 (φ.injOn hy.2.1 hz.2.1 ?_)
    show normalMap g (e.symm (e y)) = normalMap g (e.symm (e z))
    rw [e.left_inv hy.1, e.left_inv hz.1, hyz]
  · obtain ⟨L', hL'⟩ := hy.2.2.2
    refine (hchain y hy.1).1 ?_
    rw [← show (L' : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      fderiv ℝ h (e y) from hL']
    exact L'.bijective

/-- The open band about the surface on which the normal lines are a chart of space and climb the
profile. -/
theorem exists_band :
    ∃ δ : ℝ, 0 < δ ∧ InjOn (normalMap g) (univ ×ˢ Ioo (-(2 * δ)) (2 * δ)) ∧
      (∀ y ∈ univ ×ˢ Ioo (-(2 * δ)) (2 * δ),
        Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalMap g) y)) ∧
      ∀ y ∈ univ ×ˢ Ioo (-(2 * δ)) (2 * δ),
        0 < fderiv ℝ (rounded g) (normalMap g y) (gradient g (incl y.1)) := by
  choose u hu hxu hinj hbij using exists_local_normalMap g
  have hK : IsCompact (univ ×ˢ ({0} : Set ℝ) : Set (Surface g × ℝ)) :=
    isCompact_univ.prod isCompact_singleton
  have hK0 : InjOn (normalMap g) (univ ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨a, s⟩ ⟨-, rfl⟩ ⟨b, t⟩ ⟨-, rfl⟩ h
    simp only [normalMap, zero_smul, add_zero] at h
    rw [isEmbedding_incl.injective h]
  obtain ⟨W, hW, hKW, hWinj⟩ := hK0.exists_isOpen_superset hK
    (fun y _ => (contMDiff_normalMap g).continuous.continuousAt) <| by
      rintro ⟨a, s⟩ ⟨-, rfl⟩
      exact ⟨u a, (hu a).mem_nhds (hxu a), hinj a⟩
  let P : Set (Surface g × ℝ) := {y | 0 <
    fderiv ℝ (rounded g) (normalMap g y) (gradient g (incl y.1))}
  have hP : IsOpen P := isOpen_lt continuous_const
    ((((contDiff_rounded g).continuous_fderiv (by simp)).comp
      (contMDiff_normalMap g).continuous).clm_apply
      ((contDiff_gradient g).continuous.comp (isEmbedding_incl.continuous.comp continuous_fst)))
  have hKP : univ ×ˢ ({0} : Set ℝ) ⊆ P := by
    rintro ⟨a, s⟩ ⟨-, rfl⟩
    show 0 < fderiv ℝ (rounded g) (incl a + (0 : ℝ) • gradient g (incl a)) (gradient g (incl a))
    rw [zero_smul, add_zero, fderiv_gradient]
    exact pow_pos (norm_pos_iff.2 (gradient_ne_zero g a)) 2
  obtain ⟨U₁, V₁, -, hV, hU₁, h0V, hsub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Surface g)) (isCompact_singleton (x := (0 : ℝ)))
    ((hW.inter (isOpen_iUnion hu)).inter hP) fun y hy =>
      ⟨⟨hKW hy, mem_iUnion.2 ⟨y.1, by
        obtain ⟨a, s⟩ := y
        obtain ⟨-, rfl⟩ := hy
        exact hxu a⟩⟩, hKP hy⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  have hmem : ∀ y : Surface g × ℝ, y ∈ univ ×ˢ Ioo (-(2 * (ε / 2))) (2 * (ε / 2)) →
      y ∈ (W ∩ ⋃ i, u i) ∩ P := fun y hy => hsub ⟨hU₁ (mem_univ _), hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hy.2.1, hy.2.2])⟩
  refine ⟨ε / 2, half_pos hε, hWinj.mono fun y hy => (hmem y hy).1.1, fun y hy => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hmem y hy).1.2
    exact hbij i y hi
  exact fun y hy => (hmem y hy).2

/-- The width of the band. -/
def width : ℝ := Classical.choose (exists_band g)

/-- The open band of normal lines about the surface. -/
def band : Set (Surface g × ℝ) := univ ×ˢ Ioo (-(2 * width g)) (2 * width g)

/-- The properties of the band. -/
theorem width_spec :
    0 < width g ∧ InjOn (normalMap g) (band g) ∧
      (∀ y ∈ band g,
        Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalMap g) y)) ∧
      ∀ y ∈ band g, 0 < fderiv ℝ (rounded g) (normalMap g y) (gradient g (incl y.1)) :=
  Classical.choose_spec (exists_band g)

/-- The band is open. -/
theorem isOpen_band : IsOpen (band g) := isOpen_univ.prod isOpen_Ioo

/-- A point of the surface: the point of the outer circle on the first axis. -/
instance : Nonempty (Surface g) := by
  have hk : factor g none !₂[3 * (g : ℝ) + 2, 0, 0] = 0 := by simp [factor]
  refine ⟨⟨!₂[3 * (g : ℝ) + 2, 0, 0], ?_⟩⟩
  show rounded g _ = 0
  rw [rounded, profile_eq_of_factor_lt (k := none) (by rw [hk]; norm_num), hk]
  simp [edge]

/-- A point of a normal line, by its foot and the value of the rounded profile. -/
def climb (y : Surface g × ℝ) : Surface g × ℝ := (y.1, rounded g (normalMap g y))

/-- The rate at which the rounded profile grows along a normal line. -/
theorem hasDerivAt_rounded_normalMap (a : Surface g) (t : ℝ) :
    HasDerivAt (fun t => rounded g (normalMap g (a, t)))
      (fderiv ℝ (rounded g) (normalMap g (a, t)) (gradient g (incl a))) t := by
  refine (((contDiff_rounded g).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t ?_
  simpa [normalMap] using ((hasDerivAt_id t).smul_const (gradient g (incl a))).const_add (incl a)

/-- Along each normal line of the band the rounded profile increases strictly. -/
theorem strictMonoOn_rounded_normalMap (a : Surface g) :
    StrictMonoOn (fun t => rounded g (normalMap g (a, t)))
      (Ioo (-(2 * width g)) (2 * width g)) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t _ => (hasDerivAt_rounded_normalMap g a t).continuousAt.continuousWithinAt) fun t ht => by
      rw [(hasDerivAt_rounded_normalMap g a t).deriv]
      exact (width_spec g).2.2.2 (a, t) ⟨mem_univ _, interior_subset ht⟩

/-- The normal lines start on the surface. -/
theorem rounded_normalMap_zero (a : Surface g) : rounded g (normalMap g (a, 0)) = 0 := by
  simp only [normalMap, zero_smul, add_zero]; exact toFun_incl a

/-- In the band the rounded profile is positive exactly inside the surface. -/
theorem rounded_normalMap_pos_iff {y : Surface g × ℝ} (hy : y ∈ band g) :
    0 < rounded g (normalMap g y) ↔ 0 < y.2 := by
  have hw := (width_spec g).1
  obtain ⟨a, s⟩ := y
  have := (strictMonoOn_rounded_normalMap g a).lt_iff_lt (a := 0) (b := s)
    ⟨by linarith, by linarith⟩ hy.2
  rwa [rounded_normalMap_zero] at this

/-- Climbing is injective on the band. -/
theorem injOn_climb : InjOn (climb g) (band g) := by
  rintro ⟨a, s⟩ hs ⟨b, t⟩ ht h
  obtain rfl : a = b := (congrArg Prod.fst h :)
  exact Prod.ext rfl ((strictMonoOn_rounded_normalMap g a).injOn hs.2 ht.2 (congrArg Prod.snd h :))

/-- Climbing is smooth. -/
theorem contMDiff_climb : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (climb g) :=
  contMDiff_fst.prodMk ((contDiff_rounded g).contMDiff.comp (contMDiff_normalMap g))

/-- Climbing has bijective differential on the band. -/
theorem bijective_mfderiv_climb {y : Surface g × ℝ} (hy : y ∈ band g) :
    Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (climb g) y) := by
  obtain ⟨a, s⟩ := y
  have hF : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun y => rounded g (normalMap g y) :=
    (contDiff_rounded g).contMDiff.comp (contMDiff_normalMap g)
  have hinj : Function.Injective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (climb g) (a, s)) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have e : mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (climb g) (a, s) p =
        (p.1, mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) (fun y => rounded g (normalMap g y)) (a, s) p) := by
      show mfderiv _ _ (fun y => (y.1, rounded g (normalMap g y))) _ p = _
      rw [mfderiv_prodMk mdifferentiableAt_fst (hF.mdifferentiableAt (by simp)), mfderiv_fst]
      rfl
    have hp' := e.symm.trans hp
    have h1 : p.1 = 0 := congrArg Prod.fst hp'
    have h2 : mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) (fun y => rounded g (normalMap g y)) (a, s) p = 0 :=
      congrArg Prod.snd hp'
    erw [mfderiv_prod_eq_add_apply (hF.mdifferentiableAt (by simp)), h1, map_zero, zero_add,
      mfderiv_eq_fderiv, (hasDerivAt_rounded_normalMap g a s).hasFDerivAt.fderiv] at h2
    exact Prod.ext h1 ((mul_eq_zero.1 h2).resolve_right ((width_spec g).2.2.2 (a, s) hy).ne')
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])
    (f := (differential ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (climb g) (a, s)).toLinearMap)).1
      hinj⟩

/-- The part of space covered by the band below a depth. -/
theorem isOpen_image_band {τ : ℝ} (hτ : τ ≤ 2 * width g) :
    IsOpen (normalMap g '' (univ ×ˢ Ioo (-(2 * width g)) τ)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  have hN : univ ×ˢ Ioo (-(2 * width g)) τ ⊆ band g :=
    prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl hτ)
  have : Nonempty (Surface g × ℝ) := ⟨y⟩
  rw [← (map_nhds_and_contMDiffAt_invFunOn (isOpen_univ.prod isOpen_Ioo)
    (contMDiff_normalMap g).contMDiffOn (width_spec g).2.1 (hN hy)
    ((width_spec g).2.2.1 y (hN hy))).1]
  exact image_mem_map ((isOpen_univ.prod isOpen_Ioo).mem_nhds hy)

/-- A positive value of the rounded profile below which all points lie in the band. -/
theorem exists_level : ∃ L : ℝ, 0 < L ∧ ∀ q, 0 ≤ rounded g q →
    q ∉ normalMap g '' (univ ×ˢ Ioo (-(2 * width g)) (width g)) → L ≤ rounded g q := by
  have hw := (width_spec g).1
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {q | 0 ≤ rounded g q} \ normalMap g '' (univ ×ˢ Ioo (-(2 * width g)) (width g))
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const (contDiff_rounded g).continuous).sdiff
      (isOpen_image_band g (by linarith)))
    ((isBounded_rounded_nonneg g).subset sdiff_subset)
  obtain ⟨L, hL, hmin⟩ := hK.exists_forall_le' (a := 0) (contDiff_rounded g).continuous.continuousOn
    fun q hq => lt_of_le_of_ne hq.1 fun e => hq.2 ⟨((⟨q, e.symm⟩ : Surface g), 0),
      ⟨mem_univ _, by linarith, hw⟩, by simp [normalMap, incl]⟩
  exact ⟨L, hL, fun q h h' => hmin q ⟨h, h'⟩⟩

/-- The depth of the collar: the greatest value of the rounded profile on it. -/
def level : ℝ := Classical.choose (exists_level g)

/-- The properties of the depth. -/
theorem level_spec : 0 < level g ∧ ∀ q, 0 ≤ rounded g q →
    q ∉ normalMap g '' (univ ×ˢ Ioo (-(2 * width g)) (width g)) → level g ≤ rounded g q :=
  Classical.choose_spec (exists_level g)

/-- Every small positive value is reached on every normal line. -/
theorem exists_climb_eq (a : Surface g) {v : ℝ} (h0 : 0 < v) (hv : v < level g) :
    ∃ y ∈ band g, climb g y = (a, v) := by
  have hw := (width_spec g).1
  have hwb : (a, width g) ∈ band g := ⟨mem_univ _, by linarith, by linarith⟩
  have hle : level g ≤ rounded g (normalMap g (a, width g)) := by
    refine (level_spec g).2 _ ((rounded_normalMap_pos_iff g hwb).2 hw).le ?_
    rintro ⟨⟨b, t⟩, ⟨-, ht⟩, e⟩
    have := (width_spec g).2.1 ⟨mem_univ _, ht.1, by linarith [ht.2]⟩ hwb e
    simp only [Prod.mk.injEq] at this
    exact (this.2 ▸ ht.2).false
  obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc hw.le
    (fun t _ => (hasDerivAt_rounded_normalMap g a t).continuousAt.continuousWithinAt)
    (show v ∈ Icc (rounded g (normalMap g (a, 0))) (rounded g (normalMap g (a, width g))) by
      rw [rounded_normalMap_zero]; exact ⟨h0.le, hv.le.trans hle⟩)
  exact ⟨(a, s), ⟨mem_univ _, by linarith [hs.1], by linarith [hs.2]⟩, Prod.ext rfl hsv⟩

/-- The point of the band with a given foot and a given value of the rounded profile. -/
def sink (p : Surface g × ℝ) : Surface g × ℝ := Function.invFunOn (climb g) (band g) p

/-- A point of the thickened surface as a foot and a value. -/
def levelPoint (q : Surface g × openUnitInterval) : Surface g × ℝ :=
  (q.1, level g * (1 - q.2))

/-- The values on the thickened surface lie strictly between zero and the depth. -/
theorem levelPoint_snd_mem (q : Surface g × openUnitInterval) :
    (levelPoint g q).2 ∈ Ioo 0 (level g) := by
  have h := (level_spec g).1
  have h0 := q.2.2.1
  have h1 := q.2.2.2
  exact ⟨mul_pos h (by linarith), by simp only [levelPoint]; nlinarith⟩

/-- Sinking inverts climbing on the values of the thickened surface. -/
theorem sink_spec {p : Surface g × ℝ} (hp : p.2 ∈ Ioo 0 (level g)) :
    sink g p ∈ band g ∧ climb g (sink g p) = p := by
  obtain ⟨y, hy, e⟩ := exists_climb_eq g p.1 hp.1 hp.2
  exact ⟨Function.invFunOn_mem ⟨y, hy, e⟩, Function.invFunOn_eq ⟨y, hy, e⟩⟩

/-- Sinking is smooth. -/
theorem contMDiffAt_sink {p : Surface g × ℝ} (hp : p.2 ∈ Ioo 0 (level g)) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (sink g) p := by
  obtain ⟨hm, he⟩ := sink_spec g hp
  have := (map_nhds_and_contMDiffAt_invFunOn (isOpen_band g) (contMDiff_climb g).contMDiffOn
    (injOn_climb g) hm (bijective_mfderiv_climb g hm)).2
  rw [he] at this
  exact this

/-- The point of the rounded region under a point of the thickened surface. -/
theorem rounded_normalMap_sink (q : Surface g × openUnitInterval) :
    rounded g (normalMap g (sink g (levelPoint g q))) = level g * (1 - q.2) :=
  congrArg Prod.snd (sink_spec g (levelPoint_snd_mem g q)).2

/-- The band of the thickened surface lies in the rounded region. -/
theorem rounded_pos (q : Surface g × openUnitInterval) :
    0 < rounded g (normalMap g (sink g (levelPoint g q))) := by
  rw [rounded_normalMap_sink]; exact (levelPoint_snd_mem g q).1

/-- The collar of the open standard handlebody of genus `g`. -/
def collar (q : Surface g × openUnitInterval) : standardHandlebodyUnion [g] :=
  ⟨squeeze g (normalMap g (sink g (levelPoint g q))), squeeze_mem (rounded_pos g q)⟩

/-- The map to feet and values is smooth. -/
theorem contMDiff_levelPoint :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (levelPoint g) :=
  contMDiff_fst.prodMk
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).contMDiff.comp
      (contMDiff_subtype_val.comp contMDiff_snd))

/-- The collar is smooth. -/
theorem contMDiff_collar : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (collar g) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  intro q
  exact ContMDiffAt.comp (f := normalMap g ∘ sink g ∘ levelPoint g) q
    (contDiffAt_squeeze (rounded_pos g q)).contMDiffAt
    (((contMDiff_normalMap g) _).comp q
      ((contMDiffAt_sink g (levelPoint_snd_mem g q)).comp q (contMDiff_levelPoint g q)))

/-- The differential of the collar is bijective. -/
theorem bijective_differential_collar (q : Surface g × openUnitInterval) :
    Function.Bijective (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collar g) q) := by
  have hq : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collar g) q :=
    (contMDiff_collar g).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)) (collar g q) :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have hu : MDifferentiableAt (𝓡 3) (𝓡 3) (unsqueeze g) (collar g q).1 :=
    (contDiffAt_unsqueeze (collar g q).2).contMDiffAt.mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hp := levelPoint_snd_mem g q
  obtain ⟨hband, -⟩ := sink_spec g hp
  have hb : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (levelPoint g) q :=
    (contMDiff_levelPoint g).mdifferentiableAt (by simp)
  have hS : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (sink g) (levelPoint g q) :=
    (contMDiffAt_sink g hp).mdifferentiableAt (by simp)
  have hN := (contMDiff_normalMap g).mdifferentiableAt (x := sink g (levelPoint g q)) (by simp)
  have e : unsqueeze g ∘ Subtype.val ∘ collar g = normalMap g ∘ sink g ∘ levelPoint g :=
    funext fun p => unsqueeze_squeeze (rounded_pos g p)
  have h1 : (mfderiv (𝓡 3) (𝓡 3) (unsqueeze g) (collar g q).1).comp
      ((mfderiv (𝓡 3) (𝓡 3) Subtype.val (collar g q)).comp
        (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collar g) q)) =
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (normalMap g) (sink g (levelPoint g q))).comp
        ((mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (sink g) (levelPoint g q)).comp
          (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (levelPoint g) q)) := by
    erw [← mfderiv_comp q hS hb, ← mfderiv_comp q hN (hS.comp q hb), ← e,
      mfderiv_comp q hu (hv.comp q hq), mfderiv_comp q hv hq]
    rfl
  have h2 : mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (levelPoint g) q =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prodMap
        ((-level g) • ContinuousLinearMap.id ℝ ℝ) := by
    have hs : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : openUnitInterval => level g * (1 - (t : ℝ))) q.2
        ((-level g) • ContinuousLinearMap.id ℝ ℝ) := by
      have hval : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) q.2
          (ContinuousLinearMap.id ℝ ℝ) := by
        have h := ((contMDiff_subtype_val (I := 𝓘(ℝ)) (U := openUnitInterval)
          (n := ∞)).mdifferentiableAt (x := q.2) (by simp)).hasMFDerivAt
        rw [mfderiv_opens_val] at h
        exact h
      have hd : HasFDerivAt (fun t : ℝ => level g * (1 - t))
          ((-level g) • ContinuousLinearMap.id ℝ ℝ) q.2 := by
        refine (((hasFDerivAt_id (𝕜 := ℝ) (q.2 : ℝ)).const_sub 1).const_mul
            (level g)).congr_fderiv ?_
        ext
        simp
      have hd' : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => level g * (1 - t)) (q.2 : ℝ)
          ((-level g) • ContinuousLinearMap.id ℝ ℝ) := hd.hasMFDerivAt
      have hc := HasMFDerivAt.comp (x := q.2) (g := fun t : ℝ => level g * (1 - t)) hd' hval
      exact hc
    show mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map id fun t : openUnitInterval => level g * (1 - (t : ℝ))) q = _
    rw [mfderiv_prodMap mdifferentiableAt_id hs.mdifferentiableAt, mfderiv_id, hs.mfderiv]
    rfl
  have h3 : Function.Injective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (levelPoint g) q) := by
    rw [h2]
    exact Function.Injective.prodMap Function.injective_id
      (smul_right_injective ℝ (neg_ne_zero.2 (level_spec g).1.ne'))
  have h4 : Function.Injective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (sink g) (levelPoint g q)) := by
    have hev : climb g ∘ sink g =ᶠ[𝓝 (levelPoint g q)] id :=
      Filter.eventually_of_mem ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hp⟩)
        fun p hp' => (sink_spec g hp'.2).2
    have := hev.mfderiv_eq (I := (𝓡 2).prod 𝓘(ℝ)) (I' := (𝓡 2).prod 𝓘(ℝ))
    rw [mfderiv_comp _ ((contMDiff_climb g).mdifferentiableAt (by simp)) hS, mfderiv_id] at this
    intro v w hvw
    have hv' := DFunLike.congr_fun this v
    have hw' := DFunLike.congr_fun this w
    exact hv'.symm.trans ((congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (climb g)
      (sink g (levelPoint g q))) hvw).trans hw')
  have hinj : Function.Injective (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collar g) q) := by
    intro v w hvw
    refine h3 (h4 (((width_spec g).2.2.1 _ hband).1 ?_))
    have := congrArg (fun T => T v) h1
    have hw := congrArg (fun T => T w) h1
    exact this.symm.trans ((congrArg (fun z => mfderiv (𝓡 3) (𝓡 3) (unsqueeze g) (collar g q).1
      (mfderiv (𝓡 3) (𝓡 3) Subtype.val (collar g q) z)) hvw).trans hw)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])
    (f := (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collar g) q).toLinearMap)).1 hinj⟩

/-- Some orientation of the surface makes the collar orientation preserving. -/
theorem exists_orientation :
    ∃ o : ManifoldOrientation (𝓡 2) (Surface g),
      IsOrientationPreserving (Skein.thickeningOrientation o)
        (standardHandlebodyOrientation [g]) (collar g) := by
  obtain ⟨o, ho⟩ := Skein.exists_thickeningOrientation_eq
    ((standardHandlebodyOrientation [g]).comap (collar g)
      ((contMDiff_collar g).of_le (by simp)) (bijective_differential_collar g))
  exact ⟨o, ho ▸ ManifoldOrientation.isOrientationPreserving_comap _ _ _ _⟩

/-- The orientation of the surface for which the collar preserves orientation. -/
def orientation : ManifoldOrientation (𝓡 2) (Surface g) := Classical.choose (exists_orientation g)

/-- The closed oriented surface bounding the standard handlebody of genus `g`. -/
def surface : ClosedOrientedManifold 2 where
  carrier := Surface g
  orientation := orientation g

end Port.StandardCollar

end
