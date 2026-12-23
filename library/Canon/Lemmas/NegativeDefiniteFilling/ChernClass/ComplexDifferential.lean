/-
The complexified differential of an immersion for a complex structure of the tangent spaces.
-/
import Canon.Lemmas.NegativeDefiniteFilling.PlaneFamily.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The complexified differential

An immersion `ι` of a four-manifold in `ℝⁿ` and an endomorphism `J` of a tangent space of square
`-1` give the map `v ↦ dι v - i dι (J v)`, injective and complex linear, whose image is a plane of
`ℂⁿ`.  For a continuous family of such endomorphisms over a map of a space `B` to the manifold
the planes form a family over `B`.

## Main definitions

* `FloerAnalysis.complexifiedDiff`, `FloerAnalysis.tangentPlanes`.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

section TotalSpace

variable {Z : Type} [TopologicalSpace Z] {b : Z → X}
  {f g : ∀ z, TangentSpace (𝓡∂ 4) (b z)}

/-- Sums of vectors over one continuous map of base points are continuous. -/
theorem continuousAt_tangent_add {z₀ : Z}
    (hf : ContinuousAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) z₀)
    (hg : ContinuousAt (fun z => (⟨b z, g z⟩ : TangentBundle (𝓡∂ 4) X)) z₀) :
    ContinuousAt (fun z => (⟨b z, f z + g z⟩ : TangentBundle (𝓡∂ 4) X)) z₀ := by
  obtain ⟨hπ, hf'⟩ := (FiberBundle.continuousAt_totalSpace _ _).1 hf
  obtain ⟨-, hg'⟩ := (FiberBundle.continuousAt_totalSpace _ _).1 hg
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨hπ, ?_⟩
  refine (hf'.add hg').congr ?_
  filter_upwards [hπ.preimage_mem_nhds ((trivializationAt (EuclideanSpace ℝ (Fin 4))
    (TangentSpace (𝓡∂ 4)) (b z₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' _))] with z hz
  exact (((trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4))
    (b z₀)).linear ℝ hz).map_add (f z) (g z)).symm

/-- Multiples of vectors over one continuous map of base points are continuous. -/
theorem continuousAt_tangent_smul {c : Z → ℝ} {z₀ : Z} (hc : ContinuousAt c z₀)
    (hf : ContinuousAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) z₀) :
    ContinuousAt (fun z => (⟨b z, c z • f z⟩ : TangentBundle (𝓡∂ 4) X)) z₀ := by
  obtain ⟨hπ, hf'⟩ := (FiberBundle.continuousAt_totalSpace _ _).1 hf
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨hπ, ?_⟩
  refine (hc.smul hf').congr ?_
  filter_upwards [hπ.preimage_mem_nhds ((trivializationAt (EuclideanSpace ℝ (Fin 4))
    (TangentSpace (𝓡∂ 4)) (b z₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' _))] with z hz
  exact (((trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4))
    (b z₀)).linear ℝ hz).map_smul (c z) (f z)).symm

end TotalSpace

variable {n : ℕ} (ι : X → EuclideanSpace ℝ (Fin n))

/-- The differential of `ι`, read in `ℝⁿ`. -/
def differentialAt (x : X) : TangentSpace (𝓡∂ 4) x →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  mfderiv (𝓡∂ 4) (𝓡 n) ι x

variable {x : X} (J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)

/-- The map `v ↦ dι v - i dι (J v)` of a tangent space to `ℂⁿ`. -/
def complexifiedDiff : TangentSpace (𝓡∂ 4) x →ₗ[ℝ] (Fin n → ℂ) where
  toFun v i := (differentialAt ι x v i : ℂ) - Complex.I * (differentialAt ι x (J v) i : ℂ)
  map_add' u v := by
    funext i
    simp only [map_add, PiLp.add_apply, Complex.ofReal_add, Pi.add_apply]
    ring
  map_smul' c v := by
    funext i
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Pi.smul_apply,
      RingHom.id_apply, Complex.real_smul]
    ring

/-- The combination `z₁ v + z₂ w`, complex multiples being taken through `J`. -/
def combThrough (v w : TangentSpace (𝓡∂ 4) x) : ℂ × ℂ →ₗ[ℝ] TangentSpace (𝓡∂ 4) x where
  toFun z := z.1.re • v + z.1.im • J v + z.2.re • w + z.2.im • J w
  map_add' y z := by
    simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im, add_smul]
    abel
  map_smul' c z := by
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, RingHom.id_apply,
      smul_add, smul_smul]

variable {ι} {J}

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- The real part of the complexified differential is the differential. -/
theorem re_complexifiedDiff (v : TangentSpace (𝓡∂ 4) x) (i : Fin n) :
    (complexifiedDiff ι J v i).re = differentialAt ι x v i := by
  simp [complexifiedDiff]

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- The complexified differential takes `J` to multiplication by `i`. -/
theorem complexifiedDiff_J (hJ : ∀ v, J (J v) = -v) (v : TangentSpace (𝓡∂ 4) x) :
    complexifiedDiff ι J (J v) = Complex.I • complexifiedDiff ι J v := by
  funext i
  simp only [complexifiedDiff, LinearMap.coe_mk, AddHom.coe_mk, hJ, map_neg, PiLp.neg_apply,
    Complex.ofReal_neg, Pi.smul_apply, smul_eq_mul]
  linear_combination (differentialAt ι x (J v) i : ℂ) * Complex.I_mul_I

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- The complexified differential of an immersion is injective. -/
theorem complexifiedDiff_injective (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x)) : Function.Injective (complexifiedDiff ι J) := fun u v h =>
  hinj x (PiLp.ext fun i => by
    have := congrArg (fun w : Fin n → ℂ => (w i).re) h
    simp only [re_complexifiedDiff] at this
    exact this)

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- Complex combinations go to complex combinations. -/
theorem complexifiedDiff_combThrough (hJ : ∀ v, J (J v) = -v) (v w : TangentSpace (𝓡∂ 4) x)
    (z : ℂ × ℂ) :
    complexifiedDiff ι J (combThrough J v w z) =
      z.1 • complexifiedDiff ι J v + z.2 • complexifiedDiff ι J w := by
  funext i
  simp only [combThrough, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, complexifiedDiff_J hJ,
    Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  linear_combination (complexifiedDiff ι J v i) * (Complex.re_add_im z.1) +
    (complexifiedDiff ι J w i) * (Complex.re_add_im z.2)

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- `J` of a complex combination is `i` times it. -/
theorem map_combThrough (hJ : ∀ v, J (J v) = -v) (v w : TangentSpace (𝓡∂ 4) x) (z : ℂ × ℂ) :
    J (combThrough J v w z) = combThrough J v w (Complex.I • z) := by
  simp only [combThrough, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hJ,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im, neg_smul,
    smul_neg]
  abel

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- Vectors with independent images give coordinates of the tangent space. -/
theorem bijective_combThrough (hJ : ∀ v, J (J v) = -v) {v w : TangentSpace (𝓡∂ 4) x}
    (h : plucker (complexifiedDiff ι J v) (complexifiedDiff ι J w) ≠ 0) :
    Function.Bijective (combThrough J v w) := by
  have hi : Function.Injective (combThrough J v w) := (injective_iff_map_eq_zero _).2 fun z hz => by
    have hz' : z.1 • complexifiedDiff ι J v + z.2 • complexifiedDiff ι J w = 0 := by
      rw [← complexifiedDiff_combThrough hJ, hz, map_zero]
    by_contra hne
    refine h ?_
    have e1 := plucker_comb (complexifiedDiff ι J v) (complexifiedDiff ι J w) z.1 z.2 0 1
    have e2 := plucker_comb (complexifiedDiff ι J v) (complexifiedDiff ι J w) 1 0 z.1 z.2
    rw [hz'] at e1 e2
    simp only [mul_one, mul_zero, sub_zero, one_mul, zero_mul, zero_smul, one_smul,
      zero_add, add_zero] at e1 e2
    have p0 : ∀ u : Fin n → ℂ, plucker 0 u = 0 ∧ plucker u 0 = 0 := fun u =>
      ⟨by funext i k; simp [plucker], by funext i k; simp [plucker]⟩
    rw [(p0 _).1] at e1
    rw [(p0 _).2] at e2
    rcases smul_eq_zero.1 e1.symm with h1 | h1
    · rcases smul_eq_zero.1 e2.symm with h2 | h2
      · exact absurd (Prod.ext h1 h2) hne
      · exact h2
    · exact h1
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
  rw [Module.finrank_prod, Complex.finrank_real_complex]
  exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- Some two vectors of a tangent space have independent images. -/
theorem exists_plucker_complexifiedDiff_ne_zero (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x))
    (hJ : ∀ v, J (J v) = -v) :
    ∃ v w : TangentSpace (𝓡∂ 4) x,
      plucker (complexifiedDiff ι J v) (complexifiedDiff ι J w) ≠ 0 := by
  have : Nontrivial (TangentSpace (𝓡∂ 4) x) := inferInstanceAs (Nontrivial (EuclideanSpace ℝ _))
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace (𝓡∂ 4) x)
  have hlt : Module.finrank ℝ (Submodule.span ℝ (range ![v, J v])) <
      Module.finrank ℝ (TangentSpace (𝓡∂ 4) x) :=
    lt_of_le_of_lt (finrank_range_le_card _) (by
      rw [Fintype.card_fin]
      exact lt_of_lt_of_le (by norm_num) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).ge)
  have hne : Submodule.span ℝ (range ![v, J v]) ≠ ⊤ := fun h => by
    rw [h, finrank_top] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨w, -, hw⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hne)
  refine ⟨v, w, fun h => hw ?_⟩
  have hv' : complexifiedDiff ι J v ≠ 0 := fun h0 =>
    hv (complexifiedDiff_injective hinj (by rw [h0, map_zero]))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv'
  have hw' : complexifiedDiff ι J w =
      (complexifiedDiff ι J w i / complexifiedDiff ι J v i) • complexifiedDiff ι J v := by
    funext k
    have hik := congrFun (congrFun h i) k
    simp only [plucker, Pi.zero_apply] at hik
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp [show complexifiedDiff ι J v i ≠ 0 from hi]
    linear_combination hik
  set c := complexifiedDiff ι J w i / complexifiedDiff ι J v i
  have e : w = combThrough J v v (c, 0) := complexifiedDiff_injective hinj (by
    rw [complexifiedDiff_combThrough hJ, hw']
    simp)
  rw [e]
  simp only [combThrough, LinearMap.coe_mk, AddHom.coe_mk, Complex.zero_re, Complex.zero_im,
    zero_smul, add_zero]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0 : Fin 2), rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : Fin 2), rfl⟩))

/-- The image of a vector varies continuously. -/
theorem continuousAt_complexifiedDiff (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι) {Z : Type}
    [TopologicalSpace Z] {b : Z → X} {f : ∀ z, TangentSpace (𝓡∂ 4) (b z)}
    {J : ∀ z, TangentSpace (𝓡∂ 4) (b z) →L[ℝ] TangentSpace (𝓡∂ 4) (b z)} {z₀ : Z}
    (hf : ContinuousAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) z₀)
    (hJf : ContinuousAt (fun z => (⟨b z, J z (f z)⟩ : TangentBundle (𝓡∂ 4) X)) z₀) :
    ContinuousAt (fun z => complexifiedDiff ι (J z) (f z)) z₀ := by
  have hd : Continuous fun p : TangentBundle (𝓡∂ 4) X => differentialAt ι p.1 p.2 :=
    (contMDiff_snd_tangentBundle_modelSpace (n := (1 : ℕ∞ω)) (EuclideanSpace ℝ (Fin n))
      (𝓡 n)).continuous.comp (hι.continuous_tangentMap (by simp))
  refine continuousAt_pi.2 fun i => ?_
  have e1 := Complex.continuous_ofReal.continuousAt.comp
    ((PiLp.continuous_apply 2 _ i).continuousAt.comp (hd.continuousAt.comp hf))
  have e2 := Complex.continuous_ofReal.continuousAt.comp
    ((PiLp.continuous_apply 2 _ i).continuousAt.comp (hd.continuousAt.comp hJf))
  exact e1.sub (continuousAt_const.mul e2)

variable {B : Type} [TopologicalSpace B] {b : B → X}
  (J : ∀ y, TangentSpace (𝓡∂ 4) (b y) →L[ℝ] TangentSpace (𝓡∂ 4) (b y))
  (hsq : ∀ y v, J y (J y v) = -v)
  (hcont : ∀ (f : ∀ y, TangentSpace (𝓡∂ 4) (b y)) (y : B),
    ContinuousAt (fun y => (⟨b y, f y⟩ : TangentBundle (𝓡∂ 4) X)) y →
      ContinuousAt (fun y => (⟨b y, J y (f y)⟩ : TangentBundle (𝓡∂ 4) X)) y)

include hsq hcont in
/-- Two continuous vector fields near `x` with independent images. -/
theorem exists_frame_fields (hb : Continuous b) (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x))
    (x : B) :
    ∃ (U : Set B) (s s' : ∀ y : B, TangentSpace (𝓡∂ 4) (b y)), IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, ContinuousAt (fun y => (⟨b y, s y⟩ : TangentBundle (𝓡∂ 4) X)) y) ∧
      (∀ y ∈ U, ContinuousAt (fun y => (⟨b y, s' y⟩ : TangentBundle (𝓡∂ 4) X)) y) ∧
      ∀ y ∈ U, plucker (complexifiedDiff ι (J y) (s y)) (complexifiedDiff ι (J y) (s' y)) ≠ 0 := by
  obtain ⟨v, w, hvw⟩ := exists_plucker_complexifiedDiff_ne_zero (J := J x) hinj (hsq x)
  set e := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4)) (b x) with he
  let sec : EuclideanSpace ℝ (Fin 4) → ∀ y : B,
      TangentSpace (𝓡∂ 4) (b y) := fun a y => e.symm (b y) a
  have hsec : ∀ a, ∀ y : B, b y ∈ e.baseSet →
      ContinuousAt (fun y => (⟨b y, sec a y⟩ : TangentBundle (𝓡∂ 4) X)) y := fun a y hy => by
    have h1 : ContinuousAt (fun y : B =>
        e.toOpenPartialHomeomorph.symm (b y, a)) y :=
      (e.toOpenPartialHomeomorph.continuousAt_symm (by rw [e.target_eq]; exact ⟨hy, trivial⟩)).comp
        (hb.continuousAt.prodMk continuousAt_const)
    refine h1.congr ?_
    filter_upwards [hb.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hy)] with z hz
    exact (e.mk_symm hz a).symm
  have hxe : b x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  set a := (e ⟨b x, v⟩).2
  set a' := (e ⟨b x, w⟩).2
  let f : B → Fin n → Fin n → ℂ := fun y =>
    plucker (complexifiedDiff ι (J y) (sec a y)) (complexifiedDiff ι (J y) (sec a' y))
  have hf : ∀ y : B, b y ∈ e.baseSet → ContinuousAt f y := fun y hy => by
    have h1 := continuousAt_complexifiedDiff (J := J) hι (hsec a y hy) (hcont _ _ (hsec a y hy))
    have h2 := continuousAt_complexifiedDiff (J := J) hι (hsec a' y hy) (hcont _ _ (hsec a' y hy))
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => ?_
    exact ((continuousAt_pi.1 h1 i).mul (continuousAt_pi.1 h2 k)).sub
      ((continuousAt_pi.1 h1 k).mul (continuousAt_pi.1 h2 i))
  have hbase : IsOpen (b ⁻¹' e.baseSet : Set B) :=
    e.open_baseSet.preimage hb
  refine ⟨b ⁻¹' e.baseSet ∩ f ⁻¹' {0}ᶜ, sec a, sec a',
    (continuousOn_of_forall_continuousAt fun y hy => hf y hy).isOpen_inter_preimage hbase
      isOpen_compl_singleton, ⟨hxe, ?_⟩, fun y hy => hsec a y hy.1, fun y hy => hsec a' y hy.1,
    fun y hy => hy.2⟩
  change plucker (complexifiedDiff ι (J x) (e.symm (b x) a)) (complexifiedDiff ι (J x) (e.symm (b x) a')) ≠ 0
  rwa [e.symm_apply_apply_mk hxe v, e.symm_apply_apply_mk hxe w]

/-- The family over `X ∖ P` of the images of the tangent spaces. -/
def tangentPlanes (hb : Continuous b) (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x)) :
    PlaneFamily B n where
  plane y := range (complexifiedDiff ι (J y))
  exists_frame x := by
    obtain ⟨U, s, s', hU, hx, hs, hs', h⟩ := exists_frame_fields J hsq hcont hb hι hinj x
    refine ⟨U, hU, hx, fun y => complexifiedDiff ι (J y) (s y), fun y => complexifiedDiff ι (J y) (s' y),
      fun y hy => (continuousAt_complexifiedDiff (J := J) hι (hs y hy) (hcont _ _ (hs y hy))).continuousWithinAt,
      fun y hy => (continuousAt_complexifiedDiff (J := J) hι (hs' y hy) (hcont _ _ (hs' y hy))).continuousWithinAt, fun y hy => ⟨h y hy, ?_⟩⟩
    refine ((bijective_combThrough (hsq y) (h y hy)).2.range_comp (complexifiedDiff ι (J y))).symm.trans ?_
    exact congrArg range (funext fun z => complexifiedDiff_combThrough (hsq y) _ _ z)

end FloerAnalysis

end
