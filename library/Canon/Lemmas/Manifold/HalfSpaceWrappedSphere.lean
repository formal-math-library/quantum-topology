/-
A framed sphere with two double points in the four-dimensional half-space.
-/
import Canon.Lemmas.Manifold.HalfSpaceSphereModel
import Canon.Manifold.ImmersedSurface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The wrapped sphere in the half-space

The round framed sphere is composed with the local diffeomorphism
`(y₀, y₁, y₂, y₃) ↦ (y₀ e^{y₁ y₃}, e^{y₂} cos 4y₃, e^{y₂} sin 4y₃, y₁)` of `ℝ⁴`.  The core
becomes the map `z ↦ (e^{z₀ z₂}, e^{z₁} cos 4z₂, e^{z₁} sin 4z₂, z₀)` of the unit sphere of `ℝ³`:
its sheets wrap around a plane, and those at the heights `±π/4` cross transversely in two points.

## Main statements

* `Manifold.HalfSpace.WrappedSphere.exists_not_injective_core`: a framed immersed sphere in the
  half-space need not have an injective core.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.HalfSpace.WrappedSphere

open SphereModel

attribute [local instance] fact_finrank

/-- The local diffeomorphism wrapping space around a plane. -/
def wrap (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![y 0 * Real.exp (y 1 * y 3), Real.exp (y 2) * Real.cos (4 * y 3),
    Real.exp (y 2) * Real.sin (4 * y 3), y 1]

/-- The wrapped core on space. -/
def coreCoord (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![Real.exp (z 0 * z 2), Real.exp (z 1) * Real.cos (4 * z 2),
    Real.exp (z 1) * Real.sin (4 * z 2), z 0]

theorem contDiff_wrap : ContDiff ℝ ∞ wrap := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [wrap] <;> fun_prop

theorem contDiff_coreCoord : ContDiff ℝ ∞ coreCoord := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [coreCoord] <;> fun_prop

theorem hasFDerivAt_wrap (y : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt wrap (fderiv ℝ wrap y) y :=
  ((contDiff_wrap.differentiable (by simp)) y).hasFDerivAt

theorem hasFDerivAt_coreCoord (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt coreCoord (fderiv ℝ coreCoord z) z :=
  ((contDiff_coreCoord.differentiable (by simp)) z).hasFDerivAt

/-- The coordinates of a derivative are the derivatives of the coordinates. -/
theorem fderiv_apply_coord {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin n)} {f' : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {x : E}
    (hf : HasFDerivAt f f' x) (i : Fin n) {L : E →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun u => f u i) L x) (v : E) : f' v i = L v :=
  congrArg (fun K : E →L[ℝ] ℝ => K v)
    (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hf).unique hL)

/-- The wrapping map is a local diffeomorphism. -/
theorem bijective_fderiv_wrap (y : EuclideanSpace ℝ (Fin 4)) : Bijective (fderiv ℝ wrap y) := by
  have hp : ∀ j : Fin 4, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 4) => u j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) y := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  have hc := fun i {L} hL v => fderiv_apply_coord (hasFDerivAt_wrap y) i (L := L) hL v
  have hinj : Injective (fderiv ℝ wrap y) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hz : ∀ i, fderiv ℝ wrap y v i = 0 := fun i => by rw [hv]; rfl
    have e0 := (hc 0 ((hp 0).mul ((hp 1).mul (hp 3)).exp) v).symm.trans (hz 0)
    have e1 := (hc 1 ((hp 2).exp.mul ((hp 3).const_mul 4).cos) v).symm.trans (hz 1)
    have e2 := (hc 2 ((hp 2).exp.mul ((hp 3).const_mul 4).sin) v).symm.trans (hz 2)
    have e3 := (hc 3 (hp 1) v).symm.trans (hz 3)
    simp at e0 e1 e2 e3
    have hne : Real.exp (y 2) ≠ 0 := (Real.exp_pos _).ne'
    have hs := Real.sin_sq_add_cos_sq (4 * y 3)
    have hv3 : v 3 = 0 := by
      have : Real.exp (y 2) * (4 * v 3) = 0 := by
        linear_combination Real.cos (4 * y 3) * e2 - Real.sin (4 * y 3) * e1 -
          Real.exp (y 2) * (4 * v 3) * hs
      simpa [hne] using this
    have hv2 : v 2 = 0 := by
      have : Real.exp (y 2) * v 2 = 0 := by
        linear_combination Real.cos (4 * y 3) * e1 + Real.sin (4 * y 3) * e2 -
          Real.exp (y 2) * v 2 * hs
      simpa [hne] using this
    have hv0 : v 0 = 0 := by
      rw [e3, hv3] at e0
      simpa [(Real.exp_pos _).ne'] using e0
    ext i
    fin_cases i
    exacts [hv0, e3, hv2, hv3]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ wrap y).toLinearMap) rfl).1 hinj⟩

/-- The wrapped framed sphere. -/
def wrapped (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    EuclideanHalfSpace 4 :=
  (𝓡∂ 4).symm (wrap (coord p))

theorem wrap_coord_zero_pos
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    0 < wrap (coord p) 0 :=
  mul_pos (by rw [coord_zero]; exact Real.exp_pos _) (Real.exp_pos _)

theorem contMDiff_wrapped : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ wrapped :=
  contMDiff_symm_comp (contDiff_wrap.comp_contMDiff contMDiff_coord) fun p =>
    (wrap_coord_zero_pos p).le

theorem bijective_mfderiv_wrapped
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) wrapped p) := by
  have hd := (hasFDerivAt_wrap (coord p)).hasMFDerivAt.comp p
    ((contMDiff_coord p).mdifferentiableAt (by simp)).hasMFDerivAt
  have h := (hasMFDerivWithinAt_univ.1 (hasMFDerivWithinAt_symm_comp
    (hd.hasMFDerivWithinAt (s := univ)) (wrap_coord_zero_pos p).le
    fun q _ => (wrap_coord_zero_pos q).le)).mfderiv
  change Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ((𝓡∂ 4).symm ∘ wrap ∘ coord) p)
  rw [h]
  exact (bijective_fderiv_wrap _).comp (bijective_mfderiv_coord p)

theorem wrapped_core :
    (fun x => wrapped (x, 0)) = (𝓡∂ 4).symm ∘ coreCoord ∘
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) := by
  funext x
  refine congrArg (𝓡∂ 4).symm ?_
  ext i
  fin_cases i <;> simp [wrap, coreCoord, coord, ambientCoord]

/-- The core meets itself only where it says. -/
theorem of_coreCoord_eq {a b : EuclideanSpace ℝ (Fin 3)} (h : coreCoord a = coreCoord b) :
    a 0 = b 0 ∧ a 1 = b 1 ∧ a 0 * a 2 = a 0 * b 2 ∧
      Real.sin (4 * a 2) = Real.sin (4 * b 2) ∧ Real.cos (4 * a 2) = Real.cos (4 * b 2) := by
  have e : ∀ i, coreCoord a i = coreCoord b i := fun i => by rw [h]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [coreCoord] at e0 e1 e2 e3
  have hab : a 1 = b 1 := by
    have := Real.sin_sq_add_cos_sq (4 * a 2)
    have := Real.sin_sq_add_cos_sq (4 * b 2)
    have hsq : Real.exp (a 1) ^ 2 = Real.exp (b 1) ^ 2 := by
      linear_combination (Real.exp (a 1) * Real.cos (4 * a 2) + Real.exp (b 1) * Real.cos (4 * b 2)) *
        e1 + (Real.exp (a 1) * Real.sin (4 * a 2) + Real.exp (b 1) * Real.sin (4 * b 2)) * e2 -
        Real.exp (a 1) ^ 2 * Real.sin_sq_add_cos_sq (4 * a 2) +
        Real.exp (b 1) ^ 2 * Real.sin_sq_add_cos_sq (4 * b 2)
    exact Real.exp_injective ((pow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le two_ne_zero).1 hsq)
  rw [hab] at e1 e2
  exact ⟨e3, hab, e0.trans (by rw [e3]), mul_left_cancel₀ (Real.exp_pos _).ne' e2,
    mul_left_cancel₀ (Real.exp_pos _).ne' e1⟩

theorem norm_sq_three (a : EuclideanSpace ℝ (Fin 3)) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem sin_four_ne_zero : Real.sin 4 ≠ 0 := by
  have h := Real.sin_pos_of_pos_of_lt_pi (x := 4 - Real.pi) (by linarith [Real.pi_lt_four])
    (by linarith [Real.pi_gt_three])
  rw [Real.sin_sub_pi] at h
  linarith

/-- At two points with one image the tangent planes of the core span space. -/
theorem surjective_sumDeriv_core {x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hne : x ≠ y) (h : coreCoord x = coreCoord y) (t : EuclideanSpace ℝ (Fin 4)) :
    ∃ u w : EuclideanSpace ℝ (Fin 3), inner ℝ (x : EuclideanSpace ℝ (Fin 3)) u = 0 ∧
      inner ℝ (y : EuclideanSpace ℝ (Fin 3)) w = 0 ∧
      fderiv ℝ coreCoord x u + fderiv ℝ coreCoord y w = t := by
  obtain ⟨a, ha⟩ := x
  obtain ⟨b, hb⟩ := y
  obtain ⟨h0, h1, h02, hsin, hcos⟩ := of_coreCoord_eq (a := a) (b := b) h
  have hna := norm_sq_three a
  have hnb := norm_sq_three b
  rw [mem_sphere_zero_iff_norm.1 ha] at hna
  rw [mem_sphere_zero_iff_norm.1 hb] at hnb
  rw [← h0, ← h1] at hnb
  have hb2 : b 2 = -(a 2) := by
    have hsq : b 2 ^ 2 = a 2 ^ 2 := by linarith
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_left fun he => hne (Subtype.ext ?_)
    ext i
    fin_cases i
    exacts [h0, h1, he.symm]
  have ha2 : a 2 ≠ 0 := fun he => hne (Subtype.ext (by
    ext i
    fin_cases i
    exacts [h0, h1, by rw [he, neg_zero] at hb2; exact he.trans hb2.symm]))
  have ha0 : a 0 = 0 := by
    rw [hb2] at h02
    exact (mul_eq_zero.1 (show a 0 * a 2 = 0 by linarith)).resolve_right ha2
  have hs : Real.sin (4 * a 2) = 0 := by
    rw [hb2, mul_neg, Real.sin_neg] at hsin
    linarith
  have hc : Real.cos (4 * a 2) ≠ 0 := fun he => by
    have := Real.sin_sq_add_cos_sq (4 * a 2)
    rw [hs, he] at this
    norm_num at this
  have ha1 : a 1 ≠ 0 := fun he => by
    rw [ha0, he] at hna
    rcases sq_eq_one_iff.1 (show a 2 ^ 2 = 1 by linarith) with h2 | h2
    · rw [h2, mul_one] at hs
      exact sin_four_ne_zero hs
    · rw [h2, mul_neg, mul_one, Real.sin_neg] at hs
      exact sin_four_ne_zero (neg_eq_zero.1 hs)
  have key : ∀ (z u : EuclideanSpace ℝ (Fin 3)), z 0 = 0 → Real.sin (4 * z 2) = 0 →
      fderiv ℝ coreCoord z u = WithLp.toLp 2 ![z 2 * u 0, Real.exp (z 1) * Real.cos (4 * z 2) * u 1,
        4 * (Real.exp (z 1) * Real.cos (4 * z 2)) * u 2, u 0] := by
    intro z u hz0 hzs
    have hp : ∀ j : Fin 3, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v j)
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) z := fun j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    have hcd := fun i {L} hL => fderiv_apply_coord (hasFDerivAt_coreCoord z) i (L := L) hL u
    ext i
    fin_cases i
    · exact (hcd 0 ((hp 0).mul (hp 2)).exp).trans (by simp [hz0])
    · exact (hcd 1 ((hp 1).exp.mul ((hp 2).const_mul 4).cos)).trans (by simp [hzs]; ring)
    · exact (hcd 2 ((hp 1).exp.mul ((hp 2).const_mul 4).sin)).trans (by simp [hzs]; ring)
    · exact hcd 3 (hp 0)
  set C := Real.exp (a 1) * Real.cos (4 * a 2) with hC
  have hC0 : C ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' hc
  set A := t 1 / C with hA
  set B := t 2 / (4 * C) with hB
  set k := (B / a 1 - A / a 2) / 2 with hk
  set l := (B / a 1 + A / a 2) / 2 with hl
  refine ⟨WithLp.toLp 2 ![(t 3 + t 0 / a 2) / 2, -(a 2 * k), a 1 * k],
    WithLp.toLp 2 ![(t 3 - t 0 / a 2) / 2, a 2 * l, a 1 * l], ?_, ?_, ?_⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_three, ha0]
    ring
  · simp [PiLp.inner_apply, Fin.sum_univ_three, hb2, ← h0, ← h1, ha0]
    ring
  · rw [key a _ ha0 hs, key b _ (h0 ▸ ha0) (hsin ▸ hs), ← hcos, ← h1, hb2, ← hC]
    ext i
    fin_cases i <;> simp [hk, hl, hA, hB] <;> field_simp <;> ring

theorem val_core_pos (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 ≤ coreCoord (x : EuclideanSpace ℝ (Fin 3)) 0 :=
  (Real.exp_pos _).le

/-- The differential of the core. -/
theorem mfderiv_core (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    mfderiv (𝓡 2) (𝓡∂ 4) (fun x => wrapped (x, 0)) x =
      (fderiv ℝ coreCoord (x : EuclideanSpace ℝ (Fin 3))).comp
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x) := by
  rw [wrapped_core]
  have hι : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x :=
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := 1))
      x).mdifferentiableAt (by simp)
  exact (hasMFDerivWithinAt_univ.1 (hasMFDerivWithinAt_symm_comp
    (((hasFDerivAt_coreCoord _).hasMFDerivAt.comp x hι.hasMFDerivAt).hasMFDerivWithinAt (s := univ))
    (val_core_pos x) fun q _ => val_core_pos q)).mfderiv

theorem coreCoord_eq_of_wrapped_eq {x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : wrapped (x, 0) = wrapped (y, 0)) :
    coreCoord (x : EuclideanSpace ℝ (Fin 3)) = coreCoord y := by
  have h' := congrArg Subtype.val (((congrFun wrapped_core x).symm.trans h).trans
    (congrFun wrapped_core y))
  rwa [comp_apply, comp_apply, comp_apply, comp_apply, val_symm (val_core_pos x),
    val_symm (val_core_pos y)] at h'

/-- The core has only transverse double points. -/
theorem doublePoints_wrapped :
    HasTransverseDoublePointsOn (𝓡 2) (fun x => wrapped (x, 0)) univ := by
  refine ⟨fun p => ?_, fun x _ y _ hne h t => ?_⟩
  · rcases eq_empty_or_nonempty ((univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∩
      (fun x => wrapped (x, 0)) ⁻¹' {p}) with he | ⟨a, -, ha⟩
    · rw [he]
      simp
    · have hsub : ∀ x ∈ (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∩
          (fun x => wrapped (x, 0)) ⁻¹' {p},
          x.1 0 = a.1 0 ∧ x.1 1 = a.1 1 ∧ (x.1 2 = a.1 2 ∨ x.1 2 = -(a.1 2)) := fun x hx => by
        obtain ⟨h0, h1, -⟩ := of_coreCoord_eq
          (coreCoord_eq_of_wrapped_eq (hx.2.trans ha.symm))
        refine ⟨h0, h1, sq_eq_sq_iff_eq_or_eq_neg.1 ?_⟩
        have hx1 := norm_sq_three x.1
        have ha1 := norm_sq_three a.1
        rw [mem_sphere_zero_iff_norm.1 x.2] at hx1
        rw [mem_sphere_zero_iff_norm.1 a.2] at ha1
        rw [h0, h1] at hx1
        linarith
      have hi : InjOn (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => x.1 2)
          ((univ : Set _) ∩ (fun x => wrapped (x, 0)) ⁻¹' {p}) := fun x hx y hy hxy => by
        refine Subtype.ext ?_
        ext i
        fin_cases i
        exacts [(hsub x hx).1.trans (hsub y hy).1.symm, (hsub x hx).2.1.trans (hsub y hy).2.1.symm,
          hxy]
      rw [← hi.encard_image]
      refine le_trans (encard_le_encard (t := {a.1 2, -(a.1 2)}) ?_)
        (le_trans (encard_insert_le _ _) (by rw [encard_singleton]; norm_num))
      rintro _ ⟨x, hx, rfl⟩
      exact (hsub x hx).2.2
  · obtain ⟨u, w, hu, hw, huw⟩ :=
      surjective_sumDeriv_core hne (coreCoord_eq_of_wrapped_eq h) t
    have hr : ∀ (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (u : EuclideanSpace ℝ (Fin 3)),
        inner ℝ (z : EuclideanSpace ℝ (Fin 3)) u = 0 → ∃ v, mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) z v = u := by
      intro z u hzu
      have hm : u ∈ (ℝ ∙ (z : EuclideanSpace ℝ (Fin 3)))ᗮ :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.2 hzu
      rw [← range_mfderiv_coe_sphere (n := 2) z] at hm
      exact hm
    obtain ⟨v₁, hv₁⟩ := hr x u hu
    obtain ⟨v₂, hv₂⟩ := hr y w hw
    refine ⟨(v₁, v₂), ?_⟩
    unfold sumDeriv
    rw [mfderiv_core, mfderiv_core, ← huw, ← hv₁, ← hv₂]
    rfl

/-- A framed immersed sphere in the half-space may have double points. -/
theorem exists_not_injective_core :
    ∃ g : FramedImmersedSphere (EuclideanHalfSpace 4), ¬ Injective g.core := by
  refine ⟨{ toFun := wrapped
            contMDiff := contMDiff_wrapped
            bijective_mfderiv := bijective_mfderiv_wrapped
            mem_interior := fun p => by
              rw [mem_interior_iff]
              show 0 < ((𝓡∂ 4).symm (wrap (coord p))).1 0
              rw [val_symm (wrap_coord_zero_pos p).le]
              exact wrap_coord_zero_pos p
            doublePoints := doublePoints_wrapped }, fun hinj => ?_⟩
  have hπ := Real.pi_pos
  have hlt : 0 ≤ 1 - (Real.pi / 4) ^ 2 := by nlinarith [Real.pi_lt_four]
  let pt : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ =>
    WithLp.toLp 2 ![0, Real.sqrt (1 - (Real.pi / 4) ^ 2), τ]
  have hmem : ∀ τ, τ ^ 2 = (Real.pi / 4) ^ 2 → pt τ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun τ hτ => by
      rw [mem_sphere_zero_iff_norm]
      have h := norm_sq_three (pt τ)
      simp [pt, Real.sq_sqrt hlt, hτ] at h
      rcases h with h | h
      · exact h
      · linarith [norm_nonneg (pt τ)]
  have he : wrapped (⟨pt (Real.pi / 4), hmem _ rfl⟩, 0) =
      wrapped (⟨pt (-(Real.pi / 4)), hmem _ (neg_sq _)⟩, 0) := by
    refine ((congrFun wrapped_core _).trans ?_).trans (congrFun wrapped_core _).symm
    refine congrArg (𝓡∂ 4).symm ?_
    ext i
    have h4 : 4 * (Real.pi / 4) = Real.pi := by ring
    fin_cases i <;> simp [coreCoord, pt, h4]
  have h2 := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => z.1 2) (hinj he)
  simp [pt] at h2
  linarith

end Manifold.HalfSpace.WrappedSphere
