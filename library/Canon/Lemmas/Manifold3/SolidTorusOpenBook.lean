/-
Open books of the open solid torus cut out of the three-sphere by the removal of a circle.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.SphereOpenBook

/-!
# Open books of the open solid torus

The open solid torus is the part of the three-sphere where `z₁` is not zero.  Its core is the
great circle `z₂ = 0`, and for each `k` the direction of `z₂ conj(z₁) ^ k` is the angle of an open
book with the core as binding.  The pages are half-open annuli whose ends turn `k` times.

* `Manifold3.SolidTorusBook.isOpenBook_angle`: these are open books.
-/

open scoped Manifold ContDiff Topology
open Set Metric TopologicalSpace Manifold3.SphereBook

noncomputable section

namespace Manifold3.SolidTorusBook

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The open solid torus. -/
def torus : Opens S3 :=
  ⟨{x | Knot.OpenBook.z₁ (x : E4) ≠ 0}, isOpen_ne_fun
    (Knot.OpenBook.continuous_z₁.comp continuous_subtype_val) continuous_const⟩

/-- A tube about the great circle lies in the solid torus. -/
theorem tubeMap_mem (k : ℤ) (p : ℝ × ℂ) : Knot.SphereTube.tubeMap k p ∈ torus := by
  show Knot.OpenBook.z₁ (Knot.SphereTube.tubeFun k p) ≠ 0
  rw [(z_tubeFun k p).1]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (Knot.SphereTube.rho_pos p).ne'))
    (Complex.exp_ne_zero _)

/-- The great circle lies in the solid torus. -/
theorem greatCircle_mem (i : Fin 1) (t : ℝ) : Knot.SphereTube.greatCircle i t ∈ torus :=
  (Knot.SphereTube.tube 0).core i t ▸ tubeMap_mem 0 (t, 0)

/-- The differential of a map into the solid torus is that of the map into the sphere. -/
theorem mfderiv_into_torus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {f : N → torus} {p : N}
    (hf : MDifferentiableAt J (𝓡 3) f p) :
    ⇑(mfderiv J (𝓡 3) (fun q => (f q : S3)) p) = ⇑(mfderiv J (𝓡 3) f p) := by
  rw [show (fun q => (f q : S3)) = (Subtype.val : torus → S3) ∘ f from rfl,
    mfderiv_comp p ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hf,
    Manifold.mfderiv_opens_subtype_val]
  rfl

/-- The core of the solid torus. -/
def core : Knot.Link (𝓡 3) torus 1 where
  toFun i t := ⟨Knot.SphereTube.greatCircle i t, greatCircle_mem i t⟩
  contMDiff' i t := (ContMDiffAt.subtypeVal_comp_iff torus _ t).1
    (Knot.SphereTube.greatCircle.contMDiff i t)
  periodic' i t := Subtype.ext (Knot.SphereTube.greatCircle.periodic i t)
  mfderiv_ne_zero' i t h := by
    refine Knot.SphereTube.greatCircle.mfderiv_ne_zero i t (DFunLike.coe_injective ?_)
    refine (mfderiv_into_torus (f := fun t => (⟨_, greatCircle_mem i t⟩ : torus))
      (((ContMDiffAt.subtypeVal_comp_iff torus _ t).1
        (Knot.SphereTube.greatCircle.contMDiff i t)).mdifferentiableAt (by simp))).trans ?_
    rw [h]
    rfl
  injective' i j s t h :=
    Knot.SphereTube.greatCircle.injective (congrArg Subtype.val h)

/-- A point lies on the core when its second coordinate vanishes. -/
theorem mem_carrier_core (x : torus) :
    x ∈ core.carrier ↔ Knot.OpenBook.z₂ ((x : S3) : E4) = 0 := by
  rw [← mem_greatCircle_iff]
  simp only [Knot.Link.carrier, mem_iUnion, mem_range]
  exact exists_congr fun i => exists_congr fun t => Subtype.ext_iff

/-- The tube of the core that turns `k` times. -/
def tube (k : ℤ) : Knot.Tube core where
  toFun _ p := ⟨Knot.SphereTube.tubeMap k p, tubeMap_mem k p⟩
  contMDiff' i p := (ContMDiffAt.subtypeVal_comp_iff torus _ p).1
    ((Knot.SphereTube.tube k).contMDiff i p)
  periodic' i t w := Subtype.ext ((Knot.SphereTube.tube k).periodic i t w)
  mfderiv_injective' i p := by
    have h := (Knot.SphereTube.tube k).mfderiv_injective i p
    change Function.Injective (mfderiv _ _ (fun q =>
      ((⟨Knot.SphereTube.tubeMap k q, tubeMap_mem k q⟩ : torus) : S3)) p) at h
    rwa [mfderiv_into_torus (((ContMDiffAt.subtypeVal_comp_iff torus _ p).1
      ((Knot.SphereTube.tube k).contMDiff i p)).mdifferentiableAt (by simp))] at h
  injective' i j s t w w' h := (Knot.SphereTube.tube k).injective (congrArg Subtype.val h)
  core' i t := Subtype.ext ((Knot.SphereTube.tube k).core i t)

/-- The tube keeps the orientation. -/
theorem preservesOrientation_tube (k : ℤ) :
    (tube k).PreservesOrientation ((Manifold.sphereOrientation 3).restrictOpens torus) := by
  intro i p
  exact Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : torus → S3))
    ((Manifold.sphereOrientation 3).restrictOpens_preserves torus _)
    (Knot.SphereTube.preserves_sphereOrientation k i p)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (((tube k).contMDiff_self i).mdifferentiableAt (by simp))

/-- The function whose direction is the angle. -/
def twisted (k : ℕ) (y : E4) : ℂ :=
  Knot.OpenBook.z₂ y * starRingEnd ℂ (Knot.OpenBook.z₁ y) ^ k

/-- The angle. -/
def angle (k : ℕ) (x : torus) : ℂ := direction (twisted k) (x : S3)

/-- The core is the binding of an open book with this angle. -/
theorem isOpenBook_angle (k : ℕ) :
    IsSupportingOpenBook.IsOpenBook ((Manifold.sphereOrientation 3).restrictOpens torus) core
      (angle k) := by
  have hz : ContDiff ℝ ∞ Knot.OpenBook.z₁ ∧ ContDiff ℝ ∞ Knot.OpenBook.z₂ := by
    have h := contDiff_euclidean.1 (contDiff_id (𝕜 := ℝ) (n := ∞) (E := E4))
    exact ⟨(Complex.ofRealCLM.contDiff.comp (h 0)).add
      ((Complex.ofRealCLM.contDiff.comp (h 1)).mul contDiff_const),
      (Complex.ofRealCLM.contDiff.comp (h 2)).add
      ((Complex.ofRealCLM.contDiff.comp (h 3)).mul contDiff_const)⟩
  have hP : ContDiff ℝ ∞ (twisted k) := hz.2.mul
    ((Complex.conjCLE.contDiff.comp hz.1).pow k)
  have hne : ∀ x : torus, x ∉ ⋃ i, range (core i) → twisted k ((x : S3) : E4) ≠ 0 :=
    fun x hx => mul_ne_zero (fun h => hx ((mem_carrier_core x).2 h))
      (pow_ne_zero _ ((map_ne_zero _).2 x.2))
  let T := turn (LinearIsometryEquiv.refl ℝ E4) 0 1
  have hz1 : ∀ s y, Knot.OpenBook.z₁ (T s y) = Knot.OpenBook.z₁ y := fun s y => by
    change Knot.OpenBook.z₁ (rotatePlanes (0 * s) (1 * s) y) = _
    apply Complex.ext <;> simp [rotatePlanes]
  have hPT : ∀ s y, twisted k (T s y) = (Circle.exp s : ℂ) * twisted k y := fun s y => by
    rw [twisted, hz1, twisted, ← mul_assoc]
    congr 1
    change Knot.OpenBook.z₂ (rotatePlanes (0 * s) (1 * s) y) = _
    apply Complex.ext <;>
      simp [rotatePlanes, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im] <;> ring
  have hT := contDiff_turn (LinearIsometryEquiv.refl ℝ E4) 0 1
  have hnorm : ∀ s y, ‖T s y‖ = ‖y‖ := norm_turn _ _ _
  have h0 : ∀ y, T 0 y = y := turn_zero _ _ _
  refine ⟨fun x hx => ⟨(contMDiffAt_direction hP (hne x hx)).comp x
      (contMDiff_subtype_val x), norm_direction (hne x hx), ?_⟩, ?_, tube k,
      preservesOrientation_tube k, fun i t w hw => ?_⟩
  · rw [show angle k = direction (twisted k) ∘ (Subtype.val : torus → S3) from rfl,
      mfderiv_comp x ((contMDiffAt_direction hP (hne x hx)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val]
    exact fun h => mfderiv_direction_ne_zero hP T hT hnorm h0 hPT (hne x hx) h
  · let X : Type := ↥((⋃ i, range (core i))ᶜ)
    let p : X → Circle := fun x =>
      ⟨angle k x.1, mem_sphere_zero_iff_norm.2 (norm_direction (hne x.1 x.2))⟩
    have hp : Continuous p := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
      ((contMDiffAt_direction hP (hne x.1 x.2)).continuousAt.comp
        continuous_subtype_val.continuousAt).comp continuous_subtype_val.continuousAt) _
    let G : ℝ → X → X := fun s x => ⟨⟨⟨T s x.1.1, by
        rw [mem_sphere_zero_iff_norm, hnorm, mem_sphere_zero_iff_norm.1 x.1.1.2]⟩, by
        show Knot.OpenBook.z₁ (T s x.1.1) ≠ 0
        rw [hz1]
        exact x.1.2⟩, fun h => by
        have h' := (mem_carrier_core _).1 h
        refine mul_ne_zero (Circle.coe_ne_zero (Circle.exp s)) (hne x.1 x.2) ?_
        rw [← hPT, twisted]
        exact mul_eq_zero_of_left h' _⟩
    refine ⟨p, fun x => rfl, isFiberBundle_of_flow p hp G ?_
      (fun x => Subtype.ext (Subtype.ext (Subtype.ext (h0 _))))
      (fun s t x => Subtype.ext (Subtype.ext (Subtype.ext (turn_add _ _ _ s t _)))) ?_⟩
    · exact Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
        (hT.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))) _) _) _
    · intro s x
      refine Circle.ext ?_
      show direction (twisted k) (G s x).1.1 = (Circle.exp s : ℂ) * direction (twisted k) x.1.1
      show ((‖twisted k (T s x.1.1)‖)⁻¹ : ℝ) • twisted k (T s x.1.1) = _
      rw [hPT, norm_mul, Circle.norm_coe, one_mul, direction, mul_smul_comm]
  · set c : ℝ := (Knot.SphereTube.rho (t, w))⁻¹ ^ (k + 1)
    have hc : 0 < c := pow_pos (inv_pos.2 (Knot.SphereTube.rho_pos _)) _
    have h : twisted k (Knot.SphereTube.tubeFun k (t, w)) = (c : ℂ) * w := by
      rw [twisted, (z_tubeFun k (t, w)).1, (z_tubeFun k (t, w)).2, map_mul, mul_pow,
        Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_nat_mul, Knot.SphereTube.twist]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [show ((k : ℕ) : ℂ) * ((t : ℂ) * -Complex.I) = -(((k : ℤ) : ℂ) * t * Complex.I) by
        push_cast; ring, Complex.exp_neg]
      field_simp [Complex.exp_ne_zero]
      simp [c]
      ring
    show ((‖twisted k (Knot.SphereTube.tubeFun k (t, w))‖)⁻¹ : ℝ) •
      twisted k (Knot.SphereTube.tubeFun k (t, w)) = _
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 hc.ne']

end Manifold3.SolidTorusBook
