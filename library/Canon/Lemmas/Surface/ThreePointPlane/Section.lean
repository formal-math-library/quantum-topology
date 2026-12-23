/-
Sections of the evaluation at the origin for the twice marked plane.
-/
import Canon.Surface.MappingClassGroup
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Virtual.ThickenedBoundary
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Moving the origin in the plane with two marked points

The plane with the points `-1` and `1` removed is covered by two open sets: the plane slit
downwards from the two points and the plane slit upwards.  Over each of them the evaluation of
diffeomorphisms at `0` has a smooth section, made of three shears that fix `-1` and `1`.

## Main definitions

* `Surface.ThreePointPlane.restGroup o`: the diffeomorphisms that fix `-1` and `1`.
* `Surface.ThreePointPlane.sectionMap σ`: the section over the set of sign `σ`.

## Main results

* `Surface.ThreePointPlane.mem_restGroup_of_family`: the stages of a smooth family of
  diffeomorphisms fixing `-1` and `1` that starts at the identity lie in the group.
-/

open Complex Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.ThreePointPlane

variable (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)

/-- The three marked points. -/
abbrev points : Set ℂ := {-1, 0, 1}

/-- The two points at rest. -/
abbrev restPoints : Set ℂ := {-1, 1}

/-- The orientation-preserving diffeomorphisms of the plane that fix `-1` and `1`. -/
def restGroup : Subgroup (ℂ ≃ₜ ℂ) :=
  diffeoGroup o restPoints ⊓ Homeomorph.fixing restPoints

/-- A point differs from both points at rest if its real part is not `±1`. -/
theorem notMem_restPoints {z : ℂ} (h : z.re ^ 2 ≠ 1) : z ∉ restPoints := by
  rintro (rfl | rfl) <;> simp at h

/-- A complex number with smooth real and imaginary part is smooth. -/
theorem contDiffAt_mk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun q => (⟨f q, g q⟩ : ℂ)) x := by
  rw [show (fun q => (⟨f q, g q⟩ : ℂ)) = fun q => equivRealProdCLM.symm (f q, g q) from
    funext fun q => Complex.ext (by simp) (by simp)]
  exact equivRealProdCLM.symm.contDiff.contDiffAt.comp x (hf.prodMk hg)

/-- The real part is smooth in any smooth argument. -/
@[fun_prop] theorem contDiff_re : ContDiff ℝ ∞ Complex.re := reCLM.contDiff

/-- The imaginary part is smooth in any smooth argument. -/
@[fun_prop] theorem contDiff_im : ContDiff ℝ ∞ Complex.im := imCLM.contDiff

/-- Joint smoothness on `ℝ × ℂ`, as a manifold and as a normed space. -/
theorem contMDiff_prod_iff {F : ℝ × ℂ → ℂ} :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ F ↔ ContDiff ℝ ∞ F := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]

/-- An orientation of the plane is the same at all points. -/
private theorem toFun_eq (x y : ℂ) :
    @Eq (_root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) (o.toFun x) (o.toFun y) := by
  let O : ℂ → _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)) := fun p => o.toFun p
  have hO : IsLocallyConstant O := by
    refine (IsLocallyConstant.iff_eventually_eq O).2 fun p => ?_
    filter_upwards [o.locally_const p] with q hq
    obtain ⟨B, hB, hBo⟩ := hq
    have hv : ∀ v : ℂ, tangentCoordChange 𝓘(ℝ, ℂ) q q q v = v := fun v =>
      tangentCoordChange_self (mem_extChartAt_source q)
    have hBr : B = LinearEquiv.refl ℝ ℂ := LinearEquiv.ext fun v => (hB v).trans (hv v)
    have h1 : _root_.Orientation.map (Fin (Module.finrank ℝ ℂ)) (LinearEquiv.refl ℝ ℂ) (O q) =
        O p := by
      rw [← hBr]
      exact hBo
    rw [_root_.Orientation.map_refl] at h1
    exact h1
  exact hO.apply_eq_of_isPreconnected
    (convex_univ : Convex ℝ (univ : Set ℂ)).isPreconnected (mem_univ x) (mem_univ y)

open Manifold Manifold.Orientation in
/-- The stages of a smooth family of diffeomorphisms of the plane, starting at the identity,
preserve every orientation. -/
theorem preserves_of_family {F : ℝ → ℂ ≃ₜ ℂ} (hF : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2)
    (hF' : ∀ t, ContDiff ℝ ∞ (F t).symm) (h0 : F 0 = 1) (t : ℝ) : o.Preserves o (F t) := by
  have hd : ∀ s, ContDiff ℝ ∞ (F s) := fun s => hF.comp (contDiff_const.prodMk contDiff_id)
  intro x
  -- the differentials are invertible
  have hE : ∀ s, ∃ e : ℂ ≃ₗ[ℝ] ℂ,
      (e : ℂ →ₗ[ℝ] ℂ) = (fderiv ℝ (F s) x : ℂ →ₗ[ℝ] ℂ) := by
    intro s
    have h := ((hF' s).differentiable (by simp) (F s x)).hasFDerivAt.comp x
      ((hd s).differentiable (by simp) x).hasFDerivAt
    have e : ⇑(F s).symm ∘ ⇑(F s) = id := funext (F s).symm_apply_apply
    rw [e] at h
    have hinv := h.unique (hasFDerivAt_id x)
    have inj : Function.Injective (fderiv ℝ (F s) x : ℂ →ₗ[ℝ] ℂ) :=
      Function.LeftInverse.injective (g := fderiv ℝ (F s).symm (F s x))
        fun v => DFunLike.congr_fun hinv v
    exact ⟨LinearEquiv.ofBijective _ ⟨inj, LinearMap.injective_iff_surjective.1 inj⟩,
      LinearMap.ext fun _ => rfl⟩
  -- so their determinants stay positive
  have hD : ContDiff ℝ 0 fun s => fderiv ℝ (F s) x :=
    ContDiff.fderiv (f := fun s z => F s z) hF contDiff_const (by simp)
  have hdet : Continuous fun s => (fderiv ℝ (F s) x).det :=
    ContinuousLinearMap.continuous_det.comp hD.continuous
  have hdet0 : (fderiv ℝ (F 0) x).det = 1 := by
    have e1 : ⇑(1 : ℂ ≃ₜ ℂ) = id := rfl
    rw [h0, e1, fderiv_id]
    exact LinearMap.det_id
  have hne : ∀ s, (fderiv ℝ (F s) x).det ≠ 0 := by
    intro s hs
    obtain ⟨e, he⟩ := hE s
    have hu := e.isUnit_det'.ne_zero
    rw [he] at hu
    exact hu hs
  have hpos : 0 < (fderiv ℝ (F t) x).det := by
    by_contra hneg
    have hU : IsOpen {s : ℝ | (fderiv ℝ (F s) x).det < 0} := isOpen_lt hdet continuous_const
    have hV : IsOpen {s : ℝ | 0 < (fderiv ℝ (F s) x).det} := isOpen_lt continuous_const hdet
    have ht : (fderiv ℝ (F t) x).det < 0 := (not_lt.1 hneg).lt_of_ne (hne t)
    have h1 : 0 < (fderiv ℝ (F 0) x).det := by rw [hdet0]; exact zero_lt_one
    obtain ⟨s, -, hs⟩ := (convex_univ : Convex ℝ (univ : Set ℝ)).isPreconnected _ _ hU hV
      (fun s _ => (hne s).lt_or_gt) ⟨t, mem_univ t, ht⟩ ⟨0, mem_univ 0, h1⟩
    exact lt_asymm (show (fderiv ℝ (F s) x).det < 0 from hs.1) hs.2
  obtain ⟨e, he⟩ := hE t
  have hepos : 0 < LinearMap.det (e : ℂ →ₗ[ℝ] ℂ) := by
    rw [he]
    exact hpos
  have hA : _root_.Orientation.map (Fin (Module.finrank ℝ ℂ)) e (o.toFun x) = o.toFun x :=
    (_root_.Orientation.map_eq_iff_det_pos _ e (Fintype.card_fin _)).2 hepos
  have hB : _root_.Orientation.map (Fin (Module.finrank ℝ ℂ)) (LinearEquiv.refl ℝ ℂ)
      (o.toFun (F t x)) = o.toFun x := by
    rw [_root_.Orientation.map_refl]
    exact toFun_eq o _ _
  have hm : ∀ f : ℂ → ℂ, @Eq (ℂ →L[ℝ] ℂ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) (fderiv ℝ f x) :=
    fun f => mfderiv_eq_fderiv
  have hconj : ∀ v : ℂ, @Eq ℂ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) x (e v))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F t) x v) := by
    intro v
    have a : @Eq ℂ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) x (e v)) (e v) :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => L (e v)) ((hm id).trans fderiv_id)
    have b : @Eq ℂ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F t) x v) (fderiv ℝ (F t) x v) :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (hm (F t))
    have c : e v = fderiv ℝ (F t) x v := LinearMap.congr_fun he v
    exact a.trans (c.trans b.symm)
  have hid : o.PreservesAt o id x := Manifold.Orientation.preservesAt_id o x
  exact CarriesOrientation.of_conj (E := ℂ) (E' := ℂ) e (LinearEquiv.refl ℝ ℂ) hA hB hid hconj

/-- The stages of a smooth family of diffeomorphisms that fix `-1` and `1` and start at the
identity lie in `restGroup o`. -/
theorem mem_restGroup_of_family {F : ℝ → ℂ ≃ₜ ℂ} (hF : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2)
    (hF' : ∀ t, ContDiff ℝ ∞ (F t).symm) (h0 : F 0 = 1)
    (hP : ∀ t, ∀ p ∈ restPoints, F t p = p) (t : ℝ) : F t ∈ restGroup o := by
  refine ⟨⟨⟨⟨?_, (hF' t).contMDiff, preserves_of_family o hF hF' h0 t⟩, ?_⟩, ?_⟩, hP t⟩
  · exact (hF.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  · intro x hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · exact (image_congr (hP t)).trans (image_id' _)

/-- The vertical shear by `c` times a profile that vanishes over the points at rest. -/
def vertical (c : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, z.im + c * (1 - z.re ^ 2)⟩
  invFun z := ⟨z.re, z.im - c * (1 - z.re ^ 2)⟩
  left_inv z := Complex.ext rfl (by simp)
  right_inv z := Complex.ext rfl (by simp)
  continuous_toFun :=
    equivRealProdCLM.symm.continuous.comp (continuous_re.prodMk (by fun_prop))
  continuous_invFun :=
    equivRealProdCLM.symm.continuous.comp (continuous_re.prodMk (by fun_prop))

/-- The horizontal shear by `k` times the height. -/
def horizontal (k : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re + k * z.im, z.im⟩
  invFun z := ⟨z.re - k * z.im, z.im⟩
  left_inv z := Complex.ext (by simp) rfl
  right_inv z := Complex.ext (by simp) rfl
  continuous_toFun :=
    equivRealProdCLM.symm.continuous.comp ((show Continuous fun z : ℂ => z.re + k * z.im by
      fun_prop).prodMk continuous_im)
  continuous_invFun :=
    equivRealProdCLM.symm.continuous.comp ((show Continuous fun z : ℂ => z.re - k * z.im by
      fun_prop).prodMk continuous_im)

/-- The value of a vertical shear. -/
@[simp] theorem vertical_apply (c : ℝ) (z : ℂ) :
    vertical c z = ⟨z.re, z.im + c * (1 - z.re ^ 2)⟩ := rfl

/-- The value of the inverse of a vertical shear. -/
@[simp] theorem vertical_symm_apply (c : ℝ) (z : ℂ) :
    (vertical c).symm z = ⟨z.re, z.im - c * (1 - z.re ^ 2)⟩ := rfl

/-- The value of a horizontal shear. -/
@[simp] theorem horizontal_apply (k : ℝ) (z : ℂ) :
    horizontal k z = ⟨z.re + k * z.im, z.im⟩ := rfl

/-- The value of the inverse of a horizontal shear. -/
@[simp] theorem horizontal_symm_apply (k : ℝ) (z : ℂ) :
    (horizontal k).symm z = ⟨z.re - k * z.im, z.im⟩ := rfl

/-- A vertical shear fixes the points at rest. -/
theorem vertical_mem (c : ℝ) : vertical c ∈ restGroup o := by
  have h := mem_restGroup_of_family o (F := fun t => vertical (t * c)) ?_ (fun t => ?_) ?_ ?_ 1
  · simpa using h
  · simp only [vertical_apply]
    exact contDiff_iff_contDiffAt.2 fun _ => contDiffAt_mk (by fun_prop) (by fun_prop)
  · simp only [funext (vertical_symm_apply (t * c))]
    exact contDiff_iff_contDiffAt.2 fun _ => contDiffAt_mk (by fun_prop) (by fun_prop)
  · ext z; simp
  · rintro t p (rfl | rfl) <;> exact Complex.ext (by simp) (by simp)

/-- A horizontal shear fixes the points at rest. -/
theorem horizontal_mem (k : ℝ) : horizontal k ∈ restGroup o := by
  have h := mem_restGroup_of_family o (F := fun t => horizontal (t * k)) ?_ (fun t => ?_) ?_ ?_ 1
  · simpa using h
  · simp only [horizontal_apply]
    exact contDiff_iff_contDiffAt.2 fun _ => contDiffAt_mk (by fun_prop) (by fun_prop)
  · simp only [funext (horizontal_symm_apply (t * k))]
    exact contDiff_iff_contDiffAt.2 fun _ => contDiffAt_mk (by fun_prop) (by fun_prop)
  · ext z; simp
  · rintro t p (rfl | rfl) <;> exact Complex.ext (by simp) (by simp)

/-- The sign of a set of the cover: `1` for the plane slit downwards, `-1` for the other. -/
def sign (σ : Bool) : ℝ := bif σ then 1 else -1

/-- A sign squares to one. -/
theorem sign_mul_self (σ : Bool) : sign σ * sign σ = 1 := by cases σ <;> norm_num [sign]

/-- The plane without the two half-lines that leave the points at rest against the sign `σ`. -/
def domain (σ : Bool) : Set ℂ := {z | 0 < sign σ * z.im ∨ z.re ^ 2 ≠ 1}

/-- The two sets are open. -/
theorem isOpen_domain (σ : Bool) : IsOpen (domain σ) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_im)).union
    (isOpen_ne_fun (continuous_re.pow 2) continuous_const)

/-- Every point not at rest lies in one of the two sets. -/
theorem exists_mem_domain {z : ℂ} (h : z ∉ restPoints) : ∃ σ, z ∈ domain σ := by
  by_cases hre : z.re ^ 2 = 1
  · have him : z.im ≠ 0 := fun h0 => h <| by
      rcases sq_eq_one_iff.1 hre with h1 | h1
      · exact Or.inr (Complex.ext (by simp [h1]) (by simp [h0]))
      · exact Or.inl (Complex.ext (by simp [h1]) (by simp [h0]))
    rcases him.lt_or_gt with hneg | hpos
    · exact ⟨false, Or.inl (by simp [sign, hneg])⟩
    · exact ⟨true, Or.inl (by simp [sign, hpos])⟩
  · exact ⟨true, Or.inr hre⟩

/-- The height at which a point is passed horizontally to above `z`. -/
def height (σ : Bool) (z : ℂ) : ℝ :=
  (sign σ * z.im + Real.sqrt (z.im ^ 2 + (z.re ^ 2 - 1) ^ 2)) / 2

/-- The radicand of the height is positive on the domain. -/
theorem radicand_pos {σ : Bool} {z : ℂ} (h : z ∈ domain σ) :
    0 < z.im ^ 2 + (z.re ^ 2 - 1) ^ 2 := by
  rcases h with h | h
  · have : z.im ≠ 0 := fun h0 => by simp [h0] at h
    positivity
  · have : z.re ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h
    positivity

/-- The height is positive on the domain. -/
theorem height_pos {σ : Bool} {z : ℂ} (h : z ∈ domain σ) : 0 < height σ z := by
  have hs := Real.sq_sqrt (radicand_pos h).le
  have hn := Real.sqrt_nonneg (z.im ^ 2 + (z.re ^ 2 - 1) ^ 2)
  have h2 : (sign σ * z.im) ^ 2 = z.im ^ 2 := by rw [mul_pow, sq (sign σ), sign_mul_self, one_mul]
  unfold height
  rcases h with h | h
  · linarith
  · have : 0 < (z.re ^ 2 - 1) ^ 2 := by
      have : z.re ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h
      positivity
    have h3 := abs_lt.1 (show |sign σ * z.im| < Real.sqrt (z.im ^ 2 + (z.re ^ 2 - 1) ^ 2) from by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
    linarith [h3.1]

/-- The height is smooth on the domain. -/
theorem contDiffAt_height {σ : Bool} {z : ℂ} (h : z ∈ domain σ) :
    ContDiffAt ℝ ∞ (height σ) z := by
  unfold height
  refine ((contDiffAt_const.mul imCLM.contDiff.contDiffAt).add ?_).div_const _
  refine ContDiffAt.sqrt ?_ (radicand_pos h).ne'
  fun_prop

/-- The section over the domain of sign `σ`: a diffeomorphism of the plane fixing the points at
rest and carrying `0` to `z`. -/
def sectionMap (σ : Bool) (z : ℂ) : ℂ ≃ₜ ℂ :=
  vertical (sign σ * ((z.re ^ 2 - 1) / (4 * height σ z))) *
    horizontal (sign σ * (z.re / height σ z)) * vertical (sign σ * height σ z)

/-- The section at `z` carries `0` to `z`. -/
theorem sectionMap_zero_apply {σ : Bool} {z : ℂ} (h : z ∈ domain σ) : sectionMap σ z 0 = z := by
  have hh := (height_pos h).ne'
  have hs := Real.sq_sqrt (radicand_pos h).le
  refine Complex.ext ?_ ?_
  · simp [sectionMap]
    field_simp
    rw [sq, sign_mul_self, one_mul]
  · simp [sectionMap]
    field_simp
    unfold height
    cases σ <;> simp only [sign, cond_false, cond_true] at hs ⊢ <;> ring_nf at hs ⊢ <;> linarith

/-- The section at `0` is the identity. -/
theorem sectionMap_self_zero (σ : Bool) : sectionMap σ 0 = 1 := by
  ext z
  refine Complex.ext ?_ ?_ <;> simp [sectionMap, height]
  ring

/-- Each value of the section fixes the points at rest. -/
theorem sectionMap_mem (σ : Bool) (z : ℂ) : sectionMap σ z ∈ restGroup o :=
  mul_mem (mul_mem (vertical_mem o _) (horizontal_mem o _)) (vertical_mem o _)

/-- The section is smooth in both arguments over its domain. -/
theorem contDiffAt_sectionMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {σ : Bool}
    {u v : X → ℂ} {x : X} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (h : u x ∈ domain σ) : ContDiffAt ℝ ∞ (fun q => sectionMap σ (u q) (v q)) x := by
  have hh : ContDiffAt ℝ ∞ (fun q => height σ (u q)) x := (contDiffAt_height h).comp x hu
  have hne := (height_pos h).ne'
  simp only [sectionMap, Homeomorph.mul_apply, vertical_apply, horizontal_apply]
  refine contDiffAt_mk ?_ ?_ <;> fun_prop (disch := simpa using hne)

/-- The inverse of the section is smooth in both arguments over its domain. -/
theorem contDiffAt_sectionMap_symm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {σ : Bool}
    {u v : X → ℂ} {x : X} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (h : u x ∈ domain σ) : ContDiffAt ℝ ∞ (fun q => (sectionMap σ (u q)).symm (v q)) x := by
  have hh : ContDiffAt ℝ ∞ (fun q => height σ (u q)) x := (contDiffAt_height h).comp x hu
  have hne := (height_pos h).ne'
  have e : ∀ a b : ℂ ≃ₜ ℂ, ∀ x, (a * b).symm x = b.symm (a.symm x) := fun _ _ _ => rfl
  simp only [sectionMap, e, vertical_symm_apply, horizontal_symm_apply]
  refine contDiffAt_mk ?_ ?_ <;> fun_prop (disch := simpa using hne)

end Surface.ThreePointPlane

end
