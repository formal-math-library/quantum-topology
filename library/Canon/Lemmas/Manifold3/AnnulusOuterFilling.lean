/-
Dehn fillings of the annulus times the circle along its outer boundary torus.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.TopManifold.PlanarDomain
import Canon.Lemmas.Torus.CircleCurve
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Filling the outer boundary torus of an annulus times the circle

The annulus is the set `1/4 ≤ |x| ≤ 2` of the complex plane, and `A × S¹` is the thickened torus.
For coprime integers `α`, `β` the curve `t ↦ (2 t ^ β, t ^ α)` is a slope on its outer boundary
torus `|x| = 2`, and the Dehn filling along it is a solid torus.

* `Manifold3.AnnulusOuterFilling.dir`: the direction `z / |z|` of a complex number.
* `Manifold3.AnnulusOuterFilling.twist`: the embedding
  `(x, w) ↦ ((x/|x|) ^ a w ^ c / (4 |x|), (x/|x|) ^ (-α) w ^ β)` of `A × S¹` into the solid torus
  `D² × S¹`, for `a β + c α = 1`; it turns the annulus inside out and carries the slope to the
  meridian of the solid torus `|z| ≤ 1/8`.
* `Manifold3.AnnulusOuterFilling.isTopologicalManifold_ann_prod_circle`,
  `Manifold3.AnnulusOuterFilling.boundary_ann_prod_circle`: the thickened torus `A × S¹` is a
  three-manifold, and its boundary consists of the tori `|x| = 2` and `|x| = 1/4`.
* `Manifold3.AnnulusOuterFilling.isDehnFilling_outer`: the solid torus `D² × S¹` is the Dehn
  filling of `A × S¹` along the outer torus with the slope `t ↦ (2 t ^ β, t ^ α)`.
* `Manifold3.isDehnFilling_congr_set`: a Dehn filling of `S × S¹`, for a subset `S` of the plane,
  does not depend on the expression of the set `S`.
-/

namespace Manifold3

open Set Metric Topology

section Congr

variable {ι : Type*} [Finite ι] {M : Type*} [TopologicalSpace M]

/-- The Dehn fillings of `S × S¹`, for a subset `S` of the complex plane, do not depend on the
expression of the set `S`: if `S = S'`, the tori have the same points and the curves the same
coordinates, then the fillings are the same spaces. -/
theorem isDehnFilling_congr_set {S S' : Set ℂ} (h : S = S') {T : ι → Set (S × Circle)}
    {c : ι → Circle → S × Circle} {T' : ι → Set (S' × Circle)} {c' : ι → Circle → S' × Circle}
    (hT : ∀ i (x : S × Circle) (x' : S' × Circle), (x'.1 : ℂ) = x.1 → x'.2 = x.2 →
      (x ∈ T i ↔ x' ∈ T' i))
    (hc : ∀ i u, ((c' i u).1 : ℂ) = (c i u).1 ∧ (c' i u).2 = (c i u).2) :
    IsDehnFilling (S × Circle) T c M ↔ IsDehnFilling (S' × Circle) T' c' M := by
  subst h
  have hT' : T = T' := by
    funext i
    ext x
    exact hT i x x rfl rfl
  have hc' : c = c' := by
    funext i u
    exact (Prod.ext (Subtype.ext (hc i u).1) (hc i u).2).symm
  rw [hT', hc']

end Congr

namespace AnnulusOuterFilling

/-- The direction `z / |z|` of a non-zero complex number `z`, a point of the unit circle; the
direction of `0` is set to `1`. -/
noncomputable def dir (z : ℂ) : Circle :=
  if h : z = 0 then 1 else
    ⟨z / ‖z‖, by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]⟩

theorem coe_dir {z : ℂ} (hz : z ≠ 0) : (dir z : ℂ) = z / ‖z‖ := by
  simp [dir, hz]

theorem norm_mul_coe_dir {z : ℂ} (hz : z ≠ 0) : (‖z‖ : ℂ) * (dir z : ℂ) = z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [coe_dir hz]
  field_simp

/-- The direction of a positive multiple of a point of the unit circle is that point. -/
theorem dir_mul_coe {r : ℝ} (hr : 0 < r) (u : Circle) : dir ((r : ℂ) * (u : ℂ)) = u := by
  have h0 : (r : ℂ) * (u : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') u.coe_ne_zero
  apply Circle.coe_injective
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [coe_dir h0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one,
    mul_div_assoc, mul_comm, div_mul_cancel₀ _ hr']

theorem continuous_dir_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) : Continuous fun x => dir (f x) := by
  have hc : Continuous fun x => (dir (f x) : ℂ) := by
    have h : (fun x => (dir (f x) : ℂ)) = fun x => f x / (‖f x‖ : ℂ) :=
      funext fun x => coe_dir (h0 x)
    rw [h]
    exact hf.div (Complex.continuous_ofReal.comp hf.norm)
      fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))
  exact continuous_induced_rng.2 hc

/-- The annulus `1/4 ≤ |x| ≤ 2` of the complex plane. -/
abbrev Ann : Set ℂ := closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)

theorem norm_le (x : Ann) : ‖(x : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 x.2.1

theorem le_norm (x : Ann) : 1 / 4 ≤ ‖(x : ℂ)‖ := by
  have h := x.2.2
  rw [mem_ball_zero_iff, not_lt] at h
  exact h

theorem ne_zero (x : Ann) : (x : ℂ) ≠ 0 := by
  intro h
  have := le_norm x
  rw [h, norm_zero] at this
  norm_num at this

instance : CompactSpace Ann :=
  isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : ℂ) 2).diff isOpen_ball)

/-- The annulus as a closed disc with one round hole. -/
theorem mem_ann_iff (z : ℂ) :
    z ∈ Ann ↔ ‖z - 0‖ ≤ 2 ∧ ∀ _ : Unit, (1 / 4 : ℝ) ≤ ‖z - 0‖ := by
  simp

/-- The annulus times the circle is a three-manifold with boundary. -/
theorem isTopologicalManifold_ann_prod_circle :
    TopManifold.IsTopologicalManifold 3 (Ann × Circle) :=
  TopManifold.isTopologicalManifold_prod_circle_of_roundHoles (b := fun _ : Unit => (0 : ℂ))
    (r := fun _ => 1 / 4) two_pos (fun _ => by norm_num) mem_ann_iff (fun _ => by norm_num)
    fun j k hjk => absurd (Subsingleton.elim j k) hjk

/-- The boundary of the annulus times the circle consists of the outer torus `|x| = 2` and the
inner torus `|x| = 1/4`. -/
theorem boundary_ann_prod_circle :
    TopManifold.boundary 3 (Ann × Circle) =
      {x | ‖(x.1 : ℂ)‖ = 2 ∨ ‖(x.1 : ℂ)‖ = 1 / 4} := by
  rw [TopManifold.boundary_prod_circle_of_roundHoles (b := fun _ : Unit => (0 : ℂ))
    (r := fun _ => 1 / 4) two_pos (fun _ => by norm_num) mem_ann_iff (fun _ => by norm_num)
    fun j k hjk => absurd (Subsingleton.elim j k) hjk]
  ext x
  simp

instance : CompactSpace (closedBall (0 : ℂ) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)

/-- The embedding `(x, w) ↦ ((x/|x|) ^ a w ^ c / (4 |x|), (x/|x|) ^ (-α) w ^ β)` of the annulus
times the circle into the solid torus. -/
noncomputable def twist (a c α β : ℤ) (x : Ann × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨(((4 * ‖(x.1 : ℂ)‖)⁻¹ : ℝ) : ℂ) * ((dir x.1 ^ a * x.2 ^ c : Circle) : ℂ), by
      have h := le_norm x.1
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith)⟩,
    dir x.1 ^ (-α) * x.2 ^ β)

theorem norm_twist_fst (a c α β : ℤ) (x : Ann × Circle) :
    ‖((twist a c α β x).1 : ℂ)‖ = (4 * ‖(x.1 : ℂ)‖)⁻¹ := by
  show ‖(((4 * ‖(x.1 : ℂ)‖)⁻¹ : ℝ) : ℂ) * ((dir x.1 ^ a * x.2 ^ c : Circle) : ℂ)‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem continuous_twist (a c α β : ℤ) : Continuous (twist a c α β) := by
  have hd : Continuous fun x : Ann × Circle => dir (x.1 : ℂ) :=
    continuous_dir_comp (by fun_prop) fun x => ne_zero x.1
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
  · refine Continuous.mul (Complex.continuous_ofReal.comp ?_) ?_
    · refine Continuous.inv₀ (by fun_prop) fun x => ?_
      have := le_norm x.1
      positivity
    · exact continuous_subtype_val.comp ((hd.zpow a).mul ((continuous_snd).zpow c))
  · exact (hd.zpow (-α)).mul ((continuous_snd).zpow β)

theorem twist_injective {a c α β : ℤ} (h : a * β + c * α = 1) :
    Function.Injective (twist a c α β) := by
  intro x y hxy
  have h1 : ((twist a c α β x).1 : ℂ) = (twist a c α β y).1 :=
    congrArg (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ)) hxy
  have h2 : (twist a c α β x).2 = (twist a c α β y).2 := congrArg Prod.snd hxy
  have hx := le_norm x.1
  have hy := le_norm y.1
  have hn : ‖(x.1 : ℂ)‖ = ‖(y.1 : ℂ)‖ := by
    have h3 := congrArg norm h1
    rw [norm_twist_fst, norm_twist_fst] at h3
    have h4 := inv_injective h3
    linarith
  have h3 : dir x.1 ^ a * x.2 ^ c = dir y.1 ^ a * y.2 ^ c := by
    apply Circle.coe_injective
    have h5 : (((4 * ‖(x.1 : ℂ)‖)⁻¹ : ℝ) : ℂ) * ((dir x.1 ^ a * x.2 ^ c : Circle) : ℂ) =
        (((4 * ‖(y.1 : ℂ)‖)⁻¹ : ℝ) : ℂ) * ((dir y.1 ^ a * y.2 ^ c : Circle) : ℂ) := h1
    rw [hn] at h5
    have h6 : (((4 * ‖(y.1 : ℂ)‖)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (inv_ne_zero (by positivity))
    exact mul_left_cancel₀ h6 h5
  have h4 : dir x.1 ^ (-α) * x.2 ^ β = dir y.1 ^ (-α) * y.2 ^ β := h2
  have hd : dir (x.1 : ℂ) = dir (y.1 : ℂ) := by
    rw [← Torus.unimodular_fst h (dir x.1) x.2, ← Torus.unimodular_fst h (dir y.1) y.2, h3, h4]
  have hw : x.2 = y.2 := by
    rw [← Torus.unimodular_snd h (dir x.1) x.2, ← Torus.unimodular_snd h (dir y.1) y.2, h3, h4]
  refine Prod.ext (Subtype.ext ?_) hw
  rw [← norm_mul_coe_dir (ne_zero x.1), ← norm_mul_coe_dir (ne_zero y.1), hn, hd]

theorem range_twist {a c α β : ℤ} (h : a * β + c * α = 1) :
    range (twist a c α β) = {y | 1 / 8 ≤ ‖(y.1 : ℂ)‖} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have h1 := le_norm x.1
    have h2 := norm_le x.1
    show 1 / 8 ≤ ‖((twist a c α β x).1 : ℂ)‖
    rw [norm_twist_fst, one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  · intro hy
    have hy' : 1 / 8 ≤ ‖(y.1 : ℂ)‖ := hy
    have hy1 : ‖(y.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.1.2
    have hy0 : (y.1 : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hy'
      norm_num at hy'
    have hr0 : (0 : ℝ) < (4 * ‖(y.1 : ℂ)‖)⁻¹ := by positivity
    have hr1 : 1 / 4 ≤ (4 * ‖(y.1 : ℂ)‖)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have hr2 : (4 * ‖(y.1 : ℂ)‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have hnorm : ‖(((4 * ‖(y.1 : ℂ)‖)⁻¹ : ℝ) : ℂ) *
        ((dir (y.1 : ℂ) ^ β * y.2 ^ (-c) : Circle) : ℂ)‖ = (4 * ‖(y.1 : ℂ)‖)⁻¹ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    let x : Ann := ⟨(((4 * ‖(y.1 : ℂ)‖)⁻¹ : ℝ) : ℂ) *
        ((dir (y.1 : ℂ) ^ β * y.2 ^ (-c) : Circle) : ℂ), by
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, hnorm]
        exact hr2
      · rw [mem_ball_zero_iff, hnorm, not_lt]
        exact hr1⟩
    have hxn : ‖(x : ℂ)‖ = (4 * ‖(y.1 : ℂ)‖)⁻¹ := hnorm
    have hxd : dir (x : ℂ) = dir (y.1 : ℂ) ^ β * y.2 ^ (-c) := dir_mul_coe hr0 _
    refine ⟨(x, dir (y.1 : ℂ) ^ α * y.2 ^ a), Prod.ext (Subtype.ext ?_) ?_⟩
    · show (((4 * ‖(x : ℂ)‖)⁻¹ : ℝ) : ℂ) *
        ((dir (x : ℂ) ^ a * (dir (y.1 : ℂ) ^ α * y.2 ^ a) ^ c : Circle) : ℂ) = (y.1 : ℂ)
      rw [hxd, Torus.unimodular_inv_fst h, hxn, mul_inv, inv_inv, ← mul_assoc,
        inv_mul_cancel₀ (by norm_num), one_mul]
      exact norm_mul_coe_dir hy0
    · show dir (x : ℂ) ^ (-α) * (dir (y.1 : ℂ) ^ α * y.2 ^ a) ^ β = y.2
      rw [hxd, Torus.unimodular_inv_snd h]

/-- The solid torus `|z| ≤ 1/8` inside the solid torus `D² × S¹`, as the image of
`(z, w) ↦ (z / 8, w)`. -/
noncomputable def core (x : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨(x.1 : ℂ) / 8, by
      have h := mem_closedBall_zero_iff.1 x.1.2
      rw [mem_closedBall_zero_iff, norm_div]
      norm_num
      linarith⟩, x.2)

theorem norm_core_fst (x : closedBall (0 : ℂ) 1 × Circle) :
    ‖((core x).1 : ℂ)‖ = ‖(x.1 : ℂ)‖ / 8 := by
  show ‖(x.1 : ℂ) / 8‖ = _
  rw [norm_div]
  norm_num

theorem continuous_core : Continuous core := by
  unfold core
  fun_prop

theorem core_injective : Function.Injective core := by
  intro x y hxy
  have h1 : (x.1 : ℂ) / 8 = (y.1 : ℂ) / 8 :=
    congrArg (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ)) hxy
  have h2 : (core x).2 = (core y).2 := congrArg Prod.snd hxy
  refine Prod.ext (Subtype.ext ?_) h2
  have h8 : (8 : ℂ) ≠ 0 := by norm_num
  field_simp at h1
  exact h1

theorem range_core : range core = {y | ‖(y.1 : ℂ)‖ ≤ 1 / 8} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have h := mem_closedBall_zero_iff.1 x.1.2
    show ‖((core x).1 : ℂ)‖ ≤ 1 / 8
    rw [norm_core_fst]
    linarith
  · intro hy
    have hy' : ‖(y.1 : ℂ)‖ ≤ 1 / 8 := hy
    refine ⟨(⟨8 * (y.1 : ℂ), ?_⟩, y.2), Prod.ext (Subtype.ext ?_) rfl⟩
    · rw [mem_closedBall_zero_iff, norm_mul]
      norm_num
      linarith
    · show 8 * (y.1 : ℂ) / 8 = (y.1 : ℂ)
      field_simp

/-- **Filling the outer torus.** For `a β + c α = 1`, the solid torus `D² × S¹` is the Dehn
filling of the annulus times the circle along its outer boundary torus `|x| = 2` with slope a
curve `γ` with the coordinates `t ↦ (2 t ^ β, t ^ α)`. -/
theorem isDehnFilling_outer {a c α β : ℤ} (h : a * β + c * α = 1) (γ : Circle → Ann × Circle)
    (hγ : ∀ t, ((γ t).1 : ℂ) = 2 * ((t ^ β : Circle) : ℂ) ∧ (γ t).2 = t ^ α) :
    IsDehnFilling (Ann × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 2}) (fun _ => γ)
      (closedBall (0 : ℂ) 1 × Circle) := by
  have himg : twist a c α β '' {x | ‖(x.1 : ℂ)‖ = 2} = {y | ‖(y.1 : ℂ)‖ = 1 / 8} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ‖(x.1 : ℂ)‖ = 2 := hx
      show ‖((twist a c α β x).1 : ℂ)‖ = 1 / 8
      rw [norm_twist_fst, hx']
      norm_num
    · intro hy
      have hy' : ‖(y.1 : ℂ)‖ = 1 / 8 := hy
      have hmem : y ∈ range (twist a c α β) := by
        rw [range_twist h]
        exact hy'.ge
      obtain ⟨x, rfl⟩ := hmem
      refine ⟨x, ?_, rfl⟩
      rw [norm_twist_fst] at hy'
      have h1 := le_norm x.1
      show ‖(x.1 : ℂ)‖ = 2
      have h2 : 4 * ‖(x.1 : ℂ)‖ = 8 := by
        have := inv_injective (hy'.trans (by norm_num : (1 / 8 : ℝ) = (8 : ℝ)⁻¹))
        exact this
      linarith
  refine IsDehnFillingVia.isDehnFilling_of_subset_boundary (j := twist a c α β)
    ⟨fun _ => core, (continuous_twist a c α β).isClosedEmbedding (twist_injective h),
    fun _ => continuous_core.isClosedEmbedding core_injective,
    fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_, fun _ u => ?_⟩
    isTopologicalManifold_ann_prod_circle
    (fun _ x hx => by rw [boundary_ann_prod_circle]; exact Or.inl hx)
  · rw [iUnion_const, range_twist h, range_core]
    ext y
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  · rw [range_twist h, range_core, himg]
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hy => le_antisymm hy.2 hy.1, fun hy => ⟨hy.ge, hy.le⟩⟩
  · rw [himg]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ‖(x.1 : ℂ)‖ = 1 := hx
      show ‖((core x).1 : ℂ)‖ = 1 / 8
      rw [norm_core_fst, hx']
    · intro hy
      have hy' : ‖(y.1 : ℂ)‖ = 1 / 8 := hy
      have hmem : y ∈ range core := by
        rw [range_core]
        exact hy'.le
      obtain ⟨x, rfl⟩ := hmem
      refine ⟨x, ?_, rfl⟩
      rw [norm_core_fst] at hy'
      show ‖(x.1 : ℂ)‖ = 1
      linarith
  · obtain ⟨h1, h2⟩ := hγ u
    have hdir : dir ((γ u).1 : ℂ) = u ^ β := by
      rw [h1]
      exact_mod_cast dir_mul_coe (by norm_num : (0 : ℝ) < 2) (u ^ β)
    have hn : ‖((γ u).1 : ℂ)‖ = 2 := by
      rw [h1, norm_mul, Circle.norm_coe]
      norm_num
    refine Prod.ext (Subtype.ext ?_) ?_
    · show (u : ℂ) / 8 = (((4 * ‖((γ u).1 : ℂ)‖)⁻¹ : ℝ) : ℂ) *
        ((dir ((γ u).1 : ℂ) ^ a * (γ u).2 ^ c : Circle) : ℂ)
      have hu : (u ^ β) ^ a * (u ^ α) ^ c = u := by
        rw [← zpow_mul, ← zpow_mul, ← zpow_add]
        have : β * a + α * c = 1 := by linarith
        rw [this, zpow_one]
      rw [hdir, h2, hn, hu]
      push_cast
      ring
    · show (1 : Circle) = dir ((γ u).1 : ℂ) ^ (-α) * (γ u).2 ^ β
      rw [hdir, h2, ← zpow_mul, ← zpow_mul, ← zpow_add]
      have : β * -α + α * β = 0 := by ring
      rw [this, zpow_zero]

end AnnulusOuterFilling

end Manifold3
