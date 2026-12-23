/-
Tests for the Thurston seminorm, the dual unit ball and fibred faces.
-/
import Canon.Analysis.Convex.SeminormFace.Sanity
import Canon.Lemmas.CircleFibration.NormLowerBound
import Canon.Lemmas.Convexity.IntegralSeminorm
import Canon.Lemmas.GroupTheory.HomLattice
import Canon.Lemmas.CircleFibration.SmoothTorus
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Manifold.FibreOrientation
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.StandardHalfTurn
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Topology.CircleClass
import Canon.Manifold3.ConditionStar.Witnesses.Transport
import Canon.Manifold3.Models.CircleProduct
import Canon.Manifold3.SmoothlyFibred.Sanity
import Canon.Manifold3.RealClass.Sanity
import Canon.Manifold3.ThurstonNormOfHom.Sanity
import Canon.Manifold3.ThurstonSeminorm
import Canon.Lemmas.Manifold3.HalfTurnBundle

/-!
# Tests for `Manifold3.IsThurstonSeminorm`, `Manifold3.dualUnitBall`, `Manifold3.IsFibredFace`

* Properties: a Thurston seminorm takes natural values on integral classes and `|r| x(φ)` on
  their real multiples, and there is at most one when `π₁` is finitely generated; on a class that
  fibres with fibre of genus `g` with `n` boundary circles it is `-χ` of the fibre when that is
  positive and `0` otherwise, so `2 g - 1` for one boundary circle and `0` for a torus; on
  `S¹ × Σ_g` it is `n (2 g - 2)` on `n` times the projection class.
* The solid torus: its Thurston seminorm is zero, with no faces, and its dual ball is `{0}`; the
  absolute value of the coordinate of `H¹ = ℝ` is none, has a top-dimensional face with the fibred
  class in the open cone over it, and no fibred face; its dual ball contains the class of the
  core but not its double.
* The dual ball is that of the dual norm, for that coordinate a segment; a face is fibred
  exactly when its negative is.
* For the Thurston seminorm a fibred face is a top-dimensional face with `φ / x(φ)` in its
  relative interior for a fibred class `φ`.
* The half-turn bundle, the mapping torus of the half turn of `Σ_g`, has `H¹ = ℝ`, Thurston
  seminorm `(2 g - 2) |a|`, and for `g ≥ 2` the fibred faces `± φ / (2 g - 2)`, `φ` the projection
  class; for `g = 2` a fibred class lies in the cone over the face, and no integral class lies
  in the face.  Twice that seminorm is none and has no fibred face, and next to a three-sphere the
  bundle has no fibred face.
* The circle has no Thurston seminorm.
-/

namespace Manifold3.ThurstonSeminormSanity

open scoped TensorProduct Manifold ContDiff
open Set

universe u

section General

variable {N : Type u} [TopologicalSpace N] {x₀ : N}
  {p q : Seminorm ℝ (RealFirstCohomology N x₀)}

/-- Property.  A Thurston seminorm has the value `|r| x(φ)` at `r` times the class `φ`. -/
theorem apply_smul_realClass (h : IsThurstonSeminorm p) (r : ℝ)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) {m : ℕ} (hm : thurstonNormOfHom φ = m) :
    p (r • realClass φ) = |r| * m := by
  obtain ⟨k, hk, hp⟩ := h φ
  obtain rfl : k = m := by exact_mod_cast hk.symm.trans hm
  rw [map_smul_eq_mul, hp, Real.norm_eq_abs]

/-- Property.  Two Thurston seminorms agree on the multiples of integral classes. -/
theorem apply_smul_realClass_eq (hp : IsThurstonSeminorm p) (hq : IsThurstonSeminorm q) (r : ℝ)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    p (r • realClass φ) = q (r • realClass φ) := by
  obtain ⟨m, hm, -⟩ := hp φ
  rw [apply_smul_realClass hp r φ hm, apply_smul_realClass hq r φ hm]

/-- Property.  A Thurston seminorm exists only when all norms are finite. -/
theorem thurstonNormOfHom_ne_top (h : IsThurstonSeminorm p)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) : thurstonNormOfHom φ ≠ ⊤ := by
  obtain ⟨m, hm, -⟩ := h φ
  simp [hm]

/-- Property.  With finitely generated fundamental group the extension is unique: two Thurston
seminorms are equal, as the integral classes are a full lattice. -/
theorem eq_of_isThurstonSeminorm [Group.FG (FundamentalGroup N x₀)] (hp : IsThurstonSeminorm p)
    (hq : IsThurstonSeminorm q) : p = q := by
  have hA : AddGroup.FG (Additive (Abelianization (FundamentalGroup N x₀))) :=
    have := Group.fg_of_surjective (f := Abelianization.of (G := FundamentalGroup N x₀))
      fun c => QuotientGroup.mk_surjective c
    inferInstance
  obtain ⟨n, b, hb⟩ :=
    AddMonoidHom.exists_basis_realPart (Additive (Abelianization (FundamentalGroup N x₀)))
  let e : (Additive (Abelianization (FundamentalGroup N x₀)) →+ ℝ) ≃ₗ[ℝ]
      RealFirstCohomology N x₀ :=
    { toFun := fun w => w.comp (MonoidHom.toAdditive Abelianization.of)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := abelianEval
      left_inv := fun w => AddMonoidHom.ext fun c => by
        obtain ⟨g, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
          QuotientGroup.mk_surjective c.toMul
        simp [abelianEval]
      right_inv := fun v => AddMonoidHom.ext fun c => by simp [abelianEval] }
  refine Seminorm.eq_of_eqOn_span_int (b.map e) fun z hz => ?_
  obtain ⟨φ, rfl⟩ : z ∈ Set.range (realClass (X := N) (x₀ := x₀)) := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨φ, hφ⟩ : b i ∈ Set.range fun φ : _ →+ ℤ => (Int.castAddHom ℝ).comp φ := by
        rw [hb]
        exact Submodule.subset_span ⟨i, rfl⟩
      exact ⟨AddMonoidHom.toMultiplicativeRight
        (φ.comp (MonoidHom.toAdditive Abelianization.of)), by
          rw [Module.Basis.map_apply, ← hφ]
          rfl⟩
    | zero => exact ⟨1, RealClassSanity.realClass_one⟩
    | add x y _ _ hx hy =>
      obtain ⟨φ, rfl⟩ := hx
      obtain ⟨ψ, rfl⟩ := hy
      exact ⟨φ * ψ, RealClassSanity.realClass_mul φ ψ⟩
    | smul k x _ hx =>
      obtain ⟨φ, rfl⟩ := hx
      exact ⟨φ ^ k, by rw [RealClassSanity.realClass_zpow, Int.cast_smul_eq_zsmul]⟩
  obtain ⟨m, hm, h1⟩ := hp φ
  obtain ⟨k, hk, h2⟩ := hq φ
  obtain rfl : k = m := by exact_mod_cast hk.symm.trans hm
  rw [h1, h2]

/-- Non-example.  Twice a Thurston seminorm is none, unless the norm is identically zero. -/
theorem not_isThurstonSeminorm_add_self (h : IsThurstonSeminorm p)
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : thurstonNormOfHom φ ≠ 0) :
    ¬ IsThurstonSeminorm (p + p) := fun h2 => by
  obtain ⟨m, hm, hp⟩ := h φ
  obtain ⟨k, hk, hk'⟩ := h2 φ
  obtain rfl : k = m := by exact_mod_cast hk.symm.trans hm
  rw [add_apply, hp] at hk'
  have : k = 0 := by
    have : (k : ℝ) = 0 := by linarith
    exact_mod_cast this
  subst this
  exact hφ (by simpa using hm)

/-- Property.  The dual unit ball contains `0`. -/
theorem zero_mem_dualUnitBall : (0 : RealFirstHomology N x₀) ∈ dualUnitBall p := fun v _ => by
  simp

/-- Property.  The dual unit ball is symmetric. -/
theorem neg_mem_dualUnitBall {β : RealFirstHomology N x₀} (h : β ∈ dualUnitBall p) :
    -β ∈ dualUnitBall p := fun v hv => by
  have := h (-v) (by simpa [Seminorm.mem_closedBall_zero] using hv)
  simpa using this

/-- Property.  The dual unit ball is convex. -/
theorem convex_dualUnitBall : Convex ℝ (dualUnitBall p) := by
  intro a ha b hb s t hs ht hst v hv
  have h1 := mul_le_mul_of_nonneg_left (ha v hv) hs
  have h2 := mul_le_mul_of_nonneg_left (hb v hv) ht
  simp only [map_add, map_smul, smul_eq_mul]
  linarith

/-- Property.  A class of the dual unit ball annihilates the null space of the seminorm. -/
theorem kroneckerPairing_eq_zero_of_mem_dualUnitBall {β : RealFirstHomology N x₀}
    (h : β ∈ dualUnitBall p) {v : RealFirstCohomology N x₀} (hv : p v = 0) :
    kroneckerPairing v β = 0 := by
  by_contra hne
  have := h ((2 / kroneckerPairing v β) • v)
    (by simp [map_smul_eq_mul, hv])
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hne] at this
  linarith

/-- Link.  The dual unit ball is the set of classes in the annihilator of the null space whose
values on the unit ball are at most `1`. -/
theorem dualUnitBall_eq_annihilator :
    dualUnitBall p = {β | (∀ v, p v = 0 → kroneckerPairing v β = 0) ∧
      ∀ v ∈ p.closedBall 0 1, kroneckerPairing v β ≤ 1} :=
  Set.ext fun _ => ⟨fun h => ⟨fun _ => kroneckerPairing_eq_zero_of_mem_dualUnitBall h, h⟩,
    fun h => h.2⟩

/-- Link.  The dual unit ball consists of the classes that pair with every `v` to at most `p v`
in absolute value: those of dual norm at most `1`. -/
theorem mem_dualUnitBall_iff {β : RealFirstHomology N x₀} :
    β ∈ dualUnitBall p ↔ ∀ v, |kroneckerPairing v β| ≤ p v := by
  refine ⟨fun h v => ?_, fun h v hv =>
    (le_abs_self _).trans ((h v).trans (p.mem_closedBall_zero.1 hv))⟩
  rcases (apply_nonneg p v).eq_or_lt' with hv | hv
  · rw [kroneckerPairing_eq_zero_of_mem_dualUnitBall h hv, abs_zero]
    exact apply_nonneg p v
  · have key : ∀ w, p w = p v → kroneckerPairing w β ≤ p v := fun w hw => by
      have := h ((p v)⁻¹ • w) (by
        rw [Seminorm.mem_closedBall_zero, map_smul_eq_mul, hw,
          Real.norm_of_nonneg (inv_nonneg.2 hv.le), inv_mul_cancel₀ hv.ne'])
      rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hv, mul_one] at this
    have h2 := key (-v) (map_neg_eq_map p v)
    rw [map_neg, LinearMap.neg_apply] at h2
    exact abs_le.2 ⟨by linarith, key v rfl⟩

/-- Value.  The dual ball of the zero seminorm is `{0}`. -/
theorem dualUnitBall_zero : dualUnitBall (0 : Seminorm ℝ (RealFirstCohomology N x₀)) = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨zero_mem_dualUnitBall, fun β hβ => ?_⟩
  exact RealClassSanity.eq_zero_of_forall_kroneckerPairing_eq_zero β fun v =>
    kroneckerPairing_eq_zero_of_mem_dualUnitBall hβ (by simp)

end General

section Fibred

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}
  {p : Seminorm ℝ (RealFirstCohomology N x₀)}

/-- Property.  A fibred face is a face of the ball. -/
theorem isUnitBallFace_of_isFibredFace {F : Set (RealFirstCohomology N x₀)}
    (h : IsFibredFace p F) : p.IsUnitBallFace F := h.2.2.1.1

/-- Property.  The negative of a fibred face is fibred. -/
theorem isFibredFace_neg {F : Set (RealFirstCohomology N x₀)} (h : IsFibredFace p F) :
    IsFibredFace p (-F) := by
  obtain ⟨hp, ho, hF, φ, hφ, hm⟩ := h
  refine ⟨hp, ho, Seminorm.SeminormFaceSanity.isTopDimensionalFace_neg hF, φ⁻¹,
    SmoothlyFibredSanity.isSmoothlyFibred_inv hφ, ?_⟩
  rw [Seminorm.SeminormFaceSanity.openConeOver_neg, Set.mem_neg]
  convert hm using 1
  refine AddMonoidHom.ext fun γ => ?_
  obtain ⟨γ, rfl⟩ := Additive.ofMul.surjective γ
  simp [RealClassSanity.realClass_apply]

/-- Property.  A face is fibred exactly when its negative is. -/
theorem isFibredFace_neg_iff {F : Set (RealFirstCohomology N x₀)} :
    IsFibredFace p (-F) ↔ IsFibredFace p F :=
  ⟨fun h => by simpa using isFibredFace_neg h, isFibredFace_neg⟩

/-- Non-example.  The zero seminorm has no fibred face. -/
theorem not_isFibredFace_zero (F : Set (RealFirstCohomology N x₀)) :
    ¬ IsFibredFace 0 F := fun h =>
  Seminorm.SeminormFaceSanity.not_isUnitBallFace_zero (isUnitBallFace_of_isFibredFace h)

/-- Non-example.  Without a smoothly fibred class there is no fibred face. -/
theorem not_isFibredFace_of_forall_not
    (h : ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, ¬ IsSmoothlyFibred φ)
    (F : Set (RealFirstCohomology N x₀)) : ¬ IsFibredFace p F := fun ⟨_, _, _, φ, hφ, _⟩ => h φ hφ

/-- Link.  For the Thurston seminorm a fibred face is a top-dimensional face with the normalised
point `φ / x(φ)` of a fibred class `φ` in its relative interior. -/
theorem isFibredFace_iff_of_isThurstonSeminorm (h : IsThurstonSeminorm p)
    {F : Set (RealFirstCohomology N x₀)} :
    IsFibredFace p F ↔ Nonempty (Manifold.Orientation (𝓡∂ 3) N) ∧ p.IsTopDimensionalFace F ∧
      ∃ (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (m : ℕ),
        IsSmoothlyFibred φ ∧ thurstonNormOfHom φ = m ∧ 0 < m ∧
          letI : TopologicalSpace (RealFirstCohomology N x₀) := moduleTopology ℝ _
          (m : ℝ)⁻¹ • realClass φ ∈ intrinsicInterior ℝ F := by
  let _ : TopologicalSpace (RealFirstCohomology N x₀) := moduleTopology ℝ _
  constructor
  · rintro ⟨-, ho, hF, φ, hφ, t, ht, v, hv, hw⟩
    obtain ⟨m, hm, hp⟩ := h φ
    have hv1 := Seminorm.SeminormFaceSanity.eq_one_of_mem_face hF.1 (intrinsicInterior_subset hv)
    have htm : t = m := by
      rw [← hp, hw, map_smul_eq_mul, hv1, Real.norm_eq_abs, abs_of_pos ht, mul_one]
    refine ⟨ho, hF, φ, m, hφ, hm, by exact_mod_cast (htm ▸ ht : (0 : ℝ) < m), ?_⟩
    rwa [hw, ← htm, inv_smul_smul₀ ht.ne']
  · rintro ⟨ho, hF, φ, m, hφ, -, hm, hv⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    exact ⟨h, ho, hF, φ, hφ, m, hm', _, hv, (smul_inv_smul₀ hm'.ne' _).symm⟩

omit [IsManifold (𝓡∂ 3) ∞ N] in
/-- Value.  On a class that fibres with connected fibre of genus `g` with `n` boundary circles a
Thurston seminorm is `max (2 g - 2 + n) 0`. -/
theorem apply_fibred [ConnectedSpace N] (h : IsThurstonSeminorm p)
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Bundle.Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    {g n : ℕ} (hF : Surface.IsOfType ↥(f ⁻¹' {f x₀}) g n 0) :
    p (realClass φ) = Surface.chiMinusOfType g n := by
  obtain ⟨m, hm, hp⟩ := h φ
  have hup : thurstonNormOfHom φ ≤ Surface.chiMinusOfType g n :=
    ThurstonNormOfHomSanity.thurstonNormOfHom_le_of_fibration f hf hφ (f x₀)
      (Surface.ChiMinusSanity.hasChiMinus_of_isOfType hF)
  have hlow : (Surface.chiMinusOfType g n : ℕ∞) ≤ thurstonNormOfHom φ := by
    refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_
    have h1 := Topology.CircleBundle.mul_chiMinusOfType_le_of_forall_isOfType x₀ φ f hf hφ
      (d := 1) (fun _ => univ) (fun _ => isOpen_univ)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (iUnion_const _)
      (fun _ => hF.of_homeomorph (Homeomorph.Set.univ _).symm) hS hc
    rw [one_mul] at h1
    exact_mod_cast h1
  rw [hp]
  exact_mod_cast hm.symm.trans (le_antisymm hup hlow)

omit [IsManifold (𝓡∂ 3) ∞ N] in
/-- Value.  A class that fibres with a fibre of genus `g ≥ 1` with one boundary circle, as for the
exterior of a fibred knot of genus `g`, takes the value `2 g - 1`. -/
theorem apply_fibred_one_boundary [ConnectedSpace N] (h : IsThurstonSeminorm p)
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Bundle.Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    {g : ℕ} (hg : 1 ≤ g) (hF : Surface.IsOfType ↥(f ⁻¹' {f x₀}) g 1 0) :
    p (realClass φ) = 2 * g - 1 := by
  rw [apply_fibred h f hf hφ hF, Surface.chiMinusOfType, Nat.cast_sub (by omega)]
  push_cast
  ring

omit [IsManifold (𝓡∂ 3) ∞ N] in
/-- Value.  A class that fibres with a torus as fibre has norm `0`. -/
theorem apply_fibred_torus [ConnectedSpace N] (h : IsThurstonSeminorm p)
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Bundle.Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (hF : Surface.IsOfType ↥(f ⁻¹' {f x₀}) 1 0 0) : p (realClass φ) = 0 := by
  simp [apply_fibred h f hf hφ hF, Surface.chiMinusOfType]

end Fibred

/-- Value.  On `S¹ × Σ_g` a Thurston seminorm takes the value `n (2 g - 2)` on `n` times the class
of the projection. -/
theorem apply_circle_prod_standard (g n : ℕ) (x₀ : Circle × Surface.standard g)
    {p : Seminorm ℝ (RealFirstCohomology (Circle × Surface.standard g) x₀)}
    (h : IsThurstonSeminorm p) :
    p (realClass
      (((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ^ n)) =
      ((n * (2 * g - 2) : ℕ) : ℝ) := by
  obtain ⟨m, hm, hp⟩ := h
    (((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ^ n)
  rw [ThurstonNormOfHomSanity.thurstonNormOfHom_circle_prod_standard_pow] at hm
  rw [hp]
  exact_mod_cast hm.symm

/-- Non-example.  On `S¹ × Σ_g`, `g ≥ 2`, the zero seminorm is not the Thurston seminorm. -/
theorem not_isThurstonSeminorm_zero_circle_prod_standard {g : ℕ} (hg : 2 ≤ g)
    (x₀ : Circle × Surface.standard g) :
    ¬ IsThurstonSeminorm (0 : Seminorm ℝ (RealFirstCohomology (Circle × Surface.standard g) x₀)) :=
  fun h => by
    have h1 := apply_circle_prod_standard g 1 x₀ h
    simp only [one_mul, zero_apply] at h1
    have h2 : (2 * g - 2 : ℕ) = 0 := by exact_mod_cast h1.symm
    omega

/-! ### The circle -/

/-- Non-example.  The circle has no Thurston seminorm. -/
theorem not_isThurstonSeminorm_circle
    (p : Seminorm ℝ (RealFirstCohomology Circle (Circle.exp 0))) :
    ¬ IsThurstonSeminorm p := fun h =>
  thurstonNormOfHom_ne_top h _ ThurstonNormOfHomSanity.thurstonNormOfHom_windingNumber

/-! ### The solid torus -/

/-- The base point of the solid torus, on its core. -/
noncomputable def base : SolidTorus := SolidTorus.core 1

/-- The class of the projection of the solid torus to the circle. -/
noncomputable def proj : FundamentalGroup SolidTorus base →* Multiplicative ℤ :=
  (Circle.windingNumber (SmoothlyFibredSanity.angleMap base)).comp
    (FundamentalGroup.map SmoothlyFibredSanity.angleMap base)

/-- The projection identifies `π₁` of the solid torus with `ℤ`. -/
theorem proj_bijective : Function.Bijective proj := by
  have h0 : ContractibleSpace (Manifold.ClosedBall 2) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact Topology.windingNumber_comp_map_fst_bijective (Manifold.ClosedBall 2) _ _

/-- The core loop, of winding number `1`. -/
noncomputable def core : FundamentalGroup SolidTorus base :=
  (proj_bijective.2 (Multiplicative.ofAdd 1)).choose

/-- The core winds once. -/
theorem proj_core : proj core = Multiplicative.ofAdd 1 :=
  (proj_bijective.2 (Multiplicative.ofAdd 1)).choose_spec

/-- The projection class has norm `0`: it is dual to a meridian disc. -/
theorem thurstonNormOfHom_proj : thurstonNormOfHom proj = 0 := by
  have h := ThurstonNormOfHomSanity.thurstonNormOfHom_fst_le (Manifold.ClosedBall 2) base
    ((Surface.ChiMinusSanity.hasChiMinus_of_isOfType Surface.isOfType_closedBall_complex
      ).of_homeomorph SolidTorus.complexDisc)
  exact le_antisymm (h.trans (by simp [Surface.chiMinusOfType])) bot_le

/-- All classes of the solid torus have norm `0`. -/
theorem thurstonNormOfHom_eq_zero (φ : FundamentalGroup SolidTorus base →* Multiplicative ℤ) :
    thurstonNormOfHom φ = 0 := by
  obtain ⟨n, rfl⟩ := MonoidHom.exists_eq_zpow_of_bijective _ proj_bijective φ
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;>
    simp only [zpow_neg, zpow_natCast, ThurstonNormOfHomSanity.thurstonNormOfHom_inv] <;>
    refine le_antisymm ?_ bot_le <;>
    refine (ThurstonNormOfHomSanity.thurstonNormOfHom_pow_le proj m).trans ?_ <;>
    simp [thurstonNormOfHom_proj]

/-- Example.  The zero seminorm is the Thurston seminorm of the solid torus. -/
theorem isThurstonSeminorm_solidTorus :
    IsThurstonSeminorm (0 : Seminorm ℝ (RealFirstCohomology SolidTorus base)) :=
  fun φ => ⟨0, by simp [thurstonNormOfHom_eq_zero], by simp⟩

/-- A real class of the solid torus is its value on the core times the projection class. -/
theorem eq_smul_realClass (v : RealFirstCohomology SolidTorus base) :
    v = v (Additive.ofMul core) • realClass proj := by
  refine AddMonoidHom.ext fun γ => ?_
  obtain ⟨γ, rfl⟩ := Additive.ofMul.surjective γ
  have hγ : γ = core ^ (proj γ).toAdd := proj_bijective.1 (by
    rw [map_zpow, proj_core, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])
  change v (Additive.ofMul γ) = v (Additive.ofMul core) * ((proj γ).toAdd : ℝ)
  conv_lhs => rw [hγ, ofMul_zpow, map_zsmul, zsmul_eq_mul]
  ring

/-- Property.  On the solid torus the Thurston seminorm is unique. -/
theorem eq_zero_of_isThurstonSeminorm {p : Seminorm ℝ (RealFirstCohomology SolidTorus base)}
    (h : IsThurstonSeminorm p) : p = 0 := by
  refine Seminorm.ext fun v => ?_
  rw [eq_smul_realClass v, apply_smul_realClass h _ _ (m := 0)
    (by simp [thurstonNormOfHom_proj])]
  simp

/-- The value on the core, as a linear coordinate on `H¹ = ℝ`. -/
noncomputable def coord : RealFirstCohomology SolidTorus base →ₗ[ℝ] ℝ where
  toFun v := v (Additive.ofMul core)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate of the projection class is `1`. -/
theorem coord_realClass_proj : coord (realClass proj) = 1 := by
  change ((proj core).toAdd : ℝ) = 1
  simp [proj_core]

/-- The coordinate is an isomorphism. -/
theorem coord_bijective : Function.Bijective coord := by
  refine ⟨fun v w h => ?_, fun r => ⟨r • realClass proj, by simp [coord_realClass_proj]⟩⟩
  rw [eq_smul_realClass v, eq_smul_realClass w]
  exact congrArg (· • realClass proj) h

/-- The first real cohomology of the solid torus has dimension `1`. -/
theorem finrank_solidTorus : Module.finrank ℝ (RealFirstCohomology SolidTorus base) = 1 :=
  (LinearEquiv.ofBijective coord coord_bijective).finrank_eq.trans (Module.finrank_self ℝ)

/-- The absolute value of the coordinate. -/
noncomputable def absCoord : Seminorm ℝ (RealFirstCohomology SolidTorus base) :=
  (normSeminorm ℝ ℝ).comp coord

/-- Non-example.  The absolute value of the coordinate is not the Thurston seminorm. -/
theorem not_isThurstonSeminorm_absCoord : ¬ IsThurstonSeminorm absCoord := fun h => by
  have := congrArg (fun p : Seminorm ℝ _ => p (realClass proj)) (eq_zero_of_isThurstonSeminorm h)
  simp [absCoord, Seminorm.comp_apply, coord_realClass_proj] at this

/-- Non-example.  For the absolute value of the coordinate, which is not the Thurston seminorm,
the fibred projection class is a top-dimensional face, but no fibred face. -/
theorem not_isFibredFace_absCoord :
    (absCoord.IsTopDimensionalFace {realClass proj} ∧
      realClass proj ∈ Seminorm.openConeOver {realClass proj}) ∧
      ∀ F, ¬ IsFibredFace absCoord F := by
  refine ⟨⟨⟨⟨singleton_nonempty _, coord, fun v hv => ?_, ?_⟩, ?_⟩, 1, one_pos, realClass proj,
    ?_, (one_smul ℝ _).symm⟩, fun F h => not_isThurstonSeminorm_absCoord h.1⟩
  · rw [Seminorm.mem_closedBall_zero] at hv
    exact (le_abs_self _).trans (by simpa [absCoord, Seminorm.comp_apply] using hv)
  · ext v
    simp only [mem_singleton_iff, mem_inter_iff, Seminorm.mem_closedBall_zero, mem_ofPred_eq]
    constructor
    · rintro rfl
      simp [absCoord, Seminorm.comp_apply, coord_realClass_proj]
    · rintro ⟨-, h⟩
      exact coord_bijective.1 (h.trans coord_realClass_proj.symm)
  · rw [direction_affineSpan, vectorSpan_singleton, finrank_bot, finrank_solidTorus]
  · simp

/-- Non-example.  The class `0` is in no open cone over this face. -/
theorem zero_not_mem_openConeOver : (0 : RealFirstCohomology SolidTorus base) ∉
    Seminorm.openConeOver {realClass proj} := by
  rintro ⟨t, ht, v, hv, h⟩
  simp only [intrinsicInterior_singleton, mem_singleton_iff] at hv
  subst hv
  have := congrArg coord h
  simp [coord_realClass_proj, ht.ne] at this

/-- The pairing of a class with the core is its coordinate. -/
theorem kroneckerPairing_core (v : RealFirstCohomology SolidTorus base) (r : ℝ) :
    kroneckerPairing v (r ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of core)) = r * coord v :=
  RealClassSanity.kroneckerPairing_tmul v r core

/-- Value.  The dual ball of the absolute value of the coordinate contains the core. -/
theorem core_mem_dualUnitBall :
    (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of core) ∈ dualUnitBall absCoord := fun v hv => by
  rw [Seminorm.mem_closedBall_zero] at hv
  rw [kroneckerPairing_core, one_mul]
  exact (le_abs_self _).trans (by simpa [absCoord, Seminorm.comp_apply] using hv)

/-- Non-example.  Twice the core is not in that dual ball. -/
theorem two_core_not_mem_dualUnitBall :
    (2 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of core) ∉ dualUnitBall absCoord := fun h => by
  have := h (realClass proj)
    (by simp [absCoord, Seminorm.comp_apply, coord_realClass_proj])
  rw [kroneckerPairing_core, coord_realClass_proj] at this
  norm_num at this

/-- Value.  That dual ball is the segment from minus the core to the core. -/
theorem dualUnitBall_absCoord :
    dualUnitBall absCoord =
      {β | ∃ r : ℝ, |r| ≤ 1 ∧ β = r ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of core)} := by
  ext β
  constructor
  · intro h
    refine ⟨kroneckerPairing (realClass proj) β, ?_, ?_⟩
    · simpa [absCoord, Seminorm.comp_apply, coord_realClass_proj] using
        mem_dualUnitBall_iff.1 h (realClass proj)
    · refine sub_eq_zero.1 (RealClassSanity.eq_zero_of_forall_kroneckerPairing_eq_zero _ fun v => ?_)
      rw [map_sub, kroneckerPairing_core]
      conv_lhs =>
        enter [1]
        rw [eq_smul_realClass v, map_smul, LinearMap.smul_apply, smul_eq_mul]
      change v (Additive.ofMul core) * _ - _ * v (Additive.ofMul core) = 0
      ring
  · rintro ⟨r, hr, rfl⟩
    refine mem_dualUnitBall_iff.2 fun v => ?_
    rw [kroneckerPairing_core, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hr).trans (le_of_eq ?_)
    simp [absCoord, Seminorm.comp_apply]

/-! ### The product of the circle and a surface of genus two -/

/-- The product `S¹ × Σ_2`, charted over the half-space: a closed smooth 3-manifold. -/
abbrev GenusTwoProd : Type := CircleProd (Manifold.OverHalfSpace 2 (Surface.standard 2))

/-- The projection to the circle. -/
noncomputable def genusTwoProj : C(GenusTwoProd, Circle) :=
  ⟨CircleProd.angle, CircleProd.continuous_angle⟩

/-- The identity from the product, as a diffeomorphism. -/
noncomputable def genusTwoOfProd :
    (Circle × Manifold.OverHalfSpace 2 (Surface.standard 2)) ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 2), 𝓡∂ 3⟯
      GenusTwoProd :=
  Manifold.EuclideanProdOverHalfSpace.diffeomorph solidTorusCoord solidTorusCoord_inr_zero _ ∞

/-- The trivialisation of the projection over the whole circle. -/
noncomputable def genusTwoTrivialization :
    Bundle.Trivialization (Manifold.OverHalfSpace 2 (Surface.standard 2)) genusTwoProj where
  toOpenPartialHomeomorph := genusTwoOfProd.symm.toHomeomorph.toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun _ _ := rfl

/-- The class of the projection. -/
noncomputable def genusTwoClass (x₀ : GenusTwoProd) :
    FundamentalGroup GenusTwoProd x₀ →* Multiplicative ℤ :=
  (Circle.windingNumber (genusTwoProj x₀)).comp (FundamentalGroup.map genusTwoProj x₀)

/-- The class of the projection is smoothly fibred, with fibre `Σ_2`. -/
theorem isSmoothlyFibred_genusTwoClass (x₀ : GenusTwoProd) :
    IsSmoothlyFibred (genusTwoClass x₀) :=
  ⟨genusTwoProj, fun b => ⟨Manifold.OverHalfSpace 2 (Surface.standard 2), inferInstance,
    inferInstance, inferInstance, genusTwoTrivialization, mem_univ b,
    genusTwoOfProd.symm.contMDiff.contMDiffOn, genusTwoOfProd.contMDiff.contMDiffOn⟩, fun _ => rfl⟩

/-- The class of the projection has norm `2`. -/
theorem thurstonNormOfHom_genusTwoClass (x₀ : GenusTwoProd) :
    thurstonNormOfHom (genusTwoClass x₀) = 2 := by
  let h : GenusTwoProd ≃ₜ Circle × Surface.standard 2 :=
    CircleProd.toProd.trans ((Homeomorph.refl Circle).prodCongr
      (Manifold.ModelChange.homeomorph _ (Surface.standard 2) _).symm)
  have hc : genusTwoClass x₀ = ((Circle.windingNumber (h x₀).1).comp
      (FundamentalGroup.map ContinuousMap.fst (h x₀))).comp
      (FundamentalGroup.map (h : C(GenusTwoProd, Circle × Surface.standard 2)) x₀) :=
    MonoidHom.ext fun γ => congrArg (Circle.windingNumber (genusTwoProj x₀))
      (FundamentalGroup.map_comp_apply ContinuousMap.fst
        (h : C(GenusTwoProd, Circle × Surface.standard 2)) x₀ γ)
  rw [hc, thurstonNormOfHom_comp_homeomorph,
    ThurstonNormOfHomSanity.thurstonNormOfHom_circle_prod_standard_two]

/-- The product `S¹ × Σ_2` is compact. -/
theorem compactSpace_genusTwoProd : CompactSpace GenusTwoProd := by
  have : CompactSpace (Surface.standard 2) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard 2)
  exact inferInstanceAs (CompactSpace (Circle × Manifold.OverHalfSpace 2 (Surface.standard 2)))

attribute [local instance] compactSpace_genusTwoProd

/-- Value.  On the closed manifold `S¹ × Σ_2` a Thurston seminorm takes the value `2` at the
smoothly fibred class of the projection, so it is not zero. -/
theorem apply_genusTwoClass {x₀ : GenusTwoProd}
    {p : Seminorm ℝ (RealFirstCohomology GenusTwoProd x₀)} (h : IsThurstonSeminorm p) :
    p (realClass (genusTwoClass x₀)) = 2 ∧ p ≠ 0 := by
  obtain ⟨m, hm, hpm⟩ := h (genusTwoClass x₀)
  obtain rfl : m = 2 := by
    exact_mod_cast hm.symm.trans (thurstonNormOfHom_genusTwoClass x₀)
  have h2 : p (realClass (genusTwoClass x₀)) = 2 := by exact_mod_cast hpm
  exact ⟨h2, fun h0 => by simp [h0] at h2⟩

/-! ### The half-turn bundle -/

open HalfTurnBundle (projClass scaledAbs scaledAbs_apply exists_eq_zpow thurstonNormOfHom_zpow
  coord_realClass coord_realClass_zpow isTopDimensionalFace_singleton isSmoothlyFibred_projClass)

/-- Example.  On the half-turn bundle of genus `g` the seminorm `(2 g - 2) |a|` is the Thurston
seminorm. -/
theorem isThurstonSeminorm_halfTurnBundle (g : ℕ) :
    IsThurstonSeminorm (scaledAbs g ((2 * g - 2 : ℕ) : ℝ)) := fun φ => by
  obtain ⟨n, rfl⟩ := (exists_eq_zpow g).1 φ
  refine ⟨n.natAbs * (2 * g - 2), thurstonNormOfHom_zpow g n, ?_⟩
  rw [scaledAbs_apply, coord_realClass_zpow, abs_mul, Nat.abs_cast, Nat.cast_mul, Nat.cast_natAbs,
    Int.cast_abs, mul_comm]

/-- Value.  It is the only one, and takes the value `2 g - 2` on the projection class: for genus
two the value `2`, so it is not zero. -/
theorem apply_halfTurnBundle {g : ℕ}
    {p : Seminorm ℝ (RealFirstCohomology (HalfTurnBundle g) (HalfTurnBundle.base g))}
    (h : IsThurstonSeminorm p) :
    p = scaledAbs g ((2 * g - 2 : ℕ) : ℝ) ∧
      p (realClass (projClass g)) = ((2 * g - 2 : ℕ) : ℝ) ∧ (2 ≤ g → p ≠ 0) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) (HalfTurnBundle g)
  have : Group.FG (FundamentalGroup (HalfTurnBundle g) (HalfTurnBundle.base g)) :=
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3)
      (HalfTurnBundle g)).fundamentalGroup_fg (HalfTurnBundle.base g)
  obtain rfl := eq_of_isThurstonSeminorm h (isThurstonSeminorm_halfTurnBundle g)
  have hv : scaledAbs g ((2 * g - 2 : ℕ) : ℝ) (realClass (projClass g)) = ((2 * g - 2 : ℕ) : ℝ) := by
    rw [scaledAbs_apply, coord_realClass, mul_one, Nat.abs_cast]
  refine ⟨rfl, hv, fun hg h0 => ?_⟩
  rw [h0, zero_apply] at hv
  have : (2 * g - 2 : ℕ) = 0 := by exact_mod_cast hv.symm
  omega

/-- Non-example.  Twice this seminorm, and for `g ≥ 2` the zero seminorm, are not the Thurston
seminorm. -/
theorem not_isThurstonSeminorm_halfTurnBundle :
    ¬ IsThurstonSeminorm (scaledAbs 2 4) ∧ ¬ IsThurstonSeminorm (scaledAbs 2 0) := by
  constructor <;>
    exact fun h => by
      have h2 := (apply_halfTurnBundle h).2.1
      norm_num [scaledAbs_apply, coord_realClass] at h2

/-- Example.  For `g ≥ 2` the projection class divided by `2 g - 2` is a fibred face of the
Thurston norm ball of the half-turn bundle. -/
theorem isFibredFace_halfTurnBundle {g : ℕ} (hg : 2 ≤ g) :
    IsFibredFace (scaledAbs g ((2 * g - 2 : ℕ) : ℝ))
      {((2 * g - 2 : ℕ) : ℝ)⁻¹ • realClass (projClass g)} :=
  have h := isTopDimensionalFace_singleton g (c := ((2 * g - 2 : ℕ) : ℝ))
    (by exact_mod_cast (show 0 < 2 * g - 2 by omega))
  ⟨isThurstonSeminorm_halfTurnBundle g, HalfTurnBundle.nonempty_orientation g, h.1, projClass g,
    isSmoothlyFibred_projClass g, h.2⟩

/-- Example.  A fibred face need not contain an integral class: for genus two the fibred face is
half the projection class. -/
theorem exists_isFibredFace_forall_not_mem :
    ∃ (p : Seminorm ℝ (RealFirstCohomology (HalfTurnBundle 2) (HalfTurnBundle.base 2)))
      (F : Set (RealFirstCohomology (HalfTurnBundle 2) (HalfTurnBundle.base 2))),
      IsFibredFace p F ∧
        ∀ φ : FundamentalGroup (HalfTurnBundle 2) (HalfTurnBundle.base 2) →* Multiplicative ℤ,
          realClass φ ∉ F := by
  refine ⟨_, _, isFibredFace_halfTurnBundle le_rfl, fun φ hφ => ?_⟩
  obtain ⟨n, rfl⟩ := (exists_eq_zpow 2).1 φ
  have h := congrArg (HalfTurnBundle.coord 2) (mem_singleton_iff.1 hφ)
  rw [coord_realClass_zpow, map_smul, coord_realClass] at h
  norm_num at h
  have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- Non-example.  Twice the Thurston seminorm has a top-dimensional face with the fibred class in
the open cone over it, and no fibred face. -/
theorem not_isFibredFace_scaledAbs_four :
    ((scaledAbs 2 4).IsTopDimensionalFace {(4 : ℝ)⁻¹ • realClass (projClass 2)} ∧
      realClass (projClass 2) ∈ Seminorm.openConeOver {(4 : ℝ)⁻¹ • realClass (projClass 2)}) ∧
      ∀ F, ¬ IsFibredFace (scaledAbs 2 4) F :=
  ⟨isTopDimensionalFace_singleton 2 (by norm_num),
    fun _ h => not_isThurstonSeminorm_halfTurnBundle.1 h.1⟩

/-- The three-sphere over the half-space. -/
abbrev ThreeSphere : Type :=
  Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Non-example.  Next to a three-sphere the half-turn bundle has no fibred face: on the sphere a
bundle projection to the circle would lift to a real function, which has a maximum. -/
theorem not_isFibredFace_sum_sphere (x₀ : HalfTurnBundle 2 ⊕ ThreeSphere)
    (p : Seminorm ℝ (RealFirstCohomology (HalfTurnBundle 2 ⊕ ThreeSphere) x₀))
    (F : Set (RealFirstCohomology (HalfTurnBundle 2 ⊕ ThreeSphere) x₀)) :
    ¬ IsFibredFace p F := by
  rintro ⟨-, -, -, φ, ⟨f, hf, -⟩, -⟩
  have : SimplyConnectedSpace ThreeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : CompactSpace ThreeSphere :=
    inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : LocallyPathConnectedSpace ThreeSphere :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) _
  obtain ⟨y⟩ := (inferInstance : Nonempty ThreeSphere)
  obtain ⟨y₁, hy₁⟩ := Circle.exists_map_nhds_ne_of_map_eq_one
    (f.comp ⟨Sum.inr, continuous_inr⟩) y fun γ => by rw [Subsingleton.elim γ 1, map_one]
  obtain ⟨F, _, _, _, e, he, -, -⟩ := hf (f (Sum.inr y₁))
  refine hy₁ ?_
  have h := e.map_proj_nhds (e.mem_source.2 he)
  rw [← Topology.IsOpenEmbedding.inr.map_nhds_eq, Filter.map_map] at h
  exact h

end Manifold3.ThurstonSeminormSanity
