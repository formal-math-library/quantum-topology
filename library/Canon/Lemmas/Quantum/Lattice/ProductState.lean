/-
The product of one basis vector at every site as a pure split state.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.PureState
import Canon.Lemmas.Analysis.CStarAlgebra.States
import Canon.Lemmas.Quantum.Lattice.LimitStateExistence
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Quantum.Lattice.SplitState

/-!
# The product state of a basis vector

On a countable set of sites with `n ≥ 1` levels there is exactly one state of value one on every
projection onto the configuration that is zero on a finite volume. It is pure, it splits along
every set of sites, and an on-site action by diagonal unitaries keeps it.

## Main results

* `Quantum.Lattice.exists_isVacuum`, `Quantum.Lattice.IsVacuum.ext`: existence and uniqueness.
* `Quantum.Lattice.IsVacuum.isPureState`, `Quantum.Lattice.IsVacuum.isSplit`: pure and split.
* `Quantum.Lattice.IsVacuum.invariant`: diagonal on-site actions keep it.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

variable (n) in
/-- The projection of a volume onto the configuration that is zero at every site. -/
noncomputable def vacuumProj (X : Finset V) : VolumeOp (fun _ => n) X :=
  productOp fun _ => Matrix.single 0 0 (1 : ℂ)

/-- The value one on every projection onto the zero configuration of a finite volume. -/
structure IsVacuum (ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    Prop where
  /-- The functional is a state. -/
  isState : CStarAlgebra.IsState ω
  /-- Its value on each projection is one. -/
  apply_proj : ∀ X, ω (ι X (vacuumProj n X)) = 1

/-- The entries of the projection. -/
theorem opMatrix_vacuumProj (X : Finset V) :
    opMatrix (vacuumProj n X) = Matrix.single (fun _ => 0) (fun _ => 0) (1 : ℂ) := by
  ext a b
  rw [vacuumProj, opMatrix_productOp]
  by_cases h : a = (fun _ => 0) ∧ b = fun _ => 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [Matrix.single_apply, if_pos ⟨rfl, rfl⟩]
    exact Finset.prod_eq_one fun x _ => Matrix.single_apply_same ..
  · rw [Matrix.single_apply, if_neg fun h' => h ⟨h'.1.symm, h'.2.symm⟩]
    obtain ⟨x, hx⟩ : ∃ x : X, ¬ (a x = 0 ∧ b x = 0) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun x => (hc x).1, funext fun x => (hc x).2⟩
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
    rw [Matrix.single_apply, if_neg fun h' => hx ⟨h'.1.symm, h'.2.symm⟩]

/-- The projection is a star projection. -/
theorem isStarProjection_vacuumProj (X : Finset V) : IsStarProjection (vacuumProj n X) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, vacuumProj, productOp_mul]
    simp
  · rw [IsSelfAdjoint, vacuumProj, star_productOp]
    simp [Matrix.star_eq_conjTranspose]

/-- Compressed to the projection an operator becomes its entry at the zero configuration. -/
theorem vacuumProj_mul_mul (X : Finset V) (a : VolumeOp (fun _ => n) X) :
    vacuumProj n X * a * vacuumProj n X =
      opMatrix a (fun _ => 0) (fun _ => 0) • vacuumProj n X := by
  apply opMatrix_injective
  simp only [opMatrix, map_mul, map_smul]
  change opMatrix (vacuumProj n X) * opMatrix a * opMatrix (vacuumProj n X) =
    opMatrix a _ _ • opMatrix (vacuumProj n X)
  rw [opMatrix_vacuumProj, Matrix.single_mul_mul_single]
  simp

/-- The projection of a larger volume lies below that of a smaller one. -/
theorem include_vacuumProj_mul {X Λ : Finset V} (h : X ⊆ Λ) :
    includeOp h (vacuumProj n X) * vacuumProj n Λ = vacuumProj n Λ := by
  have hsplit := productOp_eq_mul (d := fun _ : V => n) h (Finset.sdiff_subset (s := Λ) (t := X))
    Finset.disjoint_sdiff (by simp [Finset.union_sdiff_of_subset h])
    (fun _ => Matrix.single 0 0 (1 : ℂ))
  rw [vacuumProj, vacuumProj, hsplit, ← mul_assoc, ← includeHom_apply, ← map_mul, productOp_mul]
  simp

/-- A state of value one on a projection is unchanged by compressing to it. -/
theorem _root_.CStarAlgebra.IsState.apply_compress {ω : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsState ω)
    {p : A} (hp : IsStarProjection p) (h1 : ω p = 1) (x : A) :
    ω (p * x) = ω x ∧ ω (x * p) = ω x := by
  obtain ⟨H, _, _, _, π, Ω, hΩ, h⟩ := hω.exists_gns
  have hadj : ContinuousLinearMap.adjoint (π p) = π p := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hp.isSelfAdjoint.star_eq]
  have hfix : π p Ω = Ω := by
    have h2 : π p (π p Ω) = π p Ω := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        hp.isIdempotentElem.eq]
    have e1 : ⟪Ω, π p Ω⟫_ℂ = 1 := (h p).symm.trans h1
    have e2 : ⟪π p Ω, π p Ω⟫_ℂ = 1 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, h2, e1]
    rw [eq_comm, ← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right,
      inner_sub_right, e1, e2, ← inner_conj_symm (π p Ω) Ω, e1, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  refine ⟨?_, ?_⟩
  · rw [h, h, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, hadj, hfix]
  · rw [h, h, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hfix]

namespace IsVacuum

variable {ω : A →ₗ[ℂ] ℂ}

/-- The value at a local operator times anything commuting with the projection of its volume. -/
theorem apply_mul (h : IsVacuum ι ω) (X : Finset V) (a : VolumeOp (fun _ => n) X) {b : A}
    (hb : Commute (ι X (vacuumProj n X)) b) :
    ω (ι X a * b) = opMatrix a (fun _ => 0) (fun _ => 0) * ω b := by
  have hp := (isStarProjection_vacuumProj (n := n) X).map (ι X)
  have c := fun x => h.isState.apply_compress hp (h.apply_proj X) x
  rw [← (c (ι X a * b)).1, ← (c (_ * (_ * b))).2, mul_assoc, mul_assoc, ← hb.eq,
    ← mul_assoc (ι X a), ← mul_assoc (ι X (vacuumProj n X)), ← mul_assoc, ← map_mul, ← map_mul,
    vacuumProj_mul_mul, map_smul, smul_mul_assoc, map_smul, smul_eq_mul, (c b).1]

/-- The value at a local operator. -/
theorem apply_local (h : IsVacuum ι ω) (X : Finset V) (a : VolumeOp (fun _ => n) X) :
    ω (ι X a) = opMatrix a (fun _ => 0) (fun _ => 0) := by
  simpa [h.isState.apply_one] using h.apply_mul X a (Commute.one_right _)

/-- A state is continuous. -/
theorem continuous_of_isState {φ : A →ₗ[ℂ] ℂ} (h : CStarAlgebra.IsState φ) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun a => by simpa using h.norm_apply_le a

/-- There is only one such state. -/
theorem ext (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (h : IsVacuum ι ω) {φ : A →ₗ[ℂ] ℂ}
    (h' : IsVacuum ι φ) : φ = ω := by
  refine LinearMap.coe_injective (Continuous.ext_on hι.dense (continuous_of_isState h'.isState)
    (continuous_of_isState h.isState) ?_)
  rintro _ hx
  simp only [Set.mem_iUnion, Set.mem_range] at hx
  obtain ⟨X, x, rfl⟩ := hx
  rw [h.apply_local, h'.apply_local]

/-- The state is pure. -/
theorem isPureState (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (h : IsVacuum ι ω) :
    CStarAlgebra.IsPureState ω := by
  refine ⟨h.isState, fun φ hφ ψ hψ ⟨s, t, hs, ht, hst, he⟩ => ext hι h ⟨hφ, fun X => ?_⟩⟩
  have hp := (isStarProjection_vacuumProj (n := n) X).map (ι X)
  set p := ι X (vacuumProj n X)
  have key : ∀ χ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState χ → 0 ≤ 1 - (χ p).re ∧ (χ p).im = 0 := by
    intro χ hχ
    have h1 := Complex.nonneg_iff.1 (hχ.apply_star_mul_self_nonneg (1 - p))
    rw [hp.one_sub.isSelfAdjoint.star_eq, hp.one_sub.isIdempotentElem.eq, map_sub,
      hχ.apply_one] at h1
    simp at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have e : s * (φ p).re + t * (ψ p).re = 1 := by
    simpa [Complex.real_smul, h.apply_proj X, p] using congrArg Complex.re (LinearMap.congr_fun he p)
  obtain ⟨k1, k2⟩ := key φ hφ
  obtain ⟨k3, -⟩ := key ψ hψ
  refine Complex.ext ?_ (by simpa using k2)
  simp only [Complex.one_re]
  nlinarith

/-- The value at a product of operators of a set of sites and of the other sites. -/
theorem apply_mul_region (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (h : IsVacuum ι ω) {Γ : Set V}
    {a b : A} (ha : a ∈ hι.regionAlgebra Γ) (hb : b ∈ hι.regionAlgebra Γᶜ) :
    ω (a * b) = ω a * ω b := by
  let S : Set A := {x | ω (x * b) = ω x * ω b}
  have hc := continuous_of_isState h.isState
  have hS : IsClosed S := isClosed_eq (hc.comp (continuous_id.mul continuous_const))
    (hc.mul continuous_const)
  refine hS.closure_subset_iff.2 (?_ : {x | ∃ (X : Finset V) (y : VolumeOp (fun _ => n) X),
    (X : Set V) ⊆ Γ ∧ ι X y = x} ⊆ S) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  · rintro _ ⟨X, x, hX, rfl⟩
    simp only [S, Set.mem_ofPred_eq, h.apply_local]
    exact h.apply_mul X x (hι.commute_of_mem_regionAlgebra disjoint_compl_right
      (hι.apply_mem_regionAlgebra hX _) hb)
  · obtain ⟨X, x, hX, hx⟩ := hι.exists_norm_sub_apply_lt ha hε
    exact ⟨ι X x, ⟨X, x, hX, rfl⟩, by rwa [dist_eq_norm]⟩

/-- The state splits along every set of sites. -/
theorem isSplit (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (h : IsVacuum ι ω) (Γ : Set V) :
    hι.IsSplit Γ ω := by
  refine ⟨ω, h.isState, fun a ha b hb => h.apply_mul_region hι ha hb, ?_⟩
  · obtain ⟨H, _, _, _, π, Ω, -, hΩ⟩ := h.isState.exists_gns
    obtain ⟨L, i₁, i₂, i₃, σ, Θ, hσ⟩ :=
      StarAlgHom.exists_isGNSTriple_of_vector π Ω ω fun a => (hΩ a).symm
    exact ⟨L, i₁, i₂, i₃, σ, Θ, L, i₁, i₂, i₃, σ, Θ, hσ, hσ, StarAlgEquiv.refl _ _,
      fun _ _ h => h⟩

end IsVacuum

/-- The state exists on countably many sites. -/
theorem exists_isVacuum [Countable V] (hι : IsQuasiLocalAlgebra (fun _ => n) ι) :
    ∃ ω, IsVacuum ι ω := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option V)
  let F : ℕ → Finset V := fun k =>
    ((Finset.range (k + 1)).image f).filterMap id fun a b c hc hc' => by
      simp_all
  have := hι.separableSpace
  have hne : ∀ k, ι (F k) (vacuumProj n (F k)) ≠ 0 := fun k h0 => by
    have := congrArg opMatrix (hι.injective _ (h0.trans (map_zero _).symm))
    rw [opMatrix_vacuumProj] at this
    simpa [opMatrix] using congrFun (congrFun this fun _ => 0) fun _ => 0
  obtain ⟨ω, m, η, hm, hη, hlim⟩ := exists_limit_of_supported
    (fun k => (isStarProjection_vacuumProj (n := n) (F k)).map (ι (F k))) hne
  refine ⟨ω, ⟨⟨fun a => ge_of_tendsto' (hlim _) fun k => (hη k).1.apply_star_mul_self_nonneg a,
    tendsto_nhds_unique (hlim 1) (tendsto_const_nhds.congr fun k => (hη k).1.apply_one.symm)⟩,
    fun X => tendsto_nhds_unique (hlim _) (tendsto_const_nhds.congr' ?_)⟩⟩
  choose g hg using fun x : V => hf (some x)
  filter_upwards [hm.eventually (eventually_ge_atTop (X.sup g))] with k hk
  have hX : X ⊆ F (m k) := fun x hx => (Finset.mem_filterMap _).2 ⟨some x, Finset.mem_image.2
    ⟨g x, Finset.mem_range.2 ((Finset.le_sup hx).trans_lt (Nat.lt_succ_of_le hk)), hg x⟩, rfl⟩
  have hp := (isStarProjection_vacuumProj (n := n) (F (m k))).map (ι (F (m k)))
  rw [← ((hη k).1.apply_compress hp (hη k).2 (ι X (vacuumProj n X))).2,
    ← hι.apply_includeOp hX, ← map_mul, include_vacuumProj_mul, (hη k).2]

/-- An on-site action by unitaries with the zero basis vector as eigenvector keeps the state. -/
theorem IsVacuum.invariant {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {ω : A →ₗ[ℂ] ℂ}
    (h : IsVacuum ι ω) {G : Type*} [Group G] {U : G →* Matrix.unitaryGroup (Fin n) ℂ}
    {β : G → A ≃⋆ₐ[ℂ] A} {Γ : Set V} (hβ : hι.IsOnSiteAction U Γ β)
    (hU : ∀ g, (U g : Matrix (Fin n) (Fin n) ℂ) * Matrix.single 0 0 1 *
      star (U g : Matrix (Fin n) (Fin n) ℂ) = Matrix.single 0 0 1) (g : G) (a : A) :
    ω (β g a) = ω a := by
  classical
  have : ω.comp (β g).toAlgEquiv.toLinearMap = ω := IsVacuum.ext hι h ⟨⟨fun x => ?_, ?_⟩, fun X => ?_⟩
  · exact LinearMap.congr_fun this a
  · change 0 ≤ ω (β g (star x * x))
    rw [map_mul, map_star]
    exact h.isState.apply_star_mul_self_nonneg _
  · change ω (β g 1) = 1
    rw [map_one, h.isState.apply_one]
  · change ω (β g (ι X (vacuumProj n X))) = 1
    rw [hβ, vacuumProj, star_productOp, productOp_mul, productOp_mul]
    refine (congrArg (fun u => ω (ι X (productOp u))) (funext fun x => ?_)).trans (h.apply_proj X)
    split_ifs
    · exact hU g
    · simp

end Quantum.Lattice
