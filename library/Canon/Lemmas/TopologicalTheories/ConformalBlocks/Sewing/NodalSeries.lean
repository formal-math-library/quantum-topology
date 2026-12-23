/-
Series of functions which extend a function of a nodal curve across the smoothed node.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Recursion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.BranchFunctions

/-!
# Series of functions across a node

A function of the nodal curve is one of the normalisation without poles at the two branches and
with equal values there.  Across the smoothed node `ξ η = t` it extends as a series `∑ t ^ k u k`:
the coefficient of degree `i - k` of `u k` at one branch is that of degree `k - i` of `u i` at the
other, and the values off small discs grow at most geometrically, at a rate that serves all the
functions.

## Main definitions

* `FarTopology.ConformalBlocks.nodalFunctions`.
* `FarTopology.ConformalBlocks.IsNodalSeries`.

## Main results

* `FarTopology.ConformalBlocks.exists_isNodalSeries`, with `exists_isNodalSeries_bound` and
  `exists_isNodalSeries_of_rate`.
-/

open Set Metric CFT

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*}
  (P : InsertionData X κ) (a b : κ)

/-- The coefficient of an expansion, as a linear form. -/
def expansionCoeff (i : κ) (j : ℤ) : markedFunctions P →ₗ[ℂ] ℂ where
  toFun f := (expansionHom P f i).coeff j
  map_add' f g := by rw [map_add, Pi.add_apply, HahnSeries.coeff_add]
  map_smul' c f := by rw [map_smul, Pi.smul_apply, HahnSeries.coeff_smul, RingHom.id_apply]

/-- The functions of the nodal curve: no poles at the branches and the same values there. -/
def nodalFunctions : Submodule ℂ (markedFunctions P) :=
  (⨅ (s : Bool) (j : Set.Iio (0 : ℤ)),
      LinearMap.ker (expansionCoeff P (branchPoint a b s) j)) ⊓
    LinearMap.ker (expansionCoeff P a 0 - expansionCoeff P b 0)

/-- Membership in the functions of the nodal curve. -/
theorem mem_nodalFunctions_iff {f : markedFunctions P} : f ∈ nodalFunctions P a b ↔
    (∀ s, ∀ j < 0, (expansionHom P f (branchPoint a b s)).coeff j = 0) ∧
      (expansionHom P f a).coeff 0 = (expansionHom P f b).coeff 0 := by
  simp [nodalFunctions, Submodule.mem_iInf, expansionCoeff, sub_eq_zero]

/-- The series `u` extends across the smoothed node with the branches `a`, `b` and grows off the
discs of radius `r` at most like `S ^ k`. -/
structure IsNodalSeries (r S : ℝ) (u : ℕ → markedFunctions P) : Prop where
  /-- The coefficients at the branches match. -/
  matching : ∀ i k : ℕ, (expansionHom P (u k) a).coeff ((i : ℤ) - k) =
    (expansionHom P (u i) b).coeff ((k : ℤ) - i)
  /-- The term `k` has poles of order at most `k` at the branches. -/
  below : ∀ s (k : ℕ), ∀ j < -(k : ℤ), (expansionHom P (u k) (branchPoint a b s)).coeff j = 0
  /-- The poles at the other points are of bounded order. -/
  poles : ∃ n : ℕ, ∀ k i, i ≠ a → i ≠ b → ∀ j < -(n : ℤ), (expansionHom P (u k) i).coeff j = 0
  /-- The growth. -/
  growth : ∃ A, ∀ k, ∀ y ∈ discExterior P r, ‖(u k).1 y‖ ≤ A * S ^ k

variable {P a b} [CompactSpace X] [Finite κ] {r : ℝ}

omit [CompactSpace X] in
/-- **The series begun by a function of the nodal curve**, at the rate of the bounds. -/
theorem exists_isNodalSeries_of_rate (hr : IsDiscRadius P r) {n : ℕ} {M R : ℝ}
    {g : Bool → ℕ → markedFunctions P} (hR : 1 ≤ R)
    (hg : ∀ s N, 1 ≤ N →
      (∀ s', ∀ j ≤ (0 : ℤ), (expansionHom P (g s N) (branchPoint a b s')).coeff j =
        if s' = s ∧ j = -(N : ℤ) then 1 else 0) ∧
      (∀ i, i ≠ a → i ≠ b → ∀ j < -(n : ℤ), (expansionHom P (g s N) i).coeff j = 0) ∧
      ∀ y ∈ discExterior P r, ‖(g s N).1 y‖ ≤ M * R ^ N)
    {f : markedFunctions P} (hf : f ∈ nodalFunctions P a b) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hA : ∀ y ∈ discExterior P r, ‖f.1 y‖ ≤ A₀) :
    ∃ u, u 0 = f ∧ IsNodalSeries P a b r (r⁻¹ * R * (1 + 2 * max M 1)) u ∧
      (∀ k, 1 ≤ k → ∀ i, i ≠ a → i ≠ b → ∀ j < -(n : ℤ), (expansionHom P (u k) i).coeff j = 0) ∧
      (∀ k, 1 ≤ k → u k ∈ Submodule.span ℂ (g false '' Icc 1 k ∪ g true '' Icc 1 k)) ∧
      ∀ k, ∀ y ∈ discExterior P r,
        ‖(u k).1 y‖ ≤ (A₀ + 1) * max M 1 * (r⁻¹ * R * (1 + 2 * max M 1)) ^ k := by
  classical
  set M₁ := max M 1
  have hM₁ : 0 < M₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hρ : 0 < r⁻¹ := inv_pos.2 hr.pos
  rw [mem_nodalFunctions_iff] at hf
  set ε : ℂ := (((A₀ + 1)⁻¹ : ℝ) : ℂ)
  have hεn : ‖ε‖ = (A₀ + 1)⁻¹ := Complex.norm_of_nonneg (by positivity)
  have hε0 : ε ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  let σ : Bool → ℂ := fun s => cond s (-1) 1
  have hσ : ∀ s, σ s * σ s = 1 := fun s => by cases s <;> simp [σ]
  have hσn : ∀ s, ‖σ s‖ = 1 := fun s => by cases s <;> simp [σ]
  have hεA : ‖ε‖ * A₀ ≤ M₁ := by
    refine le_trans ?_ (le_max_right _ _)
    rw [hεn, inv_mul_le_iff₀ (by positivity), mul_one]
    linarith
  let c : Bool → ℤ → markedFunctions P →ₗ[ℂ] ℂ := fun s j =>
    σ s • expansionCoeff P (branchPoint a b s) j
  have hc : ∀ s j w, c s j w = σ s * (expansionHom P w (branchPoint a b s)).coeff j :=
    fun _ _ _ => rfl
  let e : Bool → ℕ → markedFunctions P := fun s N => σ s • g s N
  have hgb : ∀ s N, 1 ≤ N → ∀ y ∈ discExterior P r, ‖(g s N).1 y‖ ≤ M₁ * R ^ N :=
    fun s N hN y hy => ((hg s N hN).2.2 y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨u, hu0, hmatch, hbelow, hspan, hbd⟩ := exists_oneNodeSeries c e (ε • f)
    (fun s' s N hN j hj => by
      rw [hc, map_smul, Pi.smul_apply, HahnSeries.coeff_smul, smul_eq_mul, (hg s N hN).1 s' j hj]
      split_ifs with h
      · rw [h.1, mul_one, hσ]
      · rw [mul_zero, mul_zero])
    (fun s k hk => by
      rw [hc, map_smul, Pi.smul_apply, HahnSeries.coeff_smul, hf.1 s _ (by omega), smul_zero,
        mul_zero])
  simp only [Finset.coe_Icc] at hspan
  have hv : ∀ k, 1 ≤ k →
      ε⁻¹ • u k ∈ Submodule.span ℂ (g false '' Icc 1 k ∪ g true '' Icc 1 k) := fun k hk => by
    refine Submodule.smul_mem _ _ (Submodule.span_le.2 ?_ (hspan k hk))
    rintro _ (⟨N, hN, rfl⟩ | ⟨N, hN, rfl⟩) <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exacts [Or.inl ⟨N, hN, rfl⟩, Or.inr ⟨N, hN, rfl⟩]
  have hpoles : ∀ k, 1 ≤ k → ∀ i, i ≠ a → i ≠ b → ∀ j < -(n : ℤ),
      (expansionHom P (ε⁻¹ • u k) i).coeff j = 0 := fun k hk i hia hib j hj => by
    refine (Submodule.span_le (p := LinearMap.ker (expansionCoeff P i j))).2 ?_ (hv k hk)
    rintro _ (⟨N, hN, rfl⟩ | ⟨N, hN, rfl⟩) <;> exact (hg _ N hN.1).2.1 i hia hib j hj
  have hu00 : ε⁻¹ • u 0 = f := by rw [hu0, inv_smul_smul₀ hε0]
  suffices hgrow : ∀ k, ∀ y ∈ discExterior P r,
      ‖(ε⁻¹ • u k).1 y‖ ≤ (A₀ + 1) * M₁ * (r⁻¹ * R * (1 + 2 * M₁)) ^ k by
    refine ⟨fun k => ε⁻¹ • u k, hu00, ⟨fun i k => ?_, fun s k j hj => ?_, ?_,
      ⟨(A₀ + 1) * M₁, hgrow⟩⟩, hpoles, hv, hgrow⟩
    · have h := hmatch i k
      simp only [hc, map_smul, Pi.smul_apply, HahnSeries.coeff_smul, smul_eq_mul] at h ⊢
      refine congrArg _ (sub_eq_zero.1 ?_)
      simp only [σ, branchPoint, cond_false, cond_true, one_mul, neg_mul, ← sub_eq_add_neg,
        hf.2] at h
      rw [h]
      simp
    · have h := hbelow s k j hj
      rw [hc] at h
      rcases mul_eq_zero.1 h with h | h
      · cases s <;> simp [σ] at h
      · rw [map_smul, Pi.smul_apply, HahnSeries.coeff_smul, h, smul_zero]
    · obtain ⟨m, hm⟩ := Finite.exists_le fun i => (-(expansionHom P f i).order).toNat
      refine ⟨max n m, fun k i hia hib j hj => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [hu00]
        exact HahnSeries.coeff_eq_zero_of_lt_order (by have := hm i; omega)
      · exact hpoles k hk i hia hib j (by omega)
  have hA1 : ‖ε⁻¹‖ = A₀ + 1 := by rw [norm_inv, hεn, inv_inv]
  intro k y hy
  rw [Submodule.coe_smul, Pi.smul_apply, norm_smul, mul_assoc]
  rw [← hA1]
  refine mul_le_mul_of_nonneg_left (hbd hM₁.le hρ hR0 (fun s m _ => ?_)
    (fun s m s' N _ hN => ?_) ((LinearMap.proj y).comp (markedFunctions P).subtype) M₁ ?_
    (fun s N hN => ?_) k) (norm_nonneg _)
  · rw [hc, norm_mul, hσn, one_mul, map_smul, Pi.smul_apply, HahnSeries.coeff_smul, norm_smul,
      inv_pow, ← zpow_natCast, ← zpow_neg]
    refine (mul_le_mul_of_nonneg_left (norm_coeff_expansionHom_le hr hA le_rfl
      (by linarith [hr.pos]) _ _) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hεA (zpow_nonneg hr.pos.le _)
  · rw [hc, norm_mul, hσn, one_mul, map_smul, Pi.smul_apply, HahnSeries.coeff_smul, norm_smul,
      hσn, one_mul, inv_pow, ← zpow_natCast, ← zpow_neg, mul_right_comm]
    exact norm_coeff_expansionHom_le hr (hgb s' N hN) le_rfl (by linarith [hr.pos]) _ _
  · rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply, Submodule.coe_smul,
      Pi.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (hA y hy) (norm_nonneg _)).trans hεA
  · rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply, Submodule.coe_smul,
      Pi.smul_apply, norm_smul, hσn, one_mul]
    exact hgb s N hN y hy

omit [CompactSpace X] in
/-- **The series begun by a function of the nodal curve**, with its growth from a bound of the
function off the discs. -/
theorem exists_isNodalSeries_bound (hr : IsDiscRadius P r) {n : ℕ} {M R : ℝ}
    {g : Bool → ℕ → markedFunctions P} (hR : 1 ≤ R)
    (hg : ∀ s N, 1 ≤ N →
      (∀ s', ∀ j ≤ (0 : ℤ), (expansionHom P (g s N) (branchPoint a b s')).coeff j =
        if s' = s ∧ j = -(N : ℤ) then 1 else 0) ∧
      (∀ i, i ≠ a → i ≠ b → ∀ j < -(n : ℤ), (expansionHom P (g s N) i).coeff j = 0) ∧
      ∀ y ∈ discExterior P r, ‖(g s N).1 y‖ ≤ M * R ^ N) :
    ∃ S, 0 < S ∧ ∀ f ∈ nodalFunctions P a b, ∀ A₀ : ℝ, 0 ≤ A₀ →
      (∀ y ∈ discExterior P r, ‖f.1 y‖ ≤ A₀) → ∃ u, u 0 = f ∧ IsNodalSeries P a b r S u ∧
      (∀ k, 1 ≤ k → ∀ i, i ≠ a → i ≠ b → ∀ j < -(n : ℤ), (expansionHom P (u k) i).coeff j = 0) ∧
      (∀ k, 1 ≤ k → u k ∈ Submodule.span ℂ (g false '' Icc 1 k ∪ g true '' Icc 1 k)) ∧
      ∀ k, ∀ y ∈ discExterior P r, ‖(u k).1 y‖ ≤ (A₀ + 1) * max M 1 * S ^ k := by
  have := hr.pos
  have : 0 < R := zero_lt_one.trans_le hR
  have : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  exact ⟨r⁻¹ * R * (1 + 2 * max M 1), by positivity,
    fun f hf A₀ hA₀ hA => exists_isNodalSeries_of_rate hr hR hg hf hA₀ hA⟩

/-- **Every function of the nodal curve extends across the smoothed node**, with terms in the span
of the branch functions and one rate of growth. -/
theorem exists_isNodalSeries (hr : IsDiscRadius P r) {n : ℕ} {M R : ℝ}
    {g : Bool → ℕ → markedFunctions P} (hR : 1 ≤ R)
    (hg : ∀ s N, 1 ≤ N →
      (∀ s', ∀ j ≤ (0 : ℤ), (expansionHom P (g s N) (branchPoint a b s')).coeff j =
        if s' = s ∧ j = -(N : ℤ) then 1 else 0) ∧
      (∀ i, i ≠ a → i ≠ b → ∀ j < -(n : ℤ), (expansionHom P (g s N) i).coeff j = 0) ∧
      ∀ y ∈ discExterior P r, ‖(g s N).1 y‖ ≤ M * R ^ N) :
    ∃ S, 0 < S ∧ ∀ f ∈ nodalFunctions P a b, ∃ u, u 0 = f ∧ IsNodalSeries P a b r S u ∧
      (∀ k, 1 ≤ k → ∀ i, i ≠ a → i ≠ b → ∀ j < -(n : ℤ), (expansionHom P (u k) i).coeff j = 0) ∧
      ∀ k, 1 ≤ k → u k ∈ Submodule.span ℂ (g false '' Icc 1 k ∪ g true '' Icc 1 k) := by
  obtain ⟨S, hS, h⟩ := exists_isNodalSeries_bound hr hR hg
  refine ⟨S, hS, fun f hf => ?_⟩
  obtain ⟨A₀, hA₀, hA⟩ := exists_norm_le_discExterior hr f
  obtain ⟨u, hu0, hu, hpoles, hspan, -⟩ := h f hf A₀ hA₀ hA
  exact ⟨u, hu0, hu, hpoles, hspan⟩

end FarTopology.ConformalBlocks

end
