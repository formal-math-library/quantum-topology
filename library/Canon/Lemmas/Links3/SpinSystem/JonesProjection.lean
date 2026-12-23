/-
Relations of the matrix units and Jones projections of the infinite tensor power of matrices.
-/
import Canon.Lemmas.Links3.SpinSystem.ConditionalExpectation
import Canon.Published3.SpinSystem.JonesProjection

/-!
# Relations of matrix units and Jones projections

The projections onto the maximally entangled vectors of pairs of sites satisfy the relations of
Temperley and Lieb and implement the conditional expectations.

* `Published3.LocalObservables.entangledProjection_eq_starProjection`: the line of the projection.
* `Published3.LocalObservables.entangledProjection_mul_mul`: the relation for three sites.
* `Published3.LocalObservables.entangledProjection_mul_mem_mul`: `e a e = E a e` for the expectation
  `E` that removes one of the two sites.
* `Published3.LocalObservables.condExp_entangledProjection`: the Markov property.
* `Published3.TensorPower.jonesProjection_mul_succ_mul` and the following ones: the same for the
  Jones projections.
-/

open Quantum.Lattice Published3.SpinSystem
open scoped InnerProductSpace

namespace Published3

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- The matrix of an operator consists of the coordinates of the images of the basis vectors. -/
theorem SpinSystem.opMatrix_apply {d : V → ℕ} {X : Finset V} (a : VolumeOp d X)
    (u v : ∀ z : X, Fin (d z)) : opMatrix a u v = a (EuclideanSpace.single v 1) u := by
  have h := Matrix.ofLp_toEuclideanCLM (𝕜 := ℂ) (opMatrix a) (EuclideanSpace.single v 1)
  rw [opMatrix, StarAlgEquiv.apply_symm_apply] at h
  rw [h]
  simp [opMatrix]

namespace LocalObservables

/-- The matrix unit `E_{kl}` is the image of this matrix in the tensor factor of the site. -/
theorem matrixUnit_eq (x : V) (k l : Fin n) :
    matrixUnit x k l = siteHom (d := fun _ : V => n) x (Matrix.single k l 1) := by
  rw [siteHom_apply, ← elementary_singleton (d := fun _ : V => n) fun _ => Matrix.single k l 1]
  rfl

/-- Matrix units at one site multiply like those of matrices. -/
theorem matrixUnit_mul (x : V) (k l p q : Fin n) :
    matrixUnit x k l * matrixUnit x p q = if l = p then matrixUnit x k q else 0 := by
  rw [matrixUnit_eq, matrixUnit_eq, ← map_mul]
  split_ifs with h
  · rw [h, Matrix.single_mul_single_same, one_mul, matrixUnit_eq]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, map_zero]

/-- The star of a matrix unit. -/
theorem star_matrixUnit (x : V) (k l : Fin n) : star (matrixUnit x k l) = matrixUnit x l k := by
  rw [matrixUnit_eq, ← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single,
    star_one, matrixUnit_eq]

/-- The diagonal matrix units at a site add up to the identity. -/
theorem sum_matrixUnit (x : V) : ∑ k : Fin n, matrixUnit x k k = 1 := by
  simp only [matrixUnit_eq]
  rw [← map_sum, Matrix.sum_single_one, map_one]

/-- Matrix units at different sites commute. -/
theorem commute_matrixUnit {x y : V} (h : x ≠ y) (k l p q : Fin n) :
    Commute (matrixUnit x k l) (matrixUnit y p q) := by
  rw [matrixUnit_eq, matrixUnit_eq]
  exact commute_siteHom h _ _

/-- A matrix at the site `x` is the sum of its entries times the matrix units. -/
theorem siteHom_eq_sum (x : V) (M : Matrix (Fin n) (Fin n) ℂ) :
    siteHom (d := fun _ : V => n) x M = ∑ k, ∑ l, M k l • matrixUnit x k l := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, matrixUnit_eq, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- A matrix unit commutes with the products over sets of other sites. -/
theorem commute_matrixUnit_elementary {x : V} {X : Finset V} (h : x ∉ X) (k l : Fin n)
    (u : V → Matrix (Fin n) (Fin n) ℂ) :
    Commute (matrixUnit x k l) (elementary (d := fun _ : V => n) X u) := by
  rw [matrixUnit_eq]
  exact commute_siteHom_elementary (d := fun _ : V => n) u h _

/-- The product of the matrix units `E_{kl}` at two sites is that of the matrices. -/
theorem matrixUnit_mul_matrixUnit {x y : V} (h : x ≠ y) (k l : Fin n) :
    matrixUnit x k l * matrixUnit y k l =
      elementary (d := fun _ : V => n) {x, y} fun _ => Matrix.single k l 1 := by
  rw [elementary_insert _ (by simpa using h), elementary_singleton, ← siteHom_apply, matrixUnit_eq,
    matrixUnit_eq]

/-- The matrix units of a site span its algebra. -/
theorem span_matrixUnit (x : V) :
    Submodule.span ℂ (Set.range fun p : Fin n × Fin n => matrixUnit x p.1 p.2) =
      (supportedOn (d := fun _ : V => n) {x}).toSubalgebra.toSubmodule := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun a ha => ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  · refine (Submodule.Quotient.mk_eq_zero _).1 (ext_supportedOn (f := (Submodule.span ℂ
      (Set.range fun p : Fin n × Fin n => matrixUnit x p.1 p.2)).mkQ) (g := 0) (fun u => ?_) ha)
    rw [elementary_singleton, ← siteHom_apply, siteHom_eq_sum]
    exact (Submodule.Quotient.mk_eq_zero _).2 (sum_mem fun k _ => sum_mem fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, l), rfl⟩))

variable {x y z : V}

/-- The element of two sites is the orthogonal projection onto the line of the vector
`∑ e_k ⊗ e_k`. -/
theorem entangledProjection_eq_starProjection (h : x ≠ y) :
    entangledProjection x y = of (d := fun _ : V => n) {x, y} (Submodule.starProjection
      (ℂ ∙ ∑ k : Fin n, EuclideanSpace.single (fun _ : ({x, y} : Finset V) => k) (1 : ℂ))) := by
  have h1 : entangledProjection x y = of (d := fun _ : V => n) {x, y} ((n : ℂ)⁻¹ • ∑ k, ∑ l,
      productOp fun _ => Matrix.single k l 1) := by
    simp only [entangledProjection, matrixUnit_mul_matrixUnit h, map_smul, map_sum]
    rfl
  rw [h1]
  refine congrArg _ (opMatrix_injective (Matrix.ext fun u v => ?_))
  set Ω := ∑ k : Fin n, EuclideanSpace.single (fun _ : ({x, y} : Finset V) => k) (1 : ℂ) with hΩ
  have hv : ∀ w, Ω w = ∑ k, if w = fun _ => k then (1 : ℂ) else 0 := fun w => by
    simp [hΩ, Pi.single_apply]
  have hn : ‖Ω‖ ^ 2 = n := by
    have h2 : ⟪Ω, Ω⟫_ℂ = n := by
      conv_lhs => rw [hΩ, inner_sum]
      simp only [← hΩ, EuclideanSpace.inner_single_right, hv]
      simp [funext_iff]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h2]
    simp
  have h3 : opMatrix ((n : ℂ)⁻¹ • ∑ k, ∑ l, productOp (d := fun _ : V => n) (Λ := {x, y})
      fun _ => Matrix.single k l 1) = (n : ℂ)⁻¹ • ∑ k, ∑ l, opMatrix (productOp
        (d := fun _ : V => n) (Λ := {x, y}) fun _ => Matrix.single k l 1) := by
    simp only [opMatrix, map_sum, map_smul]
  have key : ∀ k l : Fin n, (∏ z : ({x, y} : Finset V), Matrix.single k l (1 : ℂ) (u z) (v z)) =
      (if u = fun _ => k then 1 else 0) * if v = fun _ => l then 1 else 0 := fun k l => by
    simp only [Matrix.single_apply, Fintype.prod_boole, forall_and, funext_iff, eq_comm (a := k),
      eq_comm (a := l)]
    simp only [ite_and, ite_mul, one_mul, zero_mul]
  rw [h3, opMatrix_apply, Submodule.starProjection_singleton, hn, EuclideanSpace.inner_single_right]
  simp only [PiLp.smul_apply, hv, Matrix.smul_apply, Matrix.sum_apply, opMatrix_productOp, key,
    ← Finset.sum_mul_sum]
  simp [div_eq_inv_mul, mul_comm, mul_left_comm]

/-- The two sites play the same role. -/
theorem entangledProjection_comm (h : x ≠ y) :
    entangledProjection (n := n) x y = entangledProjection y x := by
  rw [entangledProjection, entangledProjection]
  simp only [(commute_matrixUnit h _ _ _ _).eq]

/-- The element is self-adjoint. -/
theorem star_entangledProjection (h : x ≠ y) :
    star (entangledProjection (n := n) x y) = entangledProjection x y := by
  simp only [entangledProjection, star_smul, star_sum, star_mul, star_matrixUnit, star_inv₀,
    star_natCast]
  rw [Finset.sum_comm]
  simp only [(commute_matrixUnit h _ _ _ _).eq]

/-- A matrix unit at `y` times the projection. -/
theorem matrixUnit_mul_entangledProjection (h : x ≠ y) (p q : Fin n) :
    matrixUnit y p q * entangledProjection x y =
      (n : ℂ)⁻¹ • ∑ s, matrixUnit x q s * matrixUnit y p s := by
  have key : ∀ r s, matrixUnit y p q * (matrixUnit x r s * matrixUnit y r s) =
      if q = r then matrixUnit x r s * matrixUnit y p s else 0 := fun r s => by
    rw [← mul_assoc, ← (commute_matrixUnit h r s p q).eq, mul_assoc, matrixUnit_mul]
    split_ifs <;> simp
  simp only [entangledProjection, mul_smul_comm, Finset.mul_sum, key]
  rw [Finset.sum_comm]
  simp

/-- Between two copies of the projection a matrix unit at `y` is replaced by its normalised
trace. -/
theorem entangledProjection_mul_matrixUnit_mul (h : x ≠ y) (p q : Fin n) :
    entangledProjection x y * (matrixUnit y p q * entangledProjection x y) =
      (if p = q then (n : ℂ)⁻¹ else 0) • entangledProjection x y := by
  have key : ∀ k l s, matrixUnit x k l * matrixUnit y k l * (matrixUnit x q s * matrixUnit y p s) =
      if l = q then if p = q then matrixUnit x k s * matrixUnit y k s else 0 else 0 := by
    intro k l s
    rw [mul_assoc, ← mul_assoc (matrixUnit y k l), ← (commute_matrixUnit h q s k l).eq, mul_assoc,
      ← mul_assoc, matrixUnit_mul, matrixUnit_mul]
    by_cases hl : l = q
    · subst hl
      simp [eq_comm]
    · simp [hl]
  rw [matrixUnit_mul_entangledProjection h]
  conv_lhs => rw [entangledProjection]
  simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, key]
  by_cases hpq : p = q
  · simp only [if_pos hpq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.smul_sum, Finset.sum_comm]
    rfl
  · simp [hpq]

/-- Between two copies of the projection a matrix at `y` is replaced by its normalised trace. -/
theorem entangledProjection_mul_siteHom_mul (h : x ≠ y) (M : Matrix (Fin n) (Fin n) ℂ) :
    entangledProjection x y * siteHom (d := fun _ : V => n) y M * entangledProjection x y =
      ((n : ℂ)⁻¹ * M.trace) • entangledProjection x y := by
  rw [siteHom_eq_sum, mul_assoc]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    entangledProjection_mul_matrixUnit_mul h]
  simp [Matrix.trace, Finset.mul_sum, Finset.sum_smul, smul_smul, mul_comm]

/-- An element commuting with the matrix units at `x` and `y` commutes with the projection. -/
theorem commute_entangledProjection {a : LocalObservables fun _ : V => n}
    (hx : ∀ k l, Commute (matrixUnit x k l) a) (hy : ∀ k l, Commute (matrixUnit y k l) a) :
    Commute (entangledProjection x y) a :=
  Commute.smul_left (Commute.sum_left _ _ _ fun k _ => Commute.sum_left _ _ _ fun l _ =>
    (hx k l).mul_left (hy k l)) _

/-- The relation of Temperley and Lieb for the pairs `x`, `y` and `y`, `z` of three sites. -/
theorem entangledProjection_mul_mul (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    entangledProjection x y * entangledProjection y z * entangledProjection x y =
      ((n : ℂ) ^ 2)⁻¹ • entangledProjection (n := n) x y := by
  have hz : ∀ p q, Commute (entangledProjection (n := n) x y) (matrixUnit z p q) :=
    fun p q => commute_entangledProjection (fun k l => commute_matrixUnit hxz k l p q)
      fun k l => commute_matrixUnit hyz k l p q
  have key : ∀ p q : Fin n, entangledProjection x y * (matrixUnit y p q * matrixUnit z p q) *
      entangledProjection x y =
        (if p = q then (n : ℂ)⁻¹ else 0) • (entangledProjection x y * matrixUnit z p q) :=
    fun p q => by
      rw [mul_assoc, mul_assoc, ← (hz p q).eq, ← mul_assoc (matrixUnit y p q), ← mul_assoc,
        entangledProjection_mul_matrixUnit_mul hxy, smul_mul_assoc]
  conv_lhs => rw [entangledProjection.eq_def y z]
  simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm, key]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.smul_sum, ← Finset.mul_sum, sum_matrixUnit, mul_one, smul_smul, sq, mul_inv]

/-- The element lies in the algebra of the two sites. -/
theorem entangledProjection_mem (h : x ≠ y) :
    entangledProjection (n := n) x y ∈ supportedOn {x, y} := by
  refine SMulMemClass.smul_mem _ (sum_mem fun k _ => sum_mem fun l _ => ?_)
  rw [matrixUnit_mul_matrixUnit h]
  exact elementary_mem _ _

section NeZero

variable [NeZero n]

/-- The element is idempotent. -/
theorem isIdempotentElem_entangledProjection (h : x ≠ y) :
    IsIdempotentElem (entangledProjection (n := n) x y) := by
  have h1 := entangledProjection_mul_siteHom_mul h (1 : Matrix (Fin n) (Fin n) ℂ)
  rwa [map_one, mul_one, Matrix.trace_one, Fintype.card_fin, inv_mul_cancel₀
    (Nat.cast_ne_zero.2 (NeZero.ne n)), one_smul] at h1

/-- The trace of a matrix unit. -/
theorem normalizedTrace_matrixUnit (x : V) (k l : Fin n) :
    normalizedTrace (matrixUnit x k l) = if k = l then (n : ℂ)⁻¹ else 0 := by
  rw [matrixUnit_eq, siteHom_apply, normalizedTrace_elementary, Finset.prod_singleton, atSite_self]
  split_ifs with h
  · simp [h]
  · simp [Matrix.trace_single_eq_of_ne _ _ _ h]

/-- The trace is `n ^ (-2)`. -/
theorem normalizedTrace_entangledProjection (h : x ≠ y) :
    normalizedTrace (entangledProjection (n := n) x y) = ((n : ℂ) ^ 2)⁻¹ := by
  have key : ∀ k l : Fin n, normalizedTrace (matrixUnit x k l * matrixUnit y k l) =
      if k = l then ((n : ℂ) ^ 2)⁻¹ else 0 := fun k l => by
    rw [matrixUnit_mul_matrixUnit h, normalizedTrace_elementary, Finset.prod_pair h]
    split_ifs with hkl
    · subst hkl
      simp [sq]
    · simp [Matrix.trace_single_eq_of_ne _ _ _ hkl]
  simp [entangledProjection, key, NeZero.ne n]

/-- The projection implements the conditional expectation that removes one of its sites: if `a` is
an element of the algebra of `X` and the site `y`, and `x` is a further site, then `e a e = E a e`
for the projection `e` of `x` and `y` and the expectation `E` onto the algebra of `X`. -/
theorem entangledProjection_mul_mem_mul {X : Finset V} (hy : y ∉ X) (hx : x ∉ insert y X)
    {a : LocalObservables fun _ : V => n} (ha : a ∈ supportedOn (insert y X)) :
    entangledProjection x y * a * entangledProjection x y =
      condExp X a * entangledProjection x y := by
  have hxy : x ≠ y := fun h => hx (h ▸ Finset.mem_insert_self x X)
  have hc : ∀ u : V → Matrix (Fin n) (Fin n) ℂ,
      Commute (entangledProjection x y) (elementary (d := fun _ : V => n) X u) := fun u =>
    commute_entangledProjection
      (fun k l => commute_matrixUnit_elementary (fun h => hx (Finset.mem_insert_of_mem h)) k l u)
      fun k l => commute_matrixUnit_elementary hy k l u
  have key : ∀ u : V → Matrix (Fin n) (Fin n) ℂ,
      entangledProjection x y * elementary (d := fun _ : V => n) (insert y X) u *
        entangledProjection x y =
      condExp X (elementary (d := fun _ : V => n) (insert y X) u) * entangledProjection x y :=
    fun u => by
      rw [condExp_elementary_of_subset (Finset.subset_insert y X), elementary_insert _ hy,
        ← mul_assoc, mul_assoc _ _ (entangledProjection x y), ← (hc u).eq, ← mul_assoc,
        entangledProjection_mul_siteHom_mul hxy, smul_mul_assoc, (hc u).eq,
        Finset.insert_sdiff_cancel hy, Finset.prod_singleton, smul_mul_assoc]
  have h := ext_supportedOn (f := LinearMap.mulRight ℂ (entangledProjection x y) ∘ₗ
    LinearMap.mulLeft ℂ (entangledProjection x y))
    (g := LinearMap.mulRight ℂ (entangledProjection x y) ∘ₗ condExp X) (fun u => by
      simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
        using key u) ha
  simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] using h

/-- The expectation of a matrix unit outside the set of sites. -/
theorem condExp_matrixUnit {X : Finset V} (h : x ∉ X) (k l : Fin n) :
    condExp X (matrixUnit x k l) = (if k = l then (n : ℂ)⁻¹ else 0) • 1 := by
  rw [matrixUnit_eq, siteHom_apply, condExp_elementary,
    elementary_congr (v := fun _ => (if k = l then (n : ℂ)⁻¹ else 0) • 1) fun y hy => by
      obtain rfl := Finset.mem_singleton.1 hy
      rw [if_neg h, atSite_self]
      split_ifs with hkl
      · simp [hkl]
      · simp [Matrix.trace_single_eq_of_ne _ _ _ hkl]]
  have h1 := elementary_smul (d := fun _ : V => n) (fun _ => 1) {x}
    fun _ => if k = l then (n : ℂ)⁻¹ else 0
  rwa [Finset.prod_singleton, elementary_one] at h1

/-- The Markov property: the expectation of the projection onto the algebra of a set that contains
one of the two sites is `n ^ (-2)`. -/
theorem condExp_entangledProjection {X : Finset V} (hx : x ∈ X) (hy : y ∉ X) :
    condExp X (entangledProjection (n := n) x y) = ((n : ℂ) ^ 2)⁻¹ • 1 := by
  have hX : ∀ k l : Fin n, matrixUnit x k l ∈ supportedOn X := fun k l => by
    rw [matrixUnit_eq, siteHom_apply, elementary_of_subset _ (Finset.singleton_subset_iff.2 hx)]
    exact elementary_mem _ _
  simp only [entangledProjection, map_smul, map_sum, condExp_mul_left (hX _ _),
    condExp_matrixUnit hy, mul_smul_comm, mul_one]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.smul_sum, sum_matrixUnit, smul_smul, sq, mul_inv]

end NeZero

end LocalObservables

namespace TensorPower

open LocalObservables

/-- The Jones projection `e_k` lies in the algebra of the sites `k` and `k + 1`. -/
theorem jonesProjection_mem (k : ℕ) :
    (jonesProjection k : TensorPower n) ∈ supportedOn {k, k + 1} :=
  entangledProjection_mem k.succ_ne_self.symm

/-- The relation `e_k e_{k + 1} e_k = n ^ (-2) e_k`. -/
theorem jonesProjection_mul_succ_mul (k : ℕ) :
    jonesProjection k * jonesProjection (k + 1) * jonesProjection k =
      ((n : ℂ) ^ 2)⁻¹ • (jonesProjection k : TensorPower n) :=
  entangledProjection_mul_mul (by omega) (by omega) (by omega)

/-- The relation `e_{k + 1} e_k e_{k + 1} = n ^ (-2) e_{k + 1}`. -/
theorem jonesProjection_succ_mul_mul (k : ℕ) :
    jonesProjection (k + 1) * jonesProjection k * jonesProjection (k + 1) =
      ((n : ℂ) ^ 2)⁻¹ • (jonesProjection (k + 1) : TensorPower n) := by
  rw [jonesProjection, jonesProjection, entangledProjection_comm (x := k + 1) (by omega),
    entangledProjection_comm (x := k) (by omega)]
  exact entangledProjection_mul_mul (by omega) (by omega) (by omega)

/-- Distant Jones projections commute. -/
theorem commute_jonesProjection {j k : ℕ} (h : j + 2 ≤ k) :
    Commute (jonesProjection j : TensorPower n) (jonesProjection k) :=
  commute_entangledProjection
    (fun _ _ => (commute_entangledProjection (fun _ _ => commute_matrixUnit (by omega) _ _ _ _)
      fun _ _ => commute_matrixUnit (by omega) _ _ _ _).symm)
    fun _ _ => (commute_entangledProjection (fun _ _ => commute_matrixUnit (by omega) _ _ _ _)
      fun _ _ => commute_matrixUnit (by omega) _ _ _ _).symm

variable [NeZero n]

/-- The Jones projections are projections. -/
theorem isStarProjection_jonesProjection (k : ℕ) :
    IsStarProjection (jonesProjection k : TensorPower n) :=
  ⟨isIdempotentElem_entangledProjection k.succ_ne_self.symm,
    star_entangledProjection k.succ_ne_self.symm⟩

/-- The Jones projections have trace `n ^ (-2)`, the inverse of the index. -/
theorem normalizedTrace_jonesProjection (k : ℕ) :
    normalizedTrace (jonesProjection k : TensorPower n) = ((n : ℂ) ^ 2)⁻¹ :=
  normalizedTrace_entangledProjection k.succ_ne_self.symm

/-- The Jones projection `e_k` implements the conditional expectation from the algebra of the sites
`0, …, k` onto that of the sites `0, …, k - 1`. -/
theorem jonesProjection_mul_mem_mul (k : ℕ) {a : TensorPower n}
    (ha : a ∈ supportedOn (Finset.range (k + 1))) :
    jonesProjection k * a * jonesProjection k = condExp (Finset.range k) a * jonesProjection k := by
  rw [jonesProjection, entangledProjection_comm (x := k) (by omega)]
  rw [Finset.range_add_one] at ha
  exact entangledProjection_mul_mem_mul Finset.notMem_range_self (by simp) ha

/-- Neighbouring Jones projections commute only if there is one level at each site. -/
theorem jonesProjection_mul_succ_comm_iff (k : ℕ) :
    jonesProjection k * jonesProjection (k + 1) =
      (jonesProjection (k + 1) * jonesProjection k : TensorPower n) ↔ n = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have hn : ((n : ℂ) ^ 2)⁻¹ ≠ 0 := by simp [NeZero.ne n]
    have he := (isStarProjection_jonesProjection (n := n) k).isIdempotentElem.eq
    have hf := (isStarProjection_jonesProjection (n := n) (k + 1)).isIdempotentElem.eq
    have h1 := jonesProjection_mul_succ_mul (n := n) k
    have h2 := jonesProjection_succ_mul_mul (n := n) k
    rw [h, mul_assoc, he] at h1
    rw [← h, mul_assoc, hf, h] at h2
    have h3 := smul_right_injective _ hn (h1.symm.trans h2)
    rw [← h3, he] at h1
    have h4 := congrArg normalizedTrace h1
    rw [map_smul, normalizedTrace_jonesProjection, smul_eq_mul, eq_comm, mul_eq_right₀ hn,
      inv_eq_one] at h4
    exact (Nat.pow_eq_one.1 (by exact_mod_cast h4)).resolve_right two_ne_zero
  · rintro rfl
    have h0 : ∀ x : ℕ, matrixUnit x (0 : Fin 1) 0 = 1 := fun x => by
      simpa using sum_matrixUnit (n := 1) x
    simp [jonesProjection, entangledProjection, h0]

end TensorPower

end Published3
