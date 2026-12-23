/-
The quantum trace of the triangle is the universal algebra map that kills the bad corner arcs.
-/
import Canon.Lemmas.QuantumTrace.TriangleTraceExists
import Canon.Lemmas.QuantumTorus.Presentation

/-!
# The kernel of the quantum trace of the triangle

The balanced Chekhov–Fock algebra of a triangle is a quantum torus of rank three: it is
presented by the three monomials `Z ^ k_i`, where `k_i` is the weight that is `0` at the edge
of the side `i` and `1` at the two other edges, with the relations
`Z ^ k_{i+1} Z ^ k_i = q² Z ^ k_i Z ^ k_{i+1}`.  On the other side, in every quotient of Lê's
presented algebra of the triangle in which the generators `α_k(-, +)` vanish, the generators
`α_k(+, +)` are invertible, with the `α_k(-, -)` as inverses, and satisfy the same relations.
So an algebra map on the stated skein algebra of a triangle that kills the corner arcs with the
states `(-, +)` factors through the quantum trace of the triangle.

## Main results

* `Skein.ChekhovFock.exists_algHom_balanced_of_units`: the presentation of the balanced
  Chekhov–Fock algebra of a triangle by three units.
* `Skein.exists_algHom_comp_eq_of_triangleValues`: an algebra map on the stated skein algebra
  of a smooth ideal triangle that kills the vertical arcs with the states `(-, +)` factors
  through the algebra map with the values of the quantum trace of the triangle.
* `Skein.mem_of_apply_eq_zero_of_triangleValues`: the kernel of that map lies in every
  two-sided ideal that contains these arcs.
-/

noncomputable section

namespace Skein

namespace TriangleAlgebra

variable {R : Type*} [CommRing R] {r : Rˣ} {B : Type*} [Ring B] [Algebra R B]

/-- If an algebra map on the presented algebra sends the generators `α_k(-, +)` to `0`, the
image of `α_k(+, +)` times the image of `α_k(-, -)` is `1`, by relation (42). -/
theorem map_gen_pos_pos_mul_map_gen_neg_neg (φ : TriangleAlgebra R r →ₐ[R] B)
    (h : ∀ k : Fin 3, φ (gen R r (k, -1, 1)) = 0) (k : Fin 3) :
    φ (gen R r (k, 1, 1)) * φ (gen R r (k, -1, -1)) = 1 := by
  have h1 := congrArg φ (gen_mul_gen_first R r k 1 (-1))
  rw [map_mul, h k, zero_mul, map_sub, map_smul, map_mul, AlgHom.commutes,
    pow_five_mul_cup_one_neg_one, Algebra.algebraMap_eq_smul_one, eq_comm, sub_eq_zero] at h1
  exact (Units.isUnit (r ^ 4)).smul_left_cancel.1 h1

/-- If an algebra map on the presented algebra sends the generators `α_k(-, +)` to `0`, the
image of `α_k(-, -)` times the image of `α_k(+, +)` is `1`, by relation (42). -/
theorem map_gen_neg_neg_mul_map_gen_pos_pos (φ : TriangleAlgebra R r →ₐ[R] B)
    (h : ∀ k : Fin 3, φ (gen R r (k, -1, 1)) = 0) (k : Fin 3) :
    φ (gen R r (k, -1, -1)) * φ (gen R r (k, 1, 1)) = 1 := by
  have h1 := congrArg φ (gen_mul_gen_first R r k (-1) 1)
  rw [map_mul, map_sub, map_smul, map_mul, h k, mul_zero, smul_zero, zero_sub, AlgHom.commutes,
    cup_neg_one_one, mul_neg, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one, map_neg,
    map_one, neg_neg] at h1
  exact h1

/-- The images of the generators `α_k(+, +)` under an algebra map commute up to `r ^ 2`, by
relation (41). -/
theorem map_gen_pos_pos_mul_map_gen_pos_pos (φ : TriangleAlgebra R r →ₐ[R] B) (k : Fin 3) :
    φ (gen R r (k + 1, 1, 1)) * φ (gen R r (k, 1, 1)) =
      ((r ^ 2 : Rˣ) : R) • (φ (gen R r (k, 1, 1)) * φ (gen R r (k + 1, 1, 1))) := by
  have h1 := congrArg φ (gen_mul_gen_exchange R r k 1 1 1 1)
  rw [map_mul, map_sub, map_smul, map_mul, cup_self, mul_zero, zero_smul, map_zero,
    sub_zero] at h1
  exact h1

end TriangleAlgebra

namespace ChekhovFock

variable {F : Type*} {R : Type*} [CommRing R]

/-- The corner weights of a triangle as a map of lattices: it sends `n : Fin 3 → ℤ` to the sum
of the `n i • k_i`, where `k_i` is the weight on the edges that is `0` at the edge of the side
`i` of the face `f` and `1` at the other edges. -/
def cornerLattice (side : F → Fin 3 → Fin 3) (f : F) : (Fin 3 → ℤ) →+ (Fin 3 → ℤ) where
  toFun n e := ∑ i, n i * (if e = side f i then 0 else 1)
  map_zero' := by
    funext e
    simp
  map_add' a b := by
    funext e
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The corner lattice map sends the basis weight of `i`, with the coefficient `c`, to `c`
times the corner weight `k_i`. -/
theorem cornerLattice_single (side : F → Fin 3 → Fin 3) (f : F) (i : Fin 3) (c : ℤ) :
    cornerLattice side f (Pi.single i c) = fun e => if e = side f i then 0 else c := by
  funext e
  change ∑ j, (Pi.single i c : Fin 3 → ℤ) j * (if e = side f j then 0 else 1) = _
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  split_ifs <;> simp

/-- The value of the corner lattice map at the edge of the side `j`: the sum of the two other
coefficients. -/
theorem cornerLattice_apply_side (side : F → Fin 3 → Fin 3) (f : F)
    (hf : Function.Injective (side f)) (n : Fin 3 → ℤ) (j : Fin 3) :
    cornerLattice side f n (side f j) = n (j + 1) + n (j + 2) := by
  change ∑ i, n i * (if side f j = side f i then 0 else 1) = _
  rw [Fin.sum_univ_three]
  fin_cases j
  · simp [hf.eq_iff]
  · simp [hf.eq_iff]
    ring
  · simp [hf.eq_iff]

/-- The corner lattice map of a triangle with three different sides is injective. -/
theorem cornerLattice_injective (side : F → Fin 3 → Fin 3) (f : F)
    (hf : Function.Injective (side f)) : Function.Injective (cornerLattice side f) := by
  intro a b hab
  have h := fun j => (cornerLattice_apply_side side f hf a j).symm.trans
    ((congrFun hab (side f j)).trans (cornerLattice_apply_side side f hf b j))
  have h0 : a 1 + a 2 = b 1 + b 2 := h 0
  have h1 : a 2 + a 0 = b 2 + b 0 := h 1
  have h2 : a 0 + a 1 = b 0 + b 1 := h 2
  funext j
  fin_cases j
  · change a 0 = b 0
    omega
  · change a 1 = b 1
    omega
  · change a 2 = b 2
    omega

/-- The image of the corner lattice map is the lattice of balanced weights of the triangle. -/
theorem mrange_cornerLattice [Subsingleton F] (side : F → Fin 3 → Fin 3) (f : F)
    (hf : Function.Injective (side f)) :
    AddMonoidHom.mrange (cornerLattice side f) =
      (Surface.balancedExponents side).toAddSubmonoid := by
  ext a
  constructor
  · rintro ⟨n, rfl⟩ g
    obtain rfl := Subsingleton.elim f g
    rw [cornerLattice_apply_side side f hf, cornerLattice_apply_side side f hf,
      cornerLattice_apply_side side f hf]
    refine ⟨n 0 + n 1 + n 2, ?_⟩
    change n 1 + n 2 + (n 2 + n 0) + (n 0 + n 1) = _
    ring
  · intro ha
    obtain ⟨c, hc⟩ := ha f
    refine ⟨fun i => c - a (side f i), ?_⟩
    funext e
    obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 hf) e
    rw [cornerLattice_apply_side side f hf]
    fin_cases j
    · change c - a (side f 1) + (c - a (side f 2)) = a (side f 0)
      omega
    · change c - a (side f 2) + (c - a (side f 0)) = a (side f 1)
      omega
    · change c - a (side f 0) + (c - a (side f 1)) = a (side f 2)
      omega

variable [Fintype F]

/-- The edge form of a triangle in the coordinates of the corner weights: the pull-back of the
edge form along the corner lattice map. -/
def cornerForm (side : F → Fin 3 → Fin 3) (f : F) : (Fin 3 → ℤ) →+ (Fin 3 → ℤ) →+ ℤ :=
  ((Surface.edgeForm side).compl₂ (cornerLattice side f)).comp (cornerLattice side f)

/-- The corner form is antisymmetric. -/
theorem cornerForm_antisymm (side : F → Fin 3 → Fin 3) (f : F) (a b : Fin 3 → ℤ) :
    cornerForm side f b a = -cornerForm side f a b :=
  Surface.edgeForm_antisymm side _ _

/-- The corner form on the basis weights: the corner weights `k_{j+1}` and `k_j` pair to `1`. -/
theorem cornerForm_single_single [Subsingleton F] (side : F → Fin 3 → Fin 3) (f : F)
    (hf : Function.Injective (side f)) (i j : Fin 3) :
    cornerForm side f (Pi.single i 1) (Pi.single j 1) =
      if i = j then 0 else if i = j + 1 then 1 else -1 := by
  change Surface.edgeForm side (cornerLattice side f (Pi.single i 1))
    (cornerLattice side f (Pi.single j 1)) = _
  rw [cornerLattice_single, cornerLattice_single, Surface.edgeForm_apply,
    Fintype.sum_subsingleton _ f, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [hf.eq_iff]

/-- The quantum torus of the corner form maps to the Chekhov–Fock algebra of the triangle: the
basis vector of `n` goes to the Weyl ordered monomial of the sum of the `n i • k_i`. -/
def cornerTorusHom (q : Rˣ) (side : F → Fin 3 → Fin 3) (f : F) :
    QuantumTorus R q (cornerForm side f) →ₐ[R] ChekhovFock R q side :=
  QuantumTorus.map (cornerLattice side f) fun _ _ => rfl

/-- The map of the quantum torus of the corner form sends the basis vector of `n` to the Weyl
ordered monomial of the image of `n` under the corner lattice map. -/
theorem cornerTorusHom_e (q : Rˣ) (side : F → Fin 3 → Fin 3) (f : F) (n : Fin 3 → ℤ) :
    cornerTorusHom (R := R) q side f (QuantumTorus.e q (cornerForm side f) n) =
      monomial q side (cornerLattice side f n) := by
  rw [monomial_eq_e]
  exact QuantumTorus.map_e _ _ n

/-- The map of the quantum torus of the corner form to the Chekhov–Fock algebra of a triangle
with three different sides is injective. -/
theorem cornerTorusHom_injective (q : Rˣ) (side : F → Fin 3 → Fin 3) (f : F)
    (hf : Function.Injective (side f)) :
    Function.Injective (cornerTorusHom (R := R) q side f) :=
  QuantumTorus.injective_of_forall_e (cornerTorusHom q side f).toLinearMap
    (cornerLattice side f) (cornerLattice_injective side f hf) fun n => QuantumTorus.map_e _ _ n

/-- The image of the quantum torus of the corner form in the Chekhov–Fock algebra of a triangle
with three different sides is the balanced subalgebra. -/
theorem range_cornerTorusHom [Subsingleton F] (q : Rˣ) (side : F → Fin 3 → Fin 3) (f : F)
    (hf : Function.Injective (side f)) :
    (cornerTorusHom (R := R) q side f).range = balanced q side := by
  have h := QuantumTorus.range_of_forall_e (cornerTorusHom (R := R) q side f)
    (cornerLattice side f) fun n => QuantumTorus.map_e _ _ n
  rw [mrange_cornerLattice side f hf] at h
  exact h

/-- **The balanced Chekhov–Fock algebra of a triangle is presented by three units.**  Let
`u 0`, `u 1`, `u 2` be units of an algebra `B` with `u (i + 1) * u i = q ^ 2 • (u i * u (i + 1))`
for all `i`.  Then there is an algebra map from the balanced Chekhov–Fock algebra of a triangle
with three different sides to `B` that sends, for every `i`, the monomial `Z ^ k_i` to `u i` and
the monomial `Z ^ (-k_i)` to the inverse of `u i`, where `k_i` is the weight that is `0` at the
edge of the side `i` and `1` at the two other edges. -/
theorem exists_algHom_balanced_of_units [Subsingleton F] (q : Rˣ) (side : F → Fin 3 → Fin 3)
    (f : F) (hf : Function.Injective (side f)) {B : Type*} [Ring B] [Algebra R B] (u : Fin 3 → Bˣ)
    (hu : ∀ i, (u (i + 1) : B) * u i = ((q ^ 2 : Rˣ) : R) • ((u i : B) * u (i + 1))) :
    ∃ g : balanced (R := R) q side →ₐ[R] B, ∀ (i : Fin 3) (ε : ℤˣ) (x : balanced (R := R) q side),
      (x : ChekhovFock R q side) = monomial q side (fun e => if e = side f i then 0 else (ε : ℤ)) →
      g x = ((u i ^ (ε : ℤ) : Bˣ) : B) := by
  have hu' : ∀ i j, (u i : B) * u j =
      ((q ^ (2 * cornerForm side f (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) •
        ((u j : B) * u i) := by
    intro i j
    rw [cornerForm_single_single side f hf]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, mul_zero, zpow_zero, Units.val_one, one_smul]
    · rw [if_neg hij]
      by_cases hij' : i = j + 1
      · subst hij'
        rw [if_pos rfl, mul_one]
        exact hu j
      · rw [if_neg hij']
        obtain rfl : j = i + 1 := by
          revert i j
          decide
        have e : ((q ^ (2 * (-1 : ℤ)) : Rˣ) : R) * ((q ^ 2 : Rˣ) : R) = 1 := by
          rw [← Units.val_mul, ← zpow_natCast, ← zpow_add]
          norm_num
        rw [hu i, smul_smul, e, one_smul]
  obtain ⟨φ, hφ⟩ := QuantumTorus.exists_algHom_single q (cornerForm side f)
    (cornerForm_antisymm side f) u hu'
  have hφ' : ∀ (i : Fin 3) (ε : ℤˣ), φ (QuantumTorus.e q (cornerForm side f)
      (Pi.single i (ε : ℤ))) = ((u i ^ (ε : ℤ) : Bˣ) : B) := by
    intro i ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [Units.val_one, zpow_one]
      exact hφ i
    · have h1 := congrArg φ (QuantumTorus.e_neg_mul_e (q := q) (ω := cornerForm side f)
        (Pi.single i 1))
      have h0 : cornerForm side f (Pi.single i 1) (Pi.single i 1) = 0 := by
        have := cornerForm_antisymm side f (Pi.single i 1) (Pi.single i 1)
        omega
      rw [map_mul, hφ i, h0, neg_zero, zpow_zero, Units.val_one, one_smul, map_one] at h1
      have h2 : (Pi.single i (((-1 : ℤˣ) : ℤ)) : Fin 3 → ℤ) = -Pi.single i 1 := by
        rw [← Pi.single_neg]
        rfl
      rw [h2, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
      exact Units.eq_inv_of_mul_eq_one_right h1
  have hι := cornerTorusHom_injective (R := R) q side f hf
  have hle : balanced (R := R) q side ≤ (cornerTorusHom (R := R) q side f).range :=
    le_of_eq (range_cornerTorusHom q side f hf).symm
  refine ⟨φ.comp ((AlgEquiv.ofInjective (cornerTorusHom (R := R) q side f) hι).symm.toAlgHom.comp
    (Subalgebra.inclusion hle)), fun i ε x hx => ?_⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hφ' i ε]
  congr 1
  change (AlgEquiv.ofInjective (cornerTorusHom (R := R) q side f) hι).symm
    (Subalgebra.inclusion hle x) = _
  rw [AlgEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  change (x : ChekhovFock R q side) = cornerTorusHom q side f _
  rw [cornerTorusHom_e, cornerLattice_single, hx]

end ChekhovFock

section Triangle

open Surface
open scoped Manifold ContDiff

variable {R : Type*} [CommRing R] {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The quantum trace of the triangle is the universal algebra map that kills the arcs with
the states `(-, +)`.**  Let `T` be the algebra map from the stated skein algebra of a smooth
ideal triangle to its balanced Chekhov–Fock algebra with the values of the quantum trace of the
triangle, and let `π` be an algebra map from the stated skein algebra to an algebra `B` that
sends to `0` the vertical arcs from a side `i + 2` to the side `i + 1` with the states `(-, +)`.
Then `π` factors through `T`. -/
theorem exists_algHom_comp_eq_of_triangleValues {r : Rˣ} (hτ : τ.IsSmooth (𝓡∂ 2) o)
    {T : StatedSkein o R r →ₐ[R] ChekhovFock.balanced (R := R) r τ.side}
    (hT : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε : ℤˣ),
      p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) → p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) →
      (K.IsVerticalArc p₁ p₂ (-1) 1 → T (StatedSkein.mk o R r K) = 0) ∧
      (K.IsVerticalArc p₁ p₂ ε ε →
        (T (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
          ChekhovFock.monomial r τ.side fun e => if e = τ.side () i then 0 else (ε : ℤ)))
    {B : Type*} [Ring B] [Algebra R B] (π : StatedSkein o R r →ₐ[R] B)
    (hπ : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ (-1) 1 → p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) →
      p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) → π (StatedSkein.mk o R r K) = 0) :
    ∃ g : ChekhovFock.balanced (R := R) r τ.side →ₐ[R] B, g.comp T = π := by
  obtain ⟨φ, hφ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o τ hτ ()
    (IdealTriangulation.side_unit_injective τ) R r
  have h0 : ∀ k : Fin 3, π.comp φ.toAlgHom (TriangleAlgebra.gen R r (k, -1, 1)) = 0 := by
    intro k
    obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ k (-1) 1
    have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (k + 2 + 2)) := by
      rwa [(by decide : ∀ k : Fin 3, k + 2 + 2 = k + 1) k]
    have h₂' : p₂.1 ∈ τ.edgeSet (τ.side () (k + 2 + 1)) := by
      rwa [(by decide : ∀ k : Fin 3, k + 2 + 1 = k) k]
    change π (φ (TriangleAlgebra.gen R r (k, -1, 1))) = 0
    rw [hφ k (-1) 1 K p₁ p₂ hK h₁ h₂]
    exact hπ (k + 2) K p₁ p₂ hK h₁' h₂'
  let u : Fin 3 → Bˣ := fun i =>
    ⟨π.comp φ.toAlgHom (TriangleAlgebra.gen R r (i + 1, 1, 1)),
      π.comp φ.toAlgHom (TriangleAlgebra.gen R r (i + 1, -1, -1)),
      TriangleAlgebra.map_gen_pos_pos_mul_map_gen_neg_neg _ h0 (i + 1),
      TriangleAlgebra.map_gen_neg_neg_mul_map_gen_pos_pos _ h0 (i + 1)⟩
  obtain ⟨g, hg⟩ := ChekhovFock.exists_algHom_balanced_of_units r τ.side ()
    (IdealTriangulation.side_unit_injective τ) u
    fun i => TriangleAlgebra.map_gen_pos_pos_mul_map_gen_pos_pos _ (i + 1)
  refine ⟨g, algHom_ext_of_cornerArcs hτ fun i K p₁ p₂ ε h₁ h₂ => ⟨fun hK => ?_, fun hK => ?_⟩⟩
  · rw [AlgHom.comp_apply, (hT i K p₁ p₂ ε h₁ h₂).1 hK, map_zero, hπ i K p₁ p₂ hK h₁ h₂]
  · have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
    rw [AlgHom.comp_apply, hg i ε _ ((hT i K p₁ p₂ ε h₁ h₂).2 hK),
      ← hφ (i + 1) ε ε K p₁ p₂ hK h₁' h₂]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [Units.val_one, zpow_one]
      rfl
    · rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
      rfl

/-- **The kernel of the quantum trace of the triangle.**  Let `T` be the algebra map from the
stated skein algebra of a smooth ideal triangle to its balanced Chekhov–Fock algebra with the
values of the quantum trace of the triangle.  Every element that `T` sends to `0` lies in every
two-sided ideal that contains the vertical arcs from a side `i + 2` to the side `i + 1` with the
states `(-, +)`. -/
theorem mem_of_apply_eq_zero_of_triangleValues {r : Rˣ} (hτ : τ.IsSmooth (𝓡∂ 2) o)
    {T : StatedSkein o R r →ₐ[R] ChekhovFock.balanced (R := R) r τ.side}
    (hT : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε : ℤˣ),
      p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) → p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) →
      (K.IsVerticalArc p₁ p₂ (-1) 1 → T (StatedSkein.mk o R r K) = 0) ∧
      (K.IsVerticalArc p₁ p₂ ε ε →
        (T (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
          ChekhovFock.monomial r τ.side fun e => if e = τ.side () i then 0 else (ε : ℤ)))
    (J : TwoSidedIdeal (StatedSkein o R r))
    (hJ : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ (-1) 1 → p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) →
      p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) → StatedSkein.mk o R r K ∈ J)
    {x : StatedSkein o R r} (hx : T x = 0) : x ∈ J := by
  obtain ⟨g, hg⟩ := exists_algHom_comp_eq_of_triangleValues hτ hT (J.ringCon.mkₐ R)
    fun i K p₁ p₂ hK h₁ h₂ =>
      ((RingCon.eq _).2 ((TwoSidedIdeal.mem_iff J _).1 (hJ i K p₁ p₂ hK h₁ h₂))).trans
        (map_zero (J.ringCon.mkₐ R))
  have h1 : J.ringCon.mkₐ R x = J.ringCon.mkₐ R 0 := by
    rw [← hg, AlgHom.comp_apply, hx, map_zero, map_zero]
  exact (TwoSidedIdeal.mem_iff J x).2 ((RingCon.eq _).1 h1)

end Triangle

end Skein
