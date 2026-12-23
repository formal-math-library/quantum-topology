import Canon.Lemmas.SingularCohomology.Basic

/-!
# Singular cohomology in degree zero, and of a point

The `0`-cocycles of a space `X` with coefficients in `A` are the functions on the points of `X`
that are constant on path components, and there are no coboundaries in degree `0`, so that
`H^0(X; A)` is the module of `A`-valued functions on the set `ZerothHomotopy X` of path
components of `X`.

* `AlgebraicTopology.mem_singularCocycles_zero_iff`: the cocycle condition in degree `0`.
* `AlgebraicTopology.singularCohomologyZeroEquiv R X A`: the linear equivalence
  `H^0(X; A) ≃ₗ[R] (ZerothHomotopy X → A)`, with `singularCohomologyZeroEquiv_mk` for its value
  on the class of a cocycle.
* `AlgebraicTopology.singularCohomologyZeroEquivOfPathConnected R X A`: `H^0(X; A) ≃ₗ[R] A` for a
  path-connected space.
* `AlgebraicTopology.singularCohomologyZeroEquivFun R X A`: `H^0(X; A) ≃ₗ[R] (X → A)` for a
  space in which only constant paths exist, for instance a totally disconnected space.

A space `X` with at most one point has at most one singular simplex in each dimension, so its
cochain complex is `A → A → A → ⋯` with coboundaries alternately zero and the identity (or it is
zero, when `X` is empty).  Hence its cohomology vanishes in positive degrees.

* `AlgebraicTopology.singularCoboundary_apply_of_subsingleton`: the coboundary on such a space.
* `AlgebraicTopology.subsingleton_singularCohomology_of_subsingleton`: `H^n(X; A) = 0` for
  `n ≠ 0`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

variable {R X A} in
/-- The coboundary of a `0`-cochain `φ` on the singular simplex of a path from `x` to `y` is the
value of `φ` at `y` minus its value at `x`. -/
theorem singularCoboundary_zero_ofPath (φ : singularCochain X A 0) {x y : X} (p : Path x y) :
    singularCoboundary R X A 0 φ (SingularSimplex.ofPath p) =
      φ (SingularSimplex.vertexAt y) - φ (SingularSimplex.vertexAt x) := by
  rw [singularCoboundary_zero_apply, SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath]

variable {R X A} in
/-- A `0`-cochain is a cocycle exactly when it takes the same value at any two points joined by
a path. -/
theorem mem_singularCocycles_zero_iff {φ : singularCochain X A 0} :
    φ ∈ singularCocyclesB R X A 0 ↔
      ∀ x y : X, Joined x y →
        φ (SingularSimplex.vertexAt x) = φ (SingularSimplex.vertexAt y) := by
  rw [mem_singularCocycles_iff]
  constructor
  · rintro h x y ⟨p⟩
    have := congrFun h (SingularSimplex.ofPath p)
    rw [singularCoboundary_zero_ofPath, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  · intro h
    funext e
    obtain ⟨a, b, γ, -, h1, h0⟩ := SingularSimplex.exists_path_δ e
    rw [singularCoboundary_zero_apply, Pi.zero_apply, sub_eq_zero, h1, h0]
    exact (h a b ⟨γ⟩).symm

/-- The `0`-cocycles of `X` are the functions on the set of path components of `X`: a cocycle
`φ` corresponds to the function sending the path component of `x` to the value of `φ` at `x`. -/
noncomputable def singularCocyclesZeroEquiv :
    singularCocyclesB R X A 0 ≃ₗ[R] (ZerothHomotopy X → A) where
  toFun φ := ZerothHomotopy.lift
    (fun x => (φ : singularCochain X A 0) (SingularSimplex.vertexAt x))
    fun x y p => mem_singularCocycles_zero_iff.1 φ.2 x y ⟨p⟩
  map_add' φ ψ := by
    funext c
    induction c with
    | mk x => rfl
  map_smul' r φ := by
    funext c
    induction c with
    | mk x => rfl
  invFun g := ⟨fun v => g (ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv (X := TopCat.of X) v)),
    mem_singularCocycles_zero_iff.2 fun x y h => congrArg g (Quotient.sound h)⟩
  left_inv φ := by
    ext v
    exact congrArg _ (SingularSimplex.vertexAt_toSSetObj₀Equiv v)
  right_inv g := by
    funext c
    induction c with
    | mk x => rfl

/-- The zeroth singular cohomology of `X` with coefficients in `A` is the module of `A`-valued
functions on the set of path components of `X`. -/
noncomputable def singularCohomologyZeroEquiv :
    singularCohomologyB R X A 0 ≃ₗ[R] (ZerothHomotopy X → A) :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [eq_bot_iff]
    intro φ hφ
    exact Subtype.ext (mem_singularCoboundaries_zero_iff (R := R).1 hφ))).trans
    (singularCocyclesZeroEquiv R X A)

variable {R X A} in
/-- The function on path components attached to the class of a `0`-cocycle `φ` sends the path
component of a point `x` to the value of `φ` at `x`. -/
theorem singularCohomologyZeroEquiv_mk (φ : singularCocyclesB R X A 0) (x : X) :
    singularCohomologyZeroEquiv R X A (Submodule.Quotient.mk φ) (ZerothHomotopy.mk x) =
      (φ : singularCochain X A 0) (SingularSimplex.vertexAt x) :=
  rfl

/-- The zeroth singular cohomology of a path-connected space is the coefficient module: the
class of a cocycle corresponds to its value at any point. -/
noncomputable def singularCohomologyZeroEquivOfPathConnected [PathConnectedSpace X] :
    singularCohomologyB R X A 0 ≃ₗ[R] A :=
  letI : Unique (ZerothHomotopy X) :=
    uniqueOfSubsingleton (ZerothHomotopy.mk (Classical.arbitrary X))
  (singularCohomologyZeroEquiv R X A).trans (LinearEquiv.funUnique (ZerothHomotopy X) R A)

variable {R X A} in
/-- On a path-connected space, the element of `A` attached to the class of a `0`-cocycle is the
value of the cocycle at any point. -/
theorem singularCohomologyZeroEquivOfPathConnected_mk [PathConnectedSpace X]
    (φ : singularCocyclesB R X A 0) (x : X) :
    singularCohomologyZeroEquivOfPathConnected R X A (Submodule.Quotient.mk φ) =
      (φ : singularCochain X A 0) (SingularSimplex.vertexAt x) := by
  rw [← singularCohomologyZeroEquiv_mk]
  exact congrArg (singularCohomologyZeroEquiv R X A (Submodule.Quotient.mk φ))
    (Subsingleton.elim (ZerothHomotopy.mk (Classical.arbitrary X)) (ZerothHomotopy.mk x))

/-- The zeroth singular cohomology of a space in which points joined by a path are equal, for
instance a totally disconnected space, is the module of all `A`-valued functions on the space. -/
noncomputable def singularCohomologyZeroEquivFun (h : ∀ x y : X, Joined x y → x = y) :
    singularCohomologyB R X A 0 ≃ₗ[R] (X → A) :=
  (singularCohomologyZeroEquiv R X A).trans
    (LinearEquiv.funCongrLeft R A
      (Equiv.ofBijective (ZerothHomotopy.mk (X := X))
        ⟨fun x y hxy => h x y (Quotient.exact hxy), ZerothHomotopy.mk_surjective⟩))

variable {R X A} in
/-- The function attached to the class of a `0`-cocycle sends a point to the value of the
cocycle there. -/
theorem singularCohomologyZeroEquivFun_mk (h : ∀ x y : X, Joined x y → x = y)
    (φ : singularCocyclesB R X A 0) (x : X) :
    singularCohomologyZeroEquivFun R X A h (Submodule.Quotient.mk φ) x =
      (φ : singularCochain X A 0) (SingularSimplex.vertexAt x) :=
  rfl

variable {X} in
/-- In a totally disconnected space, points joined by a path are equal. -/
theorem eq_of_joined_of_totallyDisconnectedSpace [TotallyDisconnectedSpace X] (x y : X)
    (h : Joined x y) : x = y := by
  have hy : y ∈ connectedComponent x := pathComponent_subset_component x (mem_pathComponent_iff.2 h)
  rw [connectedComponent_eq_singleton] at hy
  exact (Set.mem_singleton_iff.1 hy).symm

/-- On a space with at most one point, the coboundary of an `n`-cochain `φ` is zero for even
`n`, and for odd `n` its value on a simplex `σ` is the value of `φ` on any face of `σ`. -/
theorem singularCoboundary_apply_of_subsingleton [Subsingleton X] (n : ℕ)
    (φ : singularCochain X A n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    singularCoboundary R X A n φ σ =
      if Even n then 0 else φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) := by
  have := TopCat.subsingleton_toSSet_obj (X := X) (op ⦋n⦌)
  have h : ∀ i : Fin (n + 2), φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) := fun i => congrArg φ (Subsingleton.elim _ _)
  rw [singularCoboundary_apply_eq_sum]
  simp only [h, ← Finset.sum_smul, Fin.sum_neg_one_pow ℤ (n + 2), Nat.even_add, even_two,
    iff_true]
  split_ifs <;> simp

/-- The singular cohomology of a space with at most one point vanishes in positive degrees. -/
theorem subsingleton_singularCohomology_of_subsingleton [Subsingleton X] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (singularCohomologyB R X A n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := TopCat.subsingleton_toSSet_obj (X := X) (op ⦋m + 1⦌)
  refine ⟨fun a b => ?_⟩
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  rw [singularCohomologyB.mk_eq_mk_iff, mem_singularCoboundaries_succ_iff]
  have hφψ : singularCoboundary R X A (m + 1) ((φ : singularCochain X A (m + 1)) - ψ) = 0 := by
    rw [map_sub, mem_singularCocycles_iff.1 φ.2, mem_singularCocycles_iff.1 ψ.2, sub_zero]
  by_cases hm : Even m
  · refine ⟨0, ?_⟩
    rw [map_zero]
    funext τ
    have := congrFun hφψ ((TopCat.toSSet.obj (TopCat.of X)).σ 0 τ)
    rw [singularCoboundary_apply_of_subsingleton, if_neg (by simpa [Nat.even_add_one] using hm)]
      at this
    rw [Pi.zero_apply] at this ⊢
    rw [← this]
    exact congrArg _ (Subsingleton.elim _ _)
  · refine ⟨fun ρ => ((φ : singularCochain X A (m + 1)) - ψ)
      ((TopCat.toSSet.obj (TopCat.of X)).σ 0 ρ), ?_⟩
    funext τ
    rw [singularCoboundary_apply_of_subsingleton, if_neg hm]
    exact congrArg _ (Subsingleton.elim _ _)

end AlgebraicTopology
