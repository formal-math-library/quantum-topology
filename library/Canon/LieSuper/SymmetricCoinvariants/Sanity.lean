import Canon.LieSuper.SymmetricCoinvariants
import Canon.LieSuper.SymmetricAlgebra.Sanity
import Canon.Lemmas.LieSuper.AdjointActionParts
import Canon.Lemmas.LieSuper.EnvelopingInduction
import Canon.Lemmas.LieSuper.Duflo.Gl11Invariants
import Canon.Lemmas.LieSuper.Gl11Monomial

/-!
# Tests of the adjoint action on the symmetric algebra, its invariants and coinvariants

The adjoint action. For every Lie superalgebra `g` the map `ad_x` kills the unit, is the bracket
`y ↦ [x, y]` on `g`, is linear in `x` and, for homogeneous `x`, satisfies the Leibniz rule with
the Koszul sign; it is the only linear map with these properties, and it is zero when the
bracket is zero. For the rotation algebra, `ℚ³` with the cross product, `ad_{e₂}(e₀) = e₁` and
`ad_{e₂}(e₀²) = 2 e₀ e₁`; for `gl(1|1)` the odd element `ψ⁺` sends `ψ⁻` to the even element `E`
and the product `ψ⁻ ψ⁺` of two odd elements to `E ψ⁺`, which is not zero.

The span of the elements `ad_x(s)`. It contains every `ad_x(s)` and lies in every subspace that
does; it is the sum of the ranges of the maps `ad_x`; it contains the brackets, it meets `g` in
the span of the brackets and it does not contain the unit; it is zero when the bracket is zero.

The coinvariants. The class of `ad_x(s)` in `S(g)_g` is zero; two elements of `S(g)` have the
same class if and only if their difference is a linear combination of elements `ad_x(s)`; a
linear map on `S(g)` that vanishes on every `ad_x(s)` factors in exactly one way through
`S(g)_g`; the class of the unit is not zero; the class of an element `x` of `g` is zero if and
only if `x` is a linear combination of brackets. When the bracket is zero nothing is divided
out. For the rotation algebra every element of `g` has the class zero, the class of `e₀ e₁` is
zero and the squares `e₀²` and `e₁²` have the same class, while the class of the unit is not
zero. For the abelian Lie algebra of dimension one the class of the basis vector is not zero.
For `gl(1|1)` the class of the central element `E = [ψ⁺, ψ⁻]`, a bracket of two odd elements,
is zero and the class of `N` is not zero.

The invariants. An element is invariant if and only if every `ad_x` kills it; the invariants
are those of `LieSuper.symmetricInvariants`; they contain the unit and are closed under
products; they are everything when the bracket is zero. For the rotation algebra the Casimir
element `e₀² + e₁² + e₂²` is invariant and `e₀` is not; for `gl(1|1)` the element `N` is not
invariant, since `ad_{ψ⁺}(N) = -ψ⁺`.
-/

namespace LieAlgebra

namespace SymmetricCoinvariantsSanity

open LieSuper LieSuper.UniversalEnveloping LieSuper.SuperSymmetricAlgebra
  LieSuperalgebraB.Witness

section General

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L)

/-! ### The adjoint action -/

/-- Property. The adjoint action of `x` kills the unit of the symmetric algebra. -/
theorem symmetricAdjoint_one (x : L) : symmetricAdjoint g x 1 = 0 :=
  adjointAction_one x

/-- Property. On `g` the adjoint action of `x` is the bracket `y ↦ [x, y]`. -/
theorem symmetricAdjoint_ι (x y : L) :
    symmetricAdjoint g x (SuperSymmetricAlgebra.ι g y) =
      SuperSymmetricAlgebra.ι g (g.bracket x y) :=
  adjointAction_ι x y

/-- Property. The adjoint action of a homogeneous `x` is a derivation in the graded sense:
`ad_x(a b) = ad_x(a) b + (-1)^(|x| |a|) a ad_x(b)` for homogeneous `a`. -/
theorem symmetricAdjoint_mul {p i : ZMod 2} {x : L} (hx : x ∈ g.part p)
    {a : SuperSymmetricAlgebra g} (ha : a ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) i)
    (b : SuperSymmetricAlgebra g) :
    symmetricAdjoint g x (a * b) =
      symmetricAdjoint g x a * b + (-1 : R) ^ (p.val * i.val) • (a * symmetricAdjoint g x b) :=
  adjointAction_mul hx ha b

/-- Property. The adjoint action is additive in the element of `g`. -/
theorem symmetricAdjoint_add (x x' : L) :
    symmetricAdjoint g (x + x') = symmetricAdjoint g x + symmetricAdjoint g x' :=
  adjointAction_add x x'

/-- Property. The adjoint action is homogeneous in the element of `g`. -/
theorem symmetricAdjoint_smul (c : R) (x : L) :
    symmetricAdjoint g (c • x) = c • symmetricAdjoint g x :=
  adjointAction_smul c x

/-- Property. For a homogeneous `x` of degree `p` the adjoint action `ad_x` is the only linear
map `D` on the symmetric algebra that kills the unit and satisfies
`D(y u) = [x, y] u + (-1)^(p |y|) y D(u)` for every homogeneous `y` in `g`: the derivation that
extends `y ↦ [x, y]`. -/
theorem eq_symmetricAdjoint_of_leibniz {p : ZMod 2} {x : L} (hx : x ∈ g.part p)
    (D : SuperSymmetricAlgebra g →ₗ[R] SuperSymmetricAlgebra g) (h1 : D 1 = 0)
    (hD : ∀ (j : ZMod 2) (y : L), y ∈ g.part j → ∀ u : SuperSymmetricAlgebra g,
      D (SuperSymmetricAlgebra.ι g y * u) = SuperSymmetricAlgebra.ι g (g.bracket x y) * u +
        (-1 : R) ^ (p.val * j.val) • (SuperSymmetricAlgebra.ι g y * D u)) :
    D = symmetricAdjoint g x := by
  refine LinearMap.ext fun u => ?_
  refine UniversalEnveloping.induction_left_of_mem_part
    (g := LieSuperalgebraB.abelian g.part g.isCompl)
    (P := fun u => D u = symmetricAdjoint g x u) ?_ ?_ ?_ ?_ u
  · rw [h1]
    exact (adjointAction_one x).symm
  · intro u v hu hv
    rw [map_add, map_add, hu, hv]
  · intro r u hu
    rw [map_smul, map_smul, hu]
  · intro j y hy u hu
    have hy' : y ∈ g.part j := hy
    rw [hD j y hy' u, hu]
    exact (adjointAction_ι_mul hx hy' u).symm

/-- Example. When the bracket is zero every element acts by zero. -/
theorem symmetricAdjoint_eq_zero_of_bracket_eq_zero (hg : g.bracket = 0) (x : L) :
    symmetricAdjoint g x = 0 :=
  adjointAction_eq_zero_of_bracket_eq_zero hg x

/-! ### The span of the elements `ad_x(s)` -/

/-- Property. Every element `ad_x(s)` lies in the span. -/
theorem symmetricAdjoint_mem_symmetricCoinvariantRel (x : L) (s : SuperSymmetricAlgebra g) :
    symmetricAdjoint g x s ∈ symmetricCoinvariantRel g :=
  Submodule.subset_span ⟨x, s, rfl⟩

/-- Property. The span is the least subspace that contains every element `ad_x(s)`. -/
theorem symmetricCoinvariantRel_le_iff (N : Submodule R (SuperSymmetricAlgebra g)) :
    symmetricCoinvariantRel g ≤ N ↔ ∀ (x : L) (s : SuperSymmetricAlgebra g),
      symmetricAdjoint g x s ∈ N :=
  ⟨fun h x s => h (symmetricAdjoint_mem_symmetricCoinvariantRel g x s),
    fun h => Submodule.span_le.2 fun _ ⟨x, s, hw⟩ => hw ▸ h x s⟩

/-- Property. The span is the sum of the ranges of the maps `ad_x`. -/
theorem symmetricCoinvariantRel_eq_iSup_range :
    symmetricCoinvariantRel g = ⨆ x : L, LinearMap.range (symmetricAdjoint g x) := by
  refine le_antisymm ((symmetricCoinvariantRel_le_iff g _).2 fun x s =>
    Submodule.mem_iSup_of_mem x (LinearMap.mem_range_self _ s)) (iSup_le fun x => ?_)
  rintro _ ⟨s, rfl⟩
  exact symmetricAdjoint_mem_symmetricCoinvariantRel g x s

/-- Value. Every bracket `[x, y]`, an element of degree one, lies in the span. -/
theorem ι_bracket_mem_symmetricCoinvariantRel (x y : L) :
    SuperSymmetricAlgebra.ι g (g.bracket x y) ∈ symmetricCoinvariantRel g := by
  rw [← symmetricAdjoint_ι]
  exact symmetricAdjoint_mem_symmetricCoinvariantRel g x _

/-- Non-example. Over a ring that is not zero the unit does not lie in the span: the component
of degree zero of every `ad_x(s)` is zero. -/
theorem one_notMem_symmetricCoinvariantRel [Nontrivial R] :
    (1 : SuperSymmetricAlgebra g) ∉ symmetricCoinvariantRel g := by
  intro h1
  have h2 : symmetricCoinvariantRel g ≤
      LinearMap.ker (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap :=
    (symmetricCoinvariantRel_le_iff g _).2 fun x s => counit_adjointAction_apply x s
  have h3 := h2 h1
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_one] at h3
  exact one_ne_zero h3

/-- Property. The span meets `g` in the span of the brackets: an element `x` of `g` lies in the
span of the elements `ad_a(s)` if and only if it is a linear combination of brackets. -/
theorem ι_mem_symmetricCoinvariantRel_iff (x : L) :
    SuperSymmetricAlgebra.ι g x ∈ symmetricCoinvariantRel g ↔
      x ∈ Submodule.span R {z | ∃ a b : L, g.bracket a b = z} := by
  constructor
  · intro h
    have h2 : symmetricCoinvariantRel g ≤ Submodule.comap (linearPart g)
        (Submodule.span R {z | ∃ a b : L, g.bracket a b = z}) :=
      (symmetricCoinvariantRel_le_iff g _).2 fun a s => by
        rw [Submodule.mem_comap]
        exact (linearPart_adjointAction_apply a s).symm ▸ Submodule.subset_span ⟨a, _, rfl⟩
    have h3 := h2 h
    rwa [Submodule.mem_comap, linearPart_ι] at h3
  · intro h
    have h2 : Submodule.span R {z | ∃ a b : L, g.bracket a b = z} ≤
        Submodule.comap (SuperSymmetricAlgebra.ι g) (symmetricCoinvariantRel g) :=
      Submodule.span_le.2 (by
        rintro _ ⟨a, b, rfl⟩
        exact ι_bracket_mem_symmetricCoinvariantRel g a b)
    exact h2 h

/-- Example. When the bracket is zero the span is zero. -/
theorem symmetricCoinvariantRel_eq_bot_of_bracket_eq_zero (hg : g.bracket = 0) :
    symmetricCoinvariantRel g = ⊥ :=
  le_bot_iff.1 ((symmetricCoinvariantRel_le_iff g _).2 fun x s => by
    rw [symmetricAdjoint_eq_zero_of_bracket_eq_zero g hg, LinearMap.zero_apply]
    exact Submodule.zero_mem _)

/-! ### The coinvariants -/

/-- Property. The class in the coinvariants of an element `ad_x(s)` is zero: the Lie
superalgebra acts by zero on the coinvariants. -/
theorem mk_symmetricAdjoint (x : L) (s : SuperSymmetricAlgebra g) :
    SymmetricCoinvariants.mk g (symmetricAdjoint g x s) = 0 :=
  (Submodule.Quotient.mk_eq_zero (symmetricCoinvariantRel g)).2
    (symmetricAdjoint_mem_symmetricCoinvariantRel g x s)

/-- Property. Every element of the coinvariants is the class of an element of the symmetric
algebra. -/
theorem mk_surjective : Function.Surjective (SymmetricCoinvariants.mk g) :=
  Submodule.mkQ_surjective (symmetricCoinvariantRel g)

/-- Property. Two elements of the symmetric algebra have the same class in the coinvariants if
and only if their difference lies in the linear span of the set of all elements `ad_x(s)`. -/
theorem mk_eq_mk_iff (u v : SuperSymmetricAlgebra g) :
    SymmetricCoinvariants.mk g u = SymmetricCoinvariants.mk g v ↔
      u - v ∈ Submodule.span R
        {w | ∃ (x : L) (s : SuperSymmetricAlgebra g), symmetricAdjoint g x s = w} :=
  Submodule.Quotient.eq (symmetricCoinvariantRel g)

/-- Property. The coinvariants are the largest quotient on which the Lie superalgebra acts by
zero: a linear map on the symmetric algebra that vanishes on every `ad_x(s)` factors through the
coinvariants in exactly one way. -/
theorem existsUnique_lift {M : Type*} [AddCommGroup M] [Module R M]
    (f : SuperSymmetricAlgebra g →ₗ[R] M) (hf : ∀ x s, f (symmetricAdjoint g x s) = 0) :
    ∃! f' : SymmetricCoinvariants g →ₗ[R] M, ∀ u, f' (SymmetricCoinvariants.mk g u) = f u := by
  have h : symmetricCoinvariantRel g ≤ LinearMap.ker f :=
    (symmetricCoinvariantRel_le_iff g _).2 fun x s => hf x s
  refine ⟨(symmetricCoinvariantRel g).liftQ f h, fun u => Submodule.liftQ_apply _ _ _,
    fun f' hf' => ?_⟩
  refine LinearMap.ext fun q => ?_
  obtain ⟨u, rfl⟩ := mk_surjective g q
  exact (hf' u).trans (Submodule.liftQ_apply _ _ _).symm

/-- Value. The class of a bracket `[x, y]`, an element of degree one, is zero. -/
theorem mk_ι_bracket (x y : L) :
    SymmetricCoinvariants.mk g (SuperSymmetricAlgebra.ι g (g.bracket x y)) = 0 :=
  (Submodule.Quotient.mk_eq_zero (symmetricCoinvariantRel g)).2
    (ι_bracket_mem_symmetricCoinvariantRel g x y)

/-- Value. Over a ring that is not zero the class of the unit is not zero. -/
theorem mk_one_ne_zero [Nontrivial R] :
    SymmetricCoinvariants.mk g 1 ≠ 0 := fun h =>
  one_notMem_symmetricCoinvariantRel g
    ((Submodule.Quotient.mk_eq_zero (symmetricCoinvariantRel g)).1 h)

/-- Property. In degree one the coinvariants are the quotient of `g` by the span of its brackets:
the class of an element `x` of `g` is zero if and only if `x` is a linear combination of
brackets. -/
theorem mk_ι_eq_zero_iff (x : L) :
    SymmetricCoinvariants.mk g (SuperSymmetricAlgebra.ι g x) = 0 ↔
      x ∈ Submodule.span R {z | ∃ a b : L, g.bracket a b = z} :=
  (Submodule.Quotient.mk_eq_zero (symmetricCoinvariantRel g)).trans
    (ι_mem_symmetricCoinvariantRel_iff g x)

/-- Example. When the bracket is zero nothing is divided out: the map from the symmetric algebra
to the coinvariants is injective. -/
theorem mk_injective_of_bracket_eq_zero (hg : g.bracket = 0) :
    Function.Injective (SymmetricCoinvariants.mk g) := by
  intro u v h
  have h2 := (Submodule.Quotient.eq (symmetricCoinvariantRel g)).1 h
  rw [symmetricCoinvariantRel_eq_bot_of_bracket_eq_zero g hg] at h2
  exact sub_eq_zero.mp ((Submodule.mem_bot R).1 h2)

/-! ### The invariants -/

/-- Property. An element of the symmetric algebra is invariant if and only if the adjoint action
of every element of `g` kills it. -/
theorem mem_symmetricInvariants_iff (u : SuperSymmetricAlgebra g) :
    u ∈ symmetricInvariants g ↔ ∀ x : L, symmetricAdjoint g x u = 0 := by
  simp [symmetricInvariants, Submodule.mem_iInf]

/-- Property. The invariants are the invariants `LieSuper.symmetricInvariants` of the symmetric
algebra, through which the Duflo isomorphism is stated. -/
theorem symmetricInvariants_eq :
    symmetricInvariants g = LieSuper.symmetricInvariants g :=
  rfl

/-- Property. The unit of the symmetric algebra is invariant. -/
theorem one_mem_symmetricInvariants : (1 : SuperSymmetricAlgebra g) ∈ symmetricInvariants g :=
  (mem_symmetricInvariants_iff g 1).2 fun x => symmetricAdjoint_one g x

/-- Property. The product of two invariants is invariant: the invariants form a subalgebra. -/
theorem mul_mem_symmetricInvariants {a b : SuperSymmetricAlgebra g}
    (ha : a ∈ symmetricInvariants g) (hb : b ∈ symmetricInvariants g) :
    a * b ∈ symmetricInvariants g :=
  LieSuper.mul_mem_symmetricInvariants ha hb

/-- Example. When the bracket is zero every element is invariant. -/
theorem symmetricInvariants_eq_top_of_bracket_eq_zero (hg : g.bracket = 0) :
    symmetricInvariants g = ⊤ :=
  LieSuper.symmetricInvariants_eq_top_of_bracket_eq_zero hg

end General

section Examples

/-! ### The rotation algebra, the line and `gl(1|1)` -/

/-- The bracket `[e₂, e₀] = e₁` of the rotation algebra. -/
private theorem rotation_bracket_e2_e0 :
    rotation.bracket ![0, 0, 1] ![1, 0, 0] = ![0, 1, 0] := by
  rw [rotation_bracket]
  ext a
  fin_cases a <;> simp [cross_apply]

/-- Value. For the rotation algebra `ad_{e₂}(e₀) = e₁`. -/
theorem rotation_symmetricAdjoint_ι :
    symmetricAdjoint rotation ![0, 0, 1] (SuperSymmetricAlgebra.ι rotation ![1, 0, 0]) =
      SuperSymmetricAlgebra.ι rotation ![0, 1, 0] := by
  rw [symmetricAdjoint_ι, rotation_bracket_e2_e0]

/-- Value. For the rotation algebra `ad_{e₂}(e₀²) = 2 e₀ e₁`. -/
theorem rotation_symmetricAdjoint_ι_sq :
    symmetricAdjoint rotation ![0, 0, 1]
        (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
          SuperSymmetricAlgebra.ι rotation ![1, 0, 0]) =
      (2 : ℚ) • (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
        SuperSymmetricAlgebra.ι rotation ![0, 1, 0]) := by
  have h := adjointAction_ι_mul_ι (g := rotation) ![0, 0, 1]
    (mem_evenPart_zero (R := ℚ) (![1, 0, 0] : Fin 3 → ℚ))
    (mem_evenPart_zero (R := ℚ) (![1, 0, 0] : Fin 3 → ℚ))
  rw [rotation_bracket_e2_e0, ZMod.val_zero, mul_zero, pow_zero, one_smul, ← two_mul] at h
  rw [show symmetricAdjoint rotation ![0, 0, 1] = adjointAction rotation ![0, 0, 1] from rfl, h,
    two_mul, two_smul,
    (commute_ι_of_even (mem_evenPart_zero (R := ℚ) (![1, 0, 0] : Fin 3 → ℚ)) ![0, 1, 0]).eq]

/-- Non-example. For the rotation algebra the adjoint action of `e₂` is not zero. -/
theorem rotation_symmetricAdjoint_ne_zero : symmetricAdjoint rotation ![0, 0, 1] ≠ 0 := by
  intro h
  have h1 := rotation_symmetricAdjoint_ι
  rw [h, LinearMap.zero_apply] at h1
  have h2 := SuperSymmetricAlgebra.ι_injective (g := rotation) (h1.symm.trans (map_zero _).symm)
  exact one_ne_zero (congrFun h2 1)

/-- Value. For `gl(1|1)` the odd element `ψ⁺` sends the odd element `ψ⁻` to the even element
`E = [ψ⁺, ψ⁻]`. -/
theorem gl11_symmetricAdjoint_ι :
    symmetricAdjoint (Duflo.gl11 ℚ) (Duflo.gl11P ℚ)
        (SuperSymmetricAlgebra.ι (Duflo.gl11 ℚ) (Duflo.gl11Q ℚ)) =
      SuperSymmetricAlgebra.ι (Duflo.gl11 ℚ) (Duflo.gl11E ℚ) := by
  have hb : (Duflo.gl11 ℚ).bracket (Duflo.gl11P ℚ) (Duflo.gl11Q ℚ) = Duflo.gl11E ℚ := by
    rw [Duflo.gl11_bracket_apply]
    ext a
    fin_cases a <;> simp [Duflo.gl11P, Duflo.gl11Q, Duflo.gl11E]
  rw [symmetricAdjoint_ι, hb]

/-- Value. For `gl(1|1)` the odd element `ψ⁺` sends the product `ψ⁻ ψ⁺` of two odd elements to
`E ψ⁺`: by the Leibniz rule with the Koszul sign the value is `[ψ⁺, ψ⁻] ψ⁺ - ψ⁻ [ψ⁺, ψ⁺]`, and
`[ψ⁺, ψ⁻] = E`, `[ψ⁺, ψ⁺] = 0`. -/
theorem gl11_symmetricAdjoint_ι_mul_ι :
    symmetricAdjoint (Duflo.gl11 ℚ) (Duflo.gl11P ℚ)
        (SuperSymmetricAlgebra.ι (Duflo.gl11 ℚ) (Duflo.gl11Q ℚ) *
          SuperSymmetricAlgebra.ι (Duflo.gl11 ℚ) (Duflo.gl11P ℚ)) =
      SuperSymmetricAlgebra.ι (Duflo.gl11 ℚ) (Duflo.gl11E ℚ) *
        SuperSymmetricAlgebra.ι (Duflo.gl11 ℚ) (Duflo.gl11P ℚ) := by
  have hPQ : (Duflo.gl11 ℚ).bracket (Duflo.gl11P ℚ) (Duflo.gl11Q ℚ) = Duflo.gl11E ℚ := by
    rw [Duflo.gl11_bracket_apply]
    ext a
    fin_cases a <;> simp [Duflo.gl11P, Duflo.gl11Q, Duflo.gl11E]
  have hPP : (Duflo.gl11 ℚ).bracket (Duflo.gl11P ℚ) (Duflo.gl11P ℚ) = 0 := by
    rw [Duflo.gl11_bracket_apply]
    ext a
    fin_cases a <;> simp [Duflo.gl11P]
  rw [show symmetricAdjoint (Duflo.gl11 ℚ) (Duflo.gl11P ℚ) =
      adjointAction (Duflo.gl11 ℚ) (Duflo.gl11P ℚ) from rfl,
    adjointAction_ι_mul_ι (g := Duflo.gl11 ℚ) (Duflo.gl11P ℚ)
    (Duflo.gl11Q_mem ℚ) (Duflo.gl11P_mem ℚ), hPQ, hPP, map_zero, zero_mul, smul_zero, add_zero]

/-- Non-example. For `gl(1|1)` the value `ad_{ψ⁺}(ψ⁻ ψ⁺) = E ψ⁺` is not zero. -/
theorem gl11_symmetricAdjoint_ι_mul_ι_ne_zero :
    symmetricAdjoint (Duflo.gl11 ℚ) (Duflo.gl11P ℚ)
        (SuperSymmetricAlgebra.ι (Duflo.gl11 ℚ) (Duflo.gl11Q ℚ) *
          SuperSymmetricAlgebra.ι (Duflo.gl11 ℚ) (Duflo.gl11P ℚ)) ≠ 0 := by
  rw [gl11_symmetricAdjoint_ι_mul_ι]
  exact gl11_ι_E_mul_ι_P_ne_zero

/-- Value. For the rotation algebra every element of degree one lies in the span of the
elements `ad_x(s)`: every vector is a combination of cross products. -/
theorem rotation_ι_mem_symmetricCoinvariantRel (x : Fin 3 → ℚ) :
    SuperSymmetricAlgebra.ι rotation x ∈ symmetricCoinvariantRel rotation := by
  rw [ι_mem_symmetricCoinvariantRel_iff]
  have hx : x = x 0 • rotation.bracket ![0, 1, 0] ![0, 0, 1] +
      x 1 • rotation.bracket ![0, 0, 1] ![1, 0, 0] +
      x 2 • rotation.bracket ![1, 0, 0] ![0, 1, 0] := by
    simp only [rotation_bracket]
    ext a
    fin_cases a <;> simp [cross_apply]
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩))

/-- Value. For the rotation algebra the first basis vector lies in the span of the elements
`ad_x(s)`. -/
theorem rotation_ι_basis_mem_symmetricCoinvariantRel :
    SuperSymmetricAlgebra.ι rotation ![1, 0, 0] ∈ symmetricCoinvariantRel rotation :=
  rotation_ι_mem_symmetricCoinvariantRel _

/-- Non-example. For the rotation algebra the unit does not lie in the span of the elements
`ad_x(s)`. -/
theorem rotation_one_notMem_symmetricCoinvariantRel :
    (1 : SuperSymmetricAlgebra rotation) ∉ symmetricCoinvariantRel rotation :=
  one_notMem_symmetricCoinvariantRel rotation

/-- Non-example. For the abelian Lie algebra of dimension one the basis vector does not lie in
the span of the elements `ad_x(s)`, which is zero. -/
theorem evenLine_ι_notMem_symmetricCoinvariantRel :
    SuperSymmetricAlgebra.ι evenLine 1 ∉ symmetricCoinvariantRel evenLine := by
  rw [symmetricCoinvariantRel_eq_bot_of_bracket_eq_zero evenLine evenLine_bracket,
    Submodule.mem_bot]
  intro h
  exact one_ne_zero (SuperSymmetricAlgebra.ι_injective (g := evenLine) (h.trans (map_zero _).symm))

/-- Value. For `gl(1|1)` the central even element `E` lies in the span of the elements
`ad_x(s)`: it is `ad_{ψ⁺}(ψ⁻)`, so the odd elements take part in the action. -/
theorem gl11_ι_E_mem_symmetricCoinvariantRel :
    SuperSymmetricAlgebra.ι (Duflo.gl11 ℚ) (Duflo.gl11E ℚ) ∈
      symmetricCoinvariantRel (Duflo.gl11 ℚ) := by
  rw [← gl11_symmetricAdjoint_ι]
  exact symmetricAdjoint_mem_symmetricCoinvariantRel _ _ _

/-- Example. For the rotation algebra the product `e₀ e₁`, of degree two, lies in the span: it is
`ad_{e₂}(e₀²) / 2`, and it is not the image of an element of `g`. -/
theorem rotation_ι_mul_ι_mem_symmetricCoinvariantRel :
    SuperSymmetricAlgebra.ι rotation ![1, 0, 0] * SuperSymmetricAlgebra.ι rotation ![0, 1, 0] ∈
      symmetricCoinvariantRel rotation := by
  have hc : SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
      SuperSymmetricAlgebra.ι rotation ![0, 1, 0] =
      (2 : ℚ)⁻¹ • symmetricAdjoint rotation ![0, 0, 1]
        (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
          SuperSymmetricAlgebra.ι rotation ![1, 0, 0]) := by
    rw [rotation_symmetricAdjoint_ι_sq, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hc]
  exact Submodule.smul_mem _ _ (symmetricAdjoint_mem_symmetricCoinvariantRel _ _ _)

/-- Value. For the rotation algebra the class of the first basis vector is zero. -/
theorem rotation_mk_ι_basis :
    SymmetricCoinvariants.mk rotation (SuperSymmetricAlgebra.ι rotation ![1, 0, 0]) = 0 :=
  (Submodule.Quotient.mk_eq_zero (symmetricCoinvariantRel rotation)).2
    rotation_ι_basis_mem_symmetricCoinvariantRel

/-- Value. For the rotation algebra the class of the unit is not zero. -/
theorem rotation_mk_one_ne_zero :
    SymmetricCoinvariants.mk rotation 1 ≠ 0 :=
  mk_one_ne_zero rotation

/-- Value. For the rotation algebra the class of the product `e₀ e₁` is zero, since
`ad_{e₂}(e₀²) = 2 e₀ e₁`. -/
theorem rotation_mk_ι_mul_ι :
    SymmetricCoinvariants.mk rotation (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
      SuperSymmetricAlgebra.ι rotation ![0, 1, 0]) = 0 := by
  have hc : SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
      SuperSymmetricAlgebra.ι rotation ![0, 1, 0] =
      (2 : ℚ)⁻¹ • symmetricAdjoint rotation ![0, 0, 1]
        (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
          SuperSymmetricAlgebra.ι rotation ![1, 0, 0]) := by
    rw [rotation_symmetricAdjoint_ι_sq, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hc, map_smul, mk_symmetricAdjoint, smul_zero]

/-- Value. For the rotation algebra the squares `e₀²` and `e₁²` have the same class, since
`ad_{e₂}(e₀ e₁) = e₁² - e₀²`. -/
theorem rotation_mk_ι_sq :
    SymmetricCoinvariants.mk rotation (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
      SuperSymmetricAlgebra.ι rotation ![1, 0, 0]) =
      SymmetricCoinvariants.mk rotation (SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
        SuperSymmetricAlgebra.ι rotation ![0, 1, 0]) := by
  have h := adjointAction_ι_mul_ι (g := rotation) ![0, 0, 1]
    (mem_evenPart_zero (R := ℚ) (![1, 0, 0] : Fin 3 → ℚ))
    (mem_evenPart_zero (R := ℚ) (![0, 1, 0] : Fin 3 → ℚ))
  have hb' : rotation.bracket ![0, 0, 1] ![0, 1, 0] = -![1, 0, 0] := by
    rw [rotation_bracket]
    ext a
    fin_cases a <;> simp [cross_apply]
  rw [rotation_bracket_e2_e0, hb', ZMod.val_zero, mul_zero, pow_zero, one_smul, map_neg,
    neg_mul] at h
  have h2 := mk_symmetricAdjoint rotation ![0, 0, 1]
    (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] * SuperSymmetricAlgebra.ι rotation ![0, 1, 0])
  rw [show symmetricAdjoint rotation ![0, 0, 1] = adjointAction rotation ![0, 0, 1] from rfl, h,
    map_add, map_neg] at h2
  exact (add_neg_eq_zero.mp h2).symm

/-- Example. For the abelian Lie algebra of dimension one the class of the basis vector is not
zero. -/
theorem evenLine_mk_ι_ne_zero :
    SymmetricCoinvariants.mk evenLine (SuperSymmetricAlgebra.ι evenLine 1) ≠ 0 := fun h =>
  evenLine_ι_notMem_symmetricCoinvariantRel
    ((Submodule.Quotient.mk_eq_zero (symmetricCoinvariantRel evenLine)).1 h)

/-- Value. For `gl(1|1)` the class of the central even element `E` is zero: it is the bracket
`[ψ⁺, ψ⁻]` of two odd elements, so the odd elements take part in the action. -/
theorem gl11_mk_ι_E :
    SymmetricCoinvariants.mk (Duflo.gl11 ℚ)
      (SuperSymmetricAlgebra.ι (Duflo.gl11 ℚ) (Duflo.gl11E ℚ)) = 0 := by
  rw [← gl11_symmetricAdjoint_ι]
  exact mk_symmetricAdjoint _ _ _

/-- Value. For `gl(1|1)` the class of the even element `N` is not zero: no bracket has a
component along `N`. -/
theorem gl11_mk_ι_N_ne_zero :
    SymmetricCoinvariants.mk (Duflo.gl11 ℚ)
      (SuperSymmetricAlgebra.ι (Duflo.gl11 ℚ) (Duflo.gl11N ℚ)) ≠ 0 := by
  rw [Ne, mk_ι_eq_zero_iff]
  intro h
  have h2 : Submodule.span ℚ {z | ∃ a b : Fin 4 → ℚ, (Duflo.gl11 ℚ).bracket a b = z} ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) 1) :=
    Submodule.span_le.2 (by
      rintro _ ⟨a, b, rfl⟩
      rw [Duflo.gl11_bracket_apply]
      rfl)
  have h3 := h2 h
  rw [LinearMap.mem_ker, LinearMap.proj_apply] at h3
  simp [Duflo.gl11N] at h3

/-- Example. The unit of the symmetric algebra of the rotation algebra is invariant. -/
theorem rotation_one_mem_symmetricInvariants :
    (1 : SuperSymmetricAlgebra rotation) ∈ symmetricInvariants rotation :=
  one_mem_symmetricInvariants rotation

/-- Example. The quadratic Casimir element `e₀² + e₁² + e₂²` of the rotation algebra is
invariant. -/
theorem rotation_casimir_mem_symmetricInvariants :
    SuperSymmetricAlgebra.ι rotation ![1, 0, 0] * SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
        SuperSymmetricAlgebra.ι rotation ![0, 1, 0] * SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
        SuperSymmetricAlgebra.ι rotation ![0, 0, 1] * SuperSymmetricAlgebra.ι rotation ![0, 0, 1] ∈
      symmetricInvariants rotation :=
  LieSuper.SymmetricAlgebraSanity.rotation_casimir_mem_symmetricInvariants

/-- Non-example. The first basis vector of the rotation algebra is not invariant:
`ad_{e₂}(e₀) = e₁`. -/
theorem rotation_ι_notMem_symmetricInvariants :
    SuperSymmetricAlgebra.ι rotation ![1, 0, 0] ∉ symmetricInvariants rotation := by
  intro h
  have h1 := (mem_symmetricInvariants_iff rotation _).1 h ![0, 0, 1]
  rw [rotation_symmetricAdjoint_ι] at h1
  have h2 := SuperSymmetricAlgebra.ι_injective (g := rotation) (h1.trans (map_zero _).symm)
  exact one_ne_zero (congrFun h2 1)

/-- Non-example. For `gl(1|1)` the even element `N` is not invariant, although every even
element kills it: `ad_{ψ⁺}(N) = -ψ⁺`. -/
theorem gl11_ι_N_notMem_symmetricInvariants :
    SuperSymmetricAlgebra.ι (Duflo.gl11 ℚ) (Duflo.gl11N ℚ) ∉
      symmetricInvariants (Duflo.gl11 ℚ) := by
  intro h
  have h1 := (mem_symmetricInvariants_iff (Duflo.gl11 ℚ) _).1 h (Duflo.gl11P ℚ)
  rw [symmetricAdjoint_ι] at h1
  have h2 := SuperSymmetricAlgebra.ι_injective (g := Duflo.gl11 ℚ) (h1.trans (map_zero _).symm)
  rw [Duflo.gl11_bracket_apply] at h2
  have h3 := congrFun h2 2
  simp [Duflo.gl11P, Duflo.gl11N] at h3

end Examples

end SymmetricCoinvariantsSanity

end LieAlgebra
