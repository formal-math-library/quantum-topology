import Canon.Algebra.Central.Brauer
import Canon.NumberTheory.GlobalField.Adele
import Canon.NumberTheory.LocalField.BrauerGroup
import Mathlib.Algebra.Colimit.DirectLimit

noncomputable section

open scoped Classical

universe u

namespace FunctionField

section Places

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- The group of (Weil) divisors `Div(X) = ⊕_{v ∈ X^0} ℤ` of the complete smooth curve `X` with
function field `F` over `k`: the free abelian group on the places of `F/k`. For `X̄ = X ⊗_k k^s`
it is taken with `k^s` and `K̄ = k^s(X̄)` in place of `k` and `F`.
See more: milne-adt, proof of Theorem A.7, p. 131.
Catalogue: nt-def-group-of-weil-divisors. -/
abbrev WeilDivisor (k F : Type u) [Field k] [Field F] [Algebra k F] : Type u := Place k F →₀ ℤ

/-- The embedding `F → K_v` of `F` in its completion at the place `v`.
See more: milne-adt, Appendix A, p. 131, prose ('Global class field theory').
Catalogue: nt-con-global-invariant-map-for-the-function-field-of-a-curve-over. -/
instance Place.algebraCompletion (v : Place k F) : Algebra F v.Completion :=
  (UniformSpace.Completion.coeRingHom.comp (WithVal.equiv v.valuation).symm.toRingHom).toAlgebra

/-- The normalised valuation `K_v → ℤ ∪ {0}` (`|π| = exp(-1)` for a uniformiser `π`): the surjective
`ℤᵐ⁰`-valued valuation equivalent to the valuation of `K_v`. It is unique when it exists; if none
exists (the place is not discrete) it is the trivial valuation.
See more: milne-adt, Appendix A, p. 131, prose ('Global class field theory').
Catalogue: nt-con-global-invariant-map-for-the-function-field-of-a-curve-over. -/
def Place.normalizedValuation (v : Place k F) :
    Valuation v.Completion (WithZero (Multiplicative ℤ)) :=
  if h : ∃ w : Valuation v.Completion (WithZero (Multiplicative ℤ)),
      w.IsEquiv Valued.v ∧ Function.Surjective w then h.choose else 1

variable (k F) in
/-- The global invariant map `inv_K : Br(K) → ℚ/ℤ`, `inv_K(a) = Σ_{v ∈ X^0} inv_v(a_v)`, for the
function field `K` of a complete smooth curve over a finite field `k`. Here `a_v ∈ Br(K_v)` is
the base change of `a` and `inv_v` is the local invariant for the normalised valuation of `K_v`.
The sum is `∑ᶠ`, which is the finite sum over the places with `inv_v(a_v) ≠ 0`.
See more: milne-adt, Appendix A, p. 131, prose ('Global class field theory').
Catalogue: nt-con-global-invariant-map-for-the-function-field-of-a-curve-over. -/
def globalInvariant [Finite k] (a : BrauerGroup.{u, u} F) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  ∑ᶠ v : Place k F, BrauerGroup.localInvariant v.normalizedValuation
    (BrauerGroup.baseChange F v.Completion a)

variable (k F) in
/-- The idèle group `J_F`: the units of the adele ring, i.e. the `(a_v) ∈ ∏_v K_vˣ` with
`a_v ∈ R_vˣ` for all but finitely many places `v`.
See more: milne-adt, Appendix A, p. 132, prose.
Catalogue: nt-def-limit-id-le-and-id-le-class-groups-j-and-c-over-k-s. -/
abbrev IdeleGroup : Type u := (AdeleRing k F)ˣ

variable (k F) in
/-- The principal idèles `F^× ⊆ J_F`: the idèles whose component at every place is the image of
one `c ∈ F` (then `c ≠ 0`).
See more: milne-adt, Appendix A, p. 132, prose.
Catalogue: nt-def-limit-id-le-and-id-le-class-groups-j-and-c-over-k-s. -/
def IdeleGroup.principal : Subgroup (IdeleGroup k F) where
  carrier := {a | ∃ c : F, ∀ v : Place k F, (a : AdeleRing k F) v = algebraMap F v.Completion c}
  one_mem' := ⟨1, fun v => by simp only [Units.val_one, RestrictedProduct.one_apply, map_one]⟩
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, fun v => by
      simp only [Units.val_mul, RestrictedProduct.mul_apply, hc v, hd v, map_mul]⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    refine ⟨c⁻¹, fun v => ?_⟩
    have h1 : (a : AdeleRing k F) v * ((a⁻¹ : IdeleGroup k F) : AdeleRing k F) v = 1 := by
      rw [← RestrictedProduct.mul_apply, Units.mul_inv]; rfl
    by_cases h0 : c = 0
    · rw [hc v, h0, map_zero, zero_mul] at h1
      exact (subsingleton_of_zero_eq_one h1).elim _ _
    · refine (IsUnit.of_mul_eq_one _ h1).mul_left_cancel (h1.trans ?_)
      rw [hc v, ← map_mul, mul_inv_cancel₀ h0, map_one]

variable (k F) in
/-- The idèle class group `C_F = J_F / F^×`.
See more: milne-adt, Appendix A, p. 132, prose.
Catalogue: nt-def-limit-id-le-and-id-le-class-groups-j-and-c-over-k-s. -/
abbrev IdeleClassGroup : Type u := IdeleGroup k F ⧸ IdeleGroup.principal k F

end Places

variable (k K Ks : Type u) [Field k] [Field K] [Field Ks] [Algebra k K] [Algebra K Ks]
  [Algebra k Ks] [IsScalarTower k K Ks]

/-- The finite extensions `F` of `K` inside `K^s`, ordered by inclusion.
See more: milne-adt, Appendix A, p. 132, prose.
Catalogue: nt-def-limit-id-le-and-id-le-class-groups-j-and-c-over-k-s. -/
abbrev FiniteSubext : Type u := {F : IntermediateField K Ks // FiniteDimensional K F}

/-- Two finite extensions of `K` in `K^s` lie in their compositum.
See more: milne-adt, Appendix A, p. 132, prose.
Catalogue: nt-def-limit-id-le-and-id-le-class-groups-j-and-c-over-k-s. -/
instance : IsDirected (FiniteSubext K Ks) (· ≤ ·) := ⟨fun F L => by
  have := F.2
  have := L.2
  exact ⟨⟨F.1 ⊔ L.1, inferInstance⟩, le_sup_left (a := F.1), le_sup_right (a := F.1)⟩⟩

/-- `K` itself is a finite extension of `K` in `K^s`.
See more: milne-adt, Appendix A, p. 132, prose.
Catalogue: nt-def-limit-id-le-and-id-le-class-groups-j-and-c-over-k-s. -/
instance : Nonempty (FiniteSubext K Ks) := ⟨⟨⊥, inferInstance⟩⟩

/-- The transition maps `J_F → J_L` (`F ⊆ L` finite over `K` in `K^s`): a directed system of
homomorphisms sending `F^×` into `L^×`, whose component at a place `w` of `L` over the place `v`
of `F` (`w ∩ F = v`) is the completion `F_v → L_w` of `F → L` applied to the `v`-component.
See more: milne-adt, Appendix A, p. 132, prose.
Catalogue: nt-def-limit-id-le-and-id-le-class-groups-j-and-c-over-k-s. -/
structure IdeleSystem where
  /-- The map `J_F → J_L`. -/
  map : ∀ F L : FiniteSubext K Ks, F ≤ L → IdeleGroup k F.1 →* IdeleGroup k L.1
  /-- `J_F → J_F` is the identity. -/
  map_self : ∀ (F : FiniteSubext K Ks) (h : F ≤ F) (a : IdeleGroup k F.1), map F F h a = a
  /-- The maps compose along `F ⊆ L ⊆ M`. -/
  map_map : ∀ (F L M : FiniteSubext K Ks) (h₁ : F ≤ L) (h₂ : L ≤ M) (a : IdeleGroup k F.1),
    map L M h₂ (map F L h₁ a) = map F M (h₁.trans h₂) a
  /-- The `w`-component of the image of `a` is the completed inclusion applied to `a_v`. -/
  map_apply : ∀ (F L : FiniteSubext K Ks) (h : F ≤ L) (a : IdeleGroup k F.1) (v : Place k F.1)
    (w : Place k L.1), w.1.comap (IntermediateField.inclusion h).toRingHom = v.1 →
    (map F L h a : AdeleRing k L.1) w = UniformSpace.Completion.map
      (WithVal.map v.valuation w.valuation (IntermediateField.inclusion h).toRingHom)
      ((a : AdeleRing k F.1) v)
  /-- `F^×` is sent into `L^×`. -/
  map_principal : ∀ (F L : FiniteSubext K Ks) (h : F ≤ L),
    IdeleGroup.principal k F.1 ≤ (IdeleGroup.principal k L.1).comap (map F L h)

variable {k K Ks} (ρ : IdeleSystem k K Ks)

/-- The idèle groups `J_F` with the maps of `ρ` form a directed system.
See more: milne-adt, Appendix A, p. 132, prose.
Catalogue: nt-def-limit-id-le-and-id-le-class-groups-j-and-c-over-k-s. -/
instance : DirectedSystem (fun F : FiniteSubext K Ks => IdeleGroup k F.1) (ρ.map · · ·) where
  map_self F a := ρ.map_self F _ a
  map_map {_ _ _} h₁ h₂ a := ρ.map_map _ _ _ h₁ h₂ a

/-- `C_F → C_L`, induced by `J_F → J_L` on the quotients by `F^×` and `L^×`.
See more: milne-adt, Appendix A, p. 132, prose.
Catalogue: nt-def-limit-id-le-and-id-le-class-groups-j-and-c-over-k-s. -/
def IdeleSystem.classMap (F L : FiniteSubext K Ks) (h : F ≤ L) :
    IdeleClassGroup k F.1 →* IdeleClassGroup k L.1 :=
  QuotientGroup.map _ _ (ρ.map F L h) (ρ.map_principal F L h)

/-- The idèle class groups `C_F` with the induced maps form a directed system.
See more: milne-adt, Appendix A, p. 132, prose.
Catalogue: nt-def-limit-id-le-and-id-le-class-groups-j-and-c-over-k-s. -/
instance : DirectedSystem (fun F : FiniteSubext K Ks => IdeleClassGroup k F.1)
    (ρ.classMap · · ·) where
  map_self F a := QuotientGroup.induction_on a fun b => by
    simp only [IdeleSystem.classMap, QuotientGroup.map_mk, ρ.map_self]
  map_map {_ _ _} h₁ h₂ a := QuotientGroup.induction_on a fun b => by
    simp only [IdeleSystem.classMap, QuotientGroup.map_mk, ρ.map_map]

/-- `J = lim_→ J_F`, the direct limit over the finite extensions `F` of `K` in `K^s`.
See more: milne-adt, Appendix A, p. 132, prose.
Catalogue: nt-def-limit-id-le-and-id-le-class-groups-j-and-c-over-k-s. -/
abbrev IdeleSystem.IdeleLimit : Type u :=
  DirectLimit (fun F : FiniteSubext K Ks => IdeleGroup k F.1) ρ.map

/-- `C = lim_→ C_F`, the direct limit over the finite extensions `F` of `K` in `K^s`.
See more: milne-adt, Appendix A, p. 132, prose.
Catalogue: nt-def-limit-id-le-and-id-le-class-groups-j-and-c-over-k-s. -/
abbrev IdeleSystem.ClassLimit : Type u :=
  DirectLimit (fun F : FiniteSubext K Ks => IdeleClassGroup k F.1) ρ.classMap

end FunctionField
