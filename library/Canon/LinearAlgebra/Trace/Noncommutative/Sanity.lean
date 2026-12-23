import Canon.LinearAlgebra.Trace.Noncommutative

noncomputable section

open Module

namespace NoncommutativeTraceSanity

section Trace

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The standard-basis trace on `Rⁿ` is the class of `Σᵢ φ(eᵢ)ᵢ`. -/
theorem stdTrace_eq {n : ℕ} (φ : (Fin n → R) →ₗ[R] (Fin n → R)) :
    (Pi.basisFun R (Fin n)).hattoriStallingsTrace φ =
      QuotientAddGroup.mk (∑ i, φ (Pi.single i 1) i) := by
  simp [Basis.hattoriStallingsTrace, Pi.basisFun_apply, Pi.basisFun_repr]

/-- A linear map out of `Rⁿ` in coordinates: `A v = Σₖ vₖ • A(eₖ)`. -/
theorem apply_eq_sum {n m : ℕ} (A : (Fin n → R) →ₗ[R] (Fin m → R)) (v : Fin n → R) :
    A v = ∑ k, v k • A (Pi.single k 1) := by
  have hv : v = ∑ k, v k • (Pi.single k 1 : Fin n → R) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul]

/-- `Tr(B ∘ A) = Tr(A ∘ B)` in `R♮` for `A : Rⁿ → Rᵐ`, `B : Rᵐ → Rⁿ`. -/
theorem trace_comp_comm {n m : ℕ} (A : (Fin n → R) →ₗ[R] (Fin m → R))
    (B : (Fin m → R) →ₗ[R] (Fin n → R)) :
    (Pi.basisFun R (Fin n)).hattoriStallingsTrace (B ∘ₗ A) =
      (Pi.basisFun R (Fin m)).hattoriStallingsTrace (A ∘ₗ B) := by
  have h1 : ∀ i, B (A (Pi.single i 1)) i = ∑ k, A (Pi.single i 1) k * B (Pi.single k 1) i := by
    intro i
    rw [apply_eq_sum B]
    simp [Finset.sum_apply]
  have h2 : ∀ k, A (B (Pi.single k 1)) k = ∑ i, B (Pi.single k 1) i * A (Pi.single i 1) k := by
    intro k
    rw [apply_eq_sum A]
    simp [Finset.sum_apply]
  rw [stdTrace_eq, stdTrace_eq, QuotientAddGroup.eq, neg_add_eq_sub]
  simp only [LinearMap.comp_apply, h1, h2]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact AddSubgroup.sum_mem _ fun k _ => AddSubgroup.subset_closure ⟨_, _, rfl⟩

/-- The trace is additive in the endomorphism. -/
theorem basisTrace_add {ι : Type*} [Fintype ι] (b : Basis ι R M) (φ ψ : M →ₗ[R] M) :
    b.hattoriStallingsTrace (φ + ψ) = b.hattoriStallingsTrace φ + b.hattoriStallingsTrace ψ := by
  simp [Basis.hattoriStallingsTrace, Finset.sum_add_distrib]

/-- A basis trace is the standard-basis trace of the endomorphism in coordinates. -/
theorem basisTrace_eq_std {n : ℕ} (b : Basis (Fin n) R M) (α : M →ₗ[R] M) :
    b.hattoriStallingsTrace α = (Pi.basisFun R (Fin n)).hattoriStallingsTrace
      (b.equivFun.toLinearMap ∘ₗ α ∘ₗ b.equivFun.symm.toLinearMap) := by
  rw [stdTrace_eq]
  simp [Basis.hattoriStallingsTrace, Basis.equivFun_apply]

/-- Two splittings `Rⁿ ⇄ M`, `Rᵐ ⇄ M` give the same trace. -/
theorem trace_split_eq {n m : ℕ} (α : M →ₗ[R] M) (f : (Fin n → R) →ₗ[R] M)
    (g : M →ₗ[R] Fin n → R) (f' : (Fin m → R) →ₗ[R] M) (g' : M →ₗ[R] Fin m → R)
    (hfg : f ∘ₗ g = LinearMap.id) (hfg' : f' ∘ₗ g' = LinearMap.id) :
    (Pi.basisFun R (Fin n)).hattoriStallingsTrace (g ∘ₗ α ∘ₗ f) =
      (Pi.basisFun R (Fin m)).hattoriStallingsTrace (g' ∘ₗ α ∘ₗ f') := by
  have e : ∀ x, f (g x) = x := fun x => LinearMap.congr_fun hfg x
  have e' : ∀ x, f' (g' x) = x := fun x => LinearMap.congr_fun hfg' x
  have h1 : g ∘ₗ α ∘ₗ f = (g ∘ₗ f') ∘ₗ (g' ∘ₗ α ∘ₗ f) := LinearMap.ext fun v => by simp [e']
  have h2 : (g' ∘ₗ α ∘ₗ f) ∘ₗ (g ∘ₗ f') = g' ∘ₗ α ∘ₗ f' := LinearMap.ext fun v => by simp [e]
  rw [h1, trace_comp_comm, h2]

/-- The projective trace is the trace of `g ∘ α ∘ f` for any splitting `f ∘ g = id`. -/
theorem trace_eq_of_split [Module.Finite R M] [Module.Projective R M] (α : M →ₗ[R] M) {n : ℕ}
    (f : (Fin n → R) →ₗ[R] M) (g : M →ₗ[R] Fin n → R) (hfg : f ∘ₗ g = LinearMap.id) :
    LinearMap.hattoriStallingsTrace R M α =
      (Pi.basisFun R (Fin n)).hattoriStallingsTrace (g ∘ₗ α ∘ₗ f) := by
  obtain ⟨-, -, h⟩ :=
    (Module.Finite.exists_comp_eq_id_of_projective R M).choose_spec.choose_spec.choose_spec
  exact trace_split_eq α _ _ f g h hfg

/-- **Basis independence.** The trace of `α` relative to any two finite bases of `M` agrees in
`R♮`, over an arbitrary (noncommutative) ring.
Catalogue: nt-def-noncommutative-trace-of-an-endomorphism-of-a-free-module-ove. -/
theorem hattoriStallingsTrace_basis_indep {n m : ℕ} (b : Basis (Fin n) R M)
    (b' : Basis (Fin m) R M) (α : M →ₗ[R] M) :
    b.hattoriStallingsTrace α = b'.hattoriStallingsTrace α := by
  rw [basisTrace_eq_std b, basisTrace_eq_std b']
  exact trace_split_eq α b.equivFun.symm.toLinearMap b.equivFun.toLinearMap
    b'.equivFun.symm.toLinearMap b'.equivFun.toLinearMap (LinearMap.ext fun x => by simp)
    (LinearMap.ext fun x => by simp)

/-- **Agreement with Mathlib.** Over a commutative ring the trace relative to a basis is the
class of Mathlib's `LinearMap.trace`.
Catalogue: nt-def-noncommutative-trace-of-an-endomorphism-of-a-free-module-ove. -/
theorem hattoriStallingsTrace_eq_trace {S N ι : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    [Fintype ι] [DecidableEq ι] (b : Basis ι S N) (α : N →ₗ[S] N) :
    b.hattoriStallingsTrace α = QuotientAddGroup.mk (LinearMap.trace S N α) := by
  rw [LinearMap.trace_eq_matrix_trace S b]
  simp [Basis.hattoriStallingsTrace, Matrix.trace, LinearMap.toMatrix_apply]

/-- **Commutative rings.** For a commutative ring `S`, the projection `S → S♮` is injective
(`S♮ = S`): no element of `S` is lost, in particular `S♮ ≠ 0` for `S ≠ 0`.
Catalogue: nt-def-noncommutative-trace-of-an-endomorphism-of-a-free-module-ove. -/
theorem commutatorQuotient_mk_injective (S : Type*) [CommRing S] :
    Function.Injective (QuotientAddGroup.mk : S → Ring.CommutatorQuotient S) := by
  intro x y h
  rw [QuotientAddGroup.eq] at h
  have hbot : AddSubgroup.closure {x : S | ∃ a b : S, a * b - b * a = x} = ⊥ := by
    rw [eq_bot_iff, AddSubgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    simp [mul_comm]
  rw [hbot, AddSubgroup.mem_bot, neg_add_eq_zero] at h
  exact h

/-- **Commutators die in `R♮`.** For any ring `R` and `a, b ∈ R`, `[ab] = [ba]` in `R♮`.
Catalogue: nt-def-noncommutative-trace-of-an-endomorphism-of-a-free-module-ove. -/
theorem commutatorQuotient_mk_mul_comm (a b : R) :
    (QuotientAddGroup.mk (a * b) : Ring.CommutatorQuotient R) = QuotientAddGroup.mk (b * a) := by
  rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub]
  exact neg_mem (AddSubgroup.subset_closure ⟨a, b, rfl⟩)

/-- **Agreement on free modules.** For `M` free with a finite basis `b`, the projective trace is
the trace relative to `b`: the complement `N` in `M ⊕ N ≅ Rⁿ` contributes nothing.
Catalogue: nt-def-noncommutative-trace-of-an-endomorphism-of-a-finitely-genera. -/
theorem hattoriStallingsTrace_eq_basis [Module.Finite R M] [Module.Projective R M] {n : ℕ}
    (b : Basis (Fin n) R M) (α : M →ₗ[R] M) :
    LinearMap.hattoriStallingsTrace R M α = b.hattoriStallingsTrace α := by
  rw [trace_eq_of_split α b.equivFun.symm.toLinearMap b.equivFun.toLinearMap
    (LinearMap.ext fun x => by simp)]
  exact (basisTrace_eq_std b α).symm

/-- **Additivity.** `Tr(α + β | M) = Tr(α|M) + Tr(β|M)` for `M` finitely generated projective.
Catalogue: nt-def-noncommutative-trace-of-an-endomorphism-of-a-finitely-genera. -/
theorem hattoriStallingsTrace_add [Module.Finite R M] [Module.Projective R M]
    (α β : M →ₗ[R] M) :
    LinearMap.hattoriStallingsTrace R M (α + β) =
      LinearMap.hattoriStallingsTrace R M α + LinearMap.hattoriStallingsTrace R M β := by
  simp only [LinearMap.hattoriStallingsTrace, LinearMap.add_comp, LinearMap.comp_add,
    basisTrace_add]

end Trace

section GroupTrace

local notation "ℤC₂" => MonoidAlgebra ℤ (Multiplicative (ZMod 2))

variable {Λ G : Type*} [CommRing Λ] [Group G]

/-- **Identity coefficient of a group element.** `ε([r σ]) = r` if `σ = e` and `0` otherwise
(not the augmentation `r`, nor `|G| r`).
Catalogue: nt-def-the-valued-g-trace-tr-g-on-projective-g-modules. -/
theorem identityCoeff_single [DecidableEq G] (σ : G) (r : Λ) :
    MonoidAlgebra.identityCoeff Λ G (QuotientAddGroup.mk (MonoidAlgebra.single σ r)) =
      if σ = 1 then r else 0 := by
  simp [MonoidAlgebra.identityCoeff, MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- **In `ℤ[C₂]`, `ε` is not the augmentation.** For `σ` the generator of `C₂`,
`ε([1 + σ]) = 1` (the augmentation would give `2`).
Catalogue: nt-def-the-valued-g-trace-tr-g-on-projective-g-modules. -/
theorem identityCoeff_C₂ :
    MonoidAlgebra.identityCoeff ℤ (Multiplicative (ZMod 2))
      (QuotientAddGroup.mk (1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1)) =
      1 := by
  rw [QuotientAddGroup.mk_add, map_add, MonoidAlgebra.one_def, identityCoeff_single,
    identityCoeff_single]
  simp

/-- **Regular module.** On `Λ[G]` as a module over itself, the `G`-trace of right multiplication
by `x` is the identity coefficient `x_e`; in particular `Tr^G(id | Λ[G]) = 1`.
Catalogue: nt-def-the-valued-g-trace-tr-g-on-projective-g-modules. -/
theorem groupTrace_toSpanSingleton (x : MonoidAlgebra Λ G) :
    LinearMap.groupTrace (LinearMap.toSpanSingleton (MonoidAlgebra Λ G) _ x) = x.coeff 1 := by
  rw [LinearMap.groupTrace, hattoriStallingsTrace_eq_basis (Basis.singleton (Fin 1) _)]
  simp [Basis.hattoriStallingsTrace, MonoidAlgebra.identityCoeff]

/-- **Example in `ℤ[C₂]`.** For `σ` the generator of `C₂`, `Tr^G(id | ℤ[C₂]) = 1` and
`Tr^G(· σ | ℤ[C₂]) = 0`, while their `ℤ`-traces are `2` and `0`.
Catalogue: nt-def-the-valued-g-trace-tr-g-on-projective-g-modules. -/
theorem groupTrace_C₂ :
    LinearMap.groupTrace (LinearMap.id : ℤC₂ →ₗ[ℤC₂] ℤC₂) = (1 : ℤ) ∧
    LinearMap.groupTrace (LinearMap.toSpanSingleton ℤC₂ ℤC₂
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1)) = (0 : ℤ) := by
  constructor
  · have : (LinearMap.id : ℤC₂ →ₗ[ℤC₂] ℤC₂) = LinearMap.toSpanSingleton ℤC₂ ℤC₂ 1 :=
      LinearMap.ext fun y => by simp
    rw [this, groupTrace_toSpanSingleton]
    simp
  · rw [groupTrace_toSpanSingleton]
    simp [MonoidAlgebra.coeff_single]

end GroupTrace

section Coinvariants

/-- **Sign of `W⁻`.** For `W = ℤ` (written multiplicatively) with `deg = id`, the element of
degree `−1` lies in `W⁻` and the element of degree `1` does not.
Catalogue: nt-con-coinvariants-p-g-of-a-monoid-extension-of-g-and-the-induced. -/
theorem nonposDegreeSubmonoid_int :
    Multiplicative.ofAdd (-1 : ℤ) ∈ (MonoidHom.id (Multiplicative ℤ)).nonposDegreeSubmonoid ∧
      Multiplicative.ofAdd (1 : ℤ) ∉ (MonoidHom.id (Multiplicative ℤ)).nonposDegreeSubmonoid := by
  simp [MonoidHom.nonposDegreeSubmonoid]

variable {Λ W P : Type*} [CommRing Λ] [Group W] [AddCommGroup P] [Module Λ P]
  {deg : W →* Multiplicative ℤ}

/-- **Units of `W⁻`.** `w` and `w⁻¹` both lie in `W⁻` exactly when `w ∈ G = ker(deg)`.
Catalogue: nt-con-coinvariants-p-g-of-a-monoid-extension-of-g-and-the-induced. -/
theorem mem_nonposDegreeSubmonoid_and_inv (w : W) :
    (w ∈ deg.nonposDegreeSubmonoid ∧ w⁻¹ ∈ deg.nonposDegreeSubmonoid) ↔ w ∈ deg.ker := by
  simp only [MonoidHom.nonposDegreeSubmonoid, Submonoid.mem_mk, Subsemigroup.mem_mk,
    Set.mem_ofPred_eq, map_inv, toAdd_inv, Left.neg_nonpos_iff, MonoidHom.mem_ker]
  constructor
  · rintro ⟨h1, h2⟩
    exact Multiplicative.toAdd.injective (le_antisymm h1 h2)
  · intro h
    simp [h]

/-- **`G` acts trivially on `P_G`.** For `g ∈ G = ker(deg)`, `[g·p] = [p]` in `P_G`.
Catalogue: nt-con-coinvariants-p-g-of-a-monoid-extension-of-g-and-the-induced. -/
theorem restrictDegreeZero_mk (ρ : Representation Λ deg.nonposDegreeSubmonoid P)
    (g : W) (hg : g ∈ deg.nonposDegreeSubmonoid) (hg0 : deg g = 1) (p : P) :
    Representation.Coinvariants.mk ρ.restrictDegreeZero (ρ ⟨g, hg⟩ p) =
      Representation.Coinvariants.mk ρ.restrictDegreeZero p :=
  Representation.Coinvariants.mk_self_apply ρ.restrictDegreeZero ⟨g, hg0⟩ p

/-- **Induced map.** `w ∈ W⁻` acts on `P_G` by `[p] ↦ [w·p]`.
Catalogue: nt-con-coinvariants-p-g-of-a-monoid-extension-of-g-and-the-induced. -/
theorem coinvariantsEnd_mk (ρ : Representation Λ deg.nonposDegreeSubmonoid P)
    (w : deg.nonposDegreeSubmonoid) (p : P) :
    ρ.coinvariantsEnd w (Representation.Coinvariants.mk _ p) =
      Representation.Coinvariants.mk _ (ρ w p) := by
  simp [Representation.coinvariantsEnd]

/-- **Depends only on the degree.** If `deg w = deg w'` then `w` and `w'` induce the same
endomorphism of `P_G`.
Catalogue: nt-con-coinvariants-p-g-of-a-monoid-extension-of-g-and-the-induced. -/
theorem coinvariantsEnd_eq_of_deg_eq (ρ : Representation Λ deg.nonposDegreeSubmonoid P)
    (w w' : deg.nonposDegreeSubmonoid) (h : deg w = deg w') :
    ρ.coinvariantsEnd w = ρ.coinvariantsEnd w' := by
  have hg0 : deg ((w' : W) * (w : W)⁻¹) = 1 := by simp [h]
  have hg : (w' : W) * (w : W)⁻¹ ∈ deg.nonposDegreeSubmonoid := by
    simp [MonoidHom.nonposDegreeSubmonoid, hg0]
  have hw : w' = ⟨_, hg⟩ * w := Subtype.ext (by simp)
  refine Representation.Coinvariants.hom_ext (LinearMap.ext fun p => ?_)
  have hp := congrArg (fun u => ρ u p) hw
  simp only [map_mul, Module.End.mul_apply] at hp
  simp only [LinearMap.comp_apply, coinvariantsEnd_mk]
  rw [hp]
  exact (restrictDegreeZero_mk ρ _ hg hg0 (ρ w p)).symm

/-- **All of `G` acts trivially on `P_G`.** An element of `W⁻` of degree `0` (i.e. of `G`)
induces the identity of `P_G`.
Catalogue: nt-con-coinvariants-p-g-of-a-monoid-extension-of-g-and-the-induced. -/
theorem coinvariantsEnd_eq_id_of_deg_eq_one (ρ : Representation Λ deg.nonposDegreeSubmonoid P)
    (w : deg.nonposDegreeSubmonoid) (h : deg w = 1) :
    ρ.coinvariantsEnd w = LinearMap.id := by
  rw [coinvariantsEnd_eq_of_deg_eq ρ w 1 (by simpa using h)]
  refine Representation.Coinvariants.hom_ext (LinearMap.ext fun p => ?_)
  simp [coinvariantsEnd_mk]

end Coinvariants

end NoncommutativeTraceSanity
