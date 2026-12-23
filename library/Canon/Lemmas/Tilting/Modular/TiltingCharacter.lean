/-
The characters of the tilting modules determine those of the Weyl modules at a point of the
torus.
-/
import Canon.Lemmas.Tilting.Character.Filtration
import Canon.Lemmas.Tilting.General.WeylWeights
import Canon.Lemmas.Tilting.Modular.CharacterAt
import Canon.Lemmas.Tilting.Ribbon.WeylLattice

/-!
# From the characters of tilting modules to the characters of Weyl modules

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit of a field of
characteristic zero.  If the characters of all tilting modules take the same value at two
points `x`, `y` of the torus, then so do the characters of all Weyl modules of dominant highest
weight.  The indecomposable tilting module of highest weight `ν` has a Weyl filtration in which
the Weyl module of `ν` occurs once and the other factors are Weyl modules of dominant highest
weights strictly below `ν`; the dimensions of the weight spaces add up along a filtration; and
there are only finitely many dominant weights below a given one.

## Main results

* `QuantumGroup.CartanDatum.IsFiniteType.finite_setOf_isDominant_sub_toWeight`,
  `QuantumGroup.CartanDatum.IsFiniteType.induction_isDominant`: below a weight there are
  finitely many dominant weights, and the induction over the dominant weights which follows.
* `Tilting.exists_finrank_weightSpace_eq_sum_of_hasFiltration`: the dimensions of the weight
  spaces of a module of type 1 with a filtration by Weyl modules are the sums of those of the
  factors.
* `Tilting.finsum_finrank_weylModule_mul_eq_of_forall_isIndecomposableTilting_of`: the same for
  any two functions on the weight lattice in place of the two characters, tested on the
  indecomposable tilting modules only.
* `Tilting.characterAt_weylModule_eq_of_forall_isTilting_of`: the statement, from the existence
  of the indecomposable tilting modules and the position of the Weyl module of the highest
  weight in them.
-/

universe u

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- For a datum of finite type and a weight `x`, only finitely many nonnegative combinations
`β` of simple roots have a dominant difference `x - β`. -/
theorem IsFiniteType.finite_setOf_isDominant_sub_toWeight (hC : C.IsFiniteType) (x : I → ℤ) :
    {β : I → ℤ | 0 ≤ β ∧ C.IsDominant (x - C.toWeight β)}.Finite := by
  refine (hC.finite_setOf_rootNorm_le x 0).subset fun β hβ => ?_
  obtain ⟨h0, hd⟩ := hβ
  have h1 : 0 ≤ C.form β (x - C.toWeight β) := C.form_nonneg h0 hd
  rw [form_sub_right] at h1
  have h2 := hC.rootNorm_nonneg β
  change C.rootNorm β ≤ 2 * C.form β x + 0
  unfold rootNorm at h2 ⊢
  linarith

/-- **Induction over the dominant weights** of a datum of finite type: a property of weights
holds for a dominant weight `x` as soon as it holds for `x` whenever it holds for the dominant
weights strictly below `x`, those different from `x` whose difference to `x` is a sum of simple
roots. -/
theorem IsFiniteType.induction_isDominant (hC : C.IsFiniteType) {P : (I → ℤ) → Prop}
    (h : ∀ x : I → ℤ, C.IsDominant x →
      (∀ y : I → ℤ, C.IsDominant y → y ≠ x →
        x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → P y) → P x)
    {x : I → ℤ} (hx : C.IsDominant x) : P x := by
  induction hn : {β : I → ℤ | 0 ≤ β ∧ C.IsDominant (x - C.toWeight β)}.ncard
    using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    refine h x hx fun y hy hyx hxy => ?_
    obtain ⟨γ, hγ, hγx⟩ := exists_toWeight_eq_of_mem_closure hxy
    refine ih _ ?_ hy rfl
    rw [← hn]
    have hsub : (fun β : I → ℤ => β + γ) '' {β | 0 ≤ β ∧ C.IsDominant (y - C.toWeight β)} ⊂
        {β | 0 ≤ β ∧ C.IsDominant (x - C.toWeight β)} := by
      refine ⟨?_, fun hcon => ?_⟩
      · rintro _ ⟨β, ⟨hβ, hd⟩, rfl⟩
        refine ⟨add_nonneg hβ hγ, ?_⟩
        have e : x - C.toWeight (β + γ) = y - C.toWeight β := by
          rw [toWeight_add, hγx]
          abel
        rw [e]
        exact hd
      · obtain ⟨β, ⟨hβ, -⟩, h0⟩ :=
          hcon ⟨le_rfl, by rw [toWeight_zero, sub_zero]; exact hx⟩
        have hγ0 : γ = 0 := by
          funext i
          have h1 := congrFun h0 i
          have h2 := hβ i
          have h3 := hγ i
          simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 ⊢
          omega
        rw [hγ0, toWeight_zero] at hγx
        exact hyx (sub_eq_zero.1 hγx.symm).symm
    calc {β : I → ℤ | 0 ≤ β ∧ C.IsDominant (y - C.toWeight β)}.ncard
        = ((fun β : I → ℤ => β + γ) '' {β | 0 ≤ β ∧ C.IsDominant (y - C.toWeight β)}).ncard :=
          (Set.ncard_image_of_injective _ (add_left_injective γ)).symm
      _ < {β : I → ℤ | 0 ≤ β ∧ C.IsDominant (x - C.toWeight β)}.ncard :=
          Set.ncard_lt_ncard hsub (hC.finite_setOf_isDominant_sub_toWeight x)

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup Module

section Filtration

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)
variable {X : Type*} [AddCommGroup X] [Module k X]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X] [Module.Finite k X]

/-- **The dimensions of the weight spaces add up along a filtration by Weyl modules.**  In
finite type, a finite-dimensional module of type 1 with a filtration by Weyl modules whose
highest weights satisfy `p`, a property of dominant weights, has a finite family of weights
`y j` satisfying `p`, the highest weights of the factors, such that the dimension of each of
its weight spaces is the sum of the dimensions of the weight spaces of the same weight of the
Weyl modules of the `y j`. -/
theorem exists_finrank_weightSpace_eq_sum_of_hasFiltration (hC : C.IsFiniteType)
    (hX : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    (p : (I → ℤ) → Prop) (hp : ∀ y, p y → C.IsDominant y)
    (h : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (fun y : {y : I → ℤ // p y} => WeylModule C k ζ y.1) X) :
    ∃ (n : ℕ) (y : Fin n → I → ℤ), (∀ j, p (y j)) ∧ ∀ μ : I → ℤ,
      finrank k (RestrictedUq.weightSpace (Algebra.lsmul k k X :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) μ) =
        ∑ j, finrank k (RestrictedUq.weightSpace (WeylModule.action C k ζ (y j)) μ) := by
  obtain ⟨n, i, hi⟩ := h.exists_character_eq_sum hX
  refine ⟨n, fun j => (i j).1, fun j => (i j).2, fun μ => ?_⟩
  have hfin : ∀ j, Module.Finite k (WeylModule C k ζ (i j).1) := fun j =>
    finite_weylModule C hC ζ (hp _ (i j).2)
  have h1 := congrArg (fun E : AddMonoidAlgebra ℤ (I → ℤ) => E.coeff μ) hi
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    RestrictedUq.coeff_character] at h1
  exact_mod_cast h1

end Filtration

/-- A finite sum of families of natural numbers with finite support, paired with a family of
coefficients: if `a = a₀ + ∑ j, b j` pointwise and `a` has finite support, then the sum of the
`a μ * c μ` is the sum of the `a₀ μ * c μ` plus the sums of the `b j μ * c μ`. -/
theorem finsum_natCast_mul_eq_add_sum {ι R : Type*} [Semiring R] {n : ℕ} {a a₀ : ι → ℕ}
    {b : Fin n → ι → ℕ} (ha : (Function.support a).Finite)
    (hab : ∀ μ, a μ = a₀ μ + ∑ j, b j μ) (c : ι → R) :
    ∑ᶠ μ, (a μ : R) * c μ = ∑ᶠ μ, (a₀ μ : R) * c μ + ∑ j, ∑ᶠ μ, (b j μ : R) * c μ := by
  classical
  have ha0 : ∀ μ, μ ∉ ha.toFinset → a μ = 0 := fun μ hμ => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hμ
    exact hμ
  have h0 : ∀ μ, μ ∉ ha.toFinset → a₀ μ = 0 ∧ ∀ j, b j μ = 0 := by
    intro μ hμ
    have h1 := ha0 μ hμ
    rw [hab μ] at h1
    have h2 : ∑ j, b j μ = 0 := by omega
    exact ⟨by omega, fun j => Finset.sum_eq_zero_iff.1 h2 j (Finset.mem_univ j)⟩
  have e : ∀ f : ι → ℕ, (∀ μ, μ ∉ ha.toFinset → f μ = 0) →
      ∑ᶠ μ, (f μ : R) * c μ = ∑ μ ∈ ha.toFinset, (f μ : R) * c μ := by
    intro f hf
    refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
    by_contra hcon
    refine hμ ?_
    change (f μ : R) * c μ = 0
    rw [hf μ hcon, Nat.cast_zero, zero_mul]
  rw [e a ha0, e a₀ fun μ hμ => (h0 μ hμ).1,
    Finset.sum_congr rfl fun j _ => e (b j) fun μ hμ => (h0 μ hμ).2 j, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hab μ, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul]

section Main

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- **From the indecomposable tilting modules to the Weyl modules.**  Suppose that every
dominant weight is the highest weight of an indecomposable tilting module, and that the Weyl
module of the highest weight of an indecomposable tilting module embeds in it with a cokernel
filtered by Weyl modules of dominant highest weights strictly below.  Let `e` and `e'` be two
functions on the weight lattice.  If the sums `∑_μ dim T_μ · e μ` and `∑_μ dim T_μ · e' μ` over
the weights agree for every indecomposable tilting module `T`, then they agree for the Weyl
modules of all dominant highest weights. -/
theorem finsum_finrank_weylModule_mul_eq_of_forall_isIndecomposableTilting_of
    (hC : C.IsFiniteType)
    (hex : ∀ x : I → ℤ, C.IsDominant x →
      ∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)),
        IsIndecomposableTilting C (s ^ C.index) x M)
    (hfil : ∀ (x : I → ℤ)
      (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))),
      IsIndecomposableTilting C (s ^ C.index) x M →
      letI : Module (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      ∃ f : WeylModule C k (s ^ C.index) x
          →ₗ[RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)] M.V,
        Function.Injective f ∧
        HasFiltration (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
          (fun y : {y : I → ℤ // C.IsDominant y ∧ y ≠ x ∧
              x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)} =>
            WeylModule C k (s ^ C.index) y.1)
          (M.V ⧸ LinearMap.range f))
    (e e' : (I → ℤ) → k)
    (h : ∀ (x : I → ℤ)
      (T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))),
      IsIndecomposableTilting C (s ^ C.index) x T →
        (∑ᶠ μ : I → ℤ, (Module.finrank k (RestrictedUq.weightSpace T.ρ μ) : k) * e μ) =
          ∑ᶠ μ : I → ℤ, (Module.finrank k (RestrictedUq.weightSpace T.ρ μ) : k) * e' μ)
    {ν : I → ℤ} (hν : C.IsDominant ν) :
    (∑ᶠ μ : I → ℤ, (Module.finrank k
        (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ) : k) * e μ) =
      ∑ᶠ μ : I → ℤ, (Module.finrank k
        (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ) : k) * e' μ := by
  -- the weight multiplicities of the indecomposable tilting module of highest weight `ν`
  have hdec : ∀ ν : I → ℤ, C.IsDominant ν →
      ∃ (T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) (n : ℕ)
        (z : Fin n → I → ℤ), IsIndecomposableTilting C (s ^ C.index) ν T ∧
        (∀ j, C.IsDominant (z j) ∧ z j ≠ ν ∧
          ν - z j ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) ∧
        ∀ μ : I → ℤ, finrank k (RestrictedUq.weightSpace T.ρ μ) =
          finrank k (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ) +
            ∑ j, finrank k
              (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) (z j)) μ) := by
    intro ν hν
    obtain ⟨T, hT⟩ := hex ν hν
    let _ : Module (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)) T.V :=
      Module.compHom T.V T.ρ.toRingHom
    have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)) T.V :=
      ⟨fun c a v => by
        change T.ρ (c • a) v = c • T.ρ a v
        rw [map_smul, LinearMap.smul_apply]⟩
    obtain ⟨f, hf, hfilt⟩ := hfil ν T hT
    have hT1 : RestrictedUq.IsTypeOne T.ρ := hT.1.1
    have hmk : Hopf.IsRepHom T.ρ (Algebra.lsmul k k (T.V ⧸ LinearMap.range f) :
        RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k]
          Module.End k (T.V ⧸ LinearMap.range f))
        ((LinearMap.range f).mkQ.restrictScalars k) :=
      fun a => LinearMap.ext fun v => (LinearMap.range f).mkQ.map_smul a v
    have hsurj : Function.Surjective ((LinearMap.range f).mkQ.restrictScalars k) :=
      Submodule.mkQ_surjective (LinearMap.range f)
    have hq1 := RestrictedUq.IsTypeOne.of_surjective hmk hsurj hT1
    have : Module.Finite k (T.V ⧸ LinearMap.range f) :=
      Module.Finite.of_surjective ((LinearMap.range f).mkQ.restrictScalars k) hsurj
    obtain ⟨n, z, hz, hsum⟩ :=
      exists_finrank_weightSpace_eq_sum_of_hasFiltration C (s ^ C.index) hC hq1 _
        (fun _ hy => hy.1) hfilt
    refine ⟨T, n, z, hT, hz, fun μ => ?_⟩
    rw [← hsum μ]
    refine hT1.finrank_weightSpace_eq_add (f := f.restrictScalars k)
      (ρ₁ := WeylModule.action C k (s ^ C.index) ν)
      (fun a => LinearMap.ext fun w => f.map_smul a w) hmk hf hsurj ?_ μ
    ext v
    change v ∈ LinearMap.range f ↔ (LinearMap.range f).mkQ v = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  -- induction over the dominant weights
  refine hC.induction_isDominant (P := fun ν => (∑ᶠ μ : I → ℤ, (Module.finrank k
      (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ) : k) * e μ) =
    ∑ᶠ μ : I → ℤ, (Module.finrank k
      (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ) : k) * e' μ)
    (fun ν hν ih => ?_) hν
  obtain ⟨T, n, z, hT, hz, hdim⟩ := hdec ν hν
  have hsupp : (Function.support fun μ : I → ℤ =>
      finrank k (RestrictedUq.weightSpace T.ρ μ)).Finite :=
    (RestrictedUq.finite_setOf_weightSpace_ne_bot T.ρ).subset fun μ hμ hbot =>
      hμ (by change finrank k (RestrictedUq.weightSpace T.ρ μ) = 0; rw [hbot, finrank_bot])
  have hxy := h ν T hT
  rw [finsum_natCast_mul_eq_add_sum hsupp hdim, finsum_natCast_mul_eq_add_sum hsupp hdim,
    Finset.sum_congr rfl fun j _ => ih (z j) (hz j).1 (hz j).2.1 (hz j).2.2] at hxy
  exact add_right_cancel hxy

/-- **From the tilting modules to the Weyl modules**, given the indecomposable tilting modules.
Suppose that every dominant weight is the highest weight of an indecomposable tilting module,
and that the Weyl module of the highest weight of an indecomposable tilting module embeds in it
with a cokernel filtered by Weyl modules of dominant highest weights strictly below.  If the
characters of all tilting modules take the same value at `x` and `y`, then so do the characters
of all Weyl modules of dominant highest weight. -/
theorem characterAt_weylModule_eq_of_forall_isTilting_of (hC : C.IsFiniteType)
    (hex : ∀ x : I → ℤ, C.IsDominant x →
      ∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)),
        IsIndecomposableTilting C (s ^ C.index) x M)
    (hfil : ∀ (x : I → ℤ)
      (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))),
      IsIndecomposableTilting C (s ^ C.index) x M →
      letI : Module (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      ∃ f : WeylModule C k (s ^ C.index) x
          →ₗ[RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)] M.V,
        Function.Injective f ∧
        HasFiltration (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))
          (fun y : {y : I → ℤ // C.IsDominant y ∧ y ≠ x ∧
              x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)} =>
            WeylModule C k (s ^ C.index) y.1)
          (M.V ⧸ LinearMap.range f))
    {x y : I → ℤ}
    (h : ∀ T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)),
      isTilting C (s ^ C.index) T → characterAt C s T x = characterAt C s T y)
    {ν : I → ℤ} (hν : C.IsDominant ν) :
    (∑ᶠ μ : I → ℤ, (Module.finrank k
        (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ) : k) *
        ((s ^ (2 * C.scaledWeightForm μ (x + C.rho)) : kˣ) : k)) =
      ∑ᶠ μ : I → ℤ, (Module.finrank k
        (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ) : k) *
        ((s ^ (2 * C.scaledWeightForm μ (y + C.rho)) : kˣ) : k) :=
  finsum_finrank_weylModule_mul_eq_of_forall_isIndecomposableTilting_of C s hC hex hfil
    (fun μ => ((s ^ (2 * C.scaledWeightForm μ (x + C.rho)) : kˣ) : k))
    (fun μ => ((s ^ (2 * C.scaledWeightForm μ (y + C.rho)) : kˣ) : k))
    (fun _ T hT => h T hT.1) hν

end Main

end Tilting
