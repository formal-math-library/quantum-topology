/-
The indecomposable tilting module of the highest root of a simply laced datum.
-/
import Canon.Lemmas.RootSystem.E8Dominant
import Canon.Lemmas.RootSystem.E8Kernel
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.HighestRootCharacter
import Canon.Lemmas.RootSystem.RootSum
import Canon.Lemmas.Tilting.Character.Filtration
import Canon.Lemmas.Tilting.Character.Trace
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.Tilting.E8.WeylTrace
import Canon.Lemmas.Tilting.General.FiltrationTrace
import Canon.Lemmas.Tilting.General.Indecomposable
import Canon.Lemmas.Tilting.General.Invariants
import Canon.Lemmas.Tilting.HighestRootInvariants
import Canon.Lemmas.Tilting.Representation
import Canon.Tilting.Category

/-!
# The indecomposable tilting module of the highest root of `E₈` at `ℓ = 30`

Let `C` be the Cartan datum of the simple Lie algebra of type `E₈`, `θ` the weight of its
highest root and `ζ` a unit of a field of characteristic zero with `ζ ^ 2` of order `30`.  The
Weyl alcove is then the weight `0` alone, and `θ` is the least dominant weight outside it.  This
file shows that the quantum dimension of the indecomposable tilting module `T(θ)`, the trace of
`K_{2ρ}` on it, is zero.

The dominant weights below `θ` are `0` and `θ`, so `T(θ)` contains the Weyl module `Δ(θ)` with
a quotient `Q` on which the quantum group acts through the counit.  The weights of `T(θ)` are
those of `Δ(θ)`, the roots and `0`, so the dual of `T(θ)` is again an indecomposable tilting
module of highest weight `θ` and `T(θ)` is isomorphic to its dual.  The invariants of `Δ(θ)` are
a line, and then `Q` is a line.  The trace of `K_{2ρ}` on `Δ(θ)` is `-1`
(`Tilting.trace_K_twoRho_weylModule_highestRoot_of_cartan_eq_E₈`), so the trace on `T(θ)` is
`-1 + 1`.

* `Matrix.finrank_ker_toLin'_submatrix_equiv`: relabelling rows and columns keeps the dimension
  of the kernel.
* `QuantumGroup.RestrictedUq.weightSpace_ne_bot_or_eq_zero_of_exact`,
  `QuantumGroup.RestrictedUq.exists_mem_roots_or_eq_zero_of_character_eq`,
  `QuantumGroup.RestrictedUq.weightSpace_toWeight_ne_bot_of_character_eq`: weights in an
  extension and weights read off from a character.
* `Tilting.IsIndecomposableTilting.dual_of_lowestWeight`, `Tilting.IsIndecomposableTilting.dual`:
  the dual of an indecomposable tilting module with lowest weight `-z` is an indecomposable
  tilting module of highest weight `z`; if its weights are symmetric enough, of the same highest
  weight.
* `Tilting.weightSpace_zero_eq_top_quotient_of_hasFiltration`,
  `Tilting.weightSpace_neg_ne_bot_and_add_mem_closure_of_injective`,
  `Tilting.finrank_quotient_range_eq_one_of_dualRep`, `Tilting.trace_K_eq_trace_add_one`: the
  quotient of a module by the Weyl module of the highest root.
* `Tilting.trace_K_twoRho_eq_zero_of_isIndecomposableTilting_of_cartan_eq_E₈`: the trace of
  `K_{2ρ}` on `T(θ)` is zero.
-/

universe u

namespace Matrix

/-- The kernel of a square matrix over a field and the kernel of the same matrix with its rows
and columns relabelled along a bijection have the same dimension. -/
theorem finrank_ker_toLin'_submatrix_equiv {m n k : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Field k] (M : Matrix n n k) (e : m ≃ n) :
    Module.finrank k (LinearMap.ker (Matrix.toLin' (M.submatrix e e))) =
      Module.finrank k (LinearMap.ker (Matrix.toLin' M)) := by
  have h : LinearMap.ker (Matrix.toLin' (M.submatrix e e)) =
      (LinearMap.ker (Matrix.toLin' M)).map (LinearEquiv.funCongrLeft k k e).toLinearMap := by
    ext v
    have hv : (LinearEquiv.funCongrLeft k k e).symm v = v ∘ e.symm := rfl
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.toLin'_apply,
      Matrix.toLin'_apply, Matrix.submatrix_mulVec_equiv, hv]
    refine ⟨fun h => funext fun j => ?_, fun h => by rw [h]; rfl⟩
    have hj := congrFun h (e.symm j)
    rwa [Function.comp_apply, e.apply_symm_apply] at hj
  rw [h, LinearEquiv.finrank_map_eq]

end Matrix

namespace QuantumGroup.RestrictedUq

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type u} [Field k] {ζ : kˣ}
  {V S Q : Type*} [AddCommGroup V] [Module k V] [AddCommGroup S] [Module k S]
  [AddCommGroup Q] [Module k Q]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k S}
  {τ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Q}

omit [Fintype I] in
/-- In a short exact sequence `0 → S → V → Q → 0` of representations with `V` of type 1 and
all vectors of `Q` of weight `0`, a weight of `V` is a weight of `S` or is `0`. -/
theorem weightSpace_ne_bot_or_eq_zero_of_exact [Module.Finite k V] (hρ : IsTypeOne ρ)
    {f : S →ₗ[k] V} {p : V →ₗ[k] Q} (hf : Hopf.IsRepHom σ ρ f) (hp : Hopf.IsRepHom ρ τ p)
    (hfi : Function.Injective f) (hps : Function.Surjective p)
    (hex : LinearMap.range f = LinearMap.ker p) (hτ : weightSpace τ 0 = ⊤) {y : I → ℤ}
    (hy : weightSpace ρ y ≠ ⊥) : weightSpace σ y ≠ ⊥ ∨ y = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : weightSpace τ y = ⊥ := by
    by_contra hne
    obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).1 hne
    exact h2 (eq_of_mem_weightSpace_of_mem_weightSpace hq (hτ ▸ Submodule.mem_top) hq0)
  have h4 := hρ.finrank_weightSpace_eq_add hf hp hfi hps hex y
  rw [h1, h3, finrank_bot, finrank_bot] at h4
  exact hy (Submodule.finrank_eq_zero.1 h4)

/-- The coefficient of the sum of the `e^β` over the roots plus the rank times `e^0`. -/
theorem finrank_weightSpace_of_character_eq (hC : C.IsFiniteType) [Module.Finite k S]
    (hχ : character σ = (∑ᶠ β ∈ C.roots, AddMonoidAlgebra.single (C.toWeight β) (1 : ℤ)) +
      AddMonoidAlgebra.single 0 (Fintype.card I : ℤ)) (y : I → ℤ) :
    (Module.finrank k (weightSpace σ y) : ℤ) =
      (∑ β ∈ hC.finite_roots.toFinset, if C.toWeight β = y then (1 : ℤ) else 0) +
        if 0 = y then (Fintype.card I : ℤ) else 0 := by
  classical
  rw [← coeff_character, hχ, finsum_mem_eq_finite_toFinset_sum _ hC.finite_roots,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- A weight of a representation whose formal character is the sum of the `e^β` over the roots
plus a multiple of `e^0` is the weight of a root or `0`. -/
theorem exists_mem_roots_or_eq_zero_of_character_eq (hC : C.IsFiniteType) [Module.Finite k S]
    (hχ : character σ = (∑ᶠ β ∈ C.roots, AddMonoidAlgebra.single (C.toWeight β) (1 : ℤ)) +
      AddMonoidAlgebra.single 0 (Fintype.card I : ℤ)) {y : I → ℤ}
    (hy : weightSpace σ y ≠ ⊥) : (∃ β ∈ C.roots, C.toWeight β = y) ∨ y = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 := finrank_weightSpace_of_character_eq hC hχ y
  rw [Finset.sum_eq_zero fun β hβ => if_neg (h1 β (hC.finite_roots.mem_toFinset.1 hβ)),
    if_neg (Ne.symm h2), add_zero, Int.natCast_eq_zero] at h3
  exact hy (Submodule.finrank_eq_zero.1 h3)

/-- The weight of a root is a weight of a representation whose formal character is the sum of
the `e^β` over the roots plus a multiple of `e^0`. -/
theorem weightSpace_toWeight_ne_bot_of_character_eq (hC : C.IsFiniteType) [Module.Finite k S]
    (hχ : character σ = (∑ᶠ β ∈ C.roots, AddMonoidAlgebra.single (C.toWeight β) (1 : ℤ)) +
      AddMonoidAlgebra.single 0 (Fintype.card I : ℤ)) {β : I → ℤ} (hβ : β ∈ C.roots) :
    weightSpace σ (C.toWeight β) ≠ ⊥ := by
  intro h0
  have h3 := finrank_weightSpace_of_character_eq hC hχ (C.toWeight β)
  rw [h0, finrank_bot, Nat.cast_zero] at h3
  have h4 : (1 : ℤ) ≤ ∑ γ ∈ hC.finite_roots.toFinset,
      if C.toWeight γ = C.toWeight β then (1 : ℤ) else 0 := by
    have h5 := Finset.single_le_sum (f := fun γ => if C.toWeight γ = C.toWeight β then (1 : ℤ)
      else 0) (fun γ _ => by positivity) (hC.finite_roots.mem_toFinset.2 hβ)
    simpa using h5
  have h6 : (0 : ℤ) ≤ if 0 = C.toWeight β then (Fintype.card I : ℤ) else 0 := by positivity
  omega

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup CategoryTheory

section Dual

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- For a Cartan datum of finite type, the dual of an indecomposable tilting module in which
`-z` is a weight and all weights are at least `-z` is an indecomposable tilting module of
highest weight `z`. -/
theorem IsIndecomposableTilting.dual_of_lowestWeight (hC : C.IsFiniteType) {x z : I → ℤ}
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hT : IsIndecomposableTilting C ζ x T)
    (hx : RestrictedUq.weightSpace T.ρ (-z) ≠ ⊥)
    (hwt : ∀ y : I → ℤ, RestrictedUq.weightSpace T.ρ y ≠ ⊥ →
      z + y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :
    IsIndecomposableTilting C ζ z (Hopf.FDRep.dual T) := by
  obtain ⟨⟨hT1, hTt⟩, ⟨hnt, hind⟩, -, -⟩ := hT
  refine ⟨⟨hT1.dualRep, isTilting_dualRep C ζ T.ρ hC hTt⟩, ⟨?_, fun e' he' => ?_⟩, ?_,
    fun y hy => ?_⟩
  · have h : 0 < Module.finrank k (Module.Dual k T.V) := by
      rw [Subspace.dual_finrank_eq]
      exact Module.finrank_pos
    exact Module.finrank_pos_iff.1 h
  · have hE' : Hopf.IsRepHom (Hopf.dualRep T.ρ) (Hopf.dualRep T.ρ) e'.1 := e'.2
    have hidem : e'.1 ∘ₗ e'.1 = e'.1 := congrArg Subtype.val he'
    have hg := RestrictedUq.isPivotalElem_K_twoRho C ζ hC (k := k)
    have hD := Tilting.isRepHom_doubleDualEquiv hg T.ρ
    set D := Tilting.doubleDualEquiv hg T.ρ with hDdef
    have hE : Hopf.IsRepHom T.ρ T.ρ
        (D.symm.toLinearMap ∘ₗ Module.Dual.transpose (R := k) e'.1 ∘ₗ D.toLinearMap) :=
      (_root_.Hopf.IsRepHom.symm hD).comp (hE'.transpose.comp hD)
    have hDE : ∀ (t : T.V) (ψ : Module.Dual k T.V),
        D ((D.symm.toLinearMap ∘ₗ Module.Dual.transpose (R := k) e'.1 ∘ₗ D.toLinearMap) t) ψ =
          D t (e'.1 ψ) := fun t ψ => by
      simp [Module.Dual.transpose_apply]
    have hEE : (D.symm.toLinearMap ∘ₗ Module.Dual.transpose (R := k) e'.1 ∘ₗ D.toLinearMap) ∘ₗ
        (D.symm.toLinearMap ∘ₗ Module.Dual.transpose (R := k) e'.1 ∘ₗ D.toLinearMap) =
        D.symm.toLinearMap ∘ₗ Module.Dual.transpose (R := k) e'.1 ∘ₗ D.toLinearMap := by
      refine LinearMap.ext fun t => D.injective (LinearMap.ext fun ψ => ?_)
      rw [hDE, LinearMap.comp_apply, hDE, hDE, ← LinearMap.comp_apply (f := e'.1), hidem]
    rcases hind ⟨_, Hopf.FDRep.mem_intertwiners hE⟩ (Hopf.FDRep.hom_ext hEE) with h0 | h1
    · left
      have h2 : D.symm.toLinearMap ∘ₗ Module.Dual.transpose (R := k) e'.1 ∘ₗ D.toLinearMap = 0 :=
        congrArg Subtype.val h0
      refine Hopf.FDRep.hom_ext (LinearMap.ext fun ψ => ?_)
      rw [Hopf.FDRep.zero_val, LinearMap.zero_apply]
      refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun Φ => ?_
      obtain ⟨t, rfl⟩ := D.surjective Φ
      rw [← hDE, h2, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    · right
      have h2 : D.symm.toLinearMap ∘ₗ Module.Dual.transpose (R := k) e'.1 ∘ₗ D.toLinearMap =
          LinearMap.id := congrArg Subtype.val h1
      refine Hopf.FDRep.hom_ext (LinearMap.ext fun ψ => ?_)
      rw [Hopf.FDRep.id_val, LinearMap.id_apply, ← sub_eq_zero]
      refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun Φ => ?_
      obtain ⟨t, rfl⟩ := D.surjective Φ
      rw [map_sub, ← hDE, h2, LinearMap.id_apply, sub_self]
  · intro h0
    have h1 := hT1.finrank_weightSpace_dualRep z
    have h2 : RestrictedUq.weightSpace (Hopf.dualRep T.ρ) z = ⊥ := h0
    rw [h2, finrank_bot] at h1
    exact hx (Submodule.finrank_eq_zero.1 h1.symm)
  · have h1 := hwt (-y) (hT1.weightSpace_neg_ne_bot_of_dualRep hy)
    rwa [← sub_eq_add_neg] at h1

/-- For a Cartan datum of finite type, the dual of an indecomposable tilting module of highest
weight `x` in which `-x` is a weight and all weights are at least `-x` is an indecomposable
tilting module of highest weight `x`. -/
theorem IsIndecomposableTilting.dual (hC : C.IsFiniteType) {x : I → ℤ}
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hT : IsIndecomposableTilting C ζ x T)
    (hx : RestrictedUq.weightSpace T.ρ (-x) ≠ ⊥)
    (hwt : ∀ y : I → ℤ, RestrictedUq.weightSpace T.ρ y ≠ ⊥ →
      x + y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :
    IsIndecomposableTilting C ζ x (Hopf.FDRep.dual T) :=
  hT.dual_of_lowestWeight C ζ hC hx hwt

end Dual

section Core

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- A finite-dimensional module of type 1 with a filtration by Weyl modules of highest weight
`0` has the weight `0` only. -/
theorem weightSpace_zero_eq_top_of_hasFiltration {Q : Type*} [AddCommGroup Q] [Module k Q]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) Q] [Module.Finite k Q]
    (hQ : RestrictedUq.IsTypeOne (Algebra.lsmul k k Q :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Q))
    {p : (I → ℤ) → Prop} (hp : ∀ y, p y → y = 0)
    (h : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (fun y : {y : I → ℤ // p y} => WeylModule C k ζ y.1) Q) :
    RestrictedUq.weightSpace (Algebra.lsmul k k Q :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Q) 0 = ⊤ := by
  obtain ⟨n, i, hi⟩ := HasFiltration.exists_character_eq_sum hQ h
  have hfin0 : Module.Finite k (WeylModule C k ζ 0) :=
    Module.Finite.equiv (weylZeroEquiv C k ζ).symm
  have haux : ∀ y : I → ℤ, y = 0 → ∀ μ : I → ℤ, μ ≠ 0 →
      (RestrictedUq.character (Algebra.lsmul k k (WeylModule C k ζ y) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
          Module.End k (WeylModule C k ζ y))).coeff μ = 0 := by
    rintro y rfl μ hμ
    have hact : (Algebra.lsmul k k (WeylModule C k ζ 0) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (WeylModule C k ζ 0)) =
        WeylModule.action C k ζ 0 := AlgHom.ext fun a => LinearMap.ext fun v => rfl
    rw [hact, RestrictedUq.coeff_character, Int.natCast_eq_zero, Submodule.finrank_eq_zero]
    by_contra hne
    exact hμ (eq_zero_of_weightSpace_weylModule_zero_ne_bot C ζ hne)
  have hbot : ∀ μ : I → ℤ, μ ≠ 0 → RestrictedUq.weightSpace (Algebra.lsmul k k Q :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Q) μ = ⊥ := by
    intro μ hμ
    have h1 := RestrictedUq.coeff_character (Algebra.lsmul k k Q :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k Q) μ
    rw [hi, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun j _ => haux _ (hp _ (i j).2) μ hμ] at h1
    exact Submodule.finrank_eq_zero.1 (Int.natCast_eq_zero.1 h1.symm)
  refine top_unique ?_
  rw [← hQ]
  refine iSup_le fun μ => ?_
  by_cases hμ : μ = 0
  · rw [hμ]
  · rw [hbot μ hμ]
    exact bot_le

variable {V : Type*} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V]

/-- Let `x` be a weight such that the dominant weights below `x` are `0` and `x`.  A quotient
of a finite-dimensional module of type 1 that has a filtration by Weyl modules of dominant
highest weights strictly below `x` has the weight `0` only. -/
theorem weightSpace_zero_eq_top_quotient_of_hasFiltration {x : I → ℤ}
    (hbelow : ∀ y : I → ℤ, C.IsDominant y →
      x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = 0 ∨ y = x)
    (hV : RestrictedUq.IsTypeOne (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V)
    (hfil : HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (fun y : {y : I → ℤ // C.IsDominant y ∧ y ≠ x ∧
          x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)} => WeylModule C k ζ y.1)
      (V ⧸ N)) :
    RestrictedUq.weightSpace (Algebra.lsmul k k (V ⧸ N) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V ⧸ N)) 0 = ⊤ := by
  have hp : Hopf.IsRepHom (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
      (Algebra.lsmul k k (V ⧸ N)) (N.mkQ.restrictScalars k) := fun a => LinearMap.ext fun w => rfl
  have hps : Function.Surjective (N.mkQ.restrictScalars k) := Submodule.mkQ_surjective N
  have hQfin : Module.Finite k (V ⧸ N) := Module.Finite.of_surjective _ hps
  exact weightSpace_zero_eq_top_of_hasFiltration C ζ
    (RestrictedUq.IsTypeOne.of_surjective hp hps hV)
    (p := fun y => C.IsDominant y ∧ y ≠ x ∧
      x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot))
    (fun y hy => (hbelow y hy.1 hy.2.2).resolve_right hy.2.1) hfil

omit [Algebra ℚ k] in
/-- **The weights of an extension of a module of weight `0` by the Weyl module of the highest
root.**  Let `C` be an indecomposable Cartan datum of finite type with all symmetrizers `1`
and `θ` the weight of its highest root.  In a finite-dimensional module of type 1 that contains
the Weyl module `Δ(θ)` with a quotient of weight `0`, the weight `-θ` occurs, and every weight
`y` has `θ + y` a sum of simple roots. -/
theorem weightSpace_neg_ne_bot_and_add_mem_closure_of_injective [DecidableEq I]
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (hsym : C.IsSymmetric)
    (hV : RestrictedUq.IsTypeOne (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (f : WeylModule C k ζ (C.toWeight C.highestRoot)
      →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] V) (hf : Function.Injective f)
    (hτ : RestrictedUq.weightSpace (Algebra.lsmul k k (V ⧸ LinearMap.range f) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
          Module.End k (V ⧸ LinearMap.range f)) 0 = ⊤) :
    RestrictedUq.weightSpace (Algebra.lsmul k k V :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
        (-C.toWeight C.highestRoot) ≠ ⊥ ∧
      ∀ y : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k V :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) y ≠ ⊥ →
        C.toWeight C.highestRoot + y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  have hθ := hC.isGreatest_highestRoot hI
  have hdom : C.IsDominant (C.toWeight C.highestRoot) := fun i =>
    CartanDatum.IsFiniteType.toWeight_nonneg_of_maximal
      (fun i β hβ => C.rootReflection_mem_roots i hβ) hθ.maximal i
  have hθ0 : (0 : I → ℤ) ≤ C.highestRoot := fun i => by
    have h := hθ.2 (C.neg_mem_roots hθ.1) i
    rw [Pi.neg_apply] at h
    rw [Pi.zero_apply]
    linarith
  have hSfin : Module.Finite k (WeylModule C k ζ (C.toWeight C.highestRoot)) :=
    Module.Finite.of_injective (f.restrictScalars k) hf
  have hχ : RestrictedUq.character (WeylModule.action C k ζ (C.toWeight C.highestRoot)) =
      (∑ᶠ β ∈ C.roots, AddMonoidAlgebra.single (C.toWeight β) (1 : ℤ)) +
        AddMonoidAlgebra.single 0 (Fintype.card I : ℤ) := by
    rw [character_weylModule C ζ hC hdom,
      C.weylCharacter_toWeight_highestRoot_of_isSymmetric hC hI hsym]
  have hfk : Hopf.IsRepHom (WeylModule.action C k ζ (C.toWeight C.highestRoot))
      (Algebra.lsmul k k V) (f.restrictScalars k) := fun a => LinearMap.ext fun w =>
    f.map_smul a w
  have hp : Hopf.IsRepHom (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
      (Algebra.lsmul k k (V ⧸ LinearMap.range f))
      ((LinearMap.range f).mkQ.restrictScalars k) := fun a => LinearMap.ext fun w => rfl
  have hps : Function.Surjective ((LinearMap.range f).mkQ.restrictScalars k) :=
    Submodule.mkQ_surjective (LinearMap.range f)
  have hex : LinearMap.range (f.restrictScalars k) =
      LinearMap.ker ((LinearMap.range f).mkQ.restrictScalars k) := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rfl
  have hmem : ∀ β ∈ C.roots, C.toWeight C.highestRoot + C.toWeight β ∈
      AddSubmonoid.closure (Set.range C.simpleRoot) := fun β hβ => by
    rw [← C.toWeight_add]
    refine C.mem_closure_range_simpleRoot_iff.2 ⟨C.highestRoot + β, fun i => ?_, rfl⟩
    have h := hθ.2 (C.neg_mem_roots hβ) i
    rw [Pi.neg_apply] at h
    rw [Pi.zero_apply, Pi.add_apply]
    linarith
  have hmem0 : C.toWeight C.highestRoot + 0 ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
    rw [add_zero]
    exact C.mem_closure_range_simpleRoot_iff.2 ⟨C.highestRoot, hθ0, rfl⟩
  refine ⟨?_, fun y hy => ?_⟩
  · have h1 := RestrictedUq.weightSpace_toWeight_ne_bot_of_character_eq hC hχ
      (C.neg_mem_roots hθ.1)
    rw [C.toWeight_neg] at h1
    exact RestrictedUq.weightSpace_ne_bot_of_injective hfk hf h1
  · rcases RestrictedUq.weightSpace_ne_bot_or_eq_zero_of_exact hV hfk hp hf hps hex hτ hy with
      h1 | rfl
    · rcases RestrictedUq.exists_mem_roots_or_eq_zero_of_character_eq hC hχ h1 with
        ⟨β, hβ, rfl⟩ | rfl
      · exact hmem β hβ
      · exact hmem0
    · exact hmem0

/-- **The cokernel of the Weyl module of the highest root in a self-dual indecomposable
module.**  Let `C` be an indecomposable Cartan datum of finite type, `θ` the weight of its
highest root, and let the invariants of the Weyl module `Δ(θ)` be a line.  If `Δ(θ)` is
embedded in a finite-dimensional module `V` whose only idempotent endomorphisms are `0` and the
identity and that is isomorphic to its dual, and the cokernel has the weight `0` only, then
the cokernel has dimension `1`. -/
theorem finrank_quotient_range_eq_one_of_dualRep (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable)
    (hinv : Module.finrank k (RestrictedUq.invariants
      (WeylModule.action C k ζ (C.toWeight C.highestRoot))) = 1)
    (hind : ∀ e : V →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] V,
      e ∘ₗ e = e → e = 0 ∨ e = LinearMap.id)
    (d : V ≃ₗ[k] Module.Dual k V)
    (hd : Hopf.IsRepHom (Algebra.lsmul k k V :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
      (Hopf.dualRep (Algebra.lsmul k k V)) d.toLinearMap)
    (f : WeylModule C k ζ (C.toWeight C.highestRoot)
      →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] V) (hf : Function.Injective f)
    (hτ : RestrictedUq.weightSpace (Algebra.lsmul k k (V ⧸ LinearMap.range f) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
          Module.End k (V ⧸ LinearMap.range f)) 0 = ⊤) :
    Module.finrank k (V ⧸ LinearMap.range f) = 1 := by
  classical
  have hθ0 : C.toWeight C.highestRoot ≠ 0 := fun h =>
    CartanDatum.ne_zero_of_mem_roots (hC.isGreatest_highestRoot hI).1
      (C.eq_zero_of_toWeight_eq_zero hC h)
  have hind' : ∀ e : V →ₗ[k] V, Hopf.IsRepHom (Algebra.lsmul k k V :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
      (Algebra.lsmul k k V) e → e ∘ₗ e = e → e = 0 ∨ e = LinearMap.id := by
    intro e he hee
    rcases hind { e with map_smul' := fun a v => LinearMap.congr_fun (he a) v }
      (LinearMap.ext fun v => LinearMap.congr_fun hee v) with h0 | h1
    · exact Or.inl (LinearMap.ext fun v => LinearMap.congr_fun h0 v)
    · exact Or.inr (LinearMap.ext fun v => LinearMap.congr_fun h1 v)
  have hp : Hopf.IsRepHom (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
      (Algebra.lsmul k k (V ⧸ LinearMap.range f))
      ((LinearMap.range f).mkQ.restrictScalars k) := fun a => LinearMap.ext fun w => rfl
  have hps : Function.Surjective ((LinearMap.range f).mkQ.restrictScalars k) :=
    Submodule.mkQ_surjective (LinearMap.range f)
  have hQfin : Module.Finite k (V ⧸ LinearMap.range f) := Module.Finite.of_surjective _ hps
  have hfk : Hopf.IsRepHom (WeylModule.action C k ζ (C.toWeight C.highestRoot))
      (Algebra.lsmul k k V) (f.restrictScalars k) := fun a => LinearMap.ext fun w =>
    f.map_smul a w
  have hex : LinearMap.range (f.restrictScalars k) =
      LinearMap.ker ((LinearMap.range f).mkQ.restrictScalars k) := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rfl
  have hgen : ∀ s : WeylModule C k ζ (C.toWeight C.highestRoot), ∃ a,
      WeylModule.action C k ζ (C.toWeight C.highestRoot) a
        (WeylModule.highestWeightVector C k ζ (C.toWeight C.highestRoot)) = s := by
    intro s
    have hs : s ∈ Submodule.span (RestrictedUq (RootDatum.rootLattice C) k ζ)
        {WeylModule.highestWeightVector C k ζ (C.toWeight C.highestRoot)} := by
      rw [WeylModule.span_highestWeightVector]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hs
    exact ⟨a, ha⟩
  exact RestrictedUq.finrank_eq_one_of_indecomposable_of_dualRep hC hind' hθ0 hfk hf hp hps
    hex hτ (WeylModule.highestWeightVector_mem_weightSpace C k ζ _) hgen hinv d hd

omit [Fintype I] in
/-- The trace of `K_ν` on a finite-dimensional module with a submodule whose cokernel is a line
of weight `0` is the trace on the submodule plus `1`. -/
theorem trace_K_eq_trace_add_one {S : Type*} [AddCommGroup S] [Module k S]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
    (f : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] V) (hf : Function.Injective f)
    (hτ : RestrictedUq.weightSpace (Algebra.lsmul k k (V ⧸ LinearMap.range f) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
          Module.End k (V ⧸ LinearMap.range f)) 0 = ⊤)
    (h1 : Module.finrank k (V ⧸ LinearMap.range f) = 1) (ν : I →₀ ℤ) :
    LinearMap.trace k V ((Algebra.lsmul k k V :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ ν)) =
      LinearMap.trace k S ((Algebra.lsmul k k S :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k S)
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ ν)) + 1 := by
  have hps : Function.Surjective ((LinearMap.range f).mkQ.restrictScalars k) :=
    Submodule.mkQ_surjective (LinearMap.range f)
  have hQfin : Module.Finite k (V ⧸ LinearMap.range f) := Module.Finite.of_surjective _ hps
  have hSfin : Module.Finite k S := Module.Finite.of_injective (f.restrictScalars k) hf
  have hex : Function.Exact (f.restrictScalars k)
      ((LinearMap.range f).mkQ.restrictScalars k) := fun v => by
    rw [LinearMap.restrictScalars_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have hid : (Algebra.lsmul k k (V ⧸ LinearMap.range f) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V ⧸ LinearMap.range f))
      (RestrictedUq.K (RootDatum.rootLattice C) k ζ ν) = LinearMap.id :=
    LinearMap.ext fun q => by
      rw [RestrictedUq.apply_eq_counit_smul_of_weightSpace_zero_eq_top hτ,
        RestrictedUq.counit_K, one_smul, LinearMap.id_apply]
  rw [LinearMap.trace_eq_add_of_exact hf hps hex
    (f₁ := (Algebra.lsmul k k S : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
      Module.End k S) (RestrictedUq.K (RootDatum.rootLattice C) k ζ ν))
    (f₃ := (Algebra.lsmul k k (V ⧸ LinearMap.range f) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V ⧸ LinearMap.range f))
      (RestrictedUq.K (RootDatum.rootLattice C) k ζ ν))
    (LinearMap.ext fun w => (f.map_smul _ w).symm) (LinearMap.ext fun w => rfl),
    hid, LinearMap.trace_id, h1, Nat.cast_one]

end Core

section E8

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (ζ : kˣ)

/-- The kernel of the matrix `(ζ + ζ⁻¹) + (2 - a)`, `a` the Cartan matrix of a datum of type
`E₈`, at a unit `ζ` with `ζ ^ 2` of order `30`, is a line. -/
theorem finrank_ker_of_cartan_eq_E₈ {k : Type*} [Field k] (ζ : kˣ) (e : I ≃ Fin 8)
    (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) (hζ : orderOf (ζ ^ 2) = 30) :
    Module.finrank k (LinearMap.ker (Matrix.toLin'
      ((((ζ : k) + ((ζ⁻¹ : kˣ) : k) + 2) • (1 : Matrix I I k)) -
        C.cartan.map (Int.cast : ℤ → k)))) = 1 := by
  have h : (((ζ : k) + ((ζ⁻¹ : kˣ) : k) + 2) • (1 : Matrix I I k)) -
      C.cartan.map (Int.cast : ℤ → k) =
      ((((ζ : k) + ((ζ⁻¹ : kˣ) : k) + 2) • (1 : Matrix (Fin 8) (Fin 8) k)) -
        CartanMatrix.E₈.map (Int.cast : ℤ → k)).submatrix e e := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, he, Matrix.one_apply,
      Matrix.one_apply]
    simp only [e.apply_eq_iff_eq]
  rw [h, Matrix.finrank_ker_toLin'_submatrix_equiv]
  exact CartanMatrix.finrank_ker_E₈_of_orderOf_sq ζ hζ

/-- **The module `T(θ)` of `E₈` at `ℓ = 30` has quantum dimension zero.**  Let `C` be the
Cartan datum of the simple Lie algebra of type `E₈`, `ζ` a unit of a field of characteristic
zero with `ζ ^ 2` of order `30`, and `T` an indecomposable tilting module whose highest weight
is the weight `θ` of the highest root.  Then the trace of `K_{2ρ}` on `T` is zero. -/
theorem trace_K_twoRho_eq_zero_of_isIndecomposableTilting_of_cartan_eq_E₈ (hC : C.IsSimple)
    (e : I ≃ Fin 8) (he : ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j))
    (hζ : orderOf (ζ ^ 2) = 30)
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hT : IsIndecomposableTilting C ζ (C.toWeight C.highestRoot) T) :
    LinearMap.trace k T.V
      (T.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) = 0 := by
  have hft : C.IsFiniteType := hC.1
  have hI : C.IsIndecomposable := hC.2.1
  have hsym : C.IsSymmetric := fun i => by
    obtain ⟨i₀, hi₀⟩ := hC.2.2
    rw [CartanDatum.d_eq_of_cartan_apply_eq_E₈ he i i₀, hi₀]
  have hinv : Module.finrank k (RestrictedUq.invariants
      (WeylModule.action C k ζ (C.toWeight C.highestRoot))) = 1 :=
    (finrank_invariants_weylModule_highestRoot_of_isSymmetric C ζ hft hI hsym).trans
      (finrank_ker_of_cartan_eq_E₈ C ζ e he hζ)
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) T.V :=
    Module.compHom T.V T.ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) T.V :=
    ⟨fun c a v => by
      change T.ρ (c • a) v = c • T.ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  have hact : (Algebra.lsmul k k T.V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k T.V) = T.ρ :=
    AlgHom.ext fun a => LinearMap.ext fun v => rfl
  have hV : RestrictedUq.IsTypeOne (Algebra.lsmul k k T.V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k T.V) := by
    rw [hact]
    exact hT.1.1
  obtain ⟨f, hf, hfil⟩ := exists_isRepHom_weylModule_of_isIndecomposableTilting C ζ hft hT
  have hτ := weightSpace_zero_eq_top_quotient_of_hasFiltration C ζ
    (fun y hy h => C.eq_zero_or_eq_toWeight_highestRoot_of_cartan_eq_E₈ e he hy h) hV
    (LinearMap.range f) hfil
  obtain ⟨hx, hwt⟩ := weightSpace_neg_ne_bot_and_add_mem_closure_of_injective C ζ hft hI hsym hV
    f hf hτ
  rw [hact] at hx hwt
  obtain ⟨iso⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ hft hT
    (IsIndecomposableTilting.dual C ζ hft hT hx hwt)
  have hd : Hopf.IsRepHom (Algebra.lsmul k k T.V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k T.V)
      (Hopf.dualRep (Algebra.lsmul k k T.V))
      (Hopf.FDRep.linearEquivOfIso iso).toLinearMap := by
    rw [hact]
    exact Hopf.FDRep.isRepHom_linearEquivOfIso iso
  have h1 := finrank_quotient_range_eq_one_of_dualRep C ζ hft hI hinv
    (Hopf.FDRep.eq_zero_or_eq_id_of_comp_self hT.2.1.2) (Hopf.FDRep.linearEquivOfIso iso) hd
    f hf hτ
  have htr := trace_K_eq_trace_add_one C ζ f hf hτ h1 C.twoRho
  rw [hact] at htr
  rw [htr]
  have hS : (Algebra.lsmul k k (WeylModule C k ζ (C.toWeight C.highestRoot)) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k]
        Module.End k (WeylModule C k ζ (C.toWeight C.highestRoot))) =
      WeylModule.action C k ζ (C.toWeight C.highestRoot) :=
    AlgHom.ext fun a => LinearMap.ext fun v => rfl
  rw [hS, trace_K_twoRho_weylModule_highestRoot_of_cartan_eq_E₈ C ζ hC e he hζ, neg_add_cancel]

end E8

end Tilting
