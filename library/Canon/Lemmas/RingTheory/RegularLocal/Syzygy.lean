import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Mathlib.Algebra.Field.IsField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Hilbert's syzygy theorem for regular local rings

Over a regular local ring of dimension `d`, whatever free covers are chosen, the `d`-th syzygies of
a finitely generated module are free. The induction cuts by an element `x` of the maximal ideal
outside its square: a syzygy has no `x`-torsion, so it is free as soon as its reduction modulo `x`
is free over `R ⧸ (x)`.

## Main results

* `Module.SyzygiesFree`: all `n`-th syzygies of a module are free.
* `IsRegularLocalRing.syzygiesFree`: the theorem.
-/

universe u

open Pointwise

namespace Module

/-- For every choice of finite free covers, the `n`-th syzygy module of `M` is free. -/
def SyzygiesFree (R : Type u) [CommRing R] :
    ℕ → ∀ (M : Type u) [AddCommGroup M] [Module R M], Prop
  | 0, M, _, _ => Module.Free R M
  | n + 1, M, _, _ => ∀ (k : ℕ) (π : (Fin k → R) →ₗ[R] M), Function.Surjective π →
      SyzygiesFree R n (LinearMap.ker π)

variable {R : Type u} [CommRing R]

/-- Freeness of syzygies transports along isomorphisms. -/
theorem SyzygiesFree.congr {n : ℕ} {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) (h : SyzygiesFree R n M) : SyzygiesFree R n N := by
  induction n generalizing M N with
  | zero =>
    have : Module.Free R M := h
    exact Module.Free.of_equiv e
  | succ n ih =>
    intro k π hπ
    exact ih (LinearEquiv.ofEq _ _ (by simp)) (h k (e.symm.toLinearMap ∘ₗ π)
      (e.symm.surjective.comp hπ))

/-- Freeness of syzygies lifts from the reduction modulo a regular element of the radical. -/
theorem SyzygiesFree.of_quotSMulTop [IsNoetherianRing R] {x : R} (hxR : IsSMulRegular R x)
    (hx : x ∈ (⊥ : Ideal R).jacobson) {n : ℕ} {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hxM : IsSMulRegular M x)
    (h : SyzygiesFree (R ⧸ Ideal.span {x}) n (QuotSMulTop x M)) : SyzygiesFree R n M := by
  induction n generalizing M with
  | zero =>
    have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    exact (Module.free_quotSMulTop_iff_free R M hx hxM).1 h
  | succ n ih =>
    intro k π hπ
    let q : (Fin k → R) →ₗ[R] (Fin k → R ⧸ Ideal.span {x}) :=
      (Ideal.Quotient.mkₐ R (Ideal.span {x})).toLinearMap.compLeft _
    let π' : (Fin k → R ⧸ Ideal.span {x}) →ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x M :=
      Fintype.linearCombination _ fun i => Submodule.Quotient.mk (π (Pi.single i 1))
    have hπ' : ∀ v, π' (q v) = Submodule.Quotient.mk (π v) := fun v => by
      rw [Fintype.linearCombination_apply]
      conv_rhs => rw [← (Pi.basisFun R (Fin k)).sum_repr v, ← Submodule.mkQ_apply, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [q]
    have hq : Function.Surjective q := fun w => by
      choose v hv using fun i => Ideal.Quotient.mk_surjective (w i)
      exact ⟨v, funext hv⟩
    have hq0 : ∀ v, q v = 0 → ∃ u, x • u = v := fun v hv => by
      have : ∀ i, ∃ a, a * x = v i := fun i =>
        Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hv i))
      choose a ha using this
      exact ⟨a, funext fun i => by simp [← ha i, mul_comm]⟩
    have hx0 : ∀ (u : Fin k → R), q (x • u) = 0 := fun u => funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton'.2 ⟨u i, mul_comm _ _⟩)
    have hker : IsSMulRegular (LinearMap.ker π) x :=
      (IsSMulRegular.pi fun _ => hxR).submodule _ _
    refine ih hker (SyzygiesFree.congr ?_ (h k π' fun y => ?_))
    · let f : LinearMap.ker π →ₗ[R] LinearMap.ker π' :=
        { toFun := fun v => ⟨q v, LinearMap.mem_ker.2 <| by
            rw [hπ', v.2, Submodule.Quotient.mk_zero]⟩
          map_add' := fun v w => Subtype.ext (map_add q (v : Fin k → R) w)
          map_smul' := fun r v => Subtype.ext (map_smul q r (v : Fin k → R)) }
      refine (LinearEquiv.ofBijective
        ((x • (⊤ : Submodule R (LinearMap.ker π))).liftQ f ?_) ⟨?_, ?_⟩
        |>.extendScalarsOfSurjective Ideal.Quotient.mk_surjective).symm
      · rintro v hv
        obtain ⟨u, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hv
        exact Subtype.ext (hx0 u)
      · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, ← le_bot_iff, Submodule.map_le_iff_le_comap,
          Submodule.comap_bot, Submodule.ker_mkQ]
        intro v hv
        obtain ⟨u, hu⟩ := hq0 v (congrArg Subtype.val hv)
        refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨⟨u, hxM ?_⟩, trivial,
          Subtype.ext hu⟩
        have hv' : π (v : Fin k → R) = 0 := v.2
        simpa [← hu] using hv'
      · rintro ⟨w, hw⟩
        obtain ⟨v, rfl⟩ := hq w
        obtain ⟨m, -, hm⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
          ((Submodule.Quotient.mk_eq_zero _).1 ((hπ' v).symm.trans hw))
        obtain ⟨u, rfl⟩ := hπ m
        exact ⟨Submodule.Quotient.mk ⟨v - x • u, by simp [← hm]⟩,
          Subtype.ext (show q (v - x • u) = q v by rw [map_sub, hx0, sub_zero])⟩
    · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨v, rfl⟩ := hπ m
      exact ⟨q v, hπ' v⟩

end Module

namespace IsRegularLocalRing

open IsLocalRing Module

/-- **Hilbert's syzygy theorem**: over a regular local ring of dimension `d` all `d`-th syzygies of
finitely generated modules are free. -/
theorem syzygiesFree (R : Type u) [CommRing R] [IsRegularLocalRing R] (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Finite R M] : SyzygiesFree R (maximalIdeal R).spanFinrank M := by
  generalize hd : (maximalIdeal R).spanFinrank = d
  induction d generalizing R M with
  | zero =>
    have hF : IsField R := isField_iff_maximalIdeal_eq.2
      ((Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing).1 hd)
    let _ := hF.toField
    exact Module.Free.of_divisionRing R M
  | succ d ih =>
    intro k π _
    have : IsDomain R := IsRegularLocalRing.isDomain R
    obtain ⟨x, hx, hx2⟩ : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 := by
      refine SetLike.not_le_iff_exists.1 fun h => ?_
      rw [Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
          (maximalIdeal R).fg_of_isNoetherianRing (by rwa [smul_eq_mul, ← pow_two])
          (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge, Submodule.spanFinrank_bot] at hd
      omega
    have hx0 : x ≠ 0 := fun h => hx2 (h ▸ zero_mem _)
    obtain ⟨hreg, hdim⟩ := quotient_span_singleton_of_notMem_sq hx hx2
    have hd' : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by
      rw [← hreg.spanFinrank_maximalIdeal, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R),
        hd] at hdim
      have : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = d + 1 := by exact_mod_cast hdim
      omega
    have : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x (LinearMap.ker π)) :=
      Module.Finite.of_restrictScalars_finite R _ _
    have hxR : IsSMulRegular R x := fun a b h => mul_left_cancel₀ hx0 h
    exact SyzygiesFree.of_quotSMulTop hxR (by rwa [jacobson_eq_maximalIdeal ⊥ bot_ne_top])
      ((IsSMulRegular.pi fun _ => hxR).submodule _ _) (ih _ _ hd')

end IsRegularLocalRing
