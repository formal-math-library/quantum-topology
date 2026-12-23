import Canon.NumberTheory.HabiroRing.Evaluation
import Canon.NumberTheory.Padics.Fracture
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.RootsOfUnity.Minpoly

noncomputable section

open Polynomial Filter Topology

/-- `P_n`, the set of primes `p` coprime to `n` (so `P_0 = ∅`, `P_1` is the set of all primes).
See more: habiro-unified-wrt, §13.2, unnumbered, p. 48.
Catalogue: qt-not-p-n-the-set-of-primes-coprime-with-n. -/
def Nat.primesCoprimeTo (n : ℕ) : Set ℕ := {p | p.Prime ∧ p.Coprime n}

namespace PadicComplexInt

variable (p : ℕ) [Fact p.Prime]

/-- The valuation ring `O_p` of `ℂ_p` is a topological ring for the subspace topology.
See more: habiro-unified-wrt, §13.3, unnumbered, p. 49.
Catalogue: qt-con-valuation-ring-and-unit-circle-of-a-complete-non-archimedean. -/
instance isTopologicalRing : IsTopologicalRing 𝓞_ℂ_[p] :=
  Subring.instIsTopologicalRing (PadicComplexInt p).toSubring

/-- The valuation ring `O_p` of `ℂ_p` is a uniform additive group for the subspace uniformity.
See more: habiro-unified-wrt, §13.3, unnumbered, p. 49.
Catalogue: qt-con-valuation-ring-and-unit-circle-of-a-complete-non-archimedean. -/
instance isUniformAddGroup : IsUniformAddGroup 𝓞_ℂ_[p] :=
  AddSubgroup.isUniformAddGroup (PadicComplexInt p).toSubring.toAddSubgroup

/-- The valuation ring `O_p` is complete, being closed in the complete field `ℂ_p`.
See more: habiro-unified-wrt, §13.3, unnumbered, p. 49.
Catalogue: qt-con-valuation-ring-and-unit-circle-of-a-complete-non-archimedean. -/
instance completeSpace : CompleteSpace 𝓞_ℂ_[p] :=
  haveI : IsClosed ((PadicComplexInt p : ValuationSubring ℂ_[p]) : Set ℂ_[p]) :=
    Valued.isClosed_valuationSubring ℂ_[p]
  IsClosed.completeSpace_coe

/-- A chosen field embedding `Q̄ ↪ Q̄_p` of the algebraic closure of `ℚ` in `ℂ` into
`AlgebraicClosure ℚ_[p]`, given by `IsAlgClosed.lift`; the default choice for `torsionToUnits`.
See more: habiro-unified-wrt, §13.3, unnumbered, p. 49.
Catalogue: qt-con-valuation-ring-and-unit-circle-of-a-complete-non-archimedean. -/
def algebraicClosureEmbedding : algebraicClosure ℚ ℂ →ₐ[ℚ] PadicAlgCl p :=
  @IsAlgClosed.lift (PadicAlgCl p) _ _ ℚ _ _ (algebraicClosure ℚ ℂ) _ _ _ _ _ _
    (algebraicClosure.isAlgebraic ℚ ℂ)

/-- `Z ⊂ U(O_p)`: the complex roots of unity as units of `O_p`, via a chosen field embedding
`ι : Q̄ ↪ Q̄_p ⊂ ℂ_p` (for instance `algebraicClosureEmbedding p`).
See more: habiro-unified-wrt, §13.3, unnumbered, p. 49.
Catalogue: qt-con-valuation-ring-and-unit-circle-of-a-complete-non-archimedean. -/
def torsionToUnits (ι : algebraicClosure ℚ ℂ →ₐ[ℚ] PadicAlgCl p) :
    CommGroup.torsion ℂˣ →* (𝓞_ℂ_[p])ˣ :=
  have hmem (ζ : CommGroup.torsion ℂˣ) : ((ζ : ℂˣ) : ℂ) ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 ((IsPrimitiveRoot.coe_units_iff.2
      (IsPrimitiveRoot.orderOf (ζ : ℂˣ))).isIntegral ζ.2.orderOf_pos).tower_top.isAlgebraic
  let toQbar : CommGroup.torsion ℂˣ →* (algebraicClosure ℚ ℂ)ˣ :=
    { toFun := fun ζ => Units.mk0 ⟨((ζ : ℂˣ) : ℂ), hmem ζ⟩
        fun h => (ζ : ℂˣ).ne_zero (congrArg Subtype.val h)
      map_one' := Units.ext rfl
      map_mul' := fun _ _ => Units.ext rfl }
  let e : CommGroup.torsion ℂˣ →* ℂ_[p]ˣ :=
    (Units.map ((algebraMap (PadicAlgCl p) ℂ_[p] : PadicAlgCl p →* ℂ_[p]).comp
      (ι : algebraicClosure ℚ ℂ →* PadicAlgCl p))).comp toQbar
  have hv (ζ : CommGroup.torsion ℂˣ) : Valued.v (e ζ : ℂ_[p]) = 1 := by
    have hζ : ζ ^ orderOf (ζ : ℂˣ) = 1 := Subtype.ext (pow_orderOf_eq_one _)
    refine (pow_eq_one_iff_of_nonneg zero_le ζ.2.orderOf_pos.ne').1 ?_
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hζ, map_one, Units.val_one, map_one]
  { toFun := fun ζ => ⟨⟨e ζ, (hv ζ).le⟩, ⟨e ζ⁻¹, (hv ζ⁻¹).le⟩,
      Subtype.ext (by
        rw [MulMemClass.coe_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
        rfl),
      Subtype.ext (by
        rw [MulMemClass.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
        rfl)⟩
    map_one' := Units.ext (Subtype.ext (congrArg Units.val (map_one e)))
    map_mul' := fun ζ ξ => Units.ext (Subtype.ext (congrArg Units.val (map_mul e ζ ξ))) }

end PadicComplexInt

namespace HabiroRing

/-- A representative in `ℤ[q]` of the level-`n` component of `f ∈ Ẑ[q]`.
See more: habiro-unified-wrt, §13.3, unnumbered, p. 49.
Catalogue: qt-con-the-continuous-evaluation-homomorphisms-ev-x-and-ev-u-op. -/
private def rep (f : HabiroRing) (n : ℕ) : ℤ[X] := (Ideal.Quotient.mk_surjective (f.1 n)).choose

/-- The continuous evaluation `ev_x : Ẑ[q] → S`, `f ↦ lim_n f_n(x)` (`f_n` any lift of the level-`n`
component), at a point `x` of a complete Hausdorff ring whose ideals `((x)_n)` tend to `0`.
See more: habiro-unified-wrt, §13.3, unnumbered, p. 49.
Catalogue: qt-con-the-continuous-evaluation-homomorphisms-ev-x-and-ev-u-op. -/
def continuousEval {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [CompleteSpace S] [T2Space S] (x : S) (hx : Tendsto
      (fun n => (Ideal.span {aeval x (qPochhammer ℤ n)} : Set S)) atTop (𝓝 0).smallSets) :
    HabiroRing →+* S :=
  have mk_rep (f : HabiroRing) (n : ℕ) :
      Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ n}) (rep f n) = f.1 n :=
    (Ideal.Quotient.mk_surjective (f.1 n)).choose_spec
  have hsub {n : ℕ} {P Q : ℤ[X]} (h : Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ n}) P =
      Ideal.Quotient.mk _ Q) : aeval x P - aeval x Q ∈ Ideal.span {aeval x (qPochhammer ℤ n)} := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
    exact Ideal.mem_span_singleton'.2 ⟨aeval x c, by rw [← map_mul, hc, map_sub]⟩
  have mk_rep_le (f : HabiroRing) {m n : ℕ} (h : m ≤ n) : Ideal.Quotient.mk
      (Ideal.span {qPochhammer ℤ m}) (rep f n) = Ideal.Quotient.mk _ (rep f m) := by
    rw [mk_rep f m, ← f.2 m n h, ← mk_rep f n, Ideal.Quotient.factor_mk]
  have hlim (f : HabiroRing) (P : ℕ → ℤ[X])
      (hP : ∀ n, Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ n}) (P n) = f.1 n) :
      Tendsto (fun n => aeval x (P n)) atTop (𝓝 (limUnder atTop fun n => aeval x (rep f n))) := by
    have hc : CauchySeq fun n => aeval x (rep f n) := by
      rw [cauchySeq_iff, uniformity_eq_comap_nhds_zero]
      rintro V ⟨U, hU, hUV⟩
      obtain ⟨N, hN⟩ := (tendsto_smallSets_iff.1 hx U hU).exists
      refine ⟨N, fun k hk l hl => hUV ?_⟩
      show aeval x (rep f l) - aeval x (rep f k) ∈ U
      have h := sub_mem (hsub (mk_rep_le f hl)) (hsub (mk_rep_le f hk))
      exact hN (by simpa only [sub_sub_sub_cancel_right, SetLike.mem_coe] using h)
    have h0 : Tendsto (fun n => aeval x (P n) - aeval x (rep f n)) atTop (𝓝 0) :=
      tendsto_def.2 fun U hU => (tendsto_smallSets_iff.1 hx U hU).mono fun n hn =>
        hn (hsub ((hP n).trans (mk_rep f n).symm))
    simpa only [sub_add_cancel, zero_add] using h0.add hc.tendsto_limUnder
  { toFun := fun f => limUnder atTop fun n => aeval x (rep f n)
    map_one' := tendsto_nhds_unique (hlim 1 (fun _ => 1) fun _ => map_one _)
      (by simpa only [map_one] using tendsto_const_nhds)
    map_mul' := fun f g => tendsto_nhds_unique
      (hlim (f * g) (fun n => rep f n * rep g n) fun n => by
        show Ideal.Quotient.mk _ (rep f n * rep g n) = f.1 n * g.1 n
        rw [map_mul, mk_rep, mk_rep])
      (by simpa only [map_mul] using (hlim f _ (mk_rep f)).mul (hlim g _ (mk_rep g)))
    map_zero' := tendsto_nhds_unique (hlim 0 (fun _ => 0) fun _ => map_zero _)
      (by simpa only [map_zero] using tendsto_const_nhds)
    map_add' := fun f g => tendsto_nhds_unique
      (hlim (f + g) (fun n => rep f n + rep g n) fun n => by
        show Ideal.Quotient.mk _ (rep f n + rep g n) = f.1 n + g.1 n
        rw [map_add, mk_rep, mk_rep])
      (by simpa only [map_add] using (hlim f _ (mk_rep f)).add (hlim g _ (mk_rep g))) }

variable (p : ℕ) [Fact p.Prime]

/-- `ev_{U(O_p)} : Ẑ[q] → Fun(U(O_p), O_p)`, `f ↦ (x ↦ ev_x f)`, given Lemma 13.2 as `hU`.
See more: habiro-unified-wrt, §13.3, unnumbered, p. 49.
Catalogue: qt-con-the-continuous-evaluation-homomorphisms-ev-x-and-ev-u-op. -/
def evalUnitCircle (hU : ∀ x : (𝓞_ℂ_[p])ˣ, Tendsto (fun n => (Ideal.span
    {aeval (x : 𝓞_ℂ_[p]) (qPochhammer ℤ n)} : Set 𝓞_ℂ_[p])) atTop (𝓝 0).smallSets) :
    HabiroRing →+* ((𝓞_ℂ_[p])ˣ → 𝓞_ℂ_[p]) :=
  RingHom.pi fun x => continuousEval (x : 𝓞_ℂ_[p]) (hU x)

/-- `ev_V : Ẑ[q] → Fun(V, O_p)`, `f ↦ ev_{U(O_p)}(f)|_V`, for a subset `V ⊆ U(O_p)`.
See more: habiro-unified-wrt, §13.3, unnumbered, p. 50.
Catalogue: qt-con-the-restricted-evaluation-homomorphism-ev-v. -/
def evalRestrict (hU : ∀ x : (𝓞_ℂ_[p])ˣ, Tendsto (fun n => (Ideal.span
    {aeval (x : 𝓞_ℂ_[p]) (qPochhammer ℤ n)} : Set 𝓞_ℂ_[p])) atTop (𝓝 0).smallSets)
    (V : Set (𝓞_ℂ_[p])ˣ) : HabiroRing →+* (V → 𝓞_ℂ_[p]) :=
  RingHom.pi fun x : V => (Pi.evalRingHom _ (x : (𝓞_ℂ_[p])ˣ)).comp (evalUnitCircle p hU)

end HabiroRing

/-- `Fun^G(L^×, L)`: the ring of functions `φ : L^× → L` with `φ(σ x) = σ(φ x)` for every
`σ ∈ Aut_K(L)` (for `L = F̄_p`, `K = 𝔽_p`, the Galois-equivariant functions of Habiro §13.4).
See more: habiro-unified-wrt, §13.4, unnumbered, p. 51.
Catalogue: qt-con-the-mod-p-evaluation-homomorphism-on-the-power-series-ring. -/
def galoisEquivariantFun (K L : Type*) [Field K] [Field L] [Algebra K L] : Subring (Lˣ → L) where
  carrier := {φ | ∀ (σ : L ≃ₐ[K] L) (x y : Lˣ), (y : L) = σ x → φ y = σ (φ x)}
  one_mem' := fun σ _ _ _ => (map_one σ).symm
  mul_mem' := fun ha hb σ x y h => by simp only [Pi.mul_apply, ha σ x y h, hb σ x y h, map_mul]
  zero_mem' := fun σ _ _ _ => (map_zero σ).symm
  add_mem' := fun ha hb σ x y h => by simp only [Pi.add_apply, ha σ x y h, hb σ x y h, map_add]
  neg_mem' := fun ha σ x y h => by simp only [Pi.neg_apply, ha σ x y h, map_neg]

namespace Polynomial

/-- The coefficient change `R̂[q] → R̂'[q]` induced by `φ : R → R'` on each `R[q]/((q)_n)`; for
`φ : ℤ → 𝔽_p` it is the reduction `Ẑ[q] → F̂_p[q] = lim_n 𝔽_p[q]/((q)_n)`.
See more: habiro-unified-wrt, §13.4, unnumbered, p. 51.
Catalogue: qt-con-the-induced-homomorphism-on-the-mod-p-power-series-ring. -/
def cyclotomicCompletionMap {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') :
    CyclotomicCompletion R →+* CyclotomicCompletion R' :=
  have h (n : ℕ) : Ideal.span {qPochhammer R n} ≤
      (Ideal.span {qPochhammer R' n}).comap (mapRingHom φ) := by
    have hq : mapRingHom φ (qPochhammer R n) = qPochhammer R' n := by
      simp only [qPochhammer, map_prod, map_sub, map_one, map_pow, coe_mapRingHom, map_X]
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, hq]
    exact Ideal.mem_span_singleton_self _
  (RingHom.pi fun n => (Ideal.quotientMap _ (mapRingHom φ) (h n)).comp
      ((Pi.evalRingHom _ n).comp (cyclotomicCompletionSubring R).subtype)).codRestrict _
    fun f m n hmn => by
      obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (f.1 n)
      simp only [RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype]
      rw [← f.2 m n hmn, ← hP, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk,
        Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]

variable (p : ℕ) [Fact p.Prime]

/-- The evaluation `R̂[q] → Fun^G(F̄_p^×, F̄_p)`, `f ↦ (x ↦ f(x))`, `f(x)` the level-`ord x`
component, reduced to `𝔽_p[q]` and evaluated at `x` (well defined as `(x)_{ord x} = 0`). For `R = ℤ`
this is `ev_{F̄_p^×}`; for `R = 𝔽_p` it is `s'_{F̄_p} : F̂_p[q] → Fun^G(F̄_p^×, F̄_p)`.
See more: habiro-unified-wrt, §13.4, unnumbered, p. 51.
Catalogue: qt-con-the-mod-p-evaluation-homomorphism-on-the-power-series-ring. -/
def evalAlgClosureUnits (R : Type*) [CommRing R] [Algebra R (ZMod p)] :
    CyclotomicCompletion R →+* galoisEquivariantFun (ZMod p) (AlgebraicClosure (ZMod p)) :=
  have hzero (x : (AlgebraicClosure (ZMod p))ˣ) :
      aeval (x : AlgebraicClosure (ZMod p)) (qPochhammer (ZMod p) (orderOf x)) = 0 := by
    let E := IntermediateField.adjoin (ZMod p) {(x : AlgebraicClosure (ZMod p))}
    have := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := ZMod p) (x : AlgebraicClosure (ZMod p)))
    have : Finite E := Module.finite_of_finite (ZMod p)
    let u : Eˣ := Units.mk0 ⟨x, IntermediateField.mem_adjoin_simple_self _ _⟩
      fun h => x.ne_zero (congrArg Subtype.val h)
    have hxu : Units.map (E.val : E →* AlgebraicClosure (ZMod p)) u = x := Units.ext rfl
    have hpos : 0 < orderOf x := by
      rw [← hxu, orderOf_injective _ (Units.map_injective Subtype.val_injective) u]
      exact orderOf_pos u
    rw [qPochhammer, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.2 (Nat.sub_lt hpos one_pos)) ?_
    rw [Nat.sub_add_cancel (m := 1) hpos, map_sub, map_one, map_pow, aeval_X,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, sub_self]
  have hq (n : ℕ) : mapRingHom (algebraMap R (ZMod p)) (qPochhammer R n) = qPochhammer (ZMod p) n :=
    by simp only [qPochhammer, map_prod, map_sub, map_one, map_pow, coe_mapRingHom, map_X]
  let ev (x : (AlgebraicClosure (ZMod p))ˣ) :
      CyclotomicCompletion R →+* AlgebraicClosure (ZMod p) :=
    (Ideal.Quotient.lift (Ideal.span {qPochhammer R (orderOf x)})
        ((aeval (x : AlgebraicClosure (ZMod p))).toRingHom.comp
          (mapRingHom (algebraMap R (ZMod p))))
        fun a ha => by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
          rw [RingHom.comp_apply, map_mul, hq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
            hzero x, mul_zero]).comp
      ((Pi.evalRingHom _ (orderOf x)).comp (cyclotomicCompletionSubring R).subtype)
  have hequiv (f : CyclotomicCompletion R) (σ : AlgebraicClosure (ZMod p) ≃ₐ[ZMod p] _)
      (x y : (AlgebraicClosure (ZMod p))ˣ) (hy : (y : AlgebraicClosure (ZMod p)) = σ x) :
      ev y f = σ (ev x f) := by
    have hord : orderOf y = orderOf x := by
      rw [← orderOf_units, hy, ← orderOf_units (y := x)]
      exact MulEquiv.orderOf_eq σ.toRingEquiv.toMulEquiv _
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (f.1 (orderOf x))
    have hP' : Ideal.Quotient.mk (Ideal.span {qPochhammer R (orderOf y)}) P = f.1 (orderOf y) :=
      hord ▸ hP
    simp only [ev, RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype]
    rw [← hP, ← hP', Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hy]
    exact aeval_algHom_apply σ _ _
  (RingHom.pi ev).codRestrict _ fun f σ x y hy => hequiv f σ x y hy

end Polynomial
