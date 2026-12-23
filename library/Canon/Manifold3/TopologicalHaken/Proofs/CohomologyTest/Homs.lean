/-
Homomorphisms to the integers and exactness of edge cocycles.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.NormalSurfaces.Cocycle.Exact
import Canon.Lemmas.NormalSurfaces.Cocycle.Section
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Exact cocycles and homomorphisms of the fundamental group

Exactness of the edge cocycles with values in a group kills the homomorphisms of the fundamental
group to it.  A finitely generated group without homomorphisms to the integers has none to
`ZMod p` for the large primes `p`.

## Main results

* `NormalSurfaces.Haken.addHom_eq_zero_of_forall_isExactCocycle`.
* `NormalSurfaces.Haken.exists_prime_forall_addHom_eq_zero`.
-/

open Set Topology MulOpposite

namespace NormalSurfaces.Haken

/-- A finitely generated group without homomorphisms to the integers has none to `ZMod p` for
some prime `p` above each bound. -/
theorem exists_prime_forall_addHom_eq_zero {G : Type*} [Group G] [Group.FG G]
    (h : ∀ ψ : Additive G →+ ℤ, ψ = 0) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ ∀ φ : Additive G →+ ZMod p, φ = 0 := by
  have : Group.FG (Abelianization G) :=
    Group.fg_of_surjective (f := Abelianization.of (G := G)) QuotientGroup.mk_surjective
  let ab : Additive G →+ Additive (Abelianization G) := Abelianization.of.toAdditive
  have habs : Function.Surjective ab := fun y => by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
    exact ⟨Additive.ofMul x, hx⟩
  obtain ⟨n, ι, _, q, hq, e, ⟨f⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (Additive (Abelianization G))
  rcases n with - | n
  · have : ∀ i, NeZero (q i ^ e i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
    have : Finite (DirectSum ι fun i => ZMod (q i ^ e i)) :=
      Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
    have : Finite (Additive (Abelianization G)) := Finite.of_equiv _ f.symm.toEquiv
    obtain ⟨p, hp, hpp⟩ :=
      (max (N + 1) (Nat.card (Additive (Abelianization G)) + 1)).exists_infinite_primes
    have := Fact.mk hpp
    refine ⟨p, by omega, hpp, fun φ => AddMonoidHom.ext fun x => ?_⟩
    let φ' : Additive (Abelianization G) →+ ZMod p :=
      MonoidHom.toAdditiveLeft (Abelianization.lift (MonoidHom.toAdditiveLeft.symm φ))
    have hx : φ x = φ' (ab x) :=
      congrArg Multiplicative.toAdd
        (Abelianization.lift_apply_of (MonoidHom.toAdditiveLeft.symm φ) (Additive.toMul x)).symm
    have hcard : ((Nat.card (Additive (Abelianization G)) : ℕ) : ZMod p) * φ x = 0 := by
      rw [hx, ← nsmul_eq_mul, ← map_nsmul, card_nsmul_eq_zero', map_zero]
    refine (mul_eq_zero.1 hcard).resolve_left fun h0 => ?_
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd Nat.card_pos h0
    omega
  · obtain ⟨x, hx⟩ := habs (f.symm (Finsupp.single 0 1, 0))
    have := DFunLike.congr_fun
      (h (((Finsupp.applyAddHom (0 : Fin (n + 1))).comp
        ((AddMonoidHom.fst _ _).comp f.toAddMonoidHom)).comp ab)) x
    simp [hx] at this

variable {τ : Type} {g : TetrahedralGluing τ}

/-- **Exact cocycles kill the homomorphisms to their group.** -/
theorem addHom_eq_zero_of_forall_isExactCocycle {A : Type} [AddCommGroup A]
    [PathConnectedSpace g.space] [LocallyPathConnectedSpace g.space]
    (hsl : SemilocallySimplyConnected g.space)
    (h : ∀ c : τ → Fin 4 → Fin 4 → A, IsEdgeCocycle g c → IsExactCocycle g c) (x : g.space)
    (ψ : Additive (FundamentalGroup g.space x) →+ A) : ψ = 0 := by
  let β : FundamentalGroup g.space x →* (Multiplicative A)ᵐᵒᵖ :=
    { toFun := fun γ => op (Multiplicative.ofAdd (ψ (Additive.ofMul γ)))
      map_one' := by rw [ofMul_one, map_zero]; rfl
      map_mul' := fun a b => by rw [ofMul_mul, map_add, ofAdd_add, mul_comm, op_mul] }
  obtain ⟨E, _, _, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq β hsl
  obtain ⟨s, hs⟩ := exists_section_of_forall_isExactCocycle hp h
  obtain ⟨b, hb⟩ := hp.apply_eq_iff_mem_orbit.1 (e.2.trans (hs x).symm)
  have hb' : b • s x = e.1 := hb
  refine AddMonoidHom.ext fun γ => Multiplicative.ofAdd.injective (op_injective ?_)
  show β (Additive.toMul γ) = 1
  rw [← he, hp.fundamentalGroupToMulOpposite_eq_one_iff]
  have hfix : ∀ q : Path.Homotopic.Quotient x x,
      hp.isCoveringMap.monodromy q (⟨s x, hs x⟩ : p ⁻¹' {x}) = ⟨s x, hs x⟩ := fun q => by
    induction q using Path.Homotopic.Quotient.ind with
    | mk δ =>
      refine hp.isCoveringMap.monodromy_eq_of_map_eq
        ((Path.Homotopic.Quotient.mk δ).map s) ?_
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hs (δ t)))
  have he' : e = ⟨b • s x, (hp.map_smul b).trans (hs x)⟩ := Subtype.ext hb'.symm
  refine Subtype.ext ?_
  rw [he', hp.monodromy_smul _ ⟨s x, hs x⟩, hfix]

/-- **Without homomorphisms to a finite group the cocycles in it are exact.** -/
theorem forall_isExactCocycle_of_addHom_eq_zero [Finite τ] {A : Type} [AddCommGroup A] [Finite A]
    [ConnectedSpace g.space] (hrev : g.HasNoReversedEdge)
    (h : ∀ (x : g.space) (ψ : Additive (FundamentalGroup g.space x) →+ A), ψ = 0)
    (c : τ → Fin 4 → Fin 4 → A) (hc : IsEdgeCocycle g c) : IsExactCocycle g c := by
  refine hc.isExactCocycle hrev fun x χ => MonoidHom.ext fun γ => ?_
  let ψ : Additive (FundamentalGroup g.space x) →+ A :=
    { toFun := fun a => (unop (χ (Additive.toMul a))).toAdd
      map_zero' := by rw [toMul_zero, map_one]; rfl
      map_add' := fun a b => by
        rw [toMul_add, map_mul, unop_mul, toAdd_mul, add_comm] }
  exact unop_injective (Multiplicative.toAdd.injective
    (DFunLike.congr_fun (h x ψ) (Additive.ofMul γ)))

end NormalSurfaces.Haken
