/-
Irreducible representations of the Chekhov–Fock algebra of a punctured surface at an odd root of
unity, in the weights of the punctures.
-/
import Canon.Lemmas.QuantumTeichmuller.PuncturedCentre
import Canon.Lemmas.Skein.ChekhovFock
import Canon.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining

/-!
# Representations of the Chekhov–Fock algebra of a punctured surface

The classification of the irreducible representations of a quantum torus at a root of unity is
brought to the Chekhov–Fock algebra of a triangulated punctured surface: the generators, the
monomials and the Weyl exponent replace the basis vectors, representations are given with
`Representation.IsIrreducible` and isomorphisms with `Representation.Equiv`.

## Main results

* `Skein.ChekhovFock.exists_punctureData`: the scalars of an irreducible representation and
  their equations.
* `Skein.ChekhovFock.nonempty_equiv_of_punctureData`: they determine the representation.
* `Skein.ChekhovFock.exists_irreducible_of_punctureData`: all scalars with the equations occur.
-/

namespace Skein

namespace ChekhovFock

open Surface PuncturedIdealTriangulation

universe u w

variable {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E] {q : ℂˣ} {N : ℕ}
  {side : F → Fin 3 → E}

/-- The edge form in its values on pairs of edges. -/
theorem edgeForm_eq_sum_single (side : F → Fin 3 → E) (a b : E → ℤ) :
    edgeForm side a b =
      ∑ i, ∑ j, edgeForm side (Pi.single i 1) (Pi.single j 1) * (a i * b j) := by
  conv_lhs => rw [← Finset.univ_sum_single a, ← Finset.univ_sum_single b]
  simp only [map_sum, AddMonoidHom.finsetSum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [edgeForm_single_single]
  ring

/-- The exponent of the Weyl ordering, `∑ l < l', k l * k l' * σ l l'`. -/
def weylExponent [LinearOrder E] [LocallyFiniteOrderTop E] (side : F → Fin 3 → E)
    (k : E → ℤ) : ℤ :=
  ∑ l, ∑ l' ∈ Finset.Ioi l,
    k l * k l' * edgeForm side (Pi.single l 1) (Pi.single l' 1)

/-- The exponent of the Weyl ordering vanishes on weights supported at one edge. -/
theorem weylExponent_single [LinearOrder E] [LocallyFiniteOrderTop E] (side : F → Fin 3 → E)
    (i : E) (c : ℤ) : weylExponent side (Pi.single i c) = 0 := by
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' hl' => ?_
  rw [Finset.mem_Ioi] at hl'
  rcases eq_or_ne l i with rfl | hl
  · simp [hl'.ne']
  · simp [hl]

/-- The exponent of the Weyl ordering refines the edge form modulo `2`. -/
theorem even_weylExponent [LinearOrder E] [LocallyFiniteOrderTop E] (side : F → Fin 3 → E)
    (a b : E → ℤ) :
    Even (weylExponent side (a + b) - weylExponent side a - weylExponent side b -
      edgeForm side a b) := by
  have h : ∀ k, weylExponent side k = ∑ i, ∑ j,
      if i < j then edgeForm side (Pi.single i 1) (Pi.single j 1) * (k i * k j) else 0 := by
    intro k
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
    exact Finset.sum_congr rfl fun l' _ => by ring
  rw [h, h, h]
  exact QuantumTorus.even_weylExponent_add _ (fun i j => edgeForm_antisymm side _ _)
    (edgeForm_eq_sum_single side) a b

omit [Fintype E] in
/-- The powers of a generator are the powers of its basis vector. -/
theorem coe_gen_pow (q : ℂˣ) (side : F → Fin 3 → E) (i : E) (n : ℕ) :
    (gen q side i : ChekhovFock ℂ q side) ^ n =
      QuantumTorus.e q (edgeForm side) (Pi.single i 1) ^ n :=
  rfl

omit [Fintype E] [DecidableEq E] in
/-- An irreducible representation has a non-zero space and only the trivial invariant
subspaces. -/
theorem nontrivial_and_invariant_of_isIrreducible {V : Type w} [AddCommGroup V] [Module ℂ V]
    {ρ : ChekhovFock ℂ q side →ₐ[ℂ] Module.End ℂ V}
    (h : Representation.IsIrreducible (ρ : ChekhovFock ℂ q side →* Module.End ℂ V)) :
    Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ x, ∀ v ∈ W, ρ x v ∈ W) → W = ⊥ ∨ W = ⊤ :=
  ((AlgHom.isIrreducible_iff ρ).1 h).imp id fun h' W hW =>
    h' W ((ρ.isInvariantSubmodule_iff W).2 fun a => hW a)

omit [Fintype E] [DecidableEq E] in
/-- A representation with non-zero space and only the trivial invariant subspaces is
irreducible. -/
theorem isIrreducible_of_invariant {V : Type w} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : ChekhovFock ℂ q side →ₐ[ℂ] Module.End ℂ V)
    (h : ∀ W : Submodule ℂ V, (∀ x, ∀ v ∈ W, ρ x v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Representation.IsIrreducible (ρ : ChekhovFock ℂ q side →* Module.End ℂ V) :=
  (AlgHom.isIrreducible_iff ρ).2
    ⟨inferInstance, fun W hW => h W fun x => (ρ.isInvariantSubmodule_iff W).1 hW x⟩

omit [Fintype E] [DecidableEq E] in
/-- Isomorphic representations have the same scalars. -/
theorem apply_eq_smul_one_of_equiv {V : Type u} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    {ρ : ChekhovFock ℂ q side →ₐ[ℂ] Module.End ℂ V}
    {τ : ChekhovFock ℂ q side →ₐ[ℂ] Module.End ℂ W}
    (e : Representation.Equiv (ρ : ChekhovFock ℂ q side →* Module.End ℂ V)
      (τ : ChekhovFock ℂ q side →* Module.End ℂ W))
    {z : ChekhovFock ℂ q side} {c : ℂ} (h : ρ z = c • 1) : τ z = c • 1 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
  have h1 : e.toLinearEquiv (ρ z y) = τ z (e.toLinearEquiv y) :=
    LinearMap.congr_fun (e.isIntertwining' z) y
  rw [← h1, h, LinearMap.smul_apply, Module.End.one_apply, map_smul, LinearMap.smul_apply,
    Module.End.one_apply]

/-- `q ^ (-(N ^ 2) * S)` is a sign when `(q ^ 2) ^ N = 1`. -/
theorem zpow_neg_sq_mul_mem_signs (hq : IsPrimitiveRoot (q ^ 2) N) (S : ℤ) :
    (q : ℂ) ^ (-((N : ℤ) ^ 2) * S) ∈ ({1, -1} : Set ℂ) := by
  have h : ((q : ℂ) ^ (-((N : ℤ) ^ 2) * S)) ^ 2 = 1 := by
    rw [← Units.val_zpow_eq_zpow_val, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
      show -((N : ℤ) ^ 2) * S * ((2 : ℕ) : ℤ) = ((2 * N : ℕ) : ℤ) * (-(N : ℤ) * S) by
        push_cast
        ring,
      zpow_mul, zpow_natCast, pow_mul, hq.pow_eq_one, one_zpow, Units.val_one]
  exact sq_eq_one_iff.1 h

section Punctured

variable {Sbar : Type*} [TopologicalSpace Sbar] {g m : ℕ} {v : Fin (m + 1) → Sbar}
  (T : PuncturedIdealTriangulation Sbar (Set.range v) F E) (hS : IsOfType Sbar g 0 0)
  (hv : Function.Injective v) {K : Fin (m + 1) → E → ℕ}
  (hK : ∀ (j : Fin (m + 1)) (f : F) (k : Fin 3), (K j (T.side f k) : ℤ) =
    (open Classical in
      (if T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner k)) = v j then 1 else 0) +
      if T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner (k + 1))) = v j
        then 1 else 0))
  (hq : IsPrimitiveRoot (q ^ 2) N) (hN : Odd N)

include hS hv hK hq hN

omit [Fintype E] in
/-- The `N`-th powers of the generators, the monomials of the punctures and the total monomial
are central. -/
theorem mem_center_of_punctures :
    (∀ i, (gen q T.side i : ChekhovFock ℂ q T.side) ^ N ∈
        Subalgebra.center ℂ (ChekhovFock ℂ q T.side)) ∧
      (∀ j, monomial q T.side (fun e => (K j e : ℤ)) ∈
        Subalgebra.center ℂ (ChekhovFock ℂ q T.side)) ∧
      monomial q T.side (fun _ => 1) ∈ Subalgebra.center ℂ (ChekhovFock ℂ q T.side) := by
  have hC := mem_centralExponents_iff T hS hv (K := fun j e => (K j e : ℤ)) hK hq hN
  obtain ⟨hsingle, hv'⟩ := QuantumTorus.single_mem_and_mem_of_mem_iff hC
  refine ⟨fun i => ?_, fun j => ?_, ?_⟩
  · rw [coe_gen_pow, ← QuantumTorus.e_nsmul_eq_pow _ (edgeForm_self _ _), ← Pi.single_smul,
      nsmul_one]
    exact (QuantumTorus.e_mem_center_iff _).2 (hsingle i)
  · rw [monomial_eq_e]
    refine (QuantumTorus.e_mem_center_iff _).2 ((mem_centralExponents_iff_dvd hq _).2 fun b => ?_)
    rw [T.edgeForm_ends_eq_zero (k := fun j e => (K j e : ℤ)) hK hS hv j b]
    exact dvd_zero _
  · rw [monomial_eq_e]
    exact (QuantumTorus.e_mem_center_iff _).2 (hv' none)

omit [DecidableEq E] in
/-- The dimension of an irreducible representation. -/
theorem finrank_eq_of_punctures (hgp : 2 < 2 * g + (m + 1)) {V : Type w} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible (ρ : ChekhovFock ℂ q T.side →* Module.End ℂ V)) :
    Module.finrank ℂ V = N ^ (3 * g + (m + 1) - 3) := by
  obtain ⟨hnt, hirr⟩ := nontrivial_and_invariant_of_isIrreducible hρ
  have hidx := index_centralExponents T hS hv (K := fun j e => (K j e : ℤ)) hK hq hN hgp
  have : (QuantumTorus.centralExponents q (edgeForm T.side)).FiniteIndex :=
    ⟨by rw [hidx]; exact pow_ne_zero _ (pow_ne_zero _ hN.pos.ne')⟩
  exact QuantumTorus.finrank_eq_of_index_eq_sq ρ hirr hidx

variable [LinearOrder E] [LocallyFiniteOrderTop E]

/-- **The scalars of an irreducible representation**, with their equations. -/
theorem exists_punctureData {V : Type w} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible (ρ : ChekhovFock ℂ q T.side →* Module.End ℂ V)) :
    ∃ (x : E → ℂˣ) (c : Fin m → ℂˣ) (h : ℂˣ),
      ((∀ i, ρ ((gen q T.side i : ChekhovFock ℂ q T.side) ^ N) = (x i : ℂ) • 1) ∧
        (∀ j : Fin m,
          ρ (monomial q T.side fun e => (K j.castSucc e : ℤ)) = (c j : ℂ) • 1) ∧
        ρ (monomial q T.side fun _ => 1) = (h : ℂ) • 1) ∧
      (∀ j : Fin m, (c j : ℂ) ^ N =
        (q : ℂ) ^ (-((N : ℤ) ^ 2) * weylExponent T.side fun e => (K j.castSucc e : ℤ)) *
          ∏ l, (x l : ℂ) ^ K j.castSucc l) ∧
      (h : ℂ) ^ N = (q : ℂ) ^ (-((N : ℤ) ^ 2) * weylExponent T.side fun _ => 1) *
        ∏ l, (x l : ℂ) := by
  obtain ⟨hnt, hirr⟩ := nontrivial_and_invariant_of_isIrreducible hρ
  obtain ⟨x, y, hx, hy, heq⟩ := QuantumTorus.exists_centralData hq hN
    (fun a b => edgeForm_antisymm T.side b a)
    (mem_centralExponents_iff T hS hv (K := fun j e => (K j e : ℤ)) hK hq hN)
    (weylExponent T.side) (even_weylExponent T.side) (fun i => weylExponent_single T.side i _)
    ρ hirr
  refine ⟨x, fun j => y (some j), y none, ⟨fun i => hx i, fun j => ?_, ?_⟩, fun j => ?_, ?_⟩
  · rw [monomial_eq_e]
    exact hy (some j)
  · rw [monomial_eq_e]
    exact hy none
  · simpa [centreWeight, neg_mul] using congrArg Units.val (heq (some j))
  · simpa [centreWeight, neg_mul] using congrArg Units.val (heq none)

omit [LinearOrder E] [LocallyFiniteOrderTop E] in
/-- **The scalars determine the representation.** -/
theorem nonempty_equiv_of_punctureData (hgp : 2 < 2 * g + (m + 1)) {V : Type u} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ V)
    (τ : ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ W)
    (hρ : Representation.IsIrreducible (ρ : ChekhovFock ℂ q T.side →* Module.End ℂ V))
    (hτ : Representation.IsIrreducible (τ : ChekhovFock ℂ q T.side →* Module.End ℂ W))
    (x : E → ℂ) (c : Fin m → ℂ) (h : ℂ)
    (hx₁ : ∀ i, ρ ((gen q T.side i : ChekhovFock ℂ q T.side) ^ N) = x i • 1)
    (hc₁ : ∀ j : Fin m, ρ (monomial q T.side fun e => (K j.castSucc e : ℤ)) = c j • 1)
    (hh₁ : ρ (monomial q T.side fun _ => 1) = h • 1)
    (hx₂ : ∀ i, τ ((gen q T.side i : ChekhovFock ℂ q T.side) ^ N) = x i • 1)
    (hc₂ : ∀ j : Fin m, τ (monomial q T.side fun e => (K j.castSucc e : ℤ)) = c j • 1)
    (hh₂ : τ (monomial q T.side fun _ => 1) = h • 1) :
    Nonempty (Representation.Equiv (ρ : ChekhovFock ℂ q T.side →* Module.End ℂ V)
      (τ : ChekhovFock ℂ q T.side →* Module.End ℂ W)) := by
  obtain ⟨hnt₁, hirr₁⟩ := nontrivial_and_invariant_of_isIrreducible hρ
  obtain ⟨hnt₂, hirr₂⟩ := nontrivial_and_invariant_of_isIrreducible hτ
  have hidx := index_centralExponents T hS hv (K := fun j e => (K j e : ℤ)) hK hq hN hgp
  have : (QuantumTorus.centralExponents q (edgeForm T.side)).FiniteIndex :=
    ⟨by rw [hidx]; exact pow_ne_zero _ (pow_ne_zero _ hN.pos.ne')⟩
  simp only [monomial_eq_e] at hc₁ hh₁ hc₂ hh₂
  obtain ⟨L, hL⟩ := QuantumTorus.exists_linearEquiv_of_centralData
    (fun a b => edgeForm_antisymm T.side b a)
    (mem_centralExponents_iff T hS hv (K := fun j e => (K j e : ℤ)) hK hq hN)
    ρ hirr₁ τ hirr₂ x (fun o => o.elim h c)
    hx₁ (fun o => by cases o <;> [exact hh₁; exact hc₁ _])
    hx₂ (fun o => by cases o <;> [exact hh₂; exact hc₂ _])
  exact ⟨Representation.Equiv.mk L fun z => LinearMap.ext fun u => hL z u⟩

/-- **All scalars with the equations occur.** -/
theorem exists_irreducible_of_punctureData (hgp : 2 < 2 * g + (m + 1))
    (x : E → ℂˣ) (c : Fin m → ℂˣ) (h : ℂˣ)
    (hc : ∀ j : Fin m, (c j : ℂ) ^ N =
      (q : ℂ) ^ (-((N : ℤ) ^ 2) * weylExponent T.side fun e => (K j.castSucc e : ℤ)) *
        ∏ l, (x l : ℂ) ^ K j.castSucc l)
    (hh : (h : ℂ) ^ N = (q : ℂ) ^ (-((N : ℤ) ^ 2) * weylExponent T.side fun _ => 1) *
      ∏ l, (x l : ℂ)) :
    ∃ (n : ℕ) (ρ : ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ (Fin n → ℂ)),
      Representation.IsIrreducible (ρ : ChekhovFock ℂ q T.side →* Module.End ℂ (Fin n → ℂ)) ∧
        (∀ i, ρ ((gen q T.side i : ChekhovFock ℂ q T.side) ^ N) = (x i : ℂ) • 1) ∧
        (∀ j : Fin m,
          ρ (monomial q T.side fun e => (K j.castSucc e : ℤ)) = (c j : ℂ) • 1) ∧
        ρ (monomial q T.side fun _ => 1) = (h : ℂ) • 1 := by
  have hidx := index_centralExponents T hS hv (K := fun j e => (K j e : ℤ)) hK hq hN hgp
  have : (QuantumTorus.centralExponents q (edgeForm T.side)).FiniteIndex :=
    ⟨by rw [hidx]; exact pow_ne_zero _ (pow_ne_zero _ hN.pos.ne')⟩
  obtain ⟨n, ρ, hn, hirr, hx, hy⟩ := QuantumTorus.exists_irreducible_of_centralData hq hN
    (fun a b => edgeForm_antisymm T.side b a)
    (mem_centralExponents_iff T hS hv (K := fun j e => (K j e : ℤ)) hK hq hN)
    (dvd_of_forall_dvd_centreWeight T hS hv (K := fun j e => (K j e : ℤ)) hK hN)
    (weylExponent T.side) (even_weylExponent T.side) (fun i => weylExponent_single T.side i _)
    x (fun o => o.elim h c) (fun o => by
      apply Units.ext
      cases o with
      | none => simpa [centreWeight, neg_mul] using hh
      | some j => simpa [centreWeight, neg_mul] using hc j)
  refine ⟨n, ρ, isIrreducible_of_invariant ρ hirr, hx, fun j => ?_, ?_⟩
  · rw [monomial_eq_e]
    exact hy (some j)
  · rw [monomial_eq_e]
    exact hy none

end Punctured

end ChekhovFock

end Skein
