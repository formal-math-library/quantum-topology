import Canon.Lemmas.TQFT.Reconstruction.CountableZero
import Canon.Lemmas.TQFT.Reconstruction.MatchingTensor
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Tensors realising an invariant of closed diagrams

Let the states `v : V` have finitely many coloured legs and let `val` give a number to every
closed diagram, a family of states with a matching of all their legs. If these numbers respect
the linear relations between the tensors of the matchings in `⊗ ℂ ^ n`, then there are tensors
for the states which satisfy every relation that `val` cannot detect. The states themselves need
not be countable, as long as countably many of them span all states up to combinations that `val`
cannot detect.

The tensors are a zero of the ideal of these relations. It is proper, as the functional that
sends a monomial to a coordinate of the element of the matching span with the given pairings
kills it and sends `1` to `1`.

## Main results

* `TensorReconstruction.IsInvariant.exists_tensor`: the tensors.
-/

noncomputable section

open scoped Classical

namespace TensorReconstruction

universe w

variable {V : Type w} {G : Type} (a : V → ℕ) (c : (v : V) → Fin (a v) → G) (n : G → ℕ)

/-- The legs of a family of states. -/
abbrev Legs {ι : Type} (f : ι → V) : Type := (i : ι) × Fin (a (f i))

/-- The colours of the legs. -/
def legColour {ι : Type} (f : ι → V) : Legs a f → G := fun e => c (f e.1) e.2

variable {a c n}

/-- The legs of the first of two families. -/
def inLeft {ι ι' : Type} {f : ι → V} {g : ι' → V} (e : Legs a f) : Legs a (Sum.elim f g) :=
  ⟨Sum.inl e.1, e.2⟩

/-- The legs of the second of two families. -/
def inRight {ι ι' : Type} {f : ι → V} {g : ι' → V} (e : Legs a g) : Legs a (Sum.elim f g) :=
  ⟨Sum.inr e.1, e.2⟩

/-- Two matchings side by side. -/
def sumLegs {ι ι' : Type} {f : ι → V} {g : ι' → V} (π : Legs a f → Legs a f)
    (ρ : Legs a g → Legs a g) : Legs a (Sum.elim f g) → Legs a (Sum.elim f g)
  | ⟨Sum.inl i, x⟩ => inLeft (π ⟨i, x⟩)
  | ⟨Sum.inr i, x⟩ => inRight (ρ ⟨i, x⟩)

/-- The legs of a renumbered family. -/
def legsCongr {ι ι' : Type} (σ : ι ≃ ι') (f : ι' → V) : Legs a (f ∘ σ) ≃ Legs a f :=
  Equiv.sigmaCongrLeft (β := fun i => Fin (a (f i))) σ

variable (a c n) in
/-- The unknowns: the coordinates of the tensors of the states. -/
abbrev Var : Type w := (v : V) × ((k : Fin (a v)) → Fin (n (c v k)))

/-- The number of the factors of a monomial. -/
abbrev factorCount (d : Var a c n →₀ ℕ) : ℕ := Fintype.card ((x : d.support) × Fin (d x))

/-- The factors of a monomial, repeated by their exponents. -/
def factor (d : Var a c n →₀ ℕ) : Fin (factorCount d) → Var a c n :=
  fun i => ((Fintype.equivFin ((x : d.support) × Fin (d x))).symm i).1.1

variable (a c n) in
/-- An invariant of closed diagrams that respects the relations of the tensors of matchings. -/
structure IsInvariant (val : ∀ (ι : Type) (f : ι → V), (Legs a f → Legs a f) → ℂ) : Prop where
  congr : ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (σ : ι ≃ ι') (f : ι' → V)
    (π : Legs a f → Legs a f), IsMatching (legColour a c f) π →
    val ι (f ∘ σ) ((legsCongr σ f).symm ∘ π ∘ legsCongr σ f) = val ι' f π
  empty : ∀ (ι : Type) [IsEmpty ι] (f : ι → V) (π : Legs a f → Legs a f), val ι f π = 1
  respects : ∀ (ι : Type) [Fintype ι] (f : ι → V) (s : Finset (Legs a f → Legs a f))
    (α : (Legs a f → Legs a f) → ℂ), (∀ π ∈ s, IsMatching (legColour a c f) π) →
    ∑ π ∈ s, α π • matchTensor n (legColour a c f) π = 0 → ∑ π ∈ s, α π * val ι f π = 0

variable {val : ∀ (ι : Type) (f : ι → V), (Legs a f → Legs a f) → ℂ}

namespace IsInvariant

variable (hv : IsInvariant a c n val) {ι ι' : Type} [Fintype ι] [Fintype ι']

include hv

/-- An element of the matching span has the values of the invariant as its pairings with the
matchings. -/
theorem exists_value (f : ι → V) : ∃ u ∈ matchSpan n (legColour a c f),
    ∀ π, IsMatching (legColour a c f) π →
      pairing n (legColour a c f) (matchTensor n (legColour a c f) π) u = val ι f π := by
  obtain ⟨u, hu, h⟩ := exists_mem_matchSpan_pairing_eq (n := n) (c := legColour a c f)
    (fun π => val ι f π.1) fun α hα => by
      let e : {π // IsMatching (legColour a c f) π} ↪ (Legs a f → Legs a f) :=
        Function.Embedding.subtype _
      let β : (Legs a f → Legs a f) → ℂ := fun π =>
        if h : IsMatching (legColour a c f) π then α ⟨π, h⟩ else 0
      have h := hv.respects ι f (Finset.univ.map e) β (fun π hπ => by
        obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hπ
        exact q.2) (by
        rw [Finset.sum_map]
        exact (Finset.sum_congr rfl fun q _ => by simp [e, β, q.2]).trans hα)
      rw [Finset.sum_map] at h
      refine (Finset.sum_congr rfl fun q _ => ?_).trans h
      simp [e, β, q.2]
  exact ⟨u, hu, fun π hπ => h ⟨π, hπ⟩⟩

/-- The element of the matching span whose pairings are the values. -/
def value (f : ι → V) : Index n (legColour a c f) → ℂ := (hv.exists_value f).choose

/-- The element of a family of states lies in the matching span. -/
theorem value_mem (f : ι → V) : hv.value f ∈ matchSpan n (legColour a c f) :=
  (hv.exists_value f).choose_spec.1

/-- The pairing of the element of a family with a matching is the value of that closed diagram. -/
theorem pairing_value (f : ι → V) {π : Legs a f → Legs a f}
    (hπ : IsMatching (legColour a c f) π) :
    pairing n (legColour a c f) (matchTensor n (legColour a c f) π) (hv.value f) = val ι f π :=
  (hv.exists_value f).choose_spec.2 π hπ

/-- The values do not depend on the numbering of the states. -/
theorem value_congr (σ : ι ≃ ι') (f : ι' → V) (J : Index n (legColour a c f)) :
    hv.value (f ∘ σ) (fun e => J (legsCongr σ f e)) = hv.value f J := by
  let τ : Legs a (f ∘ σ) ≃ Legs a f := legsCongr σ f
  have hτ : ∀ e, legColour a c f (τ e) = legColour a c (f ∘ σ) e := fun _ => rfl
  have heq : contract n (legColour a c f) (legColour a c (f ∘ σ)) τ id (hv.value f) =
      hv.value (f ∘ σ) := by
    refine eq_of_mem_matchSpan (contract_mem_matchSpan τ.injective hτ (fun _ => rfl)
      (fun _ => rfl) (fun l => by simp [τ.surjective.range_eq]) (hv.value_mem f)) (hv.value_mem _)
      fun ρ hρ => ?_
    have hπ : IsMatching (legColour a c f) (τ ∘ ρ ∘ τ.symm) := by
      refine ⟨fun l => by simp [hρ.involutive (τ.symm l)],
        fun l h => hρ.apply_ne _ ((τ.eq_symm_apply).2 h), fun l => ?_⟩
      rw [Function.comp_apply, Function.comp_apply, hτ, hρ.colour, ← hτ, τ.apply_symm_apply]
    rw [pairing_matchTensor_contract hτ (π := τ ∘ ρ ∘ τ.symm)
        (fun i => by simp) (fun l hl => absurd ⟨_, τ.apply_symm_apply l⟩ hl) (fun _ => rfl),
      hv.pairing_value f hπ, hv.pairing_value _ hρ, ← hv.congr ι ι' σ f _ hπ]
    congr 1
    funext e
    simp [τ]
  rw [← heq]
  simp only [contract, LinearMap.coe_mk, AddHom.coe_mk]
  refine (Finset.sum_eq_single J (fun J' _ hne => if_neg fun h => hne (funext fun l => by
    obtain ⟨e, rfl⟩ := τ.surjective l
    exact Fin.ext (h.2 e))) (fun h => absurd (Finset.mem_univ J) h)).trans
    (if_pos ⟨fun _ => rfl, fun _ => rfl⟩)

/-- The element of the empty family of states is the constant `1`. -/
theorem value_of_isEmpty [IsEmpty ι] (f : ι → V) (J : Index n (legColour a c f)) :
    hv.value f J = 1 := by
  have hid : IsMatching (legColour a c f) id :=
    ⟨fun _ => rfl, fun l => isEmptyElim l, fun _ => rfl⟩
  have h := hv.pairing_value f hid
  rw [hv.empty, pairing_apply, Fintype.sum_eq_single J fun J' h => absurd (Subsingleton.elim _ _) h,
    matchTensor] at h
  simpa using h

/-- The value at a product of unknowns. -/
def lam (m : ι → Var a c n) : ℂ :=
  hv.value (fun i => (m i).1) (fun e => (m e.1).2 e.2)

/-- The value at a product of unknowns does not depend on the order of the factors. -/
theorem lam_congr (σ : ι ≃ ι') (m : ι' → Var a c n) : hv.lam (m ∘ σ) = hv.lam m :=
  hv.value_congr σ (fun i => (m i).1) (fun e => (m e.1).2 e.2)

/-- The functional on the polynomials in the unknowns. -/
def functional : MvPolynomial (Var a c n) ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    hv.lam (factor d)

/-- The functional sends a monomial to the value at its factors. -/
theorem functional_monomial (d : Var a c n →₀ ℕ) :
    hv.functional (MvPolynomial.monomial d 1) =
      hv.lam (factor d) := by
  rw [← congrFun (MvPolynomial.coe_basisMonomials (Var a c n) ℂ) d, functional,
    Module.Basis.constr_basis]

/-- The functional sends a product of unknowns to the value at that product. -/
theorem functional_prod_X (m : ι → Var a c n) :
    hv.functional (∏ i, MvPolynomial.X (m i)) = hv.lam m := by
  set d : Var a c n →₀ ℕ := ∑ i, Finsupp.single (m i) 1 with hd
  have hcard : ∀ x, Fintype.card {i // m i = x} = d x := fun x => by
    rw [hd, Finsupp.finsetSum_apply, Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]
  have hmem : ∀ i, m i ∈ d.support := fun i =>
    Finsupp.mem_support_iff.2 ((hcard (m i)).symm.trans_ne
      (haveI : Nonempty {j // m j = m i} := ⟨⟨i, rfl⟩⟩; Fintype.card_ne_zero))
  let g : ι → d.support := fun i => ⟨m i, hmem i⟩
  let e : ι ≃ (x : d.support) × Fin (d x) := (Equiv.sigmaFiberEquiv g).symm.trans
    (Equiv.sigmaCongrRight fun x => Fintype.equivFinOfCardEq (by
      rw [← hcard]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => Subtype.ext_iff)))
  have hprod : ∏ i, MvPolynomial.X (m i) = MvPolynomial.monomial d (1 : ℂ) := by
    rw [hd, MvPolynomial.monomial_sum_one]
    rfl
  rw [hprod, hv.functional_monomial, ← hv.lam_congr (e.trans (Fintype.equivFin _))]
  congr 1
  funext i
  simp [factor, e, g]

/-- The functional sends `1` to `1`. -/
theorem functional_one : hv.functional 1 = 1 := by
  have h := hv.functional_prod_X (ι := Empty) (fun i => i.elim)
  rw [Fintype.prod_empty] at h
  rw [h]
  exact hv.value_of_isEmpty _ _

end IsInvariant

variable (a c) in
/-- A diagram: states, disjoint pairs of their legs, and the legs `o k` that stay open. -/
structure Diagram {K : Type} (κ : K → G) where
  /-- The indices of the states. -/
  ι : Type
  /-- There are finitely many states. -/
  fintype : Fintype ι
  /-- The states. -/
  state : ι → V
  /-- The open legs. -/
  open' : K → Legs a state
  /-- The pairs, fixing the open legs. -/
  pair : Legs a state → Legs a state
  open'_injective : Function.Injective open'
  pair_involutive : Function.Involutive pair
  pair_colour : ∀ l, legColour a c state (pair l) = legColour a c state l
  pair_eq_iff : ∀ l, pair l = l ↔ l ∈ Set.range open'
  colour_open' : ∀ k, legColour a c state (open' k) = κ k

/-- The index type of a diagram is finite. -/
instance {K : Type} {κ : K → G} (D : Diagram a c κ) : Fintype D.ι :=
  D.fintype

namespace Diagram

variable {K : Type} {κ : K → G} (D : Diagram a c κ) {ι' : Type} {g : ι' → V}

/-- The legs of the diagram and of further states that are not paired by the diagram. -/
def openSum : K ⊕ Legs a g → Legs a (Sum.elim D.state g) :=
  Sum.elim (inLeft ∘ D.open') inRight

/-- The pairs of the diagram among the legs of the diagram and of further states. -/
def pairSum : Legs a (Sum.elim D.state g) → Legs a (Sum.elim D.state g) := sumLegs D.pair id

/-- The closure of the diagram by further states and a matching of the open legs. -/
def close (ρ : K ⊕ Legs a g → K ⊕ Legs a g) :
    Legs a (Sum.elim D.state g) → Legs a (Sum.elim D.state g) :=
  Function.extend D.openSum (D.openSum ∘ ρ) D.pairSum

/-- The open legs of a diagram and further states are listed without repetition. -/
theorem openSum_injective : Function.Injective (D.openSum (g := g)) := by
  rintro (k | ⟨i, x⟩) (k' | ⟨i', x'⟩) h <;>
    simp only [openSum, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, inLeft, inRight] at h
  · injection h with h1 h2
    exact congrArg Sum.inl (D.open'_injective (Sigma.ext (Sum.inl.inj h1) h2))
  · injection h with h1 h2
    exact absurd h1 (by simp)
  · injection h with h1 h2
    exact absurd h1 (by simp)
  · injection h with h1 h2
    exact congrArg Sum.inr (Sigma.ext (Sum.inr.inj h1) h2)

/-- The pairs of a diagram with further states form an involution. -/
theorem pairSum_involutive : Function.Involutive (D.pairSum (g := g))
  | ⟨Sum.inl i, x⟩ => congrArg inLeft (D.pair_involutive ⟨i, x⟩)
  | ⟨Sum.inr _, _⟩ => rfl

/-- The pairs of a diagram with further states join legs of equal colour. -/
theorem pairSum_colour : ∀ l,
    legColour a c (Sum.elim D.state g) (D.pairSum l) = legColour a c (Sum.elim D.state g) l
  | ⟨Sum.inl i, x⟩ => D.pair_colour ⟨i, x⟩
  | ⟨Sum.inr _, _⟩ => rfl

/-- The legs left unpaired by the diagram are exactly the open legs. -/
theorem pairSum_eq_iff : ∀ l, D.pairSum (g := g) l = l ↔ l ∈ Set.range (D.openSum (g := g)) := by
  rintro ⟨i | i, x⟩
  · constructor
    · intro h
      have h' : D.pair ⟨i, x⟩ = ⟨i, x⟩ := by
        injection h with h1 h2
        exact Sigma.ext (Sum.inl.inj h1) h2
      obtain ⟨k, hk⟩ := (D.pair_eq_iff _).1 h'
      exact ⟨Sum.inl k, congrArg inLeft hk⟩
    · rintro ⟨k | e, hk⟩
      · have hk' : D.open' k = ⟨i, x⟩ := by
          injection hk with h1 h2
          exact Sigma.ext (Sum.inl.inj h1) h2
        exact congrArg inLeft ((D.pair_eq_iff _).2 ⟨k, hk'⟩)
      · injection hk with h1 h2
        exact absurd h1 (by simp)
  · exact iff_of_true rfl ⟨Sum.inr ⟨i, x⟩, rfl⟩

/-- An open leg has the colour prescribed for it. -/
theorem colour_openSum : ∀ k,
    legColour a c (Sum.elim D.state g) (D.openSum k) = Sum.elim κ (legColour a c g) k
  | Sum.inl k => D.colour_open' k
  | Sum.inr _ => rfl

/-- On open legs the closure follows the given matching. -/
theorem close_openSum (ρ : K ⊕ Legs a g → K ⊕ Legs a g) (k : K ⊕ Legs a g) :
    D.close ρ (D.openSum k) = D.openSum (ρ k) :=
  D.openSum_injective.extend_apply _ _ k

/-- Away from the open legs the closure follows the pairs of the diagram. -/
theorem close_of_notMem (ρ : K ⊕ Legs a g → K ⊕ Legs a g) {l : Legs a (Sum.elim D.state g)}
    (hl : l ∉ Set.range (D.openSum (g := g))) : D.close ρ l = D.pairSum l :=
  Function.extend_apply' _ _ _ hl

/-- The closure of a diagram by a matching of its open legs is a matching of all legs. -/
theorem isMatching_close {ρ : K ⊕ Legs a g → K ⊕ Legs a g}
    (hρ : IsMatching (Sum.elim κ (legColour a c g)) ρ) :
    IsMatching (legColour a c (Sum.elim D.state g)) (D.close ρ) := by
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩ <;>
    by_cases hl : l ∈ Set.range (D.openSum (g := g))
  · obtain ⟨k, rfl⟩ := hl
    rw [close_openSum, close_openSum, hρ.involutive]
  · rw [D.close_of_notMem ρ hl, D.close_of_notMem ρ fun h => hl ?_, D.pairSum_involutive]
    rw [← D.pairSum_involutive l, (D.pairSum_eq_iff _).2 h]
    exact h
  · obtain ⟨k, rfl⟩ := hl
    rw [close_openSum]
    exact fun h => hρ.apply_ne k (D.openSum_injective h)
  · rw [D.close_of_notMem ρ hl]
    exact fun h => hl ((D.pairSum_eq_iff l).1 h)
  · obtain ⟨k, rfl⟩ := hl
    rw [close_openSum, colour_openSum, colour_openSum, hρ.colour]
  · rw [D.close_of_notMem ρ hl, pairSum_colour]

/-- The tensor of the diagram in tensors `x` of the states. -/
def tensor (x : Var a c n → ℂ) : Index n κ → ℂ :=
  contract n (legColour a c D.state) κ D.open' D.pair
    fun J => ∏ i, x ⟨D.state i, fun k => J ⟨i, k⟩⟩

/-- The tensor of the diagram as a polynomial in the unknowns. -/
def polynomial (I : Index n κ) : MvPolynomial (Var a c n) ℂ :=
  ∑ J : Index n (legColour a c D.state),
    if (∀ l, (J (D.pair l)).val = (J l).val) ∧ (∀ k, (J (D.open' k)).val = (I k).val) then
      ∏ i, MvPolynomial.X (⟨D.state i, fun k => J ⟨i, k⟩⟩ : Var a c n)
    else 0

/-- The polynomial of a diagram evaluates to its tensor. -/
theorem eval_polynomial (x : Var a c n → ℂ) (I : Index n κ) :
    MvPolynomial.eval x (D.polynomial I) = D.tensor x I := by
  rw [polynomial, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  split_ifs <;> simp [map_prod]

end Diagram

variable (val) in
/-- A combination of diagrams that `val` does not detect. -/
def IsNegligible {K : Type} {κ : K → G} {t : ℕ} (D : Fin t → Diagram a c κ) (β : Fin t → ℂ) :
    Prop :=
  ∀ (ι' : Type) [Fintype ι'] (g : ι' → V) (ρ : K ⊕ Legs a g → K ⊕ Legs a g),
    IsMatching (Sum.elim κ (legColour a c g)) ρ →
      ∑ j, β j * val ((D j).ι ⊕ ι') (Sum.elim (D j).state g) ((D j).close ρ) = 0

namespace Diagram

variable {K : Type} {κ : K → G}

/-- The diagram of one state with all legs open. -/
def single (v : V) (σ : K ≃ Fin (a v)) (h : ∀ k, c v (σ k) = κ k) : Diagram a c κ where
  ι := Unit
  fintype := inferInstance
  state _ := v
  open' k := ⟨(), σ k⟩
  pair := id
  open'_injective _ _ e := σ.injective (eq_of_heq (Sigma.mk.inj e).2)
  pair_involutive _ := rfl
  pair_colour _ := rfl
  pair_eq_iff l := iff_of_true rfl ⟨σ.symm l.2, Sigma.ext rfl (by simp)⟩
  colour_open' := h

/-- The polynomial of the diagram of one state is that state's unknown. -/
theorem polynomial_single (v : V) (σ : K ≃ Fin (a v)) (h : ∀ k, c v (σ k) = κ k) (I : Index n κ)
    {k : (l : Fin (a v)) → Fin (n (c v l))} (hk : ∀ l, (k (σ l)).val = (I l).val) :
    (single v σ h).polynomial (n := n) I = MvPolynomial.X ⟨v, k⟩ := by
  rw [polynomial]
  let J₀ : Index n (legColour a c (single v σ h).state) := fun l => k l.2
  refine (Fintype.sum_eq_single (f := _) J₀ fun J hJ => if_neg fun hc => hJ ?_).trans ?_
  · funext ⟨u, l⟩
    obtain ⟨e, rfl⟩ := σ.surjective l
    exact Fin.ext ((hc.2 e).trans (hk e).symm)
  · rw [if_pos ⟨fun _ => rfl, fun e => hk e⟩]
    show (∏ _i : Unit, MvPolynomial.X (⟨v, k⟩ : Var a c n)) = _
    simp

/-- The tensor of the diagram of one state is that state's tensor. -/
theorem tensor_single (v : V) (σ : K ≃ Fin (a v)) (h : ∀ k, c v (σ k) = κ k) (x : Var a c n → ℂ)
    (I : Index n κ) {k : (l : Fin (a v)) → Fin (n (c v l))}
    (hk : ∀ l, (k (σ l)).val = (I l).val) : (single v σ h).tensor x I = x ⟨v, k⟩ := by
  rw [← eval_polynomial, polynomial_single v σ h I hk, MvPolynomial.eval_X]

end Diagram

/-- A monomial as a product of unknowns, repeated by their exponents. -/
theorem monomial_eq_prod_X (d : Var a c n →₀ ℕ) :
    MvPolynomial.monomial d (1 : ℂ) = ∏ i, MvPolynomial.X (factor d i) := by
  simp only [factor]
  rw [(Fintype.equivFin ((x : d.support) × Fin (d x))).symm.prod_comp
      (fun s => (MvPolynomial.X (s.1.1 : Var a c n) : MvPolynomial (Var a c n) ℂ)),
    Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  exact (Finset.prod_coe_sort d.support fun x => MvPolynomial.X x ^ d x).symm

namespace IsInvariant

variable (hv : IsInvariant a c n val)

include hv

/-- The functional kills an undetected combination times any product of unknowns. -/
theorem functional_mul_prod_X {K : Type} [Fintype K] {κ : K → G} {t : ℕ}
    {D : Fin t → Diagram a c κ} {β : Fin t → ℂ} (h : IsNegligible val D β) (I : Index n κ)
    {ι' : Type} [Fintype ι'] (m₀ : ι' → Var a c n) :
    hv.functional ((∑ j, β j • (D j).polynomial I) * ∏ i, MvPolynomial.X (m₀ i)) = 0 := by
  set g : ι' → V := fun i => (m₀ i).1 with hg
  let κ' : K ⊕ Legs a g → G := Sum.elim κ (legColour a c g)
  let I' : Index n κ'
    | Sum.inl k => I k
    | Sum.inr e => (m₀ e.1).2 e.2
  let y : Index n κ' → ℂ := ∑ j, β j • contract n (legColour a c (Sum.elim (D j).state g)) κ'
    (D j).openSum (D j).pairSum (hv.value (Sum.elim (D j).state g))
  have hy : y = 0 := by
    refine eq_zero_of_mem_matchSpan (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (contract_mem_matchSpan (D j).openSum_injective (D j).colour_openSum
        (D j).pairSum_involutive (D j).pairSum_colour (D j).pairSum_eq_iff (hv.value_mem _)))
      fun ρ hρ => ?_
    rw [map_sum]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (h ι' g ρ hρ)
    rw [map_smul, smul_eq_mul, pairing_matchTensor_contract (D j).colour_openSum
      ((D j).close_openSum ρ) (fun l hl => (D j).close_of_notMem ρ hl)
      (fun k => ((D j).pairSum_eq_iff _).2 ⟨k, rfl⟩)]
    refine congrArg (β j * ·) ?_
    convert hv.pairing_value (Sum.elim (D j).state g) ((D j).isMatching_close hρ)
  rw [Finset.sum_mul, map_sum]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans ((Finset.sum_apply I' _ _).symm.trans
    (congrFun hy I'))
  rw [smul_mul_assoc, map_smul, Pi.smul_apply]
  congr 1
  rw [Diagram.polynomial, Finset.sum_mul, map_sum]
  let glue :
      Index n (legColour a c (D j).state) → Index n (legColour a c (Sum.elim (D j).state g)) :=
    fun J e => match e with
      | ⟨Sum.inl i, x⟩ => J ⟨i, x⟩
      | ⟨Sum.inr i, x⟩ => (m₀ i).2 x
  refine Fintype.sum_of_injective glue
    (fun J J' hJ => funext fun l => congrFun hJ ⟨Sum.inl l.1, l.2⟩) _ _ (fun J' hJ' => ?_)
    fun J => ?_
  · refine if_neg fun hc => hJ' ⟨fun l => J' ⟨Sum.inl l.1, l.2⟩, funext fun l => Fin.ext ?_⟩
    obtain ⟨i | i, x⟩ := l
    · rfl
    · exact (hc.2 (Sum.inr ⟨i, x⟩)).symm
  have hiff : ((∀ l, (J ((D j).pair l)).val = (J l).val) ∧
      (∀ k, (J ((D j).open' k)).val = (I k).val)) ↔
      ((∀ l, (glue J ((D j).pairSum l)).val = (glue J l).val) ∧
        ∀ k, (glue J ((D j).openSum k)).val = (I' k).val) := by
    refine ⟨fun hJ => ⟨?_, ?_⟩, fun hJ => ⟨fun l => hJ.1 ⟨Sum.inl l.1, l.2⟩,
      fun k => hJ.2 (Sum.inl k)⟩⟩
    · rintro ⟨i | i, x⟩
      · exact hJ.1 ⟨i, x⟩
      · rfl
    · rintro (k | e)
      · exact hJ.2 k
      · rfl
  by_cases hc : (∀ l, (J ((D j).pair l)).val = (J l).val) ∧
      ∀ k, (J ((D j).open' k)).val = (I k).val
  swap
  · rw [if_neg hc, zero_mul, map_zero, if_neg fun h => hc (hiff.2 h)]
  rw [if_pos hc, if_pos (hiff.1 hc)]
  let m : (D j).ι ⊕ ι' → Var a c n := fun s =>
    ⟨Sum.elim (D j).state g s, fun k => glue J ⟨s, k⟩⟩
  calc hv.functional ((∏ i, MvPolynomial.X (⟨(D j).state i, fun k => J ⟨i, k⟩⟩ : Var a c n)) *
        ∏ i, MvPolynomial.X (m₀ i)) = hv.functional (∏ s, MvPolynomial.X (m s)) := by
        rw [Fintype.prod_sum_type]
        rfl
    _ = hv.value (Sum.elim (D j).state g) (glue J) := hv.functional_prod_X m

/-- The undetected combinations span a proper ideal, so they have a common zero when countably
many states span all of them up to undetected combinations. -/
theorem exists_tensor (B : Set V) [Countable B]
    (hB : ∀ v, ∃ (t : ℕ) (b : Fin t → B) (σ : ∀ j, Fin (a v) ≃ Fin (a (b j)))
      (hσ : ∀ j k, c (b j).1 (σ j k) = c v k) (β : Fin t → ℂ),
      IsNegligible val (Fin.cons (Diagram.single v (Equiv.refl _) fun _ => rfl)
        fun j => Diagram.single (b j).1 (σ j) (hσ j)) (Fin.cons (-1) β)) :
    ∃ x : Var a c n → ℂ, ∀ (K : Type) [Fintype K] (κ : K → G) (t : ℕ)
      (D : Fin t → Diagram a c κ) (β : Fin t → ℂ), IsNegligible val D β →
        ∑ j, β j • (D j).tensor x = 0 := by
  let R : Set (MvPolynomial (Var a c n) ℂ) :=
    {P | ∃ (K : Type) (_ : Fintype K) (κ : K → G) (t : ℕ) (D : Fin t → Diagram a c κ)
      (β : Fin t → ℂ) (I : Index n κ), IsNegligible val D β ∧ P = ∑ j, β j • (D j).polynomial I}
  have hkill : ∀ P ∈ Ideal.span R, ∀ d : Var a c n →₀ ℕ,
      hv.functional (P * MvPolynomial.monomial d 1) = 0 := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨K, _, κ, t, D, β, I, hD, rfl⟩ := hP
      intro d
      rw [monomial_eq_prod_X]
      exact hv.functional_mul_prod_X hD I (factor d)
    | zero => intro d; rw [zero_mul, map_zero]
    | add P Q _ _ hP hQ => intro d; rw [add_mul, map_add, hP, hQ, add_zero]
    | smul r P _ hP =>
      intro d
      rw [smul_eq_mul]
      induction r using MvPolynomial.induction_on' with
      | monomial e s =>
        have : MvPolynomial.monomial e s * P * MvPolynomial.monomial d 1 =
            s • (P * MvPolynomial.monomial (e + d) 1) := by
          rw [mul_comm (MvPolynomial.monomial e s) P, mul_assoc, MvPolynomial.monomial_mul, mul_one,
            ← mul_smul_comm, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [this, map_smul, hP, smul_zero]
      | add p q hp hq => rw [add_mul, add_mul, map_add, hp, hq, add_zero]
  have hne : Ideal.span R ≠ ⊤ := fun h => one_ne_zero (α := ℂ) <| by
    have h1 := hkill 1 (h ▸ Submodule.mem_top) 0
    rwa [one_mul, MvPolynomial.monomial_zero', map_one, hv.functional_one] at h1
  let VB : Type w := (v : B) × ((k : Fin (a v.1)) → Fin (n (c v.1 k)))
  let incl : MvPolynomial VB ℂ →ₐ[ℂ] MvPolynomial (Var a c n) ℂ :=
    MvPolynomial.rename fun s => ⟨s.1.1, s.2⟩
  have hsub : ∀ s : Var a c n, ∃ q : MvPolynomial VB ℂ,
      MvPolynomial.X s - incl q ∈ Ideal.span R := fun ⟨v, k⟩ => by
    obtain ⟨t, b, σ, hσ, β, hD⟩ := hB v
    let k' : ∀ j, (l : Fin (a (b j).1)) → Fin (n (c (b j).1 l)) := fun j l =>
      Fin.cast (congrArg n ((hσ j _).symm.trans (congrArg (c _) ((σ j).apply_symm_apply l))))
        (k ((σ j).symm l))
    refine ⟨∑ j, β j • MvPolynomial.X ⟨b j, k' j⟩, ?_⟩
    have h : ∑ j, (Fin.cons (-1) β :
        Fin (t + 1) → ℂ) j • ((Fin.cons (Diagram.single v (Equiv.refl _)
        fun _ => rfl) fun j => Diagram.single (b j).1 (σ j) (hσ j) :
          Fin (t + 1) → Diagram a c (c v)) j).polynomial k ∈ Ideal.span R :=
      Ideal.subset_span ⟨Fin (a v), inferInstance, c v, t + 1, _, _, k, hD, rfl⟩
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cons_zero, Fin.cons_succ] at h
    replace h := (congrArg (· ∈ Ideal.span R) (congrArg₂ (fun p q => (-1 : ℂ) • p + q)
      (Diagram.polynomial_single v (Equiv.refl _) (fun _ => rfl) k (k := k) fun _ => rfl)
      (Finset.sum_congr rfl fun j _ => congrArg (β j • ·) (Diagram.polynomial_single (b j).1 (σ j)
        (hσ j) k (k := k' j) fun l =>
          congrArg (fun l => (k l).val) ((σ j).symm_apply_apply l))))).mp h
    have he : incl (∑ j, β j • MvPolynomial.X ⟨b j, k' j⟩) =
        ∑ j, β j • (MvPolynomial.X ⟨(b j).1, k' j⟩ : MvPolynomial (Var a c n) ℂ) := by
      simp [incl, MvPolynomial.rename_X]
    rw [he]
    simpa [sub_eq_neg_add, add_comm] using neg_mem h
  choose q hq using hsub
  have hcong : ∀ P, P - incl (MvPolynomial.aeval q P) ∈ Ideal.span R := fun P => by
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add P Q hP hQ => simpa [sub_add_sub_comm] using add_mem hP hQ
    | mul_X P s hP =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X,
        show P * MvPolynomial.X s - incl (MvPolynomial.aeval q P) * incl (q s) =
          (P - incl (MvPolynomial.aeval q P)) * MvPolynomial.X s +
            incl (MvPolynomial.aeval q P) * (MvPolynomial.X s - incl (q s)) by ring]
      exact add_mem (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_left _ _ (hq s))
  obtain ⟨x, hx⟩ := exists_eval_eq_zero_complex (I := (Ideal.span R).comap incl)
    fun h => hne ((Ideal.eq_top_iff_one _).2 (by
      have h1 : (1 : MvPolynomial VB ℂ) ∈ (Ideal.span R).comap incl := h ▸ Submodule.mem_top
      simpa using h1))
  refine ⟨fun s => MvPolynomial.eval x (q s), fun K _ κ t D β hD => funext fun I => ?_⟩
  have hP : ∑ j, β j • (D j).polynomial I ∈ Ideal.span R :=
    Ideal.subset_span ⟨K, inferInstance, κ, t, D, β, I, hD, rfl⟩
  have h := hx (MvPolynomial.aeval q (∑ j, β j • (D j).polynomial I)) (by
    rw [Ideal.mem_comap]
    simpa using sub_mem hP (hcong (∑ j, β j • (D j).polynomial I)))
  rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
    MvPolynomial.aeval_eq_eval] at h
  simpa [MvPolynomial.smul_eval, Diagram.eval_polynomial, Finset.sum_apply,
    MvPolynomial.aeval_eq_eval] using h

end IsInvariant

end TensorReconstruction

end
