/-
Homology of oriented simplicial sets covered by simplicial sets with group actions.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CrossLaws
import Canon.Lemmas.StatementNotions.OpenModuli.EquivariantHomotopy
import Mathlib.CategoryTheory.Action.Basic

/-!
# Quotients by groups with finite stabilisers

An oriented simplicial set is often a disjoint union of quotients of simplicial sets `T i` by groups
`G i` that act on the orientation by signs. Over a field of characteristic zero, equivariant maps of
the `T i` that are isomorphisms in homology induce an isomorphism in homology of the quotients, if
all stabilisers are finite.

## Main definitions

* `StatementNotions.OpenModuli.OrientedSimplicialSet.ofSSet`: simplices without a choice of
  orientation.
* `StatementNotions.OpenModuli.OrientedSimplicialSet.Cover`: oriented simplicial sets as quotients.

## Main results

* `StatementNotions.OpenModuli.OrientedSimplicialSet.Cover.isHomologyIso`: the comparison of homology.
-/

open CategoryTheory Simplicial ChainFactorization Opposite

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OrientedSimplicialSet

section Unoriented

variable {K : Type u} [CommRing K]

/-- A simplicial set as an oriented simplicial set: reversal does nothing. -/
abbrev ofSSet (Z : SSet.{u}) : OrientedSimplicialSet.{u} where
  simplices := Z
  reverse σ := σ
  degree _ := 0
  reverse_reverse _ := rfl
  map_reverse _ _ := rfl
  degree_reverse _ := rfl
  degree_map _ _ := rfl

/-- A map of simplicial sets as a map of oriented simplicial sets. -/
def homOfSSet {Z Z' : SSet.{u}} (f : Z ⟶ Z') : (ofSSet Z).Hom (ofSSet Z') where
  toFun n σ := f.app (op ⦋n⦌) σ
  map_toFun θ σ := (NatTrans.naturality_apply f θ.op σ).symm
  reverse_toFun _ _ := rfl
  degree_toFun _ _ := rfl

theorem mapChains_comp {U V W : SSet.{u}} (a : U ⟶ V) (b : V ⟶ W) (x : (ofSSet U).Chains K 0) :
    (homOfSSet (a ≫ b)).mapChains K 0 x =
      (homOfSSet b).mapChains K 0 ((homOfSSet a).mapChains K 0 x) := by
  refine LinearMap.congr_fun (f := (homOfSSet (a ≫ b)).mapChains K 0)
    (g := (homOfSSet b).mapChains K 0 ∘ₗ (homOfSSet a).mapChains K 0) (chains_ext fun σ => ?_) x
  rw [LinearMap.comp_apply, Hom.mapChains_chain, Hom.mapChains_chain, Hom.mapChains_chain]
  rfl

variable (K) in
/-- The nondegenerate simplices are a basis of the chains. -/
def chainBasis (Z : SSet.{u}) :
    Module.Basis (Σ n : ℕ, Z.nonDegenerate n) K ((ofSSet Z).Chains K 0) :=
  open Classical in
  .ofRepr <| LinearEquiv.ofLinearMap
    (lift (fun n σ => if h : σ ∈ Z.nonDegenerate n then Finsupp.single ⟨n, σ, h⟩ 1 else 0)
      (fun n σ => by rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul])
      fun n σ h => dif_neg fun h' => h' h)
    (Finsupp.linearCombination K fun s => chain K 0 (X := ofSSet Z) s.2.1)
    (Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
        one_smul, LinearMap.id_apply]
      rw [lift_chain, dif_pos s.2.2]))
    (chains_ext fun {n} σ => by
      rw [LinearMap.comp_apply, lift_chain, LinearMap.id_apply]
      split_ifs with h
      · simp
      · rw [map_zero, chain_degenerate]
        exact not_not.1 h)

theorem chainBasis_apply (Z : SSet.{u}) (s : Σ n : ℕ, Z.nonDegenerate n) :
    chainBasis K Z s = chain K 0 (X := ofSSet Z) s.2.1 := by
  simp [chainBasis]

theorem boundary_chainBasis_mem (Z : SSet.{u}) (s : Σ n : ℕ, Z.nonDegenerate n) :
    boundary K 0 (ofSSet Z) (chainBasis K Z s) ∈
      Submodule.span K (chainBasis K Z '' {t | t.1 < s.1}) := by
  rw [chainBasis_apply, boundary_chain]
  obtain ⟨_ | n, σ, h⟩ := s
  · exact zero_mem _
  · refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    by_cases h : Z.δ i σ ∈ Z.nonDegenerate n
    · exact Submodule.subset_span ⟨⟨n, _, h⟩, Nat.lt_succ_self n, chainBasis_apply _ _⟩
    · rw [chain_degenerate]
      exacts [zero_mem _, not_not.1 h]

theorem mapChains_chainBasis_mem {Z Z' : SSet.{u}} (f : Z ⟶ Z')
    (s : Σ n : ℕ, Z.nonDegenerate n) : (homOfSSet f).mapChains K 0 (chainBasis K Z s) ∈
      Submodule.span K (chainBasis K Z' '' {t | t.1 ≤ s.1}) := by
  rw [chainBasis_apply, Hom.mapChains_chain]
  by_cases h : f.app (op ⦋s.1⦌) s.2.1 ∈ Z'.nonDegenerate s.1
  · exact Submodule.subset_span ⟨⟨s.1, _, h⟩, le_refl s.1, chainBasis_apply _ _⟩
  · rw [chain_degenerate]
    exacts [zero_mem _, not_not.1 h]

end Unoriented

section Action

variable {G : Type*} [Group G] (T : Action SSet.{u} G)

theorem act_one {n : ℕ} (x : T.V _⦋n⦌) : (T.ρ 1).app (op ⦋n⦌) x = x := by
  rw [map_one]
  rfl

theorem act_mul {n : ℕ} (g h : G) (x : T.V _⦋n⦌) :
    (T.ρ (g * h)).app (op ⦋n⦌) x = (T.ρ g).app (op ⦋n⦌) ((T.ρ h).app (op ⦋n⦌) x) := by
  rw [map_mul]
  rfl

theorem act_mem_nonDegenerate {n : ℕ} (g : G) {x : T.V _⦋n⦌} (hx : x ∈ T.V.nonDegenerate n) :
    (T.ρ g).app (op ⦋n⦌) x ∈ T.V.nonDegenerate n := fun h => hx <| by
  have := SSet.degenerate_app_apply h (T.ρ g⁻¹)
  rwa [← act_mul, inv_mul_cancel, act_one] at this

/-- The group permutes the nondegenerate simplices. -/
@[implicit_reducible]
def permuteSimplices : MulAction G (Σ n : ℕ, T.V.nonDegenerate n) where
  smul g s := ⟨s.1, (T.ρ g).app _ s.2.1, act_mem_nonDegenerate T g s.2.2⟩
  one_smul s := Sigma.ext rfl (heq_of_eq (Subtype.ext (act_one T s.2.1)))
  mul_smul g h s := Sigma.ext rfl (heq_of_eq (Subtype.ext (act_mul T g h s.2.1)))

attribute [local instance] permuteSimplices

variable (K : Type u) [Field K]

/-- The action on chains. -/
def chainRep : Representation K G ((ofSSet T.V).Chains K 0) where
  toFun g := (homOfSSet (T.ρ g)).mapChains K 0
  map_one' := chains_ext fun σ => by
    rw [Hom.mapChains_chain]
    exact congrArg _ (act_one T σ)
  map_mul' g h := chains_ext fun σ => by
    rw [Module.End.mul_apply, Hom.mapChains_chain, Hom.mapChains_chain, Hom.mapChains_chain]
    exact congrArg _ (act_mul T g h σ)

theorem chainRep_chain (g : G) {n : ℕ} (x : T.V _⦋n⦌) :
    chainRep T K g (chain K 0 (X := ofSSet T.V) x) =
      chain K 0 (X := ofSSet T.V) ((T.ρ g).app (op ⦋n⦌) x) := Hom.mapChains_chain _ _

theorem mapChains_chainRep {T T' : Action SSet.{u} G} (f : T ⟶ T') (g : G)
    (v : (ofSSet T.V).Chains K 0) : (homOfSSet f.hom).mapChains K 0 (chainRep T K g v) =
      chainRep T' K g ((homOfSSet f.hom).mapChains K 0 v) := by
  refine LinearMap.congr_fun (f := (homOfSSet f.hom).mapChains K 0 ∘ₗ chainRep T K g)
    (g := chainRep T' K g ∘ₗ (homOfSSet f.hom).mapChains K 0) (chains_ext fun {n} σ => ?_) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chainRep_chain, Hom.mapChains_chain,
    Hom.mapChains_chain]
  exact (congrArg _ (congr($(f.comm g).app (op ⦋n⦌) σ))).trans (chainRep_chain T' K g _).symm

variable {T} in
/-- The chains on a simplicial set with an action whose stabilisers are finite. -/
theorem isMonomialComplex
    (hT : ∀ {n : ℕ} (x : T.V _⦋n⦌), {g | (T.ρ g).app (op ⦋n⦌) x = x}.Finite) :
    IsMonomialComplex (chainBasis K T.V) (chainRep T K) (fun s => s.1)
      (boundary K 0 (ofSSet T.V)) where
  finite_stabilizer s := (hT s.2.1).subset fun g hg => by
    have := eq_of_heq (Sigma.ext_iff.1 hg).2
    exact congrArg Subtype.val this
  apply_basis g s := ⟨1, by
    rw [chainBasis_apply, chainBasis_apply, chainRep_chain, one_smul]
    rfl⟩
  deg_smul _ _ := rfl
  map_apply g x := (homOfSSet (T.ρ g)).boundary_mapChains x
  map_basis_mem := boundary_chainBasis_mem T.V
  map_map := boundary_boundary

end Action

theorem turn_turn {X : OrientedSimplicialSet.{u}} (k l : ℤ) {n : ℕ} (σ : X.simplices _⦋n⦌) :
    X.turn k (X.turn l σ) = X.turn (k + l) σ := by
  unfold turn
  by_cases hk : Even k <;> by_cases hl : Even l <;> simp [hk, hl, Int.even_add, X.reverse_reverse]

theorem turn_of_even {X : OrientedSimplicialSet.{u}} {k : ℤ} (h : Even k) {n : ℕ}
    (σ : X.simplices _⦋n⦌) : X.turn k σ = σ := if_pos h

theorem turn_one {X : OrientedSimplicialSet.{u}} {n : ℕ} (σ : X.simplices _⦋n⦌) :
    X.turn 1 σ = X.reverse σ := if_neg (by decide)

theorem map_turn {X : OrientedSimplicialSet.{u}} (k : ℤ) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : X.simplices _⦋n⦌) :
    X.simplices.map θ.op (X.turn k σ) = X.turn k (X.simplices.map θ.op σ) := by
  unfold turn
  split_ifs
  exacts [rfl, X.map_reverse θ σ]

/-- An oriented simplicial set as a disjoint union of quotients: every simplex has a type `i`, and
comes, up to reversal, from a simplex of `T i` that is unique up to the group `G i`. The group acts
on orientations by the parity `χ`. -/
structure Cover {I : Type*} {G : I → Type*} [∀ i, Group (G i)] (χ : ∀ i, G i → ℤ)
    (T : ∀ i, Action SSet.{u} (G i)) (X : OrientedSimplicialSet.{u}) where
  /-- The type of a simplex. -/
  type : ∀ {n : ℕ}, X.simplices _⦋n⦌ → I
  /-- The quotient map. -/
  proj : ∀ (i : I) {n : ℕ}, (T i).V _⦋n⦌ → X.simplices _⦋n⦌
  type_turn : ∀ {n : ℕ} (k : ℤ) (σ : X.simplices _⦋n⦌), type (X.turn k σ) = type σ
  type_proj : ∀ {i : I} {n : ℕ} (x : (T i).V _⦋n⦌), type (proj i x) = i
  map_proj : ∀ {i : I} {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : (T i).V _⦋n⦌),
    X.simplices.map θ.op (proj i x) = proj i ((T i).V.map θ.op x)
  exists_proj : ∀ {n : ℕ} (σ : X.simplices _⦋n⦌), ∃ i x k, X.turn k (proj i x) = σ
  proj_act : ∀ {i : I} {n : ℕ} (g : G i) (x : (T i).V _⦋n⦌),
    proj i (((T i).ρ g).app (op ⦋n⦌) x) = X.turn (χ i g) (proj i x)
  exists_act : ∀ {i : I} {n : ℕ} (x y : (T i).V _⦋n⦌) (k : ℤ), proj i y = X.turn k (proj i x) →
    ∃ g : G i, ((T i).ρ g).app (op ⦋n⦌) x = y ∧ Even (χ i g + k)

namespace Cover

attribute [local instance] permuteSimplices

variable {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {χ : ∀ i, G i → ℤ}
  {T T' : ∀ i, Action SSet.{u} (G i)} {X Y : OrientedSimplicialSet.{u}} (c : Cover χ T X)
  (c' : Cover χ T' Y) (K : Type u) [Field K] (d : ℤ)

/-- The quotient map on chains. -/
def chains (i : I) : (ofSSet (T i).V).Chains K 0 →ₗ[K] X.Chains K d :=
  lift (fun _ x => chain K d (c.proj i x)) (fun n x => by
    rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]) fun n x hx => by
    obtain ⟨m, hm, θ, y, rfl⟩ := hx
    exact chain_degenerate ⟨m, hm, θ, c.proj i y, c.map_proj θ y⟩

theorem chains_chain {i : I} {n : ℕ} (x : (T i).V _⦋n⦌) :
    c.chains K d i (chain K 0 (X := ofSSet (T i).V) x) = chain K d (c.proj i x) := by
  rw [chains, lift_chain]

variable {K d}

theorem chains_act {i : I} (g : G i) (v : (ofSSet (T i).V).Chains K 0) :
    c.chains K d i (chainRep (T i) K g v) =
      (((d * χ i g).negOnePow : ℤ) : K) • c.chains K d i v := by
  refine LinearMap.congr_fun (f := c.chains K d i ∘ₗ chainRep (T i) K g)
    (g := (((d * χ i g).negOnePow : ℤ) : K) • c.chains K d i) (chains_ext fun σ => ?_) v
  rw [LinearMap.comp_apply, chainRep_chain, chains_chain, c.proj_act, chain_turn,
    LinearMap.smul_apply, chains_chain]

theorem boundary_chains {i : I} (v : (ofSSet (T i).V).Chains K 0) :
    boundary K d X (c.chains K d i v) = c.chains K d i (boundary K 0 (ofSSet (T i).V) v) := by
  refine LinearMap.congr_fun (f := boundary K d X ∘ₗ c.chains K d i)
    (g := c.chains K d i ∘ₗ boundary K 0 _) (chains_ext fun {n} σ => ?_) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chains_chain, boundary_chain, boundary_chain]
  cases n with
  | zero => exact (map_zero _).symm
  | succ n =>
    rw [faceSum, faceSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, chains_chain]
    exact congrArg _ (congrArg _ (c.map_proj (SimplexCategory.δ j) σ))

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- Linear maps that the groups change by signs descend to the chains of the quotient. -/
theorem exists_descend (F : ∀ i, (ofSSet (T i).V).Chains K 0 →ₗ[K] M)
    (hF : ∀ i (g : G i) v, F i (chainRep (T i) K g v) =
      (((d * χ i g).negOnePow : ℤ) : K) • F i v) :
    ∃ F' : X.Chains K d →ₗ[K] M, ∀ i v, F' (c.chains K d i v) = F i v := by
  have key {i j : I} {n : ℕ} (x : (T i).V _⦋n⦌) (y : (T j).V _⦋n⦌) (k l : ℤ)
      (h : X.turn k (c.proj i x) = X.turn l (c.proj j y)) :
      (((d * k).negOnePow : ℤ) : K) • F i (chain K 0 (X := ofSSet _) x) =
        (((d * l).negOnePow : ℤ) : K) • F j (chain K 0 (X := ofSSet _) y) := by
    obtain rfl : i = j := by rw [← c.type_proj x, ← c.type_turn k, h, c.type_turn, c.type_proj]
    have h' := congrArg (X.turn k) h
    rw [turn_turn, turn_turn] at h'
    obtain ⟨g, rfl, hg⟩ := c.exists_act y x (k + l) (by rw [← h', turn_of_even ⟨k, rfl⟩])
    rw [← chainRep_chain, hF, smul_smul]
    congr 1
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← mul_add,
      (Int.negOnePow_eq_iff _ (d * l)).2]
    rw [← mul_sub]
    refine Even.mul_left ?_ d
    obtain ⟨m, hm⟩ := hg
    exact ⟨m - l, by omega⟩
  choose i x k h using fun n => c.exists_proj (n := n)
  let L : X.Chains K d →ₗ[K] M := lift
    (fun n σ => (((d * k n σ).negOnePow : ℤ) : K) •
      F (i n σ) (chain K 0 (X := ofSSet _) (x n σ)))
    (fun n σ => by
      refine (key _ (x n σ) (k n _) (1 + k n σ) ?_).trans ?_
      · rw [h, ← turn_turn, h, turn_one]
      · rw [mul_add, mul_one, Int.negOnePow_add, Units.val_mul, Int.cast_mul, mul_smul])
    fun n σ hσ => by
      obtain ⟨m, hm, θ, τ, rfl⟩ := hσ
      obtain ⟨j, y, l, rfl⟩ := c.exists_proj τ
      refine (key _ ((T j).V.map θ.op y) (k n _) l ?_).trans ?_
      · rw [h, map_turn, c.map_proj]
      · rw [chain_degenerate (X := ofSSet (T j).V) ⟨m, hm, θ, y, rfl⟩, map_zero, smul_zero]
  refine ⟨L, fun j v => LinearMap.congr_fun (f := L ∘ₗ c.chains K d j)
    (chains_ext fun {n} y => ?_) v⟩
  rw [LinearMap.comp_apply, chains_chain, lift_chain, key _ y (k n _) 0]
  · rw [mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
  · rw [h, turn_of_even (Even.zero)]

/-- The chains are the sum of the coinvariants of the chains above them. -/
theorem isCoinvariants : IsCoinvariants (M := fun i => (ofSSet (T i).V).Chains K 0)
    (Q := X.Chains K d) (fun i g => (((d * χ i g).negOnePow : ℤ) : K)) (fun i => chainRep (T i) K)
    (c.chains K d) where
  apply_act _ g x := c.chains_act g x
  hom_ext h := chains_ext fun σ => by
    obtain ⟨i, x, k, rfl⟩ := c.exists_proj σ
    rw [chain_turn, map_smul, map_smul, ← chains_chain, h]
  exists_desc F hF := c.exists_descend F hF

/-- A map of quotients is an isomorphism in homology, in characteristic zero, if stabilisers are
finite and the maps above it are isomorphisms in homology. -/
theorem isHomologyIso [CharZero K] (f : ∀ i, T i ⟶ T' i) (φ : X.Hom Y)
    (hφ : ∀ i {n : ℕ} (x : (T i).V _⦋n⦌),
      φ.toFun n (c.proj i x) = c'.proj i ((f i).hom.app (op ⦋n⦌) x))
    (hT : ∀ i {n : ℕ} (x : (T i).V _⦋n⦌), {g | ((T i).ρ g).app (op ⦋n⦌) x = x}.Finite)
    (hT' : ∀ i {n : ℕ} (x : (T' i).V _⦋n⦌), {g | ((T' i).ρ g).app (op ⦋n⦌) x = x}.Finite)
    (hf : ∀ i, IsHomologyIso (boundary K 0 (ofSSet (T i).V)) (boundary K 0 (ofSSet (T' i).V))
      ((homOfSSet (f i).hom).mapChains K 0)) :
    IsHomologyIso (boundary K d X) (boundary K d Y) (φ.mapChains K d) := by
  refine c.isCoinvariants.isHomologyIso c'.isCoinvariants (fun i => isMonomialComplex K (hT i))
    (fun i => isMonomialComplex K (hT' i)) (fun i => c.boundary_chains)
    (fun i => c'.boundary_chains) (fun i => mapChains_chainRep K (f i))
    (fun i => mapChains_chainBasis_mem (f i).hom) hf fun i x => ?_
  refine LinearMap.congr_fun (f := φ.mapChains K d ∘ₗ c.chains K d i)
    (g := c'.chains K d i ∘ₗ (homOfSSet (f i).hom).mapChains K 0) (chains_ext fun x => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chains_chain, Hom.mapChains_chain,
    Hom.mapChains_chain, hφ]
  exact (c'.chains_chain K d _).symm

end Cover

end StatementNotions.OpenModuli.OrientedSimplicialSet

end
