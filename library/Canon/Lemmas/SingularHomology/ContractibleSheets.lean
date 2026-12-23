/-
Singular homology of a space that is cut into contractible sheets by a locally constant label.
-/
import Canon.Lemmas.SingularHomology.ZerothHomologyMap
import Canon.Lemmas.Topology.DisjointContractible

/-!
# Homology of a space cut into contractible sheets

Let `ℓ : S → J` be a continuous map from a space `S` to a discrete space `J`; its fibres, the
*sheets*, are open and closed, and `S` is their disjoint union.

* If every sheet is path-connected, the path components of `S` are the sheets
  (`AlgebraicTopology.joined_iff_of_pathConnectedSpace_fibres`,
  `AlgebraicTopology.zerothHomotopyEquivOfFibres`), so the zeroth singular homology of `S` is the
  module of finitely supported functions on `J` (`AlgebraicTopology.sheetEquiv`): the class of a
  point `x` corresponds to the function with the single value `1` at the label `ℓ x`
  (`AlgebraicTopology.sheetEquiv_symm_single`), and a continuous map between two such spaces that
  carries sheets into sheets acts on these functions by pushing them forward along the map of
  labels (`AlgebraicTopology.sheetEquiv_map`).
* If every sheet is contractible, `S` is homotopy equivalent to `J`
  (`AlgebraicTopology.nonempty_homotopyEquiv_of_contractibleSpace_fibres`) and has no singular
  homology in positive degrees
  (`AlgebraicTopology.subsingleton_singularHomology_of_contractibleSpace_fibres`).
-/

universe w v t u

open CategoryTheory

namespace AlgebraicTopology

section Components

variable {S : Type w} [TopologicalSpace S] {J : Type u} [TopologicalSpace J] [DiscreteTopology J]

/-- A continuous map to a discrete space takes the same value at two points joined by a path. -/
theorem eq_of_joined_of_discreteTopology {ℓ : S → J} (hℓ : Continuous ℓ) {x y : S}
    (h : Joined x y) : ℓ x = ℓ y := by
  obtain ⟨p⟩ := h
  have hp := isPreconnected_range (p.map hℓ).continuous
  exact hp.subsingleton ⟨0, (p.map hℓ).source⟩ ⟨1, (p.map hℓ).target⟩

/-- For a continuous map `ℓ` to a discrete space whose fibres are path-connected, two points are
joined by a path exactly when `ℓ` takes the same value at them. -/
theorem joined_iff_of_pathConnectedSpace_fibres {ℓ : S → J} (hℓ : Continuous ℓ)
    (hfib : ∀ j, PathConnectedSpace (ℓ ⁻¹' {j})) {x y : S} : Joined x y ↔ ℓ x = ℓ y := by
  refine ⟨eq_of_joined_of_discreteTopology hℓ, fun h => ?_⟩
  have := hfib (ℓ y)
  have hj : Joined (⟨x, h⟩ : ℓ ⁻¹' {ℓ y}) ⟨y, rfl⟩ := PathConnectedSpace.joined _ _
  exact hj.map continuous_subtype_val

/-- The bijection between the path components of a space `S` and the values of a continuous map
`ℓ` from `S` to a discrete space whose fibres are path-connected: the component of `x` goes to
`ℓ x`. -/
noncomputable def zerothHomotopyEquivOfFibres (ℓ : S → J) (hℓ : Continuous ℓ)
    (hfib : ∀ j, PathConnectedSpace (ℓ ⁻¹' {j})) : ZerothHomotopy S ≃ J :=
  Equiv.ofBijective
    (ZerothHomotopy.lift ℓ fun _ _ p => eq_of_joined_of_discreteTopology hℓ ⟨p⟩)
    ⟨by
      intro a b
      induction a with | mk x => ?_
      induction b with | mk y => ?_
      intro h
      exact Quotient.sound ((joined_iff_of_pathConnectedSpace_fibres hℓ hfib).2 h),
     fun j => by
      have := hfib j
      obtain ⟨x⟩ := (inferInstance : Nonempty (ℓ ⁻¹' {j}))
      exact ⟨ZerothHomotopy.mk x.1, x.2⟩⟩

/-- The bijection `zerothHomotopyEquivOfFibres` sends the path component of `x` to `ℓ x`. -/
@[simp]
theorem zerothHomotopyEquivOfFibres_mk (ℓ : S → J) (hℓ : Continuous ℓ)
    (hfib : ∀ j, PathConnectedSpace (ℓ ⁻¹' {j})) (x : S) :
    zerothHomotopyEquivOfFibres ℓ hℓ hfib (ZerothHomotopy.mk x) = ℓ x :=
  rfl

end Components

section Zero

variable {R : Type v} [Ring R] (A : ModuleCat.{max w t} R)
variable {S : Type w} [TopologicalSpace S] {J : Type u} [TopologicalSpace J] [DiscreteTopology J]

/-- The zeroth singular homology, with coefficients in a module `A`, of a space `S` with a
continuous map `ℓ` to a discrete space `J` whose fibres are path-connected, is the module of
finitely supported `A`-valued functions on `J`. -/
noncomputable def sheetEquiv (ℓ : S → J) (hℓ : Continuous ℓ)
    (hfib : ∀ j, PathConnectedSpace (ℓ ⁻¹' {j})) :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).obj (TopCat.of S)) ≃ₗ[R]
      (J →₀ A) :=
  (singularHomologyZeroLinearEquiv A S).trans
    (Finsupp.domLCongr (zerothHomotopyEquivOfFibres ℓ hℓ hfib))

/-- The value of `sheetEquiv` is the description of zeroth homology by path components, pushed
forward along the labelling of the path components by `ℓ`. -/
theorem sheetEquiv_apply (ℓ : S → J) (hℓ : Continuous ℓ)
    (hfib : ∀ j, PathConnectedSpace (ℓ ⁻¹' {j}))
    (z : ((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).obj (TopCat.of S)) :
    sheetEquiv A ℓ hℓ hfib z =
      Finsupp.mapDomain (zerothHomotopyEquivOfFibres ℓ hℓ hfib)
        (singularHomologyZeroLinearEquiv A S z) := by
  unfold sheetEquiv
  rw [LinearEquiv.trans_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain]

/-- Under `sheetEquiv`, the class of a point `x` with coefficient `a` corresponds to the function
with the single value `a` at the label `ℓ x`. -/
theorem sheetEquiv_symm_single (ℓ : S → J) (hℓ : Continuous ℓ)
    (hfib : ∀ j, PathConnectedSpace (ℓ ⁻¹' {j})) (x : S) (a : A) :
    (sheetEquiv A ℓ hℓ hfib).symm (Finsupp.single (ℓ x) a) =
      (singularHomologyZeroLinearEquiv A S).symm (Finsupp.single (ZerothHomotopy.mk x) a) := by
  rw [LinearEquiv.symm_apply_eq, sheetEquiv_apply, LinearEquiv.apply_symm_apply,
    Finsupp.mapDomain_single, zerothHomotopyEquivOfFibres_mk]

/-- Naturality of `sheetEquiv`: a continuous map `f : S → S'` that carries the sheet with label
`j` into the sheet with label `φ j` acts on zeroth homology by pushing functions on the labels
forward along `φ`. -/
theorem sheetEquiv_map {S' : Type w} [TopologicalSpace S'] {J' : Type u} [TopologicalSpace J']
    [DiscreteTopology J'] (ℓ : S → J) (hℓ : Continuous ℓ)
    (hfib : ∀ j, PathConnectedSpace (ℓ ⁻¹' {j})) (ℓ' : S' → J') (hℓ' : Continuous ℓ')
    (hfib' : ∀ j, PathConnectedSpace (ℓ' ⁻¹' {j})) (f : C(S, S')) (φ : J → J')
    (h : ∀ x, ℓ' (f x) = φ (ℓ x))
    (z : ((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).obj (TopCat.of S)) :
    sheetEquiv A ℓ' hℓ' hfib'
        ((((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj A).map
          (TopCat.ofHom f)).hom z) =
      Finsupp.mapDomain φ (sheetEquiv A ℓ hℓ hfib z) := by
  rw [sheetEquiv_apply, sheetEquiv_apply, ← Finsupp.mapDomain_comp]
  exact mapDomain_singularHomologyZeroLinearEquiv_map A f
    (zerothHomotopyEquivOfFibres ℓ' hℓ' hfib')
    (φ ∘ zerothHomotopyEquivOfFibres ℓ hℓ hfib) (fun x => by
      rw [zerothHomotopyEquivOfFibres_mk, Function.comp_apply, zerothHomotopyEquivOfFibres_mk, h])
    z

end Zero

section Positive

variable {S : Type w} [TopologicalSpace S] {J : Type w} [TopologicalSpace J] [DiscreteTopology J]

/-- A space with a continuous map to a discrete space whose fibres are contractible is homotopy
equivalent to that discrete space. -/
theorem nonempty_homotopyEquiv_of_contractibleSpace_fibres {ℓ : S → J} (hℓ : Continuous ℓ)
    (hfib : ∀ j, ContractibleSpace (ℓ ⁻¹' {j})) : Nonempty (ContinuousMap.HomotopyEquiv S J) := by
  have := hfib
  obtain ⟨e⟩ := nonempty_homotopyEquiv_iUnion_of_contractibleSpace (fun j => ℓ ⁻¹' {j})
    (fun j => (isOpen_discrete {j}).preimage hℓ) (fun j j' x hx hx' => hx.symm.trans hx')
  have hU : (⋃ j, ℓ ⁻¹' {j}) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨ℓ x, rfl⟩
  exact ⟨((Homeomorph.Set.univ S).symm.trans (Homeomorph.setCongr hU.symm)).toHomotopyEquiv.trans
    e⟩

variable {R : Type v} [Ring R]

/-- A space with a continuous map to a discrete space whose fibres are contractible has no
singular homology in positive degrees. -/
theorem subsingleton_singularHomology_of_contractibleSpace_fibres (A : ModuleCat.{max w t} R)
    {ℓ : S → J} (hℓ : Continuous ℓ) (hfib : ∀ j, ContractibleSpace (ℓ ⁻¹' {j})) {k : ℕ}
    (hk : k ≠ 0) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj A).obj
      (TopCat.of S)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_contractibleSpace_fibres hℓ hfib
  have := subsingleton_singularHomology_of_totallyDisconnectedSpace A hk J
  exact (singularHomologyLinearEquivOfHomotopyEquiv A k e).toEquiv.subsingleton

end Positive

end AlgebraicTopology
