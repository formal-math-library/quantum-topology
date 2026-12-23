/-
Twisted chains under a surjection of groups whose kernel acts on the simplices with the fibres
of a map as orbits.
-/
import Canon.Lemmas.TwistedAlexander.ChangeOfGroup
import Canon.Lemmas.TwistedAlexander.SimplyConnected

/-!
# Twisted chains along a surjection of groups, and trivial coefficients

Let `e : G →* H` be a surjective homomorphism of groups, `A` a representation of `G` and `B` a
representation of `H` with a bijective linear map `A → B` along `e`, and `S → T` a surjective map
from a `G`-set to an `H`-set along `e` whose fibres are orbits of the kernel of `e`.

* `Rep.bijective_coinvariantsTensorLinearizationMap_of_orbits`: the map
  `(A ⊗ k[S])_G → (B ⊗ k[T])_H`, `⟦a ⊗ s⟧ ↦ ⟦φ a ⊗ Θ s⟧`, is bijective.
* `Rep.isIso_twistedChainsMap_of_orbits`: the same for the complexes of twisted chains of
  simplicial sets with group actions.
* `AlgebraicTopology.trivialTwistedChainsIso`, `AlgebraicTopology.trivialTwistedHomologyIso`: for
  a path connected space `X`, the lifted simplices of one singular simplex form an orbit of the
  fundamental group, so the chains of `X` twisted by the trivial representation on a module `V`
  are the singular chains of `X` with coefficients in `V`, and the twisted homology is the
  singular homology with coefficients in `V`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite TensorProduct

namespace Rep

variable {k G H : Type u} [CommRing k] [Group G] [Group H]

section Module

variable {A : Rep.{u} k G} {B : Rep.{u} k H} {S : Action (Type u) G} {T : Action (Type u) H}

/-- In `(A ⊗ k[S])_G` the class of `g a ⊗ s'` is the class of `a ⊗ s` when `s'` is the image of
`g s` under an element of `G` that fixes `g a`. -/
theorem coinvariants_mk_tmul_single_eq (g g' : G) (a : A.V) (s s' : S.V)
    (hg' : A.ρ g' (A.ρ g a) = A.ρ g a) (hs : S.ρ g' (S.ρ g s) = s') :
    Representation.Coinvariants.mk (A.ρ.tprod (Representation.linearize k G S))
        (A.ρ g a ⊗ₜ[k] MonoidAlgebra.single s' (1 : k)) =
      Representation.Coinvariants.mk (A.ρ.tprod (Representation.linearize k G S))
        (a ⊗ₜ[k] MonoidAlgebra.single s (1 : k)) := by
  rw [← Representation.Coinvariants.mk_self_apply _ (g' * g)
    (a ⊗ₜ[k] MonoidAlgebra.single s (1 : k))]
  congr 1
  subst hs
  rw [← hg']
  simp

/-- **Coinvariants along a surjection of groups.**  Let `e : G →* H` be a surjective
homomorphism, `φ : A → B` a bijective linear map from a representation of `G` to a
representation of `H` and `Θ : S → T` a surjective map from a `G`-set to an `H`-set, both
compatible with the actions along `e`.  If the elements of a fibre of `Θ` are permuted
transitively by the kernel of `e`, then `⟦a ⊗ s⟧ ↦ ⟦φ a ⊗ Θ s⟧` is a bijection from
`(A ⊗ k[S])_G` onto `(B ⊗ k[T])_H`. -/
theorem bijective_coinvariantsTensorLinearizationMap_of_orbits (e : G →* H)
    (he : Function.Surjective e) (φ : A.V →ₗ[k] B.V)
    (hφ : ∀ g a, φ (A.ρ g a) = B.ρ (e g) (φ a)) (hφb : Function.Bijective φ) (Θ : S.V → T.V)
    (hΘ : ∀ g s, Θ (S.ρ g s) = T.ρ (e g) (Θ s)) (hΘs : Function.Surjective Θ)
    (hΘo : ∀ s s', Θ s = Θ s' → ∃ g, e g = 1 ∧ S.ρ g s = s') :
    Function.Bijective (coinvariantsTensorLinearizationMap e φ hφ Θ hΘ) := by
  have hker : ∀ g, e g = 1 → ∀ a, A.ρ g a = a := fun g hg a =>
    hφb.1 (by rw [hφ, hg, map_one]; rfl)
  let ψ : A.V ≃ₗ[k] B.V := LinearEquiv.ofBijective φ hφb
  have hψ : ∀ g b, ψ.symm (B.ρ (e g) b) = A.ρ g (ψ.symm b) := fun g b => by
    rw [LinearEquiv.symm_apply_eq]
    exact ((hφ g (ψ.symm b)).trans (congrArg (B.ρ (e g)) (ψ.apply_symm_apply b))).symm
  let sec : T.V → S.V := Function.surjInv hΘs
  have hsec : ∀ t, Θ (sec t) = t := Function.surjInv_eq hΘs
  -- the inverse map, on `B ⊗ k[T]`
  let inv₀ : B.V ⊗[k] MonoidAlgebra k T.V →ₗ[k]
      (A.ρ.tprod (Representation.linearize k G S)).Coinvariants :=
    (Representation.Coinvariants.mk _).comp
      (TensorProduct.map ψ.symm.toLinearMap (MonoidAlgebra.mapDomainLinearMap k k sec))
  have hinv₀ : ∀ (b : B.V) (t : T.V), inv₀ (b ⊗ₜ[k] MonoidAlgebra.single t (1 : k)) =
      Representation.Coinvariants.mk _ (ψ.symm b ⊗ₜ[k] MonoidAlgebra.single (sec t) (1 : k)) :=
    fun b t => by
      simp [inv₀, MonoidAlgebra.mapDomainLinearMap_single]
  let inv : (B.ρ.tprod (Representation.linearize k H T)).Coinvariants →ₗ[k]
      (A.ρ.tprod (Representation.linearize k G S)).Coinvariants :=
    Representation.Coinvariants.lift _ inv₀ (fun h => by
      obtain ⟨g, rfl⟩ := he h
      ext b t
      change inv₀ (B.ρ (e g) b ⊗ₜ[k]
          Representation.linearize k H T (e g) (MonoidAlgebra.single t 1)) =
        inv₀ (b ⊗ₜ[k] MonoidAlgebra.single t 1)
      rw [Representation.linearize_single, hinv₀, hinv₀, hψ]
      obtain ⟨g', hg', hs⟩ := hΘo (S.ρ g (sec t)) (sec (T.ρ (e g) t))
        (by rw [hΘ, hsec, hsec])
      exact coinvariants_mk_tmul_single_eq g g' _ _ _ (hker g' hg' _) hs)
  have hinv : ∀ (b : B.V) (t : T.V),
      inv (Representation.Coinvariants.mk _ (b ⊗ₜ[k] MonoidAlgebra.single t (1 : k))) =
        Representation.Coinvariants.mk _
          (ψ.symm b ⊗ₜ[k] MonoidAlgebra.single (sec t) (1 : k)) := fun b t => by
    simp only [inv]
    rw [Representation.Coinvariants.lift_mk, hinv₀]
  have h1 : inv.comp (coinvariantsTensorLinearizationMap e φ hφ Θ hΘ) = LinearMap.id := by
    refine coinvariantsTensorLinearization_hom_ext fun a s => ?_
    rw [LinearMap.comp_apply, coinvariantsTensorLinearizationMap_mk, hinv, LinearMap.id_apply]
    have ha : ψ.symm (φ a) = A.ρ 1 a := by
      rw [map_one]
      exact ψ.symm_apply_apply a
    obtain ⟨g', hg', hs⟩ := hΘo (S.ρ 1 s) (sec (Θ s)) (by rw [hsec, map_one]; rfl)
    rw [ha]
    exact coinvariants_mk_tmul_single_eq 1 g' _ _ _ (hker g' hg' _) hs
  have h2 : (coinvariantsTensorLinearizationMap e φ hφ Θ hΘ).comp inv = LinearMap.id := by
    refine coinvariantsTensorLinearization_hom_ext fun b t => ?_
    rw [LinearMap.comp_apply, hinv, coinvariantsTensorLinearizationMap_mk, LinearMap.id_apply,
      hsec]
    congr 2
    exact ψ.apply_symm_apply b
  exact ⟨fun x y hxy => by
      have := congrArg inv hxy
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, h1] at this,
    fun y => ⟨inv y, by rw [← LinearMap.comp_apply, h2]; rfl⟩⟩

end Module

section Simplicial

variable {A : Rep.{u} k G} {L : SimplicialObject (Action (Type u) G)} {B : Rep.{u} k H}
  {M : SimplicialObject (Action (Type u) H)}

/-- **Change of group for twisted chains along a surjection.**  Let `e : G →* H` be a surjective
homomorphism, `φ : A ⟶ res e B` a bijective map of representations along `e` and
`θ : L ⟶ M ⋙ Action.res _ e` a map of simplicial sets with group actions along `e` that is
surjective on simplices and whose fibres are permuted transitively by the kernel of `e`.  Then
`twistedChainsMap e φ θ` is an isomorphism from the chains of `L` twisted by `A` onto the chains
of `M` twisted by `B`. -/
theorem isIso_twistedChainsMap_of_orbits (e : G →* H) (he : Function.Surjective e)
    (φ : A ⟶ res e B) (hφ : Function.Bijective φ.hom.toLinearMap)
    (θ : L ⟶ M ⋙ Action.res (Type u) e)
    (hθs : ∀ n : SimplexCategoryᵒᵖ, Function.Surjective (appRes e θ n))
    (hθo : ∀ (n : SimplexCategoryᵒᵖ) (s s' : (L.obj n).V), appRes e θ n s = appRes e θ n s' →
      ∃ g, e g = 1 ∧ (L.obj n).ρ g s = s') :
    IsIso (twistedChainsMap e φ θ) := by
  have : ∀ n, IsIso ((twistedChainsMap e φ θ).f n) := fun n => by
    have h : twistedChainsMapF e φ θ n =
        (LinearEquiv.ofBijective _ (bijective_coinvariantsTensorLinearizationMap_of_orbits e he
          φ.hom.toLinearMap (hom_res_apply e φ) hφ (appRes e θ (op ⦋n⦌))
          (appRes_smul e θ (op ⦋n⦌)) (hθs (op ⦋n⦌)) (hθo (op ⦋n⦌)))).toModuleIso.hom :=
      rfl
    rw [twistedChainsMap_f, h]
    exact Iso.isIso_hom _
  exact HomologicalComplex.Hom.isIso_of_components _

end Simplicial

end Rep

namespace AlgebraicTopology

variable (X : Type u) [TopologicalSpace X]

/-- The singular simplicial set of `X` with the trivial action of the trivial group. -/
noncomputable def singularTrivialAction : SimplicialObject (Action (Type u) PUnit.{u + 1}) where
  obj n := Action.trivial PUnit ((TopCat.toSSet.obj (TopCat.of X)).obj n)
  map f := ⟨(TopCat.toSSet.obj (TopCat.of X)).map f, fun _ => rfl⟩
  map_id n := Action.Hom.ext ((TopCat.toSSet.obj (TopCat.of X)).map_id n)
  map_comp f g := Action.Hom.ext ((TopCat.toSSet.obj (TopCat.of X)).map_comp f g)

variable {X} (x₀ : X)

/-- Forgetting the path classes, as a map from the lifted singular simplices of `(X, x₀)` with
the deck transformations to the singular simplices of `X` with the trivial action of the
trivial group. -/
noncomputable def liftedSimplicesToSingular :
    liftedSimplicesAction X x₀ ⟶ singularTrivialAction X ⋙
      Action.res (Type u) (1 : FundamentalGroup X x₀ →* PUnit.{u + 1}) where
  app n := ⟨↾(fun s : LiftedSimplex X x₀ n => s.simplex), fun _ => rfl⟩
  naturality _ _ _ := rfl

/-- In a path connected space every singular simplex has a lift. -/
theorem surjective_liftedSimplex_simplex [PathConnectedSpace X] (n : SimplexCategoryᵒᵖ) :
    Function.Surjective (fun s : LiftedSimplex X x₀ n => s.simplex) :=
  fun σ => ⟨⟨σ, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)⟩, rfl⟩

/-- Two lifts of a singular simplex differ by a deck transformation. -/
theorem exists_smul_eq_of_simplex_eq {n : SimplexCategoryᵒᵖ} (s s' : LiftedSimplex X x₀ n)
    (h : s.simplex = s'.simplex) : ∃ g : FundamentalGroup X x₀, g • s = s' := by
  obtain ⟨σ, c⟩ := s
  obtain ⟨σ', c'⟩ := s'
  obtain rfl : σ = σ' := h
  refine ⟨FundamentalGroup.fromPath (c.trans c'.symm), congrArg (Sigma.mk σ) ?_⟩
  change (c.trans c'.symm).symm.trans c = c'
  have hc : c = (c.trans c'.symm).trans c' := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  calc (c.trans c'.symm).symm.trans c
      = (c.trans c'.symm).symm.trans ((c.trans c'.symm).trans c') := by rw [← hc]
    _ = ((c.trans c'.symm).symm.trans (c.trans c'.symm)).trans c' :=
        (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
    _ = c' := by
        rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

variable (k : Type u) [CommRing k]

/-- The identity of a module `V`, from the trivial representation of a group `G` on `V` to the
restriction of the trivial representation of the trivial group. -/
noncomputable def trivialToResTrivial (G : Type u) [Group G] (V : Type u) [AddCommGroup V]
    [Module k V] :
    Rep.trivial k G V ⟶ Rep.res (1 : G →* PUnit.{u + 1}) (Rep.trivial k PUnit.{u + 1} V) :=
  𝟙 (Rep.trivial k G V)

/-- The map of complexes from the chains of `X` twisted by the trivial representation on `V`
to the chains of the singular simplices twisted by the trivial group: the class of
`v ⊗ (σ, c)` goes to the class of `v ⊗ σ`. -/
noncomputable def trivialTwistedChainsMap (V : Type u) [AddCommGroup V] [Module k V] :
    Rep.twistedChains (Rep.trivial k (FundamentalGroup X x₀) V) (liftedSimplicesAction X x₀) ⟶
      Rep.twistedChains (Rep.trivial k PUnit.{u + 1} V) (singularTrivialAction X) :=
  Rep.twistedChainsMap (1 : FundamentalGroup X x₀ →* PUnit.{u + 1})
    (trivialToResTrivial k (FundamentalGroup X x₀) V) (liftedSimplicesToSingular x₀)

/-- For a path connected space the map `trivialTwistedChainsMap` is an isomorphism: every
singular simplex has a lift, and the lifts of one simplex form an orbit of the fundamental
group. -/
theorem isIso_trivialTwistedChainsMap [PathConnectedSpace X] (V : Type u) [AddCommGroup V]
    [Module k V] : IsIso (trivialTwistedChainsMap x₀ k V) :=
  Rep.isIso_twistedChainsMap_of_orbits (1 : FundamentalGroup X x₀ →* PUnit.{u + 1})
    (fun _ => ⟨1, rfl⟩) (trivialToResTrivial k (FundamentalGroup X x₀) V) Function.bijective_id
    (liftedSimplicesToSingular x₀) (fun n => surjective_liftedSimplex_simplex x₀ n)
    (fun n s s' h => by
      obtain ⟨g, hg⟩ := exists_smul_eq_of_simplex_eq x₀ s s' h
      exact ⟨g, rfl, hg⟩)

/-- The isomorphism of complexes of `isIso_trivialTwistedChainsMap`. -/
noncomputable def trivialTwistedChainsIsoSingularTrivial [PathConnectedSpace X] (V : Type u)
    [AddCommGroup V] [Module k V] :
    Rep.twistedChains (Rep.trivial k (FundamentalGroup X x₀) V) (liftedSimplicesAction X x₀) ≅
      Rep.twistedChains (Rep.trivial k PUnit.{u + 1} V) (singularTrivialAction X) :=
  haveI := isIso_trivialTwistedChainsMap x₀ k V
  asIso (trivialTwistedChainsMap x₀ k V)

/-- For a path connected space `X`, the chain complex of `X` twisted by the trivial
representation of its fundamental group on a module `V` is the singular chain complex of `X`
with coefficients in `V`: the class of `v ⊗ (σ, c)` goes to the chain `v · σ`. -/
noncomputable def trivialTwistedChainsIso [PathConnectedSpace X] (V : Type u) [AddCommGroup V]
    [Module k V] :
    (universalCoverChains k X x₀).coinvariantsTensorObj
        (Rep.trivial k (FundamentalGroup X x₀) V) ≅
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k V)).obj
        (TopCat.of X) :=
  trivialTwistedChainsIsoSingularTrivial x₀ k V ≪≫
    (Rep.chainComplexIsoTwistedChains (Rep.trivial k PUnit.{u + 1} V)
      (singularTrivialAction X)).symm

/-- **Trivial coefficients give ordinary homology.**  For a path connected space `X`, the
homology of `X` twisted by the trivial representation of its fundamental group on a module `V`
is the singular homology of `X` with coefficients in `V`. -/
noncomputable def trivialTwistedHomologyIso [PathConnectedSpace X] (V : Type u) [AddCommGroup V]
    [Module k V] (n : ℕ) :
    ((universalCoverChains k X x₀).coinvariantsTensorObj
        (Rep.trivial k (FundamentalGroup X x₀) V)).homology n ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj (TopCat.of X) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (trivialTwistedChainsIso x₀ k V)

end AlgebraicTopology
