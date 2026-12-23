/-
Change of group for the chains of a simplicial set with a group action twisted by a
representation.
-/
import Canon.Lemmas.TwistedAlexander.TrivialGroup

/-!
# Change of group for twisted chains

Let `L` be a simplicial set with an action of a group `G` and `A` a representation of `G` over
a commutative ring `k`; `Rep.twistedChains A L` is the complex of the coinvariants
`(A ⊗ k[L_n])_G`.  This file makes the complex functorial in all three of `G`, `A` and `L` at
once.

* `Rep.coinvariantsTensorLinearizationMap e φ hφ Θ hΘ`: for a homomorphism `e : G →* H`, a
  linear map `φ` from a representation `A` of `G` to a representation `B` of `H` and a map `Θ`
  from a `G`-set `S` to an `H`-set `T`, both compatible with the actions along `e`, the linear
  map `(A ⊗ k[S])_G → (B ⊗ k[T])_H` sending the class of `a ⊗ s` to the class of `φ a ⊗ Θ s`.
  It is a linear equivalence when `e`, `φ` and `Θ` are bijective
  (`Rep.coinvariantsTensorLinearizationEquiv`).
* `Rep.twistedChainsMap e φ θ`: the induced map of complexes
  `Rep.twistedChains A L ⟶ Rep.twistedChains B M`, for `φ : A ⟶ Rep.res e B` and a map of
  simplicial sets with group actions `θ : L ⟶ M ⋙ Action.res _ e`.
* `Rep.isIso_twistedChainsMap`: it is an isomorphism when `e`, `φ` and all components of `θ`
  are bijective.

This is how the twisted chains of a space are compared under a change of base point, under a
homeomorphism, and with the equivariant chains of a covering space.
-/

universe u

open CategoryTheory Limits Simplicial Opposite TensorProduct

namespace Rep

variable {k G H : Type u} [CommRing k] [Group G] [Group H]

section Module

variable {A : Rep.{u} k G} {B : Rep.{u} k H} {S : Action (Type u) G} {T : Action (Type u) H}

/-- The linear map `(A ⊗ k[S])_G → (B ⊗ k[T])_H` sending the class of `a ⊗ s` to the class of
`φ a ⊗ Θ s`, for a homomorphism of groups `e : G →* H`, a linear map `φ : A → B` and a map
`Θ : S → T` that are compatible with the actions along `e`. -/
noncomputable def coinvariantsTensorLinearizationMap (e : G →* H) (φ : A.V →ₗ[k] B.V)
    (hφ : ∀ g a, φ (A.ρ g a) = B.ρ (e g) (φ a)) (Θ : S.V → T.V)
    (hΘ : ∀ g s, Θ (S.ρ g s) = T.ρ (e g) (Θ s)) :
    (A.ρ.tprod (Representation.linearize k G S)).Coinvariants →ₗ[k]
      (B.ρ.tprod (Representation.linearize k H T)).Coinvariants :=
  Representation.Coinvariants.lift _
    ((Representation.Coinvariants.mk _).comp
      (TensorProduct.map φ (MonoidAlgebra.mapDomainLinearMap k k Θ)))
    (fun g => by
      ext a s
      change Representation.Coinvariants.mk _ (φ (A.ρ g a) ⊗ₜ[k]
          MonoidAlgebra.mapDomainLinearMap k k Θ
            (Representation.linearize k G S g (MonoidAlgebra.single s 1))) =
        Representation.Coinvariants.mk _ (φ a ⊗ₜ[k]
          MonoidAlgebra.mapDomainLinearMap k k Θ (MonoidAlgebra.single s 1))
      rw [Representation.linearize_single, MonoidAlgebra.mapDomainLinearMap_single,
        MonoidAlgebra.mapDomainLinearMap_single, hφ, hΘ,
        ← Representation.Coinvariants.mk_self_apply _ (e g)
          (φ a ⊗ₜ[k] MonoidAlgebra.single (Θ s) (1 : k))]
      congr 1
      simp)

/-- The map `coinvariantsTensorLinearizationMap` on the class of `a ⊗ s`. -/
@[simp]
theorem coinvariantsTensorLinearizationMap_mk (e : G →* H) (φ : A.V →ₗ[k] B.V)
    (hφ : ∀ g a, φ (A.ρ g a) = B.ρ (e g) (φ a)) (Θ : S.V → T.V)
    (hΘ : ∀ g s, Θ (S.ρ g s) = T.ρ (e g) (Θ s)) (a : A.V) (s : S.V) (r : k) :
    coinvariantsTensorLinearizationMap e φ hφ Θ hΘ
        (Representation.Coinvariants.mk _ (a ⊗ₜ[k] MonoidAlgebra.single s r)) =
      Representation.Coinvariants.mk _ (φ a ⊗ₜ[k] MonoidAlgebra.single (Θ s) r) := by
  unfold coinvariantsTensorLinearizationMap
  rw [Representation.Coinvariants.lift_mk]
  simp

/-- Linear maps out of `(A ⊗ k[S])_G` are equal when they agree on the classes of the `a ⊗ s`.
-/
theorem coinvariantsTensorLinearization_hom_ext {N : Type*} [AddCommGroup N] [Module k N]
    {f g : (A.ρ.tprod (Representation.linearize k G S)).Coinvariants →ₗ[k] N}
    (h : ∀ (a : A.V) (s : S.V), f (Representation.Coinvariants.mk _
      (a ⊗ₜ[k] MonoidAlgebra.single s (1 : k))) = g (Representation.Coinvariants.mk _
      (a ⊗ₜ[k] MonoidAlgebra.single s (1 : k)))) : f = g := by
  refine Representation.Coinvariants.hom_ext ?_
  ext a s
  exact h a s

variable {K : Type u} [Group K] {C : Rep.{u} k K} {U : Action (Type u) K}

/-- The maps `coinvariantsTensorLinearizationMap` compose. -/
theorem coinvariantsTensorLinearizationMap_comp (e : G →* H) (φ : A.V →ₗ[k] B.V)
    (hφ : ∀ g a, φ (A.ρ g a) = B.ρ (e g) (φ a)) (Θ : S.V → T.V)
    (hΘ : ∀ g s, Θ (S.ρ g s) = T.ρ (e g) (Θ s))
    (e' : H →* K) (φ' : B.V →ₗ[k] C.V)
    (hφ' : ∀ g a, φ' (B.ρ g a) = C.ρ (e' g) (φ' a)) (Θ' : T.V → U.V)
    (hΘ' : ∀ g s, Θ' (T.ρ g s) = U.ρ (e' g) (Θ' s)) :
    (coinvariantsTensorLinearizationMap e' φ' hφ' Θ' hΘ').comp
        (coinvariantsTensorLinearizationMap e φ hφ Θ hΘ) =
      coinvariantsTensorLinearizationMap (e'.comp e) (φ'.comp φ)
        (fun g a => by rw [LinearMap.comp_apply, hφ, hφ']; rfl) (Θ' ∘ Θ)
        (fun g s => by rw [Function.comp_apply, hΘ, hΘ']; rfl) := by
  refine coinvariantsTensorLinearization_hom_ext fun a s => ?_
  simp

/-- The map `coinvariantsTensorLinearizationMap` of identity maps is the identity. -/
theorem coinvariantsTensorLinearizationMap_eq_id {A : Rep.{u} k G} {S : Action (Type u) G}
    (e : G →* G) (φ : A.V →ₗ[k] A.V)
    (hφ : ∀ g a, φ (A.ρ g a) = A.ρ (e g) (φ a)) (Θ : S.V → S.V)
    (hΘ : ∀ g s, Θ (S.ρ g s) = S.ρ (e g) (Θ s)) (h1 : ∀ a, φ a = a) (h2 : ∀ s, Θ s = s) :
    coinvariantsTensorLinearizationMap e φ hφ Θ hΘ = LinearMap.id := by
  refine coinvariantsTensorLinearization_hom_ext fun a s => ?_
  simp [h1, h2]

/-- The linear equivalence `(A ⊗ k[S])_G ≃ (B ⊗ k[T])_H`, `⟦a ⊗ s⟧ ↦ ⟦φ a ⊗ Θ s⟧`, for an
isomorphism of groups `e`, a linear equivalence `φ` and a bijection `Θ` that are compatible
with the actions. -/
noncomputable def coinvariantsTensorLinearizationEquiv (e : G ≃* H) (φ : A.V ≃ₗ[k] B.V)
    (hφ : ∀ g a, φ (A.ρ g a) = B.ρ (e g) (φ a)) (Θ : S.V ≃ T.V)
    (hΘ : ∀ g s, Θ (S.ρ g s) = T.ρ (e g) (Θ s)) :
    (A.ρ.tprod (Representation.linearize k G S)).Coinvariants ≃ₗ[k]
      (B.ρ.tprod (Representation.linearize k H T)).Coinvariants :=
  have hφ' : ∀ h b, φ.symm (B.ρ h b) = A.ρ (e.symm h) (φ.symm b) := fun h b => by
    rw [LinearEquiv.symm_apply_eq, hφ, e.apply_symm_apply, φ.apply_symm_apply]
  have hΘ' : ∀ h t, Θ.symm (T.ρ h t) = S.ρ (e.symm h) (Θ.symm t) := fun h t => by
    rw [Equiv.symm_apply_eq, hΘ, e.apply_symm_apply, Θ.apply_symm_apply]
  LinearEquiv.ofLinearMap
    (coinvariantsTensorLinearizationMap e.toMonoidHom φ.toLinearMap hφ Θ hΘ)
    (coinvariantsTensorLinearizationMap e.symm.toMonoidHom φ.symm.toLinearMap hφ' Θ.symm hΘ')
    ((coinvariantsTensorLinearizationMap_comp _ _ _ _ _ _ _ _ _ _).trans
      (coinvariantsTensorLinearizationMap_eq_id _ _ _ _ _ (fun b => φ.apply_symm_apply b)
        (fun t => Θ.apply_symm_apply t)))
    ((coinvariantsTensorLinearizationMap_comp _ _ _ _ _ _ _ _ _ _).trans
      (coinvariantsTensorLinearizationMap_eq_id _ _ _ _ _ (fun a => φ.symm_apply_apply a)
        (fun s => Θ.symm_apply_apply s)))

/-- The equivalence `coinvariantsTensorLinearizationEquiv` on the class of `a ⊗ s`. -/
@[simp]
theorem coinvariantsTensorLinearizationEquiv_mk (e : G ≃* H) (φ : A.V ≃ₗ[k] B.V)
    (hφ : ∀ g a, φ (A.ρ g a) = B.ρ (e g) (φ a)) (Θ : S.V ≃ T.V)
    (hΘ : ∀ g s, Θ (S.ρ g s) = T.ρ (e g) (Θ s)) (a : A.V) (s : S.V) (r : k) :
    coinvariantsTensorLinearizationEquiv e φ hφ Θ hΘ
        (Representation.Coinvariants.mk _ (a ⊗ₜ[k] MonoidAlgebra.single s r)) =
      Representation.Coinvariants.mk _ (φ a ⊗ₜ[k] MonoidAlgebra.single (Θ s) r) :=
  coinvariantsTensorLinearizationMap_mk e.toMonoidHom φ.toLinearMap hφ Θ hΘ a s r

end Module

section Simplicial

variable {A : Rep.{u} k G} {L : SimplicialObject (Action (Type u) G)}

/-- Morphisms out of the twisted `n`-chains `(A ⊗ k[L_n])_G` are equal when they agree on the
classes of the `a ⊗ x`. -/
theorem twistedChains_hom_ext {n : ℕ} {N : ModuleCat.{u} k}
    {f g : (twistedChains A L).X n ⟶ N}
    (h : ∀ x : (L.obj (op ⦋n⦌)).V, twistedChainsι A L n x ≫ f = twistedChainsι A L n x ≫ g) :
    f = g := by
  refine ModuleCat.hom_ext (coinvariantsTensorLinearization_hom_ext fun a s => ?_)
  exact congrArg (fun m : ModuleCat.of k A.V ⟶ N => m.hom a) (h s)

variable {B : Rep.{u} k H} {M : SimplicialObject (Action (Type u) H)}

/-- A morphism `φ : A ⟶ res e B` intertwines the actions along `e`. -/
theorem hom_res_apply (e : G →* H) (φ : A ⟶ res e B) (g : G) (a : A.V) :
    φ.hom.toLinearMap (A.ρ g a) = B.ρ (e g) (φ.hom.toLinearMap a) :=
  congrArg (fun l : A.V →ₗ[k] B.V => l a) (φ.hom.isIntertwining' g)

/-- The map on `n`-simplices under a morphism of simplicial sets with group actions
`θ : L ⟶ M ⋙ Action.res _ e` along a homomorphism `e`. -/
def appRes (e : G →* H) (θ : L ⟶ M ⋙ Action.res (Type u) e) (n : SimplexCategoryᵒᵖ) :
    (L.obj n).V → (M.obj n).V :=
  fun x => (θ.app n).hom x

/-- A morphism of simplicial `G`-sets `θ : L ⟶ M ⋙ Action.res _ e` intertwines the actions
along `e`. -/
theorem appRes_smul (e : G →* H) (θ : L ⟶ M ⋙ Action.res (Type u) e)
    (n : SimplexCategoryᵒᵖ) (g : G) (x : (L.obj n).V) :
    appRes e θ n ((L.obj n).ρ g x) = (M.obj n).ρ (e g) (appRes e θ n x) :=
  congr($((θ.app n).comm g) x)

/-- A morphism of simplicial `G`-sets `θ : L ⟶ M ⋙ Action.res _ e` commutes with the simplicial
operators. -/
theorem appRes_map (e : G →* H) (θ : L ⟶ M ⋙ Action.res (Type u) e)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (x : (L.obj n).V) :
    appRes e θ m ((L.map f).hom x) = (M.map f).hom (appRes e θ n x) :=
  congr($((congrArg Action.Hom.hom (θ.naturality f))) x)

/-- The component in degree `n` of `twistedChainsMap`. -/
noncomputable def twistedChainsMapF (e : G →* H) (φ : A ⟶ res e B)
    (θ : L ⟶ M ⋙ Action.res (Type u) e) (n : ℕ) :
    (twistedChains A L).X n ⟶ (twistedChains B M).X n :=
  ModuleCat.ofHom (coinvariantsTensorLinearizationMap e φ.hom.toLinearMap (hom_res_apply e φ)
    (appRes e θ (op ⦋n⦌)) (appRes_smul e θ (op ⦋n⦌)))

/-- On the class of `a ⊗ x` the map `twistedChainsMapF` is `⟦a ⊗ x⟧ ↦ ⟦φ a ⊗ θ x⟧`. -/
@[reassoc]
theorem twistedChainsι_twistedChainsMapF (e : G →* H) (φ : A ⟶ res e B)
    (θ : L ⟶ M ⋙ Action.res (Type u) e) (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) :
    twistedChainsι A L n x ≫ twistedChainsMapF e φ θ n =
      ModuleCat.ofHom φ.hom.toLinearMap ≫ twistedChainsι B M n (appRes e θ (op ⦋n⦌) x) := by
  ext a
  exact coinvariantsTensorLinearizationMap_mk e φ.hom.toLinearMap (hom_res_apply e φ)
    (appRes e θ (op ⦋n⦌)) (appRes_smul e θ (op ⦋n⦌)) a x 1

/-- **Change of group for twisted chains.**  Let `e : G →* H` be a homomorphism of groups,
`φ : A ⟶ res e B` a map of representations along `e` and `θ : L ⟶ M ⋙ Action.res _ e` a map
of simplicial sets with group actions along `e`.  They induce a map from the chains of `L`
twisted by `A` to the chains of `M` twisted by `B`, which sends the class of `a ⊗ x` to the
class of `φ a ⊗ θ x`. -/
noncomputable def twistedChainsMap (e : G →* H) (φ : A ⟶ res e B)
    (θ : L ⟶ M ⋙ Action.res (Type u) e) : twistedChains A L ⟶ twistedChains B M where
  f n := twistedChainsMapF e φ θ n
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine twistedChains_hom_ext fun x => ?_
    have hR : twistedChainsι A L (j + 1) x ≫ (twistedChains A L).d (j + 1) j ≫
        twistedChainsMapF e φ θ j =
        (∑ i : Fin (j + 2), (-1 : ℤ) ^ (i : ℕ) • twistedChainsι A L j ((L.δ i).hom x)) ≫
          twistedChainsMapF e φ θ j := by
      rw [← Category.assoc, twistedChainsι_d]
    rw [twistedChainsι_twistedChainsMapF_assoc, twistedChainsι_d, hR,
      Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, twistedChainsι_twistedChainsMapF]
    have hx : appRes e θ (op ⦋j⦌) ((L.δ i).hom x) = (M.δ i).hom (appRes e θ (op ⦋j + 1⦌) x) :=
      appRes_map e θ (SimplexCategory.δ i).op x
    rw [hx]

/-- The component in degree `n` of `twistedChainsMap` is the class map of the underlying linear
map. -/
theorem twistedChainsMap_f (e : G →* H) (φ : A ⟶ res e B)
    (θ : L ⟶ M ⋙ Action.res (Type u) e) (n : ℕ) :
    (twistedChainsMap e φ θ).f n = twistedChainsMapF e φ θ n :=
  rfl

/-- **Change of group for twisted chains along isomorphisms.**  If the homomorphism of groups,
the map of representations and the maps of simplices are bijective, then `twistedChainsMap` is
an isomorphism of complexes. -/
theorem isIso_twistedChainsMap (e : G →* H) (he : Function.Bijective e) (φ : A ⟶ res e B)
    (hφ : Function.Bijective φ.hom.toLinearMap) (θ : L ⟶ M ⋙ Action.res (Type u) e)
    (hθ : ∀ n : SimplexCategoryᵒᵖ, Function.Bijective (appRes e θ n)) :
    IsIso (twistedChainsMap e φ θ) := by
  have : ∀ n, IsIso ((twistedChainsMap e φ θ).f n) := fun n => by
    have h : twistedChainsMapF e φ θ n =
        (coinvariantsTensorLinearizationEquiv (MulEquiv.ofBijective e he)
          (LinearEquiv.ofBijective φ.hom.toLinearMap hφ) (hom_res_apply e φ)
          (Equiv.ofBijective (appRes e θ (op ⦋n⦌)) (hθ (op ⦋n⦌)))
          (appRes_smul e θ (op ⦋n⦌))).toModuleIso.hom :=
      rfl
    rw [twistedChainsMap_f, h]
    exact Iso.isIso_hom _
  exact HomologicalComplex.Hom.isIso_of_components _

end Simplicial

end Rep
