/-
Chains of a simplicial set with an action of a group, tensored with a representation: the
comparison with the untwisted chains, an isomorphism for the trivial group.
-/
import Canon.Lemmas.SingularHomology.ChainModule
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Twisted chains of a simplicial set with a group action

Let `L` be a simplicial set with an action of a group `G` and let `A` be a representation of `G`
over a commutative ring `k`.  The chain complex of `L` twisted by `A` has in degree `n` the
coinvariants `(A ⊗ k[L_n])_G` and the alternating sum of the faces as differential
(`Rep.twistedChains`).  When `L` is the simplicial set of singular simplices of the universal
cover of a space and `G` its fundamental group, this complex computes the homology of the space
with coefficients twisted by `A`.

There is a map of complexes from the chains of the simplicial set under `L` with coefficients in
the module of `A`, which sends the chain `a · x` to the class of `a ⊗ x`
(`Rep.chainsToTwistedChains`).  It is the quotient map that forgets down from untwisted to
twisted chains, and it is an isomorphism when the group is trivial
(`Rep.isIso_chainsToTwistedChains`, `Rep.chainComplexIsoTwistedChains`): twisted homology of a
simply connected space is ordinary homology with coefficients.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace Representation.Coinvariants

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- A representation of the trivial group has no coinvariant relations. -/
theorem ker_eq_bot_of_subsingleton [Subsingleton G] : ker ρ = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨⟨g, v⟩, rfl⟩
  obtain rfl : g = 1 := Subsingleton.elim g 1
  change ρ 1 v - v = 0
  rw [map_one]
  exact sub_self v

/-- For the trivial group, the quotient map onto the coinvariants of a representation is a
linear equivalence. -/
noncomputable def mkLinearEquivOfSubsingleton [Subsingleton G] : V ≃ₗ[k] ρ.Coinvariants :=
  LinearEquiv.ofBijective (mk ρ)
    ⟨by
      rw [← LinearMap.ker_eq_bot]
      exact (Submodule.ker_mkQ _).trans (ker_eq_bot_of_subsingleton ρ),
      mk_surjective ρ⟩

/-- The equivalence `mkLinearEquivOfSubsingleton` is the quotient map. -/
theorem mkLinearEquivOfSubsingleton_apply [Subsingleton G] (v : V) :
    mkLinearEquivOfSubsingleton ρ v = mk ρ v :=
  rfl

end Representation.Coinvariants

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)

/-- The map `A ⟶ (A ⊗ k[S])_G`, `a ↦ ⟦a ⊗ s⟧`, for an element `s` of a `G`-set `S`. -/
noncomputable def coinvariantsTensorLinearizationι (S : Action (Type u) G) (s : S.V) :
    ModuleCat.of k A.V ⟶ ((coinvariantsTensor k G).obj A).obj ((linearization k G).obj S) :=
  ModuleCat.ofHom
    ((coinvariantsTensorMk A ((linearization k G).obj S)).flip (MonoidAlgebra.single s 1))

/-- The map `coinvariantsTensorLinearizationι A S s` sends `a` to the class of `a ⊗ s`. -/
theorem coinvariantsTensorLinearizationι_apply (S : Action (Type u) G) (s : S.V) (a : A.V) :
    ModuleCat.Hom.hom (coinvariantsTensorLinearizationι A S s) a =
      Representation.Coinvariants.mk (A.ρ.tprod (Representation.linearize k G S))
        (a ⊗ₜ[k] MonoidAlgebra.single s 1) :=
  rfl

/-- The maps `a ↦ ⟦a ⊗ s⟧` are natural in the `G`-set. -/
theorem coinvariantsTensorLinearizationι_map {S T : Action (Type u) G} (f : S ⟶ T) (s : S.V) :
    coinvariantsTensorLinearizationι A S s ≫
        ((coinvariantsTensor k G).obj A).map ((linearization k G).map f) =
      coinvariantsTensorLinearizationι A T (f.hom s) := by
  ext a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [coinvariantsTensorLinearizationι_apply]
  simp
  rfl

variable (L : SimplicialObject (Action (Type u) G))

/-- The chain complex of a simplicial `G`-set `L` twisted by the representation `A`: in degree
`n` the coinvariants `(A ⊗ k[L_n])_G`, with the alternating sum of the faces as differential. -/
noncomputable abbrev twistedChains : ChainComplex (ModuleCat.{u} k) ℕ :=
  HomologicalComplex.coinvariantsTensorObj A
    ((AlgebraicTopology.alternatingFaceMapComplex _).obj (L ⋙ linearization k G))

/-- The simplicial set under a simplicial `G`-set. -/
abbrev underlyingSSet : SSet.{u} :=
  ((SimplicialObject.whiskering _ _).obj (Action.forget (Type u) G)).obj L

/-- The map `A ⟶ (A ⊗ k[L_n])_G`, `a ↦ ⟦a ⊗ x⟧`, into the twisted `n`-chains, for an
`n`-simplex `x` of `L`. -/
noncomputable def twistedChainsι (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) :
    ModuleCat.of k A.V ⟶ (twistedChains A L).X n :=
  coinvariantsTensorLinearizationι A (L.obj (op ⦋n⦌)) x

/-- The differential of the twisted chains is the alternating sum of the maps induced by the
faces. -/
theorem twistedChains_d (n : ℕ) :
    (twistedChains A L).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((coinvariantsTensor k G).obj A).map ((linearization k G).map (L.δ i)) := by
  rw [Functor.mapHomologicalComplex_obj_d, AlgebraicTopology.alternatingFaceMapComplex_obj_d,
    AlgebraicTopology.AlternatingFaceMapComplex.objD, Functor.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Functor.map_zsmul]
  rfl

/-- The alternating sum of the faces, applied to the class of `a ⊗ x`. -/
theorem coinvariantsTensorLinearizationι_comp_sum (n : ℕ) (x : (L.obj (op ⦋n + 1⦌)).V) :
    coinvariantsTensorLinearizationι A (L.obj (op ⦋n + 1⦌)) x ≫
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          ((coinvariantsTensor k G).obj A).map ((linearization k G).map (L.δ i))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        coinvariantsTensorLinearizationι A (L.obj (op ⦋n⦌)) ((L.δ i).hom x) := by
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_zsmul, coinvariantsTensorLinearizationι_map]

/-- The differential of the twisted chains sends the class of `a ⊗ x` to the alternating sum of
the classes of `a ⊗ (i-th face of x)`. -/
theorem twistedChainsι_d (n : ℕ) (x : (L.obj (op ⦋n + 1⦌)).V) :
    twistedChainsι A L (n + 1) x ≫ (twistedChains A L).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • twistedChainsι A L n ((L.δ i).hom x) :=
  (congrArg (fun d => twistedChainsι A L (n + 1) x ≫ d) (twistedChains_d A L n)).trans
    (coinvariantsTensorLinearizationι_comp_sum A L n x)

/-- The component on `n`-chains of the map from the chains of the simplicial set under `L`, with
coefficients in the module of `A`, to the twisted chains: `a · x ↦ ⟦a ⊗ x⟧`. -/
noncomputable def chainsToTwistedChainsF (n : ℕ) :
    ((underlyingSSet L).chainComplex (ModuleCat.of k A.V)).X n ⟶ (twistedChains A L).X n :=
  Cofan.IsColimit.desc ((underlyingSSet L).isColimitChainComplexXCofan (ModuleCat.of k A.V) n)
    (fun x => twistedChainsι A L n x)

/-- On the summand of the simplex `x`, the comparison map is `a ↦ ⟦a ⊗ x⟧`. -/
@[reassoc]
theorem ι_chainsToTwistedChainsF (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) :
    (underlyingSSet L).ιChainComplex (R := ModuleCat.of k A.V) (n := n) x ≫
      chainsToTwistedChainsF A L n = twistedChainsι A L n x :=
  Cofan.IsColimit.fac ((underlyingSSet L).isColimitChainComplexXCofan (ModuleCat.of k A.V) n) _ x

/-- The map of complexes from the chains of the simplicial set under `L`, with coefficients in
the module of `A`, to the chains of `L` twisted by `A`: the chain `a · x` goes to the class of
`a ⊗ x` in `(A ⊗ k[L_n])_G`. -/
noncomputable def chainsToTwistedChains :
    (underlyingSSet L).chainComplex (ModuleCat.of k A.V) ⟶ twistedChains A L where
  f n := chainsToTwistedChainsF A L n
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine SSet.chainComplex_hom_ext fun x => ?_
    have h1 := ι_chainsToTwistedChainsF_assoc A L (j + 1) x ((twistedChains A L).d (j + 1) j)
    have h2 := twistedChainsι_d A L j x
    have h3 : (underlyingSSet L).ιChainComplex (R := ModuleCat.of k A.V) x ≫
        ((underlyingSSet L).chainComplex (ModuleCat.of k A.V)).d (j + 1) j ≫
          chainsToTwistedChainsF A L j =
        ∑ i : Fin (j + 2), (-1 : ℤ) ^ (i : ℕ) • twistedChainsι A L j ((L.δ i).hom x) := by
      rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.zsmul_comp]
      congr 1
      exact ι_chainsToTwistedChainsF A L j _
    exact h1.trans (h2.trans h3.symm)

open Classical in
/-- For the trivial group and a `G`-set `S`, the sum of copies of `A` indexed by `S` is the
module of coinvariants of `A ⊗ k[S]`: the copy of `A` at `s` is sent by `a ↦ ⟦a ⊗ s⟧`. -/
noncomputable def sigmaLinearEquivCoinvariantsTensor [Subsingleton G] (S : Action (Type u) G) :
    (∐ fun _ : S.V => ModuleCat.of k A.V : ModuleCat.{u} k) ≃ₗ[k]
      (A.ρ.tprod (Representation.linearize k G S)).Coinvariants :=
  (AlgebraicTopology.sigmaConstLinearEquivFinsupp S.V (ModuleCat.of k A.V)).trans <|
    (TensorProduct.finsuppScalarRight k k A.V S.V).symm.trans <|
      (TensorProduct.congr (LinearEquiv.refl k A.V) (MonoidAlgebra.coeffLinearEquiv k).symm).trans <|
        Representation.Coinvariants.mkLinearEquivOfSubsingleton _

open Classical in
/-- The equivalence `sigmaLinearEquivCoinvariantsTensor` on the copy of `A` at `s`. -/
theorem sigmaLinearEquivCoinvariantsTensor_ι [Subsingleton G] (S : Action (Type u) G) (s : S.V)
    (a : A.V) :
    sigmaLinearEquivCoinvariantsTensor A S
        ((Sigma.ι (fun _ : S.V => ModuleCat.of k A.V) s).hom a) =
      Representation.Coinvariants.mk (A.ρ.tprod (Representation.linearize k G S))
        (a ⊗ₜ[k] MonoidAlgebra.single s 1) := by
  unfold sigmaLinearEquivCoinvariantsTensor
  simp only [LinearEquiv.trans_apply]
  rw [AlgebraicTopology.sigmaConstLinearEquivFinsupp_ι]
  have h : (TensorProduct.finsuppScalarRight k k A.V S.V).symm (Finsupp.single s a) =
      a ⊗ₜ[k] Finsupp.single s (1 : k) := by
    rw [LinearEquiv.symm_apply_eq, TensorProduct.finsuppScalarRight_apply_tmul,
      Finsupp.sum_single_index (by simp), one_smul]
  rw [h, TensorProduct.congr_tmul]
  rfl

/-- For the trivial group, the comparison map on `n`-chains is the linear equivalence
`sigmaLinearEquivCoinvariantsTensor`. -/
theorem chainsToTwistedChainsF_eq [Subsingleton G] (n : ℕ) :
    chainsToTwistedChainsF A L n =
      (sigmaLinearEquivCoinvariantsTensor A (L.obj (op ⦋n⦌))).toModuleIso.hom := by
  refine SSet.chainComplex_hom_ext fun x => ?_
  refine (ι_chainsToTwistedChainsF A L n x).trans ?_
  ext a
  exact (sigmaLinearEquivCoinvariantsTensor_ι A _ x a).symm

/-- For the trivial group, the map from the chains with coefficients in `A` to the chains
twisted by `A` is an isomorphism of complexes. -/
theorem isIso_chainsToTwistedChains [Subsingleton G] : IsIso (chainsToTwistedChains A L) := by
  have : ∀ n, IsIso ((chainsToTwistedChains A L).f n) := fun n => by
    change IsIso (chainsToTwistedChainsF A L n)
    rw [chainsToTwistedChainsF_eq]
    exact Iso.isIso_hom _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- For the trivial group, the chain complex of a simplicial set `L` twisted by `A` is its chain
complex with coefficients in the module of `A`. -/
noncomputable def chainComplexIsoTwistedChains [Subsingleton G] :
    (underlyingSSet L).chainComplex (ModuleCat.of k A.V) ≅ twistedChains A L :=
  haveI := isIso_chainsToTwistedChains A L
  asIso (chainsToTwistedChains A L)

end Rep
