/-
The chain complex of the universal cover of a space covered by a contractible space is exact in
positive degrees: twisted homology of an aspherical space is group homology in every degree.
-/
import Canon.Lemmas.TwistedAlexander.LiftedCovering
import Canon.Lemmas.TwistedAlexander.LiftedResolution
import Canon.Lemmas.TwistedAlexander.TrivialGroup
import Canon.Lemmas.SingularHomology.Basic

/-!
# Twisted homology of aspherical spaces

Let `L` be a simplicial set with an action of a group `G`.  Forgetting the action, the complex of
representations `k[L_n]` is the chain complex of the simplicial set under `L` with coefficients
in `k`, in Mathlib's form with coproducts (`Rep.chainComplexIsoLinearizationChains`).

For a covering map `p : E → X` with `E` simply connected, the lifted simplices of `(X, p e₀)` are
the singular simplices of `E` (`AlgebraicTopology.singularIsoLiftedSimplices`).  Hence, if `E` is
contractible, the chain complex `universalCoverChains k X (p e₀)` is exact in positive degrees
(`AlgebraicTopology.exactAt_succ_universalCoverChains_of_isCoveringMap`); being a complex of
projective representations that resolves the trivial one, it computes group homology: the
homology of `X` with coefficients twisted by a representation `A` of the fundamental group is the
group homology of the fundamental group with coefficients in `A`, in every degree
(`AlgebraicTopology.groupHomologyIsoUniversalCoverHomologyOfContractible`).  This applies to the
circle, to tori and to every space covered by a Euclidean space.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] (L : SimplicialObject (Action (Type u) G))

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the chain complex of representations `k[L_n]` of a simplicial `G`-set
`L` sends a simplex to the alternating sum of its faces. -/
lemma alternatingFaceMapComplex_linearization_d_single (n : ℕ) (x : (L.obj (op ⦋n + 1⦌)).V)
    (r : k) :
    (((AlgebraicTopology.alternatingFaceMapComplex _).obj (L ⋙ linearization k G)).d
        (n + 1) n).hom (MonoidAlgebra.single x r) =
      ∑ i : Fin (n + 2), MonoidAlgebra.single ((L.δ i).hom x) ((-1 : k) ^ (i : ℕ) * r) := by
  simp [SimplicialObject.δ,
    ← Int.cast_smul_eq_zsmul k ((-1) ^ _ : ℤ), ← Rep.ofHom_smul, ← Rep.ofHom_sum,
    Representation.IntertwiningMap.sum_apply, Representation.IntertwiningMap.smul_apply,
    (Representation.linearizeMap_single), smul_eq_mul]

/-- The chain complex of `k`-modules under the complex of representations `k[L_n]` of a
simplicial `G`-set `L`. -/
abbrev linearizationChains : ChainComplex (ModuleCat.{u} k) ℕ :=
  ((forget₂ (Rep k G) (ModuleCat k)).mapHomologicalComplex _).obj
    ((AlgebraicTopology.alternatingFaceMapComplex _).obj (L ⋙ linearization k G))

/-- The map `k ⟶ k[L_n]`, `r ↦ r · x`, for an `n`-simplex `x` of `L`. -/
def linearizationChainsι (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) :
    ModuleCat.of k k ⟶ (linearizationChains (k := k) L).X n :=
  ModuleCat.ofHom (MonoidAlgebra.lsingle x)

/-- The boundary of a simplex in the complex of free `k`-modules on the simplices of `L` is the
alternating sum of its faces. -/
lemma linearizationChainsι_d (n : ℕ) (x : (L.obj (op ⦋n + 1⦌)).V) :
    linearizationChainsι (k := k) L (n + 1) x ≫ (linearizationChains L).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • linearizationChainsι L n ((L.δ i).hom x) := by
  ext
  refine (alternatingFaceMapComplex_linearization_d_single (k := k) L n x 1).trans ?_
  simp only [mul_one, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
    LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (-1 : ℤ) ^ (i : ℕ) • MonoidAlgebra.single ((L.δ i).hom x) (1 : k)
  rw [← Int.cast_smul_eq_zsmul k, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  simp

/-- The component on `n`-chains of the map from the chains of the simplicial set under `L`
with coefficients in `k` to the free `k`-modules on the simplices of `L`. -/
def chainsToLinearizationChainsF (n : ℕ) :
    ((underlyingSSet L).chainComplex (ModuleCat.of k k)).X n ⟶ (linearizationChains L).X n :=
  Cofan.IsColimit.desc ((underlyingSSet L).isColimitChainComplexXCofan (ModuleCat.of k k) n)
    (fun x => linearizationChainsι L n x)

/-- On the summand of the simplex `x`, the comparison map is `r ↦ r · x`. -/
@[reassoc]
theorem ι_chainsToLinearizationChainsF (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) :
    (underlyingSSet L).ιChainComplex (R := ModuleCat.of k k) (n := n) x ≫
      chainsToLinearizationChainsF L n = linearizationChainsι L n x :=
  Cofan.IsColimit.fac ((underlyingSSet L).isColimitChainComplexXCofan (ModuleCat.of k k) n) _ x

/-- The map of complexes from the chains of the simplicial set under `L` with coefficients in
`k` to the complex of free `k`-modules on the simplices of `L`. -/
def chainsToLinearizationChains :
    (underlyingSSet L).chainComplex (ModuleCat.of k k) ⟶ linearizationChains L where
  f n := chainsToLinearizationChainsF L n
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine SSet.chainComplex_hom_ext fun x => ?_
    have h1 := ι_chainsToLinearizationChainsF_assoc (k := k) L (j + 1) x
      ((linearizationChains L).d (j + 1) j)
    have h2 := linearizationChainsι_d (k := k) L j x
    have h3 : (underlyingSSet L).ιChainComplex (R := ModuleCat.of k k) x ≫
        ((underlyingSSet L).chainComplex (ModuleCat.of k k)).d (j + 1) j ≫
          chainsToLinearizationChainsF L j =
        ∑ i : Fin (j + 2), (-1 : ℤ) ^ (i : ℕ) • linearizationChainsι L j ((L.δ i).hom x) := by
      rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.zsmul_comp]
      congr 1
      exact ι_chainsToLinearizationChainsF L j _
    exact h1.trans (h2.trans h3.symm)

/-- The comparison map on `n`-chains is a linear equivalence. -/
theorem chainsToLinearizationChainsF_eq (n : ℕ) :
    chainsToLinearizationChainsF (k := k) L n =
      ((AlgebraicTopology.sigmaConstLinearEquivFinsupp (L.obj (op ⦋n⦌)).V (ModuleCat.of k k)).trans
        (MonoidAlgebra.coeffLinearEquiv k).symm).toModuleIso.hom := by
  refine SSet.chainComplex_hom_ext fun x => ?_
  refine (ι_chainsToLinearizationChainsF L n x).trans ?_
  ext
  exact congrArg (MonoidAlgebra.coeffLinearEquiv k).symm
    (AlgebraicTopology.sigmaConstLinearEquivFinsupp_ι _ (ModuleCat.of k k) x (1 : k)).symm

/-- The map from the chains of the simplicial set under `L` with coefficients in `k` to the
complex of free `k`-modules on the simplices of `L` is an isomorphism of complexes. -/
theorem isIso_chainsToLinearizationChains : IsIso (chainsToLinearizationChains (k := k) L) := by
  have : ∀ n, IsIso ((chainsToLinearizationChains (k := k) L).f n) := fun n => by
    change IsIso (chainsToLinearizationChainsF L n)
    rw [chainsToLinearizationChainsF_eq]
    exact Iso.isIso_hom _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The complex of `k`-modules under the complex of representations `k[L_n]` of a simplicial
`G`-set `L` is the chain complex of the simplicial set under `L` with coefficients in `k`. -/
def chainComplexIsoLinearizationChains :
    (underlyingSSet L).chainComplex (ModuleCat.of k k) ≅ linearizationChains L :=
  haveI := isIso_chainsToLinearizationChains (k := k) L
  asIso (chainsToLinearizationChains L)

end Rep

namespace AlgebraicTopology

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- The chain complex of the universal cover of a space covered by a contractible space is exact
in positive degrees. -/
theorem exactAt_succ_universalCoverChains_of_isCoveringMap (cov : IsCoveringMap p)
    [ContractibleSpace E] (e₀ : E) (k : Type u) [CommRing k] (n : ℕ) :
    (universalCoverChains k X (p e₀)).ExactAt (n + 1) := by
  have h1 : (((singularChainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)).obj
      (TopCat.of E)).ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k)
      (Nat.succ_ne_zero n) E
  have h2 : (Rep.linearizationChains (k := k) (liftedSimplicesAction X (p e₀))).ExactAt (n + 1) :=
    h1.of_iso ((((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)).mapIso
      (singularIsoLiftedSimplices cov e₀)) ≪≫ Rep.chainComplexIsoLinearizationChains _)
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)] at h2 ⊢
  exact (ShortComplex.exact_map_iff_of_faithful _
    (forget₂ (Rep k (FundamentalGroup X (p e₀))) (ModuleCat k))).1 h2

/-- **Twisted homology of an aspherical space is group homology.**  Let `p : E → X` be a covering
map with `E` contractible and let `x₀ = p e₀`.  Then for every representation `A` of the
fundamental group of `X` at `x₀` and every `i`, the group homology `H_i(π₁(X, x₀), A)` is the
`i`-th homology of `X` with coefficients twisted by `A`. -/
def groupHomologyIsoUniversalCoverHomologyOfContractible (cov : IsCoveringMap p)
    [ContractibleSpace E] (e₀ : E) {x₀ : X} (he : p e₀ = x₀) (k : Type u) [CommRing k]
    (A : Rep.{u} k (FundamentalGroup X x₀)) (i : ℕ) :
    groupHomology A i ≅ ((universalCoverChains k X x₀).coinvariantsTensorObj A).homology i :=
  groupHomologyIsoUniversalCoverHomologyOfExact k
    (fun n => by subst he; exact exactAt_succ_universalCoverChains_of_isCoveringMap cov e₀ k n) A i

end AlgebraicTopology
