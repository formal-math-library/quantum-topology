/-
The chain complex of the universal cover resolves the trivial representation in low degrees:
homology with twisted coefficients in degrees zero and one is group homology.
-/
import Canon.Lemmas.TwistedAlexander.LiftedTriangle
import Canon.Lemmas.GroupHomology.FreeAction
import Canon.Lemmas.GroupHomology.PartialResolution

/-!
# Twisted homology in low degrees is group homology

Let `(X, x₀)` be a pointed space, `π` its fundamental group and `k` a commutative ring.  The
chain complex `universalCoverChains k X x₀` of the universal cover consists of projective
representations of `π`, because the deck transformations act freely on the lifted simplices
(`projective_universalCoverChains_X`).  With the augmentation that sends every lifted point to
`1` (`universalCoverAugmentation`) it is exact in degrees `0` and `1`
(`exact_universalCoverAugmentation`, `exactAt_one_universalCoverChains`): the universal cover is
connected and simply connected.

Hence, for every representation `A` of `π` over `k`, the homology of `X` with coefficients
twisted by `A`, that is, the homology of the complex of coinvariants
`(universalCoverChains k X x₀).coinvariantsTensorObj A`, agrees in degrees `0` and `1` with the
group homology of `π` with coefficients in `A`
(`groupHomologyIsoUniversalCoverHomology`).  This holds for every space; only the path component
of the base point matters.  If moreover the chain complex of the universal cover is exact in all
positive degrees, as for an aspherical space, the two agree in all degrees
(`groupHomologyIsoUniversalCoverHomologyOfExact`).
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- The deck transformations act freely on the lifted simplices. -/
lemma LiftedSimplex.eq_one_of_smul_eq {n : SimplexCategoryᵒᵖ} {g : FundamentalGroup X x₀}
    {s : LiftedSimplex X x₀ n} (h : g • s = s) : g = 1 := by
  obtain ⟨σ, c⟩ := s
  have h2 : (FundamentalGroup.toPath g).symm.trans c = c := eq_of_heq (Sigma.mk.inj h).2
  have h3 : (FundamentalGroup.toPath g).symm = Path.Homotopic.Quotient.refl x₀ := by
    have := congrArg (fun d => d.trans c.symm) h2
    simpa [Path.Homotopic.Quotient.trans_assoc] using this
  have h4 := congrArg Path.Homotopic.Quotient.symm h3
  induction g using Quotient.inductionOn with | _ p =>
  rw [show FundamentalGroup.toPath (Quotient.mk _ p : FundamentalGroup X x₀) =
    Path.Homotopic.Quotient.mk p from rfl, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm] at h4
  exact h4

variable (k : Type u) [CommRing k]

/-- The terms of the chain complex of the universal cover are projective representations of the
fundamental group: the deck transformations act freely on the lifted simplices. -/
instance projective_universalCoverChains_X (n : ℕ) :
    Projective ((universalCoverChains k X x₀).X n) :=
  Rep.projective_linearization_of_free k _ _ fun _ _ => LiftedSimplex.eq_one_of_smul_eq

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation is invariant under the deck transformations. -/
lemma liftedAugmentation_ρ (g : FundamentalGroup X x₀)
    (z : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋0⦌))) :
    liftedAugmentation k (((universalCoverChains k X x₀).X 0).ρ g z) = liftedAugmentation k z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single s r =>
    rw [universalCoverChains_ρ_single, liftedAugmentation_single, liftedAugmentation_single]

/-- The augmentation of the chain complex of the universal cover, as a morphism of
representations onto the trivial representation: every lifted point goes to `1`. -/
def universalCoverAugmentation (x₀ : X) :
    (universalCoverChains k X x₀).X 0 ⟶ Rep.trivial k (FundamentalGroup X x₀) k :=
  Rep.ofHom ⟨liftedAugmentation k, fun g => LinearMap.ext fun z => liftedAugmentation_ρ k g z⟩

/-- The augmentation of the chain complex of the universal cover is an epimorphism. -/
instance epi_universalCoverAugmentation : Epi (universalCoverAugmentation k x₀) :=
  (Rep.epi_iff_surjective _).2 fun r =>
    ⟨MonoidAlgebra.single (LiftedSimplex.ofPoint x₀ (Path.Homotopic.Quotient.refl x₀)) r,
      liftedAugmentation_single k _ r⟩

/-- The augmentation vanishes on the boundaries of the lifted paths. -/
lemma d_comp_universalCoverAugmentation :
    (universalCoverChains k X x₀).d 1 0 ≫ universalCoverAugmentation k x₀ = 0 := by
  ext z
  exact liftedAugmentation_liftedBoundary k z

/-- The chain complex of the universal cover is exact at the augmentation: a `0`-chain whose
coefficients sum to zero is a boundary. -/
lemma exact_universalCoverAugmentation :
    (ShortComplex.mk _ _ (d_comp_universalCoverAugmentation k (x₀ := x₀))).Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful _
    (forget₂ (Rep k (FundamentalGroup X x₀)) (ModuleCat k)), ShortComplex.moduleCat_exact_iff]
  exact fun z hz => exists_liftedBoundary_eq_of_liftedAugmentation_eq_zero k z hz

/-- The chain complex of the universal cover is exact in degree `1`: a `1`-chain with zero
boundary is a boundary. -/
lemma exactAt_one_universalCoverChains : (universalCoverChains k X x₀).ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ← ShortComplex.exact_map_iff_of_faithful _
      (forget₂ (Rep k (FundamentalGroup X x₀)) (ModuleCat k)), ShortComplex.moduleCat_exact_iff]
  exact fun z hz => exists_liftedBoundary_eq_of_liftedBoundary_eq_zero k z hz

/-- **Twisted homology in degrees `0` and `1` is group homology.**  For a pointed space
`(X, x₀)`, a representation `A` of its fundamental group and `i ≤ 1`, the group homology
`H_i(π₁(X, x₀), A)` is the `i`-th homology of the chain complex of the universal cover tensored
with `A` over the fundamental group, that is, the `i`-th homology of `X` with coefficients
twisted by `A`. -/
def groupHomologyIsoUniversalCoverHomology (A : Rep.{u} k (FundamentalGroup X x₀)) (i : ℕ)
    (hi : i ≤ 1) :
    groupHomology A i ≅ ((universalCoverChains k X x₀).coinvariantsTensorObj A).homology i :=
  groupHomology.isoOfLowExact A _ (universalCoverAugmentation k x₀)
    (d_comp_universalCoverAugmentation k) (exact_universalCoverAugmentation k)
    (exactAt_one_universalCoverChains k) i hi

/-- **Twisted homology of a space with acyclic universal cover is group homology.**  If the
chain complex of the universal cover of `(X, x₀)` is exact in all positive degrees, then for
every representation `A` of the fundamental group and every `i` the group homology
`H_i(π₁(X, x₀), A)` is the `i`-th homology of `X` with coefficients twisted by `A`. -/
def groupHomologyIsoUniversalCoverHomologyOfExact
    (h : ∀ n, (universalCoverChains k X x₀).ExactAt (n + 1))
    (A : Rep.{u} k (FundamentalGroup X x₀)) (i : ℕ) :
    groupHomology A i ≅ ((universalCoverChains k X x₀).coinvariantsTensorObj A).homology i :=
  groupHomology.isoOfExact A _ (universalCoverAugmentation k x₀)
    (d_comp_universalCoverAugmentation k) (exact_universalCoverAugmentation k) h i

end AlgebraicTopology
