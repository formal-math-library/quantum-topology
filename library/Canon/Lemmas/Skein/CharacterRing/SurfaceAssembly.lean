/-
The skein algebra of a surface at `A = -1` and the invariant functions on the representation
variety of its fundamental group: the algebra that leads from reducedness to the isomorphism.
-/
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.CharacterVariety.SkeinCharRingInjective
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Skein.ChebyshevFrobenius.ShadowGroupSkein

/-!
# The skein algebra of a surface and the invariant ring, given reducedness

Let `F` be a compact connected oriented surface and `π = π₁(F, x)`.  If the skein algebra of the
group `π` over `ℂ` has no nilpotent element other than `0`, then

* it is isomorphic to the ring of conjugation-invariant regular functions on the set of
  representations of `π` in `SL₂(ℂ)`, the class of `g` going to the trace function of `g`;
* the Kauffman bracket skein algebra of `F` over `ℂ` at `A = -1` is isomorphic to the same
  ring, a framed link with `k` components going to `(-1) ^ k` times the product of the trace
  functions of the elements of `π` represented by the projections of its core curves.

## Main results

* `CharacterVariety.GroupSkeinAlgebra.exists_algEquiv_invariantRing_of_isReduced`: the first
  isomorphism, for every finitely generated group.
* `FundamentalGroup.RepresentsLoop.fstMulEquiv_symm`: an element of `π₁(F, x)` representing the
  projection of a loop of `F × ℝ` corresponds to an element of `π₁(F × ℝ, (x, 0))` representing
  the loop.
* `Skein.exists_algEquiv_invariantRing_of_isReduced`: the two isomorphisms for a surface.
-/

open scoped Manifold ContDiff

namespace CharacterVariety.GroupSkeinAlgebra

open Matrix

/-- **The skein algebra of a group and the invariant functions.**  If the skein algebra over `ℂ`
of a finitely generated group `G` is reduced, it is isomorphic to the ring of
conjugation-invariant regular functions on the set of representations of `G` in `SL₂(ℂ)`, the
class of `g` going to the trace function of `g`: it is the universal character ring
(Przytycki–Sikora), whose evaluation at the representations is onto the invariant functions
with the nilradical as its kernel. -/
theorem exists_algEquiv_invariantRing_of_isReduced (G : Type*) [Group G] [Group.FG G]
    [IsReduced (GroupSkeinAlgebra ℂ G)] :
    ∃ φ : GroupSkeinAlgebra ℂ G ≃ₐ[ℂ] invariantRing G,
      ∀ g : G, (φ (of ℂ g) : (G →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) =
        traceFun SpecialLinearGroup.coeMonoidHom g := by
  have hred : IsReduced (CharRing ℂ G) :=
    isReduced_of_injective (equivCharRing ℂ G).symm (equivCharRing ℂ G).symm.injective
  have hinj : Function.Injective (charRingToInvariantRing G) := by
    rw [← RingHom.coe_coe, RingHom.injective_iff_ker_eq_bot]
    exact (ker_charRingToInvariantRing (G := G)).trans (nilradical_eq_zero _)
  refine ⟨(equivCharRing ℂ G).trans
    (AlgEquiv.ofBijective (charRingToInvariantRing G) ⟨hinj, charRingToInvariantRing_surjective⟩),
    fun g => ?_⟩
  rw [AlgEquiv.trans_apply, equivCharRing_of]
  exact charRingToInvariantRing_tr g

end CharacterVariety.GroupSkeinAlgebra

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- An element of the fundamental group of `X` which represents the projection of a free loop
of `X × ℝ` corresponds, under the isomorphism induced by the projection, to an element of the
fundamental group of `X × ℝ` which represents the loop: the loop is freely homotopic to its
projection, placed at height `0`. -/
theorem RepresentsLoop.fstMulEquiv_symm [SimplyConnectedSpace ℝ] {x : X}
    {g : FundamentalGroup X x} {c : C(Circle, X × ℝ)}
    (h : RepresentsLoop g (ContinuousMap.fst.comp c)) :
    RepresentsLoop ((fstMulEquiv x (0 : ℝ)).symm g) c := by
  rw [fstMulEquiv_symm_apply]
  refine (h.map (sliceLeft (0 : ℝ))).of_homotopic ⟨?_⟩
  exact
    { toFun := fun p => ((c p.2).1, (p.1 : ℝ) * (c p.2).2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp [sliceLeft]
      map_one_left := fun z => by simp }

end FundamentalGroup

namespace Skein

open CharacterVariety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]

/-- **The skein algebra of a surface and the invariant ring, given reducedness.**  Let `F` be a
compact connected oriented surface such that the skein algebra over `ℂ` of the group
`π₁(F, x)` is reduced.  Then that algebra is isomorphic to the ring of conjugation-invariant
regular functions on the set of representations of `π₁(F, x)` in `SL₂(ℂ)`, the class of `g`
going to the trace function of `g`; and there is an isomorphism of algebras from the Kauffman
bracket skein algebra of `F` over `ℂ` at `A = -1` onto the same ring which sends every framed
link of the thickened surface with `k` components, whose core curves project to loops of `F`
representing `γ 0, …, γ (k-1)`, to `(-1) ^ k` times the product of the trace functions of the
`γ i`.

The second isomorphism is the composite of the isomorphism of Przytycki and Sikora for the
3-manifold `F × ℝ` (`Skein.exists_linearEquiv_groupSkeinAlgebra`), which respects the stacking
product, of the isomorphism of `π₁(F × ℝ, (x, 0))` with `π₁(F, x)`, and of the first one. -/
theorem exists_algEquiv_invariantRing_of_isReduced [T2Space F] [CompactSpace F]
    [ConnectedSpace F] (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation J F) (x : F)
    (hred : IsReduced (GroupSkeinAlgebra ℂ (FundamentalGroup F x))) :
    (∃ φ : GroupSkeinAlgebra ℂ (FundamentalGroup F x) ≃ₐ[ℂ]
        invariantRing (FundamentalGroup F x),
      ∀ g : FundamentalGroup F x,
        (φ (GroupSkeinAlgebra.of ℂ g) :
            (FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) =
          traceFun Matrix.SpecialLinearGroup.coeMonoidHom g) ∧
    ∃ ψ : SkeinModule (thickenedOrientation o) ℂ (-1) ≃ₐ[ℂ]
        invariantRing (FundamentalGroup F x),
      ∀ (k : ℕ) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : Fin k → C(Circle, F × ℝ)),
        L.HasCores c → ∀ γ : Fin k → FundamentalGroup F x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) →
          (ψ (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) :
              (FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) =
            (-1) ^ k * ∏ i, traceFun Matrix.SpecialLinearGroup.coeMonoidHom (γ i) := by
  -- the fundamental group of a compact manifold is finitely generated
  have hfg : Group.FG (FundamentalGroup F x) := by
    have : LocallyPathConnectedSpace F :=
      ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J F
    have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
    exact (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners J F).fundamentalGroup_fg x
  obtain ⟨φ, hφ⟩ :=
    GroupSkeinAlgebra.exists_algEquiv_invariantRing_of_isReduced (FundamentalGroup F x)
  refine ⟨⟨φ, hφ⟩, ?_⟩
  -- the isomorphism of the skein algebra of `F` with the skein algebra of the group
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible _
  obtain ⟨e₀, he₀⟩ :=
    exists_linearEquiv_groupSkeinAlgebra (thickenedOrientation o) hE3 (x, (0 : ℝ))
  have hU : SkeinModule.IsUnionAlgebra e₀ :=
    SkeinModule.isUnionAlgebra_of_forall_eq_prod (x, (0 : ℝ))
      (fun g => -GroupSkeinAlgebra.of ℂ g) he₀
  let p : FundamentalGroup (F × ℝ) (x, 0) ≃* FundamentalGroup F x :=
    FundamentalGroup.fstMulEquiv x (0 : ℝ)
  let e₁ : SkeinModule (thickenedOrientation o) ℂ (-1) ≃ₐ[ℂ]
      GroupSkeinAlgebra ℂ (FundamentalGroup (F × ℝ) (x, 0)) :=
    AlgEquiv.ofLinearEquiv e₀ (by rw [SkeinAlgebra.one_def]; exact hU.1)
      (KCF.map_mul_of_isUnionAlgebra hU)
  let e₂ : GroupSkeinAlgebra ℂ (FundamentalGroup (F × ℝ) (x, 0)) ≃ₐ[ℂ]
      GroupSkeinAlgebra ℂ (FundamentalGroup F x) :=
    AlgEquiv.ofAlgHom (GroupSkeinAlgebra.map p.toMonoidHom)
      (GroupSkeinAlgebra.map p.symm.toMonoidHom)
      (GroupSkeinAlgebra.algHom_ext fun g => by simp)
      (GroupSkeinAlgebra.algHom_ext fun g => by simp)
  refine ⟨(e₁.trans e₂).trans φ, fun k L c hc γ hγ => ?_⟩
  have h1 := he₀ k L c hc (fun i => p.symm (γ i)) fun i => (hγ i).fstMulEquiv_symm
  have h2 : ((e₁.trans e₂).trans φ) (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) =
      ∏ i, -φ (GroupSkeinAlgebra.of ℂ (γ i)) := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    change φ (e₂ (e₀ _)) = _
    rw [h1, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_neg, map_neg]
    change -φ (GroupSkeinAlgebra.map p.toMonoidHom (GroupSkeinAlgebra.of ℂ (p.symm (γ i)))) = _
    rw [GroupSkeinAlgebra.map_of]
    simp
  have h3 : ∏ i, -φ (GroupSkeinAlgebra.of ℂ (γ i)) =
      (-1) ^ k * ∏ i, φ (GroupSkeinAlgebra.of ℂ (γ i)) := by
    have h4 := Finset.prod_neg (s := Finset.univ) fun i => φ (GroupSkeinAlgebra.of ℂ (γ i))
    rwa [Finset.card_univ, Fintype.card_fin] at h4
  rw [h2, h3, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_neg, Subalgebra.coe_one]
  congr 1
  rw [← (invariantRing (FundamentalGroup F x)).coe_val, map_prod]
  exact Finset.prod_congr rfl fun i _ => hφ (γ i)

end Skein
