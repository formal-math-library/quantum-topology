/-
Finite regular covers with all hypotheses of hyperbolisation and at least three boundary tori.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.CoverIrreducible
import Canon.Lemmas.Covering.Peripheral
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold3.VirtualFibring.Cover
import Canon.Manifold.Orientation
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.ToroidalBoundary

/-!
# Finite covers in the proof of hyperbolisation

A finite regular cover of a manifold as in the hyperbolisation theorem satisfies its hypotheses:
it is irreducible, its boundary tori are `π₁`-injective and every `ℤ²` of its group is
peripheral.  If every abelian subgroup together with the normal subgroup of the cover has index
at least three, the cover has at least three boundary tori.

## Main results

* `Manifold3.exists_boundaryTori`: the tori of a toroidal boundary, parametrised.
* `Manifold3.commute_fundamentalGroup_fin_prod_torus`
* `Manifold3.exists_hyperbolisation_cover`
-/

open Set Topology Function
open scoped Manifold ContDiff unitInterval

namespace Manifold3

/-- The fundamental group of finitely many disjoint tori is commutative at every point. -/
theorem commute_fundamentalGroup_fin_prod_torus {k : ℕ} (z : Fin k × (Circle × Circle))
    (g h : FundamentalGroup (Fin k × (Circle × Circle)) z) : Commute g h := by
  obtain ⟨i, a, b⟩ := z
  have : Subsingleton (FundamentalGroup (Fin k) i) := by
    refine ⟨fun u v => ?_⟩
    induction u using Quotient.inductionOn with
    | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
    have hconst : ∀ w : Path i i, ∀ t, w t = i := fun w t =>
      (PreconnectedSpace.constant inferInstance w.continuous (x := t) (y := 0)).trans w.source
    exact congrArg _ (Path.ext (funext fun t => (hconst u t).trans (hconst v t).symm))
  refine (FundamentalGroup.prodMulEquiv i (a, b)).injective ?_
  rw [map_mul, map_mul]
  refine Prod.ext (Subsingleton.elim _ _) ((FundamentalGroup.prodMulEquiv a b).injective ?_)
  rw [Prod.snd_mul, Prod.snd_mul, map_mul, map_mul]
  exact Prod.ext ((Circle.fundamentalGroupEquiv a).injective
      (by rw [Prod.fst_mul, Prod.fst_mul, map_mul, map_mul, mul_comm]))
    ((Circle.fundamentalGroupEquiv b).injective
      (by rw [Prod.snd_mul, Prod.snd_mul, map_mul, map_mul, mul_comm]))

/-- A toroidal boundary gives parametrised boundary tori; `m` points of the boundary no two of
which are joined inside it show that there are at least `m` of them. -/
theorem exists_boundaryTori {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (h : HasToroidalBoundary M) :
    ∃ (k : ℕ) (_ : BoundaryTori M k), ∀ {ι : Type} [Fintype ι]
      (f : ι → TopManifold.boundary 3 M), (Pairwise fun i j => ¬ Joined (f i) (f j)) →
        Fintype.card ι ≤ k := by
  obtain ⟨k, ⟨e⟩⟩ := h
  refine ⟨k, ⟨fun i t => (e.symm (i, t) : M), fun i => ?_, fun i j hij => ?_, ?_⟩, ?_⟩
  · exact IsEmbedding.subtypeVal.comp (e.symm.isEmbedding.comp
      (isEmbedding_prodMkRight i))
  · rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (Prod.ext_iff.1 (e.symm.injective (Subtype.ext ht))).1.symm
  · rw [← TopManifold.boundary_eq_modelBoundary]
    ext x
    refine ⟨fun hx => ?_, fun hx => mem_iUnion.2 ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, by simp⟩⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact (e.symm (i, t)).2
  · intro ι _ f hf
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    refine (Fintype.card_le_of_injective (fun i => (e (f i)).1) fun i j hij => ?_).trans_eq
      (Fintype.card_fin k)
    by_contra hne
    obtain ⟨γ⟩ := PathConnectedSpace.joined (e (f i)).2 (e (f j)).2
    have hγ : Continuous fun t => e.symm ((e (f i)).1, γ t) := by fun_prop
    exact hf hne ⟨⟨⟨fun t => e.symm ((e (f i)).1, γ t), hγ⟩, by simp,
      by simp only [Path.target]; rw [show ((e (f i)).1, (e (f j)).2) = e (f j) from
        Prod.ext hij rfl, e.symm_apply_apply]⟩⟩

/-- **The finite regular cover.**  A normal subgroup `N` of finite index gives a cover with the
hypotheses of hyperbolisation; it has at least three boundary tori when `N ⊔ P` has index at
least three for every abelian subgroup `P`. -/
theorem exists_hyperbolisation_cover {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M] (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (htori : HasToroidalBoundary M)
    (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) (x : M)
    (hperiph : ∀ H : Subgroup (FundamentalGroup M x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K)
    (N : Subgroup (FundamentalGroup M x)) [N.Normal] [N.FiniteIndex]
    (hN : ∀ P : Subgroup (FundamentalGroup M x), IsMulCommutative P → 3 ≤ (N ⊔ P).index) :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : T2Space M') (_ : SecondCountableTopology M')
      (_ : ChartedSpace (EuclideanHalfSpace 3) M') (_ : IsManifold (𝓡∂ 3) ∞ M')
      (_ : CompactSpace M') (_ : ConnectedSpace M') (p : C(M', M)) (x' : M') (hx' : p x' = x),
      IsCoveringMap p ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
        (FundamentalGroup.mapOfEq p hx').range = N ∧
        Injective (FundamentalGroup.mapOfEq p hx') ∧
        Manifold.IsOrientableB (𝓡∂ 3) M' ∧ IsIrreducible M' ∧ HasToroidalBoundary M' ∧
        (TopManifold.boundary 3 M').Nonempty ∧ IsPi1Injective (TopManifold.boundary 3 M') ∧
        (∃ (k : ℕ) (_ : BoundaryTori M' k), 3 ≤ k) ∧
        ∀ H : Subgroup (FundamentalGroup M' x'), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
          ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M' x', ∃ K ∈ C, H ≤ K := by
  classical
  obtain ⟨M', _, _, _, p, x', hx', hc, hk, ht, hs, hp, hsurj, hfin, hld, hrange, hpinj⟩ :=
    exists_finite_cover_of_normal x N
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have hM' : TopManifold.IsTopologicalManifold 3 M' :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have := hM'.pathConnectedSpace
  have hpre : p ⁻¹' TopManifold.boundary 3 M = TopManifold.boundary 3 M' :=
    Set.ext fun y => TopManifold.mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph y
  have hinj' : IsPi1Injective (TopManifold.boundary 3 M') := hpre ▸ hp.isPi1Injective_preimage hinj
  have htori' : HasToroidalBoundary M' := hasToroidalBoundary_of_isCoveringMap hp hfin htori
  have hirr' : IsIrreducible M' := isIrreducible_cover_of_boundary_nonempty hM
    (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hor) hirr hne hp
  have hne' : (TopManifold.boundary 3 M').Nonempty := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨a', rfl⟩ := hsurj a
    exact ⟨a', hpre ▸ ha⟩
  obtain ⟨k, ⟨T⟩⟩ := htori
  obtain ⟨a, ha⟩ := hne
  subst hx'
  -- the image of the group of the cover
  have hmap : FundamentalGroup.mapOfEq p rfl = FundamentalGroup.map p x' :=
    MonoidHom.ext fun g => by simp [FundamentalGroup.mapOfEq]
  refine ⟨M', inferInstance, ht, hs, inferInstance, inferInstance, hk, hc, p, x', rfl, hp, hld,
    hrange, hpinj, hor.elim fun o => Manifold.nonempty_orientation_of_isLocalDiffeomorph hld o,
    hirr', htori', hne', hinj', ?_, fun H hH => ?_⟩
  · have := hM.pathConnectedSpace
    let γ : Path a (p x') := PathConnectedSpace.somePath _ _
    set P := FundamentalGroup.peripheralSubgroupB (TopManifold.boundary 3 M) ⟨a, ha⟩ γ with hPdef
    have hP : IsMulCommutative P := ⟨⟨fun g h => by
      obtain ⟨g', ⟨u, hu⟩, hg⟩ := g.2
      obtain ⟨h', ⟨v, hv⟩, hh⟩ := h.2
      refine Subtype.ext ?_
      show g.1 * h.1 = h.1 * g.1
      rw [← hg, ← hh, ← hu, ← hv, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        show u * v = v * u from (FundamentalGroup.map_homeomorph_bijective T ⟨a, ha⟩).1 (by
          rw [map_mul, map_mul]
          exact commute_fundamentalGroup_fin_prod_torus _ _ _)]⟩⟩
    obtain ⟨f, hf⟩ := hp.exists_pairwise_not_joined_preimage (A := TopManifold.boundary 3 M)
      (a := ⟨a, ha⟩) γ (N := N) (by rw [← hrange, hmap]; exact le_rfl)
    obtain ⟨k', τ, hτ⟩ := exists_boundaryTori htori'
    refine ⟨k', τ, ?_⟩
    have := Subgroup.finiteIndex_of_le (le_sup_left : N ≤ N ⊔ P)
    let := Fintype.ofFinite (FundamentalGroup M (p x') ⧸ (N ⊔ P))
    have hcard : 3 ≤ Fintype.card (FundamentalGroup M (p x') ⧸ (N ⊔ P)) := by
      rw [← Nat.card_eq_fintype_card]
      exact hN P hP
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (by simpa using hcard)
    let e := Homeomorph.setCongr hpre
    have h3 := hτ (fun i => e (f (g i))) fun i j hij hjoin =>
      hf (g.injective.ne hij) (by simpa using hjoin.map e.symm.continuous)
    simpa using h3
  · -- a `ℤ²` of the cover maps into a peripheral subgroup of the base
    have hinjH : Injective (FundamentalGroup.map p x') := hmap ▸ hpinj
    obtain ⟨e⟩ := hH
    obtain ⟨C, ⟨b, γ, rfl⟩, K, ⟨g, rfl⟩, hle⟩ := hperiph (H.map (FundamentalGroup.map p x'))
      ⟨(H.equivMapOfInjective _ hinjH).symm.trans e⟩
    obtain ⟨γ₁, hγ₁⟩ := FundamentalGroup.exists_path_peripheralSubgroup_eq_map_conj _ b γ g
    rw [← hγ₁] at hle
    obtain ⟨a', γ', hH'⟩ := hp.exists_le_peripheralSubgroupB γ₁ hle
    unfold FundamentalGroup.peripheralStructureB
    rw [← hpre]
    exact ⟨_, ⟨a', γ', rfl⟩, _, ⟨1, by rw [map_one]; exact (Subgroup.map_id _).symm⟩, hH'⟩

end Manifold3
