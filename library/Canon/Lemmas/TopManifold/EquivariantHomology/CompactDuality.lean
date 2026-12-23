/-
Twisted Poincaré–Lefschetz duality on compact four-manifolds, as surjectivity of the cap product.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Cycle
import Canon.Lemmas.TopologicalTheories.Rho.Glue.ExtendCochain
import Canon.Lemmas.TopManifold.EquivariantHomology.ClosedDuality

/-!
# Twisted Poincaré–Lefschetz duality

On a compact four-manifold `V` with a relative fundamental cycle `z` every cycle of degree two of a
covering is homologous to the cap product of `z` with a relative twisted cocycle.  The double of `V`
is closed and folds onto `V`; duality on the double gives a cocycle, and the difference of its
restrictions to the two copies of `V` vanishes on the boundary.

## Main results

* `TopManifold.EquivariantHomology.exists_capProduct_sub_eq`: the surjectivity.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing Set Topology
open TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank

noncomputable section

namespace TopManifold.EquivariantHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {Γ : Type} [Group Γ]
  {a : singularCochain X Γ 1} {n : ℕ}

/-- The chains of coverings push forward along a continuous map of the bases. -/
def coverPush (Γ : Type) [Group Γ] (f : C(Y, X)) (n : ℕ) :
    CoverChain ℂ Y Γ n →ₗ[MonoidAlgebra ℂ Γ] CoverChain ℂ X Γ n :=
  Finsupp.lmapDomain _ _ ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌))

/-- The value of a cochain on a pushed chain is that of the pulled back cochain. -/
theorem linearCombination_coverPush (f : C(Y, X)) (ψ : singularCochain X (MonoidAlgebra ℂ Γ) n)
    (x : CoverChain ℂ Y Γ n) :
    Finsupp.linearCombination (MonoidAlgebra ℂ Γ) ψ (coverPush Γ f n x) =
      Finsupp.linearCombination (MonoidAlgebra ℂ Γ) (pullCochain f ψ) x :=
  Finsupp.linearCombination_mapDomain _ _ _

/-- The boundary of a pushed chain. -/
theorem coverBoundary_coverPush (f : C(Y, X)) (x : CoverChain ℂ Y Γ (n + 1)) :
    coverBoundary ℂ a n (coverPush Γ f (n + 1) x) =
      coverPush Γ f n (coverBoundary ℂ (pullCochain f a) n x) :=
  coverChain_ext fun ψ => by
    rw [linearCombination_coverBoundary, linearCombination_coverPush, linearCombination_coverPush,
      linearCombination_coverBoundary]
    rfl

/-- The cap product with a pushed chain. -/
theorem capProduct_singularChainPush (f : C(Y, X)) (z : singularChain Y 4)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) 2) :
    capProduct a (singularChainPush 4 f z) φ =
      coverPush Γ f 2 (capProduct (pullCochain f a) z (pullCochain f φ)) :=
  coverChain_ext fun ψ => by
    rw [linearCombination_coverPush]
    exact (linearCombination_capChain _ _ _).trans ((cupValue_map f 2 2 z φ ψ).trans
      (linearCombination_capChain _ _ _).symm)

/-- The cap product is additive in the cochain. -/
theorem capProduct_sub (z : singularChain X 4) (φ φ' : singularCochain X (MonoidAlgebra ℂ Γ) 2) :
    capProduct a z (φ - φ') = capProduct a z φ - capProduct a z φ' :=
  coverChain_ext fun ψ => by
    rw [map_sub]
    exact (linearCombination_capChain _ _ _).trans ((cupValue_sub_left z φ φ' ψ).trans
      (congrArg₂ (· - ·) (linearCombination_capChain _ _ _).symm
        (linearCombination_capChain _ _ _).symm))

/-- Two copies of a compact space glued along a subspace fold onto it. -/
theorem exists_fold {M V : Type} [TopologicalSpace M] [TopologicalSpace V] [CompactSpace V]
    [T2Space X] {i : C(M, V)} (G : FarTopology.Rho.Glued i i X) :
    ∃ r : C(X, V), r.comp G.eA = .id V ∧ r.comp G.eB = .id V := by
  let f : C(V ⊕ V, X) := ⟨Sum.elim G.eA G.eB, by fun_prop⟩
  have hf : Function.Surjective f := fun x => by
    rcases G.seam.union.symm.subset (mem_univ x) with h | h
    · rw [← G.range_eA] at h
      exact ⟨.inl h.choose, h.choose_spec⟩
    · rw [← G.range_eB] at h
      exact ⟨.inr h.choose, h.choose_spec⟩
  have hfold : ∀ v w, G.eA v = G.eB w → v = w := fun v w h => by
    obtain ⟨y, hy⟩ := G.seam.inter ⟨G.range_eA ▸ mem_range_self v,
      show G.eA v ∈ G.seam.B from h ▸ G.range_eB ▸ mem_range_self w⟩
    have hA : G.eA (i y) = G.seam.mid y := DFunLike.congr_fun G.eA_comp y
    have hB : G.eB (i y) = G.seam.mid y := DFunLike.congr_fun G.eB_comp y
    exact (G.isEmbedding_eA.injective (hy.symm.trans hA.symm)).trans
      (G.isEmbedding_eB.injective (hB.trans (hy.trans h)))
  have hq : IsQuotientMap f := .of_surjective_continuous hf f.continuous
  let r : C(X, V) := hq.lift ⟨Sum.elim id id, by fun_prop⟩ (by
    rintro (v | v) (w | w) h
    · exact G.isEmbedding_eA.injective h
    · exact hfold v w h
    · exact (hfold w v h.symm).symm
    · exact G.isEmbedding_eB.injective h)
  exact ⟨r, ContinuousMap.ext fun v => DFunLike.congr_fun (hq.lift_comp _ _) (Sum.inl v),
    ContinuousMap.ext fun v => DFunLike.congr_fun (hq.lift_comp _ _) (Sum.inr v)⟩

/-- Pushing forward along a composite. -/
theorem coverPush_coverPush {Z : Type} [TopologicalSpace Z] (f : C(Y, X)) (g : C(X, Z))
    (x : CoverChain ℂ Y Γ n) : coverPush Γ g n (coverPush Γ f n x) = coverPush Γ (g.comp f) n x :=
  coverChain_ext fun ψ => by
    rw [linearCombination_coverPush, linearCombination_coverPush, linearCombination_coverPush]
    rfl

/-- Pushing forward along the identity. -/
theorem coverPush_id (x : CoverChain ℂ X Γ n) : coverPush Γ (.id X) n x = x :=
  coverChain_ext fun ψ => by
    rw [linearCombination_coverPush]
    rfl

/-- **Twisted Poincaré–Lefschetz duality**, as surjectivity of the cap product in the middle degree:
on a compact four-manifold a cycle of degree two of a covering is homologous to the cap product of
the relative fundamental cycle with a relative twisted cocycle. -/
theorem exists_capProduct_sub_eq [CompactSpace X] (hX : IsTopologicalManifold 4 X)
    (ha : IsGroupCocycle a) {z : singularChain X 4} (hz : IsRelativeFundamentalCycle z)
    {x : CoverChain ℂ X Γ 2} (hx : coverBoundary ℂ a 1 x = 0) :
    ∃ φ ∈ equivariantCocycles a (boundary 4 X),
      ∃ w, capProduct a z φ - x = coverBoundary ℂ a 2 w := by
  have := hX.t2Space
  let i : C(boundary 4 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsEmbedding i := .subtypeVal
  have hb : range i = boundary 4 X := Subtype.range_coe
  obtain ⟨D, _, _, _, _, ⟨G⟩⟩ := FarTopology.Rho.exists_glued hX hX hi hi hb hb
  obtain ⟨zM, hzM⟩ := hz.1
  have he : singularChainBoundary X 4 z =
      singularChainPush 3 i zM + singularChainBoundary X 4 0 := by
    rw [map_zero, add_zero, ← hzM]
    rfl
  have hZ := G.isLocallyGenerating hX hX hb hb hz (zero_mem _) he hz (zero_mem _) he
  obtain ⟨r, hA, hB⟩ := exists_fold G
  let _ : MetricSpace D := TopologicalSpace.metrizableSpaceMetric D
  have hpull : ∀ {e : C(X, D)}, r.comp e = .id X → pullCochain e (pullCochain r a) = a :=
    fun {e} he => by
      show pullCochain (r.comp e) a = a
      rw [he]
      rfl
  have hpush : ∀ {e : C(X, D)}, r.comp e = .id X → ∀ φ : singularCochain D (MonoidAlgebra ℂ Γ) 2,
      coverPush Γ r 2 (capProduct (pullCochain r a) (singularChainPush 4 e z) φ) =
        capProduct a z (pullCochain e φ) := fun {e} he φ => by
    rw [capProduct_singularChainPush, coverPush_coverPush, he, coverPush_id, hpull he]
  obtain ⟨φ, hφ, w, hw⟩ := exists_cocycle_capProduct_sub_eq G.exists_chart hZ
    (FarTopology.Rho.isGroupCocycle_pullCochain ha r) (x := coverPush Γ G.eA 2 x) (by
      rw [coverBoundary_coverPush, hpull hA, hx, map_zero])
  have hcoc : ∀ {e : C(X, D)}, r.comp e = .id X → equivariantCoboundary a (pullCochain e φ) = 0 :=
    fun {e} he => by
      rw [← hpull he, equivariantCoboundary_pullCochain, hφ]
      rfl
  refine ⟨pullCochain G.eA φ - pullCochain G.eB φ, ⟨?_, ?_⟩, coverPush Γ r 3 w, ?_⟩
  · have h := (FarTopology.Rho.mem_vanishingCochains_range_iff hi
      (φ := pullCochain G.eA φ - pullCochain G.eB φ)).2 (by
        show pullCochain (G.eA.comp i) φ - pullCochain (G.eB.comp i) φ = 0
        rw [G.eA_comp, G.eB_comp, sub_self])
    rwa [hb] at h
  · have h := Twisted.cobdry_add (a := a) (groupAlgebraAct Γ)
      (pullCochain G.eA φ - pullCochain G.eB φ) (pullCochain G.eB φ)
    rwa [sub_add_cancel, ← equivariantCoboundary_eq_cobdry ha, ← equivariantCoboundary_eq_cobdry ha,
      ← equivariantCoboundary_eq_cobdry ha, hcoc hA, hcoc hB, add_zero, eq_comm] at h
  · have h : ∀ c c' : singularChain D 4, capProduct (pullCochain r a) (c - c') φ =
        capProduct (pullCochain r a) c φ - capProduct (pullCochain r a) c' φ := fun c c' =>
      map_sub _ _ _
    rw [coverBoundary_coverPush, ← hw, map_sub, coverPush_coverPush, hA, coverPush_id, sub_zero, h,
      map_sub, hpush hA, hpush hB, capProduct_sub]

end TopManifold.EquivariantHomology

end
