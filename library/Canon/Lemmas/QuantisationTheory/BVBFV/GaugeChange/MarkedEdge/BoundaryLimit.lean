/-
The limit of the product at a boundary face with a mark inside.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.FaceLimit
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.Faces

/-!
# A boundary face with a mark on an internal edge

With `λ` on one internal edge of a collapsing cluster the product of the factors of a glued graph
tends at scale zero to the factors of the outer graph times a form at the point of collapse, whose
values are the limits of the integrand of the face with `λ` on that edge.

## Main definitions

* `QuantisationTheory.BVBFV.markForms`: the forms on the edges with `λ` on one.
* `QuantisationTheory.BVBFV.markSlotHom`: the forms at the places of a glued graph with the mark.

## Main results

* `QuantisationTheory.BVBFV.internalFactorsWith_markForms`: the internal factors by their places.
* `QuantisationTheory.BVBFV.exists_tendsto_glueProduct_mark`: **the limit factorises.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι}

section Forms

variable {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial} {S : List (G.variables ι).Point}

open Classical in
/-- The forms on the edges: `λ` at the head `h`, the propagator elsewhere. -/
def markForms (lam : P.PairForm q) (h : HalfEdge V G τ S) :
    HalfEdge V G τ S → Σ q, P.PairForm q :=
  update (fun _ => ⟨n, G.eta⟩) h ⟨q, lam⟩

/-- These forms are smooth on the two-point space. -/
theorem isSmoothOnTwoPoints_markForms (heta : IsSmoothOnTwoPoints P G.eta) {lam : P.PairForm q}
    (hlam : IsSmoothOnTwoPoints P lam) (h g : HalfEdge V G τ S) :
    IsSmoothOnTwoPoints P (markForms lam h g).2 := by
  classical
  rcases eq_or_ne g h with rfl | hne
  · rw [markForms, update_self]
    exact hlam
  · rw [markForms, update_of_ne hne]
    exact heta

open Classical in
/-- **The internal factors with a mark, by their places.** -/
theorem internalFactorsWith_markForms (lam : P.PairForm q)
    {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)} {h h' : HalfEdge V G τ S}
    (hg : Q h = some h') (x : Fin (k' + 1) → P.M) (y : Fin (boundaryCount G S) → P.N) :
    internalFactorsWith (markForms lam h) Q x y = (subgraphFactorSlots Q).map
      (update (subgraphFactor Q x y) (Sum.inr h)
        ((PointFactor.pair h.vertex h'.vertex q lam).hom G x y, none)) := by
  simp only [internalFactorsWith, subgraphFactorSlots, vertexFactors, List.map_append, List.map_map]
  congr 1
  rw [← List.filterMap_eq_map, List.filterMap_filter]
  refine List.filterMap_congr fun g _ => ?_
  let edge : (Σ q, P.PairForm q) → HalfEdge V G τ S →
      Factor n (k' + 1) (boundaryCount G S) S.length := fun a g' =>
    (⟨a.1, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      [⋀^Fin a.1]→L[ℝ] ℝ from a.2 (g.point x y, g'.point x y)).compContinuousLinearMap
        ((g.pointDeriv y).prod (g'.pointDeriv y))⟩, none)
  rcases eq_or_ne g h with rfl | hne
  · rcases hf : g.field with i | i
    · simp only [isInternalHead, hg, hf, Option.isSome_some, Sum.isLeft_inl, Bool.and_self,
        if_true, comp_apply, update_self]
      refine congrArg some ((congrArg (edge · h') (show markForms lam g g = ⟨q, lam⟩ from
        update_self ..)).trans ?_)
      rcases g with g | g <;> rcases h' with g' | g' <;> rfl
    · simp [isInternalHead, hg, hf]
  · rcases hg' : Q g with _ | g' <;> rcases hf : g.field with i | i
    · simp [isInternalHead, hg', hf]
    · simp [isInternalHead, hg', hf]
    · simp only [isInternalHead, hg', hf, Option.isSome_some, Sum.isLeft_inl, Bool.and_self,
        if_true, comp_apply]
      rw [update_of_ne fun he => hne (Sum.inr.inj he)]
      refine congrArg some ((congrArg (edge · g') (show markForms lam h g = ⟨n, G.eta⟩ from
        update_of_ne hne _ _)).trans ?_)
      simp only [subgraphFactor, hg', Option.getD_some]
      rfl
    · simp [isInternalHead, hg', hf]

end Forms

section Glue

variable {S R l : List (G.variables ι).Point}
  (L : ListSplit S R l) {k' o K : ℕ} (e : Fin (k' + 1) ⊕ Fin o ≃ Fin K)
  {τ : Fin K → V.Monomial} {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)
  (lam : P.PairForm q) (h h' : L.InnerEdge e τ)

open Classical in
/-- The forms at the places of a glued graph with `λ` on the internal edge from `h` to `h'`. -/
def markSlotHom (x : Fin K → P.M) (y : Fin (boundaryCount G l) → P.N) :
    GraphSlot V G τ l → HomForm (ConfigurationVector n K (boundaryCount G l)) :=
  update (slotHom (L.glue e Q P') x y) (Sum.inr (L.innerInsertion e h))
    ((PointFactor.pair (L.innerInsertion e h).vertex (L.innerInsertion e h').vertex q lam).hom
      G x y)

/-- An outer place is not the mark. -/
theorem markSlotHom_outerPlaceMap (hg : Q h = some h') (x : Fin K → P.M)
    (y : Fin (boundaryCount G l) → P.N)
    (z : OuterSlot V G (externalCount Q) (fun i => τ ((e ∘ Sum.inr) i)) R) :
    markSlotHom L e P' lam h h' x y (L.outerPlaceMap e Q z) =
      slotHom (L.glue e Q P') x y (L.outerPlaceMap e Q z) := by
  classical
  refine update_of_ne ?_ _ _
  rcases z with (i | b) | c
  · simp [ListSplit.outerPlaceMap]
  · simp [ListSplit.outerPlaceMap]
  · exact fun he => L.slotInsertion_ne_internal e hg (Sum.inr.inj he)

open Classical in
/-- A factor of the cluster in collapsed points is one of the marked subgraph. -/
theorem markSlotHom_innerPlaceMap_comp (x' : Fin o → P.M)
    (y' : Fin (boundaryCount G R + 1) → P.N) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G S))
    {z : GraphSlot V G (fun i => τ ((e ∘ Sum.inl) i)) S} (hz : z ∈ subgraphFactorSlots Q) :
    (markSlotHom L e P' lam h h' (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
        (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2 (L.innerPlaceMap e z)).comp
        (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u) =
      ((update (subgraphFactor Q (collapsePoints G (y' 0) t (0, u)).1
          (collapsePoints G (y' 0) t (0, u)).2) (Sum.inr h)
          ((PointFactor.pair h.vertex h'.vertex q lam).hom G (collapsePoints G (y' 0) t (0, u)).1
            (collapsePoints G (y' 0) t (0, u)).2, none) z).1.comp
        (collapseDeriv G (y' 0) t (0, u))).comp
          (ListSplit.faceProjection (o := o) (S := S) (R := R)) := by
  set x := (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
  set y := (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2
  set xi := (collapsePoints G (y' 0) t ((0 : EuclideanSpace ℝ (Fin n)), u)).1
  set yi := (collapsePoints G (y' 0) t ((0 : EuclideanSpace ℝ (Fin n)), u)).2
  by_cases hzh : z = Sum.inr h
  swap
  · rw [update_of_ne hzh, markSlotHom, update_of_ne ?_]
    · exact L.slotHom_innerPlaceMap_comp e P' x' y' t u hz
    · intro he
      apply hzh
      rcases z with (i | b) | g <;> simp [ListSplit.innerPlaceMap] at he
      exact congrArg Sum.inr (L.inner.injective_insertion (e.injective.comp Sum.inl_injective) he)
  subst hzh
  rw [update_self, markSlotHom, ListSplit.innerPlaceMap, update_self]
  have hx : x ∘ (e ∘ Sum.inl) = xi := funext fun v => by simp [x, xi, boundaryClusterPoints]
  have hy : y ∘ L.inner.vertex = yi := funext fun b => by
    simp [y, yi, boundaryClusterPoints, ListSplit.vertexEquiv_symm_inner]
  have hd := L.restrict_inner_comp_boundaryClusterDeriv e (y' 0) t u
  have hp : ∀ g : L.InnerEdge e τ, configurationPoint G.incl x y (L.innerInsertion e g).vertex =
      configurationPoint G.incl xi yi g.vertex := fun g => by
    rw [← HalfEdge.point_eq, ← HalfEdge.point_eq]
    exact (VariableEmbedding.point_insertion _ _ g x y).trans (by rw [hx, hy])
  simp only [PointFactor.hom, PointFactor.value, PointFactor.degree, ← HalfEdge.pointDeriv_eq]
  refine sigma_comp_congr
    (a := (⟨q, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      [⋀^Fin q]→L[ℝ] ℝ from lam (configurationPoint G.incl x y (L.innerInsertion e h).vertex,
        configurationPoint G.incl x y (L.innerInsertion e h').vertex))⟩ :
      HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))))
    (b := (⟨q, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      [⋀^Fin q]→L[ℝ] ℝ from lam (configurationPoint G.incl xi yi h.vertex,
        configurationPoint G.incl xi yi h'.vertex))⟩ :
      HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))))
    (L := (((L.innerInsertion e h).pointDeriv y).prod ((L.innerInsertion e h').pointDeriv y)).comp
      (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u))
    (L' := ((h.pointDeriv yi).prod (h'.pointDeriv yi)).comp
      ((collapseDeriv G (y' 0) t (0, u)).comp
        (ListSplit.faceProjection (o := o) (S := S) (R := R)))) ?_ ?_
  · exact congrArg₂ (fun a b : P.M =>
      (⟨q, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin q]→L[ℝ] ℝ from lam (a, b))⟩ :
        HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))))) (hp h) (hp h')
  · simp only [ListSplit.innerInsertion, VariableEmbedding.pointDeriv_insertion, hy]
    rw [← hd]
    rfl

open Classical in
/-- **The limit of the product with a mark at scale zero factorises**: the factors of the outer
graph times the form whose values are the limits of the integrand of the marked subgraph. -/
theorem exists_tendsto_glueProduct_mark (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hlam : IsSmoothOnTwoPoints P lam)
    (hres : ∀ a : Fin R.length,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) (residualFieldForm (G := G) (l := R) a)) {inA : Bool}
    (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
    (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P') (hg : Q h = some h')
    (x' : Fin o → P.M) (y' : Fin (boundaryCount G R + 1) → P.N)
    (hinj : Function.Injective (configurationPoint G.incl x' y'))
    {u : ConfigurationVector n k' (boundaryCount G S)}
    (hu : u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G S)) (r : ℕ) :
    ∃ θ : EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ,
      (∀ v, θ v = limUnder (𝓝[>] (0 : ℝ)) fun t =>
        faceIntegrandWith (markForms lam h) Q (y' 0) v t u) ∧
      ∀ {D : ℕ} (w : Fin D → ConfigurationVector n o (boundaryCount G R + 1)),
        (D < degreeSum (L.collapsedProduct e P' x' y') →
          Tendsto (fun t => wedgeValue ((L.glueSlots e P').map (markSlotHom L e P' lam h h'
              (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
                (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2))
            (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u ∘
              Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i)))
            (𝓝[>] 0) (𝓝 0)) ∧
        ∀ hq : degreeSum (L.collapsedProduct e P' x' y') + r = D,
          Tendsto (fun t => wedgeValue ((L.glueSlots e P').map (markSlotHom L e P' lam h h'
              (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
                (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2))
            (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u ∘
              Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i)))
            (𝓝[>] 0)
            (𝓝 (Manifold.wedgeAt (wedgeForm (degreeSum (L.collapsedProduct e P' x' y'))
                (L.collapsedProduct e P' x' y'))
              (θ.compContinuousLinearMap (boundaryProjection n 0)) (w ∘ Fin.cast hq))) := by
  set y := y' 0
  obtain ⟨Γ, pos, hΓ⟩ := exists_faceGraph (τ := fun i => τ ((e ∘ Sum.inl) i))
    (η := markForms lam h) (isSmoothOnTwoPoints_markForms heta hlam h) hS hQ
  choose F hF using fun g => (Γ.smooth_eta g).2 (P.incl y)
  have hS' : ∀ c, (CompositeIndex.block? (S.get c).1).isSome := fun c => by
    obtain ⟨J, hJ⟩ := hS _ (List.get_mem S c)
    rw [hJ]; rfl
  -- the factors of the subgraph
  have hedge : ∀ g, pointPosition (Γ.ends g).1 u ≠ pointPosition (Γ.ends g).2 u := fun g =>
    pointPosition_ne_of_mem_relativeDomain hu (Γ.edge_ne g)
  have hex : ∀ j, ∃ a₀, Tendsto (fun t => Γ.actualForm
      (fun v z => (collapsePoints G y t z).1 v) (fun b z => (collapsePoints G y t z).2 b) j
      ((0 : EuclideanSpace ℝ (Fin n)), u)) (𝓝[>] 0) (𝓝 a₀) := fun j =>
    exists_tendsto_actualForm hincl hu.1 Γ hF hedge j
  choose a₀ ha₀ using hex
  let A : List (HomForm (FaceSpace n k' (boundaryCount G S))) :=
    Γ.indexList.map fun j => ⟨Γ.degree j, a₀ j⟩
  let At : ℝ → List (HomForm (FaceSpace n k' (boundaryCount G S))) := fun t =>
    (internalFactorsWith (markForms lam h) Q (collapsePoints G y t (0, u)).1
      (collapsePoints G y t (0, u)).2).map fun f => f.1.comp (collapseDeriv G y t (0, u))
  let ft : ℝ → Γ.Index → HomForm (FaceSpace n k' (boundaryCount G S)) := fun t j =>
    HomForm.comp (V := ConfigurationVector n (k' + 1) (boundaryCount G S))
      ⟨Γ.degree j, Γ.factorValue G.incl (collapsePoints G y t (0, u)).1
        (collapsePoints G y t (0, u)).2 j⟩
      (collapseDeriv G y t (0, u))
  have hAt : ∀ t, At t = Γ.indexList.map (ft t) := fun t => by
    simp only [At, hΓ, List.map_map]
    rfl
  have hft : ∀ j ∈ Γ.indexList, TendstoFactor (𝓝[>] (0 : ℝ)) (fun t => ft t j)
      ⟨Γ.degree j, a₀ j⟩ := fun j hj => by
    refine (tendstoFactor_mk (ha₀ j)).congr ?_
    have hb : ∀ b, ∀ᶠ t in 𝓝 (0 : ℝ),
        extChartAt (𝓡 n) y y + t • u.2 b ∈ (extChartAt (𝓡 n) y).target := fun b =>
      (Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) 0 _
        (by simp)).eventually ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
    filter_upwards [nhdsWithin_le_nhds (eventually_all.2 hb)] with t ht
    exact congrArg (Sigma.mk (Γ.degree j)) (Γ.factorValue_comp_collapseDeriv hincl y t u ht j).symm
  refine ⟨fibreContraction r relativeFrame A, fun v => ?_, ?_⟩
  · rw [fibreContraction_apply]
    refine (Tendsto.limUnder_eq ?_).symm
    refine (tendsto_wedgeValue_map Γ.indexList hft _).congr' (.of_forall fun t => ?_)
    rw [← hAt]
    rfl
  -- all factors
  let pf :=
    ListSplit.faceProjection (n := n) (G := G) (ι := ι) (k' := k') (o := o) (S := S) (R := R)
  have hlim : ∀ (D : ℕ) (w : Fin D → ConfigurationVector n o (boundaryCount G R + 1)),
      Tendsto (fun t => wedgeValue ((L.glueSlots e P').map (markSlotHom L e P' lam h h'
          (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
            (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2))
        (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u ∘
          Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))) (𝓝[>] 0)
      (𝓝 (wedgeValue ((L.collapsedProduct e P' x' y').map (fun f => f.comp
          (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k' (boundaryCount G S)))) ++
        A.map (fun f => f.comp pf))
        (Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i)))) := fun D w => by
    have hlist := tendsto_wedgeValue_map (l := 𝓝[>] (0 : ℝ))
      ((outerFactorSlots (externalFields Q) P').map Sum.inl ++ Γ.indexList.map Sum.inr)
      (H := Sum.elim (fun z => (collapsedForm P' x' y' z).comp
          (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k' (boundaryCount G S))))
        fun j => HomForm.comp (V := FaceSpace n k' (boundaryCount G S)) ⟨Γ.degree j, a₀ j⟩ pf)
      (f := fun t => Sum.elim
          (fun z => (slotHom (L.glue e Q P') (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
            (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2 (L.outerPlaceMap e Q z)).comp
              (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u))
          fun j => (ft t j).comp pf) ?_
      (Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))
    · simp only [List.map_append, List.map_map, comp_def, Sum.elim_inl, Sum.elim_inr] at hlist
      simp only [ListSplit.collapsedProduct, A, List.map_map, comp_def]
      refine hlist.congr fun t => ?_
      change _ = wedgeValue _ (⇑(boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u) ∘ _)
      rw [← wedgeValue_map_comp]
      congr 1
      simp only [ListSplit.glueSlots, List.map_append, List.map_map, comp_def,
        markSlotHom_outerPlaceMap L e P' lam h h' hg]
      congr 1
      refine Eq.trans (show _ = (At t).map (fun f => f.comp pf) by rw [hAt, List.map_map]; rfl) ?_
      simp only [At, internalFactorsWith_markForms lam hg, List.map_map]
      exact List.map_congr_left fun z hz =>
        (markSlotHom_innerPlaceMap_comp L e P' lam h h' x' y' t u hz).symm
    rintro (z | j) hj
    · exact L.tendstoFactor_outerPlaceMap e P' hincl heta hres hS' hQ hP' x' y' hinj hu.1 z
    · obtain ⟨d, a, b, h1, h2, h3⟩ := hft j (by simpa using hj)
      refine ⟨d, fun t => (a t).compContinuousLinearMap pf, b.compContinuousLinearMap pf,
        tendsto_compContinuousLinearMap h1 tendsto_const_nhds, ?_, h3.mono fun t ht => ?_⟩
      · exact congrArg (fun f : HomForm _ => f.comp pf) h2
      · exact congrArg (fun f : HomForm _ => f.comp pf) ht
  intro D w
  refine ⟨fun hD => ?_, fun hq => ?_⟩
  · have h0 := wedgeValue_append_frame_eq_zero (U := ConfigurationVector n k' (boundaryCount G S))
      (L.collapsedProduct e P' x' y') (A.map fun f => f.comp pf) hD w relativeFrame
    exact h0 ▸ hlim D w
  · have h0 := wedgeValue_append_frame (U := ConfigurationVector n k' (boundaryCount G S))
      (L.collapsedProduct e P' x' y') A (boundaryProjection n 0) hq w relativeFrame
    exact h0 ▸ hlim D w

end Glue

end QuantisationTheory.BVBFV
