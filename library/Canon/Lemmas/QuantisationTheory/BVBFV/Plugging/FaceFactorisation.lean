/-
The limit of the integrand of a boundary face factorises in the fields of the collapse.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.FaceLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionLocality

/-!
# The fields of a collapse come out of the face

The composite fields at the boundary vertices of a collapsing subgraph are pulled back along
points which tend to the point of collapse moving along the boundary.  So in the limit of the
integrand they see the horizontal vectors alone, and they come out as factors: what remains is
the limit of the product of the coefficients and propagators, in which the fields do not occur.

## Main definitions

* `QuantisationTheory.BVBFV.fieldlessFactors`: the internal factors without the fields.
* `QuantisationTheory.BVBFV.fieldlessIntegrand`: their product on the vectors of a face.

## Main results

* `QuantisationTheory.BVBFV.exists_tendsto_fieldless`: **the limit factorises.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

section Wedge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A factor moves to the front of a product with the sign of the degrees passed. -/
theorem wedgeValue_move_front (pre : List (HomForm V)) (a : HomForm V) (l : List (HomForm V))
    {N : ℕ} (w : Fin N → V) :
    wedgeValue (pre ++ a :: l) w =
      (-1) ^ (degreeSum pre * a.1) * wedgeValue (a :: (pre ++ l)) w := by
  induction pre generalizing N with
  | nil => simp [degreeSum]
  | cons b pre ih =>
    rw [List.cons_append, wedgeValue_cons_congr b (l' := a :: (pre ++ l))
      (by simp [degreeSum_append, degreeSum]; omega) (fun M v => ih v) w, wedgeValue_swap,
      ← mul_assoc, ← pow_add, degreeSum, Nat.add_mul, Nat.add_comm (b.1 * a.1)]
    rfl

/-- A block of factors moves to the front of a product with the sign of the degrees passed. -/
theorem wedgeValue_move_block (pre B l : List (HomForm V)) {N : ℕ} (w : Fin N → V) :
    wedgeValue (pre ++ (B ++ l)) w =
      (-1) ^ (degreeSum pre * degreeSum B) * wedgeValue (B ++ (pre ++ l)) w := by
  induction B generalizing N with
  | nil => simp [degreeSum]
  | cons a B ih =>
    rw [List.cons_append, wedgeValue_move_front, wedgeValue_cons_congr a (l' := B ++ (pre ++ l))
      (by simp [degreeSum_append]; omega) (fun M v => ih v) w, ← mul_assoc, ← pow_add, degreeSum,
      Nat.mul_add]
    rfl

end Wedge

section Factors

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
  {S : List (G.variables ι).Point}

/-- The coefficients and propagators of a collapsing subgraph with given forms on the edges: its
internal factors without the fields. -/
def fieldlessFactors (η : HalfEdge V G τ S → Σ q, P.PairForm q)
    (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (x : Fin (k' + 1) → P.M)
    (y : Fin (boundaryCount G S) → P.N) :
    List (HomForm (ConfigurationVector n (k' + 1) (boundaryCount G S))) :=
  ((List.finRange (k' + 1)).map fun v =>
      (⟨(V.coeffAt (τ v) (x v)).1, (V.coeffAt (τ v) (x v)).2.compContinuousLinearMap
        ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))⟩ : HomForm _)) ++
    (insertionList V G τ S).filterMap fun h =>
      match Pj h, h.field with
      | some h', Sum.inl _ => some ⟨(η h).1,
          (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
              [⋀^Fin (η h).1]→L[ℝ] ℝ
            from (η h).2 (h.point x y, h'.point x y)).compContinuousLinearMap
            ((h.pointDeriv y).prod (h'.pointDeriv y))⟩
      | _, _ => none

/-- The product of the factors without fields on the vectors of a face. -/
def fieldlessIntegrand (η : HalfEdge V G τ S → Σ q, P.PairForm q)
    (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)) {q : ℕ} (y : P.N)
    (v : Fin q → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G S)) : ℝ :=
  wedgeValue
    ((fieldlessFactors η Pj (collapsePoints G y t (0, u)).1
        (collapsePoints G y t (0, u)).2).map fun f => f.comp (collapseDeriv G y t (0, u)))
    (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i))

end Factors

section Limit

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
  {S : List (G.variables ι).Point} {Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)}
  {η : HalfEdge V G τ S → Σ q, P.PairForm q}

/-- A boundary point of a collapse tends with its differential to the point of collapse moving
along the boundary. -/
theorem tendstoWithDeriv_collapseBase {m : ℕ} (y : P.N) (u : ConfigurationVector n k' m)
    (b : Fin m) :
    TendstoWithDeriv (𝓡 n) (𝓝[>] (0 : ℝ)) (fun t => (collapsePoints G y t (0, u)).2 b)
      (fun t => ((ContinuousLinearMap.proj b).comp
        (ContinuousLinearMap.snd ℝ (Fin (k' + 1) → EuclideanSpace ℝ (Fin (n + 1)))
          (Fin m → EuclideanSpace ℝ (Fin n)))).comp (collapseDeriv G y t (0, u)))
      y (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (ConfigurationVector n k' m)) := by
  let π : FaceSpace n k' m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (ContinuousLinearMap.snd ℝ _ _)
  set w : FaceSpace n k' m := ((0 : EuclideanSpace ℝ (Fin n)), u)
  have hlim : Tendsto (fun t : ℝ => ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (ConfigurationVector n k' m) + t • π) (𝓝[>] 0)
      (𝓝 (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (ConfigurationVector n k' m))) :=
    (Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) 0 _
      (by simp)).mono_left nhdsWithin_le_nhds
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      extChartAt (𝓡 n) y y + t • u.2 b ∈ (extChartAt (𝓡 n) y).target :=
    ((Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) 0 _
      (by simp)).mono_left nhdsWithin_le_nhds).eventually
      ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
  refine ⟨?_, _, hlim, ?_⟩
  · exact (Union.tendsto_collapseBase y (u.2 b)).congr fun t => rfl
  · filter_upwards [hb] with t ht
    have hg : HasFDerivAt (fun z : FaceSpace n k' m => extChartAt (𝓡 n) y y + (z.1 + t • z.2.2 b))
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (ConfigurationVector n k' m) +
          t • π) w :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (ConfigurationVector n k' m) +
        t • π).hasFDerivAt.const_add (extChartAt (𝓡 n) y y)
    have hd := mfderiv_eq_of_eventuallyEq (I := 𝓡 n) (x₀ := y)
      (f := fun z : FaceSpace n k' m => (collapsePoints G y t z).2 b) hg.differentiableAt
      (hg.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_target y).mem_nhds (by simpa [w] using ht)))
      EventuallyEq.rfl
    rw [← hg.fderiv]
    exact hd.2

variable (hincl : G.incl = P.incl) (hη : ∀ h, IsSmoothOnTwoPoints P (η h).2) {inA : Bool}
  (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
  (hPj : IsJoining V G τ S Pj)

include hincl hη hS hPj

/-- **The limit factorises**: it is the fields at the point of collapse times a form whose values
are the limits of the product of the other factors, with the sign of the fields passing the
coefficients; it is zero when the fields have more than the horizontal vectors. -/
theorem exists_tendsto_fieldless (y : P.N) {u : ConfigurationVector n k' (boundaryCount G S)}
    (hu : u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G S)) :
    (∀ d : ℕ, ∃ θ : EuclideanSpace ℝ (Fin n) [⋀^Fin d]→L[ℝ] ℝ,
      ∀ v, Tendsto (fun t => fieldlessIntegrand η Pj y v t u) (𝓝[>] 0) (𝓝 (θ v))) ∧
    ∀ {D : ℕ} (v : Fin D → EuclideanSpace ℝ (Fin n)),
      let B := (List.finRange (boundaryCount G S)).map fun b =>
        boundaryForm (G := G) ((boundaryPositions G S).get b) y
      let X := ∑ w, V.coeffDegree (τ w)
      (D < degreeSum B →
        Tendsto (fun t => faceIntegrandWith η Pj y v t u) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ d (hd : degreeSum B + d = D) (θ : EuclideanSpace ℝ (Fin n) [⋀^Fin d]→L[ℝ] ℝ),
        (∀ z, Tendsto (fun t => fieldlessIntegrand η Pj y z t u) (𝓝[>] 0) (𝓝 (θ z))) →
        Tendsto (fun t => faceIntegrandWith η Pj y v t u) (𝓝[>] 0)
          (𝓝 ((-1) ^ (X * degreeSum B) *
            Manifold.wedgeAt (wedgeForm (degreeSum B) B) θ (v ∘ Fin.cast hd))) := by
  classical
  obtain ⟨Γ, pos, hΓ⟩ := exists_faceGraph hη hS hPj
  choose F hF using fun g => (Γ.smooth_eta g).2 (P.incl y)
  choose a₀ ha₀ using fun j : Γ.Index => exists_tendsto_actualForm (y := y) hincl hu.1 Γ hF
    (fun g => pointPosition_ne_of_mem_relativeDomain hu (Γ.edge_ne g)) j
  -- the two groups of factors of the graph
  let J : List Γ.Index := (List.finRange (k' + 1)).map Sum.inl ++
    (List.finRange Γ.edgeCount).map fun g => Sum.inr (Sum.inr g)
  let ft : ℝ → Γ.Index → HomForm (FaceSpace n k' (boundaryCount G S)) := fun t j =>
    HomForm.comp (V := ConfigurationVector n (k' + 1) (boundaryCount G S))
      ⟨Γ.degree j, Γ.factorValue G.incl (collapsePoints G y t (0, u)).1
        (collapsePoints G y t (0, u)).2 j⟩ (collapseDeriv G y t (0, u))
  have hft : ∀ j, TendstoFactor (𝓝[>] (0 : ℝ)) (fun t => ft t j) ⟨Γ.degree j, a₀ j⟩ := by
    intro j
    refine (tendstoFactor_mk (ha₀ j)).congr ?_
    have hb : ∀ b, ∀ᶠ t in 𝓝 (0 : ℝ),
        extChartAt (𝓡 n) y y + t • u.2 b ∈ (extChartAt (𝓡 n) y).target := fun b =>
      (Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) 0 _
        (by simp)).eventually ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
    filter_upwards [nhdsWithin_le_nhds (eventually_all.2 hb)] with t ht
    exact congrArg (Sigma.mk (Γ.degree j))
      (Γ.factorValue_comp_collapseDeriv hincl y t u ht j).symm
  have hlist : ∀ (x : Fin (k' + 1) → P.M) (yb : Fin (boundaryCount G S) → P.N),
      fieldlessFactors η Pj x yb = J.map fun j =>
        (⟨Γ.degree j, Γ.factorValue G.incl x yb j⟩ : HomForm _) := by
    intro x yb
    have h := congrArg (List.map Prod.fst) (hΓ x yb)
    simp only [internalFactorsWith, vertexFactors, FaceGraph.indexList, List.map_append,
      List.map_map, List.map_filterMap] at h
    obtain ⟨h12, h3⟩ := List.append_inj h (by
      simp only [List.length_append, List.length_map, List.length_finRange]
      exact congrArg (k' + 1 + ·) ((List.length_map ..).trans List.length_finRange))
    obtain ⟨h1, -⟩ := List.append_inj h12 (by simp)
    simp only [fieldlessFactors, J, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) h1 (Eq.trans (List.filterMap_congr fun g _ => ?_) h3)
    rcases Pj g with - | g' <;> rcases g.field with i | i <;> rfl
  let A : List (HomForm (FaceSpace n k' (boundaryCount G S))) :=
    J.map fun j => ⟨Γ.degree j, a₀ j⟩
  have hA : ∀ {q : ℕ} (z : Fin q → EuclideanSpace ℝ (Fin n)),
      Tendsto (fun t => fieldlessIntegrand η Pj y z t u) (𝓝[>] 0)
        (𝓝 (fibreContraction q relativeFrame A z)) := by
    intro q z
    rw [fibreContraction_apply]
    refine (tendsto_wedgeValue_map J (fun j _ => hft j) _).congr' (.of_forall fun t => ?_)
    simp only [fieldlessIntegrand, hlist, List.map_map]
    rfl
  refine ⟨fun d => ⟨fibreContraction d relativeFrame A, fun z => hA z⟩, fun {D} v => ?_⟩
  intro B X
  -- the fields
  let fB : ℝ → Fin (boundaryCount G S) → HomForm (FaceSpace n k' (boundaryCount G S)) := fun t b =>
    HomForm.comp (V := EuclideanSpace ℝ (Fin n))
      (boundaryForm (G := G) ((boundaryPositions G S).get b)
        ((collapsePoints G y t (0, u)).2 b))
      (((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ
        (Fin (k' + 1) → EuclideanSpace ℝ (Fin (n + 1))) _)).comp
          (collapseDeriv G y t (0, u)))
  let B₀ : Fin (boundaryCount G S) → HomForm (FaceSpace n k' (boundaryCount G S)) := fun b =>
    (boundaryForm (G := G) ((boundaryPositions G S).get b) y).comp
      (ContinuousLinearMap.fst ℝ _ _)
  have hfB : ∀ b, TendstoFactor (𝓝[>] (0 : ℝ)) (fun t => fB t b) (B₀ b) := by
    intro b
    obtain ⟨q, f, hf, hfy⟩ :=
      exists_boundaryForm_eq (G := G) (l := S) ((boundaryPositions G S).get b)
    have hcont : ContinuousWithinAt (Manifold.formInChartB (𝓡 n) y f) (range (𝓡 n))
        (extChartAt (𝓡 n) y y) :=
      ((hf y).continuousOn.continuousAt ((isOpen_extChartAt_target y).mem_nhds
        (mem_extChartAt_target y))).continuousWithinAt
    refine ⟨q, _, _, (tendstoWithDeriv_collapseBase (G := G) y u b).tendsto_pullback hcont, ?_,
      .of_forall fun t => ?_⟩
    · simp only [B₀, hfy]
      rfl
    · simp only [fB, hfy]
      rfl
  let C : List (Fin (boundaryCount G S) ⊕ Γ.Index) :=
    (List.finRange (k' + 1)).map (fun w => Sum.inr (Sum.inl w)) ++
      ((List.finRange (boundaryCount G S)).map Sum.inl ++
        (List.finRange Γ.edgeCount).map fun g => Sum.inr (Sum.inr (Sum.inr g)))
  have hint : ∀ t, faceIntegrandWith η Pj y v t u = wedgeValue
      (C.map (Sum.elim (fB t) (ft t)))
      (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i)) := by
    intro t
    have h := hlist (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2
    simp only [fieldlessFactors, J, List.map_append, List.map_map] at h
    obtain ⟨h1, h3⟩ := List.append_inj h (by simp)
    refine congrArg (fun l => wedgeValue l _) ?_
    simp only [internalFactorsWith, vertexFactors, C, List.map_append, List.map_map,
      List.map_filterMap, List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ((List.map_map ..).trans rfl) ?_)
    · have h1' := (List.map_map ..).symm.trans ((congrArg (List.map fun f : HomForm _ =>
        f.comp (collapseDeriv G y t (0, u))) h1).trans (List.map_map ..))
      exact h1'
    · refine (List.filterMap_congr fun g _ => ?_).trans ((List.map_filterMap ..).symm.trans
        ((congrArg (List.map fun f : HomForm _ => f.comp (collapseDeriv G y t (0, u))) h3).trans
          ((List.map_map ..).trans rfl)))
      rcases Pj g with - | g' <;> rcases g.field with i | i <;> rfl
  let H : Fin (boundaryCount G S) ⊕ Γ.Index → HomForm (FaceSpace n k' (boundaryCount G S)) :=
    Sum.elim B₀ fun j => ⟨Γ.degree j, a₀ j⟩
  have hlim : Tendsto (fun t => faceIntegrandWith η Pj y v t u) (𝓝[>] 0)
      (𝓝 (wedgeValue (C.map H) (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i)))) :=
    (tendsto_wedgeValue_map C (H := H) (fun j _ => match j with
      | Sum.inl b => hfB b
      | Sum.inr j => hft j) _).congr' (.of_forall fun t => (hint t).symm)
  -- the order
  have hX : degreeSum ((List.finRange (k' + 1)).map fun w => H (Sum.inr (Sum.inl w))) = X := by
    have h := congrArg (fun l : List (HomForm _) => degreeSum (l.take (k' + 1)))
      (hlist (fun _ => P.incl y) fun _ => y)
    simp only [fieldlessFactors, J, List.map_append, List.map_map] at h
    rw [List.take_left' (by simp), List.take_left' (by simp)] at h
    refine Eq.trans ?_ (h.symm.trans ?_)
    · exact (degreeSum_map _ _ _).trans (degreeSum_map _ _ _).symm
    · refine (degreeSum_map (List.finRange (k' + 1))
        (fun w => (V.coeffAt (τ w) (P.incl y)).1) _).trans ?_
      rw [← List.ofFn_eq_map, List.sum_ofFn]
      exact Finset.sum_congr rfl fun w _ => rfl
  have hB : (List.finRange (boundaryCount G S)).map (fun b => H (Sum.inl b)) =
      B.map (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k' (boundaryCount G S)))) :=
    by
      show _ = List.map _ (List.map _ _)
      erw [List.map_map]
      rfl
  have hBd : degreeSum ((List.finRange (boundaryCount G S)).map fun b => H (Sum.inl b)) =
      degreeSum B := by
    rw [hB, degreeSum_map_comp]
  have horder : wedgeValue (C.map H)
      (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i)) =
      (-1) ^ (X * degreeSum B) * wedgeValue (B.map (·.comp (ContinuousLinearMap.fst ℝ _ _)) ++ A)
        (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i)) := by
    simp only [C, List.map_append, List.map_map, Function.comp_def]
    rw [wedgeValue_move_block, hX, hBd, hB]
    simp only [A, J, H, List.map_append, List.map_map]
    rfl
  refine ⟨fun hD => ?_, fun d hd θ hθ => ?_⟩
  · rw [horder, wedgeValue_append_frame_eq_zero (X := EuclideanSpace ℝ (Fin n)) B A hD v
      relativeFrame, mul_zero] at hlim
    exact hlim
  · obtain rfl : θ = fibreContraction d relativeFrame A :=
      ContinuousAlternatingMap.ext fun z => tendsto_nhds_unique (hθ z) (hA z)
    have hfr := wedgeValue_append_frame (X := EuclideanSpace ℝ (Fin n)) B A
      (ContinuousLinearMap.id ℝ _) hd v relativeFrame
    have hid : A.map (·.comp (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).comp
        (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k' (boundaryCount G S)))).prod
          (ContinuousLinearMap.snd ℝ _ _))) = A := by
      refine List.map_id'' ?_ A
      intro f
      rfl
    rw [hid] at hfr
    rw [horder, hfr] at hlim
    exact hlim

end Limit

end QuantisationTheory.BVBFV
