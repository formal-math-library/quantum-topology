/-
The limit form of a symmetric propagator at an edge of a collapse in the interior.
-/
import Canon.FieldTheory.BVBFV.SymmetricPropagator
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.HiddenTransport

/-!
# Symmetric edge forms

The limit form of an edge of a collapse in the interior is invariant under positive scalings of
the relative position.  For odd `d` and a propagator which is symmetric up to a smooth form it
changes its sign under the antipodal map, up to a form in the base point alone.

## Main definitions

* `QuantisationTheory.BVBFV.IsSymmetricEdgeForm`: these properties.

## Main results

* `QuantisationTheory.BVBFV.edgeLimitForm_smul`: the scalings.
* `QuantisationTheory.BVBFV.exists_symmetricEdgeLimit`: **the limit has them**, and
  `QuantisationTheory.BVBFV.exists_symmetricEdgeLimit_of_add_swap` the same in any degree.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

variable {n : ℕ}

/-- A form in a base point and a direction which kills radial vectors, is invariant under positive
scalings, and sums with its antipode to the form `δ` of the base point. -/
structure IsSymmetricEdgeForm {m : ℕ}
    (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ)
    (δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m]→L[ℝ] ℝ) : Prop where
  radial : ∀ w, w ≠ 0 → ∀ (v : Fin m → EuclideanSpace ℝ (Fin (n + 1)) ×
    EuclideanSpace ℝ (Fin (n + 1))) (i : Fin m) (c : ℝ), v i = (0, c • w) → α w v = 0
  homogeneous : ∀ w, w ≠ 0 → ∀ c : ℝ, 0 < c →
    (α (c • w)).compContinuousLinearMap
      ((ContinuousLinearMap.fst ℝ _ _).prod (c • ContinuousLinearMap.snd ℝ _ _)) = α w
  symmetric : ∀ w, w ≠ 0 →
    α w + (α (-w)).compContinuousLinearMap
      ((ContinuousLinearMap.fst ℝ _ _).prod (-ContinuousLinearMap.snd ℝ _ _)) =
        δ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)

/-- A form of the base point alone. -/
abbrev baseForm {j m : ℕ} (δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m]→L[ℝ] ℝ) :
    InteriorSpace n j [⋀^Fin m]→L[ℝ] ℝ :=
  δ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)

/-- The form of an edge of any degree at given relative positions. -/
abbrev edgeTerm {j m : ℕ} (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ)
    (ε : ℝ) (u : ConfigurationVector n j 1) (e : Fin (j + 2) × Fin (j + 2)) :
    InteriorSpace n j [⋀^Fin m]→L[ℝ] ℝ :=
  (α (interiorRelative ε u e.2 - interiorRelative ε u e.1)).compContinuousLinearMap
    (interiorEdgeDeriv e.1 e.2)

/-- A form is determined by its pull-back along a surjection. -/
theorem eq_of_compContinuousLinearMap_eq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {q : ℕ} {a b : W [⋀^Fin q]→L[ℝ] ℝ} {A : V →L[ℝ] W}
    (hA : Surjective A) (h : a.compContinuousLinearMap A = b.compContinuousLinearMap A) :
    a = b := by
  ext v
  choose z hz using fun i => hA (v i)
  have hAz : A ∘ z = v := funext hz
  simpa [hAz] using congrArg (fun f : V [⋀^Fin q]→L[ℝ] ℝ => f z) h

/-- **The limit form of an edge is invariant under positive scalings.** -/
theorem edgeLimitForm_smul {P : PolarisedManifold n} {m : ℕ} {η : P.PairForm m} {x : P.M}
    {F : NearbyPair n → NearbyPair n [⋀^Fin m]→L[ℝ] ℝ} (hF : IsNearbyExtension P x η F)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ≠ 0) {c : ℝ}
    (hc : 0 < c) :
    (edgeLimitForm F (extChartAt (𝓡∂ (n + 1)) x x) (c • w)).compContinuousLinearMap
        ((ContinuousLinearMap.fst ℝ _ _).prod (c • ContinuousLinearMap.snd ℝ _ _)) =
      edgeLimitForm F (extChartAt (𝓡∂ (n + 1)) x x) w := by
  set X := extChartAt (𝓡∂ (n + 1)) x x with hX
  -- the pair of the first and the third point, in direction `w`
  let u₀ : ConfigurationVector n 1 1 := (fun _ => w, 0)
  let b : Fin (1 + 2) := Fin.succ (Fin.succ 0)
  have h0 : interiorRelative 1 u₀ (0 : Fin (1 + 2)) = 0 := rfl
  have hb : interiorRelative 1 u₀ b = w := rfl
  have hab : interiorRelative 1 u₀ 0 ≠ interiorRelative 1 u₀ b := by
    rw [h0, hb]; exact hw.symm
  refine eq_of_compContinuousLinearMap_eq (A := interiorEdgeDeriv (n := n) (j := 1) 0 b)
    (fun z => ⟨(z.1, (fun _ => z.2, 0)), Prod.ext rfl (sub_zero z.2)⟩) ?_
  have hd : fderiv ℝ (id : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) X =
      ContinuousLinearMap.id ℝ _ := fderiv_id
  have hcc := tendsto_edge_chartChange (η := η) hF hx hx (ψ := id) contDiff_id rfl
    (by rw [hd]; exact injective_id)
    (Eventually.of_forall fun z _ => by
      rw [Prod.map_id, fderiv_id]
      exact (ContinuousAlternatingMap.ext fun _ => rfl))
    (inv_pos.2 hc) 1 u₀ hab
  have key := tendsto_nhds_unique hcc (tendsto_edge_self hF hx 1 u₀ hab)
  simp only [hd, hb, h0, sub_zero, inv_inv, ContinuousLinearMap.id_apply, ← hX] at key ⊢
  refine Eq.trans ?_ key
  have hdd : ∀ Y, fderiv ℝ (fderiv ℝ
      (id : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))) Y = 0 := fun Y => by
    rw [show fderiv ℝ (id : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =
      fun _ => ContinuousLinearMap.id ℝ _ from funext fun _ => fderiv_id]
    simp
  ext z
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  simp [changedEdgeDeriv, interiorEdgeDeriv, hdd]

/-- **The limit of a form of any degree which sums with its reversal to a smooth form.** -/
theorem exists_symmetricEdgeLimit_of_add_swap {P : PolarisedManifold n} {m : ℕ}
    {η D : P.PairForm m} (hη : IsSmoothOnTwoPoints P η)
    (hD : ∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y →
      ContDiffAt ℝ ∞ (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (y, y) D)
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (y, y) (y, y)))
    (hDeq : ∀ y : P.M × P.M, y.1 ≠ y.2 → ∀ w,
      D y w = η y w + η y.swap fun i => ((w i).2, (w i).1)) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    ∃ α δ, IsSymmetricEdgeForm α δ ∧
      ∀ (j : ℕ) (ε : ℝ) (u : ConfigurationVector n j 1) (a b : Fin (j + 2)),
        interiorRelative ε u a ≠ interiorRelative ε u b →
        Tendsto (fun t =>
          (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ
            from η (interiorPoints x ε t (0, u) a, interiorPoints x ε t (0, u) b)
            ).compContinuousLinearMap
            ((show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z a)
                (0, u)).prod
            (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z b)
                (0, u))))
          (𝓝[>] 0) (𝓝 (edgeTerm α ε u (a, b))) := by
  obtain ⟨F, hF⟩ := hη.2 x
  set e := extChartAt (𝓡∂ (n + 1)) x with he
  set X := e x with hX
  set α := edgeLimitForm F X
  let Dc := Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) D
  let δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m]→L[ℝ] ℝ :=
    (Dc (X, X)).compContinuousLinearMap
      ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))
  refine ⟨α, δ, ⟨fun w hw v i c hv => nearbyExtension_radial_eq_zero_of_degree hF hx hw v i c hv,
    fun w hw c hc => edgeLimitForm_smul hF hx hw hc, fun w hw => ?_⟩,
    fun j ε u a b hab => tendsto_edge_self hF hx ε u hab⟩
  -- the pair of the first and the third point, in direction `w`
  let u₀ : ConfigurationVector n 1 1 := (fun _ => w, 0)
  let b : Fin (1 + 2) := Fin.succ (Fin.succ 0)
  have h0 : interiorRelative 1 u₀ (0 : Fin (1 + 2)) = 0 := rfl
  have hb : interiorRelative 1 u₀ b = w := rfl
  have hab : interiorRelative 1 u₀ 0 ≠ interiorRelative 1 u₀ b := by
    rw [h0, hb]; exact hw.symm
  refine eq_of_compContinuousLinearMap_eq (A := interiorEdgeDeriv (n := n) (j := 1) 0 b)
    (fun z => ⟨(z.1, (fun _ => z.2, 0)), Prod.ext rfl (sub_zero z.2)⟩) ?_
  have hA := tendsto_edge_self (η := η) hF hx 1 u₀ hab
  have hB := tendsto_edge_self (η := η) hF hx 1 u₀ hab.symm
  obtain ⟨hnhds, -⟩ := interior_chart_facts hx
  let g : Fin (1 + 2) → ℝ → InteriorSpace n 1 → EuclideanSpace ℝ (Fin (n + 1)) := fun v t z =>
    X + z.1 + t • interiorRelative 1 z.2 v
  let L : Fin (1 + 2) → ℝ → InteriorSpace n 1 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun v t =>
    ContinuousLinearMap.fst ℝ _ _ +
      t • (interiorRelativeDeriv v).comp (ContinuousLinearMap.snd ℝ _ _)
  have hg : ∀ v t (z : InteriorSpace n 1), HasFDerivAt (g v t) (L v t) z := fun v t z =>
    ((hasFDerivAt_fst).const_add X).add
      (((hasFDerivAt_interiorRelative 1 z.2 v).comp z hasFDerivAt_snd).const_smul t)
  have hgt : ∀ v, Tendsto (fun t => g v t (0, u₀)) (𝓝[>] 0) (𝓝 X) := fun v =>
    ((by fun_prop : Continuous fun t => g v t (0, u₀)).tendsto' 0 X (by simp [g])).mono_left
      nhdsWithin_le_nhds
  let pairD : ℝ → InteriorSpace n 1 [⋀^Fin m]→L[ℝ] ℝ := fun t =>
    (Dc (g 0 t (0, u₀), g b t (0, u₀))).compContinuousLinearMap ((L 0 t).prod (L b t))
  have hsum : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ
        from η (interiorPoints x 1 t (0, u₀) 0, interiorPoints x 1 t (0, u₀) b)
        ).compContinuousLinearMap
        ((show InteriorSpace n 1 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n 1) (𝓡∂ (n + 1)) (fun z => interiorPoints x 1 t z 0)
            (0, u₀)).prod
        (show InteriorSpace n 1 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n 1) (𝓡∂ (n + 1)) (fun z => interiorPoints x 1 t z b)
            (0, u₀))) +
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ
        from η (interiorPoints x 1 t (0, u₀) b, interiorPoints x 1 t (0, u₀) 0)
        ).compContinuousLinearMap
        ((show InteriorSpace n 1 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n 1) (𝓡∂ (n + 1)) (fun z => interiorPoints x 1 t z b)
            (0, u₀)).prod
        (show InteriorSpace n 1 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n 1) (𝓡∂ (n + 1)) (fun z => interiorPoints x 1 t z 0)
            (0, u₀))) = pairD t := by
    filter_upwards [(hgt 0).eventually (interior_mem_nhds.2 hnhds),
      (hgt b).eventually (interior_mem_nhds.2 hnhds), self_mem_nhdsWithin]
      with t ha' hb' (ht : 0 < t)
    have hsrc : ∀ v, (g v t (0, u₀) ∈ interior e.target) →
        ∀ᶠ z in 𝓝 ((0, u₀) : InteriorSpace n 1), g v t z ∈ e.target := fun v hv =>
      (hg v t (0, u₀)).continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hv)
    have h1 := comp_prod_mfderiv_eq (I := 𝓡∂ (n + 1)) D
      (f := fun z => interiorPoints x 1 t z 0) (f' := fun z => interiorPoints x 1 t z b)
      (g := g 0 t) (g' := g b t) (z := ((0, u₀) : InteriorSpace n 1)) (x₀ := x)
      (hg 0 t _).differentiableAt (hsrc 0 ha') EventuallyEq.rfl
      (hg b t _).differentiableAt (hsrc b hb') EventuallyEq.rfl
    rw [(hg 0 t _).fderiv, (hg b t _).fderiv] at h1
    have hne : interiorPoints x 1 t (0, u₀) 0 ≠ interiorPoints x 1 t (0, u₀) b := by
      intro heq
      have h := e.symm.injOn (show g 0 t (0, u₀) ∈ e.symm.source from interior_subset ha')
        (show g b t (0, u₀) ∈ e.symm.source from interior_subset hb') heq
      simp [g, h0, hb, ht.ne', hw] at h
    refine Eq.trans (ContinuousAlternatingMap.ext fun z => ?_) h1
    simp only [ContinuousAlternatingMap.add_apply]
    refine Eq.trans ?_ (hDeq (_, _) hne _).symm
    rfl
  have hlim : Tendsto pairD (𝓝[>] 0)
      (𝓝 ((Dc (X, X)).compContinuousLinearMap ((L 0 0).prod (L b 0)))) := by
    refine Manifold.contDiff_alternating_compContinuousLinearMap.continuous.continuousAt.tendsto
      |>.comp (Tendsto.prodMk_nhds ?_ ?_)
    · have hc : ContinuousAt Dc (X, X) := by
        have h := (hD x hx).continuousAt
        rwa [extChartAt_prod] at h
      exact hc.tendsto.comp ((hgt 0).prodMk_nhds (hgt b))
    · refine ((Continuous.tendsto ?_ 0)).mono_left nhdsWithin_le_nhds
      have hL : ∀ v, Continuous (L v) := fun v =>
        continuous_const.add (continuous_id.smul continuous_const)
      exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((hL 0).prodMk (hL b))
  have key := tendsto_nhds_unique ((hA.add hB).congr' hsum) hlim
  ext z
  have h := congrArg (fun f : InteriorSpace n 1 [⋀^Fin m]→L[ℝ] ℝ => f z) key
  simp only [h0, hb, sub_zero, zero_sub, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply] at h ⊢
  simp only [δ, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine Eq.trans ?_ (h.trans (congrArg _ (funext fun i => by simp [L, interiorEdgeDeriv])))
  congr 1
  refine congrArg _ (funext fun i => ?_)
  simp [interiorEdgeDeriv, neg_sub]

/-- **The limit of a propagator symmetric up to a smooth form**, for even `n`. -/
theorem exists_symmetricEdgeLimit {P : PolarisedManifold n} {η : P.PairForm n} (hn : Even n)
    (hη : IsSmoothOnTwoPoints P η) (hs : IsSymmetricUpToSmooth η) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    ∃ α δ, IsSymmetricEdgeForm α δ ∧
      ∀ (j : ℕ) (ε : ℝ) (u : ConfigurationVector n j 1) (a b : Fin (j + 2)),
        interiorRelative ε u a ≠ interiorRelative ε u b →
        Tendsto (fun t =>
          (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
            from η (interiorPoints x ε t (0, u) a, interiorPoints x ε t (0, u) b)
            ).compContinuousLinearMap
            ((show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z a)
                (0, u)).prod
            (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z b)
                (0, u))))
          (𝓝[>] 0) (𝓝 (interiorEdgeForm α ε u (a, b)).2) := by
  obtain ⟨D, hD, hDeq⟩ := hs
  exact exists_symmetricEdgeLimit_of_add_swap hη hD (fun y hy w => by
    rw [hDeq y hy w, hn.add_one.neg_one_pow, neg_one_mul, sub_neg_eq_add]) hx

end QuantisationTheory.BVBFV
