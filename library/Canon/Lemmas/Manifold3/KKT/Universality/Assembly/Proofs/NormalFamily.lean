/-
The propagators in normal form of a realisation of a trivalent graph.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.LeafPairs
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.ModelSupport
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.Normal
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.Proofs.Family
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.Realisation
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.NodePotential

/-!
# Propagators in normal form on a realisation

For a realisation of a trivalent graph in the sphere the manifolds of the surgeries along the
solid tori of its squeezed atlases carry propagators in pieces whose forms at pairs of points of
two members are the contraction of the graph, with the signs `1` and `-1`.

## Main results

* `Manifold3.KKT.exists_normal_splitPropagators`.
-/

open Set Function Clasper
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold Node NormalForm

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

/-- The covector of a one-form at a point. -/
def oneFormCovector {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] {x : M}
    (φ : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : E₃ →ₗ[ℝ] ℝ :=
  (show E₃ [⋀^Fin 1]→L[ℝ] ℝ from φ).toMultilinearMap.toLinearMap ![0] 0

theorem oneFormCovector_apply {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] {x : M}
    (φ : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (u : E₃) : oneFormCovector φ u = φ ![u] := by
  have e : Function.update (![0] : Fin 1 → E₃) 0 u = ![u] := by
    funext j; fin_cases j; simp
  exact congrArg (show E₃ [⋀^Fin 1]→L[ℝ] ℝ from φ) e

/-- **The propagators in normal form of a realisation.** -/
theorem exists_normal_splitPropagators {M : BordismB.ClosedOrientedManifold 3}
    (hM : M.orientation.Diffeomorphic (Manifold.sphereOrientation 3)) {k : ℕ}
    {D : Jacobi.Diagram (Fin k) Empty}
    {S : Fin k → GraphClasper M.orientation (∅ : Set M.carrier)}
    (hS : IsGraphRealisation D S) :
    ∃ (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) (U : Fin k → Set M.carrier)
      (P : SplitPropagators k),
      (∀ i, (S i).IsSurgeryTube (U i) (κ i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      (∀ t, IsIntegralHomologySphere (𝓡 3) (P.manifold t).carrier) ∧
      (∀ t : Finset (Fin k), IsTubeSurgery M.orientation
        (fun p : (Σ i : t, Fin (S i).numEdges × Bool) => κ p.1 p.2)
        (P.manifold t).orientation) ∧
      P.toSplitFamily.HasNormalForm D 1 (-1) := by
  classical
  have hM' := isIntegralHomologySphere_of_diffeomorphic_sphere hM
  have hrat := hM'.isRationalHomologySphere
  have : ConnectedSpace M.carrier := hrat.2.2.2.2.1
  obtain ⟨R⟩ := nonempty_realisationAtlas hS
  obtain ⟨W, hW, hsurg⟩ := R.exists_manifolds hM
  have hS' : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (R.nbhd i) (R.tube i) := fun i =>
    ⟨R.isYGraph i, R.isSurgeryTube i⟩
  have hne : ∀ t, Nonempty (W t).carrier := fun t => by
    have := (hW t).isRationalHomologySphere.2.2.2.2.1
    infer_instance
  obtain ⟨P₀, e, r, τ, T, hPW, hPK, hTK, hstd, heU, heK, hframe⟩ :=
    exists_baseData (O := R.nbhd) hne hS' R.isMemberSupport R.disjoint_nbhd hsurg R.isOpen_nbhd
      (fun i => (R.isMemberSupport i).spec.2.2.1) fun i => Subset.rfl
  obtain ⟨S₀, β, G, N, hsplit⟩ :=
    hstd.exists_splitPropagator (exists_extDeriv_eq_of_isRationalHomologySphere hrat)
  -- the forms of the members
  have hslot : ∀ i p,
      (R.ends i (Sum.inl (R.leafAt i p))).1 = (R.ends i (Sum.inr (Sum.inr (R.node i, p)))).1 :=
    fun i p => R.slot i p (R.node i)
  have hall : ∀ i (x : Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes × Fin 3),
      ∃ p, x = Sum.inl (R.leafAt i p) ∨ x = Sum.inr (Sum.inr (R.node i, p)) := by
    rintro i (l | d | ⟨n, p⟩)
    · exact ((R.bijective_leafAt i).2 l).imp fun p hp => Or.inl (by rw [hp])
    · exact (Fin.cast (R.numDiskLeaves_eq_zero i) d).elim0
    · exact ⟨p, Or.inr (by rw [R.node_eq i n])⟩
  choose f g θ hf hf0 hfv hg hg0 hθ hθv hdet0 hdet using fun i =>
    exists_memberForms (R.isAtlas i) (fun x t _ hw => R.tube_ends i x t hw) (hslot i) (hall i)
      (a := 1 / 12) (by norm_num) (by norm_num)
  let φ : Fin k → Fin 3 → (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
    fun i p x => angularForm (𝓡 3) (nodeWinding (R.χ i) (R.node i) p) x -
      Manifold.extDeriv (𝓡 3) (zeroForm (𝓡 3) (f i p)) x
  -- the leaf forms in the model, the change of the propagator and the open sets
  choose hθm hpull using fun i =>
    sectorForm_sub_fderiv_planeMap (R.isAtlas i) (hslot i) (fun _ => rfl) (g := g i) (hg i)
  choose K hK hKW hKsupp hKtriple using fun i =>
    exists_modelSupport (R.isAtlas i) (R.numDiskLeaves_eq_zero i) (R.node_eq i)
      (R.bijective_leafAt i).2 (hslot i)
  have he : ∀ v, ∀ p ∈ planeModel, R.chart v p ≠ e 0 := fun v p hp h =>
    heU v (h ▸ R.mapsTo_chart v hp)
  obtain ⟨Ξ, Om, hΞ, hΞs, -, hOm, hKOm, hOmW, hΞ0, hpair⟩ :=
    exists_leafPairForm hsplit.isPropagator R.isAtlas R.slot R.disjoint_ball R.ball_cores
      (Φ := R.chart) (fun _ => rfl) he (fun v w h => R.disjoint_chart h) hθm
      (α := fun v x p => θ v p x) (fun v p hp q u => (hθ v q _ _).trans (hpull v q p hp u))
      (isCompact_iUnion hK) (iUnion_subset hKW)
  have hchart0 : ∀ v, e 0 ∉ R.chart v '' planeModel := fun v => by
    rintro ⟨p, hp, h⟩
    exact he v p hp h
  have hnull : ∀ γ : M.carrier → M.carrier × M.carrier,
      (∀ y, (∀ v w, v ≠ w → ¬ ((γ y).1 ∈ R.chart v '' planeModel ∧
        (γ y).2 ∈ R.chart w '' planeModel))) → pullback (𝓡 3) I₂ γ Ξ = 0 := fun γ hγ => by
    funext y
    refine ContinuousAlternatingMap.ext fun u => ?_
    rw [pullback_apply, (hΞ0 (γ y) (hγ y)).1]
    rfl
  have hsplit' := hsplit.sub_extDeriv hΞ.isSmoothForm hΞs
    (hnull _ fun y v w _ h => hchart0 v h.1) (hnull _ fun y v w _ h => hchart0 w h.2)
    (hnull _ fun y v w hvw h => Set.disjoint_left.1 (R.disjoint_chart hvw) h.1 h.2)
  let O : Fin k → Set M.carrier := fun v => R.chart v '' Om
  have hO : ∀ v, IsOpen (O v) := fun v =>
    isOpen_image_of_injOn_of_finrank_eq_three (𝓡 3) (by simp) hOm
      (fun p hp => (contMDiffAt_planeMap (R.isAtlas v) (hslot v)
        (hOmW hp)).continuousAt.continuousWithinAt)
      ((injOn_planeMap (R.isAtlas v) (hslot v)).mono hOmW)
  have hOU : ∀ v, O v ⊆ R.nbhd v := fun v =>
    (image_mono hOmW).trans (R.mapsTo_chart v).image_subset
  have hKO : ∀ v, atlasSupport (R.χ v) ⊆ O v := fun v =>
    (hKsupp v).trans (image_mono ((subset_iUnion K v).trans hKOm))
  have hPK' : ∀ v, P₀.support v = atlasSupport (R.χ v) := congrFun hPK
  let P : GluedFamily R.tube O := ⟨P₀.manifold, P₀.gluing, P₀.support, hO,
    fun i j hij => (R.disjoint_nbhd hij).mono (hOU i) (hOU j), P₀.isCompact_support,
    fun v => (hPK' v).le.trans (hKO v), P₀.tube_mem⟩
  obtain ⟨η, hη, hloc, hnorm⟩ := exists_memberPropagators hrat R.disjoint_nbhd hOU P T hTK
    R.isAtlas (fun _ => rfl) (fun i x t _ hw => R.tube_ends i x t hw) hPK' R.isYGraph hslot
    heU heK hframe hsplit' (a := 1 / 12) (by norm_num) f hf
    (fun i p y hy => hf0 i p y (hPK' i ▸ hy)) φ (fun _ _ _ => rfl) hfv
  let c : Fin k → Fin 3 → Fin k → Fin 3 → ℝ := fun i p j q =>
    if D.slotPair (i, p) = (j, q) then 1 else 0
  have hsum : ∀ (i j : Fin k) (F : Fin 3 → Fin 3 → ℝ), ∑ p, ∑ q, c i p j q * F p q =
      ∑ p, ∑ q, if D.slotPair (i, p) = (j, q) then F p q else 0 := fun i j F =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by simp [c]
  have hbase : ∀ i j, i ≠ j → ∀ x ∈ O i, ∀ y ∈ O j, ∀ A B : E₃ × E₃,
      (S₀ + (β - Manifold.extDeriv I₂ Ξ)) (x, y) ![A, B] =
        ∑ p, ∑ q, c i p j q * (θ i p x A.1 * θ j q y B.2 - θ i p x B.1 * θ j q y A.2) :=
    fun i j hij x hx y hy A B => by
      rw [hsum, ← add_sub_assoc]
      exact hpair i j hij x hx y hy A B
  have hvanish : ∀ i j, i ≠ j → ∀ p, ∀ u : M.carrier → ℝ, u (e 0) = 0 →
      (∀ y ∈ (nodeCore (R.χ i) (R.node i) p)ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ u y) →
      (∀ y ∈ (nodeCore (R.χ i) (R.node i) p)ᶜ, y ≠ e 0 →
        Manifold.extDeriv (𝓡 3) (zeroForm (𝓡 3) u) y =
          coreForm (S₀ + (β - Manifold.extDeriv I₂ Ξ))
            (fun t => R.tube i (R.ends i (Sum.inr (Sum.inr (R.node i, p)))) (t, 0)) y -
            φ i p y) → ∀ y ∈ O j, u y = 0 := by
    intro i j hij p u hu0 hus hud y hy
    have hC : (fun q => R.χ i (Sum.inr (Sum.inr (R.node i))) (slotRot p q)) '' domeSupport ⊆
        atlasSupport (R.χ i) := fun z hz => Or.inr (mem_iUnion.2 ⟨(R.node i, p), hz⟩)
    have hCU : ∀ {z}, z ∈ atlasSupport (R.χ i) → z ∈ R.nbhd i := fun hz =>
      (R.isMemberSupport i).spec.2.2.1 hz
    have hyi : y ∉ R.nbhd i := Set.disjoint_right.1 (R.disjoint_nbhd hij) (hOU j hy)
    have hcurve : (fun t : ℝ => R.tube i (R.ends i (Sum.inr (Sum.inr (R.node i, p)))) (t, 0)) =
        fun t => R.χ i (Sum.inr (Sum.inr (R.node i))) (slotRot p (stdTube (t, 0))) :=
      funext fun t => R.tube_ends i _ t (by simp)
    have hec : e 0 ∉ nodeCore (R.χ i) (R.node i) p := by
      rintro ⟨t, ht⟩
      refine heU i (ht ▸ ?_)
      exact mem_iUnion.2 ⟨_, mem_image_of_mem _ (slotRot_stdTube_mem_chartDomain_of_norm_le_two
        (Sum.inr (Sum.inr (R.node i, p))) t (by simp))⟩
    refine potential_eq_zero (R.isAtlas i) (R.node i) p hsplit'.isPropagator
      (fun h => heU i (hCU (hC h))) (hf i p) (hf0 i p _ fun h => heU i (hCU h))
      (fun x hx => hus x fun h => hx (Or.inl h)) (hus _ hec).continuousAt hu0
      (fun x hx => ?_) (fun h => hyi (hCU (hC h))) (fun h => heU j (h ▸ hOU j hy))
      (hf0 i p y fun h => hyi (hCU h)) fun x hx a b => ?_
    · rw [hud x (fun h => hx (Or.inl h)) fun h => hx (Or.inr h), hcurve]
    · rw [hbase i j hij x (hKO i (hC hx)) y hy]
      simp
  have hform := hnorm c θ (fun i p x t w hw u => hθv i p x t w hw u) hbase hvanish
  subst hPW
  obtain ⟨number, hnum, hsum'⟩ := P.exists_asymptoticNumber_of_isYGraph T R.disjoint_nbhd hTK hS'
    hsurg hstd fun i w _ => heK i w
  obtain ⟨Q, hQ, hQW⟩ := P.exists_splitPropagators T η hloc e r hη number hnum hsum'
  refine ⟨R.tube, R.nbhd, Q, R.isSurgeryTube, R.disjoint_nbhd, fun t => ?_, fun t => ?_, ?_⟩
  · rw [hQW t]
    exact hW t
  · rw [hQW t]
    exact hsurg t
  rw [hQ]
  let α : Fin k → Bool → M.carrier → Fin 3 → E₃ →ₗ[ℝ] ℝ := fun i b x p =>
    if b then θ i p x + oneFormCovector (φ i p x) else θ i p x
  have hα : ∀ i b x p u, α i b x p u = θ i p x u + if b then φ i p x ![u] else 0 := by
    intro i b x p u
    cases b
    · simp [α]
    · simp [α, oneFormCovector_apply]
  have hOchart : ∀ i, O i ⊆ ⋃ d, R.χ i d '' chartDomain d := hOU
  have key := SplitFamily.hasNormalForm_of_members (P := P.toSplitFamily η hloc) (D := D)
    (lam := 1) R.disjoint_nbhd hOU P.gluing (fun _ _ => rfl) R.isAtlas (fun _ => rfl)
    (fun i x t _ hw => R.tube_ends i x t hw) hslot
    (fun i => (hKtriple i).trans (image_mono ((subset_iUnion K i).trans hKOm)))
    (σ := fun _ => 1) α ?_ ?_ ?_
  · simpa using key
  · intro i x hx
    funext u
    exact (congrArg Matrix.det (Matrix.ext fun a b => by simp [hα])).trans
      (hdet0 i x (hOchart i hx) u)
  · intro i x hx hxc u
    have hnode : ∀ p, x ∉ nodeCore (R.χ i) (R.node i) p := by
      rintro p ⟨t, rfl⟩
      refine hxc (mem_coresOn.2 ⟨⟨i, R.ends i (Sum.inr (Sum.inr (R.node i, p)))⟩,
        mem_memberSet.2 (Finset.mem_singleton_self i), t, ?_⟩)
      exact R.tube_ends i _ t (by simp)
    refine (congrArg Matrix.det (Matrix.ext fun a b => ?_)).trans
      (hdet i x (hOchart i hx) hnode (fun _ => 1) u)
    simp [hα, φ]
  · intro I i j hij x hx hxc y hy hyc A B
    refine (hform I i j hij x hx hxc y hy hyc A B).trans ?_
    rw [one_mul, hsum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [hα, decide_eq_true_eq]
    by_cases hiI : i ∈ I <;> by_cases hjI : j ∈ I <;> simp [hiI, hjI]

end Manifold3.KKT

end
