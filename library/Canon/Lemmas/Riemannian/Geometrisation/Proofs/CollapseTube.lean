/-
A tube with essential core at the anchors with loops that do not die.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.AnchorModel
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.CollapseTori
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.FlatTorus
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.LoopImages
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.ModelGroup
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.ModelTube
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorusLoops
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TubeLoops

/-!
# Tubes at the anchors with loops that do not die

At anchors of a collapse of a closed orientable irreducible manifold without collared tori injective
on fundamental groups, where the balls have loops that are not null-homotopic, a subsequence
rescaled converges to a non-negatively curved
model.  The model is not closed and its group is infinite, so it has a tube or a torus, which
gives the manifold a tube with essential core whose boundary is near the anchor and whose exterior
sees the balls about the anchor with amenable images
(`Geometrisation.exists_tube_of_nonnull_anchor`).

Route: otherwise the group of the model dies in the manifold, or is that of the manifold, which
would then be cyclic.
-/

noncomputable section

open Bundle Set Filter Function Topology MeasureTheory SingularSubdivision
open scoped Manifold ContDiff
open Canon (SolidTorus IsTube tubeCore knotExterior)
open Manifold3.CoreExterior (coreLoop)

set_option maxSynthPendingDepth 3

namespace Geometrisation

open Riemannian

/-- An element of the group of the circle dies under a null-homotopic map. -/
private theorem map_circle_eq_one {M : Type*} [TopologicalSpace M] {f : C(Circle, M)}
    (hf : f.Nullhomotopic) {z : Circle} (a : FundamentalGroup Circle z) :
    FundamentalGroup.map f z a = 1 := by
  induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap γ
  exact ((FundamentalGroup.representsLoop_fromPath γ ℓ hℓ).map f).eq_one_iff_nullhomotopic.2
    (hf.comp_left ℓ)

/-- The models in `H` give tubes in `M`: every compact set of `H` lies in one whose embeddings in
`M`, if a loop of the small one survives, give tubes with essential core, boundary in the image of
a fixed compact set and amenable images of the small one outside them. -/
private def GivesTubes (H M : Type) [TopologicalSpace H] [TopologicalSpace M] : Prop :=
  ∃ C : Set H, IsCompact C ∧ ∀ K : Set H, IsCompact K → ∃ W, IsCompact W ∧ K ⊆ W ∧ C ⊆ W ∧
    ∀ Φ : OpenPartialHomeomorph H M, W ⊆ Φ.source →
      (∃ u, ∃ γ : Path u u, (∀ t, γ t ∈ Φ '' K) ∧ ¬ γ.Homotopic (Path.refl u)) →
      ∃ (τ : SolidTorus → M) (hτ : IsTube τ), ¬ (coreLoop hτ).Nullhomotopic ∧
        τ '' range SolidTorus.boundaryMap ⊆ Φ '' C ∧
        ∀ S : Set M, S ⊆ Φ '' K → HasAmenableImage
          (⟨Set.inclusion (inter_subset_right : S ∩ knotExterior τ ⊆ knotExterior τ),
            continuous_inclusion _⟩ : C(↥(S ∩ knotExterior τ), ↥(knotExterior τ)))

/-- **A surviving loop.** Let a map of a compact space carry the group of `H` up to torsion.  If a
loop of a compact set survives in a torsion-free space, so does the group of the compact space. -/
private theorem exists_compact_survivor {H T : Type} [TopologicalSpace H] [T2Space H]
    [ConnectedSpace H] [SecondCountableTopology H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H]
    [TopologicalSpace T] [CompactSpace T] (c : C(T, H)) (t₀ : T)
    (hpow : ∀ a : FundamentalGroup H (c t₀), ∃ m : ℕ, 0 < m ∧ ∃ b,
      a ^ m = FundamentalGroup.map c t₀ b) {K : Set H} (hK : IsCompact K) :
    ∃ W, IsCompact W ∧ K ⊆ W ∧ range c ⊆ W ∧ ∀ {M : Type} [TopologicalSpace M]
      (Φ : OpenPartialHomeomorph H M), W ⊆ Φ.source →
      (∀ (y : M) (a : FundamentalGroup M y), IsOfFinOrder a → a = 1) →
      (∃ u, ∃ γ : Path u u, (∀ t, γ t ∈ Φ '' K) ∧ ¬ γ.Homotopic (Path.refl u)) →
      ∀ f : C(T, M), (∀ t, f t = Φ (c t)) → ∃ b, FundamentalGroup.map f t₀ b ≠ 1 := by
  have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) H
  have : LocallyPathConnectedSpace H :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) H
  have : PathConnectedSpace H := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : TopologicalSpace.MetrizableSpace H :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable H
  obtain ⟨W, hW, hKW, hcW, hdie⟩ :=
    _root_.LocalModels.exists_compact_null (EuclideanSpace ℝ (Fin 3)) c t₀ hpow hK
  refine ⟨W, hW, hKW, hcW, fun {M} _ Φ hΦ htf ⟨u, γ, hγ, hne⟩ f hf => ?_⟩
  by_contra hall
  push Not at hall
  let F : C(W, M) := ⟨fun y => Φ y,
    Φ.continuousOn.comp_continuous continuous_subtype_val fun y => hΦ y.2⟩
  obtain ⟨k, hk, rfl⟩ : u ∈ Φ '' K := γ.source ▸ hγ 0
  choose a ha haγ using hγ
  have has : ∀ t, a t ∈ Φ.source := fun t => hΦ (hKW (ha t))
  have heq : ∀ t, a t = Φ.symm (γ t) := fun t => by rw [← haγ t, Φ.left_inv (has t)]
  have hac : Continuous a := by
    rw [funext heq]
    exact Φ.continuousOn_symm.comp_continuous γ.continuous fun t => haγ t ▸ Φ.map_source (has t)
  let δ : Path (⟨k, hKW hk⟩ : W) ⟨k, hKW hk⟩ :=
    { toFun := fun t => ⟨a t, hKW (ha t)⟩
      continuous_toFun := hac.subtype_mk _
      source' := Subtype.ext ((heq 0).trans (by rw [γ.source, Φ.left_inv (hΦ (hKW hk))]))
      target' := Subtype.ext ((heq 1).trans (by rw [γ.target, Φ.left_inv (hΦ (hKW hk))])) }
  have hδ : δ.map F.continuous = γ := Path.ext (funext haγ)
  refine hne (hδ ▸ hdie F htf (fun c' hc' b => ?_) ⟨k, hKW hk⟩ hk δ ha)
  obtain rfl : f = F.comp c' := ContinuousMap.ext fun t => (hf t).trans (congrArg Φ (hc' t)).symm
  exact hall b

variable {H : Type} [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
  [ConnectedSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H]
  (gH : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : H => TangentSpace (𝓡 3) x))
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- **A model with infinite cyclic group gives tubes.** -/
private theorem givesTubes_of_isCyclic [NoncompactSpace H] (hg : Riemannian.IsComplete gH)
    (hK : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) H, ∀ y ∈ e.target,
      ∀ u v : EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ ![u, v] →
        0 ≤ sectionalCurvature (chartMetric gH.inner e) y u v)
    (p : H) [IsCyclic (FundamentalGroup H p)] [Infinite (FundamentalGroup H p)]
    (o : Manifold.Orientation (𝓡 3) M)
    (hemb : ∀ K : Set H, IsCompact K → ∃ e : OpenPartialHomeomorph H M, K ⊆ e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (htf : ∀ (y : M) (a : FundamentalGroup M y), IsOfFinOrder a → a = 1) : GivesTubes H M := by
  obtain ⟨τ, hτ, hgen, hconn, hgroup⟩ := exists_tube_of_cyclic_model gH hg hK p o hemb
  obtain ⟨z, hz⟩ : ∃ z, z ∉ range τ := (ne_univ_iff_exists_notMem _).1 fun h =>
    noncompact_univ H (h ▸ isCompact_range hτ.isEmbedding.continuous)
  have hzext : z ∈ knotExterior τ :=
    (hτ.knotExterior_union_range.symm ▸ mem_univ z : z ∈ knotExterior τ ∪ range τ).resolve_right hz
  obtain ⟨-, A, hA, hAc⟩ := hgroup ⟨z, hzext⟩
  refine ⟨range τ, isCompact_range hτ.isEmbedding.continuous, fun K hKc => ?_⟩
  obtain ⟨W₁, hW₁, hKW₁, -, hsurv⟩ := exists_compact_survivor (coreLoop hτ) 1
    (fun a => ⟨1, one_pos, (hgen a).imp fun b hb => (pow_one a).trans hb.symm⟩) hKc
  obtain ⟨W₂, hW₂, hKW₂, hτW₂, htube⟩ :=
    exists_compact_tube_loops (EuclideanSpace ℝ (Fin 3)) hτ hconn A hAc hKc
  refine ⟨W₁ ∪ W₂, hW₁.union hW₂, hKW₁.trans subset_union_left, hτW₂.trans subset_union_right,
    fun Φ hΦ hbad => ?_⟩
  obtain ⟨hτ', hloops⟩ := htube Φ (subset_union_right.trans hΦ)
  refine ⟨Φ ∘ τ, hτ', fun hnull => ?_, ?_, fun S hS u => ?_⟩
  · obtain ⟨b, hb⟩ := hsurv Φ (subset_union_left.trans hΦ) htf hbad (coreLoop hτ') fun _ => rfl
    exact hb (map_circle_eq_one hnull b)
  · rw [image_comp]
    exact image_mono (image_subset_range _ _)
  · set i : C(↥(S ∩ knotExterior (Φ ∘ τ)), ↥(knotExterior (Φ ∘ τ))) :=
      ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
    obtain ⟨F, -, hF, B, hB, hBc⟩ := hloops (i u) (hS u.2.1)
    have hle : (FundamentalGroup.map i u).range ≤ F := by
      rintro _ ⟨q, rfl⟩
      induction q using Path.Homotopic.Quotient.ind with | mk δ => ?_
      exact hF (δ.map i.continuous) fun t => hS (δ t).2.1
    exact (hasInvariantMean_of_virtuallyAbelian B hBc).of_injective
      (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

omit [IsManifold (𝓡 3) ∞ H] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- **A model with a torus gives tubes.** -/
private theorem givesTubes_of_torus [SecondCountableTopology M] [PathConnectedSpace M]
    {e : Canon.Torus × ℝ → H} (he : IsOpenEmbedding e)
    (hfin : ∀ a, (FundamentalGroup.map (⟨fun t => e (t, 0), he.continuous.comp (by fun_prop)⟩ :
      C(Canon.Torus, H)) a).range.FiniteIndex)
    (hgroup : ∀ z : ((range fun t => e (t, 0))ᶜ : Set H),
      ∃ A : Subgroup (FundamentalGroup _ z), A.FiniteIndex ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hirr : Manifold3.IsIrreducible M)
    (hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1)))
    (htf : ∀ (y : M) (a : FundamentalGroup M y), IsOfFinOrder a → a = 1) : GivesTubes H M := by
  let c : C(Canon.Torus, H) := ⟨fun t => e (t, 0), he.continuous.comp (by fun_prop)⟩
  set C : Set H := e '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have hC : IsCompact C := (isCompact_univ.prod isCompact_Icc).image he.continuous
  have hcC : range c ⊆ C := range_subset_iff.2 fun t => ⟨(t, 0), ⟨trivial, by norm_num⟩, rfl⟩
  refine ⟨C, hC, fun K hK => ?_⟩
  obtain ⟨W₁, hW₁, hKW₁, -, hsurv⟩ := exists_compact_survivor c (1, 1) (fun a => by
    have := hfin (1, 1)
    obtain ⟨m, hm, -, b, hb⟩ :=
      Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero
        (H := (FundamentalGroup.map c (1, 1)).range)) a
    exact ⟨m, hm, b, hb.symm⟩) hK
  obtain ⟨W₂, hW₂, -, hloops⟩ := exists_compact_torus_loops (EuclideanSpace ℝ (Fin 3)) he hgroup hK
  refine ⟨W₁ ∪ W₂ ∪ C, (hW₁.union hW₂).union hC,
    (hKW₁.trans subset_union_left).trans subset_union_left, subset_union_right,
    fun Φ hΦ hbad => ?_⟩
  -- squeeze the collar into the compact set
  let ι : Canon.Torus × ℝ → H :=
    fun p => e (p.1, ((Homeomorph.unitBall p.2 : Metric.ball (0 : ℝ) 1) : ℝ))
  have hι : IsOpenEmbedding ι := he.comp (IsOpenEmbedding.id.prodMap
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding))
  have hιs : range ι ⊆ Φ.source := range_subset_iff.2 fun p => hΦ (Or.inr ⟨_, ⟨trivial,
    Ioo_subset_Icc_self (by simpa [Real.ball_eq_Ioo] using (Homeomorph.unitBall p.2).2)⟩, rfl⟩)
  have hΦι : IsOpenEmbedding (Φ ∘ ι) := .of_continuous_injective_isOpenMap
    (Φ.continuousOn.comp_continuous hι.continuous fun q => hιs (mem_range_self q))
    (fun q q' h => hι.injective (Φ.injOn (hιs (mem_range_self q)) (hιs (mem_range_self q')) h))
    fun V hV => by
      rw [image_comp]
      exact Φ.isOpen_image_of_subset_source (hι.isOpenMap V hV) ((image_subset_range ι V).trans hιs)
  have h0 : ∀ t, (Φ ∘ ι) (t, 0) = Φ (c t) := fun t => by simp [ι, c]
  obtain ⟨b, hb⟩ := hsurv Φ ((subset_union_left.trans subset_union_left).trans hΦ) htf hbad
    ⟨fun t => (Φ ∘ ι) (t, 0), hΦι.continuous.comp (by fun_prop)⟩ h0
  obtain ⟨τ, hτ, hess, hτb⟩ := exists_tube_of_torus hirr hnt hΦι hb
  have hbd : τ '' range SolidTorus.boundaryMap = Φ '' range c := by
    rw [hτb, ← range_comp]
    exact congrArg range (funext h0)
  exact ⟨τ, hτ, hess, hbd ▸ image_mono hcC,
    hloops Φ ((subset_union_right.trans subset_union_left).trans hΦ) τ hτ hbd⟩

/-- **A tube near the anchors with loops that do not die.** -/
theorem exists_tube_of_nonnull_anchor {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : Manifold3.IsIrreducible M)
    (x : M) [Infinite (FundamentalGroup M x)]
    (hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1)))
    {rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ} (hrbar : ∀ j, 0 < rbar j)
    (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hctrl : ∀ i, HasLocalControl (g i) (φ i) rbar K) {w : ℝ} (hw : 0 < w)
    (z : ℕ → M) {s ε : ℕ → ℝ} (hε0 : Tendsto ε atTop (𝓝 0))
    (ha : ∀ i, IsAnchor (g i) w (ε i) (z i) (s i))
    (hbad : ∀ i, ∃ u, ∃ γ : Path u u,
      (∀ t, γ t ∈ Riemannian.ball (g i) (z i) (21 * s i)) ∧ ¬ γ.Homotopic (Path.refl u)) :
    ∃ D : ℝ, ∀ A : ℝ, ∃ᶠ i in atTop, ∃ (τ : SolidTorus → M) (hτ : IsTube τ),
      ¬ (coreLoop hτ).Nullhomotopic ∧
      τ '' range SolidTorus.boundaryMap ⊆ Riemannian.ball (g i) (z i) (D * s i) ∧
      HasAmenableImage (⟨Set.inclusion (inter_subset_right :
          Riemannian.ball (g i) (z i) (A * s i) ∩ knotExterior τ ⊆ knotExterior τ),
        continuous_inclusion _⟩ : C(↥(Riemannian.ball (g i) (z i) (A * s i) ∩ knotExterior τ),
          ↥(knotExterior τ))) := by
  obtain ⟨o⟩ := id hor
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hinf : ∀ y : M, Infinite (FundamentalGroup M y) := fun y => Infinite.of_injective _
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y).injective
  have htf : ∀ (y : M) (a : FundamentalGroup M y), IsOfFinOrder a → a = 1 := fun y a hy => by
    have := hinf y
    exact eq_one_of_isOfFinOrder hor hirr hy
  obtain ⟨H, _, _, _, _, _, _, _, gH, p, ψ, R, hψ, hcompl, hK, hmodel⟩ :=
    exists_model_at_nonnull_anchors hor hirr x hnt hrbar g hφ hctrl hw z s ε hε0 ha hbad
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨gH.toRiemannianMetric⟩
  have hemb : ∀ Q : Set H, IsCompact Q → ∃ e : OpenPartialHomeomorph H M, Q ⊆ e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target :=
    fun Q hQ => by
      obtain ⟨-, Φ, h1, h2, h3, -⟩ := (hmodel Q hQ 0).exists
      exact ⟨Φ, h1, h2, h3⟩
  set L : ℝ → Set H := fun r =>
    {y | Manifold.riemannianEDist (𝓡 3) p y ≤ ENNReal.ofReal r}
  have hL : ∀ r, IsCompact (L r) := fun r => isCompact_setOf_riemannianEDist_le gH hcompl p r
  have hbl : ∀ {r r' : ℝ}, r ≤ r' → Riemannian.ball gH p r ⊆ L r' := fun h y hy =>
    le_of_lt (a := Manifold.riemannianEDist _ p y) (Riemannian.ball_subset_ball gH p h hy)
  suffices hgive : GivesTubes H M by
    obtain ⟨C, hC, hgive⟩ := hgive
    obtain ⟨b, hb⟩ := hC.elim_directed_cover (fun b : ℕ => Riemannian.ball gH p b)
      (fun b => Riemannian.isOpen_ball gH p b) (fun y _ => mem_iUnion.2
        ((exists_nat_gt (Manifold.riemannianEDist (𝓡 3) p y).toReal).imp fun b hb =>
          (ENNReal.lt_ofReal_iff_toReal_lt
            (Riemannian.riemannianEDist_ne_top_of_preconnected gH p y)).2 hb))
      (Monotone.directed_le fun a b hab => Riemannian.ball_subset_ball gH p (Nat.cast_le.2 hab))
    refine ⟨2 * b + 1, fun A => hψ.tendsto_atTop.frequently (Eventually.frequently ?_)⟩
    set r : ℝ := max R (2 * (|A| + 2))
    obtain ⟨W, hW, hLW, hCW, hΦW⟩ := hgive (L r) (hL r)
    filter_upwards [hmodel W hW (max A b)] with i hi
    obtain ⟨Φ, hWΦ, -, -, hcover, hmove, q, δ, u, γ, hδ, hne⟩ := hi
    obtain ⟨τ, hτ, hess, hbd, hamen⟩ := hΦW Φ hWΦ
      ⟨u, γ, fun t => ⟨δ t, hbl (le_max_left _ _) (hδ t).1, (hδ t).2.2⟩, hne⟩
    refine ⟨τ, hτ, hess, fun y hy => ?_, hamen _ ((hcover A (le_max_left _ _)).trans
      (image_mono (hbl (le_max_right _ _))))⟩
    obtain ⟨y, hy', rfl⟩ := hbd hy
    exact hmove b (le_max_right _ _) y (hb hy')
  obtain hfin | hinfH := finite_or_infinite (FundamentalGroup H p)
  · -- its group is infinite
    exfalso
    obtain ⟨W, hW, hLW, -, hsurv⟩ := exists_compact_survivor (T := Unit)
      (ContinuousMap.const _ p) ()
      (fun (a : FundamentalGroup H p) => ⟨orderOf a, (isOfFinOrder_of_finite a).orderOf_pos, 1,
        (pow_orderOf_eq_one a).trans (map_one _).symm⟩) (hL R)
    obtain ⟨i, Φ, hΦ, -, -, -, -, q, δ, u, γ, hδ, hne⟩ := (hmodel W hW 0).exists
    obtain ⟨b, hb⟩ := hsurv Φ hΦ htf ⟨u, γ, fun t => ⟨δ t, hbl le_rfl (hδ t).1, (hδ t).2.2⟩, hne⟩
      (ContinuousMap.const _ (Φ p)) fun _ => rfl
    obtain rfl : b = 1 := Subsingleton.elim _ _
    exact hb (map_one _)
  by_cases hab2 : ∀ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup H p, ¬ Injective f
  · have := isCyclic_fundamentalGroup_model gH hcompl hK hab2
    exact givesTubes_of_isCyclic gH hcompl hK p o hemb htf
  push Not at hab2
  obtain ⟨f, hf⟩ := hab2
  obtain ⟨e, he, hfin, hgroup⟩ := exists_torus_of_flat_model gH hcompl hK hf o hemb
  exact givesTubes_of_torus he hfin (fun y => (hgroup y).2) hirr hnt htf

end Geometrisation
