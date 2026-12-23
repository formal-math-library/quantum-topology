/-
The model at anchors with loops that are not null-homotopic.
-/
import Canon.Bridge.Proofs.Manifold3.NotCyclic
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.Anchor
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.ModelEmbedding
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.Models
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.ClosedFlatTorus
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorsionFree

/-!
# The model at anchors with non-null loops

In a closed orientable irreducible 3-manifold with infinite fundamental group and without a
collared torus injective on fundamental groups, anchors of collapse with loops nearby that are not
null-homotopic have along a subsequence a
complete non-compact non-negatively curved model, whose large pieces embed around the anchors,
carrying loops of a fixed ball onto the loops at the anchors
(`Geometrisation.exists_model_at_nonnull_anchors`).  The model is not compact: it would be the
manifold itself, whose group would be cyclic, or which would be flat and have such a torus.
-/

open Bundle Set MeasureTheory Filter Function Topology
open scoped Manifold ContDiff Topology
open Manifold3 (IsIrreducible)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Geometrisation

open Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A complete non-negatively curved manifold whose compact subsets embed smoothly in `M` is not
compact, if `M` has no collared torus injective on fundamental groups. -/
theorem noncompactSpace_of_embeddings (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hirr : IsIrreducible M) (x : M) [Infinite (FundamentalGroup M x)]
    (hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1)))
    {H : Type} [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H]
    (gH : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun y : H => TangentSpace (𝓡 3) y)) (hcompl : IsComplete gH)
    (hK : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) H, ∀ y ∈ e.target,
      ∀ u v : EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ ![u, v] →
        0 ≤ sectionalCurvature (chartMetric gH.inner e) y u v)
    (hemb : ∀ K : Set H, IsCompact K → ∃ Φ : OpenPartialHomeomorph H M, K ⊆ Φ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target) :
    NoncompactSpace H := by
  refine ⟨fun hc => ?_⟩
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨Φ, hΦ, -⟩ := hemb univ hc
  have hsrc : Φ.source = univ := univ_subset_iff.1 hΦ
  have htgt : Φ.target = univ := by
    refine IsClopen.eq_univ ⟨?_, Φ.open_target⟩
      ⟨Φ (Classical.arbitrary H), Φ.map_source (hΦ trivial)⟩
    rw [← Φ.image_source_eq_target]
    exact ((hsrc ▸ hc).image_of_continuousOn Φ.continuousOn).isClosed
  let e : H ≃ₜ M := Φ.toHomeomorphOfSourceEqUnivTargetEqUniv hsrc htgt
  obtain ⟨p, rfl⟩ := e.surjective x
  by_cases hZ : ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup H p, Injective f
  · -- a flat model has the torus
    obtain ⟨f, hf⟩ := hZ
    have : CompactSpace H := ⟨hc⟩
    obtain ⟨o⟩ := id hor
    obtain ⟨c, hce, hinj⟩ := exists_injective_torus_of_compact_model gH hcompl hK hf o hemb
    refine hnt (e ∘ c) (e.isOpenEmbedding.comp hce) fun a b hab => hinj (1, 1)
      ((FundamentalGroup.map_homeomorph_bijective e _).1 ?_)
    rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply]
    exact hab
  obtain ⟨hfg, A, hA, hAc⟩ :=
    exists_abelian_finiteIndex_of_sectionalCurvature_nonneg gH hcompl hK p
  let η : FundamentalGroup H p ≃* FundamentalGroup M (e p) :=
    MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e p)
  have : Group.FG (FundamentalGroup M (e p)) :=
    Group.fg_of_surjective (hG := hfg) (f := η.toMonoidHom) η.surjective
  have : (A.map η.toMonoidHom).FiniteIndex :=
    ⟨(Subgroup.index_map_of_bijective η.bijective A).trans_ne hA.index_ne_zero⟩
  have : IsMulCommutative (A.map η.toMonoidHom) := by
    refine ⟨⟨?_⟩⟩
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    exact Subtype.ext (show η a * η b = η b * η a by rw [← map_mul, ← map_mul, hAc a ha b hb])
  exact Manifold3.not_isCyclic_fundamentalGroup hor hirr (e p)
    (isCyclic_of_virtuallyAbelian (fun _ hγ => eq_one_of_isOfFinOrder hor hirr hγ)
      (fun f hf => hZ ⟨η.symm.toMonoidHom.comp f, η.symm.injective.comp hf⟩)
      (A.map η.toMonoidHom))

variable [MeasurableSpace M] [BorelSpace M]

/-- **The model at anchors with non-null loops.** -/
theorem exists_model_at_nonnull_anchors (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hirr : IsIrreducible M) (x : M) [Infinite (FundamentalGroup M x)]
    (hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1)))
    {rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ} (hrbar : ∀ j, 0 < rbar j)
    (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hctrl : ∀ i, HasLocalControl (g i) (φ i) rbar K) {w : ℝ} (hw : 0 < w)
    (z : ℕ → M) (s ε : ℕ → ℝ) (hε0 : Tendsto ε atTop (𝓝 0))
    (ha : ∀ i, IsAnchor (g i) w (ε i) (z i) (s i))
    (hbad : ∀ i, ∃ u, ∃ γ : Path u u, (∀ t, γ t ∈ Riemannian.ball (g i) (z i) (21 * s i)) ∧
      ¬ γ.Homotopic (Path.refl u)) :
    ∃ (H : Type) (_ : TopologicalSpace H) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H)
      (_ : IsManifold (𝓡 3) ∞ H) (_ : T2Space H) (_ : SecondCountableTopology H)
      (_ : ConnectedSpace H) (_ : NoncompactSpace H)
      (gH : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun y : H => TangentSpace (𝓡 3) y)) (p : H) (ψ : ℕ → ℕ) (R : ℝ),
      StrictMono ψ ∧ IsComplete gH ∧
      (∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) H, ∀ y ∈ e.target,
        ∀ u v : EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ ![u, v] →
          0 ≤ sectionalCurvature (chartMetric gH.inner e) y u v) ∧
      ∀ L : Set H, IsCompact L → ∀ a : ℝ, ∀ᶠ i in atTop, ∃ Φ : OpenPartialHomeomorph H M,
        L ⊆ Φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target ∧
        (∀ b ≤ a, Riemannian.ball (g (ψ i)) (z (ψ i)) (b * s (ψ i)) ⊆
          Φ '' Riemannian.ball gH p (2 * (|b| + 2))) ∧
        (∀ b ≤ a, ∀ q ∈ Riemannian.ball gH p b,
          Φ q ∈ Riemannian.ball (g (ψ i)) (z (ψ i)) ((2 * b + 1) * s (ψ i))) ∧
        ∃ (q : H) (δ : Path q q) (u : M) (γ : Path u u),
          (∀ t, δ t ∈ Riemannian.ball gH p R ∧ δ t ∈ Φ.source ∧ Φ (δ t) = γ t) ∧
          ¬ γ.Homotopic (Path.refl u) := by
  have hs : ∀ i, 0 < s i := fun i => (ha i).1.1
  have hεp : ∀ i, 0 < ε i := fun i => (hs i).trans_le (ha i).1.2
  have hs0 : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun i => (hs i).le) (fun i => (ha i).1.2) hε0
  obtain ⟨κ, _, H, _, _, _, _, _, _, ψ, gH, p, e, P, hψ, hcompl, hlim, hsec⟩ :=
    exists_limit_at_anchors hrbar g hφ hctrl hw hs hs0 hεp hε0 z (fun i => (ha i).2.1)
      fun i => (ha i).2.2
  have hK : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 3)) H, ∀ y ∈ c.target,
      ∀ u v : EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ ![u, v] →
        0 ≤ sectionalCurvature (chartMetric gH.inner c) y u v := fun c hc y hy u v huv =>
    hlim.sectionalCurvature_nonneg (fun m η hη => hsec m η hη) hc hy huv
  have hball : ∀ i b, Riemannian.ball (scaleMetric (g (ψ i)) ((s (ψ i))⁻¹ ^ 2)) (z (ψ i)) b =
      Riemannian.ball (g (ψ i)) (z (ψ i)) (b * s (ψ i)) := fun i b => by
    rw [ball_rescaled (hs _), mul_comm]
  have : NoncompactSpace H := noncompactSpace_of_embeddings hor hirr x hnt gH hcompl hK fun L hL =>
    (hlim.exists_embedding_balls hcompl hL 0).exists.elim fun i ⟨Φ, h₁, h₂, h₃, _⟩ =>
      ⟨Φ, h₁, h₂, h₃⟩
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, gH, p, ψ, 2 * (|(21 : ℝ)| + 2), hψ, hcompl, hK,
    fun L hL a => ?_⟩
  filter_upwards [hlim.exists_embedding_balls hcompl hL (max |a| 21)]
    with i ⟨Φ, hLΦ, hΦ, hΦ', hsrc, hcover, hmap⟩
  have hA : |max |a| 21| = max |a| 21 := abs_of_nonneg ((abs_nonneg a).trans (le_max_left _ _))
  have hle : ∀ b ≤ a, b ≤ |max |a| 21| := fun b hb =>
    hb.trans ((le_abs_self a).trans ((le_max_left _ _).trans (le_abs_self _)))
  refine ⟨Φ, hLΦ, hΦ, hΦ', fun b hb => hball i b ▸ hcover b (hle b hb),
    fun b hb q hq => hball i _ ▸ hmap b (hle b hb) q hq, ?_⟩
  obtain ⟨u, γ, hγ, hnull⟩ := hbad (ψ i)
  -- the loop comes from the ball of the model
  have hpre : ∀ t, ∃ q ∈ Riemannian.ball gH p (2 * (|(21 : ℝ)| + 2)), q ∈ Φ.source ∧ Φ q = γ t := by
    intro t
    obtain ⟨q, hq, hqt⟩ := hcover 21 ((le_max_right _ _).trans (le_abs_self _))
      ((hball i 21).symm ▸ hγ t)
    refine ⟨q, hq, hsrc (Riemannian.ball_subset_ball gH p ?_ hq), hqt⟩
    rw [hA, abs_of_pos (by norm_num : (0 : ℝ) < 21)]
    linarith [le_max_right |a| (21 : ℝ)]
  choose q hqR hqs hqγ using hpre
  have hq : ∀ t, q t = Φ.symm (γ t) := fun t => by rw [← hqγ t, Φ.left_inv (hqs t)]
  refine ⟨Φ.symm u, ⟨⟨q, ?_⟩, (hq 0).trans (congrArg Φ.symm γ.source),
    (hq 1).trans (congrArg Φ.symm γ.target)⟩, u, γ,
    fun t => ⟨hqR t, hqs t, hqγ t⟩, hnull⟩
  rw [funext hq]
  exact Φ.continuousOn_symm.comp_continuous γ.continuous fun t => hqγ t ▸ Φ.map_source (hqs t)

end Geometrisation

end
