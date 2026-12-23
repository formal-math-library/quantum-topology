/-
A torus in a compact model whose group contains two commuting generators.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.InvariantAxis
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.FlatTorus

/-!
# The torus of a compact flat model

A compact non-negatively curved three-manifold with `ℤ²` in its group that embeds smoothly in an
oriented manifold is flat, and has a collared torus injective on fundamental groups
(`Geometrisation.exists_injective_torus_of_compact_model`).  So a closed manifold without such a
torus is not a model of this kind.

Route: the deck group has an invariant axis, found without the classification of the six closed
orientable flat manifolds; a plane normal to it covers the torus.

## Main results

* `Geometrisation.exists_injective_torus_of_compact_model`: the torus.
-/

noncomputable section

open Set Function Topology Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Geometrisation

open Riemannian.Coord (Space)

open Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- **The torus of a compact flat model.** -/
theorem exists_injective_torus_of_compact_model {H : Type} [TopologicalSpace H] [T2Space H]
    [ConnectedSpace H] [CompactSpace H] [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x))
    (hg : IsComplete g)
    (hK : ∀ e ∈ atlas (Space 3) H, ∀ y ∈ e.target, ∀ u v : Space 3, LinearIndependent ℝ ![u, v] →
      0 ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {x : H} {f : Multiplicative (ℤ × ℤ) →* FundamentalGroup H x} (hf : Injective f)
    {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M)
    (hemb : ∀ K : Set H, IsCompact K → ∃ e : OpenPartialHomeomorph H M, K ⊆ e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target) :
    ∃ (e : Canon.Torus × ℝ → H) (he : IsOpenEmbedding e), ∀ a, Injective (FundamentalGroup.map
      (⟨fun t => e (t, 0), he.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, H)) a) := by
  obtain ⟨Y, _, _, _, h, q, _, _, hqs, hq, _, hh, hd⟩ := exists_simplyConnected_cover_metric g hg
  have hY := isNonnegCurved_of_sectionalCurvature_nonneg h hd fun e he z hz u v huv =>
    le_sectionalCurvature_comap hqs hh hK he hz huv
  obtain ⟨y₀, hy₀⟩ := hq.surjective x
  let φ : FundamentalGroup H x ≃* Port.deckTransformations q :=
    (hq.fundamentalGroupEquiv ⟨y₀, hy₀⟩).trans (MulEquiv.inv' _).symm
  obtain ⟨Φ, -, -, -, -, -, -, -⟩ :=
    _root_.LocalModels.exists_translations_of_two_generators hY y₀
      (_root_.LocalModels.finite_setOf_dist_smul_le hq y₀)
      (f := φ.toMonoidHom.comp f) (φ.injective.comp hf)
  let ψ : Port.deckTransformations q →* (Space 3 ≃ᵢ Space 3) := MonoidHom.mk'
    (fun k => Φ.symm.trans ((IsometryEquiv.constSMul k).trans Φ))
    fun k k' => IsometryEquiv.ext fun z => by simp [mul_smul]
  have hψ : ∀ k y, ψ k (Φ y) = Φ (k • y) := fun k y => by simp [ψ]
  set y₁ := Φ.symm 0
  have hdist : ∀ k z, dist (ψ k 0) z = dist (k • y₁) (Φ.symm z) := fun k z => by
    rw [← Φ.dist_eq (k • y₁), ← hψ, Φ.apply_symm_apply, Φ.apply_symm_apply]
  -- cocompact, as the quotient is compact
  obtain ⟨R, hR⟩ := isCompact_univ.elim_directed_cover (fun R : ℕ => q '' Metric.ball y₁ R)
    (fun R => hq.isOpenQuotientMap.isOpenMap _ Metric.isOpen_ball)
    (fun z _ => by
      obtain ⟨y, rfl⟩ := hq.surjective z
      obtain ⟨R, hR⟩ := exists_nat_gt (dist y y₁)
      exact mem_iUnion.2 ⟨R, y, hR, rfl⟩)
    (Monotone.directed_le fun a b hab => image_mono (Metric.ball_subset_ball (Nat.cast_le.2 hab)))
  have := hq.isCancelSMul
  obtain ⟨Ψ, hband, hint⟩ := _root_.LocalModels.exists_slab_coordinates ψ
    (fun S => (_root_.LocalModels.finite_setOf_dist_smul_le hq y₁ S).subset fun k hk =>
      show _ ≤ S from (hdist k 0) ▸ hk)
    (R := R) (fun z => by
      obtain ⟨w, hw, hwz⟩ := hR (mem_univ (q (Φ.symm z)))
      obtain ⟨k, hk⟩ := hq.apply_eq_iff_mem_orbit.1 hwz.symm
      refine ⟨k, ?_⟩
      have hk' : k • w = Φ.symm z := hk
      rw [hdist, ← hk', dist_smul, dist_comm]
      exact hw.le)
    (fun k z hz => by
      obtain ⟨y, rfl⟩ := Φ.surjective z
      rw [hψ] at hz
      exact IsCancelSMul.right_cancel k 1 y ((Φ.injective hz).trans (one_smul _ y).symm))
    (fun k => det_linearPart_pos_of_covering h hd hqs hh o hemb Φ fun z => by
      obtain ⟨y, rfl⟩ := Φ.surjective z
      rw [hψ, Φ.symm_apply_apply, Φ.symm_apply_apply, hq.map_smul])
  exact exists_injective_torus_of_coordinates hq (Φ.toHomeomorph.trans Ψ)
    (fun k y h1 h2 => (hband k (Φ y) h1 (by rw [hψ]; exact h2)).imp fun i hi => hi.imp
      fun j hij z => by simpa [hψ] using hij (Φ z))
    (fun i j => (hint i j).imp fun k hk z => by simpa [hψ] using hk (Φ z))

end Geometrisation

end
