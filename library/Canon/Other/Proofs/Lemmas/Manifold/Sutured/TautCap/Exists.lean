import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.ConnectedCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.FirstPiece
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.TautCap.Filling
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.TautCap.Rescale
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.TautCap.Surface

/-!
# The taut cap in the zero surgery

A Seifert surface capped off in a smooth model of zero surgery is the level of a map to the circle.
The cuts of small width along it are fillings of the first pieces with classes outside, so the
claim about these makes the slab of the map taut.

## Main results

* `Canon.Sutured.IsCappedExterior.exists_isTautSlab`
* `Canon.Sutured.IsSurfaceExterior.exists_isTautSlab`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace Canon.Sutured

attribute [local instance] finrank_real_complex_fact'

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- If the claim holds at the first pieces of small width, the capped surface is the level of a map
with a taut slab. -/
theorem IsCappedExterior.exists_isTautSlab {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {σ : Circle × ℂ → M} {ψ : SphereThree → M} {Φ : M → ℂ}
    {H : M → ℝ} (hC : IsCappedExterior F τ E φ o σ ψ Φ H) {g : ℕ} (hg : F.HasGenus g)
    (hclaim : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree, E.IsAdmissibleWidth φ ε →
      P₀.height = E.cutHeight φ ε →
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P₀.filled = P₀.sutures → IsConnected P₀.edge →
      Claim (fun s => σ (Circle.exp (2 * π * s), 0)) P₀) :
    ∃ φ' : M → ℂ, IsCircleSheet φ' ∧ {x | φ' x = 1} = {x | Φ x = 1} ∧ IsTautSlab φ' := by
  have := hC.connectedSpace
  obtain ⟨W, hW, hs, hf, hΦ⟩ := hC.exists_piece
  have hq : ∀ y, 1 / 4 ≤ W.height y := fun y => by
    rw [hW]
    exact quarter_le_capProfile (hC.neg_one_le_height y)
  refine exists_isTautSlab_of_isTaut o hq hs hΦ ?_
  have hM : IsConnected ({y | 0 < W.height y} \ W.sheet Φ) := by
    rw [show {y | 0 < W.height y} \ W.sheet Φ = {y | Φ y = 1}ᶜ from Set.ext fun y =>
      ⟨fun h h1 => h.2 ⟨h.1.le, h1⟩, fun h => ⟨show 0 < W.height y by linarith [hq y],
        fun h1 => h h1.2⟩⟩]
    exact hC.isConnected_compl_level
  filter_upwards [hC.exterior.eventually_exists_firstPiece, hΦ.eventually_isConnected_cut hM,
    hclaim, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 300 by norm_num)] with ε
    ⟨P, hPadm, hPh, hPs, hPf, ⟨w₀, h₁, h₂, hsut⟩, hPe, _⟩ ⟨hadm, hcon⟩ hcl hε
  obtain ⟨y₀, hy₀⟩ := hcon.nonempty
  obtain ⟨Q, hQ, hQside⟩ := hΦ.exists_isChildOfWidth hadm hy₀
  have hside : Q.side = {y | 0 ≤ W.cutHeight Φ ε y} := hQside.trans
    ((connectedComponentIn_subset _ _).antisymm
      (hcon.isPreconnected.subset_connectedComponentIn hy₀ subset_rfl))
  refine ⟨Q, hQ, hside, hcl P hPadm hPh hPs hPf hPe ψ Q ?_ ?_⟩
  · have hcut : ∀ y, W.cutHeight Φ ε y =
        Complex.normSq (Φ y - 1) * capProfile (H y) - ε := fun y => by
      rw [Piece.cutHeight, Piece.cutGauge, hW, comp_apply]
    refine hC.isFilling hε.1 hε.2 hPh hPs hPf h₁ h₂ hsut (subset_eq_empty (fun y hy => ?_) rfl)
      ?_ ?_ fun y hy => ?_
    · obtain ⟨z, -, hz | ⟨⟨hz, -⟩, -⟩⟩ := (hQ.2.2.2.2 y (Q.filled_subset hy)).1 hy
      · exact absurd hz (hf ▸ notMem_empty z)
      · linarith [hq z, show W.height z = 0 from hz]
    · rw [hside]
      ext y
      show 0 ≤ W.cutHeight Φ ε y ↔ _
      rw [hcut, sub_nonneg]
      rfl
    · rw [hQ.edge_eq, hside]
      ext y
      show 0 ≤ W.cutHeight Φ ε y ∧ W.cutHeight Φ ε y = 0 ↔
        Complex.normSq (Φ y - 1) * capProfile (H y) = ε
      rw [and_iff_right_of_imp fun h : W.cutHeight Φ ε y = 0 => le_of_eq h.symm, hcut,
        sub_eq_zero]
    · obtain ⟨hp, hz⟩ := hQ.2.2.2.1 y hy
      have hS : W.cutSign Φ y = -(W.height y * (Φ y).im) := by simp [Piece.cutSign, hs y]
      have hpos : 0 < W.height y := by linarith [hq y]
      rw [hS] at hp hz
      have hp' : 0 < Q.sign y ↔ (Φ y).im < 0 := hp.trans
        ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      have hz' : Q.sign y = 0 ↔ (Φ y).im = 0 := hz.trans
        (neg_eq_zero.trans (mul_eq_zero_iff_left hpos.ne'))
      refine ⟨hp', ?_⟩
      rcases lt_trichotomy (Φ y).im 0 with h | h | h
      · exact iff_of_false (hp'.2 h).not_gt h.not_gt
      · exact iff_of_false (hz'.2 h).not_lt h.not_gt
      · exact iff_of_true (((lt_trichotomy (Q.sign y) 0).resolve_right (not_or.2
          ⟨mt hz'.1 h.ne', fun h' => h.not_gt (hp'.1 h')⟩))) h
  · have hWout : W.HasClassOutside := fun y hy => absurd hy (by linarith [hq y])
    refine hWout.child hΦ ⟨ε, hQ⟩ fun x hx => .inr ?_
    have hconn : IsPreconnected {y | Φ y = 1} :=
      isPreconnected_iff_preconnectedSpace.2
        (hC.isSurfaceOfType_level hg).connectedSpace.toPreconnectedSpace
    let G : C(M, Circle) :=
      ⟨fun y => ⟨Φ y, mem_sphere_zero_iff_norm.2 (hC.norm_eq_one y)⟩,
        hC.contMDiff_map.continuous.subtype_mk _⟩
    refine (Chartwise.carriesClass_preimage_one G fun ⟨θ, hθ⟩ =>
      hC.not_exists_lift ⟨θ, fun y => congrArg Subtype.val (hθ y)⟩).mono ?_
    intro y hy
    exact hconn.subset_connectedComponentIn hx.2
      (fun z hz => show z ∈ W.sheet Φ from ⟨by linarith [hq z], hz⟩) (congrArg Subtype.val hy)

/-- Zero surgery on a knot has a closed oriented model in which a surface of the genus of a given
Seifert surface, with connected complement, is the level of a map with a taut slab, if the claim
holds there at the first pieces of small width. -/
theorem IsSurfaceExterior.exists_isTautSlab (hX : IsSurfaceExterior F τ E φ) {g : ℕ}
    (hg : F.HasGenus g) {N : Type} [TopologicalSpace N] (hN : IsZeroSurgery K.1.sphereImage N)
    (hclaim : ∀ (M : ClosedOrientedManifold 3) (γ : ℝ → M.carrier),
      Nonempty (N ≃ₜ M.carrier) → ConnectedSpace M.carrier →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree, E.IsAdmissibleWidth φ ε →
        P₀.height = E.cutHeight φ ε →
        (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
          (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
        P₀.filled = P₀.sutures → IsConnected P₀.edge → Claim γ P₀) :
    ∃ (M : ClosedOrientedManifold 3) (φ' : M.carrier → ℂ),
      Nonempty (N ≃ₜ M.carrier) ∧ IsCircleSheet φ' ∧
      IsSurfaceOfType g 0 {x | φ' x = 1} ∧ IsConnected {x | φ' x = 1}ᶜ ∧ IsTautSlab φ' := by
  obtain ⟨M, σ, ψ, G, he⟩ := hN.exists_smoothModel_of_tube hX.isSeifertFramedTube
  obtain ⟨Φ, H, hC⟩ := hX.exists_isCappedExterior G
  obtain ⟨φ', hφ', hlev, hslab⟩ :=
    hC.exists_isTautSlab hg (hclaim M _ he hC.connectedSpace)
  exact ⟨M, φ', he, hφ', hlev ▸ hC.isSurfaceOfType_level hg,
    hlev ▸ hC.isConnected_compl_level, hslab⟩

end Canon.Sutured

end
