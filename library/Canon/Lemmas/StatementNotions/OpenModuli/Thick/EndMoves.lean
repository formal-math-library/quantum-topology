/-
Pushing the ends of a surface outwards.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Families
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Closing
import Canon.Lemmas.StatementNotions.OpenModuli.LineFlows

/-!
# Pushing ends outwards

A smooth family of diffeomorphisms of a half-annulus pushes its larger part into the smaller one.
Families of diffeomorphisms of the half-annulus act on the ends of a surface.

## Main results

* `StatementNotions.OpenModuli.exists_annulusMove`
* `StatementNotions.OpenModuli.IsEnds.exists_move`
-/

open Set Filter Topology Function Manifold
open StableMappingClass.EarleEells
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- The half-annulus `1 < |z| ≤ 8` is pushed into the one of radius `s` inside a larger one. -/
theorem exists_annulusMove {s R : ℝ} (hs1 : 1 < s) (hs8 : s ≤ 8) (hR : 8 < R) :
    ∃ (f : Move (𝓡∂ 2) ℝ (EuclideanHalfSpace 2)) (K : Set (EuclideanHalfSpace 2)), IsCompact K ∧
      (∀ z ∈ K, 1 < ‖z.1‖ ∧ ‖z.1‖ < R) ∧ (∀ t, ∀ z ∉ K, f.toFun (t, z) = z) ∧
      (∀ z, f.toFun (0, z) = z) ∧
      (∀ t z, 1 < ‖z.1‖ → 1 < ‖(f.toFun (t, z)).1‖) ∧
      (∀ t z, 0 ≤ t → ‖z.1‖ < s → ‖(f.toFun (t, z)).1‖ < s) ∧
      ∀ z, ‖z.1‖ ≤ 8 → ‖(f.toFun (1, z)).1‖ < s := by
  obtain ⟨l, r, Θ, hl, hr, hΘ, hΘs, hΘ1⟩ := exists_isLineFlow hs1 hs8 hR
  obtain ⟨f, hf, hf'⟩ := hΘ.exists_move_halfPlane (one_pos.trans hl)
  refine ⟨f, {z | l ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ r}, ?_, fun z hz => ⟨hl.trans_le hz.1, hz.2.trans_lt hr⟩,
    fun t z hz => hf' t z (hΘ.eq_self _ _ hz), fun z => hf' 0 z (hΘ.zero _), fun t z hz => ?_,
    fun t z ht hz => ?_, fun z hz => ?_⟩
  · exact (CappedSurface.isCompact_halfPlane r).inter_left
      (isClosed_le continuous_const continuous_subtype_val.norm)
  · rw [hf]
    exact (hΘ.eq_of_lt t hl).symm.trans_lt (hΘ.strictMono t hz)
  · rw [hf]
    exact (hΘ.strictMono t hz).trans_le (hΘs t ht s ⟨le_rfl, hs8⟩)
  · rw [hf]
    exact ((hΘ.strictMono 1).monotone hz).trans_lt hΘ1

/-- A family of diffeomorphisms of the half-annulus acts on all ends of a surface. -/
theorem IsEnds.exists_move {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {ι : Type} [Finite ι] {R : ℝ}
    {o : Manifold.Orientation (𝓡∂ 2) S} {e : ι → EuclideanHalfSpace 2 → S} (h : IsEnds R o e)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : Move (𝓡∂ 2) P (EuclideanHalfSpace 2)) {K : Set (EuclideanHalfSpace 2)} (hK : IsCompact K)
    (hKR : ∀ z ∈ K, 1 < ‖z.1‖ ∧ ‖z.1‖ < R) (hf : ∀ p, ∀ z ∉ K, f.toFun (p, z) = z) :
    ∃ G : Move (𝓡∂ 2) P S, (∀ p i z, 1 < ‖z.1‖ → ‖z.1‖ < R →
      G.toFun (p, e i z) = e i (f.toFun (p, z))) ∧
      ∀ p, (∀ z, f.toFun (p, z) = z) → ∀ x, G.toFun (p, x) = x := by
  let N : TopologicalSpace.Opens (EuclideanHalfSpace 2) := ⟨{z | 1 < ‖z.1‖ ∧ ‖z.1‖ < R},
    (isOpen_lt continuous_const continuous_subtype_val.norm).inter
      (isOpen_lt continuous_subtype_val.norm continuous_const)⟩
  obtain ⟨g, hg, -⟩ := f.exists_restrict (Subtype.val_injective : Injective ((↑) : N → _))
    (isLocalDiffeomorph_subtype_val N) hK (fun z hz => ⟨⟨z, hKR z hz⟩, rfl⟩) hf
  have hd : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun z : N => e i z := fun i z =>
    IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_subtype_val N z)
      (hg := h.isLocalDiffeomorphAt i z z.2.1 z.2.2)
  have hi : ∀ i, Injective fun z : N => e i z := fun i z w hzw =>
    Subtype.ext (h.eq_of_eq i i z w z.2.1 z.2.2 w.2.1 w.2.2 hzw).2
  choose G hG hG' _ using fun i => g.exists_implant (hi i) (hd i)
  obtain ⟨F, hF, hF'⟩ := exists_move_of_disjoint (R := fun i => range fun z : N => e i z)
    (fun i j hij => disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ =>
      hij (h.eq_of_eq i j z w z.2.1 z.2.2 w.2.1 w.2.2 (hz.trans hw.symm)).1) G hG'
  have hFe : ∀ p i z, 1 < ‖z.1‖ → ‖z.1‖ < R → F.toFun (p, e i z) = e i (f.toFun (p, z)) :=
    fun p i z h1 h2 => by
      rw [hF i p _ ⟨⟨z, h1, h2⟩, rfl⟩]
      exact (hG i p ⟨z, h1, h2⟩).trans (congrArg (e i) (hg p ⟨z, h1, h2⟩))
  refine ⟨F, hFe, fun p hp x => ?_⟩
  by_cases hx : ∃ i, x ∈ range fun z : N => e i z
  · obtain ⟨i, z, rfl⟩ := hx
    exact (hFe p i z z.2.1 z.2.2).trans (congrArg (e i) (hp z))
  · exact hF' p x fun i hi => hx ⟨i, hi⟩

end StatementNotions.OpenModuli
