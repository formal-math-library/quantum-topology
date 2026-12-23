/-
The exceptional fibres and given regular fibres in one chart.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.ExceptionalTube
import Canon.Lemmas.Manifold3.SeifertFibred.InvariantsUnique
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Cases
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.Exists

/-!
# Centres in one chart

In a closed fibration with invariants the centres of given tubes round regular fibres and the
exceptional points are the first points of a chart of the space of fibres with a connected
outside, the given ones last.

## Main results

* `LowDimensionalTopology.Chambers.exists_setup_of_fillers`.

This file contains auxiliary lemmas only.
-/

open Set Topology FundamentalGroup Manifold3 NormalSurfaces.SeifertClass
open Manifold3.SeifertFibration
open scoped Manifold

noncomputable section

universe u

namespace LowDimensionalTopology.Chambers

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {S : SeifertFibration M} {I : SeifertSymbol}

/-- Tubes, a section and a chart with the exceptional fibres first and the centres of the given
regular tubes after them. -/
theorem exists_setup_of_fillers (h : S.HasInvariants o I) {m : ℕ}
    (V : Fin (m + 1) → S.FibredTube) (hV1 : ∀ j, (V j).α = 1)
    (hVc : Function.Injective fun j => S.fibreMk (V j).centre) :
    ∃ (r : ℕ) (W : Fin (r + m + 1) → S.FibredTube) (β : Fin (r + m + 1) → ℤ)
      (J : ℂ → Quotient S.fibres) (F : Set (Quotient S.fibres)) (s : Quotient S.fibres → M),
      (∀ k, (W k).IsPositive o) ∧ IsOpenEmbedding J ∧
      (∀ k : Fin (r + m + 1), J ((k : ℕ) : ℂ) = S.fibreMk (W k).centre) ∧
      (F = range fun k : Fin (r + m + 1) => J ((k : ℕ) : ℂ)) ∧ Fᶜ ⊆ S.regularPart ∧
      S.IsSectionOn univ F s ∧
      (∀ k : Fin (r + m + 1), S.HasIndex o s (J ((k : ℕ) : ℂ)) (β k)) ∧
      PathConnectedSpace ↥(S.fibreMk ⁻¹' Fᶜ) ∧ IsPathConnected (outerPart J (r + m)) ∧
      (∀ j : Fin (m + 1), S.fibreMk (W (Fin.natAdd r j)).centre = S.fibreMk (V j).centre) ∧
      ∀ i : Fin r, 2 ≤ (W (Fin.castAdd (m + 1) i)).α := by
  classical
  obtain ⟨-, r, V₀, σ, β₀, hV, -⟩ := h
  have := S.t2Space
  have := S.t2Space_fibreSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  let c : Fin (r + m + 1) → Quotient S.fibres := Fin.append (m := r) (n := m + 1)
    (fun i : Fin r => S.fibreMk (V₀ i.succ).centre) fun j : Fin (m + 1) => S.fibreMk (V j).centre
  have hex : Function.Injective fun i : Fin r => S.fibreMk (V₀ i.succ).centre := fun i i' e =>
    Fin.succ_injective _ (hV.injective_centre e)
  have hne : ∀ i j, S.fibreMk (V₀ (Fin.succ i)).centre ≠ S.fibreMk (V j).centre := fun i j e => by
    have h1 := (V₀ i.succ).α_eq_of_fibreMk_eq (V j) e
    have h2 := hV.2.2.1 i
    have h3 := hV1 j
    omega
  have hc : Function.Injective c := Fin.append_injective_iff.2 ⟨hex, hVc, hne⟩
  choose p q φ j hch hposc hj0 using fun k => S.exists_positive_chart o (c k)
  let W : Fin (r + m + 1) → S.FibredTube := fun k => (hch k).isTube.toFibredTube one_pos
  have hW : ∀ k, S.fibreMk (W k).centre = c k := fun k => by
    show S.fibreMk (φ k (((1 : ℝ) : ℂ) * 0, 1)) = _
    rw [← (hch k).fibreMk_eq, ← hj0 k]
    simp [tubeProj, (hch k).isTube.ne_zero]
  obtain ⟨J, hJ, hJc, hJout⟩ := exists_discChart hc
  have hJW : ∀ k : Fin (r + m + 1), J ((k : ℕ) : ℂ) = S.fibreMk (W k).centre := fun k =>
    (hJc k).trans (hW k).symm
  have hdet : ∀ i : Fin (r + m), ∃ a d : ℤ, a * q i.castSucc - d * p i.castSucc = 1 := fun i => by
    obtain ⟨x, y, hxy⟩ : IsCoprime (p i.castSucc) (q i.castSucc : ℤ) :=
      (W i.castSucc).isCoprime
    exact ⟨y, -x, by linear_combination hxy⟩
  choose a d had using hdet
  have hexc : ∀ b, b ∉ S.regularPart → ∃ i : Fin r, S.fibreMk (V₀ i.succ).centre = b := fun b hb => by
    rw [hV.mem_regularPart_iff] at hb
    push Not at hb
    exact hb.imp fun i e => e.symm
  obtain ⟨F, s, hs, hF, -⟩ := S.exists_isSectionOn_univ
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
    (fun E hE => by
      rw [compl_eq_univ_sdiff]
      exact SurfaceHomogeneous.isPreconnected_diff_finite isOpen_univ isPreconnected_univ hE)
    (fun i : Fin (r + m) => (hch i.castSucc).isTube) (fun i => (hch i.castSucc).isOpenEmbedding)
    (fun i => (hch i.castSucc).fibreMk_eq)
    (fun i i' e => Fin.castSucc_injective _ (hc (by simpa only [hj0] using e))) had
    (fun b hb => (hexc b hb).elim fun i hi => ⟨Fin.castAdd m i, by
      rw [hj0, show (Fin.castAdd m i).castSucc = Fin.castAdd (m + 1) i from rfl]
      exact (Fin.append_left _ _ _).trans hi⟩)
    (x₀ := c (Fin.last (r + m))) (fun i e => Fin.castSucc_ne_last i (hc (by simpa only [hj0] using e)))
  have hFc : F ⊆ range fun k : Fin (r + m + 1) => J ((k : ℕ) : ℂ) := fun b hb => by
    rcases hF hb with ⟨i, rfl⟩ | rfl
    · exact ⟨i.castSucc, (hJc _).trans (hj0 _).symm⟩
    · exact ⟨Fin.last _, hJc _⟩
  have hs' : S.IsSectionOn univ (range fun k : Fin (r + m + 1) => J ((k : ℕ) : ℂ)) s :=
    ⟨finite_range _, hs.continuousOn.mono fun b hb => ⟨hb.1, fun h' => hb.2 (hFc h')⟩,
      fun b hb => hs.fibreMk_eq b ⟨hb.1, fun h' => hb.2 (hFc h')⟩⟩
  choose β hidx using fun k : Fin (r + m + 1) => S.exists_hasIndex o hs' (J ((k : ℕ) : ℂ))
  refine ⟨r, W, β, J, _, s, fun k => ?_, hJ, hJW, rfl, fun b hb => ?_, hs', hidx, ?_,
    hJout _ (by positivity), fun k => (hW _).trans (Fin.append_right _ _ _), fun i => ?_⟩
  · exact ((hch k).isTube.isPositive_toFibredTube_iff one_pos).2 (hposc k)
  · exact hV.mem_regularPart_iff.2 fun i hi => hb ⟨Fin.castAdd (m + 1) i,
      ((hJc _).trans (Fin.append_left _ _ _)).trans hi.symm⟩
  · refine pathConnectedSpace_preimage (finite_range _).isClosed.isOpen_compl ?_
    have hcc := Surface.isConnected_compl_discs_union (M := Quotient S.fibres) (n := 0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (finite_range fun k : Fin (r + m + 1) => J ((k : ℕ) : ℂ))
      (fun x _ => isPlanarAt_of_charted x) fun j => j.elim0
    simpa using hcc
  · exact ((W _).α_eq_of_fibreMk_eq (V₀ i.succ) ((hW _).trans (Fin.append_left _ _ _))).symm ▸
      hV.2.2.1 i

end LowDimensionalTopology.Chambers
