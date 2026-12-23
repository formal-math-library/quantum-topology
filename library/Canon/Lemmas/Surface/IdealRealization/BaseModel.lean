/-
The base model: glued ideal triangles of every genus, with prescribed numbers of boundary
circles carrying one puncture each and of interior punctures.
-/
import Canon.Lemmas.Surface.IdealRealization.InteriorEuler
import Canon.Lemmas.Surface.IdealRealization.LoopBoundary
import Canon.Lemmas.Surface.IdealRealization.LoopPattern
import Canon.Lemmas.Surface.IdealRealization.PuncturedBorderedBoundary
import Canon.Lemmas.Surface.InteriorOpens
import Canon.Lemmas.Surface.MarkedClassification

/-!
# The base model

For every genus `g`, every number `m ≥ 1` of boundary circles and every number `n` of
interior punctures, except for the monogon, finitely many ideal triangles can be glued along
sides so that the glued
space is the complement of a finite set `P` in a compact connected oriented surface `K` with
boundary, where every boundary circle of `K` contains exactly one point of `P`, exactly `n`
points of `P` are interior points of `K` and `m` of them are boundary points, and the interior
of the glued space is a surface of genus `g` with `m + n` punctures.

The triangles are glued according to a pattern whose boundary sides are loops at pairwise
different ideal vertices.  The compactification adds one point for every ideal vertex; the
boundary circles are the closures of the boundary sides, so each of them contains one added
point.  The genus is read off from the Euler characteristic of the interior.

## Main statements

* `Surface.IdealRealization.exists_baseModel`: the base model of every type `(g, m, n)`.
-/

open Set Function

open scoped Manifold ContDiff

namespace Surface

namespace IdealRealization

/-- **The base model.**  For every genus `g`, every number `m ≥ 1` of boundary circles and every
number `n` of interior punctures, the monogon `g = 0`, `m + n = 1` excepted, there are
finitely many ideal triangles, glued along sides,
whose glued space is the complement of a finite set `P` in a compact connected oriented surface
`K` with boundary, compatibly with the orientations, such that every boundary circle of `K`
contains exactly one point of `P`, exactly `n` points of `P` are interior points and `m` are
boundary points, and the interior of the glued space is a surface of genus `g` with `m + n`
punctures. -/
theorem exists_baseModel (g m n : ℕ) (hm : 0 < m) (hne : 0 < g ∨ 2 ≤ m + n) :
    ∃ (F E : Type) (_ : Fintype F) (_ : Fintype E) (side : F → Fin 3 → E)
      (_ : Fact (SideLeTwo side)) (K : Type) (_ : TopologicalSpace K)
      (_ : ChartedSpace (EuclideanHalfSpace 2) K) (_ : IsManifold (𝓡∂ 2) ∞ K)
      (oK : Manifold.Orientation (𝓡∂ 2) K) (P : Set K) (U : TopologicalSpace.Opens K)
      (e : IdealRealization side ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U),
      (∀ e : E, ∃ f k, side f k = e) ∧
      CompactSpace K ∧ T2Space K ∧ ConnectedSpace K ∧ P.Finite ∧ (U : Set K) = Pᶜ ∧
      (orientation (side := side)).Preserves oK (fun x => (e x : K)) ∧
      (∀ y ∈ (𝓡∂ 2).boundary K,
        ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary K) y ∧ x ∈ P) ∧
      (P ∩ (𝓡∂ 2).interior K).ncard = n ∧ (P ∩ (𝓡∂ 2).boundary K).ncard = m ∧
      IsOfType ((𝓡∂ 2).interior (IdealRealization side)) g 0 (m + n) := by
  obtain ⟨F, E, _, _, side, hs, hsurj, hconn, hcard, hbd, hloop, hinj, hχ⟩ :=
    exists_loopPattern g m n hm hne
  have hfact : Fact (SideLeTwo side) := ⟨hs⟩
  have hF : Nonempty F := by
    obtain ⟨x⟩ := hconn.toNonempty
    obtain ⟨f, -, -⟩ := exists_rep x
    exact ⟨f⟩
  obtain ⟨K, _, _, _, oK, P, U, e, hcomp, ht2, hPfin, -, -, hU, hpres⟩ :=
    isPuncturedBordered_of_sideLeTwo (side := side)
  obtain ⟨h1, h2, h3⟩ := existsUnique_mem_connectedComponentIn_boundary hloop hinj hPfin e hU
  -- the compactification is connected: it is the closure of the image of the glued space
  have hK : ConnectedSpace K := by
    have hrange : range (fun x : IdealRealization side => (e x : K)) = Pᶜ := by
      rw [← hU]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact (e x).2
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, by simp⟩
    have hcont : Continuous fun x : IdealRealization side => (e x : K) :=
      continuous_subtype_val.comp e.continuous
    have hc : IsConnected (Pᶜ : Set K) := by
      rw [← hrange]
      exact isConnected_range hcont
    have hd : Dense (Pᶜ : Set K) := Surface.dense_compl_of_finite hPfin
    have hcl := hc.closure
    rw [hd.closure_eq] at hcl
    exact connectedSpace_iff_univ.2 hcl
  -- the numbers of the added points
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard P ((𝓡∂ 2).boundary K) hPfin
  have hdiff : P \ (𝓡∂ 2).boundary K = P ∩ (𝓡∂ 2).interior K := by
    rw [← ModelWithCorners.compl_boundary]
    rfl
  rw [hdiff] at hsplit
  have hPcard : P.ncard = m + n := h2.trans hcard
  have hbdcard : (P ∩ (𝓡∂ 2).boundary K).ncard = m := h3.trans hbd
  -- the genus, from the Euler characteristic of the interior
  obtain ⟨g', hg'⟩ := Surface.exists_isOfType_interior_diff_of_marked oK hPfin h1
  obtain ⟨φ⟩ := Surface.nonempty_homeomorph_interior_of_diffeomorph_opens e hU
  have hint : IsOfType ((𝓡∂ 2).interior (IdealRealization side)) g' 0 (m + n) := by
    rw [← hPcard]
    exact hg'.of_homeomorph φ.symm
  have hcount := two_mul_add_card_of_isOfType_interior hsurj hint
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcount
  have hgg : g' = g := by
    push_cast at hχ
    omega
  subst hgg
  exact ⟨F, E, inferInstance, inferInstance, side, hfact, K, inferInstance, inferInstance,
    inferInstance, oK, P, U, e, hsurj, hcomp, ht2, hK, hPfin, hU, hpres, h1, by omega, hbdcard,
    hint⟩

end IdealRealization

end Surface
