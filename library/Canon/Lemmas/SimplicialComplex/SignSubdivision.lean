/-
Subdivisions of a simplicial complex on whose faces given affine functionals keep one sign.
-/
import Canon.Lemmas.SimplicialComplex.SplitEdge

/-!
# Subdivisions on whose faces affine functionals keep one sign

Let `K` be a simplicial complex with finitely many faces in a real vector space `E`.

* `Geometry.SimplicialComplex.exists_subdivision_sign`: for an affine functional `ℓ` on `E` there
  is a complex with finitely many faces and the polyhedron of `K`, each of whose faces lies in the
  convex hull of a face of `K`, such that on the vertices of each of its faces `ℓ` is nonnegative
  or nonpositive. It is found by subdividing edges at the zero of `ℓ`
  (`Geometry.SimplicialComplex.splitEdge`): each step removes one pair of vertices of a common
  face at which `ℓ` takes opposite signs.
* `Geometry.SimplicialComplex.exists_subdivision_sign_of_finite`: the same for finitely many
  affine functionals at once, with the sign condition on the convex hulls of the faces.

The file rests on Mathlib and on lemma files of this folder alone.
-/

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A complex with finitely many faces has a subdivision with finitely many faces such that a
given affine functional is nonnegative on the vertices of each face, or nonpositive on them. -/
theorem exists_subdivision_sign (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (ℓ : E →ᵃ[ℝ] ℝ) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ K'.space = K.space ∧
      (∀ σ ∈ K'.faces, ∃ s ∈ K.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
      ∀ σ ∈ K'.faces, (∀ x ∈ σ, 0 ≤ ℓ x) ∨ (∀ x ∈ σ, ℓ x ≤ 0) := by
  classical
  -- the pairs of vertices of a common face at which `ℓ` is negative and positive
  let B : SimplicialComplex ℝ E → Set (E × E) := fun K =>
    {xy | ∃ s ∈ K.faces, xy.1 ∈ s ∧ xy.2 ∈ s ∧ ℓ xy.1 < 0 ∧ 0 < ℓ xy.2}
  have hBfin : ∀ K : SimplicialComplex ℝ E, K.faces.Finite → (B K).Finite := by
    intro K hK
    have hV : (⋃ s ∈ K.faces, (s : Set E)).Finite := hK.biUnion fun s _ => s.finite_toSet
    refine (hV.prod hV).subset ?_
    rintro ⟨x, y⟩ ⟨s, hs, hx, hy, -, -⟩
    exact ⟨mem_biUnion hs hx, mem_biUnion hs hy⟩
  suffices H : ∀ n : ℕ, ∀ K : SimplicialComplex ℝ E, K.faces.Finite → (B K).ncard = n →
      ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ K'.space = K.space ∧
        (∀ σ ∈ K'.faces, ∃ s ∈ K.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
        ∀ σ ∈ K'.faces, (∀ x ∈ σ, 0 ≤ ℓ x) ∨ (∀ x ∈ σ, ℓ x ≤ 0) from H _ K hK rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K hK hn
    by_cases hB : B K = ∅
    · refine ⟨K, hK, rfl, fun σ hσ => ⟨σ, hσ, subset_rfl⟩, fun σ hσ => ?_⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hcon
      have hmem : (x, y) ∈ B K := ⟨σ, hσ, hx, hy, hx', hy'⟩
      rw [hB] at hmem
      exact hmem
    · obtain ⟨⟨a, b⟩, s, hs, ha, hb, hla, hlb⟩ := Set.nonempty_iff_ne_empty.2 hB
      have hab : a ≠ b := by
        rintro rfl
        exact lt_asymm hla hlb
      have hden : ℓ a - ℓ b < 0 := sub_neg.2 (hla.trans_le hlb.le)
      have h0 : 0 < ℓ a / (ℓ a - ℓ b) := div_pos_of_neg_of_neg hla hden
      have h1 : ℓ a / (ℓ a - ℓ b) < 1 := by
        rw [div_lt_one_of_neg hden]
        exact sub_lt_self _ hlb
      have hne : ℓ a - ℓ b ≠ 0 := hden.ne
      have hp : ℓ (AffineMap.lineMap a b (ℓ a / (ℓ a - ℓ b))) = 0 := by
        rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
        simp only [smul_eq_mul]
        field_simp
        ring
      have hsub : B (K.splitEdge hab h0 h1) ⊆ B K \ {(a, b)} := by
        rintro ⟨x, y⟩ ⟨σ, hσ, hx, hy, hlx, hly⟩
        obtain ⟨s', hs', t, hts, hnab, hcase⟩ := exists_of_mem_faces_splitEdge hab h0 h1 hσ
        have hxy : x ∈ t ∧ y ∈ t := by
          rcases hcase with rfl | ⟨rfl, -, -⟩
          · exact ⟨hx, hy⟩
          · refine ⟨(Finset.mem_insert.1 hx).resolve_left ?_,
              (Finset.mem_insert.1 hy).resolve_left ?_⟩
            · rintro rfl
              rw [hp] at hlx
              exact lt_irrefl _ hlx
            · rintro rfl
              rw [hp] at hly
              exact lt_irrefl _ hly
        refine ⟨⟨s', hs', hts hxy.1, hts hxy.2, hlx, hly⟩, fun h => ?_⟩
        rw [Set.mem_singleton_iff, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hnab (by
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact hxy)
      have hlt : (B (K.splitEdge hab h0 h1)).ncard < n := by
        rw [← hn]
        refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (hsub.trans Set.sdiff_subset)).2
          ⟨(a, b), ⟨s, hs, ha, hb, hla, hlb⟩, fun h => (hsub h).2 rfl⟩) (hBfin K hK)
      obtain ⟨K', hK', hsp, href, hsign⟩ :=
        ih _ hlt (K.splitEdge hab h0 h1) (finite_faces_splitEdge hK hab h0 h1) rfl
      refine ⟨K', hK', hsp.trans (space_splitEdge hab h0 h1), fun σ hσ => ?_, hsign⟩
      obtain ⟨τ, hτ, hστ⟩ := href σ hσ
      obtain ⟨s', hs', hτs⟩ := exists_convexHull_subset_of_mem_faces_splitEdge hab h0 h1 hτ
      exact ⟨s', hs', hστ.trans hτs⟩

/-- A complex with finitely many faces has a subdivision with finitely many faces such that each
of finitely many given affine functionals is nonnegative on the convex hull of each face, or
nonpositive on it. -/
theorem exists_subdivision_sign_of_finite (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {L : Set (E →ᵃ[ℝ] ℝ)} (hL : L.Finite) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ K'.space = K.space ∧
      (∀ σ ∈ K'.faces, ∃ s ∈ K.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
      ∀ σ ∈ K'.faces, ∀ ℓ ∈ L, (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ℓ x) ∨
        (∀ x ∈ convexHull ℝ (σ : Set E), ℓ x ≤ 0) := by
  induction L, hL using Set.Finite.induction_on with
  | empty =>
    exact ⟨K, hK, rfl, fun σ hσ => ⟨σ, hσ, subset_rfl⟩, fun _ _ ℓ hℓ =>
      absurd hℓ (Set.notMem_empty ℓ)⟩
  | @insert ℓ₀ L _ _ ih =>
    obtain ⟨K₁, hK₁, hsp₁, href₁, hsign₁⟩ := ih
    obtain ⟨K₂, hK₂, hsp₂, href₂, hsign₂⟩ := exists_subdivision_sign K₁ hK₁ ℓ₀
    refine ⟨K₂, hK₂, hsp₂.trans hsp₁, fun σ hσ => ?_, fun σ hσ ℓ hℓ => ?_⟩
    · obtain ⟨τ, hτ, hστ⟩ := href₂ σ hσ
      obtain ⟨s, hs, hτs⟩ := href₁ τ hτ
      exact ⟨s, hs, hστ.trans hτs⟩
    · rcases Set.mem_insert_iff.1 hℓ with rfl | hℓ
      · refine (hsign₂ σ hσ).imp (fun h => ?_) fun h => ?_
        · exact convexHull_min (fun x hx => h x hx) ((convex_Ici (0 : ℝ)).affine_preimage ℓ)
        · exact convexHull_min (fun x hx => h x hx) ((convex_Iic (0 : ℝ)).affine_preimage ℓ)
      · obtain ⟨τ, hτ, hστ⟩ := href₂ σ hσ
        exact (hsign₁ τ hτ ℓ hℓ).imp (fun h x hx => h x (hστ hx)) fun h x hx => h x (hστ hx)

end Geometry.SimplicialComplex
