/-
The labels of the tetrahedra of a list.
-/
import Canon.Lemmas.NormalSurfaces.Decide.ListedComplex
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.LabelledNumbers
import Canon.Manifold3.SphereRecognition

/-!
# The labels of listed tetrahedra

The distinct tetrahedra of a list of tetrahedra have four different labels each, no two the same
four, and their placed copies fill the space of the list.  No manifold is asked for.

## Main results

* `NormalSurfaces.Haken.exists_memberLabels`.
* `NormalSurfaces.Haken.mem_space_iff_support`.
-/

open Set Function Manifold3 NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken

/-- A point of the space of a list: weights on the labels of a member. -/
theorem mem_space_iff_support {c : ℕ × List (List ℕ)} {x : Fin (c.1 + 1) → ℝ} :
    x ∈ tetrahedraSpace c ↔
      x ∈ stdSimplex ℝ (Fin (c.1 + 1)) ∧ ∃ l ∈ c.2, ∀ v, x v ≠ 0 → (v : ℕ) ∈ l := by
  simp only [tetrahedraSpace, mem_iUnion, AbstractSimplicialComplex.closedFace, mem_ofPred_eq,
    Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  exact ⟨fun ⟨l, hl, hx, h⟩ => ⟨hx, l, hl, fun v hv => not_not.1 fun hn => hv (h v hn)⟩,
    fun ⟨hx, l, hl, h⟩ => ⟨l, hl, hx, fun v hv => not_not.1 fun hn => hv (h v hn)⟩⟩

/-- A placed point of a tetrahedron is a weight vector. -/
theorem placeMap_mem_stdSimplex {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} (t : τ)
    (hV : ∀ t, Injective (V t)) (y : stdSimplex ℝ (Fin 4)) :
    placeMap V t y ∈ stdSimplex ℝ (Fin N) := by
  classical
  refine ⟨fun v => ?_, ?_⟩
  · by_cases hv : ∃ b, V t b = v
    · obtain ⟨b, rfl⟩ := hv
      rw [placeMap_apply_label hV]
      exact y.2.1 b
    · push Not at hv
      rw [placeMap_apply_of_notMem t _ hv]
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (V t))) fun v _ hv =>
      placeMap_apply_of_notMem t _ fun b e => hv (Finset.mem_image.2 ⟨b, Finset.mem_univ b, e⟩),
      Finset.sum_image fun a _ b _ e => hV t e]
    simp only [placeMap_apply_label hV]
    exact y.2.2

/-- **The distinct tetrahedra of a list, by their labels.** -/
theorem exists_memberLabels {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d) :
    ∃ V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1),
      (∀ t b, cornerLabel (tetraList d) (t : Fin (tetraList d).length) (b : Fin 4) = V t b) ∧
      (∀ t, Injective (V t)) ∧ (∀ t u, range (V t) = range (V u) → t = u) ∧
      (∀ t, ∃ l ∈ d.2, ∀ v, v ∈ range (V t) ↔ (v : ℕ) ∈ l) ∧
      ∀ x : Fin (d.1 + 1) → ℝ, x ∈ tetrahedraSpace d ↔
        ∃ t, ∃ y : stdSimplex ℝ (Fin 4), placeMap V t y = x := by
  classical
  set ts := tetraList d
  have hmem : ∀ i : Fin ts.length, ∃ k ∈ d.2, sortLabels d.1 k = ts[(i : ℕ)] := fun i =>
    mem_tetraList.1 (List.getElem_mem i.isLt)
  have hlen : ∀ i : Fin ts.length, (ts[(i : ℕ)]).length = 4 := fun i => by
    obtain ⟨k, hk, e⟩ := hmem i
    obtain ⟨h4, hnd, hle⟩ := hd k hk
    rw [← e, ← h4]
    refine ((List.perm_ext_iff_of_nodup (nodup_sortLabels _ _) hnd).2 fun v => ?_).length_eq
    rw [mem_sortLabels]
    exact ⟨And.right, fun hv => ⟨(hle v hv).2, hv⟩⟩
  have hget : ∀ (i : Fin ts.length) (b : Fin 4),
      cornerLabel ts i b = (ts[(i : ℕ)])[(b : ℕ)]'(by rw [hlen]; exact b.isLt) := fun i b => by
    simp only [cornerLabel, List.getD_eq_getElem _ _ i.isLt]
    exact List.getD_eq_getElem _ _ _
  have hle : ∀ (i : Fin ts.length) (b : Fin 4), cornerLabel ts i b < d.1 + 1 := fun i b => by
    obtain ⟨k, -, e⟩ := hmem i
    have := hget i b ▸ List.getElem_mem (l := ts[(i : ℕ)]) (n := (b : ℕ))
      (by rw [hlen]; exact b.isLt)
    rw [← e, mem_sortLabels] at this
    exact Nat.lt_succ_of_le this.1
  let V : Fin ts.length → Fin 4 → Fin (d.1 + 1) := fun i b => ⟨cornerLabel ts i b, hle i b⟩
  have hV : ∀ i, Injective (V i) := fun i a b e => by
    have e' : cornerLabel ts i a = cornerLabel ts i b := congrArg Fin.val e
    obtain ⟨k, -, hk⟩ := hmem i
    have hnd : (ts[(i : ℕ)]).Nodup := hk ▸ nodup_sortLabels _ _
    rw [hget, hget] at e'
    exact Fin.ext (hnd.getElem_inj_iff.1 e')
  have hrange : ∀ (i : Fin ts.length) (v : Fin (d.1 + 1)),
      v ∈ range (V i) ↔ (v : ℕ) ∈ ts[(i : ℕ)] := fun i v => by
    constructor
    · rintro ⟨b, rfl⟩
      show cornerLabel ts i b ∈ _
      rw [hget]
      exact List.getElem_mem _
    · intro hv
      obtain ⟨b, hb, e⟩ := List.mem_iff_getElem.1 hv
      exact ⟨⟨b, hlen i ▸ hb⟩, Fin.ext ((hget i _).trans e)⟩
  have hmemlist : ∀ (i : Fin ts.length) (k : List ℕ), sortLabels d.1 k = ts[(i : ℕ)] →
      ∀ v : Fin (d.1 + 1), v ∈ range (V i) ↔ (v : ℕ) ∈ k := fun i k hk v => by
    rw [hrange, ← hk, mem_sortLabels]
    exact and_iff_right (Nat.lt_succ_iff.1 v.isLt)
  refine ⟨V, fun t b => rfl, hV, fun t u e => ?_, fun t => ?_, fun x => ?_⟩
  · obtain ⟨k, -, hk⟩ := hmem t
    obtain ⟨k', -, hk'⟩ := hmem u
    refine Fin.ext ((nodup_tetraList d).getElem_inj_iff.1 ((hk.symm.trans ?_).trans hk'))
    refine List.filter_congr fun v hv => decide_eq_decide.2 ?_
    have h := Set.ext_iff.1 e ⟨v, List.mem_range.1 hv⟩
    rw [hmemlist t k hk, hmemlist u k' hk'] at h
    simpa [List.idxOf_lt_length_iff] using h
  · obtain ⟨k, hk, e⟩ := hmem t
    exact ⟨k, hk, hmemlist t k e⟩
  rw [mem_space_iff_support]
  constructor
  · rintro ⟨hx, l, hl, hsupp⟩
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1
      (mem_tetraList.2 ⟨l, hl, rfl⟩ : sortLabels d.1 l ∈ ts)
    have hout : ∀ v, v ∉ range (V ⟨i, hi⟩) → x v = 0 := fun v hv => by
      by_contra hne
      exact hv ((hmemlist ⟨i, hi⟩ l e.symm v).2 (hsupp v hne))
    refine ⟨⟨i, hi⟩, ⟨fun b => x (V ⟨i, hi⟩ b), fun b => hx.1 _, ?_⟩, ?_⟩
    · rw [← Finset.sum_image fun a _ b _ e => hV ⟨i, hi⟩ e,
        Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hout v fun ⟨b, hb⟩ =>
          hv (Finset.mem_image.2 ⟨b, Finset.mem_univ b, hb⟩)]
      exact hx.2
    · funext v
      by_cases hv : v ∈ range (V ⟨i, hi⟩)
      · obtain ⟨b, rfl⟩ := hv
        exact placeMap_apply_label hV _ _ b
      · rw [placeMap_apply_of_notMem _ _ fun b e => hv ⟨b, e⟩, hout v hv]
  · rintro ⟨t, y, rfl⟩
    obtain ⟨k, hk, e⟩ := hmem t
    refine ⟨placeMap_mem_stdSimplex t hV y, k, hk, fun v hv => (hmemlist t k e v).1 ?_⟩
    by_contra hn
    exact hv (placeMap_apply_of_notMem t _ fun b e => hn ⟨b, e⟩)

end NormalSurfaces.Haken
