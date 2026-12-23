import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfOpenArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks

/-!
# Gluing links that agree over the overlap of two parts of the plane

Two links that agree over the overlap of two open parts which cover the plane are parts of one
link.

## Main results

* `Canon.Link.exists_isOpen_inter_image`: an open set of parameters gives an open part of a link;
* `Canon.Link.AgreesOn.exists_glue`: the glued link.
-/

noncomputable section

open Set

namespace Canon.Link

/-- The image of an open set of parameters is open in a link. -/
theorem exists_isOpen_inter_image (L : Link) (i : Fin L.numComponents) {J : Set ℝ}
    (hJ : IsOpen J) : ∃ W, IsOpen W ∧ W ∩ L.image = L.curve i '' J := by
  set P : Set ℝ := ⋃ k : ℤ, (fun s => s + (k : ℝ)) ⁻¹' J
  have hP : IsOpen P := isOpen_iUnion fun k => hJ.preimage (continuous_id.add continuous_const)
  set C := (⋃ j : {j // j ≠ i}, range (L.curve j)) ∪ L.curve i '' (Icc 0 1 \ P)
  have hC : IsClosed C :=
    ((isCompact_iUnion fun j : {j // j ≠ i} => L.isCompact_range_curve j).union
      ((isCompact_Icc.diff hP).image (L.smooth i).continuous)).isClosed
  refine ⟨Cᶜ, hC.isOpen_compl, subset_antisymm ?_ ?_⟩
  · rintro x ⟨hxC, hx⟩
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    obtain rfl : j = i := by
      by_contra hj
      exact hxC (Or.inl (mem_iUnion.2 ⟨⟨j, hj⟩, s, rfl⟩))
    have hf : L.curve j (Int.fract s) = L.curve j s :=
      (congrArg _ (by rw [mul_one]; rfl)).trans ((L.periodic j).sub_int_mul_eq ⌊s⌋)
    by_cases hs : Int.fract s ∈ P
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hs
      refine ⟨_, hk, ?_⟩
      rw [← hf]
      simpa using (L.periodic j).int_mul k (Int.fract s)
    · exact absurd (Or.inr ⟨_, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hs⟩, hf⟩) hxC
  · rintro x ⟨s, hs, rfl⟩
    refine ⟨?_, mem_iUnion.2 ⟨i, s, rfl⟩⟩
    rintro (h | ⟨u, ⟨-, hu⟩, hus⟩)
    · obtain ⟨⟨j, hj⟩, u, hu⟩ := mem_iUnion.1 h
      exact hj (L.eq_imp j i u s hu).1
    · obtain ⟨-, k, rfl⟩ := L.eq_imp i i u s hus
      exact hu (mem_iUnion.2 ⟨k, hs⟩)

namespace AgreesOn

variable {L L' : Link} {U V : Set (ℝ × ℝ)}

/-- Links that agree over the overlap of two open parts which cover the plane are glued to one
link, which agrees with each over its part. -/
theorem exists_glue (h : L.AgreesOn L' (U ∩ V)) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) : ∃ M : Link, L.AgreesOn M U ∧ L'.AgreesOn M V := by
  classical
  let γ : Fin L.numComponents ⊕ Fin L'.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Sum.elim L.curve L'.curve
  let I : Fin L.numComponents ⊕ Fin L'.numComponents → Set ℝ :=
    Sum.elim (fun i => L.shadow i ⁻¹' U) fun j => L'.shadow j ⁻¹' V
  set π : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun x => (x 0, x 1)
  have hπ : Continuous π := by fun_prop
  have hsh : ∀ (N : Link) i, Continuous (N.shadow i) := fun N i =>
    hπ.comp (N.smooth i).continuous
  set S := ⋃ a, γ a '' I a
  have hmem : ∀ x, x ∈ S ↔ (π x ∈ U → x ∈ L.image) ∧ (π x ∈ V → x ∈ L'.image) := by
    intro x
    constructor
    · intro hx
      obtain ⟨i | j, s, hs, rfl⟩ := mem_iUnion.1 hx
      · exact ⟨fun _ => mem_iUnion.2 ⟨i, s, rfl⟩,
          fun hv => (h.mem_iff _ ⟨hs, hv⟩).2 (mem_iUnion.2 ⟨i, s, rfl⟩)⟩
      · exact ⟨fun hu => (h.mem_iff _ ⟨hu, hs⟩).1 (mem_iUnion.2 ⟨j, s, rfl⟩),
          fun _ => mem_iUnion.2 ⟨j, s, rfl⟩⟩
    · rintro ⟨hu, hv⟩
      rcases (hUV.symm ▸ mem_univ (π x) : π x ∈ U ∪ V) with hx | hx
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 (hu hx)
        exact mem_iUnion.2 ⟨.inl i, s, hx, rfl⟩
      · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 (hv hx)
        exact mem_iUnion.2 ⟨.inr j, s, hx, rfl⟩
  have hcl : ∀ (N : Link) {O : Set (ℝ × ℝ)}, IsOpen O →
      IsClosed {x | π x ∈ O → x ∈ N.image} := fun N O hO => by
    rw [show {x | π x ∈ O → x ∈ N.image} = (π ⁻¹' O)ᶜ ∪ N.image by
      ext x; simp [imp_iff_not_or]]
    exact (hO.preimage hπ).isClosed_compl.union N.isCompact_image.isClosed
  have hS : IsCompact S := by
    refine (L.isCompact_image.union L'.isCompact_image).of_isClosed_subset ?_ fun x hx => ?_
    · rw [show S = {x | π x ∈ U → x ∈ L.image} ∩ {x | π x ∈ V → x ∈ L'.image} from Set.ext hmem]
      exact (hcl L hU).inter (hcl L' hV)
    · obtain ⟨i | j, s, -, rfl⟩ := mem_iUnion.1 hx
      · exact Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)
      · exact Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩)
  have hI : ∀ a, IsOpen (I a) := by
    rintro (i | j)
    exacts [hU.preimage (hsh L i), hV.preimage (hsh L' j)]
  obtain ⟨M, hM, hdir⟩ := exists_of_openArcs (γ := γ) hI
    (by rintro (i | j); exacts [(L.smooth i).contDiffOn, (L'.smooth j).contDiffOn])
    (by rintro (i | j) t -; exacts [L.deriv_ne_zero i t, L'.deriv_ne_zero j t]) hS
    (by
      rintro (i | j) J hJ hJI
      · obtain ⟨W, hW, hWL⟩ := L.exists_isOpen_inter_image i hJ
        refine ⟨W ∩ π ⁻¹' U, hW.inter (hU.preimage hπ), subset_antisymm ?_ ?_⟩
        · rintro x ⟨⟨hxW, hxU⟩, hx⟩
          exact hWL.subset ⟨hxW, ((hmem x).1 hx).1 hxU⟩
        · rintro x ⟨s, hs, rfl⟩
          exact ⟨⟨(hWL.superset ⟨s, hs, rfl⟩).1, hJI hs⟩,
            mem_iUnion.2 ⟨.inl i, s, hJI hs, rfl⟩⟩
      · obtain ⟨W, hW, hWL⟩ := L'.exists_isOpen_inter_image j hJ
        refine ⟨W ∩ π ⁻¹' V, hW.inter (hV.preimage hπ), subset_antisymm ?_ ?_⟩
        · rintro x ⟨⟨hxW, hxV⟩, hx⟩
          exact hWL.subset ⟨hxW, ((hmem x).1 hx).2 hxV⟩
        · rintro x ⟨s, hs, rfl⟩
          exact ⟨⟨(hWL.superset ⟨s, hs, rfl⟩).1, hJI hs⟩,
            mem_iUnion.2 ⟨.inr j, s, hJI hs, rfl⟩⟩)
    (by
      rintro (i | j) (i' | j') s hs t ht e
      · exact ⟨1, one_pos, by rw [one_smul]; exact (L.deriv_eq_of_curve_eq e).symm⟩
      · have hv : L.shadow i s ∈ V := by
          change π (γ (.inl i) s) ∈ V
          rw [e]
          exact ht
        obtain ⟨a, ha, hd⟩ := h.exists_pos_smul i s ⟨hs, hv⟩ j' t e.symm
        exact ⟨a⁻¹, inv_pos.2 ha, by
          change deriv (L'.curve j') t = a⁻¹ • deriv (L.curve i) s
          rw [hd, inv_smul_smul₀ ha.ne']⟩
      · have hv : L.shadow i' t ∈ V := by
          change π (γ (.inl i') t) ∈ V
          rw [← e]
          exact hs
        obtain ⟨a, ha, hd⟩ := h.exists_pos_smul i' t ⟨ht, hv⟩ j s e
        exact ⟨a, ha, hd⟩
      · exact ⟨1, one_pos, by rw [one_smul]; exact (L'.deriv_eq_of_curve_eq e).symm⟩)
  refine ⟨M, ⟨fun x hx => ?_, fun i s hs j t e => ?_⟩, ⟨fun x hx => ?_, fun i s hs j t e => ?_⟩⟩
  · rw [hM]
    refine ⟨fun hm => ((hmem x).1 hm).1 hx, fun hm => (hmem x).2 ⟨fun _ => hm, fun hv => ?_⟩⟩
    exact (h.mem_iff x ⟨hx, hv⟩).2 hm
  · obtain ⟨r, hr, hd⟩ := hdir j t (.inl i) s hs e
    exact ⟨r⁻¹, inv_pos.2 hr, by
      rw [hd, show γ (.inl i) = L.curve i from rfl, inv_smul_smul₀ hr.ne']⟩
  · rw [hM]
    refine ⟨fun hm => ((hmem x).1 hm).2 hx, fun hm => (hmem x).2 ⟨fun hu => ?_, fun _ => hm⟩⟩
    exact (h.mem_iff x ⟨hu, hx⟩).1 hm
  · obtain ⟨r, hr, hd⟩ := hdir j t (.inr i) s hs e
    exact ⟨r⁻¹, inv_pos.2 hr, by
      rw [hd, show γ (.inr i) = L'.curve i from rfl, inv_smul_smul₀ hr.ne']⟩

end AgreesOn

end Canon.Link

end
