/-
Systems of arcs that cut nothing are those whose regions form one orbit.
-/
import Canon.Lemmas.StableMappingClass.Chord.ArcModel
import Canon.Lemmas.StableMappingClass.Chord.RefineRegion

/-!
# Regions and gaps

Every region of a system of arcs is a translate of the region at some gap.  Hence a system cuts
nothing in the arc model exactly when its regions form one orbit.

## Main results

* `StableMappingClass.Chord.exists_gap_setOrbit_eq`: every region is at a gap.
* `StableMappingClass.Chord.stays_empty_iff_singleOrbit`: cutting nothing.
-/

namespace StableMappingClass.Chord

open Connectivity

universe u v

variable {π : Type v} {P : Type u} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {hS : IsSurface H Q}
variable {ρ : Finset (arcData hS).Arc}

/-- An empty system has no chords. -/
theorem chordsOf_empty : chordsOf (∅ : Finset (arcData hS).Arc) = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, ha, -⟩
  exact Finset.notMem_empty a ha

/-- At every gap of the empty system lies the whole surface. -/
theorem gapSet_empty_eq (G : (arcData hS).Gap) :
    gapSet (∅ : Finset (arcData hS).Arc) G = Q := by
  ext z
  simp only [gapSet, gapRegion, chordsOf_empty, Set.mem_empty_iff_false, false_implies,
    implies_true, and_true, Set.mem_ofPred_eq]

/-- Every region of a system is a translate of the region at one of its gaps. -/
theorem exists_gap_setOrbit_eq (hρ : (arcData hS).IsSystem ρ) {R : Set P}
    (hR : IsRegion Q (chordsOf ρ) R) (hne : R.Nonempty) :
    ∃ G, (arcData hS).IsGap ρ G ∧ setOrbit H (gapSet ρ G) = setOrbit H R := by
  classical
  obtain ⟨x, hx⟩ := hne
  set o : Pt H Q := Quotient.mk (orbitSetoid H Q) ⟨x, hR.subset hx⟩ with ho
  obtain ⟨k, hk, hkx⟩ : ∃ k ∈ H, k • x = base o :=
    (Quotient.exact (Quotient.out_eq o).symm :)
  have hT := hR.smul hS.toIsActing (isSystem_chordsOf hS hρ) hk
  rw [setOrbit_eq hk rfl]
  generalize hTR : (k • ·) '' R = T at hT
  have hxT : base o ∈ T := hTR ▸ ⟨x, hx, hkx⟩
  let G : (arcData hS).Gap :=
    (o, ((arcData hS).ends ρ o).filter fun e => ∃ z ∈ T, Between (base o) e.1.2 z)
  have hG : (arcData hS).IsGap ρ G := by
    refine ⟨Finset.filter_subset _ _, fun e he f hf hfe => Finset.mem_filter.2 ⟨hf, ?_⟩⟩
    obtain ⟨he', z, hz, hb⟩ := Finset.mem_filter.1 he
    rcases eq_or_lt_of_le hfe with rfl | hlt
    · exact ⟨z, hz, hb⟩
    have hfo : f.1.1 = o := (chord_of_mem_ends hS hf).2
    have h := (dart_lt_iff hS
      (show f.1.1 = e.1.1 from hfo.trans (chord_of_mem_ends hS he').2.symm)).1 hlt
    rw [hfo] at h
    exact ⟨z, hz, h.trans hb⟩
  refine ⟨G, hG, ?_⟩
  have hsub : T ⊆ gapSet ρ G := fun z hz => by
    refine ⟨hT.subset hz, fun y hy => ?_, fun c hc => hT.unseparated hxT hz c hc⟩
    obtain ⟨e, rfl, he⟩ := exists_end_of_chord hS hy
    have hlow : e.1.2 ∈ gapLow G ↔ ∃ w ∈ T, Between (base o) e.1.2 w := by
      rw [mem_gapLow_iff (G := G)
        (fun f hf => (chord_of_mem_ends hS (Finset.mem_filter.1 hf).1).2)
        (chord_of_mem_ends hS he).2]
      simp [G, he]
    rw [hlow]
    refine ⟨fun ⟨w, hw, hb⟩ hzb => ?_, fun h hb => h ⟨z, hz, hb⟩⟩
    exact hT.unseparated hz hw _ hy (crosses_mk.2 (by grind [Linked, Between]))
  have hgap : gapSet ρ G ⊆ T := hT.2 ⟨fun z hz => hz.1, isUnseparated_gapRegion⟩ hsub
  rw [Set.Subset.antisymm hgap hsub]

/-- A system cuts nothing exactly when its regions form one orbit. -/
theorem stays_empty_iff_singleOrbit {gen : Set P → ℕ} (hgen : IsRegionGenus H Q gen)
    (hbound : ∃ B, ∀ σ, (arcData hS).IsSystem σ → σ.card ≤ B)
    (hρ : (arcData hS).IsSystem ρ) (d₀ : Dart H Q) :
    (arcModel hS hgen hbound).Stays ∅ ρ ↔
      ∀ R R', IsRegion Q (chordsOf ρ) R → IsRegion Q (chordsOf ρ) R' →
        ∃ g ∈ H, (g • ·) '' R = R' := by
  have hsys := isSystem_chordsOf hS hρ
  constructor
  · intro h R R' hR hR'
    obtain ⟨G, hG, hGR⟩ := exists_gap_setOrbit_eq hρ hR (hR.nonempty hS)
    obtain ⟨K, hK, hKR⟩ := exists_gap_setOrbit_eq hρ hR' (hR'.nonempty hS)
    refine exists_smul_of_setOrbit_eq (hGR.symm.trans (Eq.trans ?_ hKR))
    refine h hG hK ?_
    change setOrbit H (gapSet ∅ _) = setOrbit H (gapSet ∅ _)
    exact congrArg _ ((gapSet_empty_eq _).trans (gapSet_empty_eq _).symm)
  · intro h G K hG hK _
    obtain ⟨g, hg, e⟩ :=
      h _ _ (isRegion_gapSet d₀ hρ hG) (isRegion_gapSet d₀ hρ hK)
    exact setOrbit_eq hg e

end StableMappingClass.Chord
