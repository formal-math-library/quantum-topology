/-
The arc model of a chord surface.
-/
import Canon.Lemmas.StableMappingClass.Chord.ArcData
import Canon.Lemmas.StableMappingClass.Chord.Refine

/-!
# The arc model of a chord surface

The region at a gap of a system of arcs is the orbit of the region of its chords at that gap.
Given a genus function on regions that is invariant under translation and drops by at most one
along an arc, every chord surface is an arc model.

## Main definitions

* `StableMappingClass.Chord.IsRegionGenus`: the properties of a genus function that are used.
* `StableMappingClass.Chord.arcModel`: the arc model.
-/

namespace StableMappingClass.Chord

open Connectivity

universe u v

variable {π : Type v} {P : Type u} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {hS : IsSurface H Q}

/-- The other ends of the ends below a gap. -/
def gapLow (G : (arcData hS).Gap) : Set P :=
  {y | ∃ e ∈ G.2, (e : Dart H Q).1.2 = y}

/-- The set of points of the region at a gap. -/
noncomputable def gapSet (ρ : Finset (arcData hS).Arc) (G : (arcData hS).Gap) : Set P :=
  gapRegion Q (chordsOf ρ) (base G.1) (gapLow G)

/-- The translates of a set of points. -/
def setOrbit (H : Subgroup π) (R : Set P) : Set (Set P) :=
  {S | ∃ g ∈ H, (g • ·) '' R = S}

omit [LinearOrder P] in
/-- Two sets have the same translates when one is a translate of the other. -/
theorem setOrbit_eq {R S : Set P} {g : π} (hg : g ∈ H) (h : (g • ·) '' R = S) :
    setOrbit H R = setOrbit H S := by
  subst h
  ext T
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * g⁻¹, H.mul_mem hk (H.inv_mem hg), by simp [Set.image_image, mul_smul]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * g, H.mul_mem hk hg, by simp [Set.image_image, mul_smul]⟩

omit [LinearOrder P] in
/-- A set is one of its translates. -/
theorem self_mem_setOrbit (R : Set P) : R ∈ setOrbit H R :=
  ⟨1, H.one_mem, by simp⟩

omit [LinearOrder P] in
/-- Sets with the same translates are translates of each other. -/
theorem exists_smul_of_setOrbit_eq {R S : Set P} (h : setOrbit H R = setOrbit H S) :
    ∃ g ∈ H, (g • ·) '' R = S :=
  (h.symm ▸ self_mem_setOrbit S : S ∈ setOrbit H R)

/-- A gap region only depends on which ends lie below the gap. -/
theorem gapRegion_congr {E : Set (Sym2 P)} {x : P} {A A' : Set P}
    (h : ∀ y, s(x, y) ∈ E → (y ∈ A' ↔ y ∈ A)) : gapRegion Q E x A' = gapRegion Q E x A :=
  Set.Subset.antisymm (gapRegion_subset subset_rfl h)
    (gapRegion_subset subset_rfl fun y hy => (h y hy).symm)

variable (hS)

/-- The chords at the chosen point of an orbit come from ends at that orbit. -/
theorem exists_end_of_chord {ρ : Finset (arcData hS).Arc} {o : Pt H Q} {y : P}
    (h : s(base o, y) ∈ chordsOf ρ) :
    ∃ d : (arcData hS).Dart, d.1.2 = y ∧ d ∈ (arcData hS).ends ρ o :=
  ⟨⟨(o, y), isArcChord_of_mem_chordsOf hS.toIsActing h⟩, rfl,
    ArcData.mem_ends.2 ⟨dartChord_mem_chordsOf_iff.1 h, rfl⟩⟩

/-- An end at a point of a system is a chord there. -/
theorem chord_of_mem_ends {ρ : Finset (arcData hS).Arc} {o : Pt H Q} {e : (arcData hS).Dart}
    (he : e ∈ (arcData hS).ends ρ o) : s(base o, e.1.2) ∈ chordsOf ρ ∧ e.1.1 = o := by
  obtain ⟨h₁, h₂⟩ := ArcData.mem_ends.1 he
  have h₂' : e.1.1 = o := h₂
  exact ⟨h₂' ▸ dartChord_mem_chordsOf_iff.2 h₁, h₂'⟩

variable {hS} {ρ ρ' : Finset (arcData hS).Arc} {G : (arcData hS).Gap} {d : (arcData hS).Dart}

/-- Two ends at one point with the same other end are equal. -/
theorem dart_ext {e f : (arcData hS).Dart} (h₁ : e.1.1 = f.1.1) (h₂ : e.1.2 = f.1.2) : e = f :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- Below a gap lies a lower set of the chords at its point. -/
theorem gapLow_lower (hG : (arcData hS).IsGap ρ G) :
    ∀ y ∈ gapLow G, ∀ y', s(base G.1, y') ∈ chordsOf ρ → Between (base G.1) y' y →
      y' ∈ gapLow G := by
  rintro _ ⟨e, he, rfl⟩ y' hy' hb
  obtain ⟨f, rfl, hf⟩ := exists_end_of_chord hS hy'
  refine ⟨f, hG.2 e he f hf (le_of_lt ?_), rfl⟩
  have ho := (chord_of_mem_ends hS hf).2
  have ho' := (chord_of_mem_ends hS (hG.1 he)).2
  exact (dart_lt_iff hS (show f.1.1 = e.1.1 from ho.trans ho'.symm)).2 (by rwa [ho])

/-- Membership below a gap, for a chord at its point. -/
theorem mem_gapLow_iff (hG : ∀ e ∈ G.2, e.1.1 = G.1) {e : (arcData hS).Dart}
    (he : e.1.1 = G.1) : e.1.2 ∈ gapLow G ↔ e ∈ G.2 := by
  refine ⟨?_, fun h => ⟨e, h, rfl⟩⟩
  rintro ⟨f, hf, hfe⟩
  exact dart_ext ((hG f hf).trans he.symm) hfe ▸ hf

/-- The region below an end is the gap region below its chord. -/
theorem gapSet_gapOf (ρ : Finset (arcData hS).Arc) (d : (arcData hS).Dart) :
    gapSet ρ ((arcData hS).gapOf ρ d) =
      gapRegion Q (chordsOf ρ) (base d.1.1) {w | Between (base d.1.1) w d.1.2} := by
  refine gapRegion_congr fun y hy => ?_
  obtain ⟨e, rfl, he⟩ := exists_end_of_chord hS hy
  have ho : e.1.1 = d.1.1 := (chord_of_mem_ends hS he).2
  rw [mem_gapLow_iff (G := (arcData hS).gapOf ρ d)
    (fun f hf => (chord_of_mem_ends hS (Finset.mem_filter.1 hf).1).2) ho]
  simp only [ArcData.gapOf, Finset.mem_filter, Set.mem_ofPred_eq]
  refine ⟨fun h => ?_, fun h => ⟨he, ?_⟩⟩
  · have := (dart_lt_iff hS (show e.1.1 = d.1.1 from ho)).1 h.2
    rwa [ho] at this
  · exact (dart_lt_iff hS (show e.1.1 = d.1.1 from ho)).2 (by rwa [ho])

/-- The region above an end of a system is the gap region above its chord. -/
theorem gapSet_gapAbove (hd : (arcData hS).arc d ∈ ρ) :
    gapSet ρ ((arcData hS).gapAbove ρ d) =
      gapRegion Q (chordsOf ρ) (base d.1.1) {w | ¬Between (base d.1.1) d.1.2 w} := by
  classical
  refine gapRegion_congr fun y hy => ?_
  obtain ⟨e, rfl, he⟩ := exists_end_of_chord hS hy
  have ho : e.1.1 = d.1.1 := (chord_of_mem_ends hS he).2
  have hall : ∀ f ∈ ((arcData hS).gapAbove ρ d).2, f.1.1 = d.1.1 := by
    intro f hf
    simp only [ArcData.gapAbove, Finset.mem_insert, Finset.mem_filter] at hf
    rcases hf with rfl | hf
    exacts [rfl, (chord_of_mem_ends hS hf.1).2]
  rw [mem_gapLow_iff (G := (arcData hS).gapAbove ρ d) hall ho]
  simp only [ArcData.gapAbove, Finset.mem_insert, Finset.mem_filter, Set.mem_ofPred_eq]
  have hlt := dart_lt_iff hS (show d.1.1 = e.1.1 from ho.symm)
  rw [← hlt, not_lt, le_iff_eq_or_lt]
  exact or_congr_right ⟨And.right, fun h => ⟨he, h⟩⟩

/-- The gap region of a larger system lies in that of the coarser gap. -/
theorem gapSet_subset_proj (hsub : ρ ⊆ ρ') (hG : (arcData hS).IsGap ρ' G) :
    gapSet ρ' G ⊆ gapSet ρ ((arcData hS).proj ρ G) := by
  classical
  refine gapRegion_subset (chordsOf_mono hsub) fun y hy => ?_
  obtain ⟨e, rfl, he⟩ := exists_end_of_chord hS hy
  have ho : e.1.1 = G.1 := (chord_of_mem_ends hS he).2
  rw [mem_gapLow_iff (G := G) (fun f hf => (chord_of_mem_ends hS (hG.1 hf)).2) ho,
    mem_gapLow_iff (G := (arcData hS).proj ρ G)
      (fun f hf => (chord_of_mem_ends hS (hG.1 (Finset.mem_inter.1 hf).1)).2) ho]
  simp only [ArcData.proj, Finset.mem_inter]
  exact ⟨fun h => ⟨h, he⟩, And.left⟩

/-- With an end about, the surface has three points. -/
theorem exists_three (d₀ : Dart H Q) {x : P} :
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ x ∧ b ≠ x ∧ a ≠ b := by
  have hx₀ := base_mem d₀.1.1
  obtain ⟨z, hz, hz'⟩ := d₀.2.1 _ _ rfl
  by_cases h₁ : base d₀.1.1 = x
  · exact ⟨_, d₀.mem, z, hz, fun e => d₀.ne (h₁.trans e.symm), fun e =>
        hz'.ne_left (h₁.trans e.symm),
      hz'.ne_right.symm⟩
  by_cases h₂ : d₀.1.2 = x
  · exact ⟨_, hx₀, z, hz, h₁, fun e => hz'.ne_right (e.trans h₂.symm), hz'.ne_left⟩
  exact ⟨_, hx₀, _, d₀.mem, h₁, h₂, d₀.ne⟩

/-- The region at a gap is a region of the chords. -/
theorem isRegion_gapSet (d₀ : Dart H Q) (hρ : (arcData hS).IsSystem ρ)
    (hG : (arcData hS).IsGap ρ G) : IsRegion Q (chordsOf ρ) (gapSet ρ G) :=
  isRegion_gapRegion hS (isSystem_chordsOf hS hρ) (isEssentialSystem_chordsOf hS.toIsActing ρ)
    (base_mem _) (gapLow_lower hG) (exists_three d₀)

/-- The region at a gap has three points. -/
theorem exists_three_mem_gapSet (d₀ : Dart H Q) (hρ : (arcData hS).IsSystem ρ)
    (hG : (arcData hS).IsGap ρ G) :
    ∃ a ∈ gapSet ρ G, ∃ b ∈ gapSet ρ G, ∃ c ∈ gapSet ρ G, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  obtain ⟨a, ha, b, hb, hax, hbx, hab⟩ := exists_three_mem_gapRegion hS
    (isSystem_chordsOf hS hρ) (isEssentialSystem_chordsOf hS.toIsActing ρ) (base_mem G.1)
    (gapLow_lower hG) (exists_three d₀)
  exact ⟨a, ha, b, hb, base G.1, self_mem_gapRegion (base_mem _), hab, hbx, hax⟩

open Classical in
/-- The chord of an end is no chord of a system without its arc. -/
theorem chord_notMem (hd : (arcData hS).arc d ∉ ρ) : s(base d.1.1, d.1.2) ∉ chordsOf ρ :=
  fun h => hd (dartChord_mem_chordsOf_iff.1 h)

open Classical in
/-- A chord joining a new arc to a system is unseparated. -/
theorem unseparated_dart (hs : (arcData hS).IsSystem (insert ((arcData hS).arc d) ρ)) :
    Unseparated (chordsOf ρ) (base d.1.1) d.1.2 := fun c hc hcr =>
  (isSystem_chordsOf hS hs).not_crosses c (chordsOf_mono (Finset.subset_insert _ _) hc) _
    (dartChord_mem_chordsOf_iff.2 (Finset.mem_insert_self _ _)) hcr

open Classical in
/-- The chord of a new end lies in the region at its gap, with any translate. -/
theorem chord_mem_gapSet (hs : (arcData hS).IsSystem (insert ((arcData hS).arc d) ρ)) :
    base d.1.1 ∈ gapSet ρ ((arcData hS).gapOf ρ d) ∧
      d.1.2 ∈ gapSet ρ ((arcData hS).gapOf ρ d) := by
  rw [gapSet_gapOf]
  exact ⟨self_mem_gapRegion (base_mem _), mem_gapRegion_below d.mem (unseparated_dart hs)⟩

/-- The chord of an end of a system lies in the regions beside it. -/
theorem chord_mem_sides (hρ : (arcData hS).IsSystem ρ) (hd : (arcData hS).arc d ∈ ρ) :
    (base d.1.1 ∈ gapSet ρ ((arcData hS).gapOf ρ d) ∧
      d.1.2 ∈ gapSet ρ ((arcData hS).gapOf ρ d) ∧
      ∀ z ∈ gapSet ρ ((arcData hS).gapOf ρ d), ¬Between (base d.1.1) d.1.2 z) ∧
    (base d.1.1 ∈ gapSet ρ ((arcData hS).gapAbove ρ d) ∧
      d.1.2 ∈ gapSet ρ ((arcData hS).gapAbove ρ d) ∧
      ∀ z ∈ gapSet ρ ((arcData hS).gapAbove ρ d), ¬Between d.1.2 (base d.1.1) z) := by
  have hc : s(base d.1.1, d.1.2) ∈ chordsOf ρ := dartChord_mem_chordsOf_iff.2 hd
  have hu : Unseparated (chordsOf ρ) (base d.1.1) d.1.2 :=
    fun c hc' => (isSystem_chordsOf hS hρ).not_crosses c hc' _ hc
  rw [gapSet_gapOf, gapSet_gapAbove hd]
  exact ⟨⟨self_mem_gapRegion (base_mem _), mem_gapRegion_below d.mem hu,
    fun z hz => not_between_of_mem_below hc hz⟩, self_mem_gapRegion (base_mem _),
    mem_gapRegion_above d.mem hu, fun z hz h => not_between_of_mem_above hc hz h.rotate⟩

/-- Translation carries a side to a side. -/
theorem not_between_image {R : Set P} (hR : R ⊆ Q) {g : π} (hg : g ∈ H) {x y : P} (hx : x ∈ Q)
    (hy : y ∈ Q) (hA : IsActing H Q) (h : ∀ z ∈ R, ¬Between x y z) :
    ∀ z ∈ (g • ·) '' R, ¬Between (g • x) (g • y) z := by
  rintro _ ⟨z, hz, rfl⟩ hb
  exact h z hz ((hA.between_smul_iff hg hx hy (hR hz)).1 hb)

/-- Two ends of one arc see the same region on the two sides. -/
theorem gapSet_gapAbove_eq_smul (hρ : (arcData hS).IsSystem ρ)
    (hd : (arcData hS).arc d ∈ ρ) :
    ∃ g ∈ H, (g • ·) '' gapSet ρ ((arcData hS).gapOf ρ ((arcData hS).rev d)) =
      gapSet ρ ((arcData hS).gapAbove ρ d) := by
  obtain ⟨g, hg, hgx, hgy⟩ := revDart_spec hS.toIsActing d
  have hd' : (arcData hS).arc ((arcData hS).rev d) ∈ ρ := by rwa [(arcData hS).arc_rev]
  obtain ⟨⟨hx', hy', hside'⟩, -⟩ := chord_mem_sides hρ hd'
  obtain ⟨-, hx, hy, hside⟩ := chord_mem_sides hρ hd
  have hR' := isRegion_gapSet d hρ ((arcData hS).isGap_gapOf ρ ((arcData hS).rev d))
  refine ⟨g, hg, (hR'.smul hS.toIsActing (isSystem_chordsOf hS hρ) hg).eq_of_side
    (isRegion_gapSet d hρ (ArcData.isGap_gapAbove hd)) d.ne.symm ⟨_, hx', hgx⟩ ⟨_, hy', hgy⟩
    hy hx ?_ hside⟩
  have h := not_between_image hR'.subset hg (base_mem _) (Dart.mem _) hS.toIsActing hside'
  rwa [show g • base ((arcData hS).rev d).1.1 = d.1.2 from hgx,
    show g • ((arcData hS).rev d).1.2 = base d.1.1 from hgy] at h

open Classical in
/-- A region other than that of a new arc is not cut by it. -/
theorem gapSet_eq_of_ne
    (hs : (arcData hS).IsSystem (insert ((arcData hS).arc d) ρ))
    (hG : (arcData hS).IsGap (insert ((arcData hS).arc d) ρ) G)
    (hne : setOrbit H (gapSet ρ ((arcData hS).proj ρ G)) ≠
      setOrbit H (gapSet ρ ((arcData hS).gapOf ρ d))) :
    gapSet (insert ((arcData hS).arc d) ρ) G = gapSet ρ ((arcData hS).proj ρ G) := by
  have hsub := Finset.subset_insert ((arcData hS).arc d) ρ
  have hρ : (arcData hS).IsSystem ρ := hs.mono hsub
  have hR := isRegion_gapSet d hρ (ArcData.isGap_proj hG hsub)
  have hRd := isRegion_gapSet d hρ ((arcData hS).isGap_gapOf ρ d)
  obtain ⟨hx, hy⟩ := chord_mem_gapSet hs
  have huns : ∀ a ∈ gapSet ρ ((arcData hS).proj ρ G), ∀ b ∈ gapSet ρ ((arcData hS).proj ρ G),
      Unseparated (chordsOf (insert ((arcData hS).arc d) ρ)) a b := by
    rintro a ha b hb c ⟨v, hv, hc⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · obtain ⟨g, hg, rfl⟩ : c ∈ dartOrbit d := hc
      refine fun hcr => hR.not_linked_of_ne
        (hRd.smul hS.toIsActing (isSystem_chordsOf hS hρ) hg) (fun h => hne ?_) ⟨_, hx, rfl⟩
        ⟨_, hy, rfl⟩ ha hb (crosses_mk.1 hcr)
      exact (setOrbit_eq hg h.symm).symm
    · exact hR.unseparated ha hb c ⟨v, hv, hc⟩
  exact (isRegion_gapSet d hs hG).eq_of_subset
    (hR.of_unseparated (chordsOf_mono hsub) huns).prop (gapSet_subset_proj hsub hG)

open Classical in
/-- The region of a new arc is cut into translates of the two sides of the arc. -/
theorem gapSet_eq_side (hd : (arcData hS).arc d ∉ ρ)
    (hs : (arcData hS).IsSystem (insert ((arcData hS).arc d) ρ))
    (hG : (arcData hS).IsGap (insert ((arcData hS).arc d) ρ) G)
    (he : setOrbit H (gapSet ρ ((arcData hS).proj ρ G)) =
      setOrbit H (gapSet ρ ((arcData hS).gapOf ρ d))) :
    setOrbit H (gapSet (insert ((arcData hS).arc d) ρ) G) =
        setOrbit H (gapSet (insert ((arcData hS).arc d) ρ)
          ((arcData hS).gapOf (insert ((arcData hS).arc d) ρ) d)) ∨
      setOrbit H (gapSet (insert ((arcData hS).arc d) ρ) G) =
        setOrbit H (gapSet (insert ((arcData hS).arc d) ρ)
          ((arcData hS).gapAbove (insert ((arcData hS).arc d) ρ) d)) := by
  set ρ' := insert ((arcData hS).arc d) ρ with hρ'def
  have hsub : ρ ⊆ ρ' := Finset.subset_insert _ _
  have hmem : (arcData hS).arc d ∈ ρ' := Finset.mem_insert_self _ _
  have hρ : (arcData hS).IsSystem ρ := hs.mono hsub
  have hA := hS.toIsActing
  have hE := isSystem_chordsOf hS hρ
  have hE' := isSystem_chordsOf hS hs
  set R := gapSet ρ ((arcData hS).proj ρ G)
  set T := gapSet ρ' G
  set Rd := gapSet ρ ((arcData hS).gapOf ρ d) with hRddef
  set B := gapSet ρ' ((arcData hS).gapOf ρ' d)
  set A := gapSet ρ' ((arcData hS).gapAbove ρ' d)
  have hR : IsRegion Q (chordsOf ρ) R := isRegion_gapSet d hρ (ArcData.isGap_proj hG hsub)
  have hT : IsRegion Q (chordsOf ρ') T := isRegion_gapSet d hs hG
  have hB : IsRegion Q (chordsOf ρ') B := isRegion_gapSet d hs ((arcData hS).isGap_gapOf _ _)
  have hA' : IsRegion Q (chordsOf ρ') A := isRegion_gapSet d hs (ArcData.isGap_gapAbove hmem)
  have hBsub : B ⊆ Rd := by
    have := gapSet_subset_proj hsub ((arcData hS).isGap_gapOf ρ' d)
    rwa [ArcData.proj_gapOf hsub] at this
  have hAsub : A ⊆ Rd := by
    have := gapSet_subset_proj hsub (ArcData.isGap_gapAbove hmem)
    rwa [ArcData.proj_gapAbove_of_notMem hsub hd] at this
  obtain ⟨⟨hBx, hBy, hBside⟩, hAx, hAy, hAside⟩ := chord_mem_sides hs hmem
  obtain ⟨g, hg, hgR⟩ := exists_smul_of_setOrbit_eq he
  have hTR : T ⊆ R := gapSet_subset_proj hsub hG
  have hne : T ≠ R := by
    intro hTeq
    have hRd' : IsRegion Q (chordsOf ρ') Rd := hgR ▸ (hTeq ▸ hT).smul hA hE' hg
    have e₁ : B = Rd := hB.eq_of_subset hRd'.prop hBsub
    have e₂ : A = Rd := hA'.eq_of_subset hRd'.prop hAsub
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ :=
      exists_three_mem_gapSet d hs ((arcData hS).isGap_gapOf ρ' d)
    have key : ∀ z ∈ B, z = base d.1.1 ∨ z = d.1.2 := by
      intro z hz
      have h₁ := hBside z hz
      have h₂ := hAside z (show z ∈ A by rw [e₂, ← e₁]; exact hz)
      have := d.ne
      grind [Between]
    rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl <;>
      rcases key c hc with rfl | rfl <;> simp at hab hbc hac
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := exists_three_mem_gapSet d hs hG
  obtain ⟨u, v, huv, huv', hu, hv, hside⟩ :=
    hR.exists_side hS hE' hT hTR hne hab hbc hac ha hb hc
  obtain ⟨w, hw, hcw⟩ := huv
  rcases Finset.mem_insert.1 hw with rfl | hw
  swap
  · exact absurd ⟨w, hw, hcw⟩ huv'
  obtain ⟨k, hk, hkuv⟩ : s(u, v) ∈ dartOrbit d := hcw
  simp only [dartChord, translate_mk, Sym2.eq_iff] at hkuv
  rcases hkuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inl (setOrbit_eq hk ((hB.smul hA hE' hk).eq_of_side hT ?_ ⟨_, hBx, rfl⟩
      ⟨_, hBy, rfl⟩ hu hv
      (not_between_image hB.subset hk (base_mem _) d.mem hA hBside) hside)).symm
    exact fun h => d.ne ((smul_left_cancel_iff k).1 h)
  · refine Or.inr (setOrbit_eq hk ((hA'.smul hA hE' hk).eq_of_side hT ?_ ⟨_, hAy, rfl⟩
      ⟨_, hAx, rfl⟩ hu hv
      (not_between_image hA'.subset hk d.mem (base_mem _) hA hAside) hside)).symm
    exact fun h => d.ne ((smul_left_cancel_iff k).1 h).symm

variable (H Q) in
/-- A genus of regions: invariant under translation, and lowered by cutting along an orbit of
chords by at most one if the two sides are translates, else at most split between them. -/
structure IsRegionGenus (gen : Set P → ℕ) : Prop where
  /-- Translates have the same genus. -/
  smul : ∀ E, IsSystem H Q E → IsEssentialSystem Q E → ∀ R, IsRegion Q E R → ∀ g ∈ H,
    gen ((g • ·) '' R) = gen R
  /-- Cutting along one orbit of chords. -/
  cut : ∀ E E', IsSystem H Q E → IsSystem H Q E' → IsEssentialSystem Q E' → E ⊆ E' →
    ∀ x y, IsArcChord H Q s(x, y) → s(x, y) ∉ E →
    (∀ c ∈ E', c ∈ E ∨ ∃ g ∈ H, translate g s(x, y) = c) → s(x, y) ∈ E' →
    ∀ R A B, IsRegion Q E R → IsRegion Q E' A → IsRegion Q E' B → A ⊆ R → B ⊆ R →
    x ∈ A → y ∈ A → x ∈ B → y ∈ B →
    (∀ z ∈ B, ¬Between x y z) → (∀ z ∈ A, ¬Between y x z) →
      ((∃ g ∈ H, (g • ·) '' B = A) → gen R ≤ gen B + 1) ∧
      ((∀ g ∈ H, (g • ·) '' B ≠ A) → gen R ≤ gen B + gen A)

open Classical in
/-- The genus of an orbit of regions. -/
noncomputable def orbitGenus (gen : Set P → ℕ) (O : Set (Set P)) : ℕ :=
  if h : O.Nonempty then gen h.some else 0

/-- The genus of the orbit of a region is that of the region. -/
theorem orbitGenus_setOrbit {gen : Set P → ℕ} (hgen : IsRegionGenus H Q gen)
    (hρ : (arcData hS).IsSystem ρ) {R : Set P} (hR : IsRegion Q (chordsOf ρ) R) :
    orbitGenus gen (setOrbit H R) = gen R := by
  have hne : (setOrbit H R).Nonempty := ⟨R, self_mem_setOrbit R⟩
  rw [orbitGenus, dif_pos hne]
  obtain ⟨g, hg, hgR⟩ := hne.some_mem
  rw [← hgR]
  exact hgen.smul _ (isSystem_chordsOf hS hρ) (isEssentialSystem_chordsOf hS.toIsActing ρ) R hR g hg

open Classical in
/-- The inputs of a cut along a new arc. -/
theorem genus_cut {gen : Set P → ℕ} (hgen : IsRegionGenus H Q gen)
    (hd : (arcData hS).arc d ∉ ρ)
    (hs : (arcData hS).IsSystem (insert ((arcData hS).arc d) ρ)) :
    let ρ' := insert ((arcData hS).arc d) ρ
    let R := setOrbit H (gapSet ρ ((arcData hS).gapOf ρ d))
    let B := setOrbit H (gapSet ρ' ((arcData hS).gapOf ρ' d))
    let A := setOrbit H (gapSet ρ' ((arcData hS).gapAbove ρ' d))
    (B = A → orbitGenus gen R ≤ orbitGenus gen B + 1) ∧
      (B ≠ A → orbitGenus gen R ≤ orbitGenus gen B + orbitGenus gen A) := by
  intro ρ' R B A
  have hsub : ρ ⊆ ρ' := Finset.subset_insert _ _
  have hmem : (arcData hS).arc d ∈ ρ' := Finset.mem_insert_self _ _
  have hρ : (arcData hS).IsSystem ρ := hs.mono hsub
  have hB := isRegion_gapSet d hs ((arcData hS).isGap_gapOf ρ' d)
  have hA := isRegion_gapSet d hs (ArcData.isGap_gapAbove hmem)
  have hR := isRegion_gapSet d hρ ((arcData hS).isGap_gapOf ρ d)
  have hBsub := gapSet_subset_proj hsub ((arcData hS).isGap_gapOf ρ' d)
  have hAsub := gapSet_subset_proj hsub (ArcData.isGap_gapAbove hmem)
  rw [ArcData.proj_gapOf hsub] at hBsub
  rw [ArcData.proj_gapAbove_of_notMem hsub hd] at hAsub
  obtain ⟨⟨hBx, hBy, hBside⟩, hAx, hAy, hAside⟩ := chord_mem_sides hs hmem
  have hcut := hgen.cut _ _ (isSystem_chordsOf hS hρ) (isSystem_chordsOf hS hs)
    (isEssentialSystem_chordsOf hS.toIsActing ρ') (chordsOf_mono hsub) _ _ d.2 (chord_notMem hd)
    (by
      rintro c ⟨w, hw, hc⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      exacts [Or.inr hc, Or.inl ⟨w, hw, hc⟩])
    (dartChord_mem_chordsOf_iff.2 hmem) _ _ _ hR hA hB hAsub hBsub hAx hAy hBx hBy hBside hAside
  simp only [R, A, B, ρ', orbitGenus_setOrbit hgen hρ hR, orbitGenus_setOrbit hgen hs hA,
    orbitGenus_setOrbit hgen hs hB]
  exact ⟨fun h => hcut.1 (exists_smul_of_setOrbit_eq h),
    fun h => hcut.2 fun g hg hgB => h (setOrbit_eq hg hgB)⟩

variable (hS)

open Classical in
/-- The arc model of a chord surface with a genus of regions. -/
noncomputable def arcModel {gen : Set P → ℕ} (hgen : IsRegionGenus H Q gen)
    (hbound : ∃ B, ∀ ρ, (arcData hS).IsSystem ρ → ρ.card ≤ B) : Connectivity.ArcModel.{u} where
  toArcData := arcData hS
  Region := Set (Set P)
  region ρ G := setOrbit H (gapSet ρ G)
  genus _ O := orbitGenus gen O
  exists_bound := hbound
  proj_region := by
    intro ρ ρ' hρ' hsub G K hG hK h
    rcases eq_or_ne ρ ρ' with rfl | hne
    · rwa [ArcData.proj_self hG, ArcData.proj_self hK]
    · obtain ⟨w, -, -⟩ := Finset.exists_of_ssubset (hsub.ssubset_of_ne hne)
      obtain ⟨d, -⟩ := (arcData hS).arc_surjective w
      obtain ⟨g, hg, hgG⟩ := exists_smul_of_setOrbit_eq h
      have hρ : (arcData hS).IsSystem ρ := hρ'.mono hsub
      obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := exists_three_mem_gapSet d hρ' hK
      have hmem : ∀ z ∈ gapSet ρ' K, z ∈ (g • ·) '' gapSet ρ ((arcData hS).proj ρ G) :=
        fun z hz => Set.image_mono (gapSet_subset_proj hsub hG) (hgG ▸ hz)
      refine setOrbit_eq hg (((isRegion_gapSet d hρ (ArcData.isGap_proj hG hsub)).smul
        hS.toIsActing (isSystem_chordsOf hS hρ) hg).eq_of_three
        (isRegion_gapSet d hρ (ArcData.isGap_proj hK hsub)) hab hbc hac (hmem a ha) (hmem b hb)
        (hmem c hc) (gapSet_subset_proj hsub hK ha) (gapSet_subset_proj hsub hK hb)
        (gapSet_subset_proj hsub hK hc))
  region_rev := by
    intro ρ d hd hs
    have hρ : (arcData hS).IsSystem ρ := hs.mono (Finset.subset_insert _ _)
    obtain ⟨g, hg, hgx, hgy⟩ := revDart_spec hS.toIsActing d
    have hs' : (arcData hS).IsSystem (insert ((arcData hS).arc ((arcData hS).rev d)) ρ) := by
      rwa [(arcData hS).arc_rev]
    obtain ⟨hx', hy'⟩ := chord_mem_gapSet hs'
    obtain ⟨hx, hy⟩ := chord_mem_gapSet hs
    exact setOrbit_eq hg (((isRegion_gapSet d hρ ((arcData hS).isGap_gapOf ρ _)).smul
      hS.toIsActing (isSystem_chordsOf hS hρ) hg).eq_of_pair
      (isRegion_gapSet d hρ ((arcData hS).isGap_gapOf ρ d)) d.ne ⟨_, hy', hgy⟩ ⟨_, hx', hgx⟩
      hx hy (chord_notMem hd))
  compat_of_region_ne := by
    intro ρ d e _ _ hds hes hne c hc f hf hcr
    have hρ : (arcData hS).IsSystem ρ := hds.mono (Finset.subset_insert _ _)
    have hsys := isSystem_chordsOf hS hρ
    obtain ⟨g, hg, rfl⟩ : c ∈ dartOrbit d := hc
    obtain ⟨k, hk, rfl⟩ : f ∈ dartOrbit e := hf
    obtain ⟨hx, hy⟩ := chord_mem_gapSet hds
    obtain ⟨hx', hy'⟩ := chord_mem_gapSet hes
    have := ((isRegion_gapSet d hρ ((arcData hS).isGap_gapOf ρ d)).smul
      hS.toIsActing hsys hg).eq_of_linked
      ((isRegion_gapSet d hρ ((arcData hS).isGap_gapOf ρ e)).smul hS.toIsActing hsys hk)
      ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ ⟨_, hx', rfl⟩ ⟨_, hy', rfl⟩ (crosses_mk.1 hcr)
    exact hne ((setOrbit_eq hg this).trans (setOrbit_eq hk rfl).symm)
  region_gapAbove := by
    intro ρ d hd hρ
    obtain ⟨g, hg, h⟩ := gapSet_gapAbove_eq_smul hρ hd
    exact (setOrbit_eq hg h).symm
  region_eq_of_ne := by
    intro ρ d hd hs G K hG hK he hne
    rw [gapSet_eq_of_ne hs hG hne, gapSet_eq_of_ne hs hK (he ▸ hne)]
    exact he
  genus_eq_of_ne := by
    intro ρ d hd hs G hG hne
    rw [gapSet_eq_of_ne hs hG hne]
  region_eq_or_eq := fun hd hs _ hG he => gapSet_eq_side hd hs hG he
  genus_nonseparating := fun hd hs he => (genus_cut hgen hd hs).1 he
  genus_separating := fun hd hs hne => (genus_cut hgen hd hs).2 hne

end StableMappingClass.Chord
