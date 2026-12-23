/-
The triangle between an arc and its slide, and the loops that slide back to arcs.
-/
import Canon.Lemmas.StableMappingClass.ArcComplex.SideSetting

/-!
# The triangle of a slide

When `a` is followed by `b` in a region and a system holds the chord `xa` and joins `x` to `b`
by a chord or a boundary side, `a`, `b`, `x` span a region of it, which is no translate of the
region beyond either long side: both separate.  Conversely a loop that does not separate is the
slide of an arc.
-/

namespace StableMappingClass.Chord

open Connectivity

universe u v

variable {π : Type v} {P : Type u} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {hS : IsSurface H Q}
variable {ρ σ : Finset (arcData hS).Arc} {R : Set P} {c₀ c₁ : (arcData hS).Gap}
  {a b x : P} {v w : (arcData hS).Arc}

namespace SideSetting

variable (hT : SideSetting ρ R c₀ c₁)

include hT

open Classical in
/-- The three points span a region of the system. -/
theorem exists_triangle (hσ : (arcData hS).IsSystem σ) (hsub : ρ ⊆ σ)
    (ha : IsOver ρ R c₀ a) (hx : IsOver ρ R c₀ x) (hb : IsOver ρ R c₁ b) (hab : IsNext R a b)
    (hxa : x ≠ a) (hxaσ : s(x, a) ∈ chordsOf σ)
    (hbx : s(b, x) ∈ chordsOf σ ∨ IsNext Q b x) :
    ∃ T, IsRegion Q (chordsOf σ) T ∧ T ⊆ R ∧ a ∈ T ∧ b ∈ T ∧ x ∈ T ∧
      ∀ z ∈ T, z = a ∨ z = b ∨ z = x := by
  have hσs := isSystem_chordsOf hS hσ
  have hbt := hab.between_of_mem hx.mem hxa (hT.ne hx hb)
  have hab' : Unseparated (chordsOf σ) a b := by
    obtain ⟨p, hp, hside⟩ := hT.isRegion.exists_next hS (isSystem_chordsOf hS hT.isSystem) ha.mem
      hx.mem hxa
    obtain rfl := hab.right_unique hp
    exact hside.elim (fun k => k.unseparated hσs) fun k => hσs.unseparated (chordsOf_mono hsub k)
  have hbx' : Unseparated (chordsOf σ) b x :=
    hbx.elim (fun k => hσs.unseparated k) fun k => k.unseparated hσs
  have hxa' : Unseparated (chordsOf σ) x a := hσs.unseparated hxaσ
  obtain ⟨T, hTreg, hsubT⟩ := exists_isRegion_superset_of_ne hS hσs (K := {a, b, x})
    (by rintro z (rfl | rfl | rfl)
        exacts [hT.isRegion.subset ha.mem, hT.isRegion.subset hb.mem, hT.isRegion.subset hx.mem])
    (by rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl)
        exacts [Unseparated.refl _ _, hab', hxa'.symm, hab'.symm, Unseparated.refl _ _, hbx',
          hxa', hbx'.symm, Unseparated.refl _ _])
    (Set.mem_insert a _) (Set.mem_insert_of_mem _ (Set.mem_insert b _)) hab.2.2.1
  have hAT : a ∈ T := hsubT (Set.mem_insert _ _)
  have hBT : b ∈ T := hsubT (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hXT : x ∈ T := hsubT (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  obtain ⟨R₂, hR₂, hTR₂⟩ := hTreg.exists_superset hS (isSystem_chordsOf hS hT.isSystem)
    (chordsOf_mono hsub)
  obtain rfl : R = R₂ := hT.isRegion.eq_of_three hR₂ hab.2.2.1 (hT.ne hx hb).symm hxa.symm ha.mem
    hb.mem hx.mem (hTR₂ hAT) (hTR₂ hBT) (hTR₂ hXT)
  refine ⟨T, hTreg, hTR₂, hAT, hBT, hXT, fun z hz => ?_⟩
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨n₁, n₂, n₃⟩ := hne
  have h₁ : ¬Between a z b := hab.2.2.2 z (hTR₂ hz)
  have h₂ : ¬Between x z a := fun k =>
    hTreg.unseparated hz hBT _ hxaσ (crosses_mk.2 (Or.inl ⟨k, hbt⟩))
  have h₃ : ¬Between b z x := by
    rcases hbx with k | k
    · exact fun k' => hTreg.unseparated hz hAT _ k
        (crosses_mk.2 (Or.inl ⟨k', hbt.rotate.rotate⟩))
    · exact k.2.2.2 z (hT.isRegion.subset (hTR₂ hz))
  grind [Between]

open Classical in
/-- A translate of the triangle inside the region is given by an element of the group of the
region. -/
theorem mem_regionGroup_of_triangle {g : π} (hg : g ∈ H) (ha : a ∈ R) (hb : b ∈ R) (hx : x ∈ R)
    (hab : a ≠ b) (hbx : b ≠ x) (hax : a ≠ x) (hga : g • a ∈ R) (hgb : g • b ∈ R)
    (hgx : g • x ∈ R) : g ∈ regionGroup H R := by
  refine IsRegion.mem_regionGroup_of_image_eq hg ?_
  exact (hT.isRegion.smul hS.toIsActing (isSystem_chordsOf hS hT.isSystem) hg).eq_of_three
    hT.isRegion (fun h => hab ((smul_left_cancel_iff g).1 h))
    (fun h => hbx ((smul_left_cancel_iff g).1 h)) (fun h => hax ((smul_left_cancel_iff g).1 h))
    ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨x, hx, rfl⟩ hga hgb hgx

open Classical in
/-- The triangle lies below the loop at `a`, which separates. -/
theorem triangle_loop (hσ : (arcData hS).IsSystem σ) (hsub : ρ ⊆ σ) (ha : IsOver ρ R c₀ a)
    (hx : IsOver ρ R c₀ x) (hb : IsOver ρ R c₁ b) (hab : IsNext R a b) (hxa : x ≠ a)
    (hbx : s(b, x) ∈ chordsOf σ ∨ IsNext Q b x) {d : (arcData hS).Dart}
    (hdρ : (arcData hS).arc d ∉ ρ) (hdσ : (arcData hS).arc d ∈ σ) {g : π} (hg : g ∈ H)
    (hga : g • base d.1.1 = a) (hgx : g • d.1.2 = x) {T : Set P}
    (hTreg : IsRegion Q (chordsOf σ) T) (haT : a ∈ T) (hbT : b ∈ T) (hxT : x ∈ T)
    (hall : ∀ z ∈ T, z = a ∨ z = b ∨ z = x) :
    setOrbit H (gapSet σ ((arcData hS).gapOf σ d)) = setOrbit H T ∧
      setOrbit H (gapSet σ ((arcData hS).gapAbove σ d)) ≠ setOrbit H T := by
  have hσs := isSystem_chordsOf hS hσ
  have hne := hT.ne hx hb
  have hbt := hab.between_of_mem hx.mem hxa hne
  obtain ⟨⟨hBx, hBy, hBside⟩, hAx, hAy, hAside⟩ := chord_mem_sides hσ hdσ
  have hB := (isRegion_gapSet d hσ ((arcData hS).isGap_gapOf σ d)).smul hS.toIsActing hσs hg
  have hA := (isRegion_gapSet d hσ (ArcData.isGap_gapAbove hdσ)).smul hS.toIsActing hσs hg
  have hBside' : ∀ z ∈ (g • ·) '' gapSet σ ((arcData hS).gapOf σ d), ¬Between a x z := by
    have := not_between_image (isRegion_gapSet d hσ ((arcData hS).isGap_gapOf σ d)).subset hg
      (base_mem _) d.mem hS.toIsActing hBside
    rwa [hga, hgx] at this
  have hAside' : ∀ z ∈ (g • ·) '' gapSet σ ((arcData hS).gapAbove σ d), ¬Between x a z := by
    have := not_between_image (isRegion_gapSet d hσ (ArcData.isGap_gapAbove hdσ)).subset hg
      d.mem (base_mem _) hS.toIsActing hAside
    rwa [hga, hgx] at this
  have hTB : (g • ·) '' gapSet σ ((arcData hS).gapOf σ d) = T := by
    refine hB.eq_of_side hTreg hxa.symm ⟨_, hBx, hga⟩ ⟨_, hBy, hgx⟩ haT hxT hBside' fun z hz => ?_
    rcases hall z hz with rfl | rfl | rfl
    · exact fun k => k.ne_outer rfl
    · exact fun k => hbt.asymm k.rotate
    · exact fun k => k.ne_right rfl
  refine ⟨setOrbit_eq hg hTB, fun he => ?_⟩
  obtain ⟨j, hj, hjT⟩ := exists_smul_of_setOrbit_eq he
  set k := g * j⁻¹ with hk
  have hkH : k ∈ H := H.mul_mem hg (H.inv_mem hj)
  have hAeq : (g • ·) '' gapSet σ ((arcData hS).gapAbove σ d) = (k • ·) '' T := by
    rw [← hjT, Set.image_image]
    simp [k, mul_smul]
  have hAR : (g • ·) '' gapSet σ ((arcData hS).gapAbove σ d) ⊆ R := by
    have hsubp := gapSet_subset_proj hsub (ArcData.isGap_gapAbove hdσ)
    rw [ArcData.proj_gapAbove_of_notMem hsub hdρ] at hsubp
    have hd' := chord_mem_gapSet (d := d) (ρ := ρ)
      (hσ.mono (Finset.insert_subset hdσ hsub))
    have : (g • ·) '' gapSet ρ ((arcData hS).gapOf ρ d) = R := by
      refine ((isRegion_gapSet d hT.isSystem ((arcData hS).isGap_gapOf ρ d)).smul hS.toIsActing
        (isSystem_chordsOf hS hT.isSystem) hg).eq_of_pair hT.isRegion hxa.symm ⟨_, hd'.1, hga⟩
        ⟨_, hd'.2, hgx⟩ ha.mem hx.mem fun hc => chord_notMem hdρ ?_
      rw [← hga, ← hgx] at hc
      simpa using (isSystem_chordsOf hS hT.isSystem).translate_mem _ (H.inv_mem hg) _ hc
    exact (Set.image_mono hsubp).trans this.subset
  have hkR : k ∈ regionGroup H R :=
    hT.mem_regionGroup_of_triangle hkH ha.mem hb.mem hx.mem hab.2.2.1 hne.symm hxa.symm
      (hAR (hAeq ▸ ⟨a, haT, rfl⟩)) (hAR (hAeq ▸ ⟨b, hbT, rfl⟩)) (hAR (hAeq ▸ ⟨x, hxT, rfl⟩))
  -- both ends of the loop come from points over the first gap
  have key : ∀ p, IsOver ρ R c₀ p → p ∈ (k • ·) '' T → p = k • a ∨ p = k • x := by
    rintro p hp ⟨z, hz, rfl⟩
    rcases hall z hz with rfl | rfl | rfl
    exacts [Or.inl rfl, absurd rfl (hT.ne hp (hb.smul hkR)), Or.inr rfl]
  have hk1 : k = 1 := by
    rcases key a ha (hAeq ▸ ⟨_, hAx, hga⟩) with e | e
    · exact hT.eq_one hkR ha.mem e.symm
    · rcases key x hx (hAeq ▸ ⟨_, hAy, hgx⟩) with e' | e'
      · exact hT.eq_one_of_swap hkR ha.mem e'.symm e.symm
      · exact hT.eq_one hkR hx.mem e'.symm
  refine hAside' b ?_ hbt.rotate.rotate
  rw [hAeq, hk1]
  exact ⟨b, hbT, one_smul _ _⟩

open Classical in
/-- The triangle lies below the arc at `x`, which separates. -/
theorem triangle_arc (hσ : (arcData hS).IsSystem σ) (hsub : ρ ⊆ σ) (ha : IsOver ρ R c₀ a)
    (hx : IsOver ρ R c₀ x) (hb : IsOver ρ R c₁ b) (hab : IsNext R a b) (hxa : x ≠ a)
    {d : (arcData hS).Dart}
    (hdρ : (arcData hS).arc d ∉ ρ) (hdσ : (arcData hS).arc d ∈ σ) {g : π} (hg : g ∈ H)
    (hgx : g • base d.1.1 = x) (hgb : g • d.1.2 = b) {T : Set P}
    (hTreg : IsRegion Q (chordsOf σ) T) (haT : a ∈ T) (hbT : b ∈ T) (hxT : x ∈ T)
    (hall : ∀ z ∈ T, z = a ∨ z = b ∨ z = x) :
    setOrbit H (gapSet σ ((arcData hS).gapOf σ d)) = setOrbit H T ∧
      setOrbit H (gapSet σ ((arcData hS).gapAbove σ d)) ≠ setOrbit H T := by
  have hσs := isSystem_chordsOf hS hσ
  have hne := hT.ne hx hb
  have hbt := hab.between_of_mem hx.mem hxa hne
  obtain ⟨⟨hBx, hBy, hBside⟩, hAx, hAy, hAside⟩ := chord_mem_sides hσ hdσ
  have hB := (isRegion_gapSet d hσ ((arcData hS).isGap_gapOf σ d)).smul hS.toIsActing hσs hg
  have hBside' : ∀ z ∈ (g • ·) '' gapSet σ ((arcData hS).gapOf σ d), ¬Between x b z := by
    have := not_between_image (isRegion_gapSet d hσ ((arcData hS).isGap_gapOf σ d)).subset hg
      (base_mem _) d.mem hS.toIsActing hBside
    rwa [hgx, hgb] at this
  have hAside' : ∀ z ∈ (g • ·) '' gapSet σ ((arcData hS).gapAbove σ d), ¬Between b x z := by
    have := not_between_image (isRegion_gapSet d hσ (ArcData.isGap_gapAbove hdσ)).subset hg
      d.mem (base_mem _) hS.toIsActing hAside
    rwa [hgx, hgb] at this
  have hTB : (g • ·) '' gapSet σ ((arcData hS).gapOf σ d) = T := by
    refine hB.eq_of_side hTreg hne ⟨_, hBx, hgx⟩ ⟨_, hBy, hgb⟩ hxT hbT hBside' fun z hz => ?_
    rcases hall z hz with rfl | rfl | rfl
    · exact fun k => k.asymm hbt.rotate.rotate.rotate |>.elim
    · exact fun k => k.ne_right rfl
    · exact fun k => k.ne_outer rfl
  refine ⟨setOrbit_eq hg hTB, fun he => ?_⟩
  obtain ⟨j, hj, hjT⟩ := exists_smul_of_setOrbit_eq he
  set k := g * j⁻¹ with hk
  have hkH : k ∈ H := H.mul_mem hg (H.inv_mem hj)
  have hAeq : (g • ·) '' gapSet σ ((arcData hS).gapAbove σ d) = (k • ·) '' T := by
    rw [← hjT, Set.image_image]
    simp [k, mul_smul]
  have hAR : (g • ·) '' gapSet σ ((arcData hS).gapAbove σ d) ⊆ R := by
    have hsubp := gapSet_subset_proj hsub (ArcData.isGap_gapAbove hdσ)
    rw [ArcData.proj_gapAbove_of_notMem hsub hdρ] at hsubp
    have hd' := chord_mem_gapSet (d := d) (ρ := ρ)
      (hσ.mono (Finset.insert_subset hdσ hsub))
    have : (g • ·) '' gapSet ρ ((arcData hS).gapOf ρ d) = R := by
      refine ((isRegion_gapSet d hT.isSystem ((arcData hS).isGap_gapOf ρ d)).smul hS.toIsActing
        (isSystem_chordsOf hS hT.isSystem) hg).eq_of_pair hT.isRegion hne ⟨_, hd'.1, hgx⟩
        ⟨_, hd'.2, hgb⟩ hx.mem hb.mem fun hc => chord_notMem hdρ ?_
      rw [← hgx, ← hgb] at hc
      simpa using (isSystem_chordsOf hS hT.isSystem).translate_mem _ (H.inv_mem hg) _ hc
    exact (Set.image_mono hsubp).trans this.subset
  have hkR : k ∈ regionGroup H R :=
    hT.mem_regionGroup_of_triangle hkH ha.mem hb.mem hx.mem hab.2.2.1 hne.symm hxa.symm
      (hAR (hAeq ▸ ⟨a, haT, rfl⟩)) (hAR (hAeq ▸ ⟨b, hbT, rfl⟩)) (hAR (hAeq ▸ ⟨x, hxT, rfl⟩))
  have hk1 : k = 1 := by
    obtain ⟨z, hz, hzb⟩ : b ∈ (k • ·) '' T := hAeq ▸ ⟨_, hAy, hgb⟩
    rcases hall z hz with rfl | rfl | rfl
    · exact absurd hzb (hT.ne (ha.smul hkR) hb)
    · exact hT.eq_one hkR hb.mem hzb
    · exact absurd hzb (hT.ne (hx.smul hkR) hb)
  refine hAside' a ?_ hbt.rotate
  rw [hAeq, hk1]
  exact ⟨a, haT, one_smul _ _⟩

end SideSetting

end StableMappingClass.Chord
