/-
Regions of a chord system and of a finer one.
-/
import Canon.Lemmas.StableMappingClass.Chord.Refine

/-!
# Refining a system

When a system `T` contains a system `S`, each region of `T` lies in one of `S`, the regions of
`T` inside a region `R` are those of the surface `R` cut along the chords of `T` in it, and an
orbit of new chords cuts only the region that contains it, into at most two orbits of regions.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {S T : Set (Sym2 P)} {R R' : Set P}

namespace IsRegion

/-- A region is not empty. -/
theorem nonempty (hQ : IsSurface H Q) (hR : IsRegion Q S R) : R.Nonempty := by
  obtain ⟨x, hx⟩ := hQ.nonempty
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have := hR.mem_of_forall hx (by simp [h])
  simp [h] at this

/-- A region has three points or is the whole surface. -/
theorem eq_univ_or_exists_three (hQ : IsSurface H Q) (hS : IsSystem H Q S)
    (hR : IsRegion Q S R) :
    R = Q ∨ ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  obtain ⟨a, ha⟩ := hR.nonempty hQ
  by_cases hQ' : ∀ z ∈ Q, z = a
  · exact Or.inl (Set.Subset.antisymm hR.subset fun z hz => hQ' z hz ▸ ha)
  push Not at hQ'
  obtain ⟨z, hz, hza⟩ := hQ'
  obtain ⟨b, hb, hba⟩ := hR.exists_ne hQ hS hz hza ha
  by_cases h3 : ∀ c ∈ R, c = a ∨ c = b
  · refine Or.inl (Set.Subset.antisymm hR.subset fun w hw => ?_)
    by_contra hwR
    have hwa : a ≠ w := fun h => hwR (h ▸ ha)
    have hwb : w ≠ b := fun h => hwR (h ▸ hb)
    have key : ∀ x ∈ R, ∀ y ∈ R, Between x w y → (∀ c ∈ R, c = x ∨ c = y) → False := by
      intro x hx y hy hxy hc
      obtain ⟨R', hR', hx', hy', v, hv, hv'⟩ :=
        exists_isRegion_between hQ hS (hR.subset hx) (hR.subset hy) (hR.unseparated hx hy) hw hxy
      have heq := hR.eq_of_subset hR'.prop fun c hcR =>
        (hc c hcR).elim (fun e => e ▸ hx') fun e => e ▸ hy'
      rcases hc v (heq ▸ hv) with rfl | rfl
      exacts [hv'.ne_left rfl, hv'.ne_right rfl]
    rcases between_total hwa hwb hba.symm with h | h
    exacts [key a ha b hb h h3, key b hb a ha h fun c hc => (h3 c hc).symm]
  · push Not at h3
    obtain ⟨c, hc, hca, hcb⟩ := h3
    exact Or.inr ⟨a, ha, b, hb, c, hc, hba.symm, hcb.symm, hca.symm⟩

/-- A region of a finer system lies in a region of the coarser one. -/
theorem exists_superset (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hST : S ⊆ T)
    (hR' : IsRegion Q T R') : ∃ R, IsRegion Q S R ∧ R' ⊆ R := by
  by_cases h : ∃ a ∈ R', ∃ b ∈ R', a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    exact exists_isRegion_superset_of_ne hQ hS hR'.subset
      (fun x hx y hy c hc => hR'.prop.2 x hx y hy c (hST hc)) ha hb hab
  · push Not at h
    obtain ⟨a, ha⟩ := hR'.nonempty hQ
    obtain ⟨R, hR, haR⟩ := exists_isRegion_mem hQ hS (hR'.subset ha)
    exact ⟨R, hR, fun x hx => h a ha x hx ▸ haR⟩

/-- A region of a finer system lies in only one region of the coarser one. -/
theorem eq_of_superset {R₁ R₂ : Set P} (hQ : IsSurface H Q) (hT : IsSystem H Q T)
    (hR' : IsRegion Q T R') (h₁ : IsRegion Q S R₁) (h₂ : IsRegion Q S R₂) (hsub₁ : R' ⊆ R₁)
    (hsub₂ : R' ⊆ R₂) : R₁ = R₂ := by
  rcases hR'.eq_univ_or_exists_three hQ hT with h | ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩
  · rw [Set.Subset.antisymm h₁.subset (h ▸ hsub₁), Set.Subset.antisymm h₂.subset (h ▸ hsub₂)]
  · exact h₁.eq_of_three h₂ hab hbc hac (hsub₁ ha) (hsub₁ hb) (hsub₁ hc) (hsub₂ ha) (hsub₂ hb)
      (hsub₂ hc)

/-- A chord of a finer system that separates two points of a region is new and lies in it. -/
theorem mem_of_crosses (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hT : IsSystem H Q T)
    (hST : S ⊆ T) (hR : IsRegion Q S R) {c : Sym2 P} {x y : P} (hc : c ∈ T) (hx : x ∈ R)
    (hy : y ∈ R) (hcr : Crosses c s(x, y)) : c ∉ S ∧ ∀ z ∈ c, z ∈ R := by
  refine ⟨fun h => hR.unseparated hx hy c h hcr, ?_⟩
  induction c using Sym2.ind with
  | h u v =>
    obtain ⟨R₀, hR₀, hsub⟩ := exists_isRegion_superset_of_ne hQ hS (K := {u, v})
      (Set.insert_subset (hT.mem u v hc) (Set.singleton_subset_iff.mpr (hT.mem_right hc)))
      (by
        have hu : Unseparated S u v := fun d hd => hT.not_crosses d (hST hd) _ hc
        rintro a (rfl | rfl) b (rfl | rfl)
        exacts [Unseparated.refl S _, hu, hu.symm, Unseparated.refl S _])
      (Set.mem_insert u _) (Set.mem_insert_of_mem _ rfl) (hT.ne u v hc)
    have heq := hR₀.eq_of_linked hR (hsub (Set.mem_insert u _))
      (hsub (Set.mem_insert_of_mem _ rfl)) hx hy (crosses_mk.mp hcr)
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    exacts [heq ▸ hsub (Set.mem_insert _ _), heq ▸ hsub (Set.mem_insert_of_mem _ rfl)]

/-- The regions of a finer system inside a region are the regions of that region cut along the
chords of the finer system in it. -/
theorem isRegion_inter (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hT : IsSystem H Q T)
    (hST : S ⊆ T) (hR : IsRegion Q S R) (hR' : IsRegion Q T R') (hsub : R' ⊆ R) :
    IsRegion R {c ∈ T | ∀ z ∈ c, z ∈ R} R' := by
  refine ⟨⟨hsub, fun a ha b hb c hc => hR'.prop.2 a ha b hb c hc.1⟩,
    fun K hK hK' => hR'.le_of_ge ⟨hK.1.trans hR.subset, fun a ha b hb c hc hcr => ?_⟩ hK'⟩
  exact hK.2 a ha b hb c ⟨hc, (hR.mem_of_crosses hQ hS hT hST hc (hK.1 ha) (hK.1 hb) hcr).2⟩ hcr

/-- Conversely, a region of a region cut along the chords of a finer system in it is a region of
the finer system. -/
theorem isRegion_of_inter (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hT : IsSystem H Q T)
    (hST : S ⊆ T) (hR : IsRegion Q S R) (hR' : IsRegion R {c ∈ T | ∀ z ∈ c, z ∈ R} R') :
    IsRegion Q T R' := by
  have hcl : ∀ a ∈ R', ∀ b ∈ R', ∀ c ∈ T, ¬Crosses c s(a, b) := fun a ha b hb c hc hcr =>
    hR'.prop.2 a ha b hb c
      ⟨hc, (hR.mem_of_crosses hQ hS hT hST hc (hR'.subset ha) (hR'.subset hb) hcr).2⟩ hcr
  obtain ⟨x, hx⟩ : R'.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    obtain ⟨z, hz⟩ := hR.nonempty hQ
    have := hR'.mem_of_forall hz (by simp [h])
    simp [h] at this
  by_cases hRx : ∀ z ∈ R, z = x
  · have hRR' : R' = R := Set.Subset.antisymm hR'.subset fun z hz => hRx z hz ▸ hx
    rcases hR.eq_univ_or_exists_three hQ hS with h | ⟨a, ha, b, hb, -, -, hab, -⟩
    · exact ⟨⟨hR'.subset.trans hR.subset, hcl⟩, fun K hK _ => hRR' ▸ h ▸ hK.1⟩
    · exact absurd ((hRx a ha).trans (hRx b hb).symm) hab
  push Not at hRx
  obtain ⟨z, hz, hzx⟩ := hRx
  obtain ⟨p, hp, hp'⟩ := hR.exists_next hQ hS (hR'.subset hx) hz hzx
  have hxp : Unseparated T x p := hp'.elim (fun h => h.unseparated hT)
    (fun h => hT.unseparated (hST h))
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ R', y ≠ x := by
    by_contra h
    push Not at h
    refine hp.2.2.1 (h p (hR'.mem_of_forall hp.2.1 fun r hr c hc => ?_)).symm
    rw [h r hr]
    exact hxp c hc.1
  obtain ⟨R₁, hR₁, hsub₁⟩ := exists_isRegion_superset_of_ne hQ hT
    (hR'.subset.trans hR.subset) hcl hx hy hyx.symm
  obtain ⟨R₂, hR₂, hsub₂⟩ := hR₁.exists_superset hQ hS hST
  suffices h : ∃ R₃, IsRegion Q T R₃ ∧ R' ⊆ R₃ ∧ R₃ ⊆ R by
    obtain ⟨R₃, hR₃, h₁, h₂⟩ := h
    exact (hR'.eq_of_subset ⟨h₂, fun a ha b hb c hc => hR₃.prop.2 a ha b hb c hc.1⟩ h₁) ▸ hR₃
  by_cases h3 : ∃ w ∈ R', w ≠ x ∧ w ≠ y
  · obtain ⟨w, hw, hwx, hwy⟩ := h3
    exact ⟨R₁, hR₁, hsub₁, hR.eq_of_three hR₂ hyx.symm hwy.symm hwx.symm (hR'.subset hx)
      (hR'.subset hy) (hR'.subset hw) (hsub₂ (hsub₁ hx)) (hsub₂ (hsub₁ hy))
      (hsub₂ (hsub₁ hw)) ▸ hsub₂⟩
  push Not at h3
  have hall : ∀ w ∈ R', w = x ∨ w = y := fun w hw =>
    (eq_or_ne w x).imp_right fun h => h3 w hw h
  by_cases hR2 : ∀ w ∈ R, w = x ∨ w = y
  · refine ⟨R₁, hR₁, hsub₁, ?_⟩
    have heq := hR.eq_of_subset hR₂.prop fun w hw =>
      (hR2 w hw).elim (fun e => e ▸ hsub₂ (hsub₁ hx)) fun e => e ▸ hsub₂ (hsub₁ hy)
    exact heq.symm ▸ hsub₂
  push Not at hR2
  obtain ⟨w, hw, hwx, hwy⟩ := hR2
  have key : ∀ a ∈ R', ∀ b ∈ R', Between a w b → (∀ v ∈ R', v = a ∨ v = b) →
      ∃ R₃, IsRegion Q T R₃ ∧ R' ⊆ R₃ ∧ R₃ ⊆ R := by
    intro a ha b hb hab hv
    obtain ⟨R₃, hR₃, ha₃, hb₃, v, hv₃, hvab⟩ := exists_isRegion_between hQ hT
      (hR.subset (hR'.subset ha)) (hR.subset (hR'.subset hb))
      (fun c hc => hcl a ha b hb c hc) (hR.subset hw) hab
    obtain ⟨R₄, hR₄, hsub₄⟩ := hR₃.exists_superset hQ hS hST
    refine ⟨R₃, hR₃, fun u hu => (hv u hu).elim (fun e => e ▸ ha₃) fun e => e ▸ hb₃, ?_⟩
    suffices heq : R = R₄ by rw [heq]; exact hsub₄
    by_cases habS : s(a, b) ∈ S
    · refine hR.eq_of_side hR₄ hab.ne_outer (hR'.subset ha) (hR'.subset hb) (hsub₄ ha₃)
        (hsub₄ hb₃) ?_ ?_ <;> intro u hu habu
      · exact hR.unseparated hw hu _ habS (crosses_mk.mpr (Or.inl ⟨hab, habu.rotate⟩))
      · exact hR₄.unseparated (hsub₄ hv₃) hu _ habS
          (crosses_mk.mpr (Or.inl ⟨hvab, habu.rotate⟩))
    · exact hR.eq_of_pair hR₄ hab.ne_outer (hR'.subset ha) (hR'.subset hb) (hsub₄ ha₃) (hsub₄ hb₃)
        habS
  rcases between_total hwx.symm hwy hyx.symm with h | h
  exacts [key x hx y hy h hall, key y hy x hx h fun v hv => (hall v hv).symm]

/-- The stabiliser of a finer region inside a region preserves the region. -/
theorem regionGroup_regionGroup (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hT : IsSystem H Q T)
    (hR : IsRegion Q S R) (hR' : IsRegion Q T R') (hsub : R' ⊆ R) :
    regionGroup (regionGroup H R) R' = regionGroup H R' := by
  refine le_antisymm (fun g hg => ⟨hg.1.1, hg.2⟩) fun g hg => ⟨?_, hg.2⟩
  refine mem_regionGroup_of_image_eq hg.1 ((hR'.eq_of_superset hQ hT
    (hR.smul hQ.toIsActing hS hg.1) hR ?_ hsub))
  exact fun x hx => ⟨g⁻¹ • x, hsub ((hg.2 _).mp (by rwa [smul_inv_smul])), smul_inv_smul g x⟩

/-- A chord in a region has points of the region on both sides. -/
theorem exists_between (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hR : IsRegion Q S R)
    {a b w : P} (hab : s(a, b) ∉ S) (ha : a ∈ R) (hb : b ∈ R) (hw : w ∈ Q)
    (h : Between a w b) : ∃ z ∈ R, Between a z b := by
  obtain ⟨R', hR', ha', hb', z, hz, hzab⟩ :=
    exists_isRegion_between hQ hS (hR.subset ha) (hR.subset hb) (hR.unseparated ha hb) hw h
  exact ⟨z, hR'.eq_of_pair hR h.ne_outer ha' hb' ha hb hab ▸ hz, hzab⟩

/-- Cutting a region along one orbit of chords, every new region inside it contains a translate of
the cutting chord by an element of the group of the region. -/
theorem exists_smul_mem (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hT : IsSystem H Q T)
    {a b : P} (horb : ∀ c ∈ T, c ∉ S → ∃ g ∈ H, translate g s(a, b) = c)
    (habT : s(a, b) ∈ T) (hab : s(a, b) ∉ S) (hess : IsEssential Q s(a, b))
    (hR : IsRegion Q S R) (ha : a ∈ R) (hb : b ∈ R) (hR' : IsRegion Q T R') (hsub : R' ⊆ R) :
    ∃ g ∈ regionGroup H R, g • a ∈ R' ∧ g • b ∈ R' := by
  have hne : R' ≠ R := by
    rintro rfl
    obtain ⟨z₁, hz₁, hz₁'⟩ := hess a b rfl
    obtain ⟨z₂, hz₂, hz₂'⟩ := hess b a Sym2.eq_swap
    obtain ⟨w₁, hw₁, hw₁'⟩ := hR.exists_between hQ hS hab ha hb hz₁ hz₁'
    obtain ⟨w₂, hw₂, hw₂'⟩ :=
      hR.exists_between hQ hS (fun h => hab (Sym2.eq_swap ▸ h)) hb ha hz₂ hz₂'
    exact hR'.unseparated hw₁ hw₂ _ habT (crosses_mk.mpr (Or.inl ⟨hw₁', hw₂'⟩))
  obtain ⟨u, v, huv, hnew, hu, hv, -⟩ : ∃ u v, s(u, v) ∈ T ∧ s(u, v) ∉ S ∧ u ∈ R' ∧ v ∈ R' ∧
      ∀ z ∈ R', ¬Between u v z := by
    rcases hR'.eq_univ_or_exists_three hQ hT with h | ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz⟩
    · exact absurd (hsub.antisymm (h ▸ hR.subset)) hne
    · exact hR.exists_side hQ hT hR' hsub hne hxy hyz hxz hx hy hz
  obtain ⟨g, hg, hgab⟩ := horb _ huv hnew
  rw [translate_mk] at hgab
  have hmem : g • a ∈ R' ∧ g • b ∈ R' := by
    rcases Sym2.eq_iff.mp hgab with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    exacts [⟨e₁ ▸ hu, e₂ ▸ hv⟩, ⟨e₁ ▸ hv, e₂ ▸ hu⟩]
  exact ⟨g, hR.mem_regionGroup_of_notMem hQ.toIsActing hS hg (hT.ne a b habT) hab ha hb
    (hsub hmem.1) (hsub hmem.2), hmem⟩

end IsRegion

end StableMappingClass.Chord
