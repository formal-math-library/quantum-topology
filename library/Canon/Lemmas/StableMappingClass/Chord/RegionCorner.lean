/-
The corners of a region and the arcs with ends at given gaps.
-/
import Canon.Lemmas.StableMappingClass.Chord.ArcModel

/-!
# Corners of a region

A region `R` of a system of arcs passes through a point `p` at a single gap; `IsOver R c p` says
that `c` is this gap.  The arcs outside the system between two gaps of `R` are the translates of
chords in `R` between points over them, unique up to the group of `R`.

## Main definitions

* `StableMappingClass.Chord.IsOver`: a point of a region lies over a gap.
* `StableMappingClass.Chord.IsJoinedBySide`: two gaps follow each other round their region.
-/

namespace StableMappingClass.Chord

open Connectivity

universe u v

variable {π : Type v} {P : Type u} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {hS : IsSurface H Q}

/-- The point `p` of the region `R` lies over the gap `c`. -/
def IsOver (ρ : Finset (arcData hS).Arc) (R : Set P) (c : (arcData hS).Gap) (p : P) : Prop :=
  ∃ g ∈ H, g • base c.1 = p ∧ (g • ·) '' gapSet ρ c = R

/-- A point over the first gap and a point over the second one follow each other round the
region of the first. -/
def IsJoinedBySide (ρ : Finset (arcData hS).Arc) (c₀ c₁ : (arcData hS).Gap) : Prop :=
  ∃ x y, IsOver ρ (gapSet ρ c₀) c₀ x ∧ IsOver ρ (gapSet ρ c₀) c₁ y ∧
    IsNext (gapSet ρ c₀) x y

variable {ρ : Finset (arcData hS).Arc} {R : Set P} {c c₀ c₁ : (arcData hS).Gap} {p q x y : P}

/-- A point over a gap lies in the region. -/
theorem IsOver.mem (h : IsOver ρ R c p) : p ∈ R := by
  obtain ⟨g, -, rfl, rfl⟩ := h
  exact ⟨_, self_mem_gapRegion (base_mem _), rfl⟩

/-- The chosen point of a gap lies over it. -/
theorem isOver_base (ρ : Finset (arcData hS).Arc) (c : (arcData hS).Gap) :
    IsOver ρ (gapSet ρ c) c (base c.1) :=
  ⟨1, H.one_mem, one_smul _ _, by simp⟩

omit [LinearOrder P] in
/-- Elements of the group of a set map it onto itself. -/
theorem image_eq_of_mem_regionGroup {g : π} (hg : g ∈ regionGroup H R) : (g • ·) '' R = R :=
  Set.Subset.antisymm (fun _ ⟨z, hz, e⟩ => e ▸ (hg.2 z).mpr hz)
    fun z hz => ⟨g⁻¹ • z, (hg.2 _).mp (by rwa [smul_inv_smul]), smul_inv_smul g z⟩

/-- Elements of the group of the region permute the points over a gap. -/
theorem IsOver.smul (h : IsOver ρ R c p) {k : π} (hk : k ∈ regionGroup H R) :
    IsOver ρ R c (k • p) := by
  obtain ⟨g, hg, rfl, hR⟩ := h
  refine ⟨k * g, H.mul_mem hk.1 hg, mul_smul k g _, ?_⟩
  rw [show (fun z : P => (k * g) • z) = (k • ·) ∘ (g • ·) from funext fun z => mul_smul k g z,
    Set.image_comp, hR, image_eq_of_mem_regionGroup hk]

/-- Two points over one gap differ by an element of the group of the region. -/
theorem IsOver.exists_smul_eq (h : IsOver ρ R c p) (h' : IsOver ρ R c q) :
    ∃ k ∈ regionGroup H R, k • p = q := by
  obtain ⟨g, hg, rfl, hR⟩ := h
  obtain ⟨g', hg', rfl, hR'⟩ := h'
  refine ⟨g' * g⁻¹, IsRegion.mem_regionGroup_of_image_eq (H.mul_mem hg' (H.inv_mem hg)) ?_,
    by simp [mul_smul]⟩
  conv_lhs => rw [← hR, Set.image_image]
  simpa [mul_smul] using hR'

/-- Over a point of a region lies one gap only. -/
theorem IsOver.eq (hρ : (arcData hS).IsSystem ρ) (hc₀ : (arcData hS).IsGap ρ c₀)
    (hc₁ : (arcData hS).IsGap ρ c₁) (h₀ : IsOver ρ R c₀ p) (h₁ : IsOver ρ R c₁ p) : c₀ = c₁ := by
  obtain ⟨g, hg, hgp, hgR⟩ := h₀
  obtain ⟨k, hk, hkp, hkR⟩ := h₁
  have ho : c₁.1 = c₀.1 :=
    eq_of_smul_base (H.mul_mem (H.inv_mem hg) hk) (by rw [mul_smul, hkp, ← hgp, inv_smul_smul])
  obtain rfl : k = g :=
    hS.eq_of_smul_eq hk hg (base_mem c₀.1) (by rw [hgp]; rw [ho] at hkp; exact hkp)
  have hT : gapSet ρ c₁ = gapSet ρ c₀ := by
    have := congrArg (Set.image (k⁻¹ • ·)) (hkR.trans hgR.symm)
    simpa [Set.image_image] using this
  have key : ∀ {A B : (arcData hS).Gap}, (arcData hS).IsGap ρ A → (arcData hS).IsGap ρ B →
      B.1 = A.1 → gapSet ρ B = gapSet ρ A → A.2 ⊆ B.2 := by
    intro A B hA hB hBA hBT e he
    by_contra hne
    obtain ⟨hchord, heo⟩ := chord_of_mem_ends hS (hA.1 he)
    obtain ⟨a, ha, b, hb, z, hz, hab, hbz, haz⟩ := exists_three_mem_gapSet e hρ hA
    have hin : ∀ w ∈ gapSet ρ A, w = base A.1 ∨ w = e.1.2 := by
      intro w hw
      have h₁ := (hw.2.1 _ hchord).1 ⟨e, he, rfl⟩
      rw [← hBT] at hw
      have h₂ := (hw.2.1 _ (by rw [hBA]; exact hchord)).2 fun hlow => hne
        ((mem_gapLow_iff (fun f hf => (chord_of_mem_ends hS (hB.1 hf)).2)
          (heo.trans hBA.symm)).1 hlow)
      rw [hBA] at h₂
      have := e.ne
      rw [heo] at this
      grind [Between]
    rcases hin a ha with rfl | rfl <;> rcases hin b hb with rfl | rfl <;>
      rcases hin z hz with rfl | rfl <;> simp at hab hbz haz
  exact Prod.ext ho.symm ((key hc₀ hc₁ ho hT).antisymm (key hc₁ hc₀ ho.symm hT.symm))

/-- Distinct points over different gaps. -/
theorem IsOver.ne (hρ : (arcData hS).IsSystem ρ) (hc₀ : (arcData hS).IsGap ρ c₀)
    (hc₁ : (arcData hS).IsGap ρ c₁) (hne : c₀ ≠ c₁) (h₀ : IsOver ρ R c₀ p)
    (h₁ : IsOver ρ R c₁ q) : p ≠ q :=
  fun e => hne (h₀.eq hρ hc₀ hc₁ (e ▸ h₁))

open Classical in
/-- The gap of a new end whose chord has a translate in the region from a point over `c` is
`c`. -/
theorem gapOf_eq_of_isOver (hρ : (arcData hS).IsSystem ρ) (hR : IsRegion Q (chordsOf ρ) R)
    (hc : (arcData hS).IsGap ρ c) {d : (arcData hS).Dart} (hd : (arcData hS).arc d ∉ ρ)
    (hs : (arcData hS).IsSystem (insert ((arcData hS).arc d) ρ)) {g : π} (hg : g ∈ H)
    (hy : g • d.1.2 ∈ R) (hx : IsOver ρ R c (g • base d.1.1)) :
    (arcData hS).gapOf ρ d = c := by
  obtain ⟨hdx, hdy⟩ := chord_mem_gapSet hs
  have hgap := (arcData hS).isGap_gapOf ρ d
  have hT := (isRegion_gapSet d hρ hgap).smul hS.toIsActing (isSystem_chordsOf hS hρ) hg
  have hne : g • base d.1.1 ≠ g • d.1.2 := fun h => d.ne ((smul_left_cancel_iff g).1 h)
  have hnot : s(g • base d.1.1, g • d.1.2) ∉ chordsOf ρ := fun h => chord_notMem hd <| by
    simpa using (isSystem_chordsOf hS hρ).translate_mem _ (H.inv_mem hg) _ h
  have himg := hT.eq_of_pair hR hne ⟨_, hdx, rfl⟩ ⟨_, hdy, rfl⟩ hx.mem hy hnot
  exact IsOver.eq hρ hgap hc ⟨g, hg, rfl, himg⟩ hx

open Classical in
/-- A new end at a gap of the region has a translate in the region from a point over its gap to a
point over the gap of the other end. -/
theorem exists_translate_in_region (hρ : (arcData hS).IsSystem ρ)
    (hR : IsRegion Q (chordsOf ρ) R) {d : (arcData hS).Dart} (hd : (arcData hS).arc d ∉ ρ)
    (hs : (arcData hS).IsSystem (insert ((arcData hS).arc d) ρ))
    (hreg : setOrbit H (gapSet ρ ((arcData hS).gapOf ρ d)) = setOrbit H R) :
    ∃ g ∈ H, IsOver ρ R ((arcData hS).gapOf ρ d) (g • base d.1.1) ∧
      IsOver ρ R ((arcData hS).gapOf ρ ((arcData hS).rev d)) (g • d.1.2) := by
  obtain ⟨g, hg, hgR⟩ := exists_smul_of_setOrbit_eq hreg
  obtain ⟨hdx, hdy⟩ := chord_mem_gapSet hs
  refine ⟨g, hg, ⟨g, hg, rfl, hgR⟩, ?_⟩
  obtain ⟨k, hk, hkx, hky⟩ := revDart_spec hS.toIsActing d
  have hd' : (arcData hS).arc ((arcData hS).rev d) ∉ ρ := by rwa [(arcData hS).arc_rev]
  have hs' : (arcData hS).IsSystem (insert ((arcData hS).arc ((arcData hS).rev d)) ρ) := by
    rwa [(arcData hS).arc_rev]
  obtain ⟨hdx', hdy'⟩ := chord_mem_gapSet hs'
  refine ⟨g * k, H.mul_mem hg hk, ?_, ?_⟩
  · rw [mul_smul]; exact congrArg (g • ·) hkx
  have hT := (isRegion_gapSet d hρ ((arcData hS).isGap_gapOf ρ ((arcData hS).rev d))).smul
    hS.toIsActing (isSystem_chordsOf hS hρ) (H.mul_mem hg hk)
  have e₁ : g • d.1.2 = (g * k) • base ((arcData hS).rev d).1.1 := by
    rw [mul_smul]; exact congrArg (g • ·) hkx.symm
  have e₂ : g • base d.1.1 = (g * k) • ((arcData hS).rev d).1.2 := by
    rw [mul_smul]; exact congrArg (g • ·) hky.symm
  refine hT.eq_of_pair hR (x := g • base d.1.1) (y := g • d.1.2) ?_ ⟨_, hdy', e₂.symm⟩
    ⟨_, hdx', e₁.symm⟩ ?_ ?_ ?_
  · exact fun h => d.ne ((smul_left_cancel_iff g).1 h)
  · rw [← hgR]; exact ⟨_, hdx, rfl⟩
  · rw [← hgR]; exact ⟨_, hdy, rfl⟩
  · exact fun h => chord_notMem hd <| by
      simpa using (isSystem_chordsOf hS hρ).translate_mem _ (H.inv_mem hg) _ h

open Classical in
/-- Every arc between two gaps of the region has a chord in it between points over them. -/
theorem exists_chord_of_joins (hρ : (arcData hS).IsSystem ρ) (hR : IsRegion Q (chordsOf ρ) R)
    (hreg : setOrbit H (gapSet ρ c₀) = setOrbit H R) {v : (arcData hS).Arc} (hv : v ∉ ρ)
    (hs : (arcData hS).IsSystem (insert v ρ))
    (hj : ∃ d, (arcData hS).arc d = v ∧ (arcData hS).gapOf ρ d = c₀ ∧
      (arcData hS).gapOf ρ ((arcData hS).rev d) = c₁) :
    ∃ x y, IsOver ρ R c₀ x ∧ IsOver ρ R c₁ y ∧ s(x, y) ∈ v.1 := by
  obtain ⟨d, rfl, rfl, rfl⟩ := hj
  obtain ⟨g, hg, hx, hy⟩ := exists_translate_in_region hρ hR hv hs hreg
  exact ⟨_, _, hx, hy, g, hg, rfl⟩

/-- A chord of an arc is an arc chord. -/
theorem isArcChord_of_mem_arc {v : (arcData hS).Arc} {e : Sym2 P} (he : e ∈ v.1) :
    IsArcChord H Q e := by
  obtain ⟨d, hd⟩ := v.2
  rw [← hd] at he
  obtain ⟨g, hg, rfl⟩ := he
  exact d.2.translate hS.toIsActing hg

/-- Two chords of one arc are translates. -/
theorem exists_translate_of_mem_arc {v : (arcData hS).Arc} {e f : Sym2 P} (he : e ∈ v.1)
    (hf : f ∈ v.1) : ∃ g ∈ H, translate g e = f := by
  obtain ⟨d, hd⟩ := v.2
  rw [← hd] at he hf
  obtain ⟨g, hg, rfl⟩ := he
  obtain ⟨k, hk, rfl⟩ := hf
  exact ⟨k * g⁻¹, H.mul_mem hk (H.inv_mem hg), by rw [translate_mul, translate_inv_translate]⟩

/-- An arc is determined by any of its chords. -/
theorem arc_eq_of_mem {v w : (arcData hS).Arc} {e : Sym2 P} (hv : e ∈ v.1) (hw : e ∈ w.1) :
    v = w := by
  obtain ⟨d, hd⟩ := v.2
  obtain ⟨d', hd'⟩ := w.2
  rw [← hd] at hv
  rw [← hd'] at hw
  obtain ⟨g, hg, rfl⟩ := hv
  obtain ⟨k, hk, hkg⟩ := hw
  refine Subtype.ext (hd.symm.trans ((dartOrbit_eq (g := g⁻¹ * k) ?_ ?_).trans hd'))
  · exact H.mul_mem (H.inv_mem hg) hk
  · rw [translate_mul, hkg, translate_inv_translate]

open Classical in
/-- A chord in the region that is an arc chord outside the system gives an arc there. -/
theorem exists_arc_of_chord (hρ : (arcData hS).IsSystem ρ) (hR : IsRegion Q (chordsOf ρ) R)
    (hc₀ : (arcData hS).IsGap ρ c₀) (hc₁ : (arcData hS).IsGap ρ c₁) (hx : IsOver ρ R c₀ x)
    (hy : IsOver ρ R c₁ y) (harc : IsArcChord H Q s(x, y)) (hnot : s(x, y) ∉ chordsOf ρ) :
    ∃ v : (arcData hS).Arc, s(x, y) ∈ v.1 ∧ v ∉ ρ ∧ (arcData hS).IsSystem (insert v ρ) ∧
      ∃ d, (arcData hS).arc d = v ∧ (arcData hS).gapOf ρ d = c₀ ∧
        (arcData hS).gapOf ρ ((arcData hS).rev d) = c₁ := by
  obtain ⟨d, g, hg, hgx, hgy⟩ := exists_dart hS.toIsActing harc
  have hmem : s(x, y) ∈ ((arcData hS).arc d).1 :=
    ⟨g, hg, by simp only [dartChord, translate_mk, hgx, hgy]⟩
  have hvn : (arcData hS).arc d ∉ ρ := fun h => hnot ⟨_, h, hmem⟩
  have hsys := isSystem_chordsOf hS hρ
  have hins : (arcData hS).IsSystem (insert ((arcData hS).arc d) ρ) := by
    have key : ∀ b ∈ ρ, ∀ e ∈ ((arcData hS).arc d).1, ∀ f ∈ b.1, ¬Crosses e f := by
      intro b hb e he f hf hcr
      obtain ⟨k, hk, rfl⟩ := exists_translate_of_mem_arc hmem he
      have hfb : f ∈ chordsOf ρ := ⟨b, hb, hf⟩
      have hf' := hsys.translate_mem _ (H.inv_mem hk) _ hfb
      refine hR.unseparated hx.mem hy.mem _ hf' ?_
      revert hcr
      induction f using Sym2.ind with
      | h u v =>
        intro hcr
        rw [crosses_comm, translate_mk, crosses_mk] at hcr
        rw [translate_mk, crosses_mk]
        have hu := hsys.mem u v hfb
        have hv := hsys.mem_right hfb
        rw [← hS.linked_smul_iff hk (hS.smul_mem _ (H.inv_mem hk) _ hu)
          (hS.smul_mem _ (H.inv_mem hk) _ hv) (hR.subset hx.mem) (hR.subset hy.mem)]
        simpa using hcr
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
    · exact absurd rfl hab
    · exact key b hb
    · exact (arcData hS).compat_symm _ _ (key a ha)
    · exact hρ a ha b hb hab
  have e₁ : (arcData hS).gapOf ρ d = c₀ :=
    gapOf_eq_of_isOver hρ hR hc₀ hvn hins hg (hgy.symm ▸ hy.mem) (hgx.symm ▸ hx)
  obtain ⟨k, hk, hkx, hky⟩ := revDart_spec hS.toIsActing d
  refine ⟨_, hmem, hvn, hins, d, rfl, e₁, gapOf_eq_of_isOver hρ hR hc₁
    (fun h => hvn ((arcData hS).arc_rev d ▸ h))
    (((arcData hS).arc_rev d).symm ▸ hins) (H.mul_mem hg hk) ?_ ?_⟩
  · rw [mul_smul, show k • ((arcData hS).rev d).1.2 = base d.1.1 from hky, hgx]
    exact hx.mem
  · rw [mul_smul, show k • base ((arcData hS).rev d).1.1 = d.1.2 from hkx, hgy]
    exact hy

/-- Arcs with chords in the region are disjoint exactly when no translates by the group of the
region of these chords link. -/
theorem compat_iff_of_mem (hρ : (arcData hS).IsSystem ρ) (hR : IsRegion Q (chordsOf ρ) R)
    {v w : (arcData hS).Arc} {a b a' b' : P} (ha : a ∈ R) (hb : b ∈ R) (ha' : a' ∈ R)
    (hb' : b' ∈ R) (hv : s(a, b) ∈ v.1) (hw : s(a', b') ∈ w.1) :
    (arcData hS).Compat v w ↔
      ∀ k ∈ regionGroup H R, ¬Linked a b (k • a') (k • b') := by
  constructor
  · intro h k hk hl
    refine h _ hv s(k • a', k • b') ?_ (crosses_mk.2 hl)
    obtain ⟨d, hd⟩ := w.2
    rw [← hd] at hw ⊢
    obtain ⟨g, hg, hge⟩ := hw
    exact ⟨k * g, H.mul_mem hk.1 hg, by rw [translate_mul, hge, translate_mk]⟩
  · intro h e he f hf hcr
    obtain ⟨g, hg, rfl⟩ := exists_translate_of_mem_arc hv he
    obtain ⟨g', hg', rfl⟩ := exists_translate_of_mem_arc hw hf
    rw [translate_mk, translate_mk, crosses_mk] at hcr
    have hk := H.mul_mem (H.inv_mem hg) hg'
    have hl : Linked a b ((g⁻¹ * g') • a') ((g⁻¹ * g') • b') := by
      rw [← hS.linked_smul_iff hg (hR.subset ha) (hR.subset hb)
        (hS.smul_mem _ hk _ (hR.subset ha')) (hS.smul_mem _ hk _ (hR.subset hb'))]
      simpa [mul_smul] using hcr
    refine h _ (IsRegion.mem_regionGroup_of_image_eq hk ?_) hl
    exact ((hR.eq_of_linked (hR.smul hS.toIsActing (isSystem_chordsOf hS hρ) hk) ha hb
      ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩ hl)).symm

end StableMappingClass.Chord
