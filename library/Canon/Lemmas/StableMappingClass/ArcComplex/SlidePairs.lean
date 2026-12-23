/-
Sliding between two gaps that follow each other round a region of a chord surface.
-/
import Canon.Lemmas.StableMappingClass.ArcComplex.SlideTriangle
import Canon.Lemmas.StableMappingClass.Connectivity.Slide

/-!
# Slides between neighbouring gaps

When the points over `c₀` in a region are followed by points over `c₁`, sliding the ends at `c₁`
back to `c₀` carries the arcs from `c₀` to `c₁` onto the loops at `c₀` that do not separate, and
two arcs are disjoint exactly when their loops are and form no sequential pair.  So the arc model
has a slide from `c₀` to `c₁`.

## Main results

* `StableMappingClass.Chord.SideSetting.exists_isSlide`: the slide.
-/

namespace StableMappingClass.Chord

open Connectivity

universe u v

variable {π : Type v} {P : Type u} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {hS : IsSurface H Q}
variable {gen : Set P → ℕ} {hgen : IsRegionGenus H Q gen}
  {hbound : ∃ B, ∀ ρ, (arcData hS).IsSystem ρ → ρ.card ≤ B}
variable {ρ : Finset (arcData hS).Arc} {R : Set P} {c₀ c₁ : (arcData hS).Gap}
  {v v' w w' : (arcData hS).Arc} {a a' b b' x x' y : P}

/-- The order of two ends with translates at one point. -/
theorem lt_iff_of_translates {d e : (arcData hS).Dart}
    (hd : ∃ g ∈ H, g • base d.1.1 = a ∧ g • d.1.2 = x)
    (he : ∃ g ∈ H, g • base e.1.1 = a' ∧ g • e.1.2 = y) {k : π} (hk : k ∈ H) (h : k • a' = a) :
    (d < e ↔ Between a x (k • y)) ∧ (e < d ↔ Between a (k • y) x) := by
  obtain ⟨g, hg, rfl, rfl⟩ := hd
  obtain ⟨g', hg', rfl, rfl⟩ := he
  rw [smul_smul] at h
  constructor
  · rw [(dart_lt_of_translate hg (H.mul_mem hk hg') h.symm).2, mul_smul]
  · rw [(dart_lt_of_translate (H.mul_mem hk hg') hg h).2, h, mul_smul]

namespace SideSetting

variable (hT : SideSetting ρ R c₀ c₁)

include hT

open Classical in
/-- The region of the setting is that of the first gap. -/
theorem setOrbit_eq_setOrbit : setOrbit H (gapSet ρ c₀) = setOrbit H R := by
  obtain ⟨x, -, ⟨g, hg, -, hR⟩, -, -⟩ := hT.exists_joined
  exact setOrbit_eq hg hR

open Classical in
/-- Every arc between the gaps slides to a loop. -/
theorem exists_slidePair (hv : (arcModel hS hgen hbound).IsArcBetween ρ c₀ c₁ v) :
    ∃ w : (arcData hS).Arc, IsSlidePair ρ R c₀ c₁ v w ∧
      (arcModel hS hgen hbound).IsArcBetween ρ c₀ c₀ w := by
  obtain ⟨hvn, hvs, d, hd, hd₀, hd₁⟩ := hv
  obtain ⟨x, b, hx, hb, hvb⟩ := exists_chord_of_joins hT.isSystem hT.isRegion
    hT.setOrbit_eq_setOrbit hvn hvs ⟨d, hd, Finset.mem_singleton.1 hd₀, Finset.mem_singleton.1 hd₁⟩
  obtain ⟨a, ha, hab⟩ := hT.exists_pred hb
  obtain ⟨-, harc, hnot, -⟩ := hT.slid_chord hvn hx hb hvb ha hab
  obtain ⟨w, hw, hwn, hws, e, he, he₀, he₁⟩ := exists_arc_of_chord hT.isSystem hT.isRegion
    hT.isGap₀ hT.isGap₀ hx ha harc hnot
  exact ⟨w, ⟨x, a, b, hx, ha, hb, hab, hvb, hw⟩, hwn, hws, e, he, Finset.mem_singleton.2 he₀,
    Finset.mem_singleton.2 he₁⟩

open Classical in
/-- The ends of a slid loop: the lower one leaves the slid end. -/
theorem slid_ends (hv : v ∉ ρ) (hx : IsOver ρ R c₀ x) (hb : IsOver ρ R c₁ b)
    (hvb : s(x, b) ∈ v.1) (ha : IsOver ρ R c₀ a) (hab : IsNext R a b) (hwa : s(x, a) ∈ w.1) :
    (∃ g ∈ H, g • base ((arcModel hS hgen hbound).lowEnd w).1.1 = a ∧
        g • ((arcModel hS hgen hbound).lowEnd w).1.2 = x) ∧
      ∃ g ∈ H, g • base ((arcModel hS hgen hbound).highEnd w).1.1 = x ∧
        g • ((arcModel hS hgen hbound).highEnd w).1.2 = a := by
  obtain ⟨-, -, -, hlow⟩ := hT.slid_chord hv hx hb hvb ha hab
  obtain ⟨k, hk, hka⟩ := ha.exists_smul_eq hx
  obtain ⟨d, hdw, hdlt, h₁, h₂⟩ := lowEnd_eq hwa ⟨k, hk.1, hka, hlow k hk hka⟩
  have heq := ArcModel.eq_lowEnd (M := arcModel hS hgen hbound) (d := d) hdw hdlt
  subst heq
  exact ⟨h₁, h₂⟩

open Classical in
/-- An arc slides to one loop. -/
theorem slidePair_right_unique (hv : v ∉ ρ) (h : IsSlidePair ρ R c₀ c₁ v w)
    (h' : IsSlidePair ρ R c₀ c₁ v w') : w = w' := by
  obtain ⟨x, a, b, hx, -, hb, hab, hvb, hwa⟩ := h
  obtain ⟨x', a', b', hx', -, hb', hab', hvb', hwa'⟩ := h'
  obtain ⟨k, hk, rfl, rfl⟩ := hT.exists_smul_of_mem hx hb hx' hb' hv hvb hvb'
  obtain rfl := (hT.isNext_smul hk hab).left_unique hab'
  refine arc_eq_of_mem (e := s(k • x, k • a)) ?_ hwa'
  obtain ⟨d, hd⟩ := w.2
  rw [← hd] at hwa ⊢
  obtain ⟨g, hg, hge⟩ := hwa
  exact ⟨k * g, H.mul_mem hk.1 hg, by rw [translate_mul, hge, translate_mk]⟩

open Classical in
/-- A loop is slid from one arc. -/
theorem slidePair_left_unique (hv : v ∉ ρ) (hv' : v' ∉ ρ) (h : IsSlidePair ρ R c₀ c₁ v w)
    (h' : IsSlidePair ρ R c₀ c₁ v' w) : v = v' := by
  obtain ⟨x, a, b, hx, ha, hb, hab, hvb, hwa⟩ := h
  obtain ⟨x', a', b', hx', ha', hb', hab', hvb', hwa'⟩ := h'
  obtain ⟨hxa, -, hnot, -⟩ := hT.slid_chord hv hx hb hvb ha hab
  obtain ⟨-, -, -, hlow⟩ := hT.slid_chord hv hx hb hvb ha hab
  obtain ⟨-, -, -, hlow'⟩ := hT.slid_chord hv' hx' hb' hvb' ha' hab'
  obtain ⟨j, hj, hja⟩ := ha.exists_smul_eq hx
  obtain ⟨j', hj', hja'⟩ := ha'.exists_smul_eq hx'
  obtain ⟨d, hd, hdlt, ⟨g, hg, hga, hgx⟩, -⟩ := lowEnd_eq hwa ⟨j, hj.1, hja, hlow j hj hja⟩
  obtain ⟨e, he, helt, ⟨g', hg', hga', hgx'⟩, -⟩ :=
    lowEnd_eq hwa' ⟨j', hj'.1, hja', hlow' j' hj' hja'⟩
  obtain rfl : e = d := by
    refine ((arcData hS).eq_or_eq_rev d e (hd.trans he.symm)).resolve_right fun h => ?_
    rw [h, (arcData hS).rev_rev] at helt
    exact lt_asymm hdlt helt
  have e₁ : (g' * g⁻¹) • a = a' := by rw [← hga, ← hga', mul_smul, inv_smul_smul]
  have e₂ : (g' * g⁻¹) • x = x' := by rw [← hgx, ← hgx', mul_smul, inv_smul_smul]
  have hk : g' * g⁻¹ ∈ regionGroup H R :=
    IsRegion.mem_regionGroup_of_notMem hS.toIsActing (isSystem_chordsOf hS hT.isSystem)
      hT.isRegion (H.mul_mem hg' (H.inv_mem hg)) hxa hnot hx.mem ha.mem (e₂ ▸ hx'.mem)
      (e₁ ▸ ha'.mem)
  have hnext := hT.isNext_smul hk hab
  rw [e₁] at hnext
  have e₃ : (g' * g⁻¹) • b = b' := hnext.right_unique hab'
  refine arc_eq_of_mem (e := s(x', b')) ?_ hvb'
  obtain ⟨d, hd⟩ := v.2
  rw [← hd] at hvb ⊢
  obtain ⟨j, hj, hje⟩ := hvb
  exact ⟨g' * g⁻¹ * j, H.mul_mem hk.1 hj, by rw [translate_mul, hje, translate_mk, e₂, e₃]⟩

open Classical in
/-- Two arcs are disjoint exactly when their loops are and form no sequential pair. -/
theorem compat_iff_slide (hv : v ∉ ρ) (hv' : v' ∉ ρ) (h : IsSlidePair ρ R c₀ c₁ v w)
    (h' : IsSlidePair ρ R c₀ c₁ v' w') :
    (arcModel hS hgen hbound).Compat v v' ↔
      (arcModel hS hgen hbound).Compat w w' ∧ ¬(arcModel hS hgen hbound).InSeq w w' := by
  obtain ⟨x, a, b, hx, ha, hb, hab, hvb, hwa⟩ := h
  obtain ⟨x', a', b', hx', ha', hb', hab', hvb', hwa'⟩ := h'
  obtain ⟨hlo, hhi⟩ := hT.slid_ends (hgen := hgen) (hbound := hbound) hv hx hb hvb ha hab hwa
  obtain ⟨hlo', hhi'⟩ :=
    hT.slid_ends (hgen := hgen) (hbound := hbound) hv' hx' hb' hvb' ha' hab' hwa'
  have hS' := hT.isSystem
  have key : ∀ k ∈ regionGroup H R, (Linked x b (k • x') (k • b') ↔
      Linked x a (k • x') (k • a') ∨ (k • a' = x ∧ Between x a (k • x')) ∨
        (a = k • x' ∧ Between (k • x') (k • a') x)) := fun k hk =>
    linked_slide_iff hab (hT.isNext_smul hk hab') hx.mem (hx'.smul hk).mem (hT.ne hx hb)
      (hT.ne hx (hb'.smul hk)) (hT.ne (hx'.smul hk) hb) (hT.ne (hx'.smul hk) (hb'.smul hk))
      (hT.ne ha (hb'.smul hk)) (hT.ne (ha'.smul hk) hb)
  refine (compat_iff_of_mem hS' hT.isRegion hx.mem hb.mem hx'.mem hb'.mem hvb hvb').trans ?_
  refine Iff.trans ?_ (and_congr (compat_iff_of_mem hS' hT.isRegion hx.mem ha.mem hx'.mem ha'.mem
    hwa hwa').symm (not_congr ArcModel.inSeq_iff).symm)
  constructor
  · refine fun hall => ⟨fun k hk hl => hall k hk ((key k hk).2 (Or.inl hl)), ?_⟩
    rintro (hlt | hlt)
    · obtain ⟨k, hk, hkx⟩ := hx'.exists_smul_eq ha
      refine hall k hk ((key k hk).2 (Or.inr (Or.inr ⟨hkx.symm, ?_⟩)))
      rw [hkx]
      exact (lt_iff_of_translates (hS := hS) hlo hhi' hk.1 hkx).2.1 hlt
    · obtain ⟨k, hk, hka⟩ := ha'.exists_smul_eq hx
      exact hall k hk ((key k hk).2 (Or.inr (Or.inl
        ⟨hka, (lt_iff_of_translates (hS := hS) hhi hlo' hk.1 hka).1.1 hlt⟩)))
  · rintro ⟨hall, hseq⟩ k hk hl
    rcases (key k hk).1 hl with h | ⟨hka, hb₁⟩ | ⟨hkx, hb₂⟩
    · exact hall k hk h
    · exact hseq (Or.inr ((lt_iff_of_translates (hS := hS) hhi hlo' hk.1 hka).1.2 hb₁))
    · rw [← hkx] at hb₂
      exact hseq (Or.inl ((lt_iff_of_translates (hS := hS) hlo hhi' hk.1 hkx.symm).2.2 hb₂))

open Classical in
/-- Of two disjoint arcs the one with the later loop slides without meeting the other. -/
theorem compat_slide_of_lt (hv : v ∉ ρ) (hv' : v' ∉ ρ) (h : IsSlidePair ρ R c₀ c₁ v w)
    (h' : IsSlidePair ρ R c₀ c₁ v' w') (hc : (arcModel hS hgen hbound).Compat v' v)
    (hlt : (arcModel hS hgen hbound).lowEnd w' < (arcModel hS hgen hbound).lowEnd w) :
    (arcModel hS hgen hbound).Compat w v' := by
  obtain ⟨x, a, b, hx, ha, hb, hab, hvb, hwa⟩ := h
  obtain ⟨x', a', b', hx', ha', hb', hab', hvb', hwa'⟩ := h'
  have hlo := (hT.slid_ends (hgen := hgen) (hbound := hbound) hv hx hb hvb ha hab hwa).1
  have hlo' :=
    (hT.slid_ends (hgen := hgen) (hbound := hbound) hv' hx' hb' hvb' ha' hab' hwa').1
  refine (compat_iff_of_mem hT.isSystem hT.isRegion hx.mem ha.mem hx'.mem hb'.mem hwa hvb').2
    fun k hk hl => ?_
  rcases linked_of_linked_slid hab (hT.isNext_smul hk hab') hx.mem (hx'.smul hk).mem
      (hT.ne hx (hb'.smul hk)) (hT.ne (hx'.smul hk) hb) (hT.ne (hx'.smul hk) (hb'.smul hk))
      (hT.ne ha (hb'.smul hk)) (hT.ne (ha'.smul hk) hb) hl with hlink | ⟨hka, hbw⟩
  · exact (compat_iff_of_mem hT.isSystem hT.isRegion hx.mem hb.mem hx'.mem hb'.mem hvb hvb').1
      ((arcData hS).compat_symm _ _ hc) k hk hlink
  · exact lt_asymm hlt ((lt_iff_of_translates (hS := hS) hlo hlo' hk.1 hka).1.2 hbw)

open Classical in
/-- An arc misses its loop, and together they cut off a triangle, so both separate. -/
theorem triangle_slide (hv : v ∉ ρ) (hw : w ∉ ρ) (h : IsSlidePair ρ R c₀ c₁ v w) :
    (arcModel hS hgen hbound).Compat v w ∧ ∀ σ, (arcData hS).IsSystem σ → ρ ⊆ σ → v ∈ σ → w ∈ σ →
      (arcModel hS hgen hbound).Separates σ v ∧ (arcModel hS hgen hbound).Separates σ w ∧
        ∃ d e, (arcData hS).arc d = v ∧ (arcData hS).arc e = w ∧
          (arcModel hS hgen hbound).region σ ((arcData hS).gapOf σ d) =
            (arcModel hS hgen hbound).region σ ((arcData hS).gapOf σ e) := by
  obtain ⟨x, a, b, hx, ha, hb, hab, hvb, hwa⟩ := h
  obtain ⟨hxa, -, -, -⟩ := hT.slid_chord hv hx hb hvb ha hab
  constructor
  · refine (arcData hS).compat_symm _ _
      ((compat_iff_of_mem hT.isSystem hT.isRegion hx.mem ha.mem hx.mem hb.mem hwa hvb).2
        fun k hk hl => ?_)
    rcases linked_of_linked_slid hab (hT.isNext_smul hk hab) hx.mem (hx.smul hk).mem
      (hT.ne hx (hb.smul hk)) (hT.ne (hx.smul hk) hb) (hT.ne (hx.smul hk) (hb.smul hk))
      (hT.ne ha (hb.smul hk)) (hT.ne (ha.smul hk) hb) hl with hlink | ⟨hka, hbw⟩
    · exact not_linked_translate hvb hk.1 hlink
    · obtain rfl := hT.eq_one hk ha.mem hka
      rw [one_smul] at hbw
      exact hbw.ne_right rfl
  intro σ hσ hsub hvσ hwσ
  have hbx : s(b, x) ∈ chordsOf σ := ⟨v, hvσ, Sym2.eq_swap ▸ hvb⟩
  have hwa' : s(x, a) ∈ chordsOf σ := ⟨w, hwσ, hwa⟩
  obtain ⟨T, hTreg, hTR, haT, hbT, hxT, hall⟩ :=
    hT.exists_triangle hσ hsub ha hx hb hab hxa hwa' (Or.inl hbx)
  obtain ⟨⟨g, hg, hga, hgx⟩, -⟩ :=
    hT.slid_ends (hgen := hgen) (hbound := hbound) hv hx hb hvb ha hab hwa
  set e : (arcData hS).Dart := (arcModel hS hgen hbound).lowEnd w with hedef
  have hew : (arcData hS).arc e = w := ArcModel.arc_lowEnd (M := arcModel hS hgen hbound)
  obtain ⟨d, j, hj, hjx, hjb⟩ := exists_dart hS.toIsActing (isArcChord_of_mem_arc hvb)
  have hdv : (arcData hS).arc d = v := arc_eq_of_mem (e := s(x, b))
    ⟨j, hj, by simp only [dartChord, translate_mk, hjx, hjb]⟩ hvb
  obtain ⟨hA₁, hA₂⟩ := hT.triangle_arc hσ hsub ha hx hb hab hxa (hdv.symm ▸ hv) (hdv.symm ▸ hvσ)
    hj hjx hjb hTreg haT hbT hxT hall
  obtain ⟨hL₁, hL₂⟩ := hT.triangle_loop hσ hsub ha hx hb hab hxa (Or.inl hbx)
    (hew.symm ▸ hw) (hew.symm ▸ hwσ) hg hga hgx hTreg haT hbT hxT hall
  exact ⟨⟨d, hdv, fun he => hA₂ (he.symm.trans hA₁)⟩, ⟨e, hew, fun he => hL₂ (he.symm.trans hL₁)⟩,
    d, e, hdv, hew, hA₁.trans hL₁.symm⟩

open Classical in
/-- A loop that does not separate is slid from an arc. -/
theorem exists_slidePair_of_stays (hw : (arcModel hS hgen hbound).IsArcBetween ρ c₀ c₀ w)
    (hst : (arcModel hS hgen hbound).Stays ρ (insert w ρ)) :
    ∃ v, (arcModel hS hgen hbound).IsArcBetween ρ c₀ c₁ v ∧ IsSlidePair ρ R c₀ c₁ v w := by
  obtain ⟨hwn, hws, hj⟩ := hw
  obtain ⟨d, hdw, hlt⟩ : ∃ d : (arcData hS).Dart, (arcData hS).arc d = w ∧
      d < (arcData hS).rev d :=
    ArcModel.exists_lt_rev (M := arcModel hS hgen hbound) w
  obtain ⟨hd₀, hd₁⟩ := ArcModel.gapOf_eq_of_joins (M := arcModel hS hgen hbound) (d := d)
    (show (arcModel hS hgen hbound).Joins ρ {c₀} {c₀} ((arcData hS).arc d) by rw [hdw]; exact hj)
  subst hdw
  replace hd₀ : (arcData hS).gapOf ρ d = c₀ := hd₀
  replace hd₁ : (arcData hS).gapOf ρ ((arcData hS).rev d) = c₀ := hd₁
  obtain ⟨g, hg, ha, hx⟩ := exists_translate_in_region hT.isSystem hT.isRegion hwn hws
    (by rw [hd₀]; exact hT.setOrbit_eq_setOrbit)
  rw [hd₀] at ha
  rw [hd₁] at hx
  set a := g • base d.1.1 with hadef
  set x := g • d.1.2 with hxdef
  have hxa : x ≠ a := fun h => d.ne ((smul_left_cancel_iff g).1 h).symm
  obtain ⟨b, hb, hab⟩ := hT.exists_succ ha
  have hxb := hT.ne hx hb
  have hwa : s(x, a) ∈ ((arcData hS).arc d).1 :=
    ⟨g, hg, by simp only [dartChord, translate_mk]; exact Sym2.eq_swap⟩
  have hbt := hab.between_of_mem hx.mem hxa hxb
  have hsys := isSystem_chordsOf hS hT.isSystem
  -- otherwise the loop would cut off a triangle
  obtain ⟨z, hz, hzb⟩ : ∃ z ∈ R, Between b z x := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hnext : IsNext R b x := ⟨hb.mem, hx.mem, hxb.symm, hcon⟩
    obtain ⟨p, hp, hside⟩ := hT.isRegion.exists_next hS hsys hb.mem ha.mem (hT.ne ha hb)
    obtain rfl := hnext.right_unique hp
    have hbx : s(b, x) ∈ chordsOf (insert ((arcData hS).arc d) ρ) ∨ IsNext Q b x :=
      hside.symm.imp_left fun k => chordsOf_mono (Finset.subset_insert _ _) k
    have hwa' : s(x, a) ∈ chordsOf (insert ((arcData hS).arc d) ρ) :=
      ⟨_, Finset.mem_insert_self _ _, hwa⟩
    obtain ⟨T, hTreg, hTR, haT, hbT, hxT, hall⟩ := hT.exists_triangle hws
      (Finset.subset_insert _ _) ha hx hb hab hxa hwa' hbx
    obtain ⟨hL₁, hL₂⟩ := hT.triangle_loop hws (Finset.subset_insert _ _) ha hx hb hab hxa hbx hwn
      (Finset.mem_insert_self _ _) hg rfl rfl hTreg haT hbT hxT hall
    exact hL₂ ((((arcModel hS hgen hbound).stays_insert_iff hwn hws).1 hst).symm.trans hL₁)
  -- the order of the two ends of the loop
  have hlo : ∃ g ∈ H, g • base d.1.1 = a ∧ g • d.1.2 = x := ⟨g, hg, rfl, rfl⟩
  have hhi : ∃ g ∈ H, g • base ((arcData hS).rev d).1.1 = x ∧
      g • ((arcData hS).rev d).1.2 = a := by
    obtain ⟨j, hj, hjx, hjy⟩ := revDart_spec hS.toIsActing d
    exact ⟨g * j, H.mul_mem hg hj, by rw [mul_smul]; exact congrArg (g • ·) hjx,
      by rw [mul_smul]; exact congrArg (g • ·) hjy⟩
  have harc : IsArcChord H Q s(x, b) := by
    refine ⟨?_, ?_, by simpa using hxb, fun k hk hcr => ?_⟩
    · intro r t hrt
      rcases Sym2.eq_iff.1 hrt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨a, hT.isRegion.subset ha.mem, hbt.rotate.rotate⟩,
        ⟨z, hT.isRegion.subset hz, hzb⟩]
    · intro r hr
      rcases Sym2.mem_iff.1 hr with rfl | rfl
      exacts [hT.isRegion.subset hx.mem, hT.isRegion.subset hb.mem]
    · rw [translate_mk, crosses_mk, linked_comm] at hcr
      have hk' : k ∈ regionGroup H R := IsRegion.mem_regionGroup_of_image_eq hk
        (hT.isRegion.eq_of_linked (hT.isRegion.smul hS.toIsActing hsys hk) hx.mem hb.mem
          ⟨x, hx.mem, rfl⟩ ⟨b, hb.mem, rfl⟩ hcr).symm
      rcases (linked_slide_iff hab (hT.isNext_smul hk' hab) hx.mem (hx.smul hk').mem hxb
        (hT.ne hx (hb.smul hk')) (hT.ne (hx.smul hk') hb) (hT.ne (hx.smul hk') (hb.smul hk'))
        (hT.ne ha (hb.smul hk')) (hT.ne (ha.smul hk') hb)).1 hcr with h | ⟨hka, h⟩ | ⟨hkx, h⟩
      · exact not_linked_translate hwa hk h
      · exact ((lt_iff_of_translates (hS := hS) hhi hlo hk hka).2.1 hlt).asymm h.rotate
      · rw [← hkx] at h
        exact ((lt_iff_of_translates (hS := hS) hlo hhi hk hkx.symm).1.1 hlt).asymm h.rotate
  have hnot : s(x, b) ∉ chordsOf ρ := fun hc =>
    hT.isRegion.unseparated ha.mem hz _ hc (crosses_mk.2 (by grind [Linked, Between]))
  obtain ⟨v, hvb, hvn, hvs, e, he, he₀, he₁⟩ := exists_arc_of_chord hT.isSystem hT.isRegion
    hT.isGap₀ hT.isGap₁ hx hb harc hnot
  exact ⟨v, ⟨hvn, hvs, e, he, Finset.mem_singleton.2 he₀, Finset.mem_singleton.2 he₁⟩,
    x, a, b, hx, ha, hb, hab, hvb, hwa⟩

open Classical in
/-- Two gaps that follow each other round a region admit a slide. -/
theorem exists_isSlide :
    ∃ φ, (arcModel hS hgen hbound).IsSlide ρ c₀ c₁ φ := by
  set M := arcModel hS hgen hbound
  let φ : M.Arc → M.Arc := fun v =>
    if h : M.IsArcBetween ρ c₀ c₁ v then (hT.exists_slidePair h).choose else v
  have hφ : ∀ v, M.IsArcBetween ρ c₀ c₁ v →
      IsSlidePair ρ R c₀ c₁ v (φ v) ∧ M.IsArcBetween ρ c₀ c₀ (φ v) := by
    intro v hv
    rw [show φ v = (hT.exists_slidePair hv).choose from dif_pos hv]
    exact (hT.exists_slidePair hv).choose_spec
  have hinj : Set.InjOn φ {v | M.IsArcBetween ρ c₀ c₁ v} := fun u hu v hv e =>
    hT.slidePair_left_unique hu.1 hv.1 (hφ u hu).1 (e ▸ (hφ v hv).1)
  have hslide : M.SlideData ρ c₀ c₁ φ (fun v => M.lowEnd (φ v)) :=
    { isArcBetween := fun v hv => (hφ v hv).2
      injOn := hinj
      exists_eq := fun w hw hst => by
        obtain ⟨v, hv, hpair⟩ := hT.exists_slidePair_of_stays hw hst
        exact ⟨v, hv, hT.slidePair_right_unique hv.1 (hφ v hv).1 hpair⟩
      compat_iff := fun u v hu hv _ => hT.compat_iff_slide hu.1 hv.1 (hφ u hu).1 (hφ v hv).1
      key_injOn := fun u hu v hv e => hinj hu hv (ArcModel.lowEnd_injective e)
      compat_of_key_lt := fun u v hu hv hc hlt =>
        hT.compat_slide_of_lt hv.1 hu.1 (hφ v hv).1 (hφ u hu).1 hc hlt
      triangle := fun v hv => hT.triangle_slide hv.1 (hφ v hv).2.1 (hφ v hv).1 }
  exact ⟨φ, hslide.isSlide hT.isSystem hT.gap_ne⟩

end SideSetting

end StableMappingClass.Chord
