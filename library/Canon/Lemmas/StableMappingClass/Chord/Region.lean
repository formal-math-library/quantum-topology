/-
The regions of a chord surface cut along a system.
-/
import Canon.Lemmas.StableMappingClass.Chord.Crossing
import Canon.Lemmas.StableMappingClass.Chord.Gap
import Canon.Lemmas.StableMappingClass.Chord.Walk

/-!
# Regions

A system cuts a chord surface into regions, the maximal sets of points that no chord separates.
A pair of unseparated points that is no chord of the system lies in exactly one region, a chord in
one on each side, a point in finitely many.  With its stabiliser each region is again a surface.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {S E : Set (Sym2 P)} {R K : Set P}

/-- A point is not separated from itself. -/
theorem Unseparated.refl (S : Set (Sym2 P)) (a : P) : Unseparated S a a := by
  intro c _
  induction c using Sym2.ind with
  | h u v => rw [crosses_mk]; grind [Linked, Between]

/-- A point immediately after another is not separated from it. -/
theorem IsNext.unseparated (hS : IsSystem H Q S) {a b : P} (h : IsNext Q a b) :
    Unseparated S a b := by
  intro c hc hx
  induction c using Sym2.ind with
  | h u v => exact h.not_crosses (hS.mem u v hc) (hS.mem_right hc) (crosses_comm.mp hx)

/-- No point of `a, b` is separated from `z` or `w`, and so neither is `z` from `w` unless the
chord `ab` separates them. -/
theorem unseparated_of_common {a b z w : P} (hab : a ≠ b) (hza : Unseparated S z a)
    (hzb : Unseparated S z b) (hwa : Unseparated S w a) (hwb : Unseparated S w b)
    (h : s(a, b) ∈ S → ¬Linked a b z w) : Unseparated S z w := by
  intro c hc hx
  induction c using Sym2.ind with
  | h u v =>
    have h1 := fun k => hza _ hc (crosses_mk.mpr k)
    have h2 := fun k => hzb _ hc (crosses_mk.mpr k)
    have h3 := fun k => hwa _ hc (crosses_mk.mpr k)
    have h4 := fun k => hwb _ hc (crosses_mk.mpr k)
    have hl := crosses_mk.mp hx
    have : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
      clear h hx
      grind (splits := 30) [Linked, Between]
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h hc hl
    · exact h (Sym2.eq_swap ▸ hc) (linked_swap_left.mp hl)

/-- Translates of unseparated points are unseparated. -/
theorem Unseparated.smul (hA : IsActing H Q) (hS : IsSystem H Q S) {g : π} (hg : g ∈ H)
    {a b : P} (ha : a ∈ Q) (hb : b ∈ Q) (h : Unseparated S a b) :
    Unseparated S (g • a) (g • b) := by
  intro c hc hx
  induction c using Sym2.ind with
  | h u v =>
    have hu := hA.smul_mem _ (H.inv_mem hg) u (hS.mem u v hc)
    have hv := hA.smul_mem _ (H.inv_mem hg) v (hS.mem_right hc)
    refine h _ (hS.translate_mem _ (H.inv_mem hg) _ hc) ?_
    rw [translate_mk, ← hA.crosses_translate_iff hg hu hv ha hb]
    simpa using hx

namespace IsRegion

/-- No two points of a region are separated. -/
theorem unseparated (h : IsRegion Q S R) {a b : P} (ha : a ∈ R) (hb : b ∈ R) :
    Unseparated S a b :=
  h.prop.2 a ha b hb

/-- A point unseparated from all points of a region belongs to it. -/
theorem mem_of_unseparated (h : IsRegion Q S R) {z : P} (hz : z ∈ Q)
    (hzR : ∀ r ∈ R, Unseparated S z r) : z ∈ R :=
  h.mem_of_forall hz fun r hr => (hzR r hr).symm

end IsRegion

/-- An interval with a point of the surface has one that its two ends see. -/
theorem exists_unseparated_between (hQ : IsSurface H Q) (hS : IsSystem H Q S) {a b z₀ : P}
    (ha : a ∈ Q) (hab : Unseparated S a b) (hz₀ : z₀ ∈ Q) (h : Between a z₀ b) :
    ∃ z ∈ Q, Between a z b ∧ Unseparated S z a ∧ Unseparated S z b := by
  by_cases hvis : Unseparated S z₀ a ∧ Unseparated S z₀ b
  · exact ⟨z₀, hz₀, h, hvis.1, hvis.2⟩
  let C : Set (P × P) := {uv | s(uv.1, uv.2) ∈ S ∧ Between uv.1 z₀ uv.2 ∧
    ¬Between uv.1 a uv.2 ∧ ¬Between uv.1 b uv.2 ∧ ¬(uv.1 = a ∧ uv.2 = b)}
  have hCfin : C.Finite := by
    classical
    refine (((hS.finite_setOf_mem hQ.toIsActing a).image (Prod.mk a)).union
      (Set.Finite.biUnion (hS.finite_setOf_crosses hQ hz₀ ha) fun c _ =>
        (c.toFinset ×ˢ c.toFinset).finite_toSet)).subset ?_
    rintro ⟨u, v⟩ ⟨huv, hu, hua, hvb, hne⟩
    simp only at huv hu hua hvb hne
    rcases eq_or_ne u a with rfl | hua'
    · exact Or.inl ⟨v, huv, rfl⟩
    · refine Or.inr (Set.mem_biUnion (x := s(u, v)) ⟨huv, crosses_mk.mpr ?_⟩ (by simp))
      have h1 := fun k => hab _ huv (crosses_mk.mpr k)
      grind (splits := 30) [Linked, Between]
  have hCne : C.Nonempty := by
    have key : ∀ u v, s(u, v) ∈ S → (Linked u v z₀ a ∨ Linked u v z₀ b) →
        (u, v) ∈ C ∨ (v, u) ∈ C := by
      intro u v huv hl
      have h1 := fun k => hab _ huv (crosses_mk.mpr k)
      have h2 : s(v, u) ∈ S := Sym2.eq_swap ▸ huv
      simp only [C, Set.mem_ofPred_eq, huv, h2, true_and]
      clear huv h2
      grind (splits := 30) [Linked, Between]
    rw [not_and_or, Unseparated, Unseparated] at hvis
    push Not at hvis
    rcases hvis with ⟨c, hc, hx⟩ | ⟨c, hc, hx⟩ <;> induction c using Sym2.ind with
    | h u v =>
      rcases key u v hc (by simp [crosses_mk.mp hx]) with k | k <;> exact ⟨_, k⟩
  obtain ⟨⟨u, v⟩, ⟨huv, hu, hua, hvb, hne⟩, hmax⟩ :=
    Set.Finite.exists_maximalFor (fun uv : P × P => interval Q uv.1 uv.2) C hCfin hCne
  simp only at huv hu hua hvb hne
  clear hvis hCfin hCne
  have key : ∀ w, (w = u ∨ w = v) → Between a w b → Unseparated S w a ∧ Unseparated S w b := by
    intro w hw hwab
    suffices hs : ∀ p q, s(p, q) ∈ S → Between p w q → (Between q a p ∨ Between q b p) →
        False by
      refine ⟨fun c hc hx => ?_, fun c hc hx => ?_⟩ <;> induction c using Sym2.ind with
      | h p q =>
        have hl := crosses_mk.mp hx
        rcases hl with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩
        · exact hs p q hc k₁ (by simp [k₂])
        · exact hs q p (Sym2.eq_swap ▸ hc) k₂ (by simp [k₁])
    intro p q hpq hp hoth
    have h1 := fun k => hab _ hpq (crosses_mk.mpr k)
    have hunl := hS.not_linked huv hpq
    have hh : ∀ x, (x = u ∨ x = v ∨ Between u x v) → (x = p ∨ x = q ∨ Between p x q) := by
      intro x hx
      clear hmax C hab hne
      rcases hw with rfl | rfl <;> grind (splits := 30) [Linked, Between]
    have hinC : (p, q) ∈ C := by
      refine ⟨hpq, ?_⟩
      have := hh z₀ (Or.inr (Or.inr hu))
      have := hh u (Or.inl rfl)
      have := hh v (Or.inr (Or.inl rfl))
      clear hmax C hab hh huv hpq
      rcases hw with rfl | rfl <;> grind (splits := 30) [Linked, Between]
    have h := (hmax hinC (fun x hx => ⟨hx.1, hh x hx.2⟩)
      (show p ∈ interval Q p q from ⟨hS.mem p q hpq, Or.inl rfl⟩)).2
    have h' := (hmax hinC (fun x hx => ⟨hx.1, hh x hx.2⟩)
      (show q ∈ interval Q p q from ⟨hS.mem_right hpq, Or.inr (Or.inl rfl)⟩)).2
    clear hmax hinC C hab hh huv hpq
    rcases hw with rfl | rfl <;> grind (splits := 30) [Linked, Between]
  have h1 := fun k => hab _ huv (crosses_mk.mpr k)
  rcases eq_or_ne u a with rfl | hua'
  · have hv : Between u v b := by clear hmax C key; grind [Between, Linked]
    exact ⟨v, hS.mem_right huv, hv, key v (Or.inr rfl) hv⟩
  · have hu' : Between a u b := by clear hmax C key; grind (splits := 30) [Between, Linked]
    exact ⟨u, hS.mem u v huv, hu', key u (Or.inl rfl) hu'⟩

/-- The points of `Q` on the side of `ab` after `a` that both ends see. -/
def sideSet (Q : Set P) (S : Set (Sym2 P)) (a b : P) : Set P :=
  {z | z ∈ Q ∧ Unseparated S z a ∧ Unseparated S z b ∧ (s(a, b) ∈ S → ¬Between b z a)}

/-- The side of a pair, if it has a third point, is a region. -/
theorem isRegion_sideSet {a b z : P} (ha : a ∈ Q) (hb : b ∈ Q) (hne : a ≠ b)
    (hab : Unseparated S a b) (hz : z ∈ sideSet Q S a b) (hzab : Between a z b) :
    IsRegion Q S (sideSet Q S a b) := by
  have haS : a ∈ sideSet Q S a b :=
    ⟨ha, Unseparated.refl S a, hab, fun _ => by grind [Between]⟩
  have hbS : b ∈ sideSet Q S a b :=
    ⟨hb, hab.symm, Unseparated.refl S b, fun _ => by grind [Between]⟩
  refine ⟨⟨fun x hx => hx.1, fun x hx y hy => unseparated_of_common hne hx.2.1 hx.2.2.1 hy.2.1
    hy.2.2.1 fun h => ?_⟩, fun T hT hsub w hw => ?_⟩
  · have := hx.2.2.2 h
    have := hy.2.2.2 h
    grind [Linked, Between]
  · refine ⟨hT.1 hw, hT.2 w hw a (hsub haS), hT.2 w hw b (hsub hbS), fun h hwab => ?_⟩
    exact hT.2 z (hsub hz) w hw _ h (crosses_mk.mpr (Or.inl ⟨hzab, hwab⟩))

/-- A chord with a point of the surface beside it lies in a region on that side. -/
theorem exists_isRegion_between (hQ : IsSurface H Q) (hS : IsSystem H Q S) {a b z₀ : P}
    (ha : a ∈ Q) (hb : b ∈ Q) (hab : Unseparated S a b) (hz₀ : z₀ ∈ Q) (h : Between a z₀ b) :
    ∃ R, IsRegion Q S R ∧ a ∈ R ∧ b ∈ R ∧ ∃ z ∈ R, Between a z b := by
  obtain ⟨z, hz, hzab, hza, hzb⟩ := exists_unseparated_between hQ hS ha hab hz₀ h
  have hz' : z ∈ sideSet Q S a b := ⟨hz, hza, hzb, fun _ => hzab.asymm⟩
  exact ⟨_, isRegion_sideSet ha hb hzab.ne_outer hab hz' hzab,
    ⟨ha, Unseparated.refl S a, hab, fun _ => by grind [Between]⟩,
    ⟨hb, hab.symm, Unseparated.refl S b, fun _ => by grind [Between]⟩, z, hz', hzab⟩

/-- Pairwise unseparated points containing two different ones lie in a common region. -/
theorem exists_isRegion_superset_of_ne (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hK : K ⊆ Q)
    (hK' : ∀ x ∈ K, ∀ y ∈ K, Unseparated S x y) {a b : P} (ha : a ∈ K) (hb : b ∈ K)
    (hne : a ≠ b) : ∃ R, IsRegion Q S R ∧ K ⊆ R := by
  by_cases h2 : ∀ z ∈ Q, z = a ∨ z = b
  · exact ⟨Q, ⟨⟨subset_rfl, fun x hx y hy => hK' x
      ((h2 x hx).elim (fun e => e ▸ ha) fun e => e ▸ hb) y
      ((h2 y hy).elim (fun e => e ▸ ha) fun e => e ▸ hb)⟩, fun T hT _ => hT.1⟩, hK⟩
  push Not at h2
  obtain ⟨z₀, hz₀, hza, hzb⟩ := h2
  by_cases h3 : ∀ z ∈ K, z = a ∨ z = b
  · rcases between_total (Ne.symm hza) hzb hne with h | h
    · obtain ⟨R, hR, haR, hbR, -⟩ :=
        exists_isRegion_between hQ hS (hK ha) (hK hb) (hK' a ha b hb) hz₀ h
      exact ⟨R, hR, fun z hz => (h3 z hz).elim (fun e => e ▸ haR) fun e => e ▸ hbR⟩
    · obtain ⟨R, hR, hbR, haR, -⟩ :=
        exists_isRegion_between hQ hS (hK hb) (hK ha) (hK' b hb a ha) hz₀ h
      exact ⟨R, hR, fun z hz => (h3 z hz).elim (fun e => e ▸ haR) fun e => e ▸ hbR⟩
  push Not at h3
  obtain ⟨z, hz, hza, hzb⟩ := h3
  suffices key : ∀ a ∈ K, ∀ b ∈ K, Between a z b → ∃ R, IsRegion Q S R ∧ K ⊆ R by
    rcases between_total (Ne.symm hza) hzb hne with h | h
    exacts [key a ha b hb h, key b hb a ha h]
  intro a ha b hb h
  have hmem : ∀ w ∈ K, w ∈ sideSet Q S a b := fun w hw =>
    ⟨hK hw, hK' w hw a ha, hK' w hw b hb,
      fun hS' hw' => hK' z hz w hw _ hS' (crosses_mk.mpr (Or.inl ⟨h, hw'⟩))⟩
  exact ⟨_, isRegion_sideSet (hK ha) (hK hb) h.ne_outer (hK' a ha b hb) (hmem z hz) h, hmem⟩

/-- Every point lies in a region. -/
theorem exists_isRegion_mem (hQ : IsSurface H Q) (hS : IsSystem H Q S) {x : P} (hx : x ∈ Q) :
    ∃ R, IsRegion Q S R ∧ x ∈ R := by
  by_cases h : ∀ z ∈ Q, z = x
  · refine ⟨Q, ⟨⟨subset_rfl, fun a ha b hb => ?_⟩, fun T hT _ => hT.1⟩, hx⟩
    rw [h a ha, h b hb]
    exact Unseparated.refl S x
  push Not at h
  obtain ⟨z, hz, hzx⟩ := h
  obtain ⟨E, hE⟩ := hQ.exists_polygonal
  obtain ⟨y, hy, -⟩ := hE.exists_next x hx z hz hzx
  obtain ⟨R, hR, hsub⟩ := exists_isRegion_superset_of_ne hQ hS (K := {x, y})
    (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy.2.1))
    (by
      rintro a (rfl | rfl) b (rfl | rfl)
      exacts [Unseparated.refl S _, hy.unseparated hS, (hy.unseparated hS).symm,
        Unseparated.refl S _])
    (Set.mem_insert x _) (Set.mem_insert_of_mem _ rfl) hy.2.2.1
  exact ⟨R, hR, hsub (Set.mem_insert x _)⟩

/-- In a region each point is followed by another along a chord of the system or of the
boundary. -/
theorem IsRegion.exists_next (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hR : IsRegion Q S R)
    {x w₀ : P} (hx : x ∈ R) (hw₀ : w₀ ∈ R) (hne : w₀ ≠ x) :
    ∃ p, IsNext R x p ∧ (IsNext Q x p ∨ s(x, p) ∈ S) := by
  obtain ⟨w, hw, hwx, hw'⟩ : ∃ w ∈ R, w ≠ x ∧
      ((∀ r ∈ R, ¬Between x r w) ∨ ∃ r ∈ R, Between x w r) := by
    by_cases h : ∀ r ∈ R, ¬Between x r w₀
    · exact ⟨w₀, hw₀, hne, Or.inl h⟩
    · push Not at h
      obtain ⟨r, hr, hr'⟩ := h
      exact ⟨r, hr, hr'.ne_left.symm, Or.inr ⟨w₀, hw₀, hr'⟩⟩
  obtain ⟨E, hE⟩ := hQ.exists_polygonal
  obtain ⟨x', hx', -⟩ := hE.exists_next x (hR.subset hx) w (hR.subset hw) hwx
  let C : Set P := {y | (IsNext Q x y ∨ s(x, y) ∈ S) ∧ (y = w ∨ Between x y w)}
  have hC : C.Finite := ((hS.finite_setOf_mem hQ.toIsActing x).insert x').subset
    fun y hy => hy.1.imp (fun h => h.right_unique hx') id
  have hCne : C.Nonempty := by
    refine ⟨x', Or.inl hx', ?_⟩
    have := hx'.2.2.2 w (hR.subset hw)
    have := hx'.2.2.1
    grind [Between]
  obtain ⟨p, ⟨hp, hpw⟩, hmin⟩ := Set.Finite.exists_minimalFor (fun y => interval Q y w) C hC hCne
  have hpQ : p ∈ Q := hp.elim (fun h => h.2.1) hS.mem_right
  have hxp : x ≠ p := hp.elim (fun h => h.2.2.1) (hS.ne x p)
  have hpu : Unseparated S x p := hp.elim (fun h => h.unseparated hS) hS.unseparated
  have hnone : ∀ r ∈ R, ¬Between x r p := by
    intro r hr hb
    rcases hp with hp | hp
    · exact hp.2.2.2 r (hR.subset hr) hb
    · rcases hpw with rfl | hpw
      · rcases hw' with hw' | ⟨r', hr', hw'⟩
        · exact hw' r hr hb
        · exact hR.unseparated hr hr' _ hp (crosses_mk.mpr (Or.inl ⟨hb, by grind [Between]⟩))
      · exact hR.unseparated hr hw _ hp (crosses_mk.mpr (Or.inl ⟨hb, by grind [Between]⟩))
  refine ⟨p, ⟨hx, hR.mem_of_unseparated hpQ fun r hr => ?_, hxp, hnone⟩, hp⟩
  rcases eq_or_ne p w with rfl | hpw'
  · exact hR.unseparated hw hr
  intro c hc hcr
  induction c using Sym2.ind with
  | h u v =>
    have hl := crosses_mk.mp hcr
    have hcase : ∀ y, s(x, y) ∈ S → Linked x y p r → False := by
      intro y hy hy'
      have h1 := fun k => hR.unseparated hr hw _ hy (crosses_mk.mpr k)
      by_cases hyC : y = w ∨ Between x y w
      · have hsub : Between x p y → interval Q y w ⊆ interval Q p w := fun _ z hz =>
          ⟨hz.1, by have := hz.2; grind (splits := 30) [Between]⟩
        by_cases hpy : Between x p y
        · have := (hmin ⟨Or.inr hy, hyC⟩ (hsub hpy) ⟨hpQ, Or.inl rfl⟩).2
          clear hmin h1
          grind (splits := 30) [Between]
        · have := hnone r hr
          clear hmin hsub
          grind (splits := 30) [Linked, Between]
      · clear hmin
        grind (splits := 30) [Linked, Between]
    have h2 := fun k => hR.unseparated hx hr _ hc (crosses_mk.mpr k)
    have h3 := fun k => hpu _ hc (crosses_mk.mpr k)
    have hux : u = x ∨ v = x := by
      clear hmin hcase
      grind (splits := 30) [Linked, Between]
    rcases hux with rfl | rfl
    · exact hcase v hc hl
    · exact hcase u (Sym2.eq_swap ▸ hc) (linked_swap_left.mp hl)

end StableMappingClass.Chord
