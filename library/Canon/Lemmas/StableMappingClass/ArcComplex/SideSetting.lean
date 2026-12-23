/-
Two gaps that follow each other round a region, and the chords of their arcs and loops.
-/
import Canon.Lemmas.StableMappingClass.Chord.RefineRegion
import Canon.Lemmas.StableMappingClass.Chord.RegionCorner
import Canon.Lemmas.StableMappingClass.Chord.SlideOrder
import Canon.Lemmas.StableMappingClass.Connectivity.Interleaved

/-!
# Neighbouring corners

`SideSetting ρ R c₀ c₁` says that in the region `R` every point over the gap `c₀` is followed by
one over `c₁`.  A chord `xb` from a point over `c₀` to a point `b` over `c₁` then slides to `xa`,
`a` the point before `b`, which is again the chord of an arc; seen from its ends, the slid end is
the lower one.

## Main definitions

* `StableMappingClass.Chord.SideSetting`: the setting.
* `StableMappingClass.Chord.IsSlidePair`: an arc and the loop it slides to.
-/

namespace StableMappingClass.Chord

open Connectivity

universe u v

variable {π : Type v} {P : Type u} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {hS : IsSurface H Q}

/-- The gaps `c₀` and `c₁` of a system follow each other round its region `R`. -/
structure SideSetting (ρ : Finset (arcData hS).Arc) (R : Set P) (c₀ c₁ : (arcData hS).Gap) :
    Prop where
  /-- The arcs form a system. -/
  isSystem : (arcData hS).IsSystem ρ
  /-- The first gap is a gap. -/
  isGap₀ : (arcData hS).IsGap ρ c₀
  /-- The second gap is a gap. -/
  isGap₁ : (arcData hS).IsGap ρ c₁
  /-- The gaps differ. -/
  gap_ne : c₀ ≠ c₁
  /-- The set is a region. -/
  isRegion : IsRegion Q (chordsOf ρ) R
  /-- A point over the first gap is followed by one over the second. -/
  exists_joined : ∃ x y, IsOver ρ R c₀ x ∧ IsOver ρ R c₁ y ∧ IsNext R x y

/-- The loop `w` is the slide of the arc `v`. -/
def IsSlidePair (ρ : Finset (arcData hS).Arc) (R : Set P) (c₀ c₁ : (arcData hS).Gap)
    (v w : (arcData hS).Arc) : Prop :=
  ∃ x a b, IsOver ρ R c₀ x ∧ IsOver ρ R c₀ a ∧ IsOver ρ R c₁ b ∧ IsNext R a b ∧
    s(x, b) ∈ v.1 ∧ s(x, a) ∈ w.1

variable {ρ : Finset (arcData hS).Arc} {R : Set P} {c₀ c₁ : (arcData hS).Gap} {a b x p q : P}

/-- Two ends with translates at one point are at one marked point, ordered by the cyclic order
seen from it. -/
theorem dart_lt_of_translate {d e : (arcData hS).Dart} {g g' : π} (hg : g ∈ H) (hg' : g' ∈ H)
    (h : g • base d.1.1 = g' • base e.1.1) :
    (arcData hS).origin d = (arcData hS).origin e ∧
      (d < e ↔ Between (g • base d.1.1) (g • d.1.2) (g' • e.1.2)) := by
  have ho : d.1.1 = e.1.1 :=
    eq_of_smul_base (H.mul_mem (H.inv_mem hg') hg) (by rw [mul_smul, h, inv_smul_smul])
  obtain rfl : g = g' := hS.eq_of_smul_eq hg hg' (base_mem d.1.1) (by rw [h, ho])
  refine ⟨ho, ?_⟩
  rw [dart_lt_iff hS ho, hS.between_smul_iff hg (base_mem _) d.mem e.mem]

/-- A chord of an arc does not link its translates. -/
theorem not_linked_translate {v : (arcData hS).Arc} (h : s(x, b) ∈ v.1) {k : π} (hk : k ∈ H) :
    ¬Linked x b (k • x) (k • b) := fun hl => by
  refine (isArcChord_of_mem_arc h).2.2.2 k hk ?_
  rw [translate_mk, crosses_mk, linked_comm]
  exact hl

namespace SideSetting

variable (hT : SideSetting ρ R c₀ c₁)

include hT

/-- Points over the two gaps differ. -/
theorem ne (hp : IsOver ρ R c₀ p) (hq : IsOver ρ R c₁ q) : p ≠ q :=
  hp.ne hT.isSystem hT.isGap₀ hT.isGap₁ hT.gap_ne hq

/-- Elements of the group of the region preserve being next in it. -/
theorem isNext_smul {k : π} (hk : k ∈ regionGroup H R) (h : IsNext R p q) :
    IsNext R (k • p) (k • q) := by
  refine ⟨(hk.2 p).2 h.1, (hk.2 q).2 h.2.1, fun e => h.2.2.1 ((smul_left_cancel_iff k).1 e),
    fun z hz hb => ?_⟩
  have hz' : k⁻¹ • z ∈ R := (hk.2 _).1 (by rwa [smul_inv_smul])
  refine h.2.2.2 _ hz' ?_
  rw [← hS.between_smul_iff hk.1 (hT.isRegion.subset h.1) (hT.isRegion.subset hz')
    (hT.isRegion.subset h.2.1), smul_inv_smul]
  exact hb

/-- The point after one over the first gap lies over the second. -/
theorem exists_succ (ha : IsOver ρ R c₀ a) : ∃ b, IsOver ρ R c₁ b ∧ IsNext R a b := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hT.exists_joined
  obtain ⟨k, hk, rfl⟩ := hx.exists_smul_eq ha
  exact ⟨_, hy.smul hk, hT.isNext_smul hk hxy⟩

/-- The point before one over the second gap lies over the first. -/
theorem exists_pred (hb : IsOver ρ R c₁ b) : ∃ a, IsOver ρ R c₀ a ∧ IsNext R a b := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hT.exists_joined
  obtain ⟨k, hk, rfl⟩ := hy.exists_smul_eq hb
  exact ⟨_, hx.smul hk, hT.isNext_smul hk hxy⟩

/-- A point after one over the first gap lies over the second. -/
theorem over_of_isNext (ha : IsOver ρ R c₀ a) (h : IsNext R a b) : IsOver ρ R c₁ b := by
  obtain ⟨b', hb', h'⟩ := hT.exists_succ ha
  rwa [h.right_unique h']

/-- An element of the group of the region that fixes a point of it is trivial. -/
theorem eq_one {k : π} (hk : k ∈ regionGroup H R) (hp : p ∈ R) (h : k • p = p) : k = 1 :=
  hS.eq_one_of_smul_eq k hk.1 p (hT.isRegion.subset hp) h

/-- An element exchanging two points of the region is trivial. -/
theorem eq_one_of_swap {k : π} (hk : k ∈ regionGroup H R) (hp : p ∈ R) (h : k • p = q)
    (h' : k • q = p) : k = 1 := by
  have h2 : k ^ 2 = 1 :=
    hT.eq_one (pow_mem hk 2) hp (by rw [pow_two, mul_smul, h, h'])
  exact hS.eq_one_of_pow_eq_one k hk.1 2 two_ne_zero h2

/-- Two chords of one arc in the region from the first gap to the second differ by an element of
the group of the region. -/
theorem exists_smul_of_mem {v : (arcData hS).Arc} {x' b' : P} (hx : IsOver ρ R c₀ x)
    (hb : IsOver ρ R c₁ b) (hx' : IsOver ρ R c₀ x') (hb' : IsOver ρ R c₁ b') (hv : v ∉ ρ)
    (h : s(x, b) ∈ v.1) (h' : s(x', b') ∈ v.1) :
    ∃ k ∈ regionGroup H R, k • x = x' ∧ k • b = b' := by
  obtain ⟨g, hg, hgc⟩ := exists_translate_of_mem_arc h h'
  rw [translate_mk, Sym2.eq_iff] at hgc
  have hnot : s(x, b) ∉ chordsOf ρ := fun ⟨w, hw, hw'⟩ => hv (arc_eq_of_mem h hw' ▸ hw)
  have hk : g ∈ regionGroup H R := by
    refine IsRegion.mem_regionGroup_of_notMem hS.toIsActing (isSystem_chordsOf hS hT.isSystem)
      hT.isRegion hg (hT.ne hx hb) hnot hx.mem hb.mem ?_ ?_
    · rcases hgc with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      exacts [hx'.mem, hb'.mem]
    · rcases hgc with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      exacts [hb'.mem, hx'.mem]
  rcases hgc with ⟨e, e'⟩ | ⟨e, -⟩
  · exact ⟨g, hk, e, e'⟩
  · exact absurd e (hT.ne (hx.smul hk) hb')

open Classical in
/-- The chord of an arc from the first gap to the second has further points of the region on both
sides. -/
theorem exists_between_of_arc {v : (arcData hS).Arc} (hv : v ∉ ρ) (hx : IsOver ρ R c₀ x)
    (hb : IsOver ρ R c₁ b) (h : s(x, b) ∈ v.1) :
    (∃ z ∈ R, Between x z b) ∧ ∃ z ∈ R, Between b z x := by
  have hnot : s(x, b) ∉ chordsOf ρ := fun ⟨w, hw, hw'⟩ => hv (arc_eq_of_mem h hw' ▸ hw)
  have hsys := isSystem_chordsOf hS hT.isSystem
  obtain ⟨z, hz, hzb⟩ := (isArcChord_of_mem_arc h).1 x b rfl
  obtain ⟨z', hz', hzb'⟩ := (isArcChord_of_mem_arc h).1 b x Sym2.eq_swap
  exact ⟨hT.isRegion.exists_between hS hsys hnot hx.mem hb.mem hz hzb,
    hT.isRegion.exists_between hS hsys (fun k => hnot (Sym2.eq_swap ▸ k)) hb.mem hx.mem hz' hzb'⟩

open Classical in
/-- The slid chord: its ends differ, it is a chord of an arc outside the system, and the
translate at `x` of its first end comes before the second. -/
theorem slid_chord {v : (arcData hS).Arc} (hv : v ∉ ρ) (hx : IsOver ρ R c₀ x)
    (hb : IsOver ρ R c₁ b) (hvb : s(x, b) ∈ v.1) (ha : IsOver ρ R c₀ a) (hab : IsNext R a b) :
    x ≠ a ∧ IsArcChord H Q s(x, a) ∧ s(x, a) ∉ chordsOf ρ ∧
      ∀ k ∈ regionGroup H R, k • a = x → Between x (k • x) a := by
  obtain ⟨⟨z, hz, hzb⟩, -⟩ := hT.exists_between_of_arc hv hx hb hvb
  have hxa : x ≠ a := by
    rintro rfl
    exact hab.2.2.2 z hz hzb
  have hxb := hT.ne hx hb
  obtain ⟨p, hp, -⟩ := hT.isRegion.exists_next hS (isSystem_chordsOf hS hT.isSystem) hx.mem ha.mem
    hxa.symm
  have hpa : p ≠ a := fun e => hT.ne ha (hT.over_of_isNext hx hp) e.symm
  have hp' : Between x p a := by
    refine (between_total hp.2.2.1 hpa hxa).resolve_right fun k => ?_
    exact hp.2.2.2 a ha.mem k.rotate.rotate
  have hb' : Between a b x := hab.between_of_mem hx.mem hxa hxb
  have hRQ := hT.isRegion.subset
  have hnot : s(x, a) ∉ chordsOf ρ := fun k =>
    hT.isRegion.unseparated hb.mem hp.2.1 _ k
      (crosses_mk.2 (Or.inr ⟨hp', hb'⟩))
  have hself : ∀ k ∈ regionGroup H R, ¬Linked x b (k • x) (k • b) := fun k hk =>
    not_linked_translate hvb hk.1
  refine ⟨hxa, ⟨?_, ?_, by simpa using hxa, ?_⟩, hnot, fun k hk hka => ?_⟩
  · intro r t hrt
    rcases Sym2.eq_iff.1 hrt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨p, hRQ hp.2.1, hp'⟩, ⟨b, hRQ hb.mem, hb'⟩]
  · intro r hr
    rcases Sym2.mem_iff.1 hr with rfl | rfl
    exacts [hRQ hx.mem, hRQ ha.mem]
  · intro g hg hcr
    rw [translate_mk, crosses_mk, linked_comm] at hcr
    have hk : g ∈ regionGroup H R := IsRegion.mem_regionGroup_of_image_eq hg
      (hT.isRegion.eq_of_linked
        (hT.isRegion.smul hS.toIsActing (isSystem_chordsOf hS hT.isSystem) hg) hx.mem ha.mem
        ⟨x, hx.mem, rfl⟩ ⟨a, ha.mem, rfl⟩ hcr).symm
    refine hself g hk ((linked_slide_iff hab (hT.isNext_smul hk hab) hx.mem (hx.smul hk).mem hxb
      (hT.ne hx (hb.smul hk)) (hT.ne (hx.smul hk) hb) (hT.ne (hx.smul hk) (hb.smul hk))
      (hT.ne ha (hb.smul hk)) (hT.ne (ha.smul hk) hb)).2 (Or.inl hcr))
  · have hkx : k • x ≠ x := fun e => by
      obtain rfl := hT.eq_one hk hx.mem e
      exact hxa (by rw [← hka, one_smul])
    have hkxa : k • x ≠ a := fun e => by
      obtain rfl := hT.eq_one_of_swap hk hx.mem e hka
      exact hxa (by rw [← hka, one_smul])
    refine (between_total hkx.symm hkxa hxa).resolve_right fun k' => ?_
    refine hself k hk ((linked_slide_iff hab (hT.isNext_smul hk hab) hx.mem (hx.smul hk).mem hxb
      (hT.ne hx (hb.smul hk)) (hT.ne (hx.smul hk) hb) (hT.ne (hx.smul hk) (hb.smul hk))
      (hT.ne ha (hb.smul hk)) (hT.ne (ha.smul hk) hb)).2 (Or.inr (Or.inl ⟨hka, ?_⟩)))
    exact k'.rotate.rotate

end SideSetting

/-- The lower end of a loop of the region whose first end comes first. -/
theorem lowEnd_eq {w : (arcData hS).Arc} (hmem : s(x, a) ∈ w.1) (hk : ∃ k ∈ H, k • a = x ∧
    Between x (k • x) a) :
    ∃ d : (arcData hS).Dart, (arcData hS).arc d = w ∧ d < (arcData hS).rev d ∧
      (∃ g ∈ H, g • base d.1.1 = a ∧ g • d.1.2 = x) ∧
      ∃ g ∈ H, g • base ((arcData hS).rev d).1.1 = x ∧ g • ((arcData hS).rev d).1.2 = a := by
  obtain ⟨d, g, hg, hgx, hgy⟩ := exists_dart hS.toIsActing
    (x := a) (y := x) (Sym2.eq_swap ▸ isArcChord_of_mem_arc hmem)
  obtain ⟨j, hj, hjx, hjy⟩ := revDart_spec hS.toIsActing d
  have h₁ : (g * j) • base ((arcData hS).rev d).1.1 = x := by
    rw [mul_smul, show j • base ((arcData hS).rev d).1.1 = d.1.2 from hjx, hgy]
  have h₂ : (g * j) • ((arcData hS).rev d).1.2 = a := by
    rw [mul_smul, show j • ((arcData hS).rev d).1.2 = base d.1.1 from hjy, hgx]
  obtain ⟨k, hk, hka, hbw⟩ := hk
  have hk₁ : (k * g) • base d.1.1 = x := by rw [mul_smul, hgx, hka]
  have hk₂ : (k * g) • d.1.2 = k • x := by rw [mul_smul, hgy]
  refine ⟨d, arc_eq_of_mem ⟨g, hg, ?_⟩ hmem, ?_, ⟨g, hg, hgx, hgy⟩,
    ⟨g * j, H.mul_mem hg hj, h₁, h₂⟩⟩
  · simp only [dartChord, translate_mk, hgx, hgy]
    exact Sym2.eq_swap
  · rw [(dart_lt_of_translate (H.mul_mem hk hg) (H.mul_mem hg hj) (hk₁.trans h₁.symm)).2,
      hk₁, hk₂, h₂]
    exact hbw

end StableMappingClass.Chord
