/-
The faces of a polygonal system inside one region of a smaller system are connected.
-/
import Canon.Lemmas.StableMappingClass.Chord.RegionSurface
import Canon.Lemmas.StableMappingClass.Chord.Corners

/-!
# Connectedness of the faces inside a region

Let a polygonal system `E` contain a system `S`.  The corners of `E` inside one region of `S` are
joined by turns and by crossing chords outside `S`; so if the regions of `S` form one orbit, every
relation closed under these moves and translations relates all corners.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {S E : Set (Sym2 P)} {R R' : Set P}

/-- A corner lies in a region: its point and both bounding neighbours do. -/
def CornerIn (Q : Set P) (E : Set (Sym2 P)) (R : Set P) (c : P × P) : Prop :=
  IsCorner Q E c ∧ c.1 ∈ R ∧ c.2 ∈ R ∧ ∀ w, IsBefore E c.1 w c.2 → w ∈ R

section

variable (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hE : IsSystem H Q E) (hB : HasBoundary Q E)
  (hSE : S ⊆ E)

include hQ hS hE hB hSE

/-- Every corner lies in a region. -/
theorem exists_cornerIn {c : P × P} (hc : IsCorner Q E c) :
    ∃ R, IsRegion Q S R ∧ CornerIn Q E R c := by
  obtain ⟨x, y⟩ := c
  obtain ⟨w, hw⟩ := exists_isBefore hQ.toIsActing hE hB hc
  obtain ⟨hxw, hxy, hb, hno⟩ := hw
  have hxy' : Unseparated S x y := fun d hd => hE.unseparated hxy d (hSE hd)
  have hxw' : Unseparated S x w := fun d hd => hE.unseparated hxw d (hSE hd)
  have hwy : Unseparated S w y := by
    refine unseparated_of_common hb.ne_outer hxw'.symm ?_ hxy'.symm (Unseparated.refl S y)
      fun h => by grind [Linked, Between]
    intro d hd hcr
    induction d using Sym2.ind with
    | h p q =>
      have h1 := hxy'.not_linked hd
      have h2 := hxw'.not_linked hd
      have hl := crosses_mk.mp hcr
      have h3 := hno q
      have h4 := hno p
      have hpq : p = x ∨ q = x := by
        clear h3 h4
        grind (splits := 30) [Linked, Between]
      rcases hpq with rfl | rfl
      · have := h3 (hSE hd)
        clear h3 h4
        grind (splits := 30) [Linked, Between]
      · have := h4 (hSE (Sym2.eq_swap ▸ hd))
        clear h3 h4
        grind (splits := 30) [Linked, Between]
  obtain ⟨R, hR, hsub⟩ := exists_isRegion_superset_of_ne hQ hS (K := {x, y, w})
    (by
      rintro z (rfl | rfl | rfl)
      exacts [hE.mem _ _ hxy, hE.mem_right hxy, hE.mem_right hxw])
    (by
      rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl)
      exacts [Unseparated.refl S _, hxy', hxw', hxy'.symm, Unseparated.refl S _, hwy.symm,
        hxw'.symm, hwy, Unseparated.refl S _])
    (Set.mem_insert x _) (Set.mem_insert_of_mem _ (Set.mem_insert y _)) (hE.ne x y hxy)
  refine ⟨R, hR, hc, hsub (Set.mem_insert _ _),
    hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), fun w' hw' => ?_⟩
  have heq := Turn.right_unique (c := (x, y)) (d := (w', x)) (d' := (w, x)) ⟨rfl, hw'⟩
    ⟨rfl, hxw, hxy, hb, hno⟩
  exact (show w' = w from (Prod.ext_iff.mp heq).1) ▸ hsub
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))

omit hS hSE in
/-- A corner lies in one region only. -/
theorem CornerIn.unique {c : P × P} (hR : IsRegion Q S R) (hR' : IsRegion Q S R')
    (h : CornerIn Q E R c) (h' : CornerIn Q E R' c) : R = R' := by
  obtain ⟨w, hw⟩ := exists_isBefore hQ.toIsActing hE hB h.1
  exact hR.eq_of_three hR' hw.2.2.1.ne_left hw.2.2.1.ne_right hw.2.2.1.ne_outer h.2.1
    (h.2.2.2 w hw) h.2.2.1 h'.2.1 (h'.2.2.2 w hw) h'.2.2.1

/-- The turn stays in the region. -/
theorem CornerIn.turn {c d : P × P} (hR : IsRegion Q S R) (h : CornerIn Q E R c)
    (ht : Turn E c d) : CornerIn Q E R d := by
  obtain ⟨x, y⟩ := c
  obtain ⟨w, x'⟩ := d
  have ht' := ht
  obtain ⟨rfl, hw⟩ : x' = x ∧ IsBefore E x w y := ht'
  have hwR := h.2.2.2 w hw
  obtain ⟨R'', hR'', hd⟩ := exists_cornerIn hQ hS hE hB hSE (Turn.isCorner hE ht)
  obtain ⟨w', hw'⟩ :=
    exists_isBefore hQ.toIsActing hE hB (Turn.isCorner hE ht)
  suffices heq : R'' = R from heq ▸ hd
  by_cases hwx : s(w, x') ∈ S
  · refine (hR''.eq_of_side hR hw.2.2.1.ne_left.symm hd.2.1 hd.2.2.1 hwR h.2.1 ?_ ?_) <;>
      intro z hz hwxz
    · exact hR''.unseparated (hd.2.2.2 w' hw') hz _ hwx
        (crosses_mk.mpr (Or.inl ⟨hw'.2.2.1, hwxz.rotate⟩))
    · exact hR.unseparated h.2.2.1 hz _ hwx
        (crosses_mk.mpr (Or.inl ⟨hw.2.2.1.rotate, hwxz.rotate⟩))
  · exact hR''.eq_of_pair hR hw.2.2.1.ne_left.symm hd.2.1 hd.2.2.1 hwR h.2.1 hwx

/-- The side of a chord beside a point of the region gives a corner in the region. -/
theorem cornerIn_of_between (hR : IsRegion Q S R) {u v z : P} (huv : s(u, v) ∈ E) (hu : u ∈ R)
    (hv : v ∈ R) (hz : z ∈ R) (hzuv : Between u z v) : CornerIn Q E R (u, v) := by
  have hcu : IsCorner Q E (u, v) := ⟨huv, fun hn => hn.2.2.2 z (hR.subset hz) hzuv⟩
  obtain ⟨R'', hR'', hc⟩ := exists_cornerIn hQ hS hE hB hSE hcu
  obtain ⟨w, hw⟩ := exists_isBefore hQ.toIsActing hE hB hcu
  suffices heq : R'' = R from heq ▸ hc
  by_cases huvS : s(u, v) ∈ S
  · refine hR''.eq_of_side hR (hE.ne u v huv) hc.2.1 hc.2.2.1 hu hv ?_ ?_ <;> intro t ht huvt
    · exact hR''.unseparated (hc.2.2.2 w hw) ht _ huvS
        (crosses_mk.mpr (Or.inl ⟨hw.2.2.1, huvt.rotate⟩))
    · exact hR.unseparated hz ht _ huvS (crosses_mk.mpr (Or.inl ⟨hzuv, huvt.rotate⟩))
  · exact hR''.eq_of_pair hR (hE.ne u v huv) hc.2.1 hc.2.2.1 hu hv huvS

omit hS hB hSE in
/-- Translates of corners in a region are corners in the translated region. -/
theorem CornerIn.smul {c : P × P} (h : CornerIn Q E R c) {g : π}
    (hg : g ∈ H) : CornerIn Q E ((g • ·) '' R) (g • c.1, g • c.2) := by
  refine ⟨isCorner_smul hQ.toIsActing hE hg h.1, ⟨_, h.2.1, rfl⟩, ⟨_, h.2.2.1, rfl⟩,
    fun w hw => ⟨g⁻¹ • w, h.2.2.2 _ ?_, smul_inv_smul g w⟩⟩
  have ht := Turn.smul hQ.toIsActing hE (H.inv_mem hg)
    (show Turn E (g • c.1, g • c.2) (w, g • c.1) from ⟨rfl, hw⟩)
  simpa using ht.2

end

section

variable (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hE : IsPolygonal H Q E) (hSE : S ⊆ E)

include hQ hS hE hSE

variable (r : Setoid {c : P × P // IsCorner Q E c})
  (hturn : ∀ c d, Turn E c.1 d.1 → r.r c d)
  (hrev : ∀ c d, s(c.1.1, c.1.2) ∉ S → d.1 = (c.1.2, c.1.1) → r.r c d)

include hturn hrev

/-- Two corners of a region at one point, in this order, are related. -/
theorem rel_of_between (hR : IsRegion Q S R) {x y y' : P} (hdd : IsCorner Q E (x, y'))
    (hd : CornerIn Q E R (x, y')) (hcc : IsCorner Q E (x, y)) (hc : CornerIn Q E R (x, y))
    (h : Between x y y') : r.r ⟨(x, y), hcc⟩ ⟨(x, y'), hdd⟩ := by
  obtain ⟨n, hn⟩ : ∃ n, {z | s(x, z) ∈ E ∧ Between x y z}.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    subst hn
    obtain ⟨y₂, hy₂, hxy₂, hfirst⟩ :=
      exists_first_neighbour hQ.toIsActing hE.toIsSystem (y := y) hdd.1 h
    have hxy : s(x, y) ∈ E := hcc.1
    have hbef : IsBefore E x y y₂ := ⟨hxy, hy₂, hxy₂, hfirst⟩
    have ht : Turn E (x, y₂) (y, x) := ⟨rfl, hbef⟩
    have hcc₂ : IsCorner Q E (x, y₂) := Turn.isCorner_left hE.toIsSystem ht
    have hnot : s(x, y) ∉ S := by
      intro hS'
      obtain ⟨w, hw⟩ := exists_isBefore hQ.toIsActing hE.toIsSystem hE.hasBoundary hcc
      exact hR.unseparated (hc.2.2.2 w hw) hd.2.2.1 _ hS'
        (crosses_mk.mpr (Or.inl ⟨hw.2.2.1, h.rotate⟩))
    obtain ⟨R'', hR'', hc₂⟩ := exists_cornerIn hQ hS hE.toIsSystem hE.hasBoundary hSE hcc₂
    have heq : R'' = R := hR''.eq_of_pair hR (hE.ne x y hxy) hc₂.2.1 (hc₂.2.2.2 y hbef) hc.2.1
      hc.2.2.1 hnot
    rw [heq] at hc₂
    have h1 : r.r ⟨(x, y), hcc⟩ ⟨(y, x), Turn.isCorner hE.toIsSystem ht⟩ :=
      hrev ⟨(x, y), hcc⟩ ⟨(y, x), _⟩ hnot rfl
    have h2 : r.r ⟨(x, y₂), hcc₂⟩ ⟨(y, x), Turn.isCorner hE.toIsSystem ht⟩ :=
      hturn ⟨(x, y₂), hcc₂⟩ ⟨(y, x), _⟩ ht
    refine r.trans' (r.trans' h1 (r.symm' h2)) ?_
    rcases eq_or_ne y₂ y' with rfl | hne
    · exact r.refl' _
    have hb₂ : Between x y₂ y' := by
      have := hfirst y' hdd.1
      have := hE.ne x y' hdd.1
      clear ih hnot
      grind [Between]
    have hsub : {z | s(x, z) ∈ E ∧ Between x y₂ z} ⊆ {z | s(x, z) ∈ E ∧ Between x y z} :=
      fun z hz => ⟨hz.1, hxy₂.trans hz.2⟩
    refine ih _ (Set.ncard_lt_ncard ⟨hsub, fun hsup => ?_⟩
      ((hE.finite_setOf_mem hQ.toIsActing x).subset fun z hz => hz.1)) hcc₂ hc₂ hb₂ rfl
    exact (hsup ⟨hy₂, hxy₂⟩).2.ne_right rfl

/-- The corners of a region at one point are related. -/
theorem rel_at_point (hR : IsRegion Q S R) (c d : {c : P × P // IsCorner Q E c})
    (hc : CornerIn Q E R c.1) (hd : CornerIn Q E R d.1) (hx : c.1.1 = d.1.1) : r.r c d := by
  obtain ⟨⟨x, y⟩, hcc⟩ := c
  obtain ⟨⟨x', y'⟩, hdd⟩ := d
  simp only at hx hc hd
  subst hx
  rcases eq_or_ne y y' with rfl | hne
  · exact r.refl' _
  rcases between_total (hE.ne x y hcc.1) hne (hE.ne x y' hdd.1) with h | h
  · exact rel_of_between hQ hS hE hSE r hturn hrev hR hdd hd hcc hc h
  · exact r.symm' (rel_of_between hQ hS hE hSE r hturn hrev hR hcc hc hdd hd h.rotate.rotate)

omit hrev in
/-- A chord of a region joins related corners of the region at its ends. -/
theorem exists_rel_of_chord (hR : IsRegion Q S R) {u v z : P} (huv : s(u, v) ∈ E) (hu : u ∈ R)
    (hv : v ∈ R) (hz : z ∈ R) (hzuv : Between u z v) :
    ∃ c d : {c : P × P // IsCorner Q E c}, CornerIn Q E R c.1 ∧ CornerIn Q E R d.1 ∧
      c.1.1 = u ∧ d.1.1 = v ∧ r.r c d := by
  have hc :=
    cornerIn_of_between hQ hS hE.toIsSystem hE.hasBoundary hSE hR huv hu hv hz hzuv
  have hcu : IsCorner Q E (u, v) := hc.1
  obtain ⟨c', hc'⟩ := exists_turn_to hQ.toIsActing hE.toIsSystem hE.hasBoundary hcu
  obtain ⟨R₃, hR₃, hc₃⟩ :=
      exists_cornerIn hQ hS hE.toIsSystem hE.hasBoundary hSE (Turn.isCorner_left hE.toIsSystem hc')
  have heq₃ : R₃ = R :=
    CornerIn.unique hQ hE.toIsSystem hE.hasBoundary hR₃ hR
        (CornerIn.turn hQ hS hE.toIsSystem hE.hasBoundary hSE hR₃ hc₃ hc') hc
  exact ⟨⟨_, hcu⟩, ⟨c', Turn.isCorner_left hE.toIsSystem hc'⟩, hc, heq₃ ▸ hc₃, rfl, hc'.1.symm,
    r.symm' (hturn ⟨c', Turn.isCorner_left hE.toIsSystem hc'⟩ ⟨_, hcu⟩ hc')⟩

/-- The corners inside one region are related. -/
theorem rel_in_region (hR : IsRegion Q S R) (c d : {c : P × P // IsCorner Q E c})
    (hc : CornerIn Q E R c.1) (hd : CornerIn Q E R d.1) : r.r c d := by
  obtain ⟨w, hw⟩ := exists_isBefore hQ.toIsActing hE.toIsSystem hE.hasBoundary c.2
  suffices key : ∀ p, Relation.ReflTransGen (fun u v => s(u, v) ∈ {e ∈ E | ∀ z ∈ e, z ∈ R})
      c.1.1 p → ∃ e : {c : P × P // IsCorner Q E c}, CornerIn Q E R e.1 ∧ e.1.1 = p ∧ r.r c e by
    obtain ⟨e, he, hep, hce⟩ := key _ ((hR.isPolygonal_inter hQ hS hE hSE).reflTransGen_chord
      (hR.isActing hQ.toIsActing) hc.2.1 hd.2.1)
    exact r.trans' hce (rel_at_point hQ hS hE hSE r hturn hrev hR e d he hd hep)
  intro p hp
  induction hp with
  | refl => exact ⟨c, hc, rfl, r.refl' _⟩
  | @tail u v _ huv ih =>
    obtain ⟨e, he, heu, hce⟩ := ih
    have hu := huv.2 u (Sym2.mem_mk_left u v)
    have hv := huv.2 v (Sym2.mem_mk_right u v)
    have hne := hE.ne u v huv.1
    obtain ⟨z, hz, hzu, hzv⟩ : ∃ z ∈ R, z ≠ u ∧ z ≠ v := by
      by_contra hcon
      push Not at hcon
      have two : ∀ a ∈ R, a = u ∨ a = v := fun a ha => (eq_or_ne a u).imp_right (hcon a ha)
      have h1 := hw.2.2.1
      rcases two _ hc.2.1 with e₁ | e₁ <;> rcases two _ hc.2.2.1 with e₂ | e₂ <;>
        rcases two _ (hc.2.2.2 w hw) with e₃ | e₃ <;>
        first | exact h1.ne_left (e₁.trans e₃.symm) | exact h1.ne_right (e₃.trans e₂.symm) |
          exact h1.ne_outer (e₁.trans e₂.symm)
    rcases between_total hzu.symm hzv hne with h | h
    · obtain ⟨e₁, e₂, h₁, h₂, he₁, he₂, h₁₂⟩ :=
        exists_rel_of_chord hQ hS hE hSE r hturn hR huv.1 hu hv hz h
      exact ⟨e₂, h₂, he₂, r.trans' hce (r.trans'
        (rel_at_point hQ hS hE hSE r hturn hrev hR e e₁ he h₁ (heu.trans he₁.symm)) h₁₂)⟩
    · obtain ⟨e₁, e₂, h₁, h₂, he₁, he₂, h₁₂⟩ :=
        exists_rel_of_chord hQ hS hE hSE r hturn hR (Sym2.eq_swap ▸ huv.1) hv hu hz h
      exact ⟨e₁, h₁, he₁, r.trans' hce (r.trans'
        (rel_at_point hQ hS hE hSE r hturn hrev hR e e₂ he h₂ (heu.trans he₂.symm))
          (r.symm' h₁₂))⟩

/-- If the regions of `S` form one orbit, all corners are related. -/
theorem rel_of_singleOrbit (hsmul : ∀ c d, CornerRel H Q E c d → r.r c d)
    (horb : ∀ R R', IsRegion Q S R → IsRegion Q S R' → ∃ g ∈ H, (g • ·) '' R = R')
    (c d : {c : P × P // IsCorner Q E c}) : r.r c d := by
  obtain ⟨R₁, hR₁, hc⟩ := exists_cornerIn hQ hS hE.toIsSystem hE.hasBoundary hSE c.2
  obtain ⟨R₂, hR₂, hd⟩ := exists_cornerIn hQ hS hE.toIsSystem hE.hasBoundary hSE d.2
  obtain ⟨g, hg, hgR⟩ := horb R₁ R₂ hR₁ hR₂
  have hgc : CornerIn Q E R₂ (g • c.1.1, g • c.1.2) :=
    hgR ▸ CornerIn.smul hQ hE.toIsSystem hc hg
  exact r.trans' (hsmul c ⟨_, hgc.1⟩ ⟨g, hg, rfl⟩)
    (rel_in_region hQ hS hE hSE r hturn hrev hR₂ ⟨_, hgc.1⟩ d hgc hd)

end

end StableMappingClass.Chord
