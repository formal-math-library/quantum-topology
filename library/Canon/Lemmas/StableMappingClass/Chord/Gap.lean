/-
The regions of a chord system read at the gaps between consecutive chords at a point.
-/
import Canon.Lemmas.StableMappingClass.Chord.Basic

/-!
# Regions at gaps

At a point `x` of a chord surface the chords of a system `E` are linearly ordered by their other
ends, `y` before `z` if `Between x y z`.  A gap is given by the set `A` of the ends below it; the
region at the gap consists of the points of that wedge which no chord separates from `x`.  Regions
are determined by any three of their points.

## Main results

* `StableMappingClass.Chord.isRegion_gapRegion`
* `StableMappingClass.Chord.IsRegion.eq_of_linked`, `StableMappingClass.Chord.IsRegion.eq_of_three`
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {E E' : Set (Sym2 P)} {R R' : Set P} {x y : P} {A : Set P}

/-- No chord of `E` separates two points of `S`. -/
def IsUnseparated (E : Set (Sym2 P)) (S : Set P) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ E, ¬Crosses c s(a, b)

/-- A region is unseparated. -/
theorem IsRegion.isUnseparated (h : IsRegion Q E R) : IsUnseparated E R :=
  h.1.2

/-- A region consists of points of the surface. -/
theorem IsRegion.subset (h : IsRegion Q E R) : R ⊆ Q :=
  h.1.1

/-- A region contains every point unseparated from all of it. -/
theorem IsRegion.mem_of_forall (h : IsRegion Q E R) {z : P} (hz : z ∈ Q)
    (hs : ∀ a ∈ R, ∀ c ∈ E, ¬Crosses c s(a, z)) : z ∈ R := by
  refine h.2 ⟨Set.insert_subset hz h.1.1, ?_⟩ (Set.subset_insert z R) (Set.mem_insert z R)
  rintro a (rfl | ha) b (rfl | hb) c hc
  · induction c using Sym2.ind with
    | h u v => rw [crosses_mk]; grind [Linked, Between]
  · intro hcr
    rw [Sym2.eq_swap] at hcr
    exact hs b hb c hc hcr
  · exact hs a ha c hc
  · exact h.1.2 a ha b hb c hc

/-- Two regions neither of which a chord separates from the other are equal. -/
theorem IsRegion.eq_of_forall (h : IsRegion Q E R) (h' : IsRegion Q E R')
    (hs : ∀ a ∈ R, ∀ b ∈ R', ∀ u v, s(u, v) ∈ E → ¬Linked u v a b) : R = R' := by
  refine Set.Subset.antisymm (fun a ha => h'.mem_of_forall (h.subset ha) fun b hb c hc => ?_)
    fun b hb => h.mem_of_forall (h'.subset hb) fun a ha c hc => ?_
  · induction c using Sym2.ind with
    | h u v => rw [crosses_mk, linked_swap_right]; exact hs a ha b hb u v hc
  · induction c using Sym2.ind with
    | h u v => rw [crosses_mk]; exact hs a ha b hb u v hc

/-- A chord that separates no two points of an unseparated set. -/
theorem IsUnseparated.not_linked (h : IsUnseparated E R) {a b u v : P} (ha : a ∈ R) (hb : b ∈ R)
    (hc : s(u, v) ∈ E) : ¬Linked u v a b :=
  fun hl => h a ha b hb _ hc (crosses_mk.mpr hl)

/-- A chord separating a point from another separates it from a third one on the far side. -/
theorem linked_or_linked {u v p q w : P} (h : Linked u v p q) (hu : w ≠ u) (hv : w ≠ v) :
    Linked u v p w ∨ Linked u v q w := by
  grind [Linked, Between]

/-- Two regions with three common points are equal. -/
theorem IsRegion.eq_of_three (h : IsRegion Q E R) (h' : IsRegion Q E R') {a b c : P}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (ha' : a ∈ R') (hb' : b ∈ R') (hc' : c ∈ R') : R = R' := by
  refine h.eq_of_forall h' fun p hp q hq u v huv hl => ?_
  have key : ∀ w ∈ R, w ∈ R' → w = u ∨ w = v := by
    intro w hw hw'
    by_contra hcon
    rw [not_or] at hcon
    rcases linked_or_linked hl hcon.1 hcon.2 with k | k
    · exact h.isUnseparated.not_linked hp hw huv k
    · exact h'.isUnseparated.not_linked hq hw' huv k
  rcases key a ha ha' with rfl | rfl <;> rcases key b hb hb' with rfl | rfl <;>
    rcases key c hc hc' with rfl | rfl <;> first | exact hab rfl | exact hbc rfl | exact hac rfl

/-- Two regions sharing the ends of a chord that is not in the system are equal. -/
theorem IsRegion.eq_of_pair (h : IsRegion Q E R) (h' : IsRegion Q E R') (hne : x ≠ y)
    (hx : x ∈ R) (hy : y ∈ R) (hx' : x ∈ R') (hy' : y ∈ R') (hxy : s(x, y) ∉ E) : R = R' := by
  refine h.eq_of_forall h' fun p hp q hq u v huv hl => ?_
  have key : ∀ w ∈ R, w ∈ R' → w = u ∨ w = v := by
    intro w hw hw'
    by_contra hcon
    rw [not_or] at hcon
    rcases linked_or_linked hl hcon.1 hcon.2 with k | k
    · exact h.isUnseparated.not_linked hp hw huv k
    · exact h'.isUnseparated.not_linked hq hw' huv k
  rcases key x hx hx' with rfl | rfl <;> rcases key y hy hy' with rfl | rfl
  exacts [hne rfl, hxy huv, hxy (Sym2.eq_swap ▸ huv), hne rfl]

/-- Two regions on the same side of a common chord are equal. -/
theorem IsRegion.eq_of_side (h : IsRegion Q E R) (h' : IsRegion Q E R') (hne : x ≠ y)
    (hx : x ∈ R) (hy : y ∈ R) (hx' : x ∈ R') (hy' : y ∈ R')
    (hs : ∀ z ∈ R, ¬Between x y z) (hs' : ∀ z ∈ R', ¬Between x y z) : R = R' := by
  refine h.eq_of_forall h' fun p hp q hq u v huv hl => ?_
  have key : ∀ w ∈ R, w ∈ R' → w = u ∨ w = v := by
    intro w hw hw'
    by_contra hcon
    rw [not_or] at hcon
    rcases linked_or_linked hl hcon.1 hcon.2 with k | k
    · exact h.isUnseparated.not_linked hp hw huv k
    · exact h'.isUnseparated.not_linked hq hw' huv k
  have := hs p hp
  have := hs' q hq
  rcases key x hx hx' with rfl | rfl <;> rcases key y hy hy' with rfl | rfl <;>
    grind [Linked, Between]

/-- Regions containing crossing chords are equal. -/
theorem IsRegion.eq_of_linked (h : IsRegion Q E R) (h' : IsRegion Q E R') {a b c d : P}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R') (hd : d ∈ R') (hl : Linked a b c d) : R = R' := by
  refine h.eq_of_forall h' fun p hp q hq u v huv hpq => ?_
  have h1 := h.isUnseparated.not_linked ha hp huv
  have h2 := h.isUnseparated.not_linked hb hp huv
  have h3 := h'.isUnseparated.not_linked hc hq huv
  have h4 := h'.isUnseparated.not_linked hd hq huv
  grind (splits := 40) [Linked, Between]

/-- The translate of a region is a region. -/
theorem IsRegion.smul (hA : IsActing H Q) (hE : IsSystem H Q E) (h : IsRegion Q E R) {g : π}
    (hg : g ∈ H) : IsRegion Q E ((g • ·) '' R) := by
  have key : ∀ {k : π}, k ∈ H → ∀ {S : Set P}, (S ⊆ Q ∧ IsUnseparated E S) →
      ((k • ·) '' S ⊆ Q ∧ IsUnseparated E ((k • ·) '' S)) := by
    intro k hk S hS
    refine ⟨Set.image_subset_iff.2 fun a ha => hA.smul_mem k hk a (hS.1 ha), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ c hc hcr
    induction c using Sym2.ind with
    | h u v =>
      have hu := hE.mem u v hc
      have hv := hE.mem_right hc
      have hc' := hE.translate_mem _ (H.inv_mem hk) _ hc
      rw [translate_mk] at hc'
      refine hS.2.not_linked ha hb hc' ?_
      rw [← hA.linked_smul_iff hk (hA.smul_mem _ (H.inv_mem hk) u hu)
        (hA.smul_mem _ (H.inv_mem hk) v hv) (hS.1 ha) (hS.1 hb), smul_inv_smul, smul_inv_smul]
      exact crosses_mk.mp hcr
  refine ⟨key hg h.1, fun S hS hsub z hz => ?_⟩
  have := h.2 (key (H.inv_mem hg) hS) (fun a ha => ⟨g • a, hsub ⟨a, ha, rfl⟩, inv_smul_smul g a⟩)
    ⟨z, hz, rfl⟩
  exact ⟨g⁻¹ • z, this, smul_inv_smul g z⟩

/-- The points of the wedge at `x` above `A` and below the other ends that no chord separates from
`x`. -/
def gapRegion (Q : Set P) (E : Set (Sym2 P)) (x : P) (A : Set P) : Set P :=
  {z | z ∈ Q ∧ (∀ y, s(x, y) ∈ E → (y ∈ A → ¬Between x z y) ∧ (y ∉ A → ¬Between x y z)) ∧
    ∀ c ∈ E, ¬Crosses c s(x, z)}

/-- The base point of a gap is in its region. -/
theorem self_mem_gapRegion (hx : x ∈ Q) : x ∈ gapRegion Q E x A := by
  refine ⟨hx, fun y _ => ⟨fun _ => by grind [Between], fun _ => by grind [Between]⟩, fun c _ => ?_⟩
  induction c using Sym2.ind with
  | h u v => rw [crosses_mk]; grind [Linked, Between]

/-- The region at a gap is unseparated. -/
theorem isUnseparated_gapRegion : IsUnseparated E (gapRegion Q E x A) := by
  rintro a ⟨-, ha, ha'⟩ b ⟨-, hb, hb'⟩ c hc
  induction c using Sym2.ind with
  | h u v =>
    rw [crosses_mk]
    have h1 : ¬Linked u v x a := fun h => ha' _ hc (crosses_mk.mpr h)
    have h2 : ¬Linked u v x b := fun h => hb' _ hc (crosses_mk.mpr h)
    intro hl
    by_cases hu : x = u
    · subst hu
      have := ha v hc
      have := hb v hc
      grind [Linked, Between]
    by_cases hv : x = v
    · subst hv
      have := ha u (Sym2.eq_swap ▸ hc)
      have := hb u (Sym2.eq_swap ▸ hc)
      grind [Linked, Between]
    rcases linked_or_linked hl hu hv with k | k
    exacts [h1 (linked_swap_right.mp k), h2 (linked_swap_right.mp k)]

/-- An end of a chord at `x` next to the gap is in the region. -/
theorem mem_gapRegion_of_chord (hE : IsSystem H Q E) (hxy : s(x, y) ∈ E)
    (h : ∀ y', s(x, y') ∈ E → (y' ∈ A → ¬Between x y y') ∧ (y' ∉ A → ¬Between x y' y)) :
    y ∈ gapRegion Q E x A :=
  ⟨hE.mem_right hxy, h, fun _ hc => hE.not_crosses _ hc _ hxy⟩

/-- A first element of a finite nonempty set of points, seen from `x`. -/
theorem exists_first {S : Set P} (hS : S.Finite) (hne : S.Nonempty) (x : P) :
    ∃ y ∈ S, ∀ z ∈ S, ¬Between x z y := by
  obtain ⟨y, hy, hmin⟩ := hS.exists_minimalFor (fun y => {z ∈ S | Between x z y}) S hne
  refine ⟨y, hy, fun z hz hzy => ?_⟩
  have hsub : {w ∈ S | Between x w z} ⊆ {w ∈ S | Between x w y} := fun w hw =>
    ⟨hw.1, hw.2.trans hzy⟩
  exact (hmin hz hsub ⟨hz, hzy⟩).2.ne_right rfl

/-- A last element of a finite nonempty set of points, seen from `x`. -/
theorem exists_last_seen {S : Set P} (hS : S.Finite) (hne : S.Nonempty) (x : P) :
    ∃ y ∈ S, ∀ z ∈ S, ¬Between x y z := by
  obtain ⟨y, hy, hmin⟩ := hS.exists_minimalFor (fun y => {z ∈ S | Between x y z}) S hne
  refine ⟨y, hy, fun z hz hzy => ?_⟩
  have hsub : {w ∈ S | Between x z w} ⊆ {w ∈ S | Between x y w} := fun w hw =>
    ⟨hw.1, hzy.trans hw.2⟩
  exact (hmin hz hsub ⟨hz, hzy⟩).2.ne_right rfl

/-- The chords of the system are essential. -/
def IsEssentialSystem (Q : Set P) (E : Set (Sym2 P)) : Prop :=
  ∀ c ∈ E, IsEssential Q c

section Gap

variable (hS : IsSurface H Q) (hE : IsSystem H Q E) (hes : IsEssentialSystem Q E) (hx : x ∈ Q)
variable (hA : ∀ y ∈ A, ∀ y', s(x, y') ∈ E → Between x y' y → y' ∈ A)
variable (hthree : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ x ∧ b ≠ x ∧ a ≠ b)

include hS hE hes hx hA hthree

/-- The region at a gap holds two further points, one bounding it from below or the successor of
`x`, one from above or the predecessor of `x`. -/
theorem exists_bounds : ∃ a ∈ gapRegion Q E x A, ∃ b ∈ gapRegion Q E x A,
    Between x a b ∧ (∀ y, s(x, y) ∈ E → y ∈ A → ¬Between x a y) ∧
      (∀ y, s(x, y) ∈ E → y ∉ A → ¬Between x y b) := by
  have hfin : {y | s(x, y) ∈ E}.Finite := hE.finite_setOf_mem hS.toIsActing x
  obtain ⟨P₀, hP₀⟩ := hS.exists_polygonal
  obtain ⟨a₀, ha₀, b₀, hb₀, hax, hbx, hab⟩ := hthree
  obtain ⟨n, hn, -⟩ := hP₀.exists_next x hx a₀ ha₀ hax
  obtain ⟨p, hp, -⟩ := hP₀.exists_prev x hx a₀ ha₀ hax
  have hnp : n ≠ p := fun e => by
    have := hn.2.2.2 a₀ ha₀
    have := hp.2.2.2 a₀ ha₀
    have := hn.2.2.2 b₀ hb₀
    have := hp.2.2.2 b₀ hb₀
    have := hn.2.2.1
    subst e
    grind [Between]
  have nmin : ∀ z ∈ Q, ¬Between x z n := hn.2.2.2
  have pmax : ∀ z ∈ Q, ¬Between x p z := fun z hz h => hp.2.2.2 z hz h.rotate
  have hin : ∀ y, s(x, y) ∈ E → Between x n y ∧ Between x y p := by
    intro y hy
    have hyQ := hE.mem_right hy
    have hne := hE.ne x y hy
    obtain ⟨z, hz, hxzy⟩ := hes _ hy x y rfl
    obtain ⟨w, hw, hyw⟩ := hes _ hy y x Sym2.eq_swap
    have := nmin y hyQ
    have := pmax y hyQ
    have := nmin z hz
    have := pmax w hw
    have := hn.2.2.1
    have := hp.2.2.1
    constructor <;> grind [Between]
  have hncross : ∀ c ∈ E, ¬Crosses c s(x, n) := fun c hc => by
    induction c using Sym2.ind with
    | h u v => exact fun h => hn.not_crosses (hE.mem u v hc) (hE.mem_right hc) (crosses_comm.mp h)
  have hpcross : ∀ c ∈ E, ¬Crosses c s(x, p) := fun c hc => by
    induction c using Sym2.ind with
    | h u v =>
      intro h
      rw [Sym2.eq_swap (a := x)] at h
      exact hp.not_crosses (hE.mem u v hc) (hE.mem_right hc) (crosses_comm.mp h)
  have hlo : ∃ a ∈ gapRegion Q E x A, a ≠ x ∧ (a ∈ A ∧ s(x, a) ∈ E ∨ a = n) ∧
      ∀ y, s(x, y) ∈ E → y ∈ A → ¬Between x a y := by
    by_cases hne : ({y | s(x, y) ∈ E} ∩ A).Nonempty
    · obtain ⟨a, ha, hmax⟩ := exists_last_seen (hfin.inter_of_left A) hne x
      refine ⟨a, mem_gapRegion_of_chord hE ha.1 fun y' hy' => ⟨fun h => hmax y' ⟨hy', h⟩,
        fun h h' => h (hA a ha.2 y' hy' h')⟩, (hE.ne x a ha.1).symm, Or.inl ⟨ha.2, ha.1⟩,
        fun y hy h => hmax y ⟨hy, h⟩⟩
    · refine ⟨n, ⟨hn.2.1, fun y hy => ⟨fun h => absurd ⟨y, hy, h⟩ hne, fun _ h => ?_⟩, hncross⟩,
        hn.2.2.1.symm, Or.inr rfl, fun y hy h => absurd ⟨y, hy, h⟩ hne⟩
      have := (hin y hy).1
      grind [Between]
  have hhi : ∃ b ∈ gapRegion Q E x A, b ≠ x ∧ (b ∉ A ∧ s(x, b) ∈ E ∨ b = p) ∧
      ∀ y, s(x, y) ∈ E → y ∉ A → ¬Between x y b := by
    by_cases hne : ({y | s(x, y) ∈ E} ∩ Aᶜ).Nonempty
    · obtain ⟨b, hb, hmin⟩ := exists_first (hfin.inter_of_left Aᶜ) hne x
      refine ⟨b, mem_gapRegion_of_chord hE hb.1 fun y' hy' => ⟨fun h h' => hb.2 (hA y' h b hb.1 h'),
        fun h => hmin y' ⟨hy', h⟩⟩, (hE.ne x b hb.1).symm, Or.inl ⟨hb.2, hb.1⟩,
        fun y hy h => hmin y ⟨hy, h⟩⟩
    · refine ⟨p, ⟨hp.1, fun y hy => ⟨fun _ h => ?_, fun h => absurd ⟨y, hy, h⟩ hne⟩, hpcross⟩,
        hp.2.2.1, Or.inr rfl, fun y hy h => absurd ⟨y, hy, h⟩ hne⟩
      exact pmax y (hE.mem_right hy) h
  obtain ⟨a, ha, hax', haA, ha'⟩ := hlo
  obtain ⟨b, hb, hbx', hbA, hb'⟩ := hhi
  refine ⟨a, ha, b, hb, ?_, ha', hb'⟩
  rcases haA with ⟨haA, haE⟩ | rfl <;> rcases hbA with ⟨hbA, hbE⟩ | rfl
  · rcases between_total hax'.symm (fun e : a = b => hbA (e ▸ haA)) hbx'.symm with k | k
    · exact k
    · exact absurd (hA a haA b hbE k.rotate.rotate) hbA
  · exact (hin a haE).2
  · exact (hin b hbE).1
  · rcases between_total hax'.symm hnp hbx'.symm with k | k
    · exact k
    · exact absurd k.rotate.rotate (nmin _ hp.1)

/-- The region at a gap is a region. -/
theorem isRegion_gapRegion : IsRegion Q E (gapRegion Q E x A) := by
  refine ⟨⟨fun z hz => hz.1, isUnseparated_gapRegion⟩, fun S hSu hsub z hz => ?_⟩
  obtain ⟨a, ha, b, hb, hab, ha', hb'⟩ := exists_bounds hS hE hes hx hA hthree
  have hsep : ∀ c ∈ E, ¬Crosses c s(x, z) := hSu.2 x (hsub (self_mem_gapRegion hx)) z hz
  refine ⟨hSu.1 hz, fun y hy => ⟨fun hyA h => ?_, fun hyA h => ?_⟩, hsep⟩
  · refine hSu.2 z hz b (hsub hb) _ hy (crosses_mk.mpr ?_)
    have := ha' y hy hyA
    grind [Linked, Between]
  · refine hSu.2 z hz a (hsub ha) _ hy (crosses_mk.mpr ?_)
    have := hb' y hy hyA
    grind [Linked, Between]

end Gap

end StableMappingClass.Chord
