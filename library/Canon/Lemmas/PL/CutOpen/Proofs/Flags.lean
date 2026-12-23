/-
Triangulated surfaces cut open.
-/
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Manifold
import Canon.Lemmas.PL.CutOpen.Basic

/-!
# Triangulated surfaces cut open

Let `T` be the triangles of a surface and `R` an open set of simplices.  The surface cut open along
the other simplices has a vertex for each side of a simplex, and its triangles are the flags of
sides.  It is a surface again.

## Main definitions

* `PL.IsOpenPart T R`: the set `R` of simplices is open.
* `PL.flags R`: the triangles of the surface cut open.

## Main results

* `PL.IsOpenPart.isSurface_flags`: they form a surface.
-/

open Set Canon.TriangleSurface

noncomputable section

namespace PL

variable {V : Type*} {R : Set (Finset V)} {a b c : Side R}

namespace Side

/-- A side of a larger face is a larger side. -/
theorem eq_of_card_le (h : a ≤ b) (hc : b.face.card ≤ a.face.card) : a = b :=
  eq_of_le h le_rfl (Finset.eq_of_subset_of_card_le h.1 hc)

theorem card_lt (h : a < b) : a.face.card < b.face.card :=
  lt_of_not_ge fun hc => h.ne (eq_of_card_le h.le hc)

/-- Comparable sides are ordered by the number of vertices. -/
theorem le_of_card_le (h : a ≤ b ∨ b ≤ a) (hc : a.face.card ≤ b.face.card) : a ≤ b :=
  h.elim id fun h => (eq_of_card_le h hc).ge

/-- Two sides below a third one are ordered as the faces. -/
theorem le_of_subset (ha : a ≤ c) (hb : b ≤ c) (h : a.face ⊆ b.face) : a ≤ b := by
  obtain ⟨t, ht⟩ := c.side_nonempty
  exact (le_iff (ha.2 ht) (hb.2 ht)).2 h

/-- A simplex of `R` on a side lies above it. -/
theorem exists_ge {t : Finset V} (ht : t ∈ a.side) : ∃ c, a ≤ c ∧ c.face = t := by
  obtain ⟨htR, hat⟩ := mem_and_subset ht
  exact ⟨of htR subset_rfl (a.face_nonempty.mono hat), (le_iff ht (mem_side_of _ _ _)).2 hat, rfl⟩

/-- Between a chain of sides and a side above it there are sides of every dimension. -/
theorem exists_between {s : Finset (Side R)} (hs : IsChain (· ≤ ·) (s : Set (Side R)))
    (hc : ∀ x ∈ s, x ≤ c) {k : ℕ} (hk : k ≠ 0) (hkc : k ≤ c.face.card)
    (hsk : ∀ x ∈ s, x.face.card ≤ k) : ∃ b ≤ c, b.face.card = k ∧ ∀ x ∈ s, x ≤ b := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨u, hu, rfl⟩ := Finset.exists_subset_card_eq hkc
    obtain ⟨b, hb, rfl⟩ := c.exists_le hu (Finset.card_ne_zero.1 hk)
    exact ⟨b, hb, rfl, by simp⟩
  · obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun x => x.face.card) hne
    obtain ⟨u, hmu, hu, rfl⟩ := Finset.exists_subsuperset_card_eq (hc m hm).1 (hsk m hm) hkc
    obtain ⟨b, hb, rfl⟩ := c.exists_le hu (Finset.card_ne_zero.1 hk)
    exact ⟨b, hb, rfl, fun x hx => (le_of_card_le (hs.total hx hm) (hmax x hx)).trans
      (le_of_subset (hc m hm) hb hmu)⟩

end Side

/-- The set `R` of simplices of the triangles `T` is open. -/
structure IsOpenPart (T : Finset (Finset V)) (R : Set (Finset V)) : Prop where
  nonempty_and : ∀ s ∈ R, s.Nonempty ∧ ∃ t ∈ T, s ⊆ t
  mem_of_subset : ∀ s ∈ R, ∀ t ∈ T, ∀ u ⊆ t, s ⊆ u → u ∈ R

variable {T : Finset (Finset V)}

/-- Every side is below a side of a triangle. -/
theorem IsOpenPart.exists_ge (h : IsOpenPart T R) (a : Side R) : ∃ c, a ≤ c ∧ c.face ∈ T := by
  obtain ⟨t, ht⟩ := a.side_nonempty
  obtain ⟨htR, hat⟩ := Side.mem_and_subset ht
  obtain ⟨-, u, hu, htu⟩ := h.nonempty_and t htR
  have huR := h.mem_of_subset t htR u hu u subset_rfl htu
  obtain ⟨c, hac, rfl⟩ := Side.exists_ge (a := a) (t := u)
    (Side.side_eq ht ▸ SameSide.of_subset htR huR hat htu)
  exact ⟨c, hac, hu⟩

/-- The numbers of vertices in a flag. -/
theorem IsOpenPart.card_face (h : IsOpenPart T R) (h3 : ∀ t ∈ T, t.card = 3) (hab : a < b)
    (hbc : b < c) : a.face.card = 1 ∧ b.face.card = 2 ∧ c.face.card = 3 := by
  obtain ⟨d, hcd, hd⟩ := h.exists_ge c
  have h1 := Side.card_lt hab
  have h2 := Side.card_lt hbc
  have h4 := Finset.card_le_card hcd.1
  have h5 := h3 _ hd
  have h6 := a.face_nonempty.card_pos
  omega

/-- A side of a triangle is the whole triangle. -/
theorem IsOpenPart.face_mem (h : IsOpenPart T R) (h3 : ∀ t ∈ T, t.card = 3)
    (ha : a.face.card = 3) : a.face ∈ T ∧ a.face ∈ R := by
  obtain ⟨t, ht⟩ := a.side_nonempty
  obtain ⟨htR, hat⟩ := Side.mem_and_subset ht
  obtain ⟨-, u, hu, htu⟩ := h.nonempty_and t htR
  obtain rfl := Finset.eq_of_subset_of_card_le (hat.trans htu) (by rw [h3 _ hu, ha])
  exact ⟨hu, Finset.Subset.antisymm htu hat ▸ htR⟩

variable [Fintype (Side R)]

open Classical in
variable (R) in
/-- The flags. -/
def flags : Finset (Finset (Side R)) :=
  Finset.univ.filter fun s => ∃ a b c, a < b ∧ b < c ∧ s = {a, b, c}

open Classical in
theorem mem_flags {s : Finset (Side R)} :
    s ∈ flags R ↔ ∃ a b c, a < b ∧ b < c ∧ s = {a, b, c} := by
  simp [flags]

/-- Every chain lies in a flag. -/
theorem IsOpenPart.exists_flag (h : IsOpenPart T R) (h3 : ∀ t ∈ T, t.card = 3)
    {s : Finset (Side R)} (hne : s.Nonempty) (hs : IsChain (· ≤ ·) (s : Set (Side R))) :
    ∃ t ∈ flags R, s ⊆ t := by
  classical
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun x => x.face.card) hne
  obtain ⟨c, hmc, hc⟩ := h.exists_ge m
  have hsc : ∀ x ∈ s, x ≤ c := fun x hx =>
    (Side.le_of_card_le (hs.total hx hm) (hmax x hx)).trans hmc
  have hc3 := h3 _ hc
  have hsub : ∀ k, IsChain (· ≤ ·) (↑(s.filter fun x => x.face.card ≤ k) : Set (Side R)) :=
    fun k => hs.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  obtain ⟨b, hbc, hb, hsb⟩ := Side.exists_between (c := c) (hsub 2)
    (fun x hx => hsc x (Finset.mem_filter.1 hx).1) two_ne_zero (by omega)
    fun x hx => (Finset.mem_filter.1 hx).2
  obtain ⟨a, hab, ha, hsa⟩ := Side.exists_between (c := b) (hsub 1)
    (fun x hx => hsb x (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1,
      (Finset.mem_filter.1 hx).2.trans one_le_two⟩)) one_ne_zero (by omega)
    fun x hx => (Finset.mem_filter.1 hx).2
  refine ⟨{a, b, c}, mem_flags.2 ⟨a, b, c, hab.lt_of_ne fun e => ?_, hbc.lt_of_ne fun e => ?_,
    rfl⟩, fun x hx => ?_⟩
  · rw [e] at ha
    omega
  · rw [e] at hb
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : x.face.card ≤ 1
    · exact .inl (Side.eq_of_card_le (hsa x (Finset.mem_filter.2 ⟨hx, h1⟩))
        (ha.trans_le x.face_nonempty.card_pos))
    by_cases h2 : x.face.card ≤ 2
    · exact .inr (.inl (Side.eq_of_card_le (hsb x (Finset.mem_filter.2 ⟨hx, h2⟩)) (by omega)))
    · exact .inr (.inr (Side.eq_of_card_le (hsc x hx) (by omega)))

open Classical in
/-- The elements of a flag are comparable and have one, two and three vertices. -/
theorem IsOpenPart.sum_flag (h : IsOpenPart T R) (h3 : ∀ t ∈ T, t.card = 3) {s : Finset (Side R)}
    (hs : s ∈ flags R) : s.card = 3 ∧ IsChain (· ≤ ·) (s : Set (Side R)) ∧
      ∑ x ∈ s, x.face.card = 6 := by
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := mem_flags.1 hs
  obtain ⟨h1, h2, h4⟩ := h.card_face h3 hab hbc
  refine ⟨Finset.card_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩, ?_, ?_⟩
  · have := hab.le.trans hbc.le
    simp only [Finset.coe_insert, Finset.coe_singleton]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) - <;> simp [hab.le, hbc.le, this]
  · rw [Finset.sum_insert (by simp [hab.ne, (hab.trans hbc).ne]), Finset.sum_pair hbc.ne, h1, h2,
      h4]
    rfl

open Classical in
/-- Each edge of the complex cut open lies in at most two triangles. -/
theorem IsOpenPart.degree_flags_le [DecidableEq V] (h : IsOpenPart T R) (hT : IsSurface T)
    {e : Finset (Side R)} (he : e ∈ edges (flags R)) : degree (flags R) e ≤ 2 := by
  obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 he
  obtain ⟨-, hsc, -⟩ := h.sum_flag hT.card_eq hs
  obtain ⟨p, q, hpq, rfl⟩ : ∃ p q, p < q ∧ e = {p, q} := by
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 he2
    rcases hsc.total (hes (Finset.mem_insert_self p _))
      (hes (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))) with h | h
    · exact ⟨p, q, h.lt_of_ne hpq, rfl⟩
    · exact ⟨q, p, h.lt_of_ne hpq.symm, Finset.pair_comm p q⟩
  -- the third vertices
  let Z : Set (Side R) := {z | z ∉ ({p, q} : Finset (Side R)) ∧ insert z {p, q} ∈ flags R}
  by_contra! hd
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.1 hd
  have hZ : ∀ s ∈ (flags R).filter ({p, q} ⊆ ·), ∃ z ∈ Z, insert z {p, q} = s := fun s hs => by
    obtain ⟨hs, hes⟩ := Finset.mem_filter.1 hs
    obtain ⟨z, hz, hzs⟩ := Finset.exists_eq_insert_iff.2 ⟨hes, by
      rw [he2, (h.sum_flag hT.card_eq hs).1]⟩
    exact ⟨z, ⟨hz, hzs ▸ hs⟩, hzs⟩
  obtain ⟨z₁, hz₁, rfl⟩ := hZ _ h₁
  obtain ⟨z₂, hz₂, rfl⟩ := hZ _ h₂
  obtain ⟨z₃, hz₃, rfl⟩ := hZ _ h₃
  have key : ∀ D : Finset (Finset V), D.card ≤ 2 → (∀ z ∈ Z, z.face ∈ D) → ¬ InjOn Side.face Z :=
    fun D hD hZD hi => hD.not_gt (Finset.two_lt_card_iff.2 ⟨_, _, _, hZD _ hz₁, hZD _ hz₂,
      hZD _ hz₃, fun e => h12 (by rw [hi hz₁ hz₂ e]), fun e => h13 (by rw [hi hz₁ hz₃ e]),
      fun e => h23 (by rw [hi hz₂ hz₃ e])⟩)
  have hZc : ∀ z ∈ Z, z.face.card + (p.face.card + q.face.card) = 6 ∧ (z ≤ p ∨ p ≤ z) ∧
      (z ≤ q ∨ q ≤ z) := fun z hz => by
    obtain ⟨-, hc, h6⟩ := h.sum_flag hT.card_eq hz.2
    rw [Finset.sum_insert hz.1, Finset.sum_pair hpq.ne] at h6
    exact ⟨h6, hc.total (by simp) (by simp), hc.total (by simp) (by simp)⟩
  have hpq' := Side.card_lt hpq
  have hp := p.face_nonempty.card_pos
  have hq : q.face.card ≤ 3 := by
    obtain ⟨d, hqd, hd⟩ := h.exists_ge q
    exact (Finset.card_le_card hqd.1).trans_eq (hT.card_eq _ hd)
  by_cases hq2 : q.face.card = 2
  · refine key (T.filter (q.face ⊆ ·)) ?_ (fun z hz => ?_) fun z hz z' _ e => ?_
    · obtain ⟨d, hqd, hd⟩ := h.exists_ge q
      exact hT.degree_le _ (mem_edges.2 ⟨hq2, _, hd, hqd.1⟩)
    · obtain ⟨h6, -, hzq⟩ := hZc z hz
      exact Finset.mem_filter.2 ⟨(h.face_mem hT.card_eq (by omega)).1,
        (Side.le_of_card_le hzq.symm (by omega)).1⟩
    · exact Side.eq_of_mem (h.face_mem hT.card_eq (by have := (hZc z hz).1; omega)).2 e
  have hZq : ∀ z ∈ Z, z ≤ q := fun z hz => by
    obtain ⟨h6, -, hzq⟩ := hZc z hz
    exact Side.le_of_card_le hzq (by omega)
  have hi : InjOn Side.face Z := fun z hz z' hz' e => Side.eq_of_le (hZq z hz) (hZq z' hz') e
  by_cases hp2 : p.face.card = 2
  · refine key (p.face.powersetCard 1) (by simp [hp2]) (fun z hz => ?_) hi
    obtain ⟨h6, hzp, -⟩ := hZc z hz
    exact Finset.mem_powersetCard.2 ⟨(Side.le_of_card_le hzp (by omega)).1, by omega⟩
  · refine key ((q.face \ p.face).image q.face.erase) (Finset.card_image_le.trans ?_)
      (fun z hz => ?_) hi
    · rw [Finset.card_sdiff_of_subset hpq.le.1]
      omega
    · obtain ⟨h6, hzp, -⟩ := hZc z hz
      obtain ⟨w, hwq, hwz⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show z.face.card < q.face.card by omega)
      refine Finset.mem_image.2 ⟨w, Finset.mem_sdiff.2 ⟨hwq, fun hw => hwz
        ((Side.le_of_card_le hzp.symm (by omega)).1 hw)⟩, ?_⟩
      refine (Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2 ⟨?_, (hZq z hz).1 hx⟩)
        (by rw [Finset.card_erase_of_mem hwq]; omega)).symm
      rintro rfl
      exact hwz hx

open Classical in
/-- Flags with two common elements are neighbours. -/
theorem adj_flags {s s' : Finset (Side R)} (hs : s ∈ flags R) (hs' : s' ∈ flags R) {x y : Side R}
    (hxy : x ≠ y) (hx : {x, y} ⊆ s) (hx' : {x, y} ⊆ s') : Adj (flags R) (x ∈ ·) s s' :=
  ⟨hs, hs', {x, y}, mem_edges.2 ⟨Finset.card_pair hxy, s, hs, hx⟩, Finset.mem_insert_self x _, hx,
    hx'⟩

open Classical in
/-- The triangles at a vertex are joined if the vertex lies over a vertex. -/
theorem IsOpenPart.reflTransGen_flags [DecidableEq V] (h : IsOpenPart T R) (hT : IsSurface T)
    {b' c' : Side R} (hab : a < b) (hbc : b < c) (hab' : a < b') (hbc' : b' < c') :
    Relation.ReflTransGen (Adj (flags R) (a ∈ ·)) {a, b, c} {a, b', c'} := by
  obtain ⟨ha, hb, hc⟩ := h.card_face hT.card_eq hab hbc
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 ha
  have hmem : ∀ {b₁ c₁ : Side R}, a < b₁ → b₁ < c₁ → {a, b₁, c₁} ∈ flags R :=
    fun h₁ h₂ => mem_flags.2 ⟨_, _, _, h₁, h₂, rfl⟩
  -- a triangle whose flags are joined to the first one
  let Q : Finset V → Prop := fun t => ∀ b₁ c₁, a < b₁ → b₁ < c₁ → c₁.face = t →
    Relation.ReflTransGen (Adj (flags R) (a ∈ ·)) {a, b, c} {a, b₁, c₁}
  have hchange : ∀ {b₁ b₂ c₁ : Side R}, a < b₁ → b₁ < c₁ → a < b₂ → b₂ < c₁ →
      Adj (flags R) (a ∈ ·) {a, b₁, c₁} {a, b₂, c₁} := fun h₁ h₂ h₃ h₄ =>
    adj_flags (hmem h₁ h₂) (hmem h₃ h₄) (h₁.trans h₂).ne (by simp [Finset.insert_subset_iff])
      (by simp [Finset.insert_subset_iff])
  have hstep : ∀ e ∈ R, e.card = 2 → a.face ⊆ e → ∀ t₁ ∈ a.side, t₁ ∈ T → e ⊆ t₁ → Q t₁ →
      ∀ t₂, e ⊆ t₂ → Q t₂ := by
    intro e he he2 hae t₁ ht₁a ht₁ het₁ hQ t₂ het₂ b₂ c₂ h₁ h₂ hc₂
    obtain ⟨c₁, hac₁, rfl⟩ := Side.exists_ge ht₁a
    have hea : e ∈ a.side := by
      rw [Side.side_eq ht₁a]
      exact (SameSide.of_subset he (Side.mem_and_subset ht₁a).1 hae het₁).symm
    obtain ⟨d, had, rfl⟩ := Side.exists_ge hea
    have hle : ∀ {c₃ : Side R}, c₃.face.card = 3 → d.face ⊆ c₃.face → d < c₃ := fun {c₃} h3 hd => by
      have hR := (h.face_mem hT.card_eq h3).2
      have := Side.face_mem_side hR
      refine ((Side.le_iff ?_ this).2 hd).lt_of_ne fun e => ?_
      · rw [Side.side_eq (Side.face_mem_side he)]
        exact SameSide.of_subset he hR subset_rfl hd
      · rw [e] at he2
        omega
    have had' : a < d := had.lt_of_ne fun e => by
      rw [e] at ha
      omega
    have hd₁ := hle (hT.card_eq _ ht₁) het₁
    have hd₂ := hle (h.card_face hT.card_eq h₁ h₂).2.2 (hc₂ ▸ het₂)
    refine ((hQ d c₁ had' hd₁ rfl).tail
      (adj_flags (hmem had' hd₁) (hmem had' hd₂) had'.ne ?_ ?_)).tail (hchange had' hd₂ h₁ h₂) <;>
      simp [Finset.insert_subset_iff]
  have hT' : ∀ {u t : Finset V}, u ∈ a.side → t ∈ T → u ⊆ t → t ∈ R ∧ t ∈ a.side := by
    intro u t hu ht hut
    obtain ⟨huR, hau⟩ := Side.mem_and_subset hu
    have htR := h.mem_of_subset u huR t ht t subset_rfl hut
    exact ⟨htR, Side.side_eq hu ▸ SameSide.of_subset huR htR hau hut⟩
  let J : Finset V → Prop := fun u => u ∈ a.side ∧ ∀ t ∈ T, u ⊆ t → Q t
  have hJ : ∀ {t u}, SameSide R a.face t u → (J t ↔ J u) := by
    intro t u htu
    induction htu with
    | rel t u htu =>
      obtain ⟨htR, huR, hat, htu⟩ := htu
      have hs : SameSide R a.face t u := .of_subset htR huR hat htu
      refine ⟨fun ⟨ht, H⟩ => ⟨Side.side_eq ht ▸ hs, fun t' ht' hut' => H t' ht' (htu.trans hut')⟩,
        fun ⟨hu, H⟩ => ⟨Side.side_eq hu ▸ hs.symm, fun t₂ ht₂ htt₂ => ?_⟩⟩
      obtain ⟨-, t₁, ht₁, hut₁⟩ := h.nonempty_and u huR
      have hQ := H t₁ ht₁ hut₁
      have ht₁a := (hT' hu ht₁ hut₁).2
      have h1 := (Finset.card_le_card hat).trans' ha.ge
      have h3 := (Finset.card_le_card htt₂).trans_eq (hT.card_eq _ ht₂)
      rcases (by omega : t.card = 1 ∨ t.card = 2 ∨ t.card = 3) with h1 | h2 | h3
      · obtain rfl := Finset.eq_of_subset_of_card_le hat (by omega)
        have hv₁ : v ∈ t₁ := htu.trans hut₁ (hv ▸ Finset.mem_singleton_self v)
        have hv₂ : v ∈ t₂ := htt₂ (hv ▸ Finset.mem_singleton_self v)
        have := hT.star_connected v t₁ ht₁ hv₁ t₂ ht₂ hv₂
        suffices H' : t₂ ∈ a.side ∧ Q t₂ from H'.2
        clear htt₂ hv₂ ht₂ h3
        induction this with
        | refl => exact ⟨ht₁a, hQ⟩
        | @tail t₃ t₄ _ h34 ih =>
          obtain ⟨h₃, h₄, e, he, hve, he3, he4⟩ := h34
          have hae : a.face ⊆ e := hv ▸ Finset.singleton_subset_iff.2 hve
          have heR := h.mem_of_subset _ htR t₃ h₃ e he3 hae
          refine ⟨(hT' ?_ h₄ he4).2, hstep e heR (mem_edges.1 he).1 hae t₃ ih.1 h₃ he3 ih.2 t₄ he4⟩
          rw [Side.side_eq ih.1]
          exact (SameSide.of_subset heR (Side.mem_and_subset ih.1).1 hae he3).symm
      · exact hstep t htR h2 hat t₁ ht₁a ht₁ (htu.trans hut₁) hQ t₂ htt₂
      · obtain rfl := Finset.eq_of_subset_of_card_le htt₂ (by rw [hT.card_eq _ ht₂, h3])
        obtain rfl := Finset.eq_of_subset_of_card_le (htu.trans hut₁)
          (by rw [hT.card_eq _ ht₁, h3])
        exact hQ
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hside : ∀ {b₁ c₁ : Side R}, a < b₁ → b₁ < c₁ → c₁.face ∈ T ∧ c₁.face ∈ a.side :=
    fun h₁ h₂ => by
      obtain ⟨hcT, hcR⟩ := h.face_mem hT.card_eq (h.card_face hT.card_eq h₁ h₂).2.2
      exact ⟨hcT, (h₁.trans h₂).le.2 (Side.face_mem_side hcR)⟩
  have h₁ := hside hab hbc
  have h₂ := hside hab' hbc'
  have hJc : J c.face := ⟨h₁.2, fun t ht hct b₁ c₁ hb₁ hc₁ hc₁t => by
    obtain rfl := Finset.eq_of_subset_of_card_le hct (by rw [hT.card_eq _ ht, hc])
    obtain rfl := Side.eq_of_mem (Side.mem_and_subset h₁.2).1 hc₁t.symm
    exact .single (hchange hab hbc hb₁ hc₁)⟩
  exact ((hJ ((Side.side_eq h₁.2).subset h₂.2)).1 hJc).2 _ h₂.1 subset_rfl b' c' hab' hbc' rfl

open Classical in
/-- **A surface cut open is a surface.** -/
theorem IsOpenPart.isSurface_flags [DecidableEq V] (h : IsOpenPart T R) (hT : IsSurface T) :
    IsSurface (flags R) where
  card_eq t ht := (h.sum_flag hT.card_eq ht).1
  degree_le e he := h.degree_flags_le hT he
  star_connected x s hs hx s' hs' hx' := by
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := mem_flags.1 hs
    obtain ⟨a', b', c', hab', hbc', rfl⟩ := mem_flags.1 hs'
    obtain ⟨ha, hb, hc⟩ := h.card_face hT.card_eq hab hbc
    obtain ⟨ha', hb', hc'⟩ := h.card_face hT.card_eq hab' hbc'
    have hmem : ∀ {a₁ b₁ c₁ : Side R}, a₁ < b₁ → b₁ < c₁ → {a₁, b₁, c₁} ∈ flags R :=
      fun h₁ h₂ => mem_flags.2 ⟨_, _, _, h₁, h₂, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl <;> try omega
    · exact h.reflTransGen_flags hT hab hbc hab' hbc'
    · refine (Relation.ReflTransGen.single (adj_flags hs (hmem hab hbc') hab.ne' ?_ ?_)).tail
        (adj_flags (hmem hab hbc') hs' hbc'.ne ?_ ?_) <;> simp [Finset.insert_subset_iff]
    · obtain ⟨w, hw⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hbc.le.1 hbc'.le.1 (by omega)
      obtain ⟨hwb, hwb'⟩ := Finset.mem_inter.1 hw
      obtain ⟨d, hdx, hd⟩ := x.exists_le (Finset.singleton_subset_iff.2 (hbc.le.1 hwb))
        (Finset.singleton_nonempty w)
      have hlt : ∀ {b₁ : Side R}, b₁ < x → b₁.face.card = 2 → w ∈ b₁.face → d < b₁ :=
        fun h₁ h2 hw₁ => (Side.le_of_subset hdx h₁.le
          (hd ▸ Finset.singleton_subset_iff.2 hw₁)).lt_of_ne fun e => by simp [← e, hd] at h2
      have hdb := hlt hbc hb hwb
      have hdb' := hlt hbc' hb' hwb'
      refine ((Relation.ReflTransGen.single (adj_flags hs (hmem hdb hbc) hbc.ne' ?_ ?_)).tail
        (adj_flags (hmem hdb hbc) (hmem hdb' hbc') (hdb.trans hbc).ne' ?_ ?_)).tail
        (adj_flags (hmem hdb' hbc') hs' hbc'.ne' ?_ ?_) <;> simp [Finset.insert_subset_iff]

end PL
