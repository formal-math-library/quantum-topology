import Canon.Lemmas.Links3.Proofs.NormalSurface.ListCocycle

/-!
# Double covers of listed complexes

A proof about normal surfaces lists the members of the double cover of a listed complex, for a
listed cocycle mod 2.  The vertex over the label `v` in the sheet `i` has the label `2 v + i`.  With
these labels the complex that the list gives is the official covering of the cocycle.

## Main definitions

* `Published3.Links.CoverList.sheetEquiv`: the labels of the vertices of the double cover.

## Main results

* `Published3.Links.CoverList.mem_cover_iff`: the two complexes have the same simplices.
-/

open NormalSurfaces.Haken Published2 Published3.Links.ListCocycle

namespace Published3.Links.CoverList

variable (c : ℕ × List (List ℕ)) (s : List ℕ)

/-- The labels of a lift of a member: the sheet over a label is fixed by that over the head. -/
theorem mem_liftMember {i : ℕ} {l : List ℕ} {v : ℕ} {g : ZMod 2} :
    2 * v + g.val ∈ liftMember c s i l ↔ v ∈ l ∧ g = i + edgeBit (c.1 + 1) s l.headI v := by
  have hg := ZMod.val_lt g
  simp only [liftMember, List.mem_map]
  constructor
  · rintro ⟨u, hu, h⟩
    obtain rfl : u = v := by omega
    refine ⟨hu, ?_⟩
    have h' : g.val = (i + edgeBit (c.1 + 1) s l.headI u) % 2 := by omega
    rw [← ZMod.natCast_zmod_val g, h', ZMod.natCast_mod, Nat.cast_add]
  · rintro ⟨hv, rfl⟩
    exact ⟨v, hv, by rw [← Nat.cast_add, ZMod.val_natCast]⟩

/-- The label of a vertex over `v` occurs in the double cover exactly when `v` occurs. -/
theorem exists_mem_coverList {v : ℕ} {g : ZMod 2} :
    (∃ l ∈ (coverList c s).2, 2 * v + g.val ∈ l) ↔ ∃ l ∈ c.2, v ∈ l := by
  constructor
  · rintro ⟨_, h, hv⟩
    obtain ⟨l, hl, i, -, rfl⟩ := mem_coverList.1 h
    exact ⟨l, hl, ((mem_liftMember c s).1 hv).1⟩
  · rintro ⟨l, hl, hv⟩
    refine ⟨_, mem_coverList.2 ⟨l, hl, (g - edgeBit (c.1 + 1) s l.headI v).val, ZMod.val_lt _, rfl⟩,
      (mem_liftMember c s).2 ⟨hv, ?_⟩⟩
    rw [ZMod.natCast_zmod_val, sub_add_cancel]

/-- A label is twice its half plus its residue. -/
theorem two_mul_div_add_val (v : ℕ) : 2 * (v / 2) + (v : ZMod 2).val = v := by
  rw [ZMod.val_natCast, Nat.div_add_mod]

/-- The vertices of the double cover are the labels `2 v + i`. -/
def sheetEquiv : Multiplicative (ZMod 2) × {v : ℕ // ∃ l ∈ c.2, v ∈ l} ≃
    {v : ℕ // ∃ l ∈ (coverList c s).2, v ∈ l} where
  toFun x := ⟨2 * x.2 + x.1.toAdd.val, (exists_mem_coverList c s).2 x.2.2⟩
  invFun v := (.ofAdd (v : ZMod 2), ⟨v / 2, (exists_mem_coverList c s (g := v)).1 (by
    rw [two_mul_div_add_val]
    exact v.2)⟩)
  left_inv x := by
    have h := ZMod.val_lt x.1.toAdd
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change Multiplicative.ofAdd ((2 * x.2.1 + x.1.toAdd.val : ℕ) : ZMod 2) = x.1
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat,
        show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add, ofAdd_toAdd]
    · change (2 * x.2.1 + x.1.toAdd.val) / 2 = x.2.1
      omega
  right_inv v := Subtype.ext (two_mul_div_add_val v)

/-- **The double cover of a listed complex** is the official covering of its cocycle. -/
theorem mem_cover_iff {z : SimplicialCocycle (memberComplex c.2) (Multiplicative (ZMod 2))}
    (hz : ∀ u v, {u, v} ∈ memberComplex c.2 →
      z u v = Multiplicative.ofAdd (edgeBit (c.1 + 1) s u v : ZMod 2))
    (t : Finset (Multiplicative (ZMod 2) × {v : ℕ // ∃ l ∈ c.2, v ∈ l})) :
    t ∈ z.cover ↔ t.map (sheetEquiv c s).toEmbedding ∈ memberComplex (coverList c s).2 := by
  have hval {l} (hl : l ∈ c.2) {u v : {v : ℕ // ∃ l ∈ c.2, v ∈ l}} (hu : u.1 ∈ l) (hv : v.1 ∈ l) :
      z u v = Multiplicative.ofAdd (edgeBit (c.1 + 1) s u v : ZMod 2) :=
    hz u v ⟨Finset.insert_nonempty _ _, l, hl, by simp [hu, hv]⟩
  have hadd {l} (hl : l ∈ c.2) {u v} (hu : u ∈ l) (hv : v ∈ l) :
      (edgeBit (c.1 + 1) s l.headI u : ZMod 2) + edgeBit (c.1 + 1) s u v =
        edgeBit (c.1 + 1) s l.headI v := by
    have hh : l.headI ∈ l := by
      cases l with
      | nil => cases hu
      | cons a l => exact List.mem_cons_self
    have h := z.mul_apply (s := {⟨l.headI, l, hl, hh⟩, ⟨u, l, hl, hu⟩, ⟨v, l, hl, hv⟩})
      ⟨Finset.insert_nonempty _ _, l, hl, by simp [hh, hu, hv]⟩ (i := ⟨l.headI, l, hl, hh⟩)
      (by simp) (j := ⟨u, l, hl, hu⟩) (by simp) (k := ⟨v, l, hl, hv⟩) (by simp)
    rw [hval hl hh hu, hval hl hu hv, hval hl hh hv] at h
    exact Multiplicative.ofAdd.injective h
  constructor
  · rintro ⟨⟨h0, l, hl, ht⟩, hg⟩
    obtain ⟨x, hx⟩ := Finset.image_nonempty.1 h0
    have ht' (y) (hy : y ∈ t) : y.2.1 ∈ l := ht _ (Finset.mem_image_of_mem _ hy)
    refine ⟨⟨_, Finset.mem_map_of_mem _ hx⟩, _, mem_coverList.2 ⟨l, hl,
      (x.1.toAdd - edgeBit (c.1 + 1) s l.headI x.2).val, ZMod.val_lt _, rfl⟩, fun v hv => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hv
    refine (mem_liftMember c s).2 ⟨ht' y hy, ?_⟩
    have h := hg x hx y hy
    rw [hval hl (ht' x hx) (ht' y hy)] at h
    rw [h, toAdd_mul, toAdd_ofAdd, ZMod.natCast_zmod_val, ← hadd hl (ht' x hx) (ht' y hy)]
    ring
  · rintro ⟨h0, l', hl', h⟩
    obtain ⟨l, hl, i, -, rfl⟩ := mem_coverList.1 hl'
    have hmem (x) (hx : x ∈ t) := (mem_liftMember c s).1 (h _ (Finset.mem_map_of_mem _ hx))
    refine ⟨⟨(Finset.map_nonempty.1 h0).image _, l, hl, fun v hv => ?_⟩, fun x hx y hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      exact (hmem x hx).1
    · refine Multiplicative.toAdd.injective ?_
      rw [hval hl (hmem x hx).1 (hmem y hy).1, toAdd_mul, toAdd_ofAdd, (hmem x hx).2, (hmem y hy).2,
        ← hadd hl (hmem x hx).1 (hmem y hy).1, add_assoc]

end Published3.Links.CoverList
