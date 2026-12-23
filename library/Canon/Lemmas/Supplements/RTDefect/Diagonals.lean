/-
An edge in a region of a decorated sphere can be exchanged for the other diagonal.
-/
import Canon.Lemmas.DefectTQFT.Bord.Bisect
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.DefectTQFT.Bord.ModelFacets

/-!
# Exchange of diagonals

Two triangles of a decorated sphere that share an edge in a region form a square.  Its diagonal can
be exchanged for the other one, if the opposite vertices are not joined yet.  With a new vertex in
the middle of the square both complexes are the same, so they are isomorphic.

## Main definitions

* `Supplements.IsDiagonal S a b x y c`: the edge `{a, b}` in the region `c` can be exchanged.
* `Supplements.IsDiagonal.exchange`: the complex with the edge `{x, y}` in its place.

## Main results

* `Supplements.IsDiagonal.isBisection`: both complexes are the same after starring.
* `Supplements.exists_diagonal_exchange`: exchange of diagonals in decorated spheres.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

universe u

noncomputable section

namespace Supplements

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {a b x y w : ℕ} {c : L 3} {s : Finset ℕ}

/-- The set in which `w` gets the name `x`. -/
theorem image_update (hw : w ∈ s) :
    s.image (Function.update id w x) = insert x (s.erase w) := by
  conv_lhs => rw [← insert_erase hw]
  rw [image_insert, Function.update_self, image_congr (g := id) fun v hv =>
    Function.update_of_ne (ne_of_mem_erase (mem_coe.1 hv)) _ _, image_id]

/-- The sign of a set in which `w` gets the name `x`. -/
theorem relabelSign_update {u : Finset ℕ} (hw : w ∉ u) (hx : x ∉ u) :
    relabelSign (Function.update id w x) (insert w u) = shuffleSign u {w} * shuffleSign u {x} := by
  have he : Set.EqOn (Function.update id w x) id u := fun v hv =>
    Function.update_of_ne (ne_of_mem_of_not_mem (mem_coe.1 hv) hw) _ _
  have := relabelSign_insert (f := Function.update id w x) hw (by
    rw [coe_insert, Set.injOn_insert (by simpa using hw), he.image_eq]
    exact ⟨he.injOn_iff.2 (Set.injOn_id _), by simpa using hx⟩)
  rw [(image_congr he).trans image_id, Function.update_self, relabelSign_congr he, relabelSign_id,
    mul_one] at this
  rw [← this, mul_assoc, Int.units_mul_self, mul_one]

/-- The signs of the new names in two neighbouring simplices. -/
theorem relabelSign_mul_relabelSign {u : Finset ℕ} (hw : w ∉ u) (hx : x ∉ u) (hy : y ∉ u)
    (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y) :
    relabelSign (Function.update id w x) (insert w (insert y u)) *
        relabelSign (Function.update id w y) (insert w (insert x u)) =
      -(shuffleSign (insert w u) {x} * shuffleSign (insert w u) {y}) := by
  rw [relabelSign_update (by simp [hwy, hw]) (by simp [hxy, hx]),
    relabelSign_update (by simp [hwx, hw]) (by simp [hxy.symm, hy])]
  simp only [shuffleSign_insert_left hy, shuffleSign_insert_left hx, shuffleSign_insert_left hw]
  rw [shuffleSign_singleton_swap hxy, shuffleSign_singleton_swap hwx,
    shuffleSign_singleton_swap hwy]
  have key : ∀ p q r s t u : ℤˣ,
      p * q * (r * s) * (p * t * (u * -s)) = -(r * -t * (u * -q)) := by decide
  exact key _ _ _ _ _ _

/-- The edge `{a, b}` lies in the region `c`, between the triangles `{a, b, x}` and `{a, b, y}`, and
`x` and `y` are not joined. -/
structure IsDiagonal (S : StratifiedComplex L 1) (a b x y : ℕ) (c : L 3) : Prop where
  nodup : [a, b, x, y].Nodup
  not_joined : ∀ s ∈ S.faces, ¬ (x ∈ s ∧ y ∈ s)
  mem_faces_iff : ∀ s, a ∈ s → b ∈ s →
    (s ∈ S.faces ↔ s ⊆ {a, b, x, y} ∧ ¬ (x ∈ s ∧ y ∈ s))
  label_eq : ∀ s ∈ S.faces, a ∈ s → b ∈ s → S.label s = some ⟨3, c⟩

/-- An edge in a region of a decorated sphere can be exchanged if the opposite vertices are not
joined. -/
theorem isDiagonal {D : DefectData.{u} 3} {S : StratifiedComplex D.Label 1}
    (hS : IsDefectSphere D.adjacency (i := 0) S) (hab : a ≠ b) (hx : {a, b, x} ∈ S.faces)
    (hy : {a, b, y} ∈ S.faces) (hxy : {x, y} ∉ S.faces) {c} (hc : S.label {a, b} = some ⟨3, c⟩) :
    IsDiagonal S a b x y c := by
  have hl : ∀ s ∈ S.faces, a ∈ s → b ∈ s → S.label s = some ⟨3, c⟩ := fun s hs ha hb => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
    obtain h | h := frontier_of_isModelledAt D.exists_isDefectSphere S hS.1 hz
      (insert_subset ha (singleton_subset_iff.2 hb)) hc
    · rw [hz, h]
    · exact absurd h (not_lt.2 (Fin.le_last z.1))
  have hsub : ∀ {s t : Finset ℕ}, s ∈ S.faces → t ⊆ s → t.Nonempty → t ∈ S.faces :=
    fun hs => S.isSome_of_subset hs
  have he : ∀ z, insert z ({a, b} : Finset ℕ) = {a, b, z} := fun z => by
    rw [insert_comm, pair_comm z]
  have hnj : ∀ s ∈ S.faces, ¬ (x ∈ s ∧ y ∈ s) := fun s hs h =>
    hxy (hsub hs (insert_subset h.1 (singleton_subset_iff.2 h.2)) (by simp))
  have hne : x ≠ y := fun e => hnj _ hx (by simp [← e])
  have hxa : x ≠ a := fun e => hnj _ hy (by simp [e])
  have hxb : x ≠ b := fun e => hnj _ hy (by simp [e])
  have hya : y ≠ a := fun e => hnj _ hx (by simp [e])
  have hyb : y ≠ b := fun e => hnj _ hx (by simp [e])
  obtain ⟨d, e, -, h, -⟩ := isClosedFacets_of_isModelledAt D.exists_isDefectSphere S hS.1 {a, b}
    ⟨3, c⟩ hc (by rw [card_pair hab]; rfl)
  have hco : ∀ z, z ≠ a → z ≠ b → {a, b, z} ∈ S.faces → z = d ∨ z = e := fun z ha hb hz =>
    (h z).1 ⟨by simp [ha, hb],
      (hl _ (he z ▸ hz) (by simp) (by simp)).trans hc.symm⟩
  have hde : ∀ z, z = d ∨ z = e → z = x ∨ z = y := by
    have := hco x hxa hxb hx
    have := hco y hya hyb hy
    omega
  refine ⟨by simp [hab, hxa.symm, hya.symm, hxb.symm, hyb.symm, hne], hnj,
    fun s ha hb => ⟨fun h' => ⟨fun z hz => ?_, hnj s h'⟩, fun h' => ?_⟩, hl⟩
  · by_cases hza : z = a
    · simp [hza]
    by_cases hzb : z = b
    · simp [hzb]
    simpa [hza, hzb] using hde z (hco z hza hzb (hsub h' (by simp [insert_subset_iff, *])
      (by simp)))
  · by_cases hxs : x ∈ s
    · refine hsub hx (fun z hz => ?_) ⟨a, ha⟩
      have hzy : z ≠ y := fun e => h'.2 ⟨hxs, e ▸ hz⟩
      simpa [hzy] using h'.1 hz
    · refine hsub hy (fun z hz => ?_) ⟨a, ha⟩
      have hzx : z ≠ x := fun e => hxs (e ▸ hz)
      simpa [hzx] using h'.1 hz

namespace IsDiagonal

variable (h : IsDiagonal S a b x y c)
include h

/-- The four vertices are different. -/
theorem ne : (a ≠ b ∧ x ≠ y) ∧ (x ≠ a ∧ x ≠ b) ∧ y ≠ a ∧ y ≠ b := by
  have := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at this
  exact ⟨⟨this.1.1, this.2.2⟩, ⟨Ne.symm this.1.2.1, Ne.symm this.2.1.1⟩, Ne.symm this.1.2.2,
    Ne.symm this.2.1.2⟩

/-- One of the two triangles. -/
theorem left_mem : {a, b, x} ∈ S.faces := by
  obtain ⟨⟨-, hxy⟩, -, hya, hyb⟩ := h.ne
  exact (h.mem_faces_iff _ (by simp) (by simp)).2 (by simp [insert_subset_iff, hya, hyb, hxy.symm])

/-- The other triangle. -/
theorem right_mem : {a, b, y} ∈ S.faces := by
  obtain ⟨⟨-, hxy⟩, ⟨hxa, hxb⟩, -⟩ := h.ne
  exact (h.mem_faces_iff _ (by simp) (by simp)).2 (by simp [insert_subset_iff, hxa, hxb, hxy])

/-- A new vertex is none of the four. -/
theorem ne_of_notMem (hw : w ∉ S.vertices) : (w ≠ a ∧ w ≠ b) ∧ w ≠ x ∧ w ≠ y := by
  have hl {v} (hv : v ∈ ({a, b, x} : Finset ℕ)) : w ≠ v := fun e =>
    hw (e ▸ mem_vertices_of_mem h.left_mem hv)
  exact ⟨⟨hl (by simp), hl (by simp)⟩, hl (by simp), fun e =>
    hw (e ▸ mem_vertices_of_mem h.right_mem (by simp))⟩

/-- The simplices at a new vertex `w` on the edge form the cone over the circle `a x b y`. -/
theorem mem_faces_starEdge_iff (hw : w ∈ s) (hwx : w ≠ x) (hwy : w ≠ y) :
    s ∈ (S.starEdge a b w).faces ↔
      s ⊆ {w, a, b, x, y} ∧ ¬ (a ∈ s ∧ b ∈ s) ∧ ¬ (x ∈ s ∧ y ∈ s) := by
  obtain ⟨-, ⟨hxa, hxb⟩, hya, hyb⟩ := h.ne
  have h₁ : s.erase w ∪ {a, b} ⊆ {a, b, x, y} ↔ s ⊆ {w, a, b, x, y} := by
    rw [union_subset_iff, ← subset_insert_iff]
    exact and_iff_left (by simp [insert_subset_iff])
  rw [mem_faces_starEdge, starParent, if_pos hw, h.mem_faces_iff _ (by simp) (by simp), h₁]
  simp [insert_subset_iff, hxa, hxb, hya, hyb, hwx.symm, hwy.symm, and_left_comm]

/-- They lie in the region. -/
theorem label_starEdge_eq (hw : w ∈ s) (hs : s ∈ (S.starEdge a b w).faces) :
    (S.starEdge a b w).label s = some ⟨3, c⟩ := by
  have hs := mem_faces_starEdge.1 hs
  rw [label_starEdge, starLabel, if_neg hs.1]
  exact h.label_eq _ hs.2 (by simp [starParent, hw]) (by simp [starParent, hw])

omit h

/-- The labels after the exchange of `{a, b}` for `{x, y}`. -/
def exchangeLabel (S : StratifiedComplex L 1) (a b x y : ℕ) (c : L 3) (s : Finset ℕ) :
    Option (Σ i, L i) :=
  if a ∈ s ∧ b ∈ s then none
  else if x ∈ s ∧ y ∈ s then (if s ⊆ {a, b, x, y} then some ⟨3, c⟩ else none) else S.label s

include h

/-- The simplices after the exchange. -/
theorem isSome_exchangeLabel : (exchangeLabel S a b x y c s).isSome ↔
    ¬ (a ∈ s ∧ b ∈ s) ∧ ((x ∈ s ∧ y ∈ s) ∧ s ⊆ {a, b, x, y} ∨ s ∈ S.faces) := by
  have hS := h.not_joined s
  unfold exchangeLabel
  split_ifs with h₁ h₂ h₃
  · simp [h₁]
  · simp [h₁, h₂, h₃]
  · simpa [h₁, h₃] using fun hs => hS hs h₂
  · simp [h₁, h₂, mem_faces]

open Classical in
/-- The complex with the edge `{x, y}` in the place of `{a, b}`.  Its triangles at this edge are
oriented as the two at `y` into which a new vertex `w` on `{a, b}` divides `{a, b, y}`. -/
def exchange (w : ℕ) : StratifiedComplex L 1 where
  label := exchangeLabel S a b x y c
  label_empty := by simp [exchangeLabel, S.label_empty]
  finite_faces := by
    refine (({a, b, x, y} ∪ S.vertexFinset).powerset.finite_toSet).subset fun s hs => ?_
    obtain ⟨-, ⟨-, hs⟩ | hs⟩ := h.isSome_exchangeLabel.1 hs
    · exact mem_powerset.2 (hs.trans subset_union_left)
    · exact mem_powerset.2 ((subset_vertexFinset hs).trans subset_union_right)
  isSome_of_subset s t hs hts ht := by
    obtain ⟨hab, hs⟩ := h.isSome_exchangeLabel.1 hs
    refine h.isSome_exchangeLabel.2 ⟨fun h => hab ⟨hts h.1, hts h.2⟩, ?_⟩
    obtain ⟨-, hs⟩ | hs := hs
    · refine or_iff_not_imp_left.2 fun ht' => S.isSome_of_subset (s := insert a (insert b t))
        ((h.mem_faces_iff _ (by simp) (by simp)).2 ⟨?_, ?_⟩)
        ((subset_insert _ _).trans (subset_insert _ _)) ht
      · exact insert_subset (by simp) (insert_subset (by simp) (hts.trans hs))
      · obtain ⟨-, ⟨hxa, hxb⟩, hya, hyb⟩ := h.ne
        simpa [hxa, hxb, hya, hyb, hts.trans hs] using ht'
    · exact .inr (S.isSome_of_subset hs hts ht)
  card_le s z hz := by
    unfold exchangeLabel at hz
    split_ifs at hz with h₁ h₂ h₃
    · obtain rfl := Option.some_inj.1 hz
      have := card_lt_card (h₃.ssubset_of_ne fun h => h₁ (by simp [h]))
      have := card_le_four (a := a) (b := b) (c := x) (d := y)
      change s.card + 1 ≤ 3 + 1
      omega
    · exact S.card_le hz
  orient := topOrient (exchangeLabel S a b x y c) 1 fun s =>
    if x ∈ s ∧ y ∈ s then (S.starEdge a b w).orient (insert w (s.erase x)) *
      relabelSign (Function.update id w x) (insert w (s.erase x)) else S.orient s
  orient_eq_one := topOrient_eq_one _ _ _

/-- The simplices at the new edge, which a new vertex `w` on it divides. -/
theorem mem_faces_exchange_insert (hw : w ∉ S.vertices) :
    insert x (insert y (s.erase w)) ∈ (h.exchange w).faces ↔
      s ⊆ {w, a, b, x, y} ∧ ¬ (a ∈ s ∧ b ∈ s) := by
  obtain ⟨-, ⟨hxa, hxb⟩, hya, hyb⟩ := h.ne
  obtain ⟨⟨hwa, hwb⟩, -⟩ := h.ne_of_notMem hw
  have h₁ := h.not_joined (insert x (insert y (s.erase w)))
  have h₂ : insert x (insert y (s.erase w)) ⊆ {a, b, x, y} ↔ s ⊆ {w, a, b, x, y} := by
    rw [insert_subset_iff, insert_subset_iff, ← subset_insert_iff]
    simp
  refine h.isSome_exchangeLabel.trans ?_
  rw [h₂, or_iff_left fun h => h₁ h (by simp)]
  simp [hxa.symm, hxb.symm, hya.symm, hyb.symm, hwa.symm, hwb.symm, and_comm]

/-- They lie in the region. -/
theorem label_exchange_insert (hw : w ∉ S.vertices) (hws : w ∈ s)
    (hs : s ∈ (S.starEdge a b w).faces) :
    (h.exchange w).label (insert x (insert y (s.erase w))) = some ⟨3, c⟩ := by
  obtain ⟨-, hwx, hwy⟩ := h.ne_of_notMem hw
  obtain ⟨h₁, h₂, -⟩ := (h.mem_faces_starEdge_iff hws hwx hwy).1 hs
  obtain ⟨h₃, ⟨-, h₄⟩ | h₄⟩ := h.isSome_exchangeLabel.1
    ((h.mem_faces_exchange_insert hw).2 ⟨h₁, h₂⟩)
  · exact (if_neg h₃).trans ((if_pos (by simp)).trans (if_pos h₄))
  · exact absurd (by simp) (h.not_joined _ h₄)

omit h in
/-- The simplices away from a new vertex on `{a, b}`. -/
theorem mem_faces_starEdge_of_notMem (hws : w ∉ s) :
    s ∈ (S.starEdge a b w).faces ↔ ¬ (a ∈ s ∧ b ∈ s) ∧ s ∈ S.faces := by
  rw [mem_faces_starEdge, starParent_of_notMem hws]
  simp [insert_subset_iff]

/-- They keep their labels. -/
theorem label_exchange (hws : w ∉ s) (hs : s ∈ (S.starEdge a b w).faces) :
    (S.starEdge a b w).label s = (h.exchange w).label s := by
  obtain ⟨h₁, h₂⟩ := (mem_faces_starEdge_of_notMem hws).1 hs
  change starLabel S a b w s = exchangeLabel S a b x y c s
  rw [starLabel, if_neg (mem_faces_starEdge.1 hs).1, starParent_of_notMem hws, exchangeLabel,
    if_neg h₁, if_neg (h.not_joined s h₂)]

/-- They keep their orientations. -/
theorem orient_exchange (hs : (S.starEdge a b w).IsTop s) (hws : w ∉ s) :
    (S.starEdge a b w).orient s = (h.exchange w).orient s := by
  rw [orient_starEdge_of_notMem hs hws]
  have h₁ := ((mem_faces_starEdge_of_notMem hws).1 hs.mem_faces).2
  have h₂ := h.label_exchange hws hs.mem_faces
  obtain ⟨z, hz, hc⟩ := hs
  exact ((if_pos ⟨z, h₂.symm.trans hz, hc⟩).trans (if_neg (h.not_joined s h₁))).symm

/-- A triangle at a new vertex `w` comes from one at the new edge. -/
theorem isTop_exchange {s t : Finset ℕ} (hw : w ∉ S.vertices) (hs : (S.starEdge a b w).IsTop s)
    (hws : w ∈ s) (ht : insert x (insert y (s.erase w)) = t) (hc : t.card = s.card) :
    (h.exchange w).IsTop t := by
  refine ⟨⟨3, c⟩, ht ▸ h.label_exchange_insert hw hws hs.mem_faces, ?_⟩
  have := h.label_starEdge_eq hws hs.mem_faces
  obtain ⟨z, hz, hz'⟩ := hs
  obtain rfl := Option.some_inj.1 (hz.symm.trans this)
  rw [hc, hz']

/-- The orientation of a triangle at the new edge. -/
theorem orient_exchange_of_mem {t : Finset ℕ} (ht : (h.exchange w).IsTop t) (hx : x ∈ t)
    (hy : y ∈ t) : (h.exchange w).orient t = (S.starEdge a b w).orient (insert w (t.erase x)) *
      relabelSign (Function.update id w x) (insert w (t.erase x)) :=
  (if_pos ht).trans (if_pos ⟨hx, hy⟩)

/-- The triangles at `w` and `y` are oriented as those at the new edge. -/
theorem orient_exchange_right (hw : w ∉ S.vertices)
    (hs : (S.starEdge a b w).IsTop s) (hws : w ∈ s) (hys : y ∈ s) :
    (S.starEdge a b w).orient s = (h.exchange w).orient (s.image (Function.update id w x)) *
      relabelSign (Function.update id w x) s := by
  obtain ⟨-, hwx, hwy⟩ := h.ne_of_notMem hw
  have hxs : x ∉ s := fun hxs =>
    ((h.mem_faces_starEdge_iff hws hwx hwy).1 hs.mem_faces).2.2 ⟨hxs, hys⟩
  have ht : insert x (insert y (s.erase w)) = insert x (s.erase w) := by
    rw [insert_eq_of_mem (mem_erase.2 ⟨hwy.symm, hys⟩)]
  have h₁ : (h.exchange w).IsTop (insert x (s.erase w)) := h.isTop_exchange hw hs hws ht (by
    rw [card_insert_of_notMem (fun h => hxs (mem_of_mem_erase h)), card_erase_add_one hws])
  have h₂ : insert w ((insert x (s.erase w)).erase x) = s := by
    rw [erase_insert (fun h => hxs (mem_of_mem_erase h)), insert_erase hws]
  rw [image_update hws, h.orient_exchange_of_mem h₁ (mem_insert_self _ _)
    (mem_insert_of_mem (mem_erase.2 ⟨hwy.symm, hys⟩)), h₂, mul_assoc, Int.units_mul_self, mul_one]

/-- The triangles at `w` and `x` are oriented as those at the new edge. -/
theorem orient_exchange_left (hC : (S.starEdge a b w).IsClosedFacets)
    (hw : w ∉ S.vertices) (hs : (S.starEdge a b w).IsTop s) (hws : w ∈ s) (hxs : x ∈ s) :
    (S.starEdge a b w).orient s = (h.exchange w).orient (s.image (Function.update id w y)) *
      relabelSign (Function.update id w y) s := by
  obtain ⟨-, hwx, hwy⟩ := h.ne_of_notMem hw
  obtain ⟨⟨-, hxy⟩, ⟨hxa, hxb⟩, hya, hyb⟩ := h.ne
  obtain ⟨hsub, hab, hxys⟩ := (h.mem_faces_starEdge_iff hws hwx hwy).1 hs.mem_faces
  have hys : y ∉ s := fun hys => hxys ⟨hxs, hys⟩
  obtain ⟨u, hwu, hxu, rfl⟩ : ∃ u, w ∉ u ∧ x ∉ u ∧ s = insert w (insert x u) :=
    ⟨(s.erase w).erase x, by simp, by simp, by
      rw [insert_erase (mem_erase.2 ⟨hwx.symm, hxs⟩), insert_erase hws]⟩
  have hyu : y ∉ u := fun h => hys (by simp [h])
  have hwxu : w ∉ insert x u := by simp [hwx, hwu]
  have hc : (insert w (insert x u)).card = u.card + 2 := by
    rw [card_insert_of_notMem hwxu, card_insert_of_notMem hxu]
  have hf : insert w u ∈ (S.starEdge a b w).faces := (S.starEdge a b w).isSome_of_subset
    hs.mem_faces (insert_subset_insert w (subset_insert x u)) (insert_nonempty w u)
  have hfy : insert y (insert w u) ∈ (S.starEdge a b w).faces := by
    refine (h.mem_faces_starEdge_iff (by simp) hwx hwy).2 ⟨insert_subset (by simp)
      ((insert_subset_insert w (subset_insert x u)).trans hsub), ?_, ?_⟩
    · simpa [hxa.symm, hxb.symm, hya.symm, hyb.symm] using hab
    · simp [hxy, hwx.symm, hxu]
  have hl {t} (ht : t ∈ (S.starEdge a b w).faces) (hwt : w ∈ t) := h.label_starEdge_eq hwt ht
  -- the simplex without `x` is a face of `s` and of the one with `y`
  have hsign : (S.starEdge a b w).cofaceSign (insert w u) y =
      -(S.starEdge a b w).cofaceSign (insert w u) x := by
    obtain ⟨p, q, -, hall, hneg⟩ := hC (insert w u) ⟨3, c⟩ (hl hf (by simp)) (by
      obtain ⟨z, hz, hz'⟩ := hs
      obtain rfl := Option.some_inj.1 (hz.symm.trans (hl (mem_faces.2 (by rw [hz]; rfl)) (by simp)))
      rw [card_insert_of_notMem hwu]
      omega)
    have hx := (hall x).1 ⟨by simp [hwx.symm, hxu], by
      rw [insert_comm, hl hs.mem_faces hws, hl hf (by simp)]⟩
    have hy := (hall y).1 ⟨by simp [hwy.symm, hyu], by
      rw [hl hfy (by simp), hl hf (by simp)]⟩
    obtain rfl | rfl := hx <;> obtain rfl | rfl := hy
    exacts [absurd rfl hxy, hneg, by rw [hneg, neg_neg], absurd rfl hxy]
  rw [cofaceSign_eq, cofaceSign_eq, insert_comm y, insert_comm x] at hsign
  have h₁ : (h.exchange w).IsTop (insert x (insert y u)) := h.isTop_exchange hw hs hws (by
    rw [erase_insert hwxu, insert_comm x y, insert_idem, insert_comm]) (by
    rw [hc, card_insert_of_notMem (by simp [hxy, hxu]), card_insert_of_notMem hyu])
  have h₂ : insert w ((insert x (insert y u)).erase x) = insert w (insert y u) := by
    rw [erase_insert (by simp [hxy, hxu])]
  have h₃ : insert y ((insert w (insert x u)).erase w) = insert x (insert y u) := by
    rw [erase_insert (by simp [hwx, hwu]), insert_comm]
  rw [image_update hws, h₃, h.orient_exchange_of_mem h₁ (by simp) (by simp), h₂, mul_assoc,
    relabelSign_mul_relabelSign hwu hxu hyu hwx hwy hxy]
  have key : ∀ p q r s : ℤˣ, p * q = -(r * s) → r = p * -(s * q) := by decide
  exact key _ _ _ _ hsign

/-- The complex with a new vertex on `{a, b}` is the exchanged one with a new vertex on `{x, y}`. -/
theorem isBisection (hC : (S.starEdge a b w).IsClosedFacets) (hw : w ∉ S.vertices) :
    IsBisection (S.starEdge a b w) (h.exchange w) x y w := by
  obtain ⟨-, hwx, hwy⟩ := h.ne_of_notMem hw
  obtain ⟨⟨-, hxy⟩, ⟨hxa, hxb⟩, hya, hyb⟩ := h.ne
  refine ⟨hxy, hwx.symm, hwy.symm, fun hw' => ?_, h.isSome_exchangeLabel.2
    ⟨by simp [hxa.symm, hya.symm], .inl (by simp [insert_subset_iff])⟩, fun s => ?_,
    fun s hs hws => h.label_exchange hws hs, fun s hs hws => ?_,
    fun s hs hws => h.orient_exchange hs hws, fun s hs hws => h.orient_exchange_left hC hw hs hws,
    fun s hs hws => h.orient_exchange_right hw hs hws⟩
  · obtain ⟨-, ⟨h', -⟩ | h'⟩ := h.isSome_exchangeLabel.1 hw'
    · exact hwx (mem_singleton.1 h'.1).symm
    · exact hw h'
  · by_cases hws : w ∈ s
    · rw [h.mem_faces_starEdge_iff hws hwx hwy, or_iff_right fun h => h.1 hws, and_iff_right hws,
        h.mem_faces_exchange_insert hw, ← and_assoc, and_comm]
    · have h₁ : s ∈ (h.exchange w).faces ↔ _ := h.isSome_exchangeLabel
      rw [mem_faces_starEdge_of_notMem hws, or_iff_left fun h => hws h.1, and_iff_right hws, h₁]
      exact ⟨fun h' => ⟨h.not_joined s h'.2, h'.1, .inr h'.2⟩,
        fun h' => ⟨h'.2.1, h'.2.2.resolve_left fun h => h'.1 h.1⟩⟩
  · rw [h.label_starEdge_eq hws hs, h.label_exchange_insert hw hws hs]

end IsDiagonal

/-- **Exchange of diagonals.**  In a decorated sphere the edge `{a, b}` of a region between the
triangles `{a, b, x}` and `{a, b, y}` can be exchanged for `{x, y}`, if `x` and `y` are not
joined. -/
theorem exists_diagonal_exchange {D : DefectData.{u} 3} {S : StratifiedComplex D.Label 1}
    (hS : IsDefectSphere D.adjacency (i := 0) S) (hab : a ≠ b) (hx : {a, b, x} ∈ S.faces)
    (hy : {a, b, y} ∈ S.faces) (hxy : {x, y} ∉ S.faces) {c} (hc : S.label {a, b} = some ⟨3, c⟩)
    (hw : w ∉ S.vertices) : ∃ Q : StratifiedComplex D.Label 1,
      w ∉ Q.vertices ∧ {x, y} ∈ Q.faces ∧ Q.starEdge x y w = S.starEdge a b w := by
  have h := isDiagonal hS hab hx hy hxy hc
  have h' := h.isBisection ((isClosedFacets_of_isModelledAt D.exists_isDefectSphere S hS.1).of_iso
    (isoStarEdge hab hw (mem_faces.2 (by rw [hc]; rfl))).symm) hw
  exact ⟨h.exchange w, h'.notMem, h'.edge, h'.eq_starEdge.symm⟩

end Supplements
