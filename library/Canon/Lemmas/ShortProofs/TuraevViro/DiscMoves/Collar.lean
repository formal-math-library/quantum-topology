/-
A disc with a rim on a fixed set of vertices is carried to a normal form by elementary steps.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Stars

/-!
# The normal form of a disc in a surface

A disc is mapped into the vertices of a surface, several corners of its rim perhaps to one vertex.
When it has no inner edge between rim vertices, no inner vertex joined to two corners over one
vertex and no triangle on the rim alone, elementary steps that leave the rim alone carry it to a
normal form that depends on the rim only: every side gets a new vertex, the triangles at every
corner are flipped onto these, and the inner disc, now embedded, becomes a cone.

## Main definitions

* `IsImmersed π w D`: the conditions on the map.
* `normalForm π q c w`: one new vertex `q i` for each side starting at `i` and the apex `c`.

## Main results

* `reach_collar`: the inner disc is embedded inside a collar.
* `reach_normalForm`: the normal form is reached.
* `reach_of_eqOn`: two discs with the same rim are joined by steps.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

/-- The disc `D` with rim `w` maps by `π` to triangles of a surface whose edges between images of
rim vertices are sides of the rim. -/
structure IsImmersed (π : U → V) (w : List U) (D : Finset (Finset U)) : Prop where
  injOn_inner : ∀ t ∈ D, ∀ y ∈ t, ∀ s ∈ D, ∀ z ∈ s, y ∉ w → π y = π z → y = z
  side_ne : ∀ p ∈ sides w, π p.1 ≠ π p.2
  isSide : ∀ t ∈ D, ∀ i ∈ t, ∀ j ∈ t, i ∈ w → j ∈ w → i ≠ j → IsSide w i j
  exists_inner : ∀ t ∈ D, ∃ y ∈ t, y ∉ w
  corner_inj : ∀ t ∈ D, ∀ s ∈ D, ∀ y ∈ t, y ∈ s → y ∉ w → ∀ i ∈ t, ∀ i' ∈ s, i ∈ w → i' ∈ w →
    π i = π i' → i = i'

/-- The image of the vertices of the rim. -/
def rimImage (π : U → V) (w : List U) : Set V :=
  {x | x ∈ w.map π}

/-- The two rows of triangles between the rim and the vertices `q`. -/
def collar (π q : U → V) (w : List U) : Finset (Finset V) :=
  (sides w).toFinset.image (fun p => {π p.1, π p.2, q p.1}) ∪
    (sides w).toFinset.image fun p => {q p.1, π p.2, q p.2}

/-- The collar with the cone from `c` over the cycle of the vertices `q`. -/
def normalForm (π q : U → V) (c : V) (w : List U) : Finset (Finset V) :=
  collar π q w ∪ cone c (w.map q)

/-- A corner goes to the new vertex of the side before it, every other vertex to its image. -/
def shift (π q : U → V) (w : List U) (y : U) : V :=
  ((sides w).find? fun p => p.2 = y).elim (π y) fun p => q p.1

omit [DecidableEq V] in
theorem shift_of_mem {π q : U → V} {w : List U} (hw : w.Nodup) {p : U × U} (hp : p ∈ sides w) :
    shift π q w p.2 = q p.1 := by
  cases h : (sides w).find? fun r => r.2 = p.2 with
  | none => simpa using List.find?_eq_none.1 h p hp
  | some r =>
    have h₁ := List.find?_some h
    simp only [decide_eq_true_eq] at h₁
    obtain rfl := sides_inj hw (List.mem_of_find?_eq_some h) hp (Or.inr h₁)
    simp [shift, h]

omit [DecidableEq V] in
theorem shift_of_notMem {π q : U → V} {w : List U} {y : U} (hy : y ∉ w) :
    shift π q w y = π y := by
  have h : (sides w).find? (fun r => r.2 = y) = none :=
    List.find?_eq_none.2 fun r hr => by
      simp only [decide_eq_true_eq]
      exact fun e => hy (e ▸ (mem_of_mem_sides hr).2)
  simp [shift, h]

section

variable (π q : U → V) (w : List U) (D : Finset (Finset U)) (ap : U × U → U)

/-- The image of a vertex when the corners in `Q` have been moved. -/
def moved (Q : Finset U) (y : U) : V :=
  if y ∈ Q then shift π q w y else π y

/-- The triangles without a side of the rim. -/
def innerTriangles : Finset (Finset U) :=
  D.filter fun t => ∀ p ∈ sides w, p.1 ∈ t → p.2 ∉ t

/-- The first half of the split triangle at a side. -/
def firstHalf (Q : Finset U) (p : U × U) : Finset V :=
  {moved π q w Q p.1, q p.1, π (ap p)}

/-- The second half of the split triangle at a side, or the collar triangle at a moved corner. -/
def secondHalf (Q : Finset U) (p : U × U) : Finset V :=
  if p.2 ∈ Q then {q p.1, π p.2, q p.2} else {π p.2, q p.1, π (ap p)}

/-- The triangles after the corners in `Q` have been moved. -/
def collarState (Q : Finset U) : Finset (Finset V) :=
  (sides w).toFinset.image (fun p => {π p.1, π p.2, q p.1}) ∪
    (innerTriangles w D).image (Finset.image (moved π q w Q)) ∪
    (sides w).toFinset.image (firstHalf π q w ap Q) ∪
    (sides w).toFinset.image (secondHalf π q ap Q)

/-- `ap` gives the inner vertex of the triangle at each side. -/
def IsApex : Prop :=
  ∀ p ∈ sides w, ap p ∉ w ∧ {p.1, p.2, ap p} ∈ D ∧
    ∀ t ∈ D, p.1 ∈ t → p.2 ∈ t → t = {p.1, p.2, ap p}

/-- The vertices `q` are new and distinct. -/
def IsFresh : Prop :=
  (∀ i ∈ w, ∀ j ∈ w, q i = q j → i = j) ∧ ∀ i ∈ w, ∀ t ∈ D, ∀ y ∈ t, π y ≠ q i

end

variable {π q : U → V} {w : List U} {D : Finset (Finset U)} {ap : U × U → U}

omit [DecidableEq V] in
/-- The star of a corner in the shape the sweep needs. -/
theorem exists_inner_star (hd : Disc w D) (hπ : IsImmersed π w D) {h i j : U}
    (hh : (h, i) ∈ sides w) (hj : (i, j) ∈ sides w) :
    ∃ l : List U, l ≠ [] ∧ (i :: h :: (l ++ [j])).Nodup ∧ (∀ y ∈ l, y ∉ w) ∧
      (∀ y ∈ l, ∃ t ∈ D, i ∈ t ∧ y ∈ t) ∧ D.filter (i ∈ ·) = fan i (h :: (l ++ [j])) := by
  obtain ⟨L, hL⟩ := hd.exists_star hh hj
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := id hL
  obtain ⟨M, rfl⟩ : ∃ M, L = M ++ [j] := List.getLast?_eq_some_iff.1 h₁
  cases M with
  | nil => simp at h₃
  | cons a l =>
    obtain rfl : a = h := by simpa using h₀
    obtain ⟨hiw, hjw⟩ := mem_of_mem_sides hj
    obtain ⟨haw, -⟩ := mem_of_mem_sides hh
    refine ⟨l, fun e => ?_, h₂, fun y hy hyw => ?_, fun y hy => hL.exists_mem (by simp [hy]), h₄⟩
    · subst e
      have ht : ({i, a, j} : Finset U) ∈ D := by
        have : ({i, a, j} : Finset U) ∈ D.filter (i ∈ ·) := by simp [h₄, fan_cons_cons]
        exact (Finset.mem_filter.1 this).1
      obtain ⟨y, hy, hyw⟩ := hπ.exists_inner _ ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [hyw hiw, hyw haw, hyw hjw]
    · obtain ⟨t, ht, hit, hyt⟩ := hL.exists_mem (y := y) (by simp [hy])
      have hn := h₂
      simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false, not_or] at hn
      have hiy : i ≠ y := fun e => hn.1.2.1 (e ▸ hy)
      rcases hπ.isSide t ht i hit y hyt hiw hyw hiy with e | e
      · have := sides_inj hd.nodup e hj (Or.inl rfl)
        simp only [Prod.mk.injEq, true_and] at this
        exact hn.2.2.2.2 y hy j rfl this
      · have := sides_inj hd.nodup e hh (Or.inr rfl)
        simp only [Prod.mk.injEq, and_true] at this
        exact hn.2.1.1 (this ▸ hy)

/-- A side is no side when read backwards. -/
theorem not_mem_sides_swap (hd : Disc w D) {i j : U} (hj : (i, j) ∈ sides w) :
    (j, i) ∉ sides w := fun e => by
  obtain ⟨L, h₀, h₁, h₂, h₃, -⟩ := hd.exists_star e hj
  match L, h₃ with
  | a :: b :: l, _ =>
    obtain rfl : a = j := by simpa using h₀
    rw [List.getLast?_cons_cons] at h₁
    exact (List.nodup_cons.1 (List.nodup_cons.1 h₂).2).1 (List.mem_of_getLast? h₁)

omit [DecidableEq V] in
/-- **Every side has one triangle, with an inner third vertex.** -/
theorem exists_apex (hd : Disc w D) (hπ : IsImmersed π w D) : ∃ ap, IsApex w D ap := by
  have : ∀ p : U × U, ∃ x, p ∈ sides w → x ∉ w ∧ {p.1, p.2, x} ∈ D ∧
      ∀ t ∈ D, p.1 ∈ t → p.2 ∈ t → t = {p.1, p.2, x} := by
    rintro ⟨i, j⟩
    by_cases hp : (i, j) ∈ sides w
    swap
    · exact ⟨i, fun e => absurd e hp⟩
    obtain ⟨-, h, hh⟩ := exists_mem_sides (mem_of_mem_sides hp).1
    obtain ⟨l, hl, hn, hlw, -, hfan⟩ := exists_inner_star hd hπ hh hp
    refine ⟨l.getLast hl, fun _ => ⟨hlw _ (List.getLast_mem hl), ?_, fun t ht hit hjt => ?_⟩⟩
    · have : ({i, l.getLast hl, j} : Finset U) ∈ D.filter (i ∈ ·) := by
        rw [hfan]
        obtain ⟨m, z, rfl⟩ : ∃ m z, l = m ++ [z] :=
          ⟨_, _, (List.dropLast_append_getLast hl).symm⟩
        rw [show h :: (m ++ [z] ++ [j]) = (h :: m) ++ z :: [j] by simp, fan_append_cons]
        simp [fan_cons_cons]
      have e : ({i, l.getLast hl, j} : Finset U) = {i, j, l.getLast hl} := by ext; simp; tauto
      exact e ▸ (Finset.mem_filter.1 this).1
    · have htf : t ∈ fan i (h :: (l ++ [j])) := hfan ▸ Finset.mem_filter.2 ⟨ht, hit⟩
      obtain ⟨m, z, rfl⟩ : ∃ m z, l = m ++ [z] := ⟨_, _, (List.dropLast_append_getLast hl).symm⟩
      rw [show h :: (m ++ [z] ++ [j]) = (h :: m) ++ z :: [j] by simp, fan_append_cons] at htf
      rcases Finset.mem_union.1 htf with e | e
      · exfalso
        simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false, not_or] at hn
        rcases (mem_of_mem_fan e).2 j hjt with e | e
        · exact hn.1.2.2 e.symm
        · simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
            or_false] at e
          rcases e with e | e | e
          · exact hn.2.1.2 e.symm
          · exact hn.2.2.2.2 j (Or.inl e) j rfl rfl
          · exact hn.2.2.2.2 j (Or.inr e) j rfl rfl
      · simp only [fan_cons_cons, fan_singleton, insert_empty_eq, Finset.mem_singleton] at e
        rw [e, List.getLast_concat]
        ext; simp; tauto
  choose ap hap using this
  exact ⟨ap, fun p hp => hap p hp⟩

omit [DecidableEq U] in
/-- A triangle whose image contains the image of an inner vertex contains that vertex. -/
theorem mem_of_inner_mem_image (hπ : IsImmersed π w D) {t s : Finset U} {y : U} (ht : t ∈ D)
    (hs : s ∈ D) (hys : y ∈ s) (hyw : y ∉ w) (h : π y ∈ t.image π) : y ∈ t := by
  obtain ⟨z, hz, e⟩ := Finset.mem_image.1 h
  exact hπ.injOn_inner s hs y hys t ht z hz hyw e.symm ▸ hz

omit [DecidableEq V] in
/-- A vertex over the image of a corner is a corner. -/
theorem mem_rim_of_eq (hd : Disc w D) (hπ : IsImmersed π w D) {t : Finset U} {z i : U}
    (ht : t ∈ D) (hz : z ∈ t) (hi : i ∈ w) (e : π z = π i) : z ∈ w := by
  by_contra hzw
  obtain ⟨s, hs, his⟩ := hd.exists_mem hi
  exact hzw (hπ.injOn_inner t ht z hz s hs i his hzw e ▸ hi)

omit [DecidableEq V] in
/-- The image of an inner vertex is off the image of the rim. -/
theorem notMem_rimImage (hd : Disc w D) (hπ : IsImmersed π w D) {t : Finset U} {y : U}
    (ht : t ∈ D) (hy : y ∈ t) (hyw : y ∉ w) : π y ∉ rimImage π w := fun h => by
  obtain ⟨i, hi, e⟩ := List.mem_map.1 h
  exact hyw (mem_rim_of_eq hd hπ ht hy hi e.symm)

omit [DecidableEq V] in
/-- A new vertex is off the image of the rim. -/
theorem fresh_notMem_rimImage (hd : Disc w D) (hf : IsFresh π q w D) {i : U} (hi : i ∈ w) :
    q i ∉ rimImage π w := fun h => by
  obtain ⟨j, hj, e⟩ := List.mem_map.1 h
  obtain ⟨s, hs, hjs⟩ := hd.exists_mem hj
  exact hf.2 i hi s hs j hjs e

/-- A corner and an inner vertex of one triangle determine the corner by its image. -/
theorem mem_of_corner_mem_image (hd : Disc w D) (hπ : IsImmersed π w D) {t s : Finset U}
    {y i : U} (ht : t ∈ D) (hyt : y ∈ t) (hyw : y ∉ w) (hs : s ∈ D) (hys : y ∈ s) (his : i ∈ s)
    (hiw : i ∈ w) (h : π i ∈ t.image π) : i ∈ t := by
  obtain ⟨z, hz, e⟩ := Finset.mem_image.1 h
  exact hπ.corner_inj t ht s hs y hyt hys hyw z hz i his
    (mem_rim_of_eq hd hπ ht hz hiw e) hiw e ▸ hz

/-- The triangles at sides and the others make up the disc. -/
theorem eq_inner_union_side (hap : IsApex w D ap) :
    D = innerTriangles w D ∪ (sides w).toFinset.image fun p => {p.1, p.2, ap p} := by
  ext t
  simp only [innerTriangles, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
    List.mem_toFinset]
  refine ⟨fun ht => ?_, ?_⟩
  · by_cases h : ∀ p ∈ sides w, p.1 ∈ t → p.2 ∉ t
    · exact Or.inl ⟨ht, h⟩
    · push Not at h
      obtain ⟨p, hp, h₁, h₂⟩ := h
      exact Or.inr ⟨p, hp, ((hap p hp).2.2 t ht h₁ h₂).symm⟩
  · rintro (⟨ht, -⟩ | ⟨p, hp, rfl⟩)
    exacts [ht, (hap p hp).2.1]

/-- Putting the new vertices into the triangles at the sides. -/
theorem reach_splits (hd : Disc w D) (hπ : IsImmersed π w D) (hap : IsApex w D ap)
    (hf : IsFresh π q w D) :
    Reach (rimImage π w) (D.image (Finset.image π)) (collarState π q w D ap ∅) := by
  let side : U × U → Finset U := fun p => {p.1, p.2, ap p}
  let T : Finset (U × U) → Finset (Finset V) := fun J =>
    (D \ J.image side).image (Finset.image π) ∪ J.image (fun p => {π p.1, π p.2, q p.1}) ∪
      J.image (firstHalf π q w ap ∅) ∪ J.image (secondHalf π q ap ∅)
  have hmoved : moved π q w ∅ = π := funext fun y => by simp [moved]
  have hfin : T (sides w).toFinset = collarState π q w D ap ∅ := by
    have e : D \ (sides w).toFinset.image side = innerTriangles w D := by
      ext t
      simp only [innerTriangles, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image,
        List.mem_toFinset]
      refine and_congr_right fun ht => ⟨fun h p hp h₁ h₂ => ?_, ?_⟩
      · exact h ⟨p, hp, ((hap p hp).2.2 t ht h₁ h₂).symm⟩
      · rintro h ⟨p, hp, rfl⟩
        exact h p hp (by simp [side]) (by simp [side])
    simp only [T, e, collarState, hmoved]
    ext
    simp only [Finset.mem_union]
    tauto
  suffices ∀ J : Finset (U × U), (∀ p ∈ J, p ∈ sides w) →
      Reach (rimImage π w) (D.image (Finset.image π)) (T J) by
    rw [← hfin]
    exact this _ fun p hp => List.mem_toFinset.1 hp
  intro J
  induction J using Finset.induction with
  | empty =>
    intro _
    simp only [T, Finset.image_empty, Finset.sdiff_empty, Finset.union_empty]
    exact .refl
  | @insert p J hpJ ih =>
    intro hJ
    refine (ih fun r hr => hJ r (Finset.mem_insert_of_mem hr)).tail ?_
    have hp := hJ p (Finset.mem_insert_self _ _)
    obtain ⟨hxw, hpD, huniq⟩ := hap p hp
    obtain ⟨hiw, hjw⟩ := mem_of_mem_sides hp
    have hpimg : side p ∉ J.image side := by
      intro e
      obtain ⟨r, hr, e⟩ := Finset.mem_image.1 e
      have hr' := hJ r (Finset.mem_insert_of_mem hr)
      obtain ⟨hr₁, hr₂⟩ := mem_of_mem_sides hr'
      have hin : ∀ y ∈ w, y ∈ side p → y = p.1 ∨ y = p.2 := fun y hy hys => by
        simp only [side, Finset.mem_insert, Finset.mem_singleton] at hys
        rcases hys with h | h | h
        exacts [Or.inl h, Or.inr h, absurd (h ▸ hy) hxw]
      rcases hin r.1 hr₁ (e ▸ by simp [side]) with h₁ | h₁
      · exact hpJ (sides_inj hd.nodup hp hr' (Or.inl h₁.symm) ▸ hr)
      · rcases hin r.2 hr₂ (e ▸ by simp [side]) with h₂ | h₂
        · exact not_mem_sides_swap hd hp (by rw [← h₁, ← h₂]; exact hr')
        · exact hpJ (sides_inj hd.nodup hp hr' (Or.inr h₂.symm) ▸ hr)
    let R := (D \ (insert p J).image side).image (Finset.image π) ∪
      J.image (fun p => {π p.1, π p.2, q p.1}) ∪
      J.image (firstHalf π q w ap ∅) ∪ J.image (secondHalf π q ap ∅)
    have e₁ : T J = insert {π p.1, π p.2, π (ap p)} R := by
      have hs : D \ J.image side = insert (side p) (D \ (insert p J).image side) := by
        rw [Finset.image_insert, Finset.sdiff_insert, Finset.insert_erase]
        exact Finset.mem_sdiff.2 ⟨hpD, hpimg⟩
      simp only [T, R, hs, Finset.image_insert, Finset.insert_union, side, Finset.image_singleton]
    have e₂ : T (insert p J) = insert {q p.1, π p.2, π (ap p)}
        (insert {π p.1, q p.1, π (ap p)} (insert {π p.1, π p.2, q p.1} R)) := by
      have p₁ : secondHalf π q ap ∅ p = {q p.1, π p.2, π (ap p)} := by
        simp only [secondHalf, Finset.notMem_empty, if_false]
        ext; simp; tauto
      simp only [T, R, Finset.image_insert, firstHalf, moved, Finset.notMem_empty, if_false, p₁,
        Finset.insert_union, Finset.union_insert]
    rw [e₁, e₂]
    have hq₁ := fun y hy => hf.2 p.1 hiw _ hpD y hy
    have hxi : π (ap p) ≠ π p.1 := fun e => hxw (hπ.injOn_inner _ hpD (ap p) (by simp) _ hpD p.1
      (by simp) hxw e ▸ hiw)
    have hxj : π (ap p) ≠ π p.2 := fun e => hxw (hπ.injOn_inner _ hpD (ap p) (by simp) _ hpD p.2
      (by simp) hxw e ▸ hjw)
    refine Step.split ?_ ?_ ?_ (fresh_notMem_rimImage hd hf hiw)
    · simp [List.nodup_cons, hπ.side_ne p hp, hxi.symm, hxj.symm, hq₁ p.1 (by simp),
        hq₁ p.2 (by simp), hq₁ (ap p) (by simp)]
    · intro e
      simp only [R, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff] at e
      rcases e with ((⟨t, ⟨ht, htside⟩, e⟩ | ⟨r, hr, e⟩) | ⟨r, hr, e⟩) | ⟨r, hr, e⟩
      · have hmem : ∀ y ∈ side p, π y ∈ t.image π := fun y hy => by
          rw [e]
          simp only [side, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> simp
        have hxt := mem_of_inner_mem_image hπ ht hpD (y := ap p) (by simp) hxw
          (hmem _ (by simp [side]))
        have hit := mem_of_corner_mem_image hd hπ ht hxt hxw hpD (by simp) (i := p.1) (by simp)
          hiw (hmem _ (by simp [side]))
        have hjt := mem_of_corner_mem_image hd hπ ht hxt hxw hpD (by simp) (i := p.2) (by simp)
          hjw (hmem _ (by simp [side]))
        exact htside ⟨p, Finset.mem_insert_self _ _, (huniq t ht hit hjt).symm⟩
      all_goals
        have hr' := hJ r (Finset.mem_insert_of_mem hr)
        have hmem : q r.1 ∈ ({π p.1, π p.2, π (ap p)} : Finset V) := by
          rw [← e]
          simp [firstHalf, secondHalf]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;>
          exact hf.2 r.1 (mem_of_mem_sides hr').1 _ hpD _ (by simp) h.symm
    · intro t ht hqt
      simp only [R, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff] at ht
      have hne : ∀ r ∈ J, q p.1 ≠ q r.1 := fun r hr e => hpJ (by
        have hr' := hJ r (Finset.mem_insert_of_mem hr)
        exact sides_inj hd.nodup hp hr' (Or.inl (hf.1 _ hiw _ (mem_of_mem_sides hr').1 e)) ▸ hr)
      rcases ht with ((⟨t', ⟨ht', -⟩, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩
      · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hqt
        exact hf.2 p.1 hiw t' ht' y hy e
      all_goals
        have hrD := (hap r (hJ r (Finset.mem_insert_of_mem hr))).2.1
        simp only [firstHalf, secondHalf, moved, Finset.notMem_empty, if_false,
          Finset.mem_insert, Finset.mem_singleton] at hqt
        rcases hqt with h | h | h <;>
          first
            | exact hne r hr h
            | exact hf.2 p.1 hiw _ hrD _ (by simp) h.symm

omit [DecidableEq V] in
theorem moved_of_notMem {Q : Finset U} {y : U} (h : y ∉ Q) : moved π q w Q y = π y :=
  if_neg h

omit [DecidableEq V] in
/-- A value of `moved` that is the image of an inner vertex comes from that vertex. -/
theorem eq_of_moved_eq_inner (hd : Disc w D) (hπ : IsImmersed π w D) (hf : IsFresh π q w D)
    {Q : Finset U} (hQ : ∀ i ∈ Q, i ∈ w) {t s : Finset U} {z y : U} (ht : t ∈ D) (hz : z ∈ t)
    (hs : s ∈ D) (hy : y ∈ s) (hyw : y ∉ w) (e : moved π q w Q z = π y) : z ∉ Q ∧ z = y := by
  by_cases hzQ : z ∈ Q
  · obtain ⟨-, g, hg⟩ := exists_mem_sides (hQ z hzQ)
    rw [moved, if_pos hzQ, shift_of_mem hd.nodup hg] at e
    exact absurd e.symm (hf.2 g (mem_of_mem_sides hg).1 s hs y hy)
  · rw [moved_of_notMem hzQ] at e
    exact ⟨hzQ, (hπ.injOn_inner s hs y hy t ht z hz hyw e.symm).symm⟩

omit [DecidableEq V] in
/-- A value of `moved` that is the image of a corner is taken at an unmoved vertex. -/
theorem notMem_of_moved_eq_corner (hd : Disc w D) (hf : IsFresh π q w D)
    {Q : Finset U} (hQ : ∀ i ∈ Q, i ∈ w) {z i : U} (hi : i ∈ w)
    (e : moved π q w Q z = π i) : z ∉ Q := fun hzQ => by
  obtain ⟨-, g, hg⟩ := exists_mem_sides (hQ z hzQ)
  rw [moved, if_pos hzQ, shift_of_mem hd.nodup hg] at e
  obtain ⟨s, hs, his⟩ := hd.exists_mem hi
  exact hf.2 g (mem_of_mem_sides hg).1 s hs i his e.symm

omit [DecidableEq V] in
/-- A new vertex among the values of `moved` is that of the side before a moved corner. -/
theorem eq_of_moved_eq_fresh (hd : Disc w D) (hf : IsFresh π q w D) {Q : Finset U}
    (hQ : ∀ i ∈ Q, i ∈ w) {t : Finset U} {z g : U} (ht : t ∈ D) (hz : z ∈ t) (hg : g ∈ w)
    (e : moved π q w Q z = q g) : z ∈ Q ∧ (g, z) ∈ sides w := by
  by_cases hzQ : z ∈ Q
  · obtain ⟨-, g', hg'⟩ := exists_mem_sides (hQ z hzQ)
    rw [moved, if_pos hzQ, shift_of_mem hd.nodup hg'] at e
    exact ⟨hzQ, hf.1 g' (mem_of_mem_sides hg').1 g hg e ▸ hg'⟩
  · rw [moved_of_notMem hzQ] at e
    exact absurd e (hf.2 g hg t ht z hz)

/-- The triangles of a state that stay when the corner `i` between `h` and `j` is moved. -/
def restState (π q : U → V) (w : List U) (D : Finset (Finset U)) (ap : U × U → U) (Q : Finset U)
    (h i j : U) : Finset (Finset V) :=
  (sides w).toFinset.image (fun p => {π p.1, π p.2, q p.1}) ∪
    ((innerTriangles w D).filter (i ∉ ·)).image (Finset.image (moved π q w Q)) ∪
    ((sides w).toFinset.erase (i, j)).image (firstHalf π q w ap Q) ∪
    ((sides w).toFinset.erase (h, i)).image (secondHalf π q ap Q)

/-- A state is the part that stays and three kinds of triangles at the corner. -/
theorem collarState_eq {h i j : U} (Q : Finset U) (hh : (h, i) ∈ sides w)
    (hj : (i, j) ∈ sides w) :
    collarState π q w D ap Q = insert (secondHalf π q ap Q (h, i))
      (insert (firstHalf π q w ap Q (i, j)) (restState π q w D ap Q h i j ∪
        ((innerTriangles w D).filter (i ∈ ·)).image (Finset.image (moved π q w Q)))) := by
  have e₁ : (sides w).toFinset.image (firstHalf π q w ap Q) = insert (firstHalf π q w ap Q (i, j))
      (((sides w).toFinset.erase (i, j)).image (firstHalf π q w ap Q)) := by
    rw [← Finset.image_insert, Finset.insert_erase (List.mem_toFinset.2 hj)]
  have e₂ : (sides w).toFinset.image (secondHalf π q ap Q) = insert (secondHalf π q ap Q (h, i))
      (((sides w).toFinset.erase (h, i)).image (secondHalf π q ap Q)) := by
    rw [← Finset.image_insert, Finset.insert_erase (List.mem_toFinset.2 hh)]
  have e₃ : (innerTriangles w D).image (Finset.image (moved π q w Q)) =
      ((innerTriangles w D).filter (i ∈ ·)).image (Finset.image (moved π q w Q)) ∪
        ((innerTriangles w D).filter (i ∉ ·)).image (Finset.image (moved π q w Q)) := by
    rw [← Finset.image_union, Finset.filter_union_filter_not_eq]
  simp only [collarState, restState, e₁, e₂, e₃]
  ext
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

/-- The part that stays does not see the corner. -/
theorem restState_insert (hd : Disc w D) {h i j : U} {Q : Finset U} (hh : (h, i) ∈ sides w)
    (hj : (i, j) ∈ sides w) :
    restState π q w D ap (insert i Q) h i j = restState π q w D ap Q h i j := by
  have hm : ∀ y, y ≠ i → moved π q w (insert i Q) y = moved π q w Q y := fun y hy => by
    simp [moved, hy]
  simp only [restState]
  congr 1
  · congr 1
    · congr 1
      refine Finset.image_congr fun t ht => Finset.image_congr fun y hy => hm y ?_
      rintro rfl
      exact (Finset.mem_filter.1 ht).2 hy
    · refine Finset.image_congr fun p hp => ?_
      rw [Finset.mem_coe, Finset.mem_erase, List.mem_toFinset] at hp
      simp only [firstHalf]
      rw [hm p.1 fun e => hp.1 (sides_inj hd.nodup hp.2 hj (Or.inl e))]
  · refine Finset.image_congr fun p hp => ?_
    rw [Finset.mem_coe, Finset.mem_erase, List.mem_toFinset] at hp
    have : p.2 ≠ i := fun e => hp.1 (sides_inj hd.nodup hp.2 hh (Or.inr e))
    simp [secondHalf, this]

omit [DecidableEq V] in
/-- At a corner the inner triangles are the fan along the inner vertices of its star. -/
theorem filter_innerTriangles (hπ : IsImmersed π w D) {h i j : U} {l : List U}
    (hh : (h, i) ∈ sides w) (hj : (i, j) ∈ sides w) (hl : l ≠ []) (hlw : ∀ y ∈ l, y ∉ w)
    (hfan : D.filter (i ∈ ·) = fan i (h :: (l ++ [j]))) :
    (innerTriangles w D).filter (i ∈ ·) = fan i l := by
  have hmid : ∀ t ∈ fan i l, ∀ p ∈ sides w, p.1 ∈ t → p.2 ∈ t → p.1 = i ∧ p.2 = i :=
    fun t ht p hp h₁ h₂ => by
      obtain ⟨m₁, m₂⟩ := mem_of_mem_sides hp
      exact ⟨((mem_of_mem_fan ht).2 _ h₁).resolve_right fun e => hlw _ e m₁,
        ((mem_of_mem_fan ht).2 _ h₂).resolve_right fun e => hlw _ e m₂⟩
  obtain ⟨y, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨m, z, hmz⟩ : ∃ m z, y :: l' = m ++ [z] :=
    ⟨_, _, (List.dropLast_append_getLast hl).symm⟩
  have hfan' : D.filter (i ∈ ·) = insert {i, h, y} (insert {i, z, j} (fan i (y :: l'))) := by
    rw [hfan, show h :: (y :: l' ++ [j]) = h :: y :: (l' ++ [j]) from rfl, fan_cons_cons,
      show y :: (l' ++ [j]) = m ++ z :: [j] by rw [← List.cons_append, hmz]; simp,
      fan_append_cons, ← hmz, fan_cons_cons i z j, fan_singleton]
    simp
  rw [innerTriangles, Finset.filter_comm, hfan']
  ext t
  simp only [Finset.mem_filter, Finset.mem_insert]
  refine ⟨?_, fun ht => ⟨Or.inr (Or.inr ht), fun p hp h₁ h₂ => ?_⟩⟩
  · rintro ⟨rfl | rfl | ht, hside⟩
    · exact absurd (by simp) (hside _ hh (by simp))
    · exact absurd (by simp) (hside _ hj (by simp))
    · exact ht
  · obtain ⟨e₁, e₂⟩ := hmid t ht p hp h₁ h₂
    exact hπ.side_ne p hp (by rw [e₁, e₂])

/-- **Moving one corner** onto the new vertices of its two sides by flips. -/
theorem reach_move (hd : Disc w D) (hπ : IsImmersed π w D) (hap : IsApex w D ap)
    (hf : IsFresh π q w D) {Q : Finset U} (hQ : ∀ g ∈ Q, g ∈ w) {i : U} (hi : i ∈ w)
    (hiQ : i ∉ Q) :
    Reach (rimImage π w) (collarState π q w D ap Q) (collarState π q w D ap (insert i Q)) := by
  obtain ⟨⟨j, hj⟩, h, hh⟩ := exists_mem_sides hi
  obtain ⟨l, hl, hn, hlw, hlD, hfan⟩ := exists_inner_star hd hπ hh hj
  obtain ⟨hhw, -⟩ := mem_of_mem_sides hh
  obtain ⟨-, hjw⟩ := mem_of_mem_sides hj
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨hih, hil, hij⟩, ⟨hhl, hhj⟩, hln, -, hlj⟩ := hn
  have hinner := filter_innerTriangles hπ hh hj hl hlw hfan
  obtain ⟨hQl, hQ'l⟩ : (∀ y ∈ l, y ∉ Q) ∧ ∀ y ∈ l, y ∉ insert i Q :=
    ⟨fun y hy e => hlw y hy (hQ y e), fun y hy e => by
      rcases Finset.mem_insert.1 e with e | e
      exacts [hlw y hy (e ▸ hi), hlw y hy (hQ y e)]⟩
  have hm : ∀ Q' : Finset U, (∀ y ∈ l, y ∉ Q') → l.map (moved π q w Q') = l.map π :=
    fun Q' h' => List.map_congr_left fun y hy => moved_of_notMem (h' y hy)
  have hmi : moved π q w (insert i Q) i = q h := by
    rw [moved, if_pos (Finset.mem_insert_self _ _), shift_of_mem hd.nodup hh]
  -- the apexes of the two sides are the ends of the fan
  obtain ⟨y₀, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨m, z, hmz⟩ : ∃ m z, y₀ :: l' = m ++ [z] :=
    ⟨_, _, (List.dropLast_append_getLast hl).symm⟩
  have hzl : z ∈ y₀ :: l' := hmz ▸ by simp
  have happ : ∀ {p : U × U}, p ∈ sides w → ∀ {x : U}, x ∉ w → ({i, p.1, p.2, x} : Finset U) ∈
      D.filter (i ∈ ·) → ap p = x := by
    intro p hp x hx ht
    obtain ⟨hxw, -, huniq⟩ := hap p hp
    have e := huniq _ (Finset.mem_filter.1 ht).1 (by simp) (by simp)
    have : x ∈ ({p.1, p.2, ap p} : Finset U) := e ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    obtain ⟨m₁, m₂⟩ := mem_of_mem_sides hp
    rcases this with e | e | e
    exacts [absurd (e ▸ m₁) hx, absurd (e ▸ m₂) hx, e.symm]
  have hy₀ : ap (h, i) = y₀ := by
    refine happ hh (hlw y₀ (by simp)) ?_
    have e : ({i, h, i, y₀} : Finset U) = {i, h, y₀} := by ext; simp; tauto
    rw [hfan, e, show h :: (y₀ :: l' ++ [j]) = h :: y₀ :: (l' ++ [j]) from rfl, fan_cons_cons]
    exact Finset.mem_insert_self _ _
  have hz : ap (i, j) = z := by
    refine happ hj (hlw z hzl) ?_
    have e : ({i, i, j, z} : Finset U) = {i, z, j} := by ext; simp; tauto
    rw [hfan, e, hmz, show h :: (m ++ [z] ++ [j]) = (h :: m) ++ z :: [j] by simp, fan_append_cons]
    simp [fan_cons_cons]
  have hsplit : (y₀ :: l').map π ++ [q i] = m.map π ++ π z :: [q i] := by simp [hmz]
  have e₁ : collarState π q w D ap Q = restState π q w D ap Q h i j ∪
      fan (π i) (q h :: ((y₀ :: l').map π ++ [q i])) := by
    have p₁ : secondHalf π q ap Q (h, i) = {π i, q h, π y₀} := by simp [secondHalf, hiQ, hy₀]
    have p₂ : firstHalf π q w ap Q (i, j) = {π i, π z, q i} := by
      simp only [firstHalf, moved_of_notMem hiQ, hz]
      ext; simp; tauto
    have p₃ : fan (π i) (q h :: ((y₀ :: l').map π ++ [q i])) =
        insert {π i, q h, π y₀} (insert {π i, π z, q i} (fan (π i) ((y₀ :: l').map π))) := by
      rw [List.map_cons, List.cons_append, fan_cons_cons, ← List.cons_append, ← List.map_cons,
        hsplit, fan_append_cons, fan_cons_cons, fan_singleton, hmz]
      simp
    rw [collarState_eq Q hh hj, hinner, fan_image, hm Q hQl, moved_of_notMem hiQ, p₁, p₂, p₃]
    simp only [Finset.union_insert]
  have e₂ : collarState π q w D ap (insert i Q) = insert {π i, q h, q i}
      (restState π q w D ap Q h i j ∪ fan (q h) ((y₀ :: l').map π ++ [q i])) := by
    have p₁ : secondHalf π q ap (insert i Q) (h, i) = {π i, q h, q i} := by
      simp only [secondHalf, Finset.mem_insert_self, if_true]
      ext; simp; tauto
    have p₂ : firstHalf π q w ap (insert i Q) (i, j) = {q h, π z, q i} := by
      simp only [firstHalf, hmi, hz]
      ext; simp; tauto
    have p₃ : fan (q h) ((y₀ :: l').map π ++ [q i]) =
        insert {q h, π z, q i} (fan (q h) ((y₀ :: l').map π)) := by
      rw [hsplit, fan_append_cons, fan_cons_cons, fan_singleton, hmz]
      simp
    rw [collarState_eq _ hh hj, restState_insert hd hh hj, hinner, fan_image, hm _ hQ'l, hmi, p₁,
      p₂, p₃]
    simp only [Finset.union_insert]
  have hlast : ((y₀ :: l').map π ++ [q i]).getLast (by simp) = q i := List.getLast_concat
  rw [e₁, e₂]
  have hvert : ∀ y ∈ y₀ :: l', ∃ t ∈ D, i ∈ t ∧ y ∈ t := hlD
  have hπy : ∀ y ∈ y₀ :: l', ∀ g ∈ w, π y ≠ π g ∧ π y ≠ q g := fun y hy g hg => by
    obtain ⟨t, ht, -, hyt⟩ := hvert y hy
    exact ⟨fun e => hlw y hy (mem_rim_of_eq hd hπ ht hyt hg e), hf.2 g hg t ht y hyt⟩
  obtain ⟨s₀, hs₀, his₀⟩ := hd.exists_mem hi
  have hih' : h ≠ i := fun e => hih e.symm
  have key := reach_sweep (P := rimImage π w) (v := π i) (q := q h)
    (l := (y₀ :: l').map π ++ [q i]) (by simp) (R := restState π q w D ap Q h i j) ?_ ?_ ?_ ?_
    (fresh_notMem_rimImage hd hf hhw)
  · rwa [hlast] at key
  · have hnd : ((y₀ :: l').map π).Nodup := (List.nodup_map_iff_inj_on hln).2 fun y hy y' hy' e => by
      obtain ⟨t, ht, -, hyt⟩ := hvert y hy
      obtain ⟨t', ht', -, hyt'⟩ := hvert y' hy'
      exact hπ.injOn_inner t ht y hyt t' ht' y' hyt' (hlw y hy) e
    have hdis : ∀ a ∈ (y₀ :: l').map π, ∀ b ∈ [q i], a ≠ b := fun a ha b hb e => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      exact (hπy y hy i hi).2 (e.trans (List.mem_singleton.1 hb))
    refine List.nodup_cons.2 ⟨fun e => ?_, List.nodup_cons.2 ⟨fun e => ?_,
      List.nodup_append.2 ⟨hnd, List.nodup_singleton _, hdis⟩⟩⟩
    · rcases List.mem_cons.1 e with e | e
      · exact hf.2 h hhw s₀ hs₀ i his₀ e
      · rcases List.mem_append.1 e with e | e
        · obtain ⟨y, hy, e⟩ := List.mem_map.1 e
          exact (hπy y hy i hi).1 e
        · exact hf.2 i hi s₀ hs₀ i his₀ (List.mem_singleton.1 e)
    · rcases List.mem_append.1 e with e | e
      · obtain ⟨y, hy, e⟩ := List.mem_map.1 e
        exact (hπy y hy h hhw).2 e
      · exact hih' (hf.1 h hhw i hi (List.mem_singleton.1 e))
  · -- no other triangle has the corner and an inner vertex of its star
    intro t ht hit y hy hyt
    rw [List.dropLast_concat, List.mem_map] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    obtain ⟨s, hs, his, hys⟩ := hvert y hy
    have hyw := hlw y hy
    simp only [restState, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_filter, List.mem_toFinset] at ht
    rcases ht with ((⟨p, hp, rfl⟩ | ⟨t, ⟨ht', hit'⟩, rfl⟩) | ⟨p, ⟨hne, hp⟩, rfl⟩) |
      ⟨p, ⟨hne, hp⟩, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
      obtain ⟨m₁, m₂⟩ := mem_of_mem_sides hp
      rcases hyt with e | e | e
      exacts [(hπy y hy _ m₁).1 e, (hπy y hy _ m₂).1 e, (hπy y hy _ m₁).2 e]
    · have ht'D := (Finset.mem_filter.1 ht').1
      obtain ⟨z', hz', e⟩ := Finset.mem_image.1 hyt
      obtain ⟨-, rfl⟩ := eq_of_moved_eq_inner hd hπ hf hQ ht'D hz' hs hys hyw e
      obtain ⟨g, hg, e'⟩ := Finset.mem_image.1 hit
      rw [moved_of_notMem (notMem_of_moved_eq_corner hd hf hQ hi e')] at e'
      exact hit' (mem_of_corner_mem_image hd hπ ht'D hz' hyw hs hys his hi
        (e' ▸ Finset.mem_image_of_mem π hg))
    all_goals
      obtain ⟨hxw, hpD, -⟩ := hap p hp
      obtain ⟨m₁, m₂⟩ := mem_of_mem_sides hp
      have hxi : π i ≠ π (ap p) := fun e => hxw (mem_rim_of_eq hd hπ hpD (by simp) hi e.symm)
    · simp only [firstHalf, Finset.mem_insert, Finset.mem_singleton] at hyt hit
      have hy' : y = ap p := by
        rcases hyt with e | e | e
        · have := (eq_of_moved_eq_inner hd hπ hf hQ hpD (z := p.1) (by simp) hs hys hyw e.symm).2
          exact absurd (this ▸ m₁) hyw
        · exact absurd e (hπy y hy _ m₁).2
        · exact hπ.injOn_inner s hs y hys _ hpD (ap p) (by simp) hyw e
      rcases hit with e | e | e
      · have hg := notMem_of_moved_eq_corner hd hf hQ hi e.symm
        rw [moved_of_notMem hg] at e
        have := hπ.corner_inj s hs _ hpD y hys (by simp [hy']) hyw i his p.1 (by simp) hi m₁ e
        exact hne (sides_inj hd.nodup hp hj (Or.inl this.symm))
      · exact hf.2 _ m₁ s hs i his e
      · exact hxi e
    · by_cases hQp : p.2 ∈ Q
      · simp only [secondHalf, if_pos hQp, Finset.mem_insert, Finset.mem_singleton] at hyt
        rcases hyt with e | e | e
        exacts [(hπy y hy _ m₁).2 e, (hπy y hy _ m₂).1 e, (hπy y hy _ m₂).2 e]
      · simp only [secondHalf, if_neg hQp, Finset.mem_insert, Finset.mem_singleton] at hyt hit
        have hy' : y = ap p := by
          rcases hyt with e | e | e
          · exact absurd e (hπy y hy _ m₂).1
          · exact absurd e (hπy y hy _ m₁).2
          · exact hπ.injOn_inner s hs y hys _ hpD (ap p) (by simp) hyw e
        rcases hit with e | e | e
        · have := hπ.corner_inj s hs _ hpD y hys (by simp [hy']) hyw i his p.2 (by simp) hi m₂ e
          exact hne (sides_inj hd.nodup hp hh (Or.inr this.symm))
        · exact hf.2 _ m₁ s hs i his e
        · exact hxi e
  · -- the new vertex gets every new neighbour once
    intro t ht hqt y hy hyt
    rw [List.map_cons, List.cons_append, List.tail_cons, List.mem_append, List.mem_map,
      List.mem_singleton] at hy
    have hy' : (∃ x ∈ y₀ :: l', x ≠ y₀ ∧ π x = y) ∨ y = q i := hy.imp (fun ⟨x, hx, e⟩ =>
      ⟨x, List.mem_cons_of_mem _ hx, fun e' => (List.nodup_cons.1 hln).1 (e' ▸ hx), e⟩) id
    simp only [restState, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_filter, List.mem_toFinset] at ht
    rcases ht with ((⟨p, hp, rfl⟩ | ⟨t, ⟨ht', hit'⟩, rfl⟩) | ⟨p, ⟨hne, hp⟩, rfl⟩) |
      ⟨p, ⟨hne, hp⟩, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hyt hqt
      obtain ⟨m₁, m₂⟩ := mem_of_mem_sides hp
      obtain ⟨s₁, hs₁, hp₁⟩ := hd.exists_mem m₁
      obtain ⟨s₂, hs₂, hp₂⟩ := hd.exists_mem m₂
      have hph : p.1 = h := by
        rcases hqt with e | e | e
        exacts [absurd e.symm (hf.2 h hhw s₁ hs₁ _ hp₁), absurd e.symm (hf.2 h hhw s₂ hs₂ _ hp₂),
          hf.1 _ m₁ _ hhw e.symm]
      rcases hy' with ⟨x, hx, -, rfl⟩ | rfl
      · rcases hyt with e | e | e
        exacts [(hπy x hx _ m₁).1 e, (hπy x hx _ m₂).1 e, (hπy x hx _ m₁).2 e]
      · rcases hyt with e | e | e
        exacts [hf.2 i hi s₁ hs₁ _ hp₁ e.symm, hf.2 i hi s₂ hs₂ _ hp₂ e.symm,
          hih' ((hf.1 i hi _ m₁ e).trans hph).symm]
    · obtain ⟨g, hg, e⟩ := Finset.mem_image.1 hqt
      obtain ⟨hgQ, hgs⟩ :=
        eq_of_moved_eq_fresh hd hf hQ (Finset.mem_filter.1 ht').1 hg hhw e
      have := sides_inj hd.nodup hgs hh (Or.inl rfl)
      simp only [Prod.mk.injEq, true_and] at this
      exact hiQ (this ▸ hgQ)
    all_goals
      obtain ⟨hxw, hpD, -⟩ := hap p hp
      obtain ⟨m₁, m₂⟩ := mem_of_mem_sides hp
    · simp only [firstHalf, Finset.mem_insert, Finset.mem_singleton] at hyt hqt
      have hph : p.1 = h := by
        rcases hqt with e | e | e
        · obtain ⟨hgQ, hgs⟩ := eq_of_moved_eq_fresh hd hf hQ hpD (by simp) hhw e.symm
          have := sides_inj hd.nodup hgs hh (Or.inl rfl)
          simp only [Prod.mk.injEq, true_and] at this
          exact absurd (this ▸ hgQ) hiQ
        · exact hf.1 _ m₁ _ hhw e.symm
        · exact absurd e.symm (hf.2 h hhw _ hpD _ (by simp))
      obtain rfl : p = (h, i) := sides_inj hd.nodup hp hh (Or.inl hph)
      rw [hy₀] at hyt
      rcases hy' with ⟨x, hx, hx₀, rfl⟩ | rfl
      · obtain ⟨s, hs, -, hxs⟩ := hvert x hx
        rcases hyt with e | e | e
        · have := (eq_of_moved_eq_inner hd hπ hf hQ hpD (z := h) (by simp) hs hxs (hlw x hx)
            e.symm).2
          exact hlw x hx (this ▸ hhw)
        · exact (hπy x hx h hhw).2 e
        · obtain ⟨s', hs', -, hys'⟩ := hvert y₀ (by simp)
          exact hx₀ (hπ.injOn_inner s hs x hxs s' hs' y₀ hys' (hlw x hx) e)
      · rcases hyt with e | e | e
        · obtain ⟨-, hgs⟩ := eq_of_moved_eq_fresh hd hf hQ hpD (z := h) (by simp) hi e.symm
          exact not_mem_sides_swap hd hh hgs
        · exact hih' (hf.1 i hi h hhw e).symm
        · exact (hπy y₀ (by simp) i hi).2 e.symm
    · by_cases hQp : p.2 ∈ Q
      · simp only [secondHalf, if_pos hQp, Finset.mem_insert, Finset.mem_singleton] at hyt hqt
        rcases hqt with e | e | e
        · exact hne (sides_inj hd.nodup hp hh (Or.inl (hf.1 _ m₁ _ hhw e.symm)))
        · exact hf.2 h hhw _ hpD _ (by simp) e.symm
        · have hp2 : p.2 = h := hf.1 _ m₂ _ hhw e.symm
          rcases hy' with ⟨x, hx, -, rfl⟩ | rfl
          · rcases hyt with e | e | e
            exacts [(hπy x hx _ m₁).2 e, (hπy x hx _ m₂).1 e, (hπy x hx _ m₂).2 e]
          · rcases hyt with e | e | e
            · have hp1 : i = p.1 := hf.1 i hi _ m₁ e
              exact not_mem_sides_swap hd hh (show (i, h) ∈ sides w by rw [hp1, ← hp2]; exact hp)
            · exact hf.2 i hi _ hpD _ (by simp) e.symm
            · exact hih' ((hf.1 i hi _ m₂ e).trans hp2).symm
      · simp only [secondHalf, if_neg hQp, Finset.mem_insert, Finset.mem_singleton] at hqt
        rcases hqt with e | e | e
        · exact hf.2 h hhw _ hpD _ (by simp) e.symm
        · exact hne (sides_inj hd.nodup hp hh (Or.inl (hf.1 _ m₁ _ hhw e.symm)))
        · exact hf.2 h hhw _ hpD _ (by simp) e.symm
  · intro y hy
    rw [List.dropLast_concat, List.mem_map] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    obtain ⟨s, hs, -, hys⟩ := hvert y hy
    exact Or.inr (notMem_rimImage hd hπ hs hys (hlw y hy))

/-- **The disc is carried to its collar and the inner disc.** -/
theorem reach_collar (hd : Disc w D) (hπ : IsImmersed π w D) (hap : IsApex w D ap)
    (hf : IsFresh π q w D) :
    Reach (rimImage π w) (D.image (Finset.image π))
      (collar π q w ∪ D.image (Finset.image (shift π q w))) := by
  suffices ∀ Q : Finset U, (∀ g ∈ Q, g ∈ w) →
      Reach (rimImage π w) (D.image (Finset.image π)) (collarState π q w D ap Q) by
    have hend : collarState π q w D ap w.toFinset =
        collar π q w ∪ D.image (Finset.image (shift π q w)) := by
      have hm : ∀ y, moved π q w w.toFinset y = shift π q w y := fun y => by
        by_cases hy : y ∈ w
        · simp [moved, hy]
        · simp [moved, hy, shift_of_notMem hy]
      have e₁ : (innerTriangles w D).image (Finset.image (moved π q w w.toFinset)) =
          (innerTriangles w D).image (Finset.image (shift π q w)) :=
        congrArg (fun f => (innerTriangles w D).image (Finset.image f)) (funext hm)
      have e₂ : (sides w).toFinset.image (firstHalf π q w ap w.toFinset) =
          ((sides w).toFinset.image fun p => ({p.1, p.2, ap p} : Finset U)).image
            (Finset.image (shift π q w)) := by
        rw [Finset.image_image]
        refine Finset.image_congr fun p hp => ?_
        rw [Finset.mem_coe, List.mem_toFinset] at hp
        simp only [Function.comp_apply, firstHalf, hm, Finset.image_insert, Finset.image_singleton,
          shift_of_mem hd.nodup hp, shift_of_notMem (hap p hp).1]
      have e₃ : (sides w).toFinset.image (secondHalf π q ap w.toFinset) =
          (sides w).toFinset.image fun p => {q p.1, π p.2, q p.2} :=
        Finset.image_congr fun p hp => by
          rw [Finset.mem_coe, List.mem_toFinset] at hp
          simp [secondHalf, (mem_of_mem_sides hp).2]
      conv_rhs => rw [eq_inner_union_side hap, Finset.image_union]
      simp only [collarState, collar, e₁, e₂, e₃]
      ext
      simp only [Finset.mem_union]
      tauto
    rw [← hend]
    exact this _ fun g hg => List.mem_toFinset.1 hg
  intro Q
  induction Q using Finset.induction with
  | empty => exact fun _ => reach_splits hd hπ hap hf
  | @insert i Q hiQ ih =>
    intro hQ
    exact (ih fun g hg => hQ g (Finset.mem_insert_of_mem hg)).trans
      (reach_move hd hπ hap hf (fun g hg => hQ g (Finset.mem_insert_of_mem hg))
        (hQ i (Finset.mem_insert_self _ _)) hiQ)

/-- **The normal form.**  An immersed disc is carried to the normal form on any new vertices. -/
theorem reach_normalForm [Infinite V] (hd : Disc w D) (hπ : IsImmersed π w D)
    (hf : IsFresh π q w D) {c : V} (hcq : ∀ i ∈ w, c ≠ q i)
    (hc : ∀ t ∈ D, ∀ y ∈ t, π y ≠ c) :
    Reach (rimImage π w) (D.image (Finset.image π)) (normalForm π q c w) := by
  obtain ⟨ap, hap⟩ := exists_apex hd hπ
  refine (reach_collar hd hπ hap hf).trans ?_
  let σ := shift π q w
  have hval : ∀ y, (y ∉ w ∧ σ y = π y) ∨ ∃ g, (g, y) ∈ sides w ∧ g ∈ w ∧ σ y = q g := fun y => by
    by_cases hy : y ∈ w
    · obtain ⟨-, g, hg⟩ := exists_mem_sides hy
      exact Or.inr ⟨g, hg, (mem_of_mem_sides hg).1, shift_of_mem hd.nodup hg⟩
    · exact Or.inl ⟨hy, shift_of_notMem hy⟩
  have hinj : ∀ t ∈ D, ∀ y ∈ t, ∀ s ∈ D, ∀ z ∈ s, σ y = σ z → y = z := by
    intro t ht y hy s hs z hz e
    rcases hval y with ⟨hyw, ey⟩ | ⟨g, hg, hgw, ey⟩ <;>
      rcases hval z with ⟨hzw, ez⟩ | ⟨g', hg', hgw', ez⟩ <;> rw [ey, ez] at e
    · exact hπ.injOn_inner t ht y hy s hs z hz hyw e
    · exact absurd e (hf.2 g' hgw' t ht y hy)
    · exact absurd e.symm (hf.2 g hgw s hs z hz)
    · obtain rfl := hf.1 g hgw g' hgw' e
      have := sides_inj hd.nodup hg hg' (Or.inl rfl)
      simpa using this
  have hσd := hd.map σ hinj
  have hoff : ∀ t ∈ D.image (Finset.image σ), ∀ x ∈ t, x ∉ rimImage π w := by
    intro t ht x hx
    obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rcases hval y with ⟨hyw, ey⟩ | ⟨g, -, hgw, ey⟩
    · exact ey ▸ notMem_rimImage hd hπ ht' hy hyw
    · exact ey ▸ fresh_notMem_rimImage hd hf hgw
  -- a vertex of the collar is on the rim or one of the new vertices
  have hcol : ∀ t ∈ collar π q w, (∃ g ∈ w, π g ∈ t) ∧ (∀ x ∈ t, x ∈ rimImage π w ∨
      ∃ g ∈ w, x = q g) ∧ ∀ x ∈ t, ∀ x' ∈ t, x ∉ rimImage π w → x' ∉ rimImage π w → x ≠ x' →
        IsSide (w.map q) x x' := by
    intro t ht
    have hr : ∀ g ∈ w, π g ∈ rimImage π w := fun g hg => List.mem_map.2 ⟨g, hg, rfl⟩
    simp only [collar, Finset.mem_union, Finset.mem_image, List.mem_toFinset] at ht
    rcases ht with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> obtain ⟨m₁, m₂⟩ := mem_of_mem_sides hp <;>
      simp only [Finset.mem_insert, Finset.mem_singleton]
    · refine ⟨⟨p.1, m₁, by simp⟩, ?_, ?_⟩
      · rintro x (rfl | rfl | rfl)
        exacts [Or.inl (hr _ m₁), Or.inl (hr _ m₂), Or.inr ⟨_, m₁, rfl⟩]
      · rintro x (rfl | rfl | rfl) x' (rfl | rfl | rfl) h₁ h₂ hne <;>
          first
            | exact absurd (hr _ m₁) h₁ | exact absurd (hr _ m₂) h₁
            | exact absurd (hr _ m₁) h₂ | exact absurd (hr _ m₂) h₂
            | exact absurd rfl hne
    · refine ⟨⟨p.2, m₂, by simp⟩, ?_, ?_⟩
      · rintro x (rfl | rfl | rfl)
        exacts [Or.inr ⟨_, m₁, rfl⟩, Or.inl (hr _ m₂), Or.inr ⟨_, m₂, rfl⟩]
      · have hs : IsSide (w.map q) (q p.1) (q p.2) :=
          Or.inl (by rw [sides_map]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
        rintro x (rfl | rfl | rfl) x' (rfl | rfl | rfl) h₁ h₂ hne <;>
          first
            | exact hs | exact hs.symm
            | exact absurd (hr _ m₂) h₁ | exact absurd (hr _ m₂) h₂
            | exact absurd rfl hne
  -- the cone over the images of the corners is the cone over the new vertices
  have hcone : cone c (w.map σ) = cone c (w.map q) := by
    simp only [cone, sides_map]
    ext t
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨⟨h, i⟩, hp, rfl⟩, rfl⟩
      obtain ⟨-, g, hg⟩ := exists_mem_sides (mem_of_mem_sides hp).1
      exact ⟨_, ⟨(g, h), hg, rfl⟩, by
        simp [σ, shift_of_mem hd.nodup hg, shift_of_mem hd.nodup hp]⟩
    · rintro ⟨_, ⟨⟨g, h⟩, hp, rfl⟩, rfl⟩
      obtain ⟨⟨i, hi⟩, -⟩ := exists_mem_sides (mem_of_mem_sides hp).2
      exact ⟨_, ⟨(h, i), hi, rfl⟩, by
        simp [σ, shift_of_mem hd.nodup hi, shift_of_mem hd.nodup hp]⟩
  have hrim : ∀ x, (∃ g ∈ w, x = q g) → x ∈ w.map σ := by
    rintro x ⟨g, hg, rfl⟩
    obtain ⟨⟨i, hi⟩, -⟩ := exists_mem_sides hg
    exact List.mem_map.2 ⟨i, (mem_of_mem_sides hi).2, shift_of_mem hd.nodup hi⟩
  have hfin : (rimImage π w).Finite := List.finite_toSet _
  have key := hσd.reach_cone hfin (R := collar π q w) (c := c) hoff ?_ ?_ ?_ ?_ ?_
  · rw [hcone] at key
    exact key
  · intro hcP
    obtain ⟨i, hi, e⟩ := List.mem_map.1 hcP
    obtain ⟨s, hs, his⟩ := hd.exists_mem hi
    exact hc s hs i his e
  · intro t ht hct
    rcases Finset.mem_union.1 ht with ht | ht
    · rcases (hcol t ht).2.1 c hct with e | ⟨g, hg, e⟩
      · obtain ⟨i, hi, e⟩ := List.mem_map.1 e
        obtain ⟨s, hs, his⟩ := hd.exists_mem hi
        exact hc s hs i his e
      · exact hcq g hg e
    · obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hct
      rcases hval y with ⟨-, ey⟩ | ⟨g, -, hgw, ey⟩
      · exact hc t ht' y hy (ey.symm.trans e)
      · exact hcq g hgw (e.symm.trans ey)
  · intro t ht x hx s hs hxs
    rcases (hcol t ht).2.1 x hx with e | e
    · exact absurd e (hoff s hs x hxs)
    · exact hrim x e
  · intro t ht s hs x x' hx hx' hxs hxs' hne
    have hside := (hcol t ht).2.2 x hx x' hx' (hoff s hs x hxs) (hoff s hs x' hxs') hne
    have hσq : ∀ {x x'}, (x, x') ∈ sides (w.map q) → (x, x') ∈ sides (w.map σ) := by
      intro x x' e
      rw [sides_map, List.mem_map] at e ⊢
      obtain ⟨⟨g, h⟩, hp, e⟩ := e
      obtain ⟨⟨i, hi⟩, -⟩ := exists_mem_sides (mem_of_mem_sides hp).2
      refine ⟨(h, i), hi, ?_⟩
      simpa [σ, shift_of_mem hd.nodup hi, shift_of_mem hd.nodup hp] using e
    exact hside.imp hσq hσq
  · intro t ht e
    obtain ⟨g, hg, hgt⟩ := (hcol t e).1
    exact hoff t ht (π g) hgt (List.mem_map.2 ⟨g, hg, rfl⟩)

/-- **Two discs with one rim are joined by elementary steps.** -/
theorem reach_of_eqOn [Infinite V] {π' : U → V} {D' : Finset (Finset U)} (hd : Disc w D)
    (hπ : IsImmersed π w D) (hd' : Disc w D') (hπ' : IsImmersed π' w D')
    (he : ∀ i ∈ w, π i = π' i) :
    Reach (rimImage π w) (D.image (Finset.image π)) (D'.image (Finset.image π')) := by
  let avoid : Finset V :=
    D.biUnion (fun t => t.image π) ∪ D'.biUnion (fun t => t.image π')
  let e : {x : V // x ∉ avoid} → V := Subtype.val
  have : Infinite {x : V // x ∉ avoid} :=
    avoid.finite_toSet.infinite_compl.to_subtype
  let ν := Infinite.natEmbedding {x : V // x ∉ avoid}
  let q : U → V := fun i => e (ν (w.idxOf i + 1))
  let c : V := e (ν 0)
  have hout : ∀ n, e (ν n) ∉ avoid := fun n => (ν n).2
  have hfresh : ∀ {ρ : U → V} {E : Finset (Finset U)},
      (∀ t ∈ E, ∀ y ∈ t, ρ y ∈ avoid) → IsFresh ρ q w E := fun hE =>
    ⟨fun i hi j hj h => (List.idxOf_inj hi).1 (by
        simpa using ν.injective (Subtype.val_injective h)),
      fun i _ t ht y hy h => hout _ (h ▸ hE t ht y hy)⟩
  have h₁ : ∀ t ∈ D, ∀ y ∈ t, π y ∈ avoid := fun t ht y hy => Finset.mem_union_left _
    (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image_of_mem π hy⟩)
  have h₂ : ∀ t ∈ D', ∀ y ∈ t, π' y ∈ avoid := fun t ht y hy => Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image_of_mem π' hy⟩)
  have hcq : ∀ i ∈ w, c ≠ q i := fun i _ h => by
    simpa using ν.injective (Subtype.val_injective h)
  have hP : rimImage π w = rimImage π' w := by
    rw [rimImage, rimImage, List.map_congr_left he]
  have hN : normalForm π q c w = normalForm π' q c w := by
    simp only [normalForm, collar]
    congr 2 <;> refine Finset.image_congr fun p hp => ?_ <;>
      · rw [Finset.mem_coe, List.mem_toFinset] at hp
        simp [he _ (mem_of_mem_sides hp).1, he _ (mem_of_mem_sides hp).2]
  refine (reach_normalForm hd hπ (hfresh h₁) hcq fun t ht y hy h => hout 0 ?_).trans ?_
  · show c ∈ avoid
    exact h ▸ h₁ t ht y hy
  · rw [hN, hP]
    exact (reach_normalForm hd' hπ' (hfresh h₂) hcq fun t ht y hy h =>
      hout 0 (show c ∈ avoid from h ▸ h₂ t ht y hy)).symm

end ShortProofs.TuraevViroExtended.DiscMoves
