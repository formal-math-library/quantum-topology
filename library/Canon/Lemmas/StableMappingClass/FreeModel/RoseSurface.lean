/-
The free group with its ribbon cyclic order as a chord surface.
-/
import Canon.Lemmas.StableMappingClass.Chord.Basic
import Canon.Lemmas.StableMappingClass.FreeModel.RibbonInvariance
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Group.Action.Defs

/-!
# The rose as a chord surface

The free group of rank `2 g`, acting on itself from the left and ordered by the ribbon keys, is a
chord surface in the sense of `StableMappingClass.Chord.IsSurface`: the edges of the rose and the
boundary chords form a polygonal system, each face of which is a translate of the polygon on the
initial words of the relator.

## Main definitions

* `roseSystem`: the boundary chords and the edges of the tree.
* `boundaryPoint`: the initial words of the relator.

## Main results

* `isNext_iff`: the successor of `u` is `u * surfaceRelator g`.
* `isPolygonal_roseSystem`, `isSurface_freeGroup`: the free model.
* `between_map`: an automorphism fixing the relator preserves `Chord.Between`.
-/

namespace StableMappingClass.FreeModel

open Surface Chord

attribute [local instance] ribbonLinearOrder

variable {g : ℕ}

/-- The cyclic order of the chord surface is the ribbon order. -/
theorem between_iff {p q r : FreeGroup (Fin g ⊕ Fin g)} : Between p q r ↔ RibbonBtw p q r :=
  Iff.rfl

/-- Left translations preserve the cyclic order. -/
theorem between_mul_left (u : FreeGroup (Fin g ⊕ Fin g)) {p q r : FreeGroup (Fin g ⊕ Fin g)} :
    Between (u * p) (u * q) (u * r) ↔ Between p q r :=
  ribbonBtw_mul_left u p q r

/-- An automorphism fixing the relator preserves the cyclic order. -/
theorem between_map {α : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hα : α ∈ MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g))
    {p q r : FreeGroup (Fin g ⊕ Fin g)} : Between (α p) (α q) (α r) ↔ Between p q r :=
  ribbonBtw_map hα p q r

/-- The successor of a point is its product with the relator. -/
theorem isNext_iff (hg : 0 < g) {u v : FreeGroup (Fin g ⊕ Fin g)} :
    IsNext Set.univ u v ↔ v = u * surfaceRelator g := by
  have h : IsNext Set.univ u (u * surfaceRelator g) :=
    ⟨trivial, trivial, fun e => surfaceRelator_ne_one hg (mul_eq_left.1 e.symm),
      fun z _ => not_ribbonBtw_mul_surfaceRelator u z⟩
  exact ⟨fun h' => h'.right_unique h, fun e => e ▸ h⟩

/-- The boundary chords and the edges of the tree. -/
def roseSystem (g : ℕ) : Set (Sym2 (FreeGroup (Fin g ⊕ Fin g))) :=
  {c | (∃ u, c = s(u, u * surfaceRelator g)) ∨ ∃ u x, c = s(u, u * FreeGroup.of x)}

/-- An edge in either direction belongs to the system. -/
theorem mk_mul_mem_roseSystem (u : FreeGroup (Fin g ⊕ Fin g)) (t : (Fin g ⊕ Fin g) × Bool) :
    s(u, u * FreeGroup.mk [t]) ∈ roseSystem g := by
  obtain ⟨x, _ | _⟩ := t
  · refine Or.inr ⟨u * FreeGroup.mk [(x, false)], x, ?_⟩
    rw [Sym2.eq_swap, mul_assoc, show (FreeGroup.of x) = (FreeGroup.mk [(x, false)])⁻¹ by
      simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev], mul_inv_cancel, mul_one]
  · exact Or.inr ⟨u, x, rfl⟩

/-- Two edges do not link. -/
theorem not_linked_edges (u v : FreeGroup (Fin g ⊕ Fin g))
    (t x : (Fin g ⊕ Fin g) × Bool) :
    ¬Linked u (u * FreeGroup.mk [t]) v (v * FreeGroup.mk [x]) := by
  intro h
  have key : ∀ {a b},
      Between a b (u * FreeGroup.mk [t]) → a = u → b ≠ u ∧ b ≠ u * FreeGroup.mk [t] :=
    fun hb ha => ⟨ha ▸ hb.ne_left.symm, hb.ne_right⟩
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have h₃ := (ribbonBtw_edge_iff u t x (key h₁ rfl).1 (key h₁ rfl).2 h₂.ne_right
      h₂.ne_left.symm).1 h₁
    exact h₂.asymm h₃
  · have h₃ := (ribbonBtw_edge_iff u t x h₂.ne_right h₂.ne_left.symm (key h₁ rfl).1
      (key h₁ rfl).2).2 h₁
    exact h₂.asymm h₃

/-- Linked chords have a nonzero linking number. -/
theorem linking_ne_zero {a b c d : FreeGroup (Fin g ⊕ Fin g)} (h : Linked a b c d) :
    linking a b c d ≠ 0 := by
  simp only [Linked, between_iff, RibbonBtw] at h
  simp only [linking, keyLe]
  generalize ribbonKey a = a, ribbonKey b = b, ribbonKey c = c, ribbonKey d = d at h ⊢
  grind

/-- The rose and the boundary form a system. -/
theorem isSystem_roseSystem (hg : 0 < g) :
    IsSystem (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ (roseSystem g) where
  mem _ _ _ := trivial
  ne x y h := by
    rintro rfl
    rcases h with ⟨u, h⟩ | ⟨u, a, h⟩ <;> rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      have := h₁.symm.trans h₂ <;>
      simp [surfaceRelator_ne_one hg, FreeGroup.of_ne_one] at this
  not_crosses := by
    rintro c hc d hd h
    rcases hc with ⟨u, rfl⟩ | ⟨u, a, rfl⟩
    · induction d using Sym2.ind with
      | h p q => exact ((isNext_iff hg).2 rfl).not_crosses (Set.mem_univ p) (Set.mem_univ q) h
    · rcases hd with ⟨v, rfl⟩ | ⟨v, b, rfl⟩
      · exact ((isNext_iff hg).2 rfl).not_crosses (Set.mem_univ _) (Set.mem_univ _)
          (crosses_comm.1 h)
      · exact not_linked_edges u v (a, true) (b, true) (crosses_mk.1 h)
  translate_mem w _ c hc := by
    rcases hc with ⟨u, rfl⟩ | ⟨u, a, rfl⟩
    · exact Or.inl ⟨w * u, by simp [mul_assoc]⟩
    · exact Or.inr ⟨w * u, a, by simp [mul_assoc]⟩
  finite_orbits := by
    classical
    refine ⟨insert s(1, surfaceRelator g) (Finset.univ.image fun x => s(1, FreeGroup.of x)), ?_⟩
    rintro c (⟨u, rfl⟩ | ⟨u, a, rfl⟩)
    · exact ⟨u, trivial, _, Finset.mem_insert_self _ _, by simp⟩
    · exact ⟨u, trivial, _,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)),
        by simp⟩

/-- An initial word of the relator. -/
def boundaryPoint (g i : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  FreeGroup.mk ((boundaryLetters g).take i)

/-- The polygon ends at `1` and at the relator. -/
theorem boundaryPoint_zero_length (g : ℕ) :
    boundaryPoint g 0 = 1 ∧ boundaryPoint g (boundaryLetters g).length = surfaceRelator g := by
  simp [boundaryPoint, mk_boundaryLetters, ← FreeGroup.one_eq_mk]

/-- Neighbouring initial words differ by a letter. -/
theorem boundaryPoint_succ {i : ℕ} (hi : i < (boundaryLetters g).length) :
    boundaryPoint g (i + 1) = boundaryPoint g i * FreeGroup.mk [(boundaryLetters g)[i]] := by
  simp [boundaryPoint, FreeGroup.mul_mk]

/-- Appending the next letter of the boundary lowers the key. -/
theorem FollowsBoundary.wordKey_concat_lt {t : (Fin g ⊕ Fin g) × Bool}
    {rest : List ((Fin g ⊕ Fin g) × Bool)} :
    ∀ {L : List ((Fin g ⊕ Fin g) × Bool)} {n r : ℕ}, FollowsBoundary n (L ++ t :: rest) → r ≤ n →
      wordKey r (L ++ [t]) < wordKey r L
  | [], n, r, h, hr => by
    obtain ⟨ht, -⟩ := h
    have := letterRank_lt t
    simp only [List.nil_append, wordKey, turn, List.cons_lt_cons_iff]
    left
    split_ifs <;> omega
  | a :: L, n, r, h, hr => by
    simp only [List.cons_append, wordKey, List.cons_lt_cons_iff]
    exact Or.inr ⟨trivial, wordKey_concat_lt (L := L) h.2 (Nat.le_succ _)⟩

/-- Along the relator the keys decrease. -/
theorem ribbonKey_boundaryPoint_succ_lt {i : ℕ} (hi : i < (boundaryLetters g).length) :
    ribbonKey (boundaryPoint g (i + 1)) < ribbonKey (boundaryPoint g i) := by
  have hred : ∀ j, FreeGroup.IsReduced ((boundaryLetters g).take j) := fun j =>
    (followsBoundary_boundaryLetters g).isReduced.infix (List.take_prefix j _).isInfix
  simp only [ribbonKey, boundaryPoint, FreeGroup.toWord_mk, (hred _).reduce_eq]
  rw [List.take_succ_eq_append_getElem hi]
  exact FollowsBoundary.wordKey_concat_lt (rest := (boundaryLetters g).drop (i + 1))
    (by simpa using followsBoundary_boundaryLetters g) le_rfl

/-- The keys along the relator are strictly decreasing. -/
theorem ribbonKey_boundaryPoint_lt {i j : ℕ} (hij : i < j)
    (hj : j ≤ (boundaryLetters g).length) :
    ribbonKey (boundaryPoint g j) < ribbonKey (boundaryPoint g i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := ribbonKey_boundaryPoint_succ_lt (g := g) (i := j) (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hlt | rfl
    · exact h.trans (ih hlt (by omega))
    · exact h

/-- A face whose chord joins two corners of a polygon, not running backwards along one of its
sides, is made of corners. -/
theorem face_subset_boundaryPoint {w : FreeGroup (Fin g ⊕ Fin g)} {a b : ℕ}
    (ha : a ≤ (boundaryLetters g).length) (hb : b ≤ (boundaryLetters g).length)
    (hab : a ≠ b + 1) :
    face Set.univ (roseSystem g) (w * boundaryPoint g a) (w * boundaryPoint g b) ⊆
      (fun i => w * boundaryPoint g i) '' Set.Iic (boundaryLetters g).length := by
  rintro z ⟨-, -, hz⟩
  by_contra hmem
  have hne : ∀ i ≤ (boundaryLetters g).length, ribbonKey (w⁻¹ * z) ≠
      ribbonKey (boundaryPoint g i) := fun i hi e =>
    hmem ⟨i, hi, by simp [← ribbonKey_injective e]⟩
  obtain ⟨hP0, hPn⟩ := boundaryPoint_zero_length g
  obtain ⟨j, hj, hj₁, hj₂⟩ : ∃ j < (boundaryLetters g).length,
      ribbonKey (boundaryPoint g (j + 1)) < ribbonKey (w⁻¹ * z) ∧
        ribbonKey (w⁻¹ * z) < ribbonKey (boundaryPoint g j) := by
    by_contra hno
    push Not at hno
    have h : ∀ j ≤ (boundaryLetters g).length,
        ribbonKey (w⁻¹ * z) < ribbonKey (boundaryPoint g j) := by
      intro j hj
      induction j with
      | zero =>
        rw [hP0]
        exact ribbonKey_lt_one fun e => hne 0 (Nat.zero_le _) (by rw [hP0, e])
      | succ j ih =>
        rcases lt_trichotomy (ribbonKey (w⁻¹ * z)) (ribbonKey (boundaryPoint g (j + 1))) with
          h | h | h
        · exact h
        · exact absurd h (hne _ hj)
        · exact absurd (hno j (by omega) h) (not_le.2 (ih (by omega)))
    have := h _ le_rfl
    rw [hPn] at this
    exact not_lt.2 (ribbonKey_surfaceRelator_le _) this
  have hB : Between (w * boundaryPoint g (j + 1)) z (w * boundaryPoint g j) := by
    rw [← mul_inv_cancel_left w z, between_mul_left]
    exact Or.inl ⟨hj₁, hj₂⟩
  have hmemE : s(w * boundaryPoint g (j + 1), w * boundaryPoint g j) ∈ roseSystem g := by
    rw [Sym2.eq_swap, boundaryPoint_succ hj, ← mul_assoc]
    exact mk_mul_mem_roseSystem _ _
  have hlt : ribbonKey (boundaryPoint g (j + 1)) < ribbonKey (boundaryPoint g j) :=
    hj₁.trans hj₂
  have hout : ∀ k ≤ (boundaryLetters g).length,
      ¬Between (w * boundaryPoint g (j + 1)) (w * boundaryPoint g k) (w * boundaryPoint g j) := by
    intro k hk hbk
    rw [between_mul_left] at hbk
    rcases hbk with ⟨h₁, h₂⟩ | ⟨-, h₂⟩ | ⟨h₁, -⟩
    · have : j < k := by
        rcases lt_trichotomy j k with h | rfl | h
        exacts [h, absurd h₂ (lt_irrefl _),
          absurd (ribbonKey_boundaryPoint_lt h (by omega)) (lt_asymm h₂)]
      rcases (Nat.succ_le_of_lt this).eq_or_lt with rfl | h
      · exact lt_irrefl _ h₁
      · exact lt_asymm h₁ (ribbonKey_boundaryPoint_lt h hk)
    · exact lt_asymm hlt h₂
    · exact lt_asymm hlt h₁
  rcases hz _ _ hmemE hB with h | h | ⟨h₁, h₂⟩
  · exact hout a ha h
  · exact hout b hb h
  · have hinj : ∀ {i k}, i ≤ (boundaryLetters g).length → k ≤ (boundaryLetters g).length →
        boundaryPoint g i = boundaryPoint g k → i = k := by
      intro i k hi hk e
      rcases lt_trichotomy i k with h | h | h
      exacts [absurd (e ▸ ribbonKey_boundaryPoint_lt h hk) (lt_irrefl _), h,
        absurd (e ▸ ribbonKey_boundaryPoint_lt h hi) (lt_irrefl _)]
    have := hinj (by omega) ha (mul_left_cancel h₁)
    have := hinj (by omega) hb (mul_left_cancel h₂)
    omega

/-- Each letter occurs in the relator. -/
theorem exists_getElem_boundaryLetters (t : (Fin g ⊕ Fin g) × Bool) :
    ∃ i, ∃ h : i < (boundaryLetters g).length, (boundaryLetters g)[i] = t := by
  refine List.mem_iff_getElem.1 ?_
  rcases t with ⟨k | k, _ | _⟩ <;> simp [boundaryLetters]

/-- Every chord of the system, in either direction, joins two corners of some polygon and does not
run backwards along it. -/
theorem exists_corners (hg : 0 < g) {x y : FreeGroup (Fin g ⊕ Fin g)}
    (h : s(x, y) ∈ roseSystem g) :
    ∃ w a b, a ≤ (boundaryLetters g).length ∧ b ≤ (boundaryLetters g).length ∧ a ≠ b + 1 ∧
      x = w * boundaryPoint g a ∧ y = w * boundaryPoint g b := by
  obtain ⟨hP0, hPn⟩ := boundaryPoint_zero_length g
  have hlen : 2 ≤ (boundaryLetters g).length := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    simp [boundaryLetters, List.ofFn_succ]
  have hedge : ∀ p t, ∃ w a b, a ≤ (boundaryLetters g).length ∧
      b ≤ (boundaryLetters g).length ∧ a ≠ b + 1 ∧ p = w * boundaryPoint g a ∧
        p * FreeGroup.mk [t] = w * boundaryPoint g b := by
    intro p t
    obtain ⟨i, hi, rfl⟩ := exists_getElem_boundaryLetters t
    exact ⟨p * (boundaryPoint g i)⁻¹, i, i + 1, hi.le, hi, by omega, by simp,
      by rw [boundaryPoint_succ hi, ← mul_assoc, inv_mul_cancel_right]⟩
  rcases h with ⟨u, h⟩ | ⟨u, a, h⟩ <;> rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨x, 0, _, Nat.zero_le _, le_rfl, by omega, by rw [hP0, mul_one], by rw [hPn]⟩
  · exact ⟨y, _, 0, le_rfl, Nat.zero_le _, by omega, by rw [hPn], by rw [hP0, mul_one]⟩
  · exact hedge x (a, true)
  · obtain ⟨w, i, j, hi, hj, hij, h₁, h₂⟩ := hedge (y * FreeGroup.of a) (a, false)
    refine ⟨w, i, j, hi, hj, hij, h₁, ?_⟩
    rw [← h₂, mul_assoc, show FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ by
      simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev], mul_inv_cancel, mul_one]

/-- Only finitely many chords of the system cross a given one. -/
theorem finite_crosses_roseSystem (hg : 0 < g) (x y : FreeGroup (Fin g ⊕ Fin g)) :
    {c ∈ roseSystem g | Crosses c s(x, y)}.Finite := by
  refine (Set.finite_iUnion fun a => ((finite_linking (FreeGroup.of a) (x⁻¹ * y)).image
    fun h => s(x * h⁻¹, x * h⁻¹ * FreeGroup.of a))).subset ?_
  rintro c ⟨⟨u, rfl⟩ | ⟨u, a, rfl⟩, hcr⟩
  · exact absurd hcr (((isNext_iff hg).2 rfl).not_crosses (Set.mem_univ _) (Set.mem_univ _))
  · refine Set.mem_iUnion.2 ⟨a, u⁻¹ * x, ?_, by simp⟩
    have h := linking_ne_zero (crosses_mk.1 hcr)
    rw [← linking_mul_left u⁻¹, inv_mul_cancel, inv_mul_cancel_left] at h
    simpa [mul_assoc] using h

/-- The rose and the boundary cut the surface into finite polygons. -/
theorem isPolygonal_roseSystem (hg : 0 < g) :
    IsPolygonal (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ (roseSystem g) where
  toIsSystem := isSystem_roseSystem hg
  exists_next x _ _ _ _ := ⟨_, (isNext_iff hg).2 rfl, Or.inl ⟨x, rfl⟩⟩
  exists_prev x _ _ _ _ :=
    ⟨x * (surfaceRelator g)⁻¹, (isNext_iff hg).2 (by simp),
      Or.inl ⟨x * (surfaceRelator g)⁻¹, by simp⟩⟩
  finite_crosses x _ y _ := finite_crosses_roseSystem hg x y
  finite_face x y h := by
    obtain ⟨w, a, b, ha, hb, hab, rfl, rfl⟩ := exists_corners hg h
    exact ((Set.finite_Iic _).image _).subset (face_subset_boundaryPoint ha hb hab)

/-- The action of the free group on itself satisfies the axioms. -/
theorem isActing_freeGroup :
    IsActing (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g)))
      (Set.univ : Set (FreeGroup (Fin g ⊕ Fin g))) where
  smul_mem _ _ _ _ := trivial
  eq_one_of_smul_eq _ _ _ _ h := mul_eq_right.1 h
  eq_one_of_pow_eq_one _ _ _ hn h := (pow_eq_one_iff_left hn).1 h
  between_smul w _ _ _ _ _ _ _ h := (between_mul_left w).2 h

/-- The free group with the ribbon order is a chord surface. -/
theorem isSurface_freeGroup (hg : 0 < g) :
    IsSurface (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g)))
      (Set.univ : Set (FreeGroup (Fin g ⊕ Fin g))) where
  toIsActing := isActing_freeGroup
  nonempty := Set.univ_nonempty
  finite_orbits := ⟨{1}, fun x _ => ⟨x, trivial, 1, Finset.mem_singleton_self 1, mul_one x⟩⟩
  exists_polygonal := ⟨_, isPolygonal_roseSystem hg⟩

end StableMappingClass.FreeModel
