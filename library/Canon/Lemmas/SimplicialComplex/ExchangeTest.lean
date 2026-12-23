/-
Balls, spheres and manifolds recognised by exchanges of simplices.
-/
import Canon.Lemmas.SimplicialComplex.BistellarPL
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise

/-!
# Balls, spheres and manifolds recognised by exchanges of simplices

Let `A` and `B` be disjoint sets in a set `V` of labels.  Replacing in a complex the subsets of `V`
that do not contain `B` by those that do not contain `A` keeps the piecewise linear homeomorphism
type, as both complexes have the same stellar subdivision.  Such exchanges at the edges of a vertex
and then at the vertex make the vertices disappear one after the other, until a simplex or the
boundary of one is left.  A computer can carry them out on sets of labels written as binary numbers.

## Main results

* `PreAbstractSimplicialComplex.nonempty_plEquiv_of_exchange`: exchanges keep the piecewise linear
  homeomorphism type.
* `PreAbstractSimplicialComplex.isCombinatorialManifoldWithBoundary_of_reduce`: a complex is a
  manifold with boundary when exchanges reduce its links to simplices and boundaries of simplices.

This file contains lemmas and auxiliary definitions.
-/

open Geometry Geometry.SimplicialComplex

namespace PreAbstractSimplicialComplex

/-! ### Exchanges -/

section Exchange

variable {ι : Type*} [DecidableEq ι]

/-- The faces of a stellar subdivision in the names with one new vertex. -/
theorem faces_stellarSubdivision_map_some (P : PreAbstractSimplicialComplex ι) (A : Finset ι) :
    ((P.map some).stellarSubdivision (A.image some) none).faces =
      (fun u => u.image some) '' {u | u ∈ P.faces ∧ ¬A ⊆ u} ∪
        (fun u => insert none (u.image some)) '' {u | A ∪ u ∈ P.faces ∧ ¬A ⊆ u} := by
  have hs := Option.some_injective ι
  have hsub : ∀ u : Finset ι, A.image some ⊆ u.image some ↔ A ⊆ u := fun u =>
    Finset.image_subset_image_iff hs
  refine congrArg₂ (· ∪ ·) (Set.ext fun s => ⟨?_, ?_⟩) (Set.ext fun s => ⟨?_, ?_⟩)
  · rintro ⟨⟨u, hu, rfl⟩, h⟩
    exact ⟨u, ⟨hu, mt (hsub u).2 h⟩, rfl⟩
  · rintro ⟨u, ⟨hu, h⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, mt (hsub u).1 h⟩
  · rintro ⟨t, ⟨⟨w, hw, hwt⟩, h⟩, rfl⟩
    obtain ⟨u, -, rfl⟩ :=
      Finset.subset_image_iff.1 (Finset.subset_union_right.trans hwt.symm.subset)
    rw [← Finset.image_union] at hwt
    exact ⟨u, ⟨Finset.image_injective hs hwt ▸ hw, mt (hsub u).2 h⟩, rfl⟩
  · rintro ⟨u, ⟨hu, h⟩, rfl⟩
    exact ⟨_, ⟨⟨_, hu, Finset.image_union _ _⟩, mt (hsub u).1 h⟩, rfl⟩

/-- **Exchanges keep the piecewise linear homeomorphism type.** -/
theorem nonempty_plEquiv_of_exchange {P Q : PreAbstractSimplicialComplex ι} (hP : P.faces.Finite)
    (hQ : Q.faces.Finite) {A B : Finset ι} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    {V : Set ι} (hAV : ↑A ⊆ V) (hBV : ↑B ⊆ V) {M : Finset ι → Prop}
    (hM : ∀ u, M u → ¬A ⊆ u ∧ ¬B ⊆ u)
    (hPM : ∀ u : Finset ι, u ∈ P.faces ↔ u.Nonempty ∧ (M u ∨ ↑u ⊆ V ∧ ¬B ⊆ u))
    (hQM : ∀ u : Finset ι, u ∈ Q.faces ↔ u.Nonempty ∧ (M u ∨ ↑u ⊆ V ∧ ¬A ⊆ u)) :
    Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) P) (onFinsupp (𝕜 := ℝ) Q)) := by
  have key : ∀ {A B : Finset ι}, Disjoint A B → A.Nonempty → ¬A ⊆ B := fun hd hA h =>
    hA.ne_empty ((Finset.disjoint_self_iff_empty _).1 (hd.mono_right h))
  have miss : ∀ {A B u : Finset ι}, Disjoint A B → (A ⊆ B ∪ u ↔ A ⊆ u) := fun hd =>
    ⟨fun h => Disjoint.left_le_of_le_sup_left h hd, fun h => h.trans Finset.subset_union_right⟩
  obtain ⟨e⟩ := nonempty_plEquiv_stellarSubdivision hP
    ((hPM A).2 ⟨hA, .inr ⟨hAV, key hAB.symm hB⟩⟩)
  obtain ⟨e'⟩ := nonempty_plEquiv_stellarSubdivision hQ
    ((hQM B).2 ⟨hB, .inr ⟨hBV, key hAB hA⟩⟩)
  have heq : (P.map some).stellarSubdivision (A.image some) none =
      (Q.map some).stellarSubdivision (B.image some) none := by
    refine PreAbstractSimplicialComplex.ext ?_
    have h₁ : ∀ u, u ∈ P.faces ∧ ¬A ⊆ u ↔ u ∈ Q.faces ∧ ¬B ⊆ u := fun u => by
      rw [hPM, hQM]
      have := hM u
      tauto
    have h₂ : ∀ u, A ∪ u ∈ P.faces ∧ ¬A ⊆ u ↔ B ∪ u ∈ Q.faces ∧ ¬B ⊆ u := fun u => by
      have h := (hM (A ∪ u)).mt fun h => h.1 Finset.subset_union_left
      have h' := (hM (B ∪ u)).mt fun h => h.2 Finset.subset_union_left
      simp only [hPM, hQM, Finset.coe_union, Set.union_subset_iff, miss hAB, miss hAB.symm, hAV,
        hBV, hA.inl, hB.inl, h, h', true_and, false_or]
      tauto
    simp only [faces_stellarSubdivision_map_some, h₁, h₂]
  exact ⟨e.symm.trans (heq ▸ e')⟩

end Exchange

/-! ### Sets of labels as binary numbers -/

section Binary

/-- The places of the digits one of a number. -/
def places (m : ℕ) : Finset ℕ := m.bitIndices.toFinset

@[simp]
theorem mem_places {m x : ℕ} : x ∈ places m ↔ m.testBit x := by
  rw [places, List.mem_toFinset, Nat.mem_bitIndices]

/-- The places of the first number are among those of the second. -/
def isBelow (a b : ℕ) : Bool := Nat.beq (Nat.land a b) a

theorem isBelow_iff {a b : ℕ} : isBelow a b ↔ places a ⊆ places b := by
  rw [isBelow, Nat.beq_eq, Finset.subset_iff]
  change a &&& b = a ↔ _
  refine ⟨fun h x hx => ?_, fun h => Nat.eq_of_testBit_eq fun x => ?_⟩
  · rw [← h, mem_places, Nat.testBit_land, Bool.and_eq_true] at hx
    exact mem_places.2 hx.2
  · have := @h x
    rw [mem_places, mem_places] at this
    rw [Nat.testBit_land]
    cases hx : a.testBit x <;> simp_all

/-- The number has one digit one. -/
def isPower (m : ℕ) : Bool := Nat.beq m (2 ^ m.log2)

theorem exists_places_eq {m : ℕ} (h : isPower m) : ∃ b, places m = {b} := by
  refine ⟨m.log2, Finset.ext fun x => ?_⟩
  rw [isPower, Nat.beq_eq] at h
  rw [mem_places, Finset.mem_singleton, h, Nat.testBit_two_pow, decide_eq_true_eq, ← h, eq_comm]

/-- The number of all places of the numbers in a list. -/
def join (L : List ℕ) : ℕ := L.foldr (· ||| ·) 0

theorem mem_places_join {L : List ℕ} {x : ℕ} : x ∈ places (join L) ↔ ∃ t ∈ L, x ∈ places t := by
  induction L with
  | nil => simp [join]
  | cons a L ih =>
    simp only [join, mem_places, List.foldr_cons, Nat.testBit_lor, Bool.or_eq_true] at ih ⊢
    simp [ih]

/-- The complex of the nonempty sets of places of one of the numbers. -/
def ofBinary (L : List ℕ) : PreAbstractSimplicialComplex ℕ where
  faces := {s | s.Nonempty ∧ ∃ t ∈ L, s ⊆ places t}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hu hne => ⟨hne, hs.2.imp fun _ h => ⟨h.1, hu.trans h.2⟩⟩⟩

theorem finite_faces_ofBinary (L : List ℕ) : (ofBinary L).faces.Finite :=
  (places (join L)).powerset.finite_toSet.subset fun _ ⟨_, t, ht, hs⟩ =>
    Finset.mem_powerset.2 fun _ hx => mem_places_join.2 ⟨t, ht, hs hx⟩

/-- The exchange at `A` among numbers `c.1`, from which a common place was taken out, and others
`c.2`: when the numbers of the first kind above `A` have places in `A` and all but one of some other
places, they make way for one with all these places. -/
def exchange (c : List ℕ × List ℕ) (A : ℕ) : List ℕ × List ℕ :=
  let R := (c.1.filter (isBelow A)).map (A ^^^ ·)
  let U := join R
  let B := join (R.map (U ^^^ ·))
  bif (Nat.beq A 0 || isPower A) && !Nat.beq B 0 && R.all (fun r => isPower (U ^^^ r)) &&
      (c.1 ++ c.2).all (!isBelow B ·) then
    (if A = 0 then [] else U :: c.1.filter (!isBelow A ·), (A ||| U) :: c.2)
  else c

/-- The numbers give a combinatorial `n`-sphere or `n`-ball. -/
def IsSphereOrBall (n : ℕ) (L : List ℕ) : Prop :=
  (onFinsupp (𝕜 := ℝ) (ofBinary L)).IsCombinatorialSphere n ∨
    (onFinsupp (𝕜 := ℝ) (ofBinary L)).IsCombinatorialBall n

/-- The numbers after the common place was put back. -/
def restore (v : ℕ) (c : List ℕ × List ℕ) : List ℕ := c.1.map (2 ^ v ||| ·) ++ c.2

theorem mem_faces_restore {v : ℕ} {c : List ℕ × List ℕ} {u : Finset ℕ} :
    u ∈ (ofBinary (restore v c)).faces ↔
      u.Nonempty ∧ ((∃ t ∈ c.1, u ⊆ insert v (places t)) ∨ ∃ t ∈ c.2, u ⊆ places t) := by
  have h : ∀ t, places (2 ^ v ||| t) = insert v (places t) := fun t => Finset.ext fun x => by
    rw [mem_places, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      Finset.mem_insert, mem_places, eq_comm]
  refine and_congr_right fun _ => ?_
  simp only [restore, List.mem_append, List.mem_map, or_and_right, exists_or,
    exists_exists_and_eq_and, h]

theorem places_xor {A t : ℕ} (h : places A ⊆ places t) :
    places (A ^^^ t) = places t \ places A := Finset.ext fun x => by
  have := @h x
  simp only [mem_places, Finset.mem_sdiff, Nat.testBit_xor] at this ⊢
  cases hA : A.testBit x <;> cases ht : t.testBit x <;> simp_all

/-- **Exchanges keep spheres and balls.** -/
theorem of_exchange {n v A : ℕ} {c : List ℕ × List ℕ} (hv : ∀ t ∈ c.1 ++ c.2, v ∉ places t) :
    (∀ t ∈ (exchange c A).1 ++ (exchange c A).2, v ∉ places t) ∧
      (IsSphereOrBall n (restore v (exchange c A)) → IsSphereOrBall n (restore v c)) := by
  obtain ⟨S, M⟩ := c
  unfold exchange
  extract_lets R U B
  cases hc : ((Nat.beq A 0 || isPower A) && !Nat.beq B 0 && R.all (fun r => isPower (U ^^^ r)) &&
    (S ++ M).all (!isBelow B ·))
  · exact ⟨hv, id⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, isBelow_iff, Nat.beq_eq] at hc
  obtain ⟨⟨⟨hA, hB⟩, hR⟩, hBt⟩ := hc
  have hS : ∀ t ∈ S, places A ⊆ places t → A ^^^ t ∈ R := fun t ht h =>
    List.mem_map_of_mem (List.mem_filter.2 ⟨ht, isBelow_iff.2 h⟩)
  have hRS : ∀ r ∈ R, ∃ t ∈ S, places A ⊆ places t ∧ places r = places t \ places A := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    obtain ⟨ht, h⟩ := List.mem_filter.1 ht
    exact ⟨t, ht, isBelow_iff.1 h, places_xor (isBelow_iff.1 h)⟩
  have hRU : ∀ r ∈ R, places r ⊆ places U := fun r hr x hx => mem_places_join.2 ⟨r, hr, hx⟩
  have hAU : ∀ x ∈ places U, x ∉ places A ∧ x ≠ v := fun x hx => by
    obtain ⟨r, hr, hx⟩ := mem_places_join.1 hx
    obtain ⟨t, ht, -, h⟩ := hRS r hr
    rw [h, Finset.mem_sdiff] at hx
    exact ⟨hx.2, ne_of_mem_of_not_mem hx.1 (hv t (List.mem_append_left _ ht))⟩
  -- each place of `B` is the only one that a number above `A` lacks
  have hBR : ∀ b ∈ places B, b ∈ places U ∧ ∃ t ∈ S, places A ⊆ places t ∧
      ∀ x ∈ places U, x ≠ b → x ∈ places t := fun b hb => by
    obtain ⟨m, hm, hb⟩ := mem_places_join.1 hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
    obtain ⟨b', hb'⟩ := exists_places_eq (hR r hr)
    rw [hb', Finset.mem_singleton] at hb
    subst hb
    rw [Nat.xor_comm, places_xor (hRU r hr)] at hb'
    obtain ⟨t, ht, hAt, hrt⟩ := hRS r hr
    refine ⟨(Finset.mem_sdiff.1 (hb'.symm.subset (Finset.mem_singleton_self b))).1, t, ht, hAt,
      fun x hx hxb => by_contra fun hxt => hxb (Finset.mem_singleton.1 (hb'.subset
        (Finset.mem_sdiff.2 ⟨hx, fun h => hxt ?_⟩)))⟩
    rw [hrt] at h
    exact (Finset.mem_sdiff.1 h).1
  obtain ⟨b, hb⟩ : (places B).Nonempty := by
    by_contra! h
    exact hB (Nat.zero_of_testBit_eq_false fun i => by simpa [h] using mem_places (m := B) (x := i))
  obtain ⟨t₀, ht₀, hAt₀, -⟩ := (hBR b hb).2
  have hvA : v ∉ places A := fun h => hv t₀ (List.mem_append_left _ ht₀) (hAt₀ h)
  have hor : ∀ x, x ∈ places (A ||| U) ↔ x ∈ places A ∨ x ∈ places U := fun x => by
    simp only [mem_places, Nat.testBit_lor, Bool.or_eq_true]
  show (∀ t ∈ (if A = 0 then [] else U :: S.filter (!isBelow A ·)) ++ (A ||| U) :: M, _) ∧
    (IsSphereOrBall n (restore v (if A = 0 then [] else U :: S.filter (!isBelow A ·),
      (A ||| U) :: M)) → _)
  have hmem : ∀ t, t ∈ (if A = 0 then [] else U :: S.filter (!isBelow A ·)) ↔
      A ≠ 0 ∧ (t = U ∨ t ∈ S ∧ ¬places A ⊆ places t) := fun t => by
    rw [← isBelow_iff]
    by_cases h : A = 0 <;> simp [h]
  generalize (if A = 0 then [] else U :: S.filter (!isBelow A ·)) = S' at hmem ⊢
  refine ⟨fun t ht h => ?_, ?_⟩
  · rcases List.mem_append.1 ht with ht | ht
    · rcases ((hmem t).1 ht).2 with rfl | ⟨ht, -⟩
      exacts [(hAU v h).2 rfl, hv t (List.mem_append_left _ ht) h]
    · rcases List.mem_cons.1 ht with rfl | ht
      exacts [((hor v).1 h).elim hvA fun h => (hAU v h).2 rfl, hv t (List.mem_append_right _ ht) h]
  have hBv : ∀ t ∈ S, ∀ u ⊆ insert v (places t), ¬places B ⊆ u := fun t ht u hu h =>
    hBt t (List.mem_append_left _ ht) fun x hx =>
      (Finset.mem_insert.1 (hu (h hx))).resolve_left (hAU x (hBR x hx).1).2
  refine (nonempty_plEquiv_of_exchange (finite_faces_ofBinary (restore v (S, M)))
    (finite_faces_ofBinary (restore v (S', (A ||| U) :: M))) (A := insert v (places A))
    (B := places B) (Finset.insert_nonempty _ _) ⟨b, hb⟩
    (Finset.disjoint_right.2 fun x hx h => (Finset.mem_insert.1 h).elim (hAU x (hBR x hx).1).2
      (hAU x (hBR x hx).1).1) (V := ↑(insert v (places A) ∪ places U))
    (Finset.coe_subset.2 Finset.subset_union_left)
    (Finset.coe_subset.2 fun x hx => Finset.mem_union_right _ (hBR x hx).1)
    (M := fun u => (∃ t ∈ M, u ⊆ places t) ∨
      ∃ t ∈ S, ¬places A ⊆ places t ∧ u ⊆ insert v (places t)) ?_ (fun u => ?_) fun u => ?_).elim
    fun e => Or.imp (fun ⟨e'⟩ => ⟨e.trans e'⟩) fun ⟨e'⟩ => ⟨e.trans e'⟩
  · rintro u (⟨t, ht, hu⟩ | ⟨t, ht, hAt, hu⟩)
    · exact ⟨fun h => hv t (List.mem_append_right _ ht) (hu (h (Finset.mem_insert_self _ _))),
        fun h => hBt t (List.mem_append_right _ ht) (h.trans hu)⟩
    · exact ⟨fun h => hAt fun x hx => (Finset.mem_insert.1 (hu (h (Finset.mem_insert_of_mem hx)))
        ).resolve_left (ne_of_mem_of_not_mem hx hvA), hBv t ht u hu⟩
  · rw [mem_faces_restore, Finset.coe_subset]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro (⟨t, ht, hu⟩ | ht)
      · by_cases hAt : places A ⊆ places t
        · refine .inr ⟨fun x hx => ?_, hBv t ht u hu⟩
          have hx := Finset.mem_insert.1 (hu hx)
          by_cases hxA : x ∈ places A
          · simp [hxA]
          · have := @hRU _ (hS t ht hAt) x
            rw [places_xor hAt, Finset.mem_sdiff] at this
            simp only [Finset.mem_union, Finset.mem_insert]
            tauto
        · exact .inl (.inr ⟨t, ht, hAt, hu⟩)
      · exact .inl (.inl ht)
    · rintro ((ht | ⟨t, ht, -, hu⟩) | ⟨hu, hBu⟩)
      · exact .inr ht
      · exact .inl ⟨t, ht, hu⟩
      · obtain ⟨b, hb, hbu⟩ := Finset.not_subset.1 hBu
        obtain ⟨-, t, ht, hAt, h⟩ := hBR b hb
        refine .inl ⟨t, ht, fun x hx => ?_⟩
        have hx' := hu hx
        rw [Finset.mem_union, Finset.mem_insert] at hx'
        exact Finset.mem_insert.2 (hx'.elim (Or.imp id fun h => hAt h) fun hxU =>
          .inr (h x hxU (ne_of_mem_of_not_mem hx hbu)))
  · rw [mem_faces_restore, Finset.coe_subset]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro (⟨t, ht, hu⟩ | ⟨t, ht, hu⟩)
      · obtain ⟨hA₀, rfl | ⟨ht, hAt⟩⟩ := (hmem t).1 ht
        · obtain ⟨w, hw⟩ := exists_places_eq (hA.resolve_left hA₀)
          have hw := hw.symm.subset (Finset.mem_singleton_self w)
          refine .inr ⟨fun x hx => ?_, fun h => ?_⟩
          · exact (Finset.mem_insert.1 (hu hx)).elim (fun h => by simp [h])
              (Finset.mem_union_right _)
          · exact (Finset.mem_insert.1 (hu (h (Finset.mem_insert_of_mem hw)))).elim
              (ne_of_mem_of_not_mem hw hvA) fun h => (hAU w h).1 hw
        · exact .inl (.inr ⟨t, ht, hAt, hu⟩)
      · rcases List.mem_cons.1 ht with rfl | ht
        · refine .inr ⟨fun x hx => ?_, fun h => ?_⟩
          · have := (hor x).1 (hu hx)
            simp only [Finset.mem_union, Finset.mem_insert]
            tauto
          · exact ((hor v).1 (hu (h (Finset.mem_insert_self _ _)))).elim hvA
              fun h => (hAU v h).2 rfl
        · exact .inl (.inl ⟨t, ht, hu⟩)
    · rintro ((⟨t, ht, hu⟩ | ⟨t, ht, hAt, hu⟩) | ⟨hu, hAu⟩)
      · exact .inr ⟨t, List.mem_cons_of_mem _ ht, hu⟩
      · refine .inl ⟨t, (hmem t).2 ⟨?_, .inr ⟨ht, hAt⟩⟩, hu⟩
        rintro rfl
        exact hAt fun x hx => by simp at hx
      · by_cases hvu : v ∈ u
        · have hAu' : ¬places A ⊆ u := fun h => hAu (Finset.insert_subset hvu h)
          have hA₀ : A ≠ 0 := by
            rintro rfl
            exact hAu' fun x hx => by simp at hx
          obtain ⟨w, hw⟩ := exists_places_eq (hA.resolve_left hA₀)
          rw [hw, Finset.singleton_subset_iff] at hAu'
          refine .inl ⟨U, (hmem U).2 ⟨hA₀, .inl rfl⟩, fun x hx => ?_⟩
          have := hu hx
          simp only [hw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          have := ne_of_mem_of_not_mem hx hAu'
          tauto
        · refine .inr ⟨_, List.mem_cons_self, fun x hx => (hor x).2 ?_⟩
          have := hu hx
          simp only [Finset.mem_union, Finset.mem_insert] at this
          have := ne_of_mem_of_not_mem hx hvu
          tauto

/-- A list of the places of a number, at most as many as the second argument. -/
def labels (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => bif Nat.beq m 0 then [] else m.log2 :: labels (m ^^^ 2 ^ m.log2) k

/-- The numbers with a place, without it. -/
def linkAt (v : ℕ) (L : List ℕ) : List ℕ := (L.filter (isBelow (2 ^ v))).map (2 ^ v ^^^ ·)

/-- Exchanges at the edges of a vertex and at the vertex. -/
def reduceAt (L : List ℕ) (v : ℕ) : List ℕ :=
  restore v ((labels (join (linkAt v L)) (L.length + 2)).foldl
    (fun c w => bif c.1.isEmpty then c else exchange (exchange c (2 ^ w)) 0)
    (exchange (linkAt v L, L.filter (!isBelow (2 ^ v) ·)) 0))

/-- Exchanges at the vertices, one after the other. -/
def reduce (L : List ℕ) : List ℕ := (labels (join L) (L.length + 2)).foldl reduceAt L

variable {n : ℕ} {L : List ℕ}

theorem places_two_pow (v : ℕ) : places (2 ^ v) = {v} := Finset.ext fun x => by
  rw [mem_places, Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton, eq_comm]

theorem mem_linkAt {v r : ℕ} :
    r ∈ linkAt v L ↔ ∃ t ∈ L, v ∈ places t ∧ 2 ^ v ^^^ t = r := by
  simp only [linkAt, List.mem_map, List.mem_filter, isBelow_iff, places_two_pow,
    Finset.singleton_subset_iff, and_assoc]

theorem places_two_pow_xor {v t : ℕ} (h : v ∈ places t) :
    places (2 ^ v ^^^ t) = (places t).erase v := by
  rw [places_xor (by rwa [places_two_pow, Finset.singleton_subset_iff]), places_two_pow,
    Finset.sdiff_singleton_eq_erase]

theorem of_reduceAt {v : ℕ} (h : IsSphereOrBall n (reduceAt L v)) : IsSphereOrBall n L := by
  have key : ∀ (l : List ℕ) (c : List ℕ × List ℕ), (∀ t ∈ c.1 ++ c.2, v ∉ places t) →
      IsSphereOrBall n (restore v (l.foldl (fun c w => bif c.1.isEmpty then c else
        exchange (exchange c (2 ^ w)) 0) c)) → IsSphereOrBall n (restore v c) := by
    intro l
    induction l with
    | nil => exact fun _ _ => id
    | cons w l ih =>
      intro c hc h
      rw [List.foldl_cons] at h
      cases he : c.1.isEmpty <;> rw [he] at h
      swap; · exact ih c hc h
      have h₁ := of_exchange (n := n) (A := 2 ^ w) hc
      have h₂ := of_exchange (n := n) (A := 0) h₁.1
      exact h₁.2 (h₂.2 (ih _ h₂.1 h))
  have heq : ofBinary (restore v (linkAt v L, L.filter (!isBelow (2 ^ v) ·))) = ofBinary L := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun u => mem_faces_restore.trans
      (and_congr_right fun _ => ?_))
    constructor
    · rintro (⟨r, hr, hu⟩ | ⟨t, ht, hu⟩)
      · obtain ⟨t, ht, hvt, rfl⟩ := mem_linkAt.1 hr
        rw [places_two_pow_xor hvt, Finset.insert_erase hvt] at hu
        exact ⟨t, ht, hu⟩
      · exact ⟨t, (List.mem_filter.1 ht).1, hu⟩
    · rintro ⟨t, ht, hu⟩
      by_cases hvt : v ∈ places t
      · refine .inl ⟨_, mem_linkAt.2 ⟨t, ht, hvt, rfl⟩, ?_⟩
        rwa [places_two_pow_xor hvt, Finset.insert_erase hvt]
      · refine .inr ⟨t, List.mem_filter.2 ⟨ht, ?_⟩, hu⟩
        rw [Bool.not_eq_true', ← Bool.not_eq_true, isBelow_iff, places_two_pow,
          Finset.singleton_subset_iff]
        exact hvt
  have hv : ∀ t ∈ (linkAt v L, L.filter (!isBelow (2 ^ v) ·)).1 ++
      (linkAt v L, L.filter (!isBelow (2 ^ v) ·)).2, v ∉ places t := fun t ht => ?_
  · have := (of_exchange hv).2 (key _ _ (of_exchange (n := n) hv).1 h)
    rwa [IsSphereOrBall, heq] at this
  · rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨t, -, hvt, rfl⟩ := mem_linkAt.1 ht
      rw [places_two_pow_xor hvt]
      exact Finset.notMem_erase v _
    · have := (List.mem_filter.1 ht).2
      rwa [Bool.not_eq_true', ← Bool.not_eq_true, isBelow_iff, places_two_pow,
        Finset.singleton_subset_iff] at this

theorem of_reduce (h : IsSphereOrBall n (reduce L)) : IsSphereOrBall n L := by
  revert h
  rw [reduce]
  generalize labels (join L) (L.length + 2) = l
  induction l generalizing L with
  | nil => exact id
  | cons v l ih => exact fun h => of_reduceAt (ih h)

/-- The numbers give an `n`-simplex or the boundary of an `(n + 1)`-simplex. -/
def isStandard (n : ℕ) (L : List ℕ) : Bool :=
  let l := labels (join L) (n + 2)
  let U := join (l.map (2 ^ ·))
  decide l.Nodup && L.all (isBelow · U) &&
    (Nat.beq l.length (n + 1) && L.any (isBelow U ·) ||
      Nat.beq l.length (n + 2) && L.all (!isBelow U ·) &&
        l.all fun x => L.any (isBelow (2 ^ x ^^^ U) ·))

theorem places_join_two_pow (l : List ℕ) : places (join (l.map (2 ^ ·))) = l.toFinset :=
  Finset.ext fun x => by
    simp only [mem_places_join, List.mem_map, exists_exists_and_eq_and, places_two_pow,
      Finset.mem_singleton, List.mem_toFinset, exists_eq_right']

theorem isSphereOrBall_of_isStandard (h : isStandard n L) : IsSphereOrBall n L := by
  revert h
  unfold isStandard
  extract_lets l U
  have hU : places U = l.toFinset := places_join_two_pow l
  clear_value U l
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.beq_eq,
    List.any_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, isBelow_iff]
  rintro ⟨⟨hl, hLU⟩, h⟩
  have key : ∀ {m : ℕ}, l.length = m → ∀ P : PreAbstractSimplicialComplex (Fin m),
      (∀ φ : Fin m → ℕ, Function.Injective φ → (∀ x, x ∈ places U ↔ ∃ i, φ i = x) →
        ∀ u : Finset (Fin m), u.Nonempty → (u ∈ P.faces ↔ ∃ t ∈ L, u.image φ ⊆ places t)) →
      Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) (ofBinary L)) (onFinsupp (𝕜 := ℝ) P)) := by
    rintro _ rfl P hP
    have hinj : Function.Injective l.get := List.nodup_iff_injective_get.1 hl
    have himg : ∀ x, x ∈ places U ↔ ∃ i, l.get i = x := fun x => by
      rw [hU, List.mem_toFinset, List.mem_iff_get]
    refine (nonempty_plEquiv_of_injOn (Set.toFinite _) hinj.injOn (P := P) (Q := ofBinary L)
      (Set.ext fun s => ⟨fun ⟨hs, t, ht, hst⟩ => ?_, ?_⟩)).elim fun e => ⟨e.symm⟩
    · obtain ⟨u, rfl⟩ : ∃ u : Finset (Fin l.length), u.image l.get = s := by
        refine ⟨Finset.univ.filter fun i => l.get i ∈ s, Finset.ext fun x => ?_⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ?_⟩
        obtain ⟨i, rfl⟩ := (himg x).1 (hLU t ht (hst hx))
        exact ⟨i, hx, rfl⟩
      exact ⟨u, (hP _ hinj himg u (Finset.image_nonempty.1 hs)).2 ⟨t, ht, hst⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hne := (P.isRelLowerSet_faces hu).1
      exact ⟨hne.image _, (hP _ hinj himg u hne).1 hu⟩
  rcases h with ⟨h, t, ht, hUt⟩ | ⟨⟨h, hlt⟩, hL⟩
  · refine .inr (key h ⊤ fun φ _ himg u hu => iff_of_true hu ⟨t, ht, fun x hx => hUt ?_⟩)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact (himg _).2 ⟨i, rfl⟩
  · refine .inl (key h _ fun φ hφ himg u hu => ⟨fun ⟨_, hu⟩ => ?_, fun ⟨t, ht, hut⟩ => ⟨hu, ?_⟩⟩)
    · obtain ⟨i, hi⟩ : ∃ i, i ∉ u := by
        by_contra! h
        exact hu (Finset.eq_univ_iff_forall.2 h)
      have hiU : φ i ∈ places U := (himg _).2 ⟨i, rfl⟩
      obtain ⟨t, ht, h⟩ := hL (φ i) (List.mem_toFinset.1 (hU ▸ hiU))
      rw [places_two_pow_xor hiU] at h
      refine ⟨t, ht, fun x hx => h ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_erase.2 ⟨fun e => hi (hφ e ▸ hj), (himg _).2 ⟨j, rfl⟩⟩
    · rintro rfl
      refine hlt t ht fun x hx => hut ?_
      obtain ⟨i, rfl⟩ := (himg x).1 hx
      exact Finset.mem_image_of_mem φ (Finset.mem_univ i)

/-- **Manifolds recognised by exchanges.** A complex on labels below `N` is a combinatorial manifold
with boundary when exchanges reduce the links of its vertices to simplices and boundaries of
simplices. -/
theorem isCombinatorialManifoldWithBoundary_of_reduce {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {K : SimplicialComplex ℝ E} {φ : ℕ → E} {N : ℕ} (hφ : Set.InjOn φ {x | x < N})
    (hlt : ∀ t ∈ L, ∀ x ∈ places t, x < N)
    (hK : K.faces = (fun s => s.image φ) '' (ofBinary L).faces)
    (h : ∀ v < N, linkAt v L = [] ∨ isStandard n (reduce (linkAt v L))) :
    K.IsCombinatorialManifoldWithBoundary (n + 1) := by
  refine ⟨hK ▸ (finite_faces_ofBinary L).image _, fun w hw => ?_⟩
  obtain ⟨s, ⟨-, t₀, ht₀, hst₀⟩, hs⟩ : {w} ∈ (fun s => s.image φ) '' (ofBinary L).faces := hK ▸ hw
  obtain ⟨v, hvs, rfl⟩ := Finset.mem_image.1 (hs.symm.subset (Finset.mem_singleton_self w))
  have hv := hlt t₀ ht₀ v (hst₀ hvs)
  have hmem : ∀ s, s ∈ K.faces ↔ s ∈ (fun s => s.image φ) '' (ofBinary L).faces := fun s => by
    rw [hK]
  have hlink : (K.link {φ v}).faces = (fun s => s.image φ) '' (ofBinary (linkAt v L)).faces := by
    refine Set.ext fun s => ⟨fun ⟨hs, hd, hvs⟩ => ?_, ?_⟩
    · obtain ⟨u, ⟨-, t, ht, hut⟩, hu⟩ := (hmem _).1 hvs
      change u.image φ = {φ v} ∪ s at hu
      have hvu : v ∈ u := by
        obtain ⟨y, hy, hyv⟩ := Finset.mem_image.1 (hu.symm.subset
          (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
        exact hφ (hlt t ht y (hut hy)) hv hyv ▸ hy
      have hus : (u.erase v).image φ = s := by
        rw [← Finset.sdiff_singleton_eq_erase, Finset.image_sdiff_of_injOn
          (hφ.mono fun x hx => hlt t ht x (hut hx)) (Finset.singleton_subset_iff.2 hvu), hu,
          Finset.image_singleton, Finset.union_sdiff_cancel_left hd]
      refine ⟨u.erase v, ⟨Finset.image_nonempty.1 (hus ▸ K.nonempty_of_mem_faces hs), _,
        mem_linkAt.2 ⟨t, ht, hut hvu, rfl⟩, ?_⟩, hus⟩
      rw [places_two_pow_xor (hut hvu)]
      exact Finset.erase_subset_erase v hut
    · rintro ⟨u, ⟨hne, r, hr, hur⟩, rfl⟩
      obtain ⟨t, ht, hvt, rfl⟩ := mem_linkAt.1 hr
      rw [places_two_pow_xor hvt] at hur
      have hut := hur.trans (Finset.erase_subset v _)
      refine ⟨(hmem _).2 ⟨u, ⟨hne, t, ht, hut⟩, rfl⟩, ?_, (hmem _).2 ⟨insert v u,
        ⟨Finset.insert_nonempty _ _, t, ht, Finset.insert_subset hvt hut⟩,
        Finset.image_insert φ v u⟩⟩
      rw [Finset.disjoint_singleton_left]
      intro h
      obtain ⟨y, hy, hyv⟩ := Finset.mem_image.1 h
      exact (Finset.mem_erase.1 (hur hy)).1 (hφ (hlt t ht y (hut hy)) hv hyv)
  have hne : linkAt v L ≠ [] := fun h => by
    have := mem_linkAt.2 ⟨t₀, ht₀, hst₀ hvs, rfl⟩
    simp [h] at this
  obtain ⟨e⟩ := nonempty_plEquiv_of_image (finite_faces_ofBinary (linkAt v L)) φ (K.link {φ v})
    (hφ.mono fun x ⟨_, r, hr, hx⟩ => by
      obtain ⟨t, ht, hvt, rfl⟩ := mem_linkAt.1 hr
      rw [places_two_pow_xor hvt, Finset.singleton_subset_iff] at hx
      exact hlt t ht x (Finset.mem_of_mem_erase hx)) hlink
  exact (of_reduce (isSphereOrBall_of_isStandard ((h v hv).resolve_left hne))).imp
    (fun ⟨e'⟩ => ⟨e.symm.trans e'⟩) fun ⟨e'⟩ => ⟨e.symm.trans e'⟩

end Binary

end PreAbstractSimplicialComplex
