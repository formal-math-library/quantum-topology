import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleOuter

/-!
# Two copies of the strands outside a triangle

Two copies of a diagram, joined at some points, with further pairs at the corners of a triangle:
the classes are those at the corners, read on twenty-four places, and those that miss the corners.

## Main definitions

* `ClarkMorrisonWalker.twoLevels`: the classes of two joined copies.

## Main results

* `ClarkMorrisonWalker.card_twoLevels`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Function Relation

/-- Two copies of classes, the copies of a class joined if it contains a point of `S`. -/
def twoLevels {X : Type*} (a : Setoid X) (S : X → Prop) : Setoid (Bool × X) where
  r u w := a u.2 w.2 ∧ (u.1 = w.1 ∨ ∃ z, a u.2 z ∧ S z)
  iseqv :=
    { refl := fun u => ⟨a.refl' _, .inl rfl⟩
      symm := fun ⟨h, h'⟩ => ⟨a.symm' h,
        h'.imp Eq.symm fun ⟨z, hz, hS⟩ => ⟨z, a.trans' (a.symm' h) hz, hS⟩⟩
      trans := fun ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ => ⟨a.trans' h₁ h₂, by
        rcases h₁' with e | h₁'
        · rcases h₂' with e' | ⟨z, hz, hS⟩
          exacts [.inl (e.trans e'), .inr ⟨z, a.trans' h₁ hz, hS⟩]
        · exact .inr h₁'⟩ }

/-- An equivalence contains two joined copies if it contains each and joins them at `S`. -/
theorem twoLevels_le {X : Type*} {a : Setoid X} {S : X → Prop} {T : Setoid (Bool × X)}
    (h : ∀ l x y, a x y → T (l, x) (l, y)) (h' : ∀ z, S z → T (false, z) (true, z)) :
    twoLevels a S ≤ T := by
  rintro ⟨l, x⟩ ⟨l', y⟩ ⟨hxy, rfl | ⟨z, hz, hS⟩⟩
  · exact h l x y hxy
  · change a x y at hxy
    change a x z at hz
    refine T.trans' (h l x z hz) (T.trans' ?_ (h l' z y (a.trans' (a.symm' hz) hxy)))
    cases l <;> cases l'
    exacts [T.refl' _, h' z hS, T.symm' (h' z hS), T.refl' _]

/-- The number of classes of a relation and pairs at the range of an injection. -/
theorem card_quotient_sup_map {V W : Type*} [Finite V] {ι : W → V} (hι : Injective ι)
    (a : Setoid V) (r : W → W → Prop) :
    Nat.card (Quotient (a ⊔ EqvGen.setoid (Relation.Map r ι ι))) =
      Nat.card (Quotient (a.comap ι ⊔ EqvGen.setoid r)) +
        Nat.card {c : Quotient a // ∀ w, Quotient.mk a (ι w) ≠ c} := by
  have : Finite W := Finite.of_injective ι hι
  let t : Setoid V :=
    { r := fun x y => x = y ∨ ∃ w w', ι w = x ∧ ι w' = y ∧ EqvGen r w w'
      iseqv :=
        { refl := fun _ => .inl rfl
          symm := fun h => h.imp Eq.symm fun ⟨w, w', h₁, h₂, h₃⟩ => ⟨w', w, h₂, h₁, .symm _ _ h₃⟩
          trans := fun {x y z} h h' => by
            rcases h with rfl | ⟨w, w', h₁, h₂, h₃⟩
            · exact h'
            rcases h' with rfl | ⟨u, u', h₄, h₅, h₆⟩
            · exact .inr ⟨w, w', h₁, h₂, h₃⟩
            · obtain rfl := hι (h₄.trans h₂.symm)
              exact .inr ⟨w, u', h₁, h₅, .trans _ _ _ h₃ h₆⟩ } }
  have ht : EqvGen.setoid (Relation.Map r ι ι) = t := by
    refine le_antisymm (Setoid.eqvGen_le fun x y ⟨w, w', h, hw, hw'⟩ =>
      .inr ⟨w, w', hw, hw', .rel _ _ h⟩) ?_
    rintro x y (rfl | ⟨w, w', rfl, rfl, h⟩)
    · exact Setoid.refl' _ _
    · induction h with
      | rel w w' h => exact .rel _ _ ⟨w, w', h, rfl, rfl⟩
      | refl w => exact Setoid.refl' _ _
      | symm w w' _ ih => exact Setoid.symm' _ ih
      | trans w w' u _ _ ih ih' => exact Setoid.trans' _ ih ih'
  obtain ⟨e, -⟩ := Gluing.nonempty_equiv_contract ι a t fun x y h hne => by
    obtain rfl | ⟨w, w', h₁, h₂, -⟩ := h
    exacts [absurd rfl hne, ⟨⟨w, h₁⟩, ⟨w', h₂⟩⟩]
  have hcomap : t.comap ι = EqvGen.setoid r := Setoid.ext fun w w' => by
    refine ⟨?_, fun h => .inr ⟨w, w', rfl, rfl, h⟩⟩
    rintro (h | ⟨u, u', h₁, h₂, h₃⟩)
    · exact hι h ▸ .refl _
    · exact hι h₁ ▸ hι h₂ ▸ h₃
  rw [hcomap] at e
  rw [ht, Nat.card_congr e, Nat.card_sum]

variable {D : LinkDiagram} {B : Finset (Fin D.numCrossings)} {F : Frame} {π : Pair}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}

/-- The point of two copies of a diagram at a place, the second triangle read across. -/
def levelPoint (F : Frame) (π : Pair) (v : Fin 3 ↪ Fin D.numCrossings) (base : Fin 3 → Fin 4)
    (x : Place) : Bool × MarkedPoint D.toUnorientedDiagram :=
  (x.1, .inl (cornerSlot F.clockwise v base (π.acrossAt x.1 x.2)))

/-- The places, numbered. -/
def placeEquiv : Place ≃ Fin 24 :=
  Equiv.ofBijective Pair.index
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨index_injective, rfl⟩)

/-- The classes of two copies of the outer strands that miss the triangle. -/
def missedClasses (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) (F : Frame)
    (v : Fin 3 ↪ Fin D.numCrossings) (base : Fin 3 → Fin 4)
    (S : MarkedPoint D.toUnorientedDiagram → Prop) : ℕ :=
  Nat.card {c : Quotient (twoLevels (cutSetoid D (IsCutCrossing D B v)) S) //
    ∀ x : Place, Quotient.mk _ (x.1, .inl (cornerSlot F.clockwise v base x.2)) ≠ c}

/-- The classes of two joined copies and pairs of places are those that miss the triangle and
those that the pairs and the pairing of the ways out generate. -/
theorem card_twoLevels {E : Way → Way}
    (hclass : ∀ x x', cutSetoid D (IsCutCrossing D B v) (.inl (cornerSlot F.clockwise v base x))
        (.inl (cornerSlot F.clockwise v base x')) ↔
      x' = x ∨ (¬IsOut x ∧ x' = side x) ∨ ∃ y, x = F.wayOut y ∧ x' = F.wayOut (E y))
    {S : MarkedPoint D.toUnorientedDiagram → Prop} {ps : List (Fin 24 × Fin 24)}
    (hside : ∀ x : Place, (Pair.index x, Pair.index (x.1, side x.2)) ∈ ps)
    (hstop : ∀ y, E y = y → ∃ z, cutSetoid D (IsCutCrossing D B v)
      (.inl (cornerSlot F.clockwise v base (F.wayOut y))) z ∧ S z)
    (hjoined : ∀ x, (∃ z, cutSetoid D (IsCutCrossing D B v)
        (.inl (cornerSlot F.clockwise v base x)) z ∧ S z) →
      (∃ y, x = F.wayOut y ∧ E y = y) ∨
        IsOut x ∧ (Pair.index (false, x), Pair.index (true, π.across x)) ∈ ps) :
    Nat.card (Quotient (twoLevels (cutSetoid D (IsCutCrossing D B v)) S ⊔ EqvGen.setoid
        (Relation.Map (fun x x' => (Pair.index x, Pair.index x') ∈ ps)
          (levelPoint F π v base) (levelPoint F π v base)))) =
      countClasses 24 (classMatrix 24 ((ps ++ F.wayPairs π E).map (Prod.map Fin.val Fin.val))) +
        missedClasses D B F v base S := by
  have hacross : ∀ l x, π.acrossAt l (side x) = side (π.acrossAt l x) := fun l x => by
    unfold Pair.acrossAt Pair.across
    split_ifs <;> revert x <;> decide
  have hι : Injective (levelPoint F π v base) := fun ⟨l, x⟩ ⟨l', x'⟩ h => by
    simp only [levelPoint, Prod.mk.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [← π.acrossAt_acrossAt l x, cornerSlot_injective h, π.acrossAt_acrossAt]
  rw [card_quotient_sup_map hι, ← card_quotient_eq_countClasses]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Nat.card_congr (Quotient.congr placeEquiv fun p q => ?_)
    set R := EqvGen.setoid fun i j : Fin 24 => (i, j) ∈ ps ++ F.wayPairs π E
    have hways : ∀ y, (Pair.index (false, F.wayOut y), Pair.index (false, F.wayOut (E y))) ∈
          F.wayPairs π E ∧ (Pair.index (true, π.across (F.wayOut y)),
            Pair.index (true, π.across (F.wayOut (E y)))) ∈ F.wayPairs π E ∨ E y = y :=
      fun y => or_iff_not_imp_right.2 fun hy =>
        ⟨List.mem_flatMap.2 ⟨y, mem_allWays y, by simp [hy]⟩,
          List.mem_flatMap.2 ⟨y, mem_allWays y, by simp [hy]⟩⟩
    have hloop : ∀ y, E y = y →
        R (Pair.index (false, F.wayOut y)) (Pair.index (true, π.across (F.wayOut y))) := fun y hy =>
      .rel _ _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, mem_allWays y, by simp [hy]⟩))
    have hR : ((twoLevels (cutSetoid D (IsCutCrossing D B v)) S).comap (levelPoint F π v base) ⊔
        EqvGen.setoid fun x x' => (Pair.index x, Pair.index x') ∈ ps) =
          R.comap Pair.index := by
      refine le_antisymm (sup_le ?_ (Setoid.eqvGen_le fun x x' h =>
        .rel _ _ (List.mem_append_left _ h))) ?_
      · intro x x' hxx
        obtain ⟨l, x, rfl⟩ : ∃ l z, x = (l, π.acrossAt l z) :=
          ⟨x.1, π.acrossAt x.1 x.2, by rw [π.acrossAt_acrossAt]⟩
        obtain ⟨l', x', rfl⟩ : ∃ l z, x' = (l, π.acrossAt l z) :=
          ⟨x'.1, π.acrossAt x'.1 x'.2, by rw [π.acrossAt_acrossAt]⟩
        obtain ⟨hxx, hlev⟩ := hxx
        simp only [levelPoint, Pair.acrossAt_acrossAt] at hxx hlev
        have same : ∀ l, R (Pair.index (l, π.acrossAt l x)) (Pair.index (l, π.acrossAt l x')) := by
          intro l
          rcases (hclass x x').1 hxx with rfl | ⟨-, rfl⟩ | ⟨y, rfl, rfl⟩
          · exact R.refl' _
          · rw [hacross]
            exact .rel _ _ (List.mem_append_left _ (hside (l, _)))
          · rcases hways y with ⟨h₀, h₁⟩ | hy
            · cases l
              exacts [.rel _ _ (List.mem_append_right _ h₀),
                .rel _ _ (List.mem_append_right _ h₁)]
            · rw [hy]
        rcases hlev with rfl | hz
        · exact same l
        · have hjump : R (Pair.index (false, x)) (Pair.index (true, π.across x)) := by
            rcases hjoined x hz with ⟨y, rfl, hy⟩ | ⟨-, hy⟩
            exacts [hloop y hy, .rel _ _ (List.mem_append_left _ hy)]
          refine R.trans' (y := Pair.index (l', π.acrossAt l' x)) ?_ (same l')
          cases l <;> cases l'
          exacts [R.refl' _, hjump, R.symm' hjump, R.refl' _]
      · intro x x' h
        suffices H : ∀ i j, R i j →
            ((twoLevels (cutSetoid D (IsCutCrossing D B v)) S).comap (levelPoint F π v base) ⊔
              EqvGen.setoid fun x x' => (Pair.index x, Pair.index x') ∈ ps)
                (placeEquiv.symm i) (placeEquiv.symm j) by
          have := H _ _ h
          rwa [show placeEquiv.symm (Pair.index x) = x from placeEquiv.symm_apply_apply x,
            show placeEquiv.symm (Pair.index x') = x' from placeEquiv.symm_apply_apply x'] at this
        refine fun i j hij => Setoid.eqvGen_le (s := Setoid.comap placeEquiv.symm
          ((twoLevels (cutSetoid D (IsCutCrossing D B v)) S).comap (levelPoint F π v base) ⊔
            EqvGen.setoid fun x x' => (Pair.index x, Pair.index x') ∈ ps)) ?_ hij
        intro i j hij
        obtain ⟨x, rfl⟩ := placeEquiv.surjective i
        obtain ⟨x', rfl⟩ := placeEquiv.surjective j
        simp only [Setoid.comap_rel, Equiv.symm_apply_apply]
        rcases List.mem_append.1 hij with hij | hij
        · exact le_sup_right (b := EqvGen.setoid fun x x' => (Pair.index x, Pair.index x') ∈ ps)
            (.rel _ _ hij)
        · refine le_sup_left (a := (twoLevels (cutSetoid D (IsCutCrossing D B v)) S).comap
            (levelPoint F π v base)) ?_
          obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 hij
          show twoLevels _ _ _ _
          by_cases hEy : E y = y
          · rw [if_pos hEy, List.mem_singleton, Prod.mk.injEq] at hy
            obtain rfl := index_injective hy.1
            obtain rfl := index_injective hy.2
            have hz := hstop y hEy
            refine ⟨?_, .inr ?_⟩
            · simp [levelPoint, Pair.acrossAt, Pair.across]
              split_ifs <;> simp [slide_slide]
            · simpa [levelPoint, Pair.acrossAt] using hz
          · rw [if_neg hEy, List.mem_cons, List.mem_singleton] at hy
            have hw := (hclass _ _).2 (.inr (.inr ⟨y, rfl, rfl⟩))
            rcases hy with hy | hy <;> simp only [Prod.mk.injEq] at hy <;>
              obtain rfl := index_injective hy.1 <;> obtain rfl := index_injective hy.2 <;>
              refine ⟨?_, .inl rfl⟩
            · exact hw
            · show cutSetoid _ _ (.inl (cornerSlot _ _ _ (π.acrossAt true (π.across _))))
                (.inl (cornerSlot _ _ _ (π.acrossAt true (π.across _))))
              have hid : ∀ z, π.acrossAt true (π.across z) = z := fun z =>
                π.acrossAt_acrossAt true z
              simp only [hid]
              exact hw
    rw [hR]
    rfl
  · have hrange : ∀ x : Place, ∃ x' : Place, levelPoint F π v base x' =
        (x.1, Sum.inl (cornerSlot F.clockwise v base x.2)) := fun x =>
      ⟨(x.1, π.acrossAt x.1 x.2), by simp [levelPoint, Pair.acrossAt_acrossAt]⟩
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ⟨fun h x => ?_, fun h x => ?_⟩)
    · obtain ⟨x', hx'⟩ := hrange x
      exact hx' ▸ h x'
    · exact h (x.1, π.acrossAt x.1 x.2)

end Canon.ClarkMorrisonWalker
