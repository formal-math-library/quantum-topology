import Canon.Lemmas.StateCircles.SubDiagram

/-!
# The closed curves that avoid a set of darts

Setting of `Canon.Lemmas.StateCircles.Basic`.  The closed curves of a pairing that contain no
dart of a set `S` are counted by `StateCircles.curvesAvoiding`.  The count does not see the
pairing inside `S` (`StateCircles.curvesAvoiding_congr`), and it drops by one when a dart of an
avoiding curve is added to `S` (`StateCircles.curvesAvoiding_insert_add_one`).
-/

namespace StateCircles

variable {H : Type*}

/-- The number of closed curves of the pairing `τ` that contain no dart of the set `S`. -/
noncomputable def curvesAvoiding (α τ : H → H) (S : Set H) : ℕ :=
  Nat.card {q : Quotient (circleSetoid α τ) // ∀ y ∈ S, q ≠ Quotient.mk _ y}

/-- The curves avoiding `S` are counted by the classes of the darts whose circle misses `S`. -/
theorem curvesAvoiding_eq_card_comap (α τ : H → H) (S : Set H) :
    curvesAvoiding α τ S = Nat.card (Quotient ((circleSetoid α τ).comap
      (Subtype.val : {x // ∀ y : S, ¬ circleSetoid α τ x y} → H))) := by
  unfold curvesAvoiding
  rw [← Setoid.card_not_range_eq_card_quotient_comap (circleSetoid α τ)
    (Subtype.val : S → H)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q =>
    ⟨fun h y => h y.1 y.2, fun h y hy => h ⟨y, hy⟩⟩)

/-- Every closed curve avoids the empty set. -/
theorem curvesAvoiding_empty (α τ : H → H) :
    curvesAvoiding α τ ∅ = numCircles α τ :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ y hy => absurd hy (Set.notMem_empty y))

/-- Two sets that meet the same closed curves are avoided by the same closed curves. -/
theorem curvesAvoiding_eq_of_meet {α τ : H → H} {S S' : Set H}
    (h : ∀ y ∈ S, ∃ y' ∈ S', circleSetoid α τ y y')
    (h' : ∀ y' ∈ S', ∃ y ∈ S, circleSetoid α τ y' y) :
    curvesAvoiding α τ S = curvesAvoiding α τ S' := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ⟨fun hq y hy => ?_, fun hq y hy => ?_⟩)
  · obtain ⟨z, hz, hyz⟩ := h' y hy
    exact fun e => hq z hz (e.trans (Quotient.sound hyz))
  · obtain ⟨z, hz, hyz⟩ := h y hy
    exact fun e => hq z hz (e.trans (Quotient.sound hyz))

/-- Adding a dart of a curve that already meets the set changes nothing. -/
theorem curvesAvoiding_insert_of_rel {α τ : H → H} {S : Set H} {x y : H} (hy : y ∈ S)
    (hxy : circleSetoid α τ x y) : curvesAvoiding α τ (insert x S) = curvesAvoiding α τ S := by
  refine curvesAvoiding_eq_of_meet (fun z hz => ?_) fun z hz =>
    ⟨z, Set.mem_insert_of_mem x hz, Setoid.refl' _ z⟩
  rcases Set.mem_insert_iff.1 hz with rfl | hz
  · exact ⟨y, hy, hxy⟩
  · exact ⟨z, hz, Setoid.refl' _ z⟩

/-- Adding a dart of a curve that avoids the set removes this curve from the count. -/
theorem curvesAvoiding_insert_add_one [Finite H] {α τ : H → H} {S : Set H} {x : H}
    (hx : ∀ y ∈ S, ¬ circleSetoid α τ x y) :
    curvesAvoiding α τ (insert x S) + 1 = curvesAvoiding α τ S := by
  classical
  let q₀ : {q : Quotient (circleSetoid α τ) // ∀ y ∈ S, q ≠ Quotient.mk _ y} :=
    ⟨Quotient.mk _ x, fun y hy e => hx y hy (Quotient.exact e)⟩
  have e : {q : Quotient (circleSetoid α τ) // ∀ y ∈ insert x S, q ≠ Quotient.mk _ y} ≃
      {q : {q : Quotient (circleSetoid α τ) // ∀ y ∈ S, q ≠ Quotient.mk _ y} // q ≠ q₀} :=
    { toFun := fun q => ⟨⟨q.1, fun y hy => q.2 y (Set.mem_insert_of_mem x hy)⟩,
        fun e => q.2 x (Set.mem_insert x S) (congrArg Subtype.val e)⟩
      invFun := fun q => ⟨q.1.1, fun y hy => by
        rcases Set.mem_insert_iff.1 hy with rfl | hy
        · exact fun e => q.2 (Subtype.ext e)
        · exact q.1.2 y hy⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold curvesAvoiding
  rw [Nat.card_congr e, ← Nat.card_congr (Equiv.optionSubtypeNe q₀), Finite.card_option]

/-- A set inside one closed curve is avoided by all closed curves but one. -/
theorem curvesAvoiding_add_one_eq_numCircles [Finite H] {α τ : H → H} {S : Set H} {x : H}
    (hx : x ∈ S) (hS : ∀ y ∈ S, circleSetoid α τ y x) :
    curvesAvoiding α τ S + 1 = numCircles α τ := by
  have h1 : curvesAvoiding α τ S = curvesAvoiding α τ (insert x ∅) :=
    curvesAvoiding_eq_of_meet (fun y hy => ⟨x, Set.mem_insert x ∅, hS y hy⟩) fun y hy => by
      rcases Set.mem_insert_iff.1 hy with rfl | hy
      · exact ⟨y, hx, Setoid.refl' _ y⟩
      · exact absurd hy (Set.notMem_empty y)
  rw [h1, curvesAvoiding_insert_add_one (x := x) fun y hy => absurd hy (Set.notMem_empty y),
    curvesAvoiding_empty]

/-- The curve of a dart that avoids `S` is also a curve of a pairing that agrees with the first
one outside `S`. -/
theorem circleSetoid_iff_of_avoiding {α τ τ' : H → H} {S : Set H}
    (hτ' : ∀ z, τ' (τ' z) = z) (hagree : ∀ z, z ∉ S → τ z = τ' z) {x : H}
    (hx : ∀ y ∈ S, ¬ circleSetoid α τ x y) (y : H) :
    circleSetoid α τ' x y ↔ circleSetoid α τ x y := by
  have hmiss : ∀ z, circleSetoid α τ x z → z ∉ S := fun z hz hzS => hx z hzS hz
  have sat : (circleSetoid α τ').IsSaturated {z | circleSetoid α τ x z} := by
    refine isSaturated_circleSetoid (fun u => ?_) fun u => ?_
    · exact ⟨fun h => Setoid.trans' _ h (circleSetoid_apply_left α τ u),
        fun h => Setoid.trans' _ h (Setoid.symm' _ (circleSetoid_apply_left α τ u))⟩
    · constructor
      · intro h
        show circleSetoid α τ x (τ' u)
        rw [← hagree u (hmiss u h)]
        exact Setoid.trans' _ h (circleSetoid_apply_right α τ u)
      · intro h
        have h1 : circleSetoid α τ x (τ (τ' u)) :=
          Setoid.trans' _ h (circleSetoid_apply_right α τ _)
        rw [hagree _ (hmiss _ h), hτ'] at h1
        exact h1
  constructor
  · exact fun h => sat x y h (Setoid.refl' (circleSetoid α τ) x)
  · exact fun h => circleSetoid_of_agree_on
      (K := {z | circleSetoid α τ x z}) (fun u v huv hu => Setoid.trans' _ hu huv)
      (fun u hu => hagree u (hmiss u hu)) (Setoid.refl' (circleSetoid α τ) x) h

/-- **The count does not see the pairing inside the set.** -/
theorem curvesAvoiding_congr {α τ τ' : H → H} {S : Set H} (hτ : ∀ z, τ (τ z) = z)
    (hτ' : ∀ z, τ' (τ' z) = z) (hagree : ∀ z, z ∉ S → τ z = τ' z) :
    curvesAvoiding α τ S = curvesAvoiding α τ' S := by
  have hiff : ∀ x, (∀ y : S, ¬ circleSetoid α τ x y) ↔ ∀ y : S, ¬ circleSetoid α τ' x y := by
    refine fun x => ⟨fun h y hy => ?_, fun h y hy => ?_⟩
    · exact h y ((circleSetoid_iff_of_avoiding hτ' hagree (fun z hz => h ⟨z, hz⟩) y.1).1 hy)
    · exact h y ((circleSetoid_iff_of_avoiding hτ (fun z hz => (hagree z hz).symm)
        (fun z hz => h ⟨z, hz⟩) y.1).1 hy)
  rw [curvesAvoiding_eq_card_comap, curvesAvoiding_eq_card_comap]
  refine Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight hiff) ?_)
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  exact (circleSetoid_iff_of_avoiding hτ' hagree (fun z hz => hx ⟨z, hz⟩) y).symm

end StateCircles
