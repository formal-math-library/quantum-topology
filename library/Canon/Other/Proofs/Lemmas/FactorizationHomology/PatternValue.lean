import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListedMoveChain
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListedMoveTurn
import Canon.Other.Proofs.Lemmas.FactorizationHomology.FramingTurns
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternMove
import Canon.Other.Proofs.Lemmas.Topology.GroupoidGlue

/-!
# Values of families of points on the surface of a gluing pattern

A family of framed points stands for the free module on the product of the labels in the
lexicographic order of the positions. In a small move the framings turn, points on cocores jump
round their handles and the order changes by the positive braid. When two jumps commute these
values of small moves compose, so they give a functor on the fundamental groupoid.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.

## Main definitions

* `Canon.GluingPattern.JumpsExchange`: the two laws for the jumps.
* `Canon.GluingPattern.moveValue`: the value of a small move.
* `Canon.GluingPattern.patternValue`: the functor on the fundamental groupoid.

## Main results

* `Canon.GluingPattern.moveValue_trans`: values of small moves compose.
* `Canon.GluingPattern.patternValue_map_short`: a short path goes to the value of the move.
-/

open CategoryTheory MonoidalCategory Function Set Topology

noncomputable section

namespace Canon.GluingPattern

open ListedMove

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] {a : Mon A}
  {n r : ℕ} (P : GluingPattern n)

/-- The key of the place where a point lands. -/
def landKey (c : P.PointFamily r) (i : Fin r) (o : Option (Fin n)) : ℝ ×ₗ ℝ :=
  lexKey (P.landing c i o)

/-- The value lists the points by their order. -/
theorem keyList_key (c : P.PointFamily r) : keyList (P.key c) = List.ofFn (P.order c) :=
  rfl

/-- Two jumps commute: round two handles with the places of their ends compared, and round one
handle, where the object behind at the lower end is in front at the upper end. -/
structure JumpsExchange (J : Fin n → (freeModule a ≅ freeModule a)) : Prop where
  /-- Two handles. -/
  two : ∀ p q, p ≠ q → JumpsCommute (J p) (J q) (P.fst p < P.fst q) (P.snd p < P.fst q)
    (P.fst p < P.snd q) (P.snd p < P.snd q)
  /-- One handle. -/
  one : ∀ p, JumpsCommute (J p) (J p) False False True True

theorem lexKey_lt_iff_place_lt {e e' : Fin n × Bool} (h : e ≠ e') {z w : ℂ}
    (hz : z.im = -2 ∧ 2 * ((P.place e : ℕ) : ℝ) < z.re ∧ z.re < 2 * (P.place e : ℕ) + 1)
    (hw : w.im = -2 ∧ 2 * ((P.place e' : ℕ) : ℝ) < w.re ∧ w.re < 2 * (P.place e' : ℕ) + 1) :
    lexKey z < lexKey w ↔ P.place e < P.place e' := by
  obtain ⟨-, a, b⟩ := hz
  obtain ⟨-, a', b'⟩ := hw
  rcases lt_or_gt_of_ne (fun he => h (P.place.injective he)) with hlt | hlt
  · have : ((P.place e : ℕ) : ℝ) + 1 ≤ (P.place e' : ℕ) := by exact_mod_cast hlt
    exact iff_of_true (lexKey_lt_lexKey.2 (.inl (by linarith))) hlt
  · have : ((P.place e' : ℕ) : ℝ) + 1 ≤ (P.place e : ℕ) := by exact_mod_cast hlt
    refine iff_of_false (fun h' => ?_) hlt.not_gt
    rcases lexKey_lt_lexKey.1 h' with h' | ⟨h', -⟩ <;> linarith

variable {P}

/-- The law for the jumps that two points of a family can make. -/
theorem JumpsExchange.comm {J : Fin n → (freeModule a ≅ freeModule a)} (hJ : P.JumpsExchange J)
    (c : P.PointFamily r) {i j : Fin r} {p q : Fin n} (hij : i ≠ j)
    (hi : P.CanLand c i (some p)) (hj : P.CanLand c j (some q)) :
    JumpsCommute (J p) (J q) (P.landKey c i none < P.landKey c j none)
        (P.landKey c i (some p) < P.landKey c j none)
        (P.landKey c i none < P.landKey c j (some q))
        (P.landKey c i (some p) < P.landKey c j (some q)) ∨
      JumpsCommute (J q) (J p) (P.landKey c j none < P.landKey c i none)
        (P.landKey c j (some q) < P.landKey c i none)
        (P.landKey c j none < P.landKey c i (some p))
        (P.landKey c j (some q) < P.landKey c i (some p)) := by
  obtain ⟨ai, bi⟩ := And.intro (P.position_of_mem_cocore hi) (P.landing_some_bounds hi)
  obtain ⟨aj, bj⟩ := And.intro (P.position_of_mem_cocore hj) (P.landing_some_bounds hj)
  have key := fun {e e' : Fin n × Bool} (h : e ≠ e') {z w : ℂ} hz hw =>
    P.lexKey_lt_iff_place_lt h (z := z) (w := w) hz hw
  by_cases hpq : p = q
  · subst hpq
    have e₁ : ∀ {i j : Fin r}, P.CanLand c i (some p) → P.CanLand c j (some p) →
        (P.landKey c i (some p) < P.landKey c j none ↔ False) ∧
          (P.landKey c i none < P.landKey c j (some p) ↔ True) := fun hi hj =>
      ⟨iff_false_intro fun h => (P.lt p).not_gt ((key (e := (p, true)) (e' := (p, false))
          (by simp) (P.landing_some_bounds hi) (P.position_of_mem_cocore hj)).1 h),
        iff_true_intro ((key (e := (p, false)) (e' := (p, true)) (by simp)
          (P.position_of_mem_cocore hi) (P.landing_some_bounds hj)).2 (P.lt p))⟩
    have hne : (P.position (c.point i)).re ≠ (P.position (c.point j)).re := fun h =>
      hij (c.2.1 (P.injective_position (Complex.ext h (ai.1.trans aj.1.symm))))
    have e₂ : ∀ {i j : Fin r}, P.CanLand c i (some p) → P.CanLand c j (some p) →
        (P.position (c.point j)).re < (P.position (c.point i)).re →
        (P.landKey c i none < P.landKey c j none ↔ False) ∧
          (P.landKey c i (some p) < P.landKey c j (some p) ↔ True) := fun {i j} hi hj h => by
      refine ⟨iff_false_intro fun h' => ?_, iff_true_intro (lexKey_lt_lexKey.2 (.inl ?_))⟩
      · rcases lexKey_lt_lexKey.1 h' with h' | ⟨h', -⟩
        · exact h.not_gt h'
        · exact h.ne' h'
      · simp only [landing, across_re]
        linarith
    rcases lt_or_gt_of_ne hne with h | h
    · refine Or.inr ?_
      have := hJ.one p
      simp only [JumpsCommute, passToFront, (e₁ hj hi).1, (e₁ hj hi).2, (e₂ hj hi h).1,
        (e₂ hj hi h).2] at this ⊢
      exact this
    · refine Or.inl ?_
      have := hJ.one p
      simp only [JumpsCommute, passToFront, (e₁ hi hj).1, (e₁ hi hj).2, (e₂ hi hj h).1,
        (e₂ hi hj h).2] at this ⊢
      exact this
  · refine Or.inl ?_
    have h₀ : P.landKey c i none < P.landKey c j none ↔ P.fst p < P.fst q :=
      key (by simp [hpq]) ai aj
    have h₁ : P.landKey c i (some p) < P.landKey c j none ↔ P.snd p < P.fst q :=
      key (by simp) bi aj
    have h₂ : P.landKey c i none < P.landKey c j (some q) ↔ P.fst p < P.snd q :=
      key (by simp) ai bj
    have h₃ : P.landKey c i (some p) < P.landKey c j (some q) ↔ P.snd p < P.snd q :=
      key (by simp [hpq]) bi bj
    have := hJ.two p q hpq
    simp only [JumpsCommute, passToFront, h₀, h₁, h₂, h₃] at this ⊢
    exact this

variable [BalancedBraided A] (J : Fin n → (freeModule a ≅ freeModule a))

/-- The turns of the framings in a small move. -/
def turns (c y : P.PointFamily r) : Fin r → ℤ :=
  fun i => turnCount (c.framing i) (y.framing i)

/-- The value of a small move: the turns, the jumps and the positive braid after them. -/
def moveValue (c y : P.PointFamily r) : keyValue a (P.key c) ≅ keyValue a (P.key y) :=
  turnValue a (turns c y) (keyList (P.key c)) ≪≫
    chain J (P.landKey c) (jumpList (P.jumps c y)) (fun _ => none) (P.key y)

/-- A move without jumps. -/
theorem moveValue_of_jumps_eq_none {c y : P.PointFamily r} (h : ∀ i, P.jumps c y i = none) :
    moveValue J c y =
      turnValue a (turns c y) (keyList (P.key c)) ≪≫ braid a (P.key c) (P.key y) := by
  have : jumpList (P.jumps c y) = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa [h] using mem_jumpList.1 hx
  rw [moveValue, this]
  rfl

theorem turns_trans {c y z : P.PointFamily r} (hy : y ∈ P.moveNhd c) (hz : z ∈ P.moveNhd y) :
    turns c z = turns c y + turns y z :=
  funext fun i => turnCount_add (c.2.2 i)
    ((hy i).2.trans_le (by linarith [norm_nonneg (c.framing i)]))
    ((hz i).2.trans_le (by linarith [norm_nonneg (y.framing i)]))

variable {J}

omit [BalancedBraided A] in
/-- The chain of the first move of two and the one of the second make the chain of their sum. -/
theorem chain_moves {c y z : P.PointFamily r} (hJ : P.JumpsExchange J) (hy : y ∈ P.moveNhd c)
    (hz : z ∈ P.moveNhd y) (hz' : z ∈ P.moveNhd c) :
    chain J (P.landKey c) (jumpList (P.jumps c y)) (fun _ => none) (P.key y) ≪≫
        chain J (P.landKey y) (jumpList (P.jumps y z)) (fun _ => none) (P.key z) =
      chain J (P.landKey c) (jumpList (P.jumps c z)) (fun _ => none) (P.key z) := by
  have tr := fun i => jumps_trans hy hz hz' i
  let near : (Fin r → Option (Fin n)) → (Fin r → Option (Fin n)) → Prop := fun o o' =>
    ∀ i, P.CanLand c i (o i) ∧ P.CanLand y i (o' i) ∧
      dist (P.landing y i (o' i)) (P.landing c i (o i)) < P.radius c
  let Q : List (Fin r × Fin n) → (Fin r → Option (Fin n)) → (Fin r → Option (Fin n)) → Prop :=
    fun l o o' => near o o' ∧ (∀ x ∈ l, P.jumps y z x.1 = some x.2) ∧
      ∀ i, i ∉ l.map Prod.fst → o' i = P.jumps y z i
  have hnext : ∀ j p l o o', Q ((j, p) :: l) o o' →
      Q l (update o j (some p)) (update o' j (some p)) := by
    intro j p l o o' ⟨hn, hl, he⟩
    refine ⟨fun i => ?_, fun x hx => hl x (List.mem_cons_of_mem _ hx), fun i hi => ?_⟩
    · by_cases e : i = j
      · subst e
        obtain ⟨e₀, hc, -⟩ := (tr i).2 p (hl _ List.mem_cons_self)
        have h₁ : P.CanLand y i (some p) :=
          (hl (i, p) List.mem_cons_self) ▸ (canLand_jumps hz i).1
        have d := (canLand_jumps hy i).2
        rw [e₀] at d
        simp only [update_self]
        exact ⟨hc, h₁, (P.dist_across p _ _).trans_lt d⟩
      · simpa [update_of_ne e] using hn i
    · by_cases e : i = j
      · subst e
        simpa using (hl (i, p) List.mem_cons_self).symm
      · rw [update_of_ne e]
        exact he i (by simp [e, hi])
  have bottom : ∀ {o o'}, near o o' → ∀ {j p}, P.jumps y z j = some p → ∀ x,
      keysOf (P.landKey c) o x < keysOf (P.landKey c) o j →
        keysOf (P.landKey y) o' x < keysOf (P.landKey y) o' j := by
    intro o o' hn j p hp x hx
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · obtain ⟨-, him, -, -⟩ := re_eq_of_lexKey_reversed
        ((P.isRadius_radius c).re_gap x j (o x) (o j))
        ((P.isRadius_radius c).im_gap x j (o x) (o j))
        (hn x).2.2 (hn j).2.2 hx h
      have hb : (P.landing c j (o j)).im = -2 := by
        rcases e : o j with - | q
        · exact (P.position_of_mem_cocore ((tr j).2 p hp).2.1).1
        · exact (P.landing_some_bounds (e ▸ (hn j).1)).1
      linarith [P.neg_two_le_im_landing c x (hn x).1]
    · exact hx.ne (congrArg _ (P.injective_landing (fun i => (hn i).2.1)
        (lexKey_injective h)).symm)
  have e₂ := braid_chain J (P.landKey c) (P.landKey y) Q (P.injective_key z)
    (fun l o o' h => ⟨lexKey_injective.comp (P.injective_landing fun i => (h.1 i).1),
      lexKey_injective.comp (P.injective_landing fun i => (h.1 i).2.1)⟩)
    hnext
    (fun j p l o o' h => ⟨bottom h.1 (h.2.1 _ List.mem_cons_self),
      bottom (hnext j p l o o' h).1 (h.2.1 _ List.mem_cons_self)⟩)
    (fun o o' ⟨hn, _, he⟩ i j hij hji => by
      obtain ⟨-, -, him, hre⟩ := re_eq_of_lexKey_reversed
        ((P.isRadius_radius c).re_gap i j (o i) (o j))
        ((P.isRadius_radius c).im_gap i j (o i) (o j))
        (hn i).2.2 (hn j).2.2 hij hji
      by_contra h
      rcases (not_lt.1 h).lt_or_eq with h | h
      · have hd : ∀ k, dist (P.position (z.point k)) (P.landing y k (o' k)) < P.radius y :=
          fun k => he k (by simp) ▸ (canLand_jumps hz k).2
        obtain ⟨e, -⟩ := re_eq_of_lexKey_reversed
          ((P.isRadius_radius y).re_gap j i (o' j) (o' i))
          ((P.isRadius_radius y).im_gap j i (o' j) (o' i)) (hd j) (hd i) hji h
        exact hre.ne e
      · exact hij.ne (congrArg _ (P.injective_key z h)))
    (jumpList (P.jumps y z)) (P.jumps c y) (fun _ => none)
    ⟨fun i => ⟨(canLand_jumps hy i).1, trivial, (canLand_jumps hy i).2⟩,
      fun x hx => mem_jumpList.1 hx, fun i hi => by
        rcases h : P.jumps y z i with - | p
        · rfl
        · exact absurd (List.mem_map.2 ⟨(i, p), mem_jumpList.2 h, rfl⟩) hi⟩
  refine (chain_trans J (P.landKey c) (t' := P.key y) (l₁ := jumpList (P.jumps c y))
    (l₂ := jumpList (P.jumps y z))
    (chain J (P.landKey y) (jumpList (P.jumps y z)) (fun _ => none) (P.key z)) (by
      rw [afterJumps_jumpList]
      exact e₂)).trans ?_
  have hdisj : ∀ i p q, P.jumps c y i = some p → P.jumps y z i = some q → False :=
    fun i p q h h' => by simp [((tr i).2 q h').1] at h
  refine chain_perm J (P.landKey c) (fun i o => P.CanLand c i o)
    (fun o ho => lexKey_injective.comp (P.injective_landing ho))
    (fun i j p q hij _ _ hi hj => hJ.comm c hij hi hj) ?_ _ ?_ (fun _ => trivial) ?_
  · refine (List.perm_ext_iff_of_nodup ?_ ((nodup_map_fst_jumpList _).of_map _)).2 fun x => ?_
    · refine List.nodup_append'.2 ⟨(nodup_map_fst_jumpList _).of_map _,
        (nodup_map_fst_jumpList _).of_map _, fun x hx hx' => ?_⟩
      exact hdisj _ _ _ (mem_jumpList.1 hx) (mem_jumpList.1 hx')
    · simp only [List.mem_append, mem_jumpList]
      rcases h : P.jumps y z x.1 with - | q
      · simp [(tr x.1).1 h]
      · simp [((tr x.1).2 q h).1, ((tr x.1).2 q h).2.2]
  · rw [List.map_append]
    refine List.nodup_append'.2 ⟨nodup_map_fst_jumpList _, nodup_map_fst_jumpList _,
      fun i hi hi' => ?_⟩
    obtain ⟨⟨_, p⟩, hx, rfl⟩ := List.mem_map.1 hi
    obtain ⟨⟨_, q⟩, hx', e⟩ := List.mem_map.1 hi'
    exact hdisj _ p q (mem_jumpList.1 hx) (e ▸ mem_jumpList.1 hx')
  · intro x hx
    refine ⟨?_, rfl⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact mem_jumpList.1 hx ▸ (canLand_jumps hy x.1).1
    · exact ((tr x.1).2 x.2 (mem_jumpList.1 hx)).2.1

/-- Values of successive small moves compose. -/
theorem moveValue_trans (hJ : P.JumpsExchange J) {c y z : P.PointFamily r}
    (hy : y ∈ P.moveNhd c) (hz : z ∈ P.moveNhd y) (hz' : z ∈ P.moveNhd c) :
    moveValue J c z = moveValue J c y ≪≫ moveValue J y z := by
  have h := turnValue_comm (turns y z)
    (chain J (P.landKey c) (jumpList (P.jumps c y)) (fun _ => none) (P.key y))
  rw [moveValue, moveValue, moveValue, turns_trans hy hz, turnValue_add, ← chain_moves hJ hy hz hz']
  have key : ∀ {X Y Z : (Fin r → A) ⥤ (actionMonad a A).Algebra} (t t' : X ≅ X) (t'' : Y ≅ Y)
      (e : X ≅ Y) (e' : Y ≅ Z), t' ≪≫ e = e ≪≫ t'' →
        (t ≪≫ t') ≪≫ e ≪≫ e' = (t ≪≫ e) ≪≫ t'' ≪≫ e' := by
    intro X Y Z t t' t'' e e' h
    rw [Iso.trans_assoc, ← Iso.trans_assoc t', h, Iso.trans_assoc, Iso.trans_assoc]
  exact key _ _ _ _ _ h

variable (J)

/-- The values with those of the small moves. -/
def valueGlue (hJ : P.JumpsExchange J) (r : ℕ) :
    GroupoidGlue (P.PointFamily r) ((Fin r → A) ⥤ (actionMonad a A).Algebra) where
  obj c := keyValue a (P.key c)
  nhd c := interior (P.moveNhd c)
  isOpen_nhd _ := isOpen_interior
  mem_nhd c := mem_interior_iff_mem_nhds.2 (P.moveNhd_mem_nhds c)
  move {c y} _ := moveValue J c y
  move_trans hy hz hz' :=
    moveValue_trans hJ (interior_subset hy) (interior_subset hz') (interior_subset hz)

/-- The value of families of points, as a functor on the fundamental groupoid. -/
def patternValue (hJ : P.JumpsExchange J) (r : ℕ) :
    FundamentalGroupoid (P.PointFamily r) ⥤ (Fin r → A) ⥤ (actionMonad a A).Algebra :=
  (valueGlue J hJ r).functor

/-- A short path goes to the value of the small move to its end. -/
theorem patternValue_map_short (hJ : P.JumpsExchange J) {c y : P.PointFamily r} (p : Path c y)
    (hp : range p ⊆ interior (P.moveNhd c)) :
    (patternValue J hJ r).map (X := ⟨c⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p) =
      (moveValue J c y).hom :=
  (valueGlue J hJ r).functor_map_short p hp

end Canon.GluingPattern

end
