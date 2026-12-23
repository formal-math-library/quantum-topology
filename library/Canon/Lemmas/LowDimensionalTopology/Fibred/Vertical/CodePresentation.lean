/-
Listed presentations of the groups of vertical codes.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Code
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Computable
import Canon.Lemmas.LowDimensionalTopology.Presentation.IsoTest

/-!
# Presentations of vertical codes

The presentation of a code has the fibre as generator `0`, then the cones and the circles, the
generators of the base, and one reflection for each position at a circle.  A reflection squares
to one and commutes with the fibre, at a mirror also with the circle.  The group of the code is
the group of this presentation, so the model has words for the fibre, the circles, the
reflections and both kinds of ends, all primitive recursive in the code.

## Main definitions

* `LowDimensionalTopology.Fibred.VerticalCode.presentation`.
* `LowDimensionalTopology.Fibred.VerticalCode.circleWord`, `LowDimensionalTopology.Fibred.VerticalCode.reflWord`.

## Main results

* `LowDimensionalTopology.Fibred.VerticalCode.exists_presentation_iso`: it presents the group of the code.
* `LowDimensionalTopology.Fibred.VerticalCode.primrec_presentation`.
-/

open NormalSurfaces.SeifertClass NormalSurfaces.Conjugacy LowDimensionalTopology.SeifertBordered
open LowDimensionalTopology.Sol (eval gen powWord)
open LowDimensionalTopology.ClosedFibred (letterIndex conjRelator surfaceLetters)

namespace LowDimensionalTopology.Fibred.VerticalCode

variable (c : VerticalCode)

/-- The generators of the fibre and the base. -/
def genNum : ℕ := genCount c.1.1 c.1.2 (c.numCones + c.numCircles) + 1

/-- The positions of the reflections. -/
def slots : List (ℕ × ℕ) :=
  (List.range c.numCircles).flatMap fun j =>
    (List.range (circleLen (c.circle j))).map fun i => (j, i)

/-- The letter of a circle. -/
def circleLetter (j : ℕ) : ℕ := c.numCones + j + 1

/-- The word of a circle. -/
def circleWord (j : ℕ) : GenWord := [(c.circleLetter j, true)]

/-- The letter of a reflection. -/
def mirrorLetter (p : ℕ × ℕ) : ℕ := c.genNum + c.slots.idxOf p

/-- The word of a reflection at a position of a chain, one step beyond the last included. -/
def reflWord (j i : ℕ) : GenWord :=
  bif decide (i < circleLen (c.circle j)) then [(c.mirrorLetter (j, i), true)]
  else c.circleWord j ++ [(c.mirrorLetter (j, i - circleLen (c.circle j)), true)] ++
    [(c.circleLetter j, false)]

/-- The word of a commutator of two letters. -/
def commWord (a b : ℕ) : GenWord := [(a, true), (b, true), (a, false), (b, false)]

/-- The relators of the reflection at a place of the list of positions. -/
def mirrorRelators (k : ℕ) : List GenWord :=
  [[(c.genNum + k, true), (c.genNum + k, true)], commWord 0 (c.genNum + k)] ++
    bif (circleMirror (c.circle (c.slots.getD k (0, 0)).1)).isSome then
      [commWord (c.circleLetter (c.slots.getD k (0, 0)).1) (c.genNum + k)]
    else []

/-- The relators of the bordered group. -/
def baseRelators : List GenWord :=
  (List.range (genCount c.1.1 c.1.2 (c.numCones + c.numCircles))).map
      (conjRelator c.1.1 (c.numCones + c.numCircles)) ++
    [((List.range (c.numCones + c.numCircles)).map fun i => (i + 1, true)) ++
      surfaceLetters c.1.1 c.1.2 (c.numCones + c.numCircles)] ++
    (List.range c.numCones).map fun i =>
      powWord [(i + 1, true)] (c.coneData i).1 ++ powWord [(0, true)] (c.coneData i).2

/-- **The presentation of a code.** -/
def presentation : Presentation :=
  (c.genNum + c.slots.length,
    c.baseRelators ++ (List.range c.slots.length).flatMap c.mirrorRelators)

variable {c}

/-- The positions are those below the numbers of reflections. -/
theorem mem_slots {j i : ℕ} :
    (j, i) ∈ c.slots ↔ j < c.numCircles ∧ i < circleLen (c.circle j) := by
  simp [slots, List.mem_flatMap]

/-- A position is listed once. -/
theorem nodup_slots : c.slots.Nodup := by
  refine List.nodup_flatMap.2 ⟨fun j _ => List.nodup_range.map fun a b h => ?_,
    List.nodup_range.imp fun {_ _} hne => ?_⟩
  · simpa using h
  · intro p hp hp'
    simp only [List.mem_map] at hp hp'
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, h⟩ := hp'
    exact hne (congrArg Prod.fst h).symm

/-- A position in the list. -/
theorem slot_mem (p : Σ j, Fin (c.len j)) : ((p.1 : ℕ), (p.2 : ℕ)) ∈ c.slots :=
  mem_slots.2 ⟨p.1.isLt, p.2.isLt⟩

/-- A place in the list is a position. -/
theorem exists_slot {k : ℕ} (hk : k < c.slots.length) :
    ∃ p : Σ j, Fin (c.len j), c.slots.getD k (0, 0) = ((p.1 : ℕ), (p.2 : ℕ)) ∧
      c.mirrorLetter ((p.1 : ℕ), (p.2 : ℕ)) = c.genNum + k := by
  rw [List.getD_eq_getElem _ _ hk]
  obtain ⟨hj, hi⟩ := mem_slots.1 (List.getElem_mem hk)
  refine ⟨⟨⟨_, hj⟩, ⟨_, hi⟩⟩, rfl, ?_⟩
  simp [mirrorLetter, nodup_slots.idxOf_getElem]

/-- The letter of a generator of the group of a code. -/
def letter : Option (Gen c.1.1 c.1.2 (c.numCones + c.numCircles)) ⊕ (Σ j, Fin (c.len j)) → ℕ :=
  Sum.elim (letterIndex c.1.1 c.1.2 (c.numCones + c.numCircles))
    fun p => c.mirrorLetter ((p.1 : ℕ), (p.2 : ℕ))

/-- The letters of the base are below those of the reflections. -/
theorem letter_inl_lt (a : Option (Gen c.1.1 c.1.2 (c.numCones + c.numCircles))) :
    letter (Sum.inl a : _ ⊕ (Σ j, Fin (c.len j))) < c.genNum :=
  ClosedFibred.letterIndex_lt a

/-- Different generators have different letters. -/
theorem letter_injective : Function.Injective (letter (c := c)) := by
  rintro (a | p) (b | q) h
  · exact congrArg _ (ClosedFibred.letterIndex_injective h)
  · have := letter_inl_lt a
    simp only [letter, Sum.elim_inl, Sum.elim_inr, mirrorLetter] at h this
    omega
  · have := letter_inl_lt b
    simp only [letter, Sum.elim_inl, Sum.elim_inr, mirrorLetter] at h this
    omega
  · simp only [letter, Sum.elim_inr, mirrorLetter, Nat.add_left_cancel_iff] at h
    have h1 := (List.idxOf_inj (slot_mem p)).1 h
    obtain ⟨⟨j, hj⟩, i⟩ := p
    obtain ⟨⟨j', hj'⟩, i'⟩ := q
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
    obtain rfl : i = i' := Fin.ext h2
    rfl

/-- The letters are those of the generators. -/
theorem exists_letter_eq {k : ℕ} (hk : k < c.presentation.1) : ∃ a, letter (c := c) a = k := by
  rcases lt_or_ge k c.genNum with h | h
  · obtain ⟨a, ha⟩ := ClosedFibred.exists_letterIndex_eq h
    exact ⟨Sum.inl a, ha⟩
  · obtain ⟨p, -, hp⟩ := exists_slot (c := c) (k := k - c.genNum) (by
      simp only [presentation] at hk; omega)
    exact ⟨Sum.inr p, by show c.mirrorLetter _ = k; omega⟩

/-- A letter is one of the presentation. -/
theorem letter_lt (a : Option (Gen c.1.1 c.1.2 (c.numCones + c.numCircles)) ⊕
    (Σ j, Fin (c.len j))) : letter a < c.presentation.1 := by
  rcases a with a | p
  · exact (letter_inl_lt a).trans_le (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_left (List.idxOf_lt_length_iff.2 (slot_mem p)) _

/-- The letter of a circle. -/
theorem letterIndex_circle (j : Fin c.numCircles) :
    letterIndex c.1.1 c.1.2 (c.numCones + c.numCircles) (some (cone (Fin.natAdd c.numCones j))) =
      c.circleLetter j :=
  ClosedFibred.letterIndex_cone _

/-- **The relators of the base mean the relations of the bordered group.** -/
theorem baseRelators_iff {H : Type*} [_root_.Group H] (f : ℕ → H) :
    (∀ w ∈ c.baseRelators, eval f w = 1) ↔
      ∀ W ∈ borderedRels c.1.1 c.1.2 c.numCircles c.orders c.invariants,
        FreeGroup.lift (f ∘ letterIndex c.1.1 c.1.2 (c.numCones + c.numCircles)) W = 1 := by
  set R := c.numCones + c.numCircles with hR
  set L : Option (Gen c.1.1 c.1.2 R) → ℕ := letterIndex c.1.1 c.1.2 R
  have hsign : ∀ a : Gen c.1.1 c.1.2 R, (f 0) ^ (baseSign a : ℤ) =
      bif decide ((genIndex c.1.1 c.1.2 R a : ℕ) < R) || c.1.1 then f 0 else (f 0)⁻¹ := fun a => by
    rcases a with i | ⟨j, x⟩
    · simp [genIndex, baseSign]
    · have hlt : ¬ ((genIndex c.1.1 c.1.2 R (Sum.inr (j, x)) : ℕ) < R) := by simp [genIndex]
      rcases Bool.eq_false_or_eq_true c.1.1 with hε | hε <;> simp [hlt, baseSign, hε]
  have hconj : ∀ k, eval f (conjRelator c.1.1 R k) = 1 ↔ f (k + 1) * f 0 * (f (k + 1))⁻¹ =
      bif decide (k < R) || c.1.1 then f 0 else (f 0)⁻¹ := fun k => by
    simp only [conjRelator, Sol.eval_cons, Sol.eval_nil, mul_one, cond_true, cond_false,
      ← mul_assoc]
    cases h : decide (k < R) || c.1.1
    · simp [mul_eq_one_iff_eq_inv]
    · simp [mul_inv_eq_one]
  have hcones : eval f ((List.range R).map fun i => (i + 1, true)) =
      ((List.finRange R).map fun i => f (L (some (cone i)))).prod := by
    have : ∀ l : List ℕ, eval f (l.map fun i => (i + 1, true)) =
        (l.map fun i => f (i + 1)).prod := fun l => by
      induction l with
      | nil => simp
      | cons a l ih => simp [ih]
    rw [this, ← List.map_coe_finRange_eq_range, List.map_map]
    simp [L, ClosedFibred.letterIndex_cone, Function.comp_def]
  have hbase : eval f (((List.range R).map fun i => (i + 1, true)) ++
      surfaceLetters c.1.1 c.1.2 R) =
        FreeGroup.lift (f ∘ L) (liftWord (baseWord c.1.1 c.1.2 R)) := by
    rw [Sol.eval_append, hcones, ClosedFibred.eval_surfaceLetters, baseWord, map_mul, map_mul]
    have hlw : ∀ W, FreeGroup.lift (f ∘ L) (liftWord W) = FreeGroup.lift ((f ∘ L) ∘ some) W :=
      fun W => DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift (f ∘ L)).comp liftWord)
        (FreeGroup.lift ((f ∘ L) ∘ some)) fun a => by simp [liftWord]) W
    rw [hlw, hlw, map_list_prod, List.map_map]
    simp [Function.comp_def, L]
  simp only [baseRelators, List.forall_mem_append, List.forall_mem_map, List.mem_range,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    borderedRels, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Set.mem_insert_iff,
    forall_eq]
  rw [and_assoc]
  refine and_congr ⟨fun h a => ?_, fun h k hk => ?_⟩ (and_congr (by rw [hbase]) ?_)
  · have := (hconj _).1 (h (genIndex c.1.1 c.1.2 R a) (Fin.is_lt _))
    rw [← hsign] at this
    simp only [map_mul, map_inv, map_zpow, fibreGen, FreeGroup.lift_apply_of, Function.comp_apply,
      zpow_neg, mul_inv_eq_one]
    exact this
  · rw [hconj]
    have := h ((genIndex c.1.1 c.1.2 R).symm ⟨k, hk⟩)
    simp only [map_mul, map_inv, map_zpow, fibreGen, FreeGroup.lift_apply_of, Function.comp_apply,
      zpow_neg, mul_inv_eq_one] at this
    have e := hsign ((genIndex c.1.1 c.1.2 R).symm ⟨k, hk⟩)
    rw [Equiv.apply_symm_apply] at e
    rw [← e]
    simpa [L, letterIndex] using this
  · refine ⟨fun h i => ?_, fun h i hi => ?_⟩
    · have := h i i.isLt
      simpa [L, fibreGen, ClosedFibred.letterIndex_cone, orders, invariants,
        show letterIndex c.1.1 c.1.2 R none = 0 from rfl] using this
    · have := h ⟨i, hi⟩
      simpa [L, fibreGen, ClosedFibred.letterIndex_cone, orders, invariants,
        show letterIndex c.1.1 c.1.2 R none = 0 from rfl] using this

/-- The relators of a reflection mean its relations. -/
theorem mirrorRelators_iff {H : Type*} [_root_.Group H] (f : ℕ → H) {k : ℕ}
    {p : Σ j, Fin (c.len j)} (hp : c.slots.getD k (0, 0) = ((p.1 : ℕ), (p.2 : ℕ))) :
    (∀ w ∈ c.mirrorRelators k, eval f w = 1) ↔
      f (c.genNum + k) * f (c.genNum + k) = 1 ∧ Commute (f 0) (f (c.genNum + k)) ∧
        (c.full p.1 = true → Commute (f (c.circleLetter p.1)) (f (c.genNum + k))) := by
  have hcomm : ∀ a b, eval f (commWord a b) = 1 ↔ Commute (f a) (f b) := fun a b => by
    rw [← commutatorElement_eq_one_iff_commute, commutatorElement_def]
    simp [commWord, mul_assoc]
  cases hf : c.full p.1 <;> simp only [full] at hf <;>
    simp [mirrorRelators, -List.getD_eq_getElem?_getD, hp, hf, hcomm]

/-- **The presentation of a code presents its group**, with the fibre, the circles, the
reflections and the generators of the bordered group at their letters. -/
theorem exists_presentation_iso (c : VerticalCode) :
    ∃ e : c.Group ≃* listedGroup c.presentation,
      e (vIncl fibre) = listedVal c.presentation [(0, true)] ∧
      (∀ j : Fin c.numCircles, e (vIncl (periph j)) = listedVal c.presentation (c.circleWord j)) ∧
      (∀ p : Σ j, Fin (c.len j), e (vMirror p) =
        listedVal c.presentation [(c.mirrorLetter ((p.1 : ℕ), (p.2 : ℕ)), true)]) ∧
      ∀ a, e (vIncl (PresentedGroup.of a)) =
        listedVal c.presentation [(letter (Sum.inl a : _ ⊕ (Σ j, Fin (c.len j))), true)] := by
  set P := c.presentation with hP
  have hrel : ∀ w ∈ P.2, eval (gen P) w = 1 := fun w hw => Sol.eval_gen_relator hw
  simp only [hP, presentation, List.forall_mem_append, List.mem_flatMap, List.mem_range,
    forall_exists_index, and_imp] at hrel
  have hB := (baseRelators_iff _).1 hrel.1
  let f₀ : BorderedGroup c.1.1 c.1.2 c.numCircles c.orders c.invariants →* listedGroup P :=
    PresentedGroup.toGroup hB
  have hf₀ : ∀ a, f₀ (PresentedGroup.of a) =
      gen P (letterIndex c.1.1 c.1.2 (c.numCones + c.numCircles) a) :=
    fun a => PresentedGroup.toGroup.of _
  have hM : ∀ p : Σ j, Fin (c.len j),
      gen P (c.mirrorLetter ((p.1 : ℕ), (p.2 : ℕ))) *
          gen P (c.mirrorLetter ((p.1 : ℕ), (p.2 : ℕ))) =
          1 ∧ Commute (gen P 0) (gen P (c.mirrorLetter ((p.1 : ℕ), (p.2 : ℕ)))) ∧
        (c.full p.1 = true →
          Commute (gen P (c.circleLetter p.1))
            (gen P (c.mirrorLetter ((p.1 : ℕ), (p.2 : ℕ))))) := by
    intro p
    have hk := List.idxOf_lt_length_iff.2 (slot_mem p)
    exact (mirrorRelators_iff (gen P) (k := c.slots.idxOf ((p.1 : ℕ), (p.2 : ℕ))) (by
      rw [List.getD_eq_getElem _ _ hk, List.getElem_idxOf])).1
      fun w hw => hrel.2 w _ hk hw
  obtain ⟨φ, hφ1, hφ2⟩ : ∃ φ : c.Group →* listedGroup P,
      (∀ b, φ (vIncl b) = f₀ b) ∧ ∀ p, φ (vMirror p) =
        gen P (c.mirrorLetter ((p.1 : ℕ), (p.2 : ℕ))) := by
    refine ⟨MirrorGroup.lift f₀ (fun p => gen P (c.mirrorLetter ((p.1 : ℕ), (p.2 : ℕ))))
      (fun p => (hM p).1) (fun p b hb => ?_), fun b => MirrorGroup.lift_incl .., fun p =>
      MirrorGroup.lift_mirror ..⟩
    have hfib : f₀ fibre = gen P 0 := hf₀ none
    unfold reflectionSubgroup at hb
    split at hb
    · next hfull =>
      refine Subgroup.closure_induction (p := fun x _ => Commute (f₀ x) _) ?_ ?_ ?_ ?_ hb
      · rintro x (rfl | rfl)
        · rw [periph, hf₀, letterIndex_circle]
          exact (hM p).2.2 hfull
        · rw [hfib]
          exact (hM p).2.1
      · rw [map_one]; exact Commute.one_left _
      · intro x y _ _ hx hy
        rw [map_mul]; exact hx.mul_left hy
      · intro x _ hx
        rw [map_inv]; exact hx.inv_left
    · obtain ⟨m, rfl⟩ := hb
      show Commute (f₀ (fibre ^ m)) _
      rw [map_zpow, hfib]
      exact (hM p).2.1.zpow_left _
  let v : Option (Gen c.1.1 c.1.2 (c.numCones + c.numCircles)) ⊕ (Σ j, Fin (c.len j)) → c.Group :=
    Sum.elim (fun a => vIncl (PresentedGroup.of a)) vMirror
  set F : ℕ → c.Group := Function.extend (letter (c := c)) v 1 with hF
  have hFv : ∀ a, F (letter a) = v a := letter_injective.extend_apply _ _
  have hbig : ∀ k, P.1 ≤ k → F k = 1 := fun k hk => by
    have hn : ¬ ∃ a, letter (c := c) a = k := fun ⟨a, ha⟩ => by
      have h1 := letter_lt a
      rw [ha, ← hP] at h1
      omega
    rw [hF, Function.extend_apply' _ _ _ hn, Pi.one_apply]
  have hFrel : ∀ w ∈ P.2, eval F w = 1 := by
    simp only [hP, presentation, List.forall_mem_append, List.mem_flatMap, List.mem_range,
      forall_exists_index, and_imp]
    refine ⟨(baseRelators_iff F).2 fun W hW => ?_, fun w k hk hw => ?_⟩
    · have hl : FreeGroup.lift (F ∘ letterIndex c.1.1 c.1.2 (c.numCones + c.numCircles)) W =
          vIncl (PresentedGroup.mk (borderedRels c.1.1 c.1.2 c.numCircles c.orders c.invariants)
            W) :=
        DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift _)
          ((vIncl : _ →* c.Group).comp (PresentedGroup.mk _)) fun a => by
            rw [FreeGroup.lift_apply_of, Function.comp_apply,
              show letterIndex c.1.1 c.1.2 (c.numCones + c.numCircles) a =
                letter (c := c) (Sum.inl a) from rfl, hFv]
            rfl) W
      rw [hl, PresentedGroup.one_of_mem hW, map_one]
    · obtain ⟨p, hp, hpk⟩ := exists_slot hk
      refine (mirrorRelators_iff F hp).2 ?_ w hw
      have h0 : F 0 = vIncl fibre := hFv (Sum.inl none)
      have hmir : F (c.genNum + k) = vMirror p := by rw [← hpk]; exact hFv (Sum.inr p)
      have hcir : F (c.circleLetter p.1) = vIncl (periph p.1) := by
        rw [← letterIndex_circle]
        exact hFv (Sum.inl (some (cone (Fin.natAdd c.numCones p.1))))
      rw [h0, hmir, hcir]
      refine ⟨MirrorGroup.mirror_mul_self _ _,
        MirrorGroup.commute_mirror _ (fibre_mem_reflectionSubgroup _), fun hfull => ?_⟩
      refine MirrorGroup.commute_mirror _ ?_
      rw [reflectionSubgroup, if_pos hfull]
      exact periph_mem_peripheralSubgroup _
  obtain ⟨ψ, hψ⟩ := Sol.exists_hom_of_eval F hbig hFrel
  have h₁ : ψ.comp φ = MonoidHom.id _ := MirrorGroup.hom_ext
    (PresentedGroup.ext fun a => by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [hφ1, hf₀, hψ]
      exact hFv (Sum.inl a))
    fun p => by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, hφ2, hψ]
      exact hFv (Sum.inr p)
  have h₂ : φ.comp ψ = MonoidHom.id _ := Sol.hom_ext_gen fun k hk => by
    obtain ⟨a, ha⟩ := exists_letter_eq hk
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, hψ, ← ha, hFv]
    rcases a with a | p
    · exact (hφ1 _).trans (hf₀ a)
    · exact hφ2 p
  exact ⟨φ.toMulEquiv ψ h₁ h₂, (hφ1 _).trans (hf₀ none),
    fun j => (hφ1 _).trans ((hf₀ _).trans (congrArg (gen P) (letterIndex_circle j))), hφ2,
    fun a => (hφ1 _).trans (hf₀ a)⟩

/-- The word of a reflection of a chain means that reflection. -/
theorem reflWord_spec {e : c.Group ≃* listedGroup c.presentation}
    (hcirc : ∀ j : Fin c.numCircles,
      e (vIncl (periph j)) = listedVal c.presentation (c.circleWord j))
    (hmir : ∀ p : Σ j, Fin (c.len j), e (vMirror p) =
      listedVal c.presentation [(c.mirrorLetter ((p.1 : ℕ), (p.2 : ℕ)), true)])
    {j : Fin c.numCircles} {i : ℕ} (h : 0 < c.len j) (hi : i < 2 * c.len j) :
    e (chainRefl h i) = listedVal c.presentation (c.reflWord j i) := by
  have hlen : circleLen (c.circle j) = c.len j := rfl
  rcases lt_or_ge i (c.len j) with hlt | hge
  · rw [show (i : ℤ) = (((⟨i, hlt⟩ : Fin (c.len j)) : ℕ) : ℤ) from rfl, chainRefl_natCast, hmir]
    simp [reflWord, hlen, hlt]
  · have hl : i - c.len j < c.len j := by omega
    rw [show (i : ℤ) = (((⟨i - c.len j, hl⟩ : Fin (c.len j)) : ℕ) : ℤ) + 1 * c.len j by
      simp only [Nat.cast_sub hge]; ring, chainRefl_add_length, chainRefl_natCast, zpow_one,
      map_mul, map_mul, map_inv, hcirc, hmir]
    simp only [reflWord, hlen, Nat.not_lt.2 hge, decide_false, cond_false, listedVal_append]
    rw [listedVal_neg]
    rfl

section Computability

open Primrec

/-- The positions are primitive recursive. -/
theorem primrec_slots : Primrec slots :=
  list_flatMap (list_range.comp (list_length.comp (snd.comp snd)))
    (list_map (list_range.comp (primrec_circleLen.comp (primrec_circle.comp fst snd)))
      (Primrec.pair (snd.comp fst) snd).to₂).to₂

/-- The number of generators of fibre and base is primitive recursive. -/
theorem primrec_genNum : Primrec genNum :=
  succ.comp (nat_add.comp
    (nat_add.comp (list_length.comp (fst.comp snd)) (list_length.comp (snd.comp snd)))
    (nat_mul.comp (snd.comp fst)
      (Primrec.cond (fst.comp fst) (Primrec.const 2) (Primrec.const 1))))

/-- The letter of a circle is primitive recursive. -/
theorem primrec_circleLetter : Primrec₂ circleLetter :=
  succ.comp (nat_add.comp (list_length.comp (fst.comp (snd.comp fst))) snd)

/-- The word of a circle is primitive recursive. -/
theorem primrec_circleWord : Primrec₂ circleWord :=
  list_cons.comp (Primrec.pair primrec_circleLetter (Primrec.const true)) (Primrec.const [])

/-- The letter of a reflection is primitive recursive. -/
theorem primrec_mirrorLetter : Primrec₂ mirrorLetter :=
  nat_add.comp (primrec_genNum.comp fst)
    ((list_idxOf.comp snd (primrec_slots.comp fst)).of_eq fun p => by
      induction p.1.slots <;> simp [List.idxOf_cons, Bool.cond_eq_ite, *])

/-- The word of a reflection is primitive recursive. -/
theorem primrec_reflWord : Primrec fun p : VerticalCode × ℕ × ℕ => p.1.reflWord p.2.1 p.2.2 := by
  have hlen : Primrec fun p : VerticalCode × ℕ × ℕ => circleLen (p.1.circle p.2.1) :=
    primrec_circleLen.comp (primrec_circle.comp fst (fst.comp snd))
  exact Primrec.cond (Primrec.nat_lt.comp (snd.comp snd) hlen).decide
    (list_cons.comp ((primrec_mirrorLetter.comp fst snd).pair (Primrec.const true))
      (Primrec.const []))
    (list_append.comp (list_append.comp (primrec_circleWord.comp fst (fst.comp snd))
      (list_cons.comp ((primrec_mirrorLetter.comp fst
        ((fst.comp snd).pair (nat_sub.comp (snd.comp snd) hlen))).pair (Primrec.const true))
        (Primrec.const [])))
      (list_cons.comp ((primrec_circleLetter.comp fst (fst.comp snd)).pair (Primrec.const false))
        (Primrec.const [])))

/-- The relators of the base are primitive recursive. -/
theorem primrec_baseRelators : Primrec baseRelators := by
  have hε : Primrec fun c : VerticalCode => c.1.1 := fst.comp fst
  have hR : Primrec fun c : VerticalCode => c.numCones + c.numCircles :=
    nat_add.comp (list_length.comp (fst.comp snd)) (list_length.comp (snd.comp snd))
  have hG : Primrec fun c : VerticalCode =>
      genCount c.1.1 c.1.2 (c.numCones + c.numCircles) :=
    nat_add.comp hR (nat_mul.comp (snd.comp fst)
      (Primrec.cond hε (Primrec.const 2) (Primrec.const 1)))
  have hconj : Primrec₂ fun (c : VerticalCode) k =>
      conjRelator c.1.1 (c.numCones + c.numCircles) k :=
    list_cons.comp ((succ.comp snd).pair (Primrec.const true))
      (list_cons.comp (Primrec.const (0, true))
        (list_cons.comp ((succ.comp snd).pair (Primrec.const false))
          (list_cons.comp ((Primrec.const 0).pair (Primrec.not.comp (Primrec.or.comp
            (Primrec.nat_lt.comp snd (hR.comp fst)).decide (hε.comp fst))))
            (Primrec.const []))))
  have hu : Primrec₂ fun (c : VerticalCode) j => c.numCones + c.numCircles + 2 * j :=
    nat_add.comp (hR.comp fst) (nat_mul.comp (Primrec.const 2) snd)
  have hsurf : Primrec fun c : VerticalCode =>
      surfaceLetters c.1.1 c.1.2 (c.numCones + c.numCircles) := by
    have l1 := fun b : Bool => ((succ.comp hu).pair (Primrec.const b))
    have l2 := fun b : Bool => ((succ.comp (succ.comp hu)).pair (Primrec.const b))
    have l := (succ.comp (nat_add.comp (hR.comp fst) snd :
      Primrec₂ fun (c : VerticalCode) j => c.numCones + c.numCircles + j)).pair (Primrec.const true)
    exact list_flatMap (list_range.comp (snd.comp fst)) (Primrec.cond (hε.comp fst)
      (list_cons.comp (l1 true) (list_cons.comp (l2 true) (list_cons.comp (l1 false)
        (list_cons.comp (l2 false) (Primrec.const [])))))
      (list_cons.comp l (list_cons.comp l (Primrec.const [])))).to₂
  have hpow : Primrec₂ fun (w : GenWord) (z : ℤ) => powWord w z := by
    have hz : Primrec fun p : GenWord × ℤ => decide (0 ≤ p.2) :=
      ((Primrec.eq.comp (int_toNat.comp (int_neg.comp snd)) (Primrec.const 0)).decide).of_eq
        fun p => decide_eq_decide.2 (by omega)
    exact list_flatMap (list_range.comp (primrec_int_natAbs.comp snd))
      (Primrec.cond (hz.comp fst) (fst.comp fst) (primrec_invRev.comp (fst.comp fst))).to₂
  have hcone : Primrec₂ fun (c : VerticalCode) i =>
      powWord [(i + 1, true)] (c.coneData i).1 ++ powWord [(0, true)] (c.coneData i).2 :=
    list_append.comp
      (hpow.comp (list_cons.comp ((succ.comp snd).pair (Primrec.const true)) (Primrec.const []))
        (primrec_natCast.comp (fst.comp primrec_coneData)))
      (hpow.comp (Primrec.const _) (snd.comp primrec_coneData))
  exact list_append.comp (list_append.comp (list_map (list_range.comp hG) hconj)
    (list_cons.comp (list_append.comp
      (list_map (list_range.comp hR) ((succ.comp snd).pair (Primrec.const true)).to₂) hsurf)
      (Primrec.const [])))
    (list_map (list_range.comp (list_length.comp (fst.comp snd))) hcone)

/-- **The presentation is primitive recursive.** -/
theorem primrec_presentation : Primrec presentation := by
  have hcomm : Primrec₂ commWord :=
    list_cons.comp (fst.pair (Primrec.const true))
      (list_cons.comp (snd.pair (Primrec.const true))
        (list_cons.comp (fst.pair (Primrec.const false))
          (list_cons.comp (snd.pair (Primrec.const false)) (Primrec.const []))))
  have hM : Primrec₂ fun (c : VerticalCode) k => c.genNum + k :=
    nat_add.comp (primrec_genNum.comp fst) snd
  have hj : Primrec₂ fun (c : VerticalCode) k => (c.slots.getD k (0, 0)).1 :=
    fst.comp ((list_getD (0, 0)).comp (primrec_slots.comp fst) snd)
  have hmir : Primrec₂ mirrorRelators :=
    list_append.comp
      (list_cons.comp (list_cons.comp (Primrec.pair hM (Primrec.const true))
        (list_cons.comp (Primrec.pair hM (Primrec.const true)) (Primrec.const [])))
        (list_cons.comp (hcomm.comp (Primrec.const 0) hM) (Primrec.const [])))
      (Primrec.cond (option_isSome.comp (primrec_circleMirror.comp (primrec_circle.comp fst hj)))
        (list_cons.comp (hcomm.comp (primrec_circleLetter.comp fst hj) hM) (Primrec.const []))
        (Primrec.const []))
  exact (nat_add.comp primrec_genNum (list_length.comp primrec_slots)).pair
    (list_append.comp primrec_baseRelators
      (list_flatMap (list_range.comp (list_length.comp primrec_slots)) hmir))

end Computability

end LowDimensionalTopology.Fibred.VerticalCode
