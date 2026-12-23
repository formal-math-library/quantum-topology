/-
The Euler characteristic of a complex with disc links is half that of its boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BoundarySurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Carrier
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Potential
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks

/-!
# The Euler characteristic of a patterned complex

In a complex of balls with disc links the vertices less the edges plus the regions less the cells
are at most half the Euler characteristic of the boundary, caps included: an edge has two ends, a
glued region is two regions of cells, and a region without gluing is a face of the boundary.

## Main definitions

* `PatternedComplex.HasSphereCaps`: the caps make spheres.

## Main results

* `PatternedComplex.card_endSetoid`, `PatternedComplex.two_mul_card_corner`,
  `PatternedComplex.two_mul_card_regions`: the counts.
* `PatternedComplex.HasDiscLinks.two_mul_eulerChar_le`: the inequality.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

/-- Weights that sum to two on every fibre of a surjection count its values twice. -/
theorem sum_eq_two_mul_card {α β : Type*} [Fintype α] [Finite β] [DecidableEq β] {π : α → β}
    (hπ : Function.Surjective π) (wt : α → ℕ)
    (h : ∀ a, (∑ b with π b = π a, wt b) = 2) : ∑ a, wt a = 2 * Nat.card β := by
  have := Fintype.ofFinite β
  rw [← Finset.sum_fiberwise Finset.univ π wt, Nat.card_eq_fintype_card,
    Finset.sum_congr rfl (g := fun _ => 2) fun b _ => ?_]
  · simp [mul_comm]
  · obtain ⟨a, rfl⟩ := hπ b
    exact h a

variable {C : PatternedComplex}

variable (C) in
/-- The components of caps in the boundary are spheres, the links of inner vertices. -/
def HasSphereCaps : Prop :=
  ∀ φ : C.BoundaryFlag, C.kind φ.1.1 = .cap → C.IsSphereAt φ

/-- The darts of an edge of a cell. -/
theorem circleSetoid_flip_iff {d e : Fin C.size} :
    circleSetoid C.flip C.flip d e ↔ e = d ∨ e = C.flip d := by
  constructor
  · intro h
    induction h with
    | rel a b hab => rcases hab with rfl | rfl <;> exact Or.inr rfl
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (C.flip_flip a).symm
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | rfl <;> rcases ih' with rfl | rfl <;> simp [C.flip_flip]
  · rintro (rfl | rfl)
    · exact Setoid.refl' _ _
    · exact circleSetoid_left _ _ _

open scoped Classical in
/-- **An edge has two ends.** -/
theorem card_endSetoid :
    Nat.card (Quotient C.endSetoid) = 2 * Nat.card (Quotient (circleSetoid C.flip C.glue)) := by
  obtain ⟨ε, hεf, hεg⟩ := exists_alternating C.flip_flip C.flip_ne C.glue_glue
  have hle : C.endSetoid ≤ circleSetoid C.flip C.glue := by
    intro a b h
    induction h with
    | rel x y hxy =>
      obtain ⟨-, rfl⟩ := hxy
      exact Setoid.trans' _ (circleSetoid_right _ _ x) (circleSetoid_left _ _ _)
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  have hε : C.endSetoid ≤ Setoid.ker ε := by
    intro a b h
    induction h with
    | rel x y hxy =>
      obtain ⟨hx, rfl⟩ := hxy
      show ε x = ε (C.flip (C.glue x))
      rw [hεf, hεg x ((C.glue_ne_iff x).2 hx), Bool.not_not]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  -- the two ends of an edge are those of a dart and of its flip
  have hflip : ∀ a b, C.endSetoid a b → C.endSetoid (C.flip a) (C.flip b) := by
    intro a b h
    induction h with
    | rel x y hxy =>
      obtain ⟨hx, rfl⟩ := hxy
      rw [C.flip_flip]
      refine Setoid.symm' _ (Relation.EqvGen.rel _ _ ⟨(C.kind_glue x).trans hx, ?_⟩)
      rw [C.glue_glue]
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  have hends : ∀ {a b}, circleSetoid C.flip C.glue a b →
      C.endSetoid a b ∨ C.endSetoid (C.flip a) b := by
    intro a b h
    induction h with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact Or.inr (Setoid.refl' _ _)
      · by_cases hx : C.kind x = .glued
        · refine Or.inr ?_
          have e : C.endSetoid (C.flip x) (C.flip (C.flip (C.glue x))) :=
            hflip _ _ (Relation.EqvGen.rel _ _ ⟨hx, rfl⟩)
          rwa [C.flip_flip] at e
        · rw [C.glue_eq_self hx]
          exact Or.inl (Setoid.refl' _ _)
    | refl => exact Or.inl (Setoid.refl' _ _)
    | symm x y _ ih =>
      rcases ih with h | h
      · exact Or.inl (Setoid.symm' _ h)
      · have := hflip _ _ (Setoid.symm' _ h)
        rw [C.flip_flip] at this
        exact Or.inr this
    | trans x y z _ _ ih ih' =>
      rcases ih with h | h <;> rcases ih' with h' | h'
      · exact Or.inl (Setoid.trans' _ h h')
      · exact Or.inr (Setoid.trans' _ (hflip _ _ h) h')
      · exact Or.inr (Setoid.trans' _ h h')
      · have := hflip _ _ h
        rw [C.flip_flip] at this
        exact Or.inl (Setoid.trans' _ this h')
  have := Fintype.ofFinite (Quotient C.endSetoid)
  refine Eq.trans ?_ (sum_eq_two_mul_card
    (π := Quotient.map' (s₁ := C.endSetoid) (s₂ := circleSetoid C.flip C.glue) id
      fun a b h => hle h)
    ?_ (fun _ => 1) ?_)
  · simp [Nat.card_eq_fintype_card]
  · intro q
    induction q using Quotient.inductionOn with
    | _ d => exact ⟨⟦d⟧, rfl⟩
  · intro q
    induction q using Quotient.inductionOn with
    | _ d =>
      have hne : (⟦d⟧ : Quotient C.endSetoid) ≠ ⟦C.flip d⟧ := fun e => by
        have := hε (Quotient.exact e)
        simp [Setoid.ker_def, hεf] at this
      rw [show (Finset.univ.filter fun b => Quotient.map' id (fun a b h => hle h) b =
        Quotient.map' id (fun a b h => hle h) (⟦d⟧ : Quotient C.endSetoid)) =
          {⟦d⟧, ⟦C.flip d⟧} from ?_, Finset.sum_pair hne]
      ext b
      induction b using Quotient.inductionOn with
      | _ e =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          rcases hends (Quotient.exact h) with h | h
          · exact Or.inl (Quotient.sound h)
          · have := hflip _ _ h
            rw [C.flip_flip] at this
            exact Or.inr (Quotient.sound this)
        · rintro (h | h)
          · rw [h]
          · rw [h]
            exact (Quotient.sound (circleSetoid_left C.flip C.glue d)).symm

open scoped Classical in
/-- A corner of a glued region has two darts, another one. -/
theorem two_mul_card_corner :
    ∑ d, (if C.kind d = .glued then 1 else 2) = 2 * Nat.card (Quotient C.cornerSetoid) := by
  refine sum_eq_two_mul_card (Quotient.mk_surjective (s := C.cornerSetoid)) _ fun d => ?_
  by_cases hd : C.kind d = .glued
  · rw [show (Finset.univ.filter fun e => (⟦e⟧ : Quotient C.cornerSetoid) = ⟦d⟧) =
      {d, C.next (C.glue d)} from ?_, Finset.sum_pair (next_glue_ne hd).symm, if_pos hd,
      if_pos (kind_next_glue hd)]
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun h => (cornerSetoid_iff.1 (Setoid.symm' _ (Quotient.exact h))).imp id And.right,
      fun h => Quotient.sound (Setoid.symm' _ (cornerSetoid_iff.2 (h.imp id fun e => ⟨hd, e⟩)))⟩
  · rw [show (Finset.univ.filter fun e => (⟦e⟧ : Quotient C.cornerSetoid) = ⟦d⟧) = {d} from ?_,
      Finset.sum_singleton, if_neg hd]
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => (cornerSetoid_iff.1 (Setoid.symm' _ (Quotient.exact h))).resolve_right
      fun h' => hd h'.1, fun h => by rw [h]⟩

/-- The glued darts of a region are of the region glued to it. -/
theorem sameRegion_or_of_circleSetoid {d e : Fin C.size} (h : circleSetoid C.next C.glue d e) :
    C.SameRegion d e ∨ C.SameRegion (C.glue d) e := by
  have hswap : ∀ {a b}, C.SameRegion (C.glue a) b → C.SameRegion a (C.glue b) := fun {a b} h => by
    by_cases ha : C.kind a = .glued
    · have := sameRegion_glue ((C.kind_glue a).trans ha) h
      rwa [C.glue_glue] at this
    · rw [C.glue_eq_self ha] at h
      rwa [C.glue_eq_self (by rwa [C.kind_eq_of_sameRegion h])]
  have hmap : ∀ {a b}, C.SameRegion a b → C.SameRegion (C.glue a) (C.glue b) := fun {a b} h => by
    by_cases ha : C.kind a = .glued
    · exact sameRegion_glue ha h
    · rwa [C.glue_eq_self ha, C.glue_eq_self (by rwa [C.kind_eq_of_sameRegion h])]
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact Or.inl ((Perm.SameCycle.refl C.next x).apply_right)
    · exact Or.inr (Perm.SameCycle.refl _ _)
  | refl => exact Or.inl (Perm.SameCycle.refl _ _)
  | symm _ _ _ ih => exact ih.imp Perm.SameCycle.symm fun h => (hswap h).symm
  | trans _ _ _ _ _ ih ih' =>
    rcases ih with h | h <;> rcases ih' with h' | h'
    · exact Or.inl (h.trans h')
    · exact Or.inr ((hmap h).trans h')
    · exact Or.inr (h.trans h')
    · exact Or.inl ((hswap h).trans h')

open scoped Classical in
/-- A glued region is two regions of cells, another one. -/
theorem two_mul_card_regions [Fintype (Quotient (Perm.SameCycle.setoid C.next))] :
    ∑ q : Quotient (Perm.SameCycle.setoid C.next), (if C.kind q.out = .glued then 1 else 2) =
      2 * Nat.card (Quotient (circleSetoid C.next C.glue)) := by
  refine sum_eq_two_mul_card
    (π := Quotient.map' (s₁ := Perm.SameCycle.setoid C.next) (s₂ := circleSetoid C.next C.glue) id
      fun a b h => ?_) ?_ _ ?_
  · obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq h
    clear h
    induction n with
    | zero => exact Setoid.refl' _ _
    | succ n ih => exact Setoid.trans' _ ih (by
        rw [pow_succ', Perm.mul_apply]; exact circleSetoid_left _ _ _)
  · intro q
    induction q using Quotient.inductionOn with
    | _ d => exact ⟨⟦d⟧, rfl⟩
  intro q
  induction q using Quotient.inductionOn with
  | _ d =>
    have hkind : ∀ e, C.kind (⟦e⟧ : Quotient (Perm.SameCycle.setoid C.next)).out = C.kind e :=
      fun e => (C.kind_eq_of_sameRegion
        (Quotient.mk_out (s := Perm.SameCycle.setoid C.next) e)).symm
    by_cases hd : C.kind d = .glued
    · have hne : (⟦d⟧ : Quotient (Perm.SameCycle.setoid C.next)) ≠ ⟦C.glue d⟧ := fun e =>
        C.glue_not_sameCycle d hd (Quotient.exact e)
      rw [show (Finset.univ.filter fun b => Quotient.map' id _ b = Quotient.map' id _
          (⟦d⟧ : Quotient (Perm.SameCycle.setoid C.next))) = {⟦d⟧, ⟦C.glue d⟧} from ?_,
        Finset.sum_pair hne, hkind, hkind, C.kind_glue, if_pos hd]
      ext b
      induction b using Quotient.inductionOn with
      | _ e =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          rcases sameRegion_or_of_circleSetoid (Quotient.exact h.symm) with h | h
          · exact Or.inl (Quotient.sound h).symm
          · exact Or.inr (Quotient.sound h).symm
        · rintro (h | h)
          · rw [h]
          · rw [h]
            exact (Quotient.sound (circleSetoid_right C.next C.glue d)).symm
    · rw [show (Finset.univ.filter fun b => Quotient.map' id _ b = Quotient.map' id _
          (⟦d⟧ : Quotient (Perm.SameCycle.setoid C.next))) = {⟦d⟧} from ?_,
        Finset.sum_singleton, hkind, if_neg hd]
      ext b
      induction b using Quotient.inductionOn with
      | _ e =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun h => (Quotient.sound ?_).symm, fun h => by rw [h]⟩
        rcases sameRegion_or_of_circleSetoid (Quotient.exact h.symm) with h | h
        · exact h
        · have h' : C.SameRegion (C.glue d) e := h
          rwa [C.glue_eq_self hd] at h'

open scoped Classical in
/-- The faces of the boundary are the regions without gluing. -/
theorem numCircles_end_corner :
    numCircles C.endPerm C.cornerPerm =
      Nat.card {q : Quotient (Perm.SameCycle.setoid C.next) // C.kind q.out ≠ .glued} := by
  have hkind : ∀ e, C.kind (⟦e⟧ : Quotient (Perm.SameCycle.setoid C.next)).out = C.kind e :=
    fun e => (C.kind_eq_of_sameRegion
      (Quotient.mk_out (s := Perm.SameCycle.setoid C.next) e)).symm
  have hle : circleSetoid C.endPerm C.cornerPerm ≤
      (Perm.SameCycle.setoid C.next).comap fun φ : C.BoundaryFlag => φ.1.1 := by
    refine circleSetoid_le (fun φ => ?_) fun φ => ?_
    · exact Perm.SameCycle.refl _ _
    · obtain ⟨⟨d, hd⟩, _ | _⟩ := φ
      · refine ⟨-1, ?_⟩
        rw [zpow_neg_one]
        rfl
      · exact ⟨1, by rw [zpow_one]; rfl⟩
  have hjoin : ∀ n (φ : C.BoundaryFlag) (ψ : C.BoundaryFlag), (C.next ^ n) φ.1.1 = ψ.1.1 →
      circleSetoid C.endPerm C.cornerPerm φ ψ := by
    intro n
    induction n with
    | zero =>
      rintro ⟨⟨d, hd⟩, b⟩ ⟨⟨e, he⟩, b'⟩ h
      obtain rfl : d = e := by simpa using h
      cases b <;> cases b' <;>
        first
          | exact Setoid.refl' _ _
          | exact circleSetoid_left C.endPerm C.cornerPerm _
    | succ n ih =>
      rintro ⟨⟨d, hd⟩, b⟩ ψ h
      rw [pow_succ, Perm.mul_apply] at h
      refine Setoid.trans' _ ?_ (ih (⟨C.next d, (kind_next_ne_iff d).2 hd⟩, false) ψ h)
      have hturn : circleSetoid C.endPerm C.cornerPerm ((⟨d, hd⟩, true) : C.BoundaryFlag)
          (⟨C.next d, (kind_next_ne_iff d).2 hd⟩, false) := by
        have := circleSetoid_right C.endPerm C.cornerPerm ((⟨d, hd⟩, true) : C.BoundaryFlag)
        rwa [cornerPerm_head] at this
      cases b
      · exact Setoid.trans' _ (circleSetoid_left C.endPerm C.cornerPerm _) hturn
      · exact hturn
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun φ : C.BoundaryFlag =>
      (⟨⟦φ.1.1⟧, by rw [hkind]; exact φ.1.2⟩ :
        {q : Quotient (Perm.SameCycle.setoid C.next) // C.kind q.out ≠ .glued}))
      fun φ ψ h => Subtype.ext (Quotient.sound (hle h))) ⟨?_, ?_⟩)
  · intro p q
    induction p using Quotient.inductionOn with | _ φ => ?_
    induction q using Quotient.inductionOn with | _ ψ => ?_
    intro h
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq (Quotient.exact (congrArg Subtype.val h))
    exact Quotient.sound (hjoin n φ ψ hn)
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | _ d => exact ⟨⟦(⟨d, hkind d ▸ hq⟩, false)⟧, rfl⟩

/-- **The Euler characteristic of the complex is at most half that of the boundary.** -/
theorem HasDiscLinks.two_mul_eulerChar_le (hL : C.HasDiscLinks) (hC : C.IsSpherical) :
    2 * ((Nat.card (Quotient C.vertexSetoid) : ℤ) -
      Nat.card (Quotient (circleSetoid C.flip C.glue)) +
      Nat.card (Quotient (circleSetoid C.next C.glue)) - numCircles C.rot C.flip) ≤
    eulerChar C.endPerm C.cornerPerm C.matePerm := by
  classical
  have := Fintype.ofFinite (Quotient (Perm.SameCycle.setoid C.next))
  have h₁ := C.card_endSetoid
  have h₂ := hL.card_eq
  have h₃ := C.two_mul_card_corner
  have h₄ : ∑ _d : Fin C.size, 1 = 2 * numCircles C.flip C.flip :=
    sum_eq_two_mul_card (Quotient.mk_surjective (s := circleSetoid C.flip C.flip)) _ fun d => by
      rw [show (Finset.univ.filter fun e => (⟦e⟧ : Quotient (circleSetoid C.flip C.flip)) = ⟦d⟧) =
        {d, C.flip d} from ?_, Finset.sum_pair (C.flip_ne d).symm]
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun h => circleSetoid_flip_iff.1 (Setoid.symm' _ (Quotient.exact h)),
        fun h => Quotient.sound (Setoid.symm' _ (circleSetoid_flip_iff.2 h))⟩
  have h₅ := C.two_mul_card_regions
  have h₆ := C.numCircles_end_corner
  have h₇ := C.isFlagSurface_boundary.card_eq_four_mul
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h₇
  have h₈ : Nat.card (Quotient C.vertexSetoid) ≤ numCircles C.cornerPerm C.matePerm := by
    refine Nat.card_le_card_of_surjective
      (Quotient.lift (fun φ => (⟦C.tailDart φ⟧ : Quotient C.vertexSetoid))
        fun φ ψ h => Quotient.sound (vertexSetoid_tailDart h)) fun q => ?_
    induction q using Quotient.inductionOn with
    | _ d =>
      obtain ⟨e, he, hk⟩ := hL.exists_free d
      exact ⟨⟦(⟨e, hk⟩, false)⟧, (Quotient.sound he).symm⟩
  have h₉ : ∑ d : Fin C.size, (if C.kind d = .glued then 1 else 2) =
      C.size + Nat.card {d : Fin C.size // C.kind d ≠ .glued} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    refine Eq.trans ?_ (congrArg (· + _) (show ∑ _d : Fin C.size, 1 = C.size by simp))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by by_cases h : C.kind d = .glued <;> simp [h]
  have h₁₀ : ∑ q : Quotient (Perm.SameCycle.setoid C.next),
      (if C.kind q.out = .glued then 1 else 2) =
      Nat.card (Quotient (Perm.SameCycle.setoid C.next)) +
        Nat.card {q : Quotient (Perm.SameCycle.setoid C.next) // C.kind q.out ≠ .glued} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_filter, ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by by_cases h : C.kind q.out = .glued <;> simp [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h₄
  unfold IsSpherical at hC
  unfold eulerChar
  omega

end NormalSurfaces.Knottedness.PatternedComplex
