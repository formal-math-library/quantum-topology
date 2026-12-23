/-
The faces of a cap off its chain are discs.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CapEuler
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CapEnds
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Groups

/-!
# The Euler characteristic of a chain

A surface whose components all have boundary and are no more than its Euler characteristic
consists of discs. The faces of the lakes on an outer chain have Euler characteristic at most one,
and at most none when the chain closes, as its ends then lie on different circles.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

section Discs

variable {Φ : Type*} [Finite Φ] {r₀ r₁ r₂ : Perm Φ}

/-- When the components all have boundary and are no more than the Euler characteristic, each is
a disc. -/
theorem IsBorderedSurface.eulerChar_component_eq_one (h : IsBorderedSurface r₀ r₁ r₂)
    (hb : ∀ x, ∃ y, r₂ y = y ∧ flagSetoid r₀ r₁ r₂ x y)
    (hχ : (Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) : ℤ) ≤ eulerChar r₀ r₁ r₂) (x : Φ) :
    eulerChar (FlagMove.componentPerm₀ r₀ r₁ r₂ x) (FlagMove.componentPerm₁ r₀ r₁ r₂ x)
      (FlagMove.componentPerm₂ r₀ r₁ r₂ x) = 1 := by
  have hk₀ := FlagMove.apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ r₂) x
  have hk₁ := FlagMove.apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ r₂) x
  have hk₂ := FlagMove.apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ r₂) x
  have hadd := FlagMove.eulerChar_eq_add hk₀ hk₁ hk₂
  have hcompl := fun {a : Perm Φ} (ha : ∀ z, a z ∈ FlagMove.Component r₀ r₁ r₂ x ↔
    z ∈ FlagMove.Component r₀ r₁ r₂ x) => FlagMove.apply_mem_compl_iff ha
  have hrest := (h.subtypePerm (hcompl hk₀) (hcompl hk₁) (hcompl hk₂)).eulerChar_le_card
    fun z => by
      obtain ⟨y, hy, hzy⟩ := hb z.1
      refine ⟨⟨y, fun hy' => z.2 (Setoid.trans' _ hy' (Setoid.symm' _ hzy))⟩, Subtype.ext hy, ?_⟩
      rw [FlagMove.flagSetoid_subtypePerm]
      exact hzy
  obtain ⟨y, hy, hxy⟩ := hb x
  have hle := (h.subtypePerm hk₀ hk₁ hk₂).eulerChar_le_one
    (FlagMove.isConnected_component r₀ r₁ r₂ x) (φ₀ := ⟨y, hxy⟩) (Subtype.ext hy)
  have hcard := NormalSurfaces.card_quotient_eq_add_of_isSaturated (flagSetoid r₀ r₁ r₂)
    (K := FlagMove.Component r₀ r₁ r₂ x) fun a b e ha => Setoid.trans' _ ha e
  have hone : 1 ≤ Nat.card (Quotient ((flagSetoid r₀ r₁ r₂).comap
      (Subtype.val : FlagMove.Component r₀ r₁ r₂ x → Φ))) :=
    Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ ⟨x, Setoid.refl' (flagSetoid r₀ r₁ r₂) x⟩⟩, inferInstance⟩
  rw [FlagMove.flagSetoid_subtypePerm] at hrest
  unfold FlagMove.componentPerm₀ FlagMove.componentPerm₁ FlagMove.componentPerm₂
  omega

/-- **Discs are simply connected**, also many at once. -/
theorem IsBorderedSurface.exists_potential_of_card_le (h : IsBorderedSurface r₀ r₁ r₂)
    (hb : ∀ x, ∃ y, r₂ y = y ∧ flagSetoid r₀ r₁ r₂ x y)
    (hχ : (Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) : ℤ) ≤ eulerChar r₀ r₁ r₂)
    {G : Type*} [Group G] {ψ : Φ → G} (hψ : ∀ p, ψ (r₁ p) = ψ p)
    (hside : ∀ p, (ψ (r₂ p))⁻¹ * ψ (r₀ (r₂ p)) = (ψ p)⁻¹ * ψ (r₀ p)) :
    ∃ φ : Φ → G, (∀ p, φ (r₁ p) = φ p) ∧ (∀ p, φ (r₂ p) = φ p) ∧
      ∀ p, (φ p)⁻¹ * φ (r₀ p) = (ψ p)⁻¹ * ψ (r₀ p) := by
  set s := flagSetoid r₀ r₁ r₂ with hs
  have key : ∀ φ₀, ∃ φ : FlagMove.Component r₀ r₁ r₂ φ₀ → G,
      (∀ p, φ (FlagMove.componentPerm₁ r₀ r₁ r₂ φ₀ p) = φ p) ∧
      (∀ p, φ (FlagMove.componentPerm₂ r₀ r₁ r₂ φ₀ p) = φ p) ∧
      ∀ p, (φ p)⁻¹ * φ (FlagMove.componentPerm₀ r₀ r₁ r₂ φ₀ p) =
        (ψ p.1)⁻¹ * ψ (r₀ p.1) := fun φ₀ => by
    obtain ⟨y, hy, hxy⟩ := hb φ₀
    exact IsBorderedSurface.exists_potential
      (h.subtypePerm (FlagMove.apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ r₂) φ₀)
        (FlagMove.apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ r₂) φ₀)
        (FlagMove.apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ r₂) φ₀))
      (FlagMove.isConnected_component r₀ r₁ r₂ φ₀)
      (h.eulerChar_component_eq_one hb hχ φ₀) ⟨⟨y, hxy⟩, Subtype.ext hy⟩ (ψ := fun p => ψ p.1)
      (fun p => hψ p.1) fun p => hside p.1
  choose P hP₁ hP₂ hP₀ using key
  let φ : Φ → G := fun x => P (Quotient.mk s x).out ⟨x, Quotient.mk_out (s := s) x⟩
  have hφ : ∀ (φ₀ x : Φ), φ₀ = (Quotient.mk s x).out → ∀ hx, φ x = P φ₀ ⟨x, hx⟩ := by
    rintro _ x rfl hx
    rfl
  have hrep : ∀ {r : Perm Φ}, (∀ x, s x (r x)) → ∀ x,
      (Quotient.mk s x).out = (Quotient.mk s (r x)).out := fun hr x => by
    rw [Quotient.sound (hr x)]
  refine ⟨φ, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have hx := Quotient.mk_out (s := s) x
    rw [hφ _ x rfl hx, hφ _ _ (hrep (flagSetoid_apply₁ r₀ r₁ r₂) x)
      (Setoid.trans' _ hx (flagSetoid_apply₁ r₀ r₁ r₂ x))]
    exact hP₁ _ ⟨x, hx⟩
  · have hx := Quotient.mk_out (s := s) x
    rw [hφ _ x rfl hx, hφ _ _ (hrep (flagSetoid_apply₂ r₀ r₁ r₂) x)
      (Setoid.trans' _ hx (flagSetoid_apply₂ r₀ r₁ r₂ x))]
    exact hP₂ _ ⟨x, hx⟩
  · have hx := Quotient.mk_out (s := s) x
    rw [hφ _ x rfl hx, hφ _ _ (hrep (flagSetoid_apply₀ r₀ r₁ r₂) x)
      (Setoid.trans' _ hx (flagSetoid_apply₀ r₀ r₁ r₂ x))]
    exact hP₀ _ ⟨x, hx⟩

/-- Each of the discs has one boundary circle. -/
theorem IsBorderedSurface.boundarySetoid_of_card_le (h : IsBorderedSurface r₀ r₁ r₂)
    (hb : ∀ x, ∃ y, r₂ y = y ∧ flagSetoid r₀ r₁ r₂ x y)
    (hχ : (Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) : ℤ) ≤ eulerChar r₀ r₁ r₂) {x y : Φ}
    (hx : r₂ x = x) (hy : r₂ y = y) (hxy : flagSetoid r₀ r₁ r₂ x y) :
    boundarySetoid r₀ r₁ r₂ x y := by
  have hk₀ := FlagMove.apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ r₂) x
  have hk₁ := FlagMove.apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ r₂) x
  have hk₂ := FlagMove.apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ r₂) x
  have hbd := (h.subtypePerm hk₀ hk₁ hk₂).boundarySetoid_of_eulerChar_eq_one
    (FlagMove.isConnected_component r₀ r₁ r₂ x) (h.eulerChar_component_eq_one hb hχ x)
    (φ₀ := ⟨x, Setoid.refl' (flagSetoid r₀ r₁ r₂) x⟩) (ψ₀ := ⟨y, hxy⟩)
    (Subtype.ext hx) (Subtype.ext hy)
  suffices ∀ u v, boundarySetoid (r₀.subtypePerm hk₀) (r₁.subtypePerm hk₁) (r₂.subtypePerm hk₂)
      u v → boundarySetoid r₀ r₁ r₂ u.1 v.1 from this _ _ hbd
  intro u v e
  induction e with
  | rel u v e =>
    refine Relation.EqvGen.rel _ _ ⟨congrArg Subtype.val e.1, congrArg Subtype.val e.2.1, ?_⟩
    refine e.2.2.imp (congrArg Subtype.val) fun e' => ?_
    rw [FlagMove.circleSetoid_subtypePerm] at e'
    exact e'
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

end Discs

namespace PatternedComplex

variable {C : PatternedComplex} {out : List (Fin C.size)} {lakes : Fin 3}

/-- **Within lakes one region is one face.** -/
theorem faceSetoid_of_sameRegion {x y : Fin C.size} (hx : C.kind x = .lake)
    (h : C.SameRegion x y) : C.faceSetoid x y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => exact Setoid.refl' _ _
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact Setoid.trans' _ (ih ⟨n, by simp⟩)
      (faceSetoid_next ((C.kind_eq_of_sameRegion ⟨n, by simp⟩).trans hx))

/-- Changing the end of a flag of a lake. -/
theorem lakeEndPerm_apply (d : {d : Fin C.size // C.kind d = .lake}) (b : Bool) :
    C.lakeEndPerm (d, b) = (d, !b) :=
  rfl

/-- The corner after the head in a lake. -/
theorem lakeCornerPerm_head (d : {d : Fin C.size // C.kind d = .lake}) :
    C.lakeCornerPerm (d, true) = (⟨C.next d.1, by rw [next_apply, C.kind_next, d.2]⟩, false) :=
  rfl

/-- The corner before the tail in a lake. -/
theorem lakeCornerPerm_tail (d : {d : Fin C.size // C.kind d = .lake}) :
    C.lakeCornerPerm (d, false) = (⟨C.next.symm d.1, by
      rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, d.2]⟩, true) :=
  rfl

/-- Changing the lake fixes a flag on a mark. -/
theorem slitMatePerm_of_mark {φ : C.LakeFlag} (h : C.mark φ.1.1 = true) :
    C.slitMatePerm φ = φ :=
  dif_neg fun e => by simp [h] at e

/-- Changing the lake across an edge without mark. -/
theorem slitMatePerm_of_not_mark {φ : C.LakeFlag} (h : C.mark φ.1.1 = false)
    (hk : C.kind (C.boundaryMate φ.1.1) = .lake) :
    C.slitMatePerm φ = (⟨C.boundaryMate φ.1.1, hk⟩, !φ.2) :=
  dif_pos ⟨h, hk⟩

/-- One face is one class of flags. -/
theorem flagSetoid_of_faceSetoid {x y : Fin C.size} (h : C.faceSetoid x y) :
    ∀ (hx : C.kind x = .lake) (hy : C.kind y = .lake) (b b' : Bool),
      flagSetoid C.lakeEndPerm C.lakeCornerPerm C.slitMatePerm (⟨x, hx⟩, b) (⟨y, hy⟩, b') := by
  set s := flagSetoid C.lakeEndPerm C.lakeCornerPerm C.slitMatePerm
  have hend : ∀ (d : {d : Fin C.size // C.kind d = .lake}) b b', s (d, b) (d, b') :=
    fun d b b' => by
      cases b <;> cases b'
      exacts [Setoid.refl' _ _, flagSetoid_apply₀ _ _ _ (d, false), flagSetoid_apply₀ _ _ _
        (d, true),
        Setoid.refl' _ _]
  induction h with
  | rel x y e =>
    intro hx hy b b'
    obtain ⟨-, -, rfl | ⟨hu, rfl⟩⟩ := e
    · exact Setoid.trans' _ (hend _ b true)
        (Setoid.trans' _ (flagSetoid_apply₁ C.lakeEndPerm C.lakeCornerPerm C.slitMatePerm
          (⟨x, hx⟩, true))
        (hend _ false b'))
    · have := flagSetoid_apply₂ C.lakeEndPerm C.lakeCornerPerm C.slitMatePerm (⟨x, hx⟩, b)
      rw [slitMatePerm_of_not_mark (φ := (⟨x, hx⟩, b)) hu hy] at this
      exact Setoid.trans' _ this (hend _ _ b')
  | refl => exact fun hx hy b b' => hend _ b b'
  | symm _ _ _ ih => exact fun hx hy b b' => Setoid.symm' _ (ih hy hx b' b)
  | trans _ z _ h₁ _ ih ih' =>
    exact fun hx hy b b' => Setoid.trans' _ (ih hx ((kind_lake_iff_of_faceSetoid h₁).1 hx) b b)
      (ih' ((kind_lake_iff_of_faceSetoid h₁).1 hx) hy b b')

open scoped Classical in
/-- The end of a chain to which a flag on it belongs. -/
private noncomputable def chainEnd (C : PatternedComplex) (out : List (Fin C.size))
    (φ : C.LakeFlag) : Bool :=
  decide (∃ o ∈ out, φ.1.1 = C.next (C.next o) ∨
    (φ.1.1 = C.next o ∧ φ.2 = true) ∨ (φ.1.1 = C.next (C.next (C.next o)) ∧ φ.2 = false))

namespace IsOuterChain

variable {closed : Bool} (h : C.IsOuterChain out closed)
include h

/-- The regions of a chain are lakes. -/
theorem kind_of_mem_quadDarts {x : Fin C.size} (hx : x ∈ C.quadDarts out) : C.kind x = .lake := by
  obtain ⟨o, ho, rfl | rfl | rfl | rfl⟩ := mem_quadDarts.1 hx <;>
    simp [C.kind_next, h.kind _ ho]

/-- The regions of a chain are whole. -/
theorem next_mem_quadDarts_iff {x : Fin C.size} :
    C.next x ∈ C.quadDarts out ↔ x ∈ C.quadDarts out := by
  simp only [mem_quadDarts]
  refine exists_congr fun o => and_congr_right fun ho => ?_
  have hr := h.rim o ho
  constructor
  · rintro (e | e | e | e)
    exacts [.inr (.inr (.inr (C.next.injective (e.trans hr.symm)))), .inl (C.next.injective e),
      .inr (.inl (C.next.injective e)), .inr (.inr (.inl (C.next.injective e)))]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [.inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl)), .inl hr]

/-- Across an edge without mark a chain goes on. -/
theorem boundaryMate_mem_quadDarts {x : Fin C.size} (hx : x ∈ C.quadDarts out)
    (hu : C.mark x = false) : C.boundaryMate x ∈ C.quadDarts out := by
  obtain ⟨o, ho, rfl | rfl | rfl | rfl⟩ := mem_quadDarts.1 hx
  · exact absurd (h.mark_ends _ ho).1 (by rw [hu]; exact Bool.false_ne_true)
  · rcases exists_predecessor_or_head ho with ⟨p, hp⟩ | ho'
    · rw [← (h.follows _ hp).2, boundaryMate_boundaryMate]
      exact mem_quadDarts.2 ⟨p, (List.of_mem_zip hp).1, .inr (.inr (.inr rfl))⟩
    · obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? :=
        ⟨_, List.getLast?_eq_some_getLast h.ne_nil⟩
      have he := h.ends o ho' z hz
      split_ifs at he with hc
      · rw [← he.2, boundaryMate_boundaryMate]
        exact mem_quadDarts.2 ⟨z, List.mem_of_mem_getLast? hz, .inr (.inr (.inr rfl))⟩
      · exact absurd he.1 (by rw [hu]; exact Bool.false_ne_true)
  · exact absurd (h.mark_ends _ ho).2 (by rw [hu]; exact Bool.false_ne_true)
  · rcases exists_follower_or_getLast ho with ⟨q, hq⟩ | ho'
    · rw [(h.follows _ hq).2]
      exact mem_quadDarts.2 ⟨q, List.mem_of_mem_tail (List.of_mem_zip hq).2, .inr (.inl rfl)⟩
    · obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ho)
      have he := h.ends a (by simp [hl]) o ho'
      split_ifs at he with hc
      · rw [he.2]
        exact mem_quadDarts.2 ⟨a, by simp [hl], .inr (.inl rfl)⟩
      · exact absurd he.2 (by rw [hu]; exact Bool.false_ne_true)

/-- A face lies in the chain or off it. -/
theorem mem_quadDarts_iff_of_faceSetoid {x y : Fin C.size} (hxy : C.faceSetoid x y) :
    x ∈ C.quadDarts out ↔ y ∈ C.quadDarts out := by
  induction hxy with
  | rel x y e =>
    obtain ⟨-, -, rfl | ⟨hu, rfl⟩⟩ := e
    · exact h.next_mem_quadDarts_iff.symm
    · refine ⟨fun hx => h.boundaryMate_mem_quadDarts hx hu, fun hx => ?_⟩
      have := h.boundaryMate_mem_quadDarts hx (by rw [mark_boundaryMate, hu])
      rwa [boundaryMate_boundaryMate] at this
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The chain is one face. -/
theorem faceSetoid_head {a x : Fin C.size} (ha : a ∈ out.head?) (hx : x ∈ C.quadDarts out) :
    C.faceSetoid a x := by
  have hk : ∀ x ∈ C.quadDarts out, C.kind x = .lake := fun x => h.kind_of_mem_quadDarts
  have key : ∀ o ∈ out, ∀ x, (x = o ∨ x = C.next o ∨ x = C.next (C.next o) ∨
      x = C.next (C.next (C.next o))) → C.faceSetoid o x := fun o ho x e => by
    have s₁ := faceSetoid_next (h.kind o ho)
    have s₂ := faceSetoid_next (hk _ (mem_quadDarts.2 ⟨o, ho, .inr (.inl rfl)⟩))
    have s₃ := faceSetoid_next (hk _ (mem_quadDarts.2 ⟨o, ho, .inr (.inr (.inl rfl))⟩))
    rcases e with rfl | rfl | rfl | rfl
    exacts [Setoid.refl' _ _, s₁, Setoid.trans' _ s₁ s₂,
      Setoid.trans' _ s₁ (Setoid.trans' _ s₂ s₃)]
  obtain ⟨o, ho, e⟩ := mem_quadDarts.1 hx
  have hao : Quotient.mk C.faceSetoid a = Quotient.mk C.faceSetoid o := by
    refine eq_of_mem_of_zip (f := Quotient.mk C.faceSetoid) (fun p hp => Quotient.sound ?_)
      (List.mem_of_mem_head? ha) ho
    obtain ⟨h₁, h₂⟩ := List.of_mem_zip hp
    have h₂' := List.mem_of_mem_tail h₂
    obtain ⟨hu, hf⟩ := h.follows p hp
    have hm : C.mark (C.next (C.next (C.next p.1))) = false := by
      rw [← mark_boundaryMate, hf, hu]
    refine Setoid.trans' _ (key _ h₁ _ (.inr (.inr (.inr rfl)))) (Setoid.trans' _
      (faceSetoid_boundaryMate (hk _ (mem_quadDarts.2 ⟨_, h₁, .inr (.inr (.inr rfl))⟩)) ?_ hm) ?_)
    · rw [hf]
      exact hk _ (mem_quadDarts.2 ⟨_, h₂', .inr (.inl rfl)⟩)
    · rw [hf]
      exact Setoid.symm' _ (key _ h₂' _ (.inr (.inl rfl)))
  exact Setoid.trans' _ (Quotient.exact hao) (key o ho x e)

/-- The flags of a chain are closed under the three involutions, and so are the others. -/
theorem apply_mem_iff :
    (∀ φ, (C.lakeEndPerm φ).1.1 ∉ C.quadDarts out ↔ φ.1.1 ∉ C.quadDarts out) ∧
      (∀ φ, (C.lakeCornerPerm φ).1.1 ∉ C.quadDarts out ↔ φ.1.1 ∉ C.quadDarts out) ∧
      ∀ φ, (C.slitMatePerm φ).1.1 ∉ C.quadDarts out ↔ φ.1.1 ∉ C.quadDarts out := by
  refine ⟨fun φ => Iff.rfl, fun φ => not_congr ?_, fun φ => not_congr ?_⟩
  · obtain ⟨d, _ | _⟩ := φ
    · change C.next.symm d.1 ∈ _ ↔ _
      rw [← h.next_mem_quadDarts_iff, Equiv.apply_symm_apply]
    · exact h.next_mem_quadDarts_iff
  · by_cases hu : C.mark φ.1.1 = false ∧ C.kind (C.boundaryMate φ.1.1) = .lake
    · rw [slitMatePerm_of_not_mark hu.1 hu.2]
      exact (h.mem_quadDarts_iff_of_faceSetoid
        (faceSetoid_boundaryMate φ.1.2 hu.2 hu.1)).symm
    · rw [show C.slitMatePerm φ = φ from dif_neg hu]

/-- No region of the chain begins at the far end of another. -/
theorem ne_next_next {o p : Fin C.size} (ho : o ∈ out) (hp : p ∈ out) :
    o ≠ C.next (C.next p) := fun e => by
  obtain ⟨hin, hout⟩ := List.nodup_flatMap.1 h.nodup
  by_cases hop : o = p
  · subst hop
    have := hin o ho
    simp [-next_apply] at this
    exact this.1.2.1 e
  · have : Std.Symm fun o p => List.Disjoint
        [o, C.next o, C.next (C.next o), C.next (C.next (C.next o))]
        [p, C.next p, C.next (C.next p), C.next (C.next (C.next p))] :=
      ⟨fun _ _ hd _ h₁ h₂ => hd h₂ h₁⟩
    have := hout.forall ho hp hop
    exact this (List.mem_cons_self ..) (by simp [e])

/-- On a closed chain the end rims of each region are unmarked. -/
private theorem mark_next_false (hl : closed = true) {o : Fin C.size} (ho : o ∈ out) :
    C.mark (C.next o) = false ∧ C.mark (C.next (C.next (C.next o))) = false := by
  obtain ⟨a, l, hout⟩ := List.exists_cons_of_ne_nil h.ne_nil
  have ha : a ∈ out.head? := by simp [hout]
  obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? := ⟨_, List.getLast?_eq_some_getLast h.ne_nil⟩
  have hcl := h.ends a ha z hz
  simp only [hl, if_true] at hcl
  have hm1 : ∀ o ∈ out, C.mark (C.next o) = false := fun o ho => by
    rcases exists_predecessor_or_head ho with ⟨p, hp⟩ | ho'
    · exact (h.follows _ hp).1
    · obtain rfl : o = a := Option.mem_unique ho' ha
      exact hcl.1
  have hm3 : ∀ o ∈ out, C.mark (C.next (C.next (C.next o))) = false := fun o ho => by
    obtain ⟨q, hq, e⟩ := h.exists_succ hl ho
    rw [← mark_boundaryMate, e, hm1 q hq]
  exact ⟨hm1 o ho, hm3 o ho⟩

/-- The values of the end of a flag on the four darts of a region of a closed chain. -/
private theorem chainEnd_eq (hl : closed = true) {o : Fin C.size} (ho : o ∈ out) :
    (∀ hk b, C.chainEnd out (⟨o, hk⟩, b) = false) ∧
    (∀ hk b, C.chainEnd out (⟨C.next o, hk⟩, b) = b) ∧
    (∀ hk b, C.chainEnd out (⟨C.next (C.next o), hk⟩, b) = true) ∧
    (∀ hk b, C.chainEnd out (⟨C.next (C.next (C.next o)), hk⟩, b) = !b) := by
  classical
  have hm1 := fun o (ho : o ∈ out) => (h.mark_next_false hl ho).1
  have hm3 := fun o (ho : o ∈ out) => (h.mark_next_false hl ho).2
  have hne := fun o (ho : o ∈ out) p (hp : p ∈ out) => h.ne_next_next ho hp
  refine ⟨fun hk b => decide_eq_false ?_, fun hk b => ?_, fun hk b => ?_, fun hk b => ?_⟩
  · rintro ⟨p, hp, e | ⟨e, -⟩ | ⟨e, -⟩⟩
    · exact hne o ho p hp e
    · have := hm1 p hp
      rw [← e, (h.mark_ends o ho).1] at this
      exact Bool.noConfusion this
    · have := hm3 p hp
      rw [← e, (h.mark_ends o ho).1] at this
      exact Bool.noConfusion this
  · cases b
    · refine decide_eq_false ?_
      rintro ⟨p, hp, e | ⟨-, e⟩ | ⟨e, -⟩⟩
      · have := hm1 o ho
        rw [show C.next o = C.next (C.next p) from e, (h.mark_ends p hp).2] at this
        exact Bool.noConfusion this
      · exact Bool.false_ne_true e
      · exact hne o ho p hp (C.next.injective e)
    · exact decide_eq_true ⟨o, ho, .inr (.inl ⟨rfl, rfl⟩)⟩
  · exact decide_eq_true ⟨o, ho, .inl rfl⟩
  · cases b
    · exact decide_eq_true ⟨o, ho, .inr (.inr ⟨rfl, rfl⟩)⟩
    · refine decide_eq_false ?_
      rintro ⟨p, hp, e | ⟨e, -⟩ | ⟨-, e⟩⟩
      · have := hm3 o ho
        rw [show C.next (C.next (C.next o)) = C.next (C.next p) from e,
          (h.mark_ends p hp).2] at this
        exact Bool.noConfusion this
      · exact hne p hp o ho (C.next.injective e.symm)
      · exact Bool.false_ne_true e.symm

/-- The end is kept at corners. -/
private theorem chainEnd_corner (hl : closed = true) (φ : C.LakeFlag)
    (hφ : φ.1.1 ∈ C.quadDarts out) :
    C.chainEnd out (C.lakeCornerPerm φ) = C.chainEnd out φ := by
  have hval := fun o (ho : o ∈ out) => h.chainEnd_eq hl ho
  revert hφ
  revert φ
  have step : ∀ (d : {d : Fin C.size // C.kind d = .lake}), d.1 ∈ C.quadDarts out →
      ∀ hk, C.chainEnd out (⟨C.next d.1, hk⟩, false) = C.chainEnd out (d, true) := by
    rintro ⟨d, hd⟩ hq hk
    obtain ⟨o, ho, rfl | rfl | rfl | rfl⟩ := mem_quadDarts.1 hq
    · rw [(hval d ho).2.1, (hval d ho).1]
    · rw [(hval o ho).2.2.1, (hval o ho).2.1]
    · rw [(hval o ho).2.2.2, (hval o ho).2.2.1]; rfl
    · have hr := h.rim o ho
      rw [(hval o ho).2.2.2]
      simp only [hr]
      exact (hval o ho).1 _ _
  rintro ⟨d, _ | _⟩ hq
  · have := step ⟨C.next.symm d.1, by
      rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, d.2]⟩
      (h.next_mem_quadDarts_iff.1 (by simpa [-next_apply] using hq))
      (by simp [-next_apply, d.2])
    simpa [lakeCornerPerm_tail, -next_apply] using this.symm
  · exact step d hq _

/-- The end is kept across the edges without mark. -/
private theorem chainEnd_mate (hl : closed = true) (hsep : C.HasSeparateCaps) (φ : C.LakeFlag)
    (hφ : φ.1.1 ∈ C.quadDarts out) :
    C.chainEnd out (C.slitMatePerm φ) = C.chainEnd out φ := by
  have hval := fun o (ho : o ∈ out) => h.chainEnd_eq hl ho
  have hm1 := fun o (ho : o ∈ out) => (h.mark_next_false hl ho).1
  have hm3 := fun o (ho : o ∈ out) => (h.mark_next_false hl ho).2
  have hback := fun o (ho : o ∈ out) => h.exists_pred hl ho
  have hfwd := fun o (ho : o ∈ out) => h.exists_succ hl ho
  revert hφ
  revert φ
  rintro ⟨⟨d, hd⟩, b⟩ hq
  obtain ⟨o, ho, rfl | rfl | rfl | rfl⟩ := mem_quadDarts.1 hq
  · rw [slitMatePerm_of_mark (h.mark_ends d ho).1]
  · obtain ⟨p, hp, e⟩ := hback o ho
    rw [slitMatePerm_of_not_mark (hm1 o ho) (hsep _ hd), (hval o ho).2.1]
    simp only [e]
    rw [(hval p hp).2.2.2]
    exact Bool.not_not b
  · rw [slitMatePerm_of_mark (h.mark_ends o ho).2]
  · obtain ⟨q, hq', e⟩ := hfwd o ho
    rw [slitMatePerm_of_not_mark (hm3 o ho) (hsep _ hd), (hval o ho).2.2.2]
    simp only [e]
    exact (hval q hq').2.1 _ _

/-- The Euler characteristic of a chain is at most one, and at most none when it closes, as its
ends then lie on different circles. -/
theorem eulerChar_le (hsep : C.HasSeparateCaps) :
    eulerChar
      (C.lakeEndPerm.subtypePerm (FlagMove.apply_mem_compl_iff
        (K := {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out}) h.apply_mem_iff.1))
      (C.lakeCornerPerm.subtypePerm (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.1))
      (C.slitMatePerm.subtypePerm (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.2)) ≤
      if closed then 0 else 1 := by
  obtain ⟨a, l, hout⟩ := List.exists_cons_of_ne_nil h.ne_nil
  have ha : a ∈ out.head? := by simp [hout]
  have haq : a ∈ C.quadDarts out := mem_quadDarts.2 ⟨a, List.mem_of_mem_head? ha, .inl rfl⟩
  set K : Set C.LakeFlag := {φ | φ.1.1 ∉ C.quadDarts out}ᶜ
  have hB := (isFlagSurface_lake hsep).2.subtypePerm (K := K)
    (FlagMove.apply_mem_compl_iff h.apply_mem_iff.1)
    (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.1)
    (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.2)
  let q₀ : K := ⟨(⟨a, h.kind_of_mem_quadDarts haq⟩, false), not_not.2 haq⟩
  have hfix : ∀ p : K, C.mark p.1.1.1 = true →
      (C.slitMatePerm.subtypePerm (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.2)) p = p :=
    fun p hp => Subtype.ext (slitMatePerm_of_mark hp)
  have hc : IsConnected (C.lakeEndPerm.subtypePerm (FlagMove.apply_mem_compl_iff
        (K := {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out}) h.apply_mem_iff.1))
      (C.lakeCornerPerm.subtypePerm (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.1))
      (C.slitMatePerm.subtypePerm (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.2)) := by
    intro p q
    refine (FlagMove.flagSetoid_subtypePerm _ _ _).ge ?_
    exact flagSetoid_of_faceSetoid (Setoid.trans' _
      (Setoid.symm' _ (h.faceSetoid_head ha (not_not.1 p.2)))
      (h.faceSetoid_head ha (not_not.1 q.2))) _ _ _ _
  have hm₀ := (h.mark_ends a (List.mem_of_mem_head? ha)).1
  have hle := hB.eulerChar_le_one hc (φ₀ := q₀) (hfix q₀ hm₀)
  split_ifs with hl
  swap
  · exact hle
  refine le_of_not_gt fun hgt => ?_
  classical
  have hval := fun o (ho : o ∈ out) => h.chainEnd_eq hl ho
  have hm1 := fun o (ho : o ∈ out) => (h.mark_next_false hl ho).1
  have hm3 := fun o (ho : o ∈ out) => (h.mark_next_false hl ho).2
  have hcorner := h.chainEnd_corner hl
  have hmate := h.chainEnd_mate hl hsep
  have hcirc : ∀ p q : K, circleSetoid
      (C.lakeCornerPerm.subtypePerm (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.1))
      (C.slitMatePerm.subtypePerm (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.2)) p q →
      C.chainEnd out p.1 = C.chainEnd out q.1 :=
    circleSetoid_le (r := Setoid.ker fun p : K => C.chainEnd out p.1)
      (fun p => (hcorner _ (not_not.1 p.2)).symm) fun p => (hmate _ (not_not.1 p.2)).symm
  let q₁ : K := ⟨(⟨C.next (C.next a), by simp [C.kind_next, h.kind a (List.mem_of_mem_head? ha)]⟩,
    false), not_not.2 (mem_quadDarts.2 ⟨a, List.mem_of_mem_head? ha, .inr (.inr (.inl rfl))⟩)⟩
  have hbd := hB.boundarySetoid_of_eulerChar_eq_one hc (by omega) (φ₀ := q₀) (ψ₀ := q₁)
    (hfix q₀ hm₀) (hfix q₁ (h.mark_ends a (List.mem_of_mem_head? ha)).2)
  have : C.chainEnd out q₀.1 = C.chainEnd out q₁.1 := by
    suffices ∀ p q, Knottedness.boundarySetoid
        (C.lakeEndPerm.subtypePerm (FlagMove.apply_mem_compl_iff h.apply_mem_iff.1))
        (C.lakeCornerPerm.subtypePerm (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.1))
        (C.slitMatePerm.subtypePerm (FlagMove.apply_mem_compl_iff h.apply_mem_iff.2.2))
        p q → C.chainEnd out (p : K).1 = C.chainEnd out (q : K).1 from this _ _ hbd
    intro p q r
    induction r with
    | rel p q e =>
      rcases e.2.2 with e' | e'
      · subst e'
        obtain ⟨⟨⟨d, hd⟩, b⟩, hp⟩ := p
        have hdm : C.mark d = true := by
          by_contra hm
          simp only [Bool.not_eq_true] at hm
          have := congrArg (fun u : K => u.1.2) e.1
          simp [Perm.subtypePerm_apply, slitMatePerm_of_not_mark (φ := (⟨d, hd⟩, b)) hm
            (hsep _ hd)] at this
        obtain ⟨o, ho, rfl | rfl | rfl | rfl⟩ := mem_quadDarts.1 (not_not.1 hp)
        · exact ((hval d ho).1 _ _).trans ((hval d ho).1 _ _).symm
        · exact absurd hdm (by simp [hm1 o ho, -next_apply])
        · exact ((hval o ho).2.2.1 _ _).trans ((hval o ho).2.2.1 _ _).symm
        · exact absurd hdm (by simp [hm3 o ho, -next_apply])
      · exact hcirc p q e'
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rw [(hval a (List.mem_of_mem_head? ha)).1, (hval a (List.mem_of_mem_head? ha)).2.2.1] at this
  exact Bool.false_ne_true this

end IsOuterChain

end PatternedComplex

end NormalSurfaces.Knottedness
