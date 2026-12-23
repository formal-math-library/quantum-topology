/-
A disc in a surface replaced by one polygon.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.CutSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags

/-!
# A disc replaced by a polygon

A surface with boundary is changed off a set of whole polygons that is a disc: one polygon takes
their place, glued to the other polygons along the sides where the disc was, and joining the ends
of those sides as the corners of the disc do. Then the Euler characteristic stays, as four times
it is four times the points off the boundary less the flags at inner sides plus four times the
polygons, and these numbers differ by those of the disc less those of a polygon.

## Main results

* `IsBorderedSurface.four_mul_eulerChar_eq_closed`: the count.
* `IsBorderedSurface.eulerChar_eq_of_polygon`: the surgery keeps the Euler characteristic.
-/

namespace NormalSurfaces.Knottedness.IsBorderedSurface

open Equiv StateCircles FlagSurface

variable {Φ Ψ : Type*}

/-- Four times the Euler characteristic, by the points off the boundary, the flags at inner sides
and the polygons. -/
theorem four_mul_eulerChar_eq_closed [Finite Φ] {a₀ a₁ a₂ : Perm Φ}
    (h : IsBorderedSurface a₀ a₁ a₂) :
    4 * eulerChar a₀ a₁ a₂ =
      4 * (Nat.card {q : Quotient (circleSetoid a₁ a₂) //
          ¬ ∃ x, a₂ x = x ∧ Quotient.mk _ x = q} : ℤ) -
        Nat.card {x // a₂ x ≠ x} + 4 * numCircles a₀ a₁ := by
  classical
  have h₁ := two_mul_card_fixed_classes h.invol₁ h.ne₁ h.invol₂
  have h₂ : Nat.card {q : Quotient (circleSetoid a₁ a₂) // ∃ x, a₂ x = x ∧ Quotient.mk _ x = q} +
      Nat.card {q : Quotient (circleSetoid a₁ a₂) //
        ¬ ∃ x, a₂ x = x ∧ Quotient.mk _ x = q} = numCircles a₁ a₂ := by
    rw [← Nat.card_sum, numCircles, Nat.card_congr (Equiv.sumCompl _)]
  have h₃ := h.four_mul_numCircles_sides
  have h₄ : Nat.card {x // a₂ x = x} + Nat.card {x // a₂ x ≠ x} = Nat.card Φ := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _)]
  simp only [eulerChar]
  omega

/-- A surface `b` is a surface `a` off a set of whole polygons `c` and one further polygon glued
where these were glued, its corners joining the ends of these sides that a corner of `c` joins. -/
private structure IsPolygonSurgery (a₀ a₁ a₂ : Perm Φ) (b₀ b₁ b₂ : Perm Ψ) (A : Φ → Prop)
    (c₀ c₁ c₂ : Perm {x // A x}) (ι : {x // ¬ A x} → Ψ) : Prop where
  /-- The old surface. -/
  old : IsBorderedSurface a₀ a₁ a₂
  /-- The new surface. -/
  new : IsBorderedSurface b₀ b₁ b₂
  /-- The part taken out. -/
  part : IsBorderedSurface c₀ c₁ c₂
  /-- The part follows the first involution. -/
  part₀ : ∀ x, (c₀ x).1 = a₀ x.1
  /-- The part follows the second involution. -/
  part₁ : ∀ x, (c₁ x).1 = a₁ x.1
  /-- Inside, the part is glued as the old surface is. -/
  part₂ : ∀ x : {x // A x}, A (a₂ x.1) → (c₂ x).1 = a₂ x.1
  /-- Where the part meets the rest it is cut. -/
  cut : ∀ x : {x // A x}, ¬ A (a₂ x.1) → c₂ x = x
  /-- The rest is in the new surface. -/
  injective : Function.Injective ι
  /-- The rest keeps the first involution. -/
  rest₀ : ∀ x, ∀ hx : ¬ A (a₀ x.1), b₀ (ι x) = ι ⟨a₀ x.1, hx⟩
  /-- The rest keeps the second involution. -/
  rest₁ : ∀ x, ∀ hx : ¬ A (a₁ x.1), b₁ (ι x) = ι ⟨a₁ x.1, hx⟩
  /-- The rest keeps its inner sides. -/
  rest₂ : ∀ x, ∀ hx : ¬ A (a₂ x.1), b₂ (ι x) = ι ⟨a₂ x.1, hx⟩
  /-- Where it met the part it meets the polygon. -/
  out : ∀ x, A (a₂ x.1) → b₂ (ι x) ∉ Set.range ι
  /-- The polygon meets only the rest. -/
  free : ∀ z ∉ Set.range ι, b₂ z = z ∨ b₂ z ∈ Set.range ι
  /-- It is one polygon. -/
  face : ∃ z₀ ∉ Set.range ι, ∀ z ∉ Set.range ι, circleSetoid b₀ b₁ z₀ z
  /-- Its corners join as those of the part do. -/
  corner : ∀ x y, ∀ hx : A (a₂ x.1), ∀ hy : A (a₂ y.1), x ≠ y →
    circleSetoid c₁ c₂ ⟨a₂ x.1, hx⟩ ⟨a₂ y.1, hy⟩ → b₁ (b₂ (ι x)) = b₂ (ι y)
  /-- A corner that reaches the boundary lies in it. -/
  end_eq : ∀ x, ∀ hx : A (a₂ x.1), ∀ w : {x // A x}, circleSetoid c₁ c₂ ⟨a₂ x.1, hx⟩ w →
    a₂ w.1 = w.1 → b₂ (b₁ (b₂ (ι x))) = b₁ (b₂ (ι x))

namespace IsPolygonSurgery

variable {a₀ a₁ a₂ : Perm Φ} {b₀ b₁ b₂ : Perm Ψ} {A : Φ → Prop} {c₀ c₁ c₂ : Perm {x // A x}}
  {ι : {x // ¬ A x} → Ψ} (S : IsPolygonSurgery a₀ a₁ a₂ b₀ b₁ b₂ A c₀ c₁ c₂ ι)
include S

/-- The part is whole polygons. -/
private theorem mem_iff : (∀ x, A (a₀ x) ↔ A x) ∧ ∀ x, A (a₁ x) ↔ A x :=
  ⟨fun x => ⟨fun h => by simpa [S.part₀, S.old.invol₀] using (c₀ ⟨_, h⟩).2,
      fun h => S.part₀ ⟨x, h⟩ ▸ (c₀ ⟨x, h⟩).2⟩,
    fun x => ⟨fun h => by simpa [S.part₁, S.old.invol₁] using (c₁ ⟨_, h⟩).2,
      fun h => S.part₁ ⟨x, h⟩ ▸ (c₁ ⟨x, h⟩).2⟩⟩

/-- The rest is whole polygons of the new surface. -/
private theorem range_iff :
    (∀ z, b₀ z ∈ Set.range ι ↔ z ∈ Set.range ι) ∧ ∀ z, b₁ z ∈ Set.range ι ↔ z ∈ Set.range ι := by
  obtain ⟨hA₀, hA₁⟩ := S.mem_iff
  have hb₁r : ∀ z, b₁ z ∈ Set.range ι ↔ z ∈ Set.range ι := fun z =>
    ⟨fun ⟨x, e⟩ => ⟨_, ((S.rest₁ x fun h => x.2 ((hA₁ _).1 h)).symm.trans
      (congrArg b₁ e)).trans (S.new.invol₁ z)⟩,
    fun ⟨x, e⟩ => ⟨_, e ▸ (S.rest₁ x fun h => x.2 ((hA₁ _).1 h)).symm⟩⟩
  have hb₀r : ∀ z, b₀ z ∈ Set.range ι ↔ z ∈ Set.range ι := fun z =>
    ⟨fun ⟨x, e⟩ => ⟨_, ((S.rest₀ x fun h => x.2 ((hA₀ _).1 h)).symm.trans
      (congrArg b₀ e)).trans (S.new.invol₀ z)⟩,
    fun ⟨x, e⟩ => ⟨_, e ▸ (S.rest₀ x fun h => x.2 ((hA₀ _).1 h)).symm⟩⟩
  exact ⟨hb₀r, hb₁r⟩

/-- A flag of the polygon beside the rest is where the rest met the part. -/
private theorem junction {z : Ψ} (hz : z ∉ Set.range ι) {x : {x // ¬ A x}} (e : b₂ z = ι x) :
    A (a₂ x.1) ∧ b₂ (ι x) = z := by
  have e' : b₂ (ι x) = z := by rw [← e, S.new.invol₂]
  exact ⟨by_contra fun hn => hz ⟨_, (S.rest₂ x hn).symm.trans e'⟩, e'⟩

/-- In the old surface a corner of the part is part of one point. -/
private theorem lift {u v : {x // A x}} (h : circleSetoid c₁ c₂ u v) :
    circleSetoid a₁ a₂ u.1 v.1 := by
  exact circleSetoid_le (r := Setoid.comap Subtype.val (circleSetoid a₁ a₂))
    (fun w => by
      rw [Setoid.comap_rel, S.part₁]
      exact circleSetoid_left _ _ _)
    (fun w => by
      rw [Setoid.comap_rel]
      by_cases hw : A (a₂ w.1)
      · rw [S.part₂ w hw]
        exact circleSetoid_right _ _ _
      · rw [S.cut w hw]) h

/-- The other end of a corner at a side of the part is at such a side or in the boundary. -/
private theorem other_end [Finite Φ] (x : {x // ¬ A x}) (hx : A (a₂ x.1)) : (∃ y : {x // ¬ A x},
    ∃ hy : A (a₂ y.1), x ≠ y ∧ circleSetoid c₁ c₂ ⟨a₂ x.1, hx⟩ ⟨a₂ y.1, hy⟩) ∨
      ∃ w, circleSetoid c₁ c₂ ⟨a₂ x.1, hx⟩ w ∧ a₂ w.1 = w.1 := by
  obtain ⟨w, ⟨hwne, hw, hxw⟩, -⟩ :=
    existsUnique_other_fixed S.part.invol₁ S.part.ne₁ S.part.invol₂
      (S.cut ⟨a₂ x.1, hx⟩ (by rw [S.old.invol₂]; exact x.2))
  by_cases hwA : A (a₂ w.1)
  · exact .inr ⟨w, hxw, by rw [← S.part₂ w hwA, hw]⟩
  · refine .inl ⟨⟨a₂ w.1, hwA⟩, by rw [S.old.invol₂]; exact w.2, fun e => hwne ?_, ?_⟩
    · exact Subtype.ext (((congrArg a₂ (congrArg Subtype.val e)).trans (S.old.invol₂ _)).symm)
    · rwa [show (⟨a₂ (a₂ w.1), _⟩ : {x // A x}) = w from Subtype.ext (S.old.invol₂ _)]

open Classical in
/-- **Forward**: a class of the new surface for each point of the old one, where it is one. -/
private theorem exists_pointMap : ∃ T : Φ → Option (Quotient (circleSetoid b₁ b₂)),
    circleSetoid a₁ a₂ ≤ Setoid.ker T ∧ (∀ x, T x.1 = some (Quotient.mk _ (ι x))) ∧
    ∀ (u : {x // A x}) q, T u.1 = some q → ∃ x : {x // ¬ A x}, ∃ hx : A (a₂ x.1),
      circleSetoid c₁ c₂ u ⟨a₂ x.1, hx⟩ ∧ q = Quotient.mk _ (ι x) := by
  obtain ⟨hA₀, hA₁⟩ := S.mem_iff
  obtain ⟨hΦ, hΨ, -, -, hc₁, hc₂, hcut, -, -, hb₁, hin, -, -, -, hcorner, -⟩ := id S
  let HasExit : {x // A x} → Prop := fun u =>
    ∃ x : {x // ¬ A x}, ∃ hx : A (a₂ x.1), circleSetoid c₁ c₂ u ⟨a₂ x.1, hx⟩
  have hsame : ∀ {u} {x y : {x // ¬ A x}} (hx : A (a₂ x.1)) (hy : A (a₂ y.1)),
      circleSetoid c₁ c₂ u ⟨a₂ x.1, hx⟩ → circleSetoid c₁ c₂ u ⟨a₂ y.1, hy⟩ →
      circleSetoid b₁ b₂ (ι x) (ι y) := by
    intro u x y hx hy e e'
    by_cases hxy : x = y
    · rw [hxy]
    have h₁ := hcorner x y hx hy hxy (Setoid.trans' _ (Setoid.symm' _ e) e')
    refine Setoid.trans' _ (circleSetoid_right b₁ b₂ _)
      (Setoid.trans' _ (circleSetoid_left b₁ b₂ _) ?_)
    rw [h₁]
    exact Setoid.symm' _ (circleSetoid_right b₁ b₂ _)
  let T : Φ → Option (Quotient (circleSetoid b₁ b₂)) := fun x =>
    if hx : A x then
      if h : HasExit ⟨x, hx⟩ then some (Quotient.mk _ (ι h.choose)) else none
    else some (Quotient.mk _ (ι ⟨x, hx⟩))
  have hTexit : ∀ (u : {x // A x}) (x : {x // ¬ A x}) (hx : A (a₂ x.1)),
      circleSetoid c₁ c₂ u ⟨a₂ x.1, hx⟩ → T u.1 = some (Quotient.mk _ (ι x)) := by
    intro u x hx e
    have h : HasExit ⟨u.1, u.2⟩ := ⟨x, hx, e⟩
    simp only [T, dif_pos u.2, dif_pos h]
    exact congrArg some (Quotient.sound (hsame h.choose_spec.choose hx h.choose_spec.choose_spec e))
  have hTout : ∀ x : {x // ¬ A x}, T x.1 = some (Quotient.mk _ (ι x)) := fun x => by
    simp [T, x.2]
  have hTin : ∀ u v : {x // A x}, circleSetoid c₁ c₂ u v → T u.1 = T v.1 := by
    intro u v e
    by_cases hu : HasExit u
    · obtain ⟨x, hx, hux⟩ := hu
      rw [hTexit u x hx hux, hTexit v x hx (Setoid.trans' _ (Setoid.symm' _ e) hux)]
    · have hv : ¬ HasExit v := fun ⟨x, hx, h⟩ => hu ⟨x, hx, Setoid.trans' _ e h⟩
      have hu' : ¬ HasExit ⟨u.1, u.2⟩ := hu
      have hv' : ¬ HasExit ⟨v.1, v.2⟩ := hv
      simp only [T, dif_pos u.2, dif_pos v.2, dif_neg hu', dif_neg hv']
  have hT₂ : ∀ x, ¬ A x → T x = T (a₂ x) := by
    intro x hx
    by_cases hxA : A (a₂ x)
    · rw [hTout ⟨x, hx⟩, hTexit ⟨_, hxA⟩ ⟨x, hx⟩ hxA (Setoid.refl' _ _)]
    · rw [hTout ⟨x, hx⟩, hTout ⟨_, hxA⟩, ← hin ⟨x, hx⟩ hxA]
      exact congrArg some (Quotient.sound (circleSetoid_right _ _ _))
  have hTle : circleSetoid a₁ a₂ ≤ Setoid.ker T := circleSetoid_le
    (fun x => by
      show T x = T (a₁ x)
      by_cases hx : A x
      · rw [← hc₁ ⟨x, hx⟩]
        exact hTin ⟨x, hx⟩ _ (circleSetoid_left _ _ _)
      · have hx' : ¬ A (a₁ x) := fun h => hx ((hA₁ x).1 h)
        rw [hTout ⟨x, hx⟩, hTout ⟨_, hx'⟩, ← hb₁ ⟨x, hx⟩ hx']
        exact congrArg some (Quotient.sound (circleSetoid_left _ _ _)))
    fun x => by
      show T x = T (a₂ x)
      by_cases hx : A x
      · by_cases hxA : A (a₂ x)
        · rw [← hc₂ ⟨x, hx⟩ hxA]
          exact hTin ⟨x, hx⟩ _ (circleSetoid_right _ _ _)
        · have := hT₂ _ hxA
          rwa [hΦ.invol₂, eq_comm] at this
      · exact hT₂ x hx
  refine ⟨T, hTle, hTout, fun u q hq => ?_⟩
  obtain ⟨y, hy, hqy⟩ : HasExit u := by_contra fun h => by
    have h' : ¬ HasExit ⟨u.1, u.2⟩ := h
    simp only [T, dif_pos u.2, dif_neg h'] at hq
    cases hq
  exact ⟨y, hy, hqy, Option.some.inj (hq.symm.trans (hTexit _ y hy hqy))⟩

open Classical in
/-- **Backward**: a point of the old surface for each class of the new one, where it is one. -/
private theorem exists_classMap [Finite Φ] : ∃ G : Ψ → Option (Quotient (circleSetoid a₁ a₂)),
    circleSetoid b₁ b₂ ≤ Setoid.ker G ∧ (∀ x, G (ι x) = some (Quotient.mk _ x.1)) ∧
    ∀ z ∉ Set.range ι, b₂ z = z → ∀ q, G z = some q →
      ∃ y, b₂ (b₁ z) = ι y ∧ q = Quotient.mk _ y.1 := by
  obtain ⟨hA₀, hA₁⟩ := S.mem_iff
  obtain ⟨hb₀r, hb₁r⟩ := S.range_iff
  have hjunction := @S.junction
  have hlift := @S.lift
  have hother := S.other_end
  obtain ⟨hΦ, hΨ, -, -, -, -, -, hι, -, hb₁, hin, hout, hfree, -, hcorner, hend⟩ := id S
  let G : Ψ → Option (Quotient (circleSetoid a₁ a₂)) := fun z =>
    if h : z ∈ Set.range ι then some (Quotient.mk _ h.choose.1)
    else if h : b₂ z ∈ Set.range ι then some (Quotient.mk _ h.choose.1)
    else if h : b₂ (b₁ z) ∈ Set.range ι then some (Quotient.mk _ h.choose.1) else none
  have hGold : ∀ x, G (ι x) = some (Quotient.mk _ x.1) := fun x => by
    have h : ι x ∈ Set.range ι := ⟨x, rfl⟩
    simp only [G, dif_pos h]
    rw [hι h.choose_spec]
  have hGjunction : ∀ z ∉ Set.range ι, ∀ x, b₂ z = ι x → G z = some (Quotient.mk _ x.1) :=
    fun z hz x e => by
      have h : b₂ z ∈ Set.range ι := ⟨x, e.symm⟩
      simp only [G, dif_neg hz, dif_pos h]
      rw [hι (h.choose_spec.trans e)]
  have hG₁ : ∀ z ∉ Set.range ι, ∀ x, b₂ z = ι x → G (b₁ z) = some (Quotient.mk _ x.1) := by
    intro z hz x e
    obtain ⟨hx, rfl⟩ := hjunction hz e
    have hz' : b₁ (b₂ (ι x)) ∉ Set.range ι := fun h => hz ((hb₁r _).1 h)
    rcases hother x hx with ⟨y, hy, hxy, he⟩ | ⟨w, hw, hwf⟩
    · rw [hGjunction _ hz' y (by rw [hcorner x y hx hy hxy he, hΨ.invol₂])]
      exact congrArg some (Quotient.sound (Setoid.trans' _ (circleSetoid_right a₁ a₂ y.1)
        (Setoid.trans' _ (Setoid.symm' _ (hlift he))
          (Setoid.symm' _ (circleSetoid_right a₁ a₂ x.1)))))
    · have hfix := hend x hx w hw hwf
      have h₁ : b₂ (b₁ (b₂ (ι x))) ∉ Set.range ι := hfix.symm ▸ hz'
      have h₂ : b₂ (b₁ (b₁ (b₂ (ι x)))) ∈ Set.range ι := ⟨x, by rw [hΨ.invol₁, hΨ.invol₂]⟩
      simp only [G, dif_neg hz', dif_neg h₁, dif_pos h₂]
      rw [hι (h₂.choose_spec.trans (by rw [hΨ.invol₁, hΨ.invol₂]))]
  have hGle : circleSetoid b₁ b₂ ≤ Setoid.ker G := circleSetoid_le
    (fun z => by
      show G z = G (b₁ z)
      by_cases hz : z ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hz
        have hx' : ¬ A (a₁ x.1) := fun h => x.2 ((hA₁ _).1 h)
        rw [hb₁ x hx', hGold, hGold]
        exact congrArg some (Quotient.sound (circleSetoid_left _ _ _))
      have hz' : b₁ z ∉ Set.range ι := fun h => hz ((hb₁r z).1 h)
      by_cases h : b₂ z ∈ Set.range ι
      · obtain ⟨x, e⟩ := h
        rw [hG₁ z hz x e.symm, hGjunction z hz x e.symm]
      by_cases h' : b₂ (b₁ z) ∈ Set.range ι
      · obtain ⟨x, e⟩ := h'
        have := hG₁ _ hz' x e.symm
        rw [hΨ.invol₁] at this
        rw [this, hGjunction _ hz' x e.symm]
      · have h'' : b₂ (b₁ (b₁ z)) ∉ Set.range ι := by rwa [hΨ.invol₁]
        simp only [G, dif_neg hz, dif_neg hz', dif_neg h, dif_neg h', dif_neg h''])
    fun z => by
      show G z = G (b₂ z)
      by_cases hz : z ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hz
        by_cases hx : A (a₂ x.1)
        · rw [hGold, hGjunction _ (hout x hx) x (hΨ.invol₂ _)]
        · rw [hin x hx, hGold, hGold]
          exact congrArg some (Quotient.sound (circleSetoid_right _ _ _))
      rcases hfree z hz with e | ⟨x, e⟩
      · rw [e]
      · rw [hGjunction z hz x e.symm, ← e, hGold]
  refine ⟨G, hGle, hGold, fun z hzr hz q hq => ?_⟩
  have h₁ : b₂ z ∉ Set.range ι := fun h => hzr (hz ▸ h)
  obtain ⟨y, hy⟩ : b₂ (b₁ z) ∈ Set.range ι := by_contra fun h => by
    simp only [G, dif_neg hzr, dif_neg h₁, dif_neg h] at hq
    cases hq
  have := hG₁ _ (fun h => hzr ((hb₁r z).1 h)) y hy.symm
  rw [hΨ.invol₁, hq] at this
  exact ⟨y, hy.symm, Option.some.inj this⟩

/-- **The points of the rest correspond**, with those in the boundary. -/
private theorem classes_iff [Finite Φ] :
    (∀ x y, circleSetoid b₁ b₂ (ι x) (ι y) ↔ circleSetoid a₁ a₂ x.1 y.1) ∧
      ∀ x, (∃ z, b₂ z = z ∧ circleSetoid b₁ b₂ (ι x) z) ↔
        ∃ q, a₂ q = q ∧ circleSetoid a₁ a₂ x.1 q := by
  obtain ⟨T, hTle, hTout, hTexit⟩ := S.exists_pointMap
  obtain ⟨G, hGle, hGold, hGend⟩ := S.exists_classMap
  obtain ⟨hb₀r, hb₁r⟩ := S.range_iff
  have hjunction := @S.junction
  have hlift := @S.lift
  have hother := S.other_end
  obtain ⟨hΦ, hΨ, -, -, -, -, -, hι, -, -, hin, hout, -, -, hcorner, hend⟩ := id S
  have hclass : ∀ x y, circleSetoid b₁ b₂ (ι x) (ι y) ↔ circleSetoid a₁ a₂ x.1 y.1 := fun x y => by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · exact Quotient.exact (Option.some.inj ((hGold x).symm.trans ((hGle e).trans (hGold y))))
    · exact Quotient.exact (Option.some.inj ((hTout x).symm.trans ((hTle e).trans (hTout y))))
  have hclosed : ∀ x, (∃ z, b₂ z = z ∧ circleSetoid b₁ b₂ (ι x) z) ↔
      ∃ q, a₂ q = q ∧ circleSetoid a₁ a₂ x.1 q := by
    intro x
    constructor
    · rintro ⟨z, hz, e⟩
      by_cases hzr : z ∈ Set.range ι
      · obtain ⟨y, rfl⟩ := hzr
        refine ⟨y.1, by_contra fun hy => ?_, (hclass x y).1 e⟩
        by_cases hyA : A (a₂ y.1)
        · exact hout y hyA (hz.symm ▸ ⟨y, rfl⟩)
        · exact hy (congrArg Subtype.val (hι ((hin y hyA).symm.trans hz)))
      obtain ⟨y, hy, hxy⟩ := hGend z hzr hz _ ((hGle e).symm.trans (hGold x))
      have h₁ : b₂ z ∉ Set.range ι := fun h => hzr (hz ▸ h)
      obtain ⟨hyA, hy'⟩ := hjunction (fun h => hzr ((hb₁r z).1 h)) hy
      have hyz : circleSetoid a₁ a₂ y.1 x.1 := Setoid.symm' _ (Quotient.exact hxy)
      rcases hother y hyA with ⟨y', hy'A, hne', he⟩ | ⟨w, hw, hwf⟩
      · refine absurd ?_ h₁
        have := hcorner y y' hyA hy'A hne' he
        rw [hy', hΨ.invol₁] at this
        rw [this, hΨ.invol₂]
        exact ⟨y', rfl⟩
      · exact ⟨w.1, hwf, Setoid.trans' _ (Setoid.symm' _ hyz)
          (Setoid.trans' _ (circleSetoid_right a₁ a₂ _) (hlift hw))⟩
    · rintro ⟨q, hq, e⟩
      by_cases hqA : A q
      · obtain ⟨y, hy, hqy, hxy⟩ := hTexit ⟨q, hqA⟩ _ ((hTle e).symm.trans (hTout x))
        refine ⟨_, hend y hy _ (Setoid.symm' _ hqy) hq, Setoid.trans' _ (Setoid.symm' _
          (Quotient.exact hxy.symm)) (Setoid.trans' _ (circleSetoid_right b₁ b₂ _)
            (circleSetoid_left b₁ b₂ _))⟩
      · refine ⟨ι ⟨q, hqA⟩, ?_, (hclass x ⟨q, hqA⟩).2 e⟩
        have hqA' : ¬ A (a₂ q) := by rwa [hq]
        rw [hin ⟨q, hqA⟩ hqA']
        exact congrArg ι (Subtype.ext hq)
  exact ⟨hclass, hclosed⟩

/-- **The points off the boundary** of the old surface are those of the new one and of the part. -/
private theorem card_closed [Finite Φ] [Finite Ψ] :
    Nat.card {q : Quotient (circleSetoid b₁ b₂) // ¬ ∃ z, b₂ z = z ∧ Quotient.mk _ z = q} +
        Nat.card {q : Quotient (circleSetoid c₁ c₂) // ¬ ∃ u, c₂ u = u ∧ Quotient.mk _ u = q} =
      Nat.card {q : Quotient (circleSetoid a₁ a₂) //
        ¬ ∃ x, a₂ x = x ∧ Quotient.mk _ x = q} := by
  classical
  obtain ⟨hA₀, hA₁⟩ := S.mem_iff
  obtain ⟨hclass, hclosed⟩ := S.classes_iff
  have hlift := @S.lift
  obtain ⟨hΦ, hΨ, -, -, hc₁, hc₂, hcut, -, -, -, -, -, hfree, -, -, -⟩ := id S
  have hmeet : ∀ q : Quotient (circleSetoid b₁ b₂), (¬ ∃ z, b₂ z = z ∧ Quotient.mk _ z = q) →
      ∃ x, Quotient.mk _ (ι x) = q := by
    intro q hq
    induction q using Quotient.inductionOn with | _ z => ?_
    by_cases hz : z ∈ Set.range ι
    · exact ⟨hz.choose, by rw [hz.choose_spec]⟩
    rcases hfree z hz with e | ⟨x, e⟩
    · exact absurd ⟨z, e, rfl⟩ hq
    · exact ⟨x, Quotient.sound (e ▸ Setoid.symm' _ (circleSetoid_right b₁ b₂ z))⟩
  choose rep hrep using hmeet
  have hdown : ∀ (u : {x // A x}) (v : Φ), (¬ ∃ w, c₂ w = w ∧
      Quotient.mk (circleSetoid c₁ c₂) w = Quotient.mk _ u) → circleSetoid a₁ a₂ u.1 v →
      ∃ hv, circleSetoid c₁ c₂ u ⟨v, hv⟩ := by
    intro u v hu e
    let S : Φ → Prop := fun v => ∃ hv : A v, circleSetoid c₁ c₂ u ⟨v, hv⟩
    have hS₁ : ∀ v, S v → S (a₁ v) := fun v ⟨hv, h⟩ => ⟨(hA₁ v).2 hv, by
      rw [show (⟨a₁ v, _⟩ : {x // A x}) = c₁ ⟨v, hv⟩ from Subtype.ext (hc₁ ⟨v, hv⟩).symm]
      exact Setoid.trans' _ h (circleSetoid_left _ _ _)⟩
    have hS₂ : ∀ v, S v → S (a₂ v) := fun v ⟨hv, h⟩ => by
      have hva : A (a₂ v) := by_contra fun hn =>
        hu ⟨_, hcut ⟨v, hv⟩ hn, Quotient.sound (Setoid.symm' _ h)⟩
      refine ⟨hva, ?_⟩
      rw [show (⟨a₂ v, hva⟩ : {x // A x}) = c₂ ⟨v, hv⟩ from Subtype.ext (hc₂ ⟨v, hv⟩ hva).symm]
      exact Setoid.trans' _ h (circleSetoid_right _ _ _)
    exact Eq.mp (show S u.1 = S v from circleSetoid_le (r := Setoid.ker S)
      (fun x => propext ⟨hS₁ x, fun h => hΦ.invol₁ x ▸ hS₁ _ h⟩)
      (fun x => propext ⟨hS₂ x, fun h => hΦ.invol₂ x ▸ hS₂ _ h⟩) e)
      ⟨u.2, Setoid.refl' _ u⟩
  have hout' : ∀ {q : Quotient (circleSetoid c₁ c₂)},
      (¬ ∃ w, c₂ w = w ∧ Quotient.mk _ w = q) →
      ¬ ∃ w, c₂ w = w ∧ Quotient.mk _ w = Quotient.mk (circleSetoid c₁ c₂) q.out :=
    fun hq => by rwa [Quotient.out_eq]
  rw [← Nat.card_sum]
  refine Nat.card_eq_of_bijective (Sum.elim
    (fun q => ⟨Quotient.mk _ (rep q.1 q.2).1, fun ⟨x, hx, e⟩ => ?_⟩)
    (fun q => ⟨Quotient.mk _ q.1.out.1, fun ⟨x, hx, e⟩ => ?_⟩)) ⟨?_, ?_⟩
  · obtain ⟨z, hz, hzx⟩ := (hclosed _).2 ⟨x, hx, Setoid.symm' _ (Quotient.exact e)⟩
    exact q.2 ⟨z, hz, (Quotient.sound (Setoid.symm' _ hzx)).trans (hrep q.1 q.2)⟩
  · obtain ⟨hxA, h⟩ := hdown _ x (hout' q.2) (Setoid.symm' _ (Quotient.exact e))
    refine hout' q.2 ⟨⟨x, hxA⟩, Subtype.ext ?_, Quotient.sound (Setoid.symm' _ h)⟩
    rw [hc₂ _ (by rwa [hx]), hx]
  · rintro (q | q) (q' | q') e <;>
      have e' := Quotient.exact (congrArg Subtype.val e)
    · refine congrArg Sum.inl (Subtype.ext ?_)
      rw [← hrep q.1 q.2, ← hrep q'.1 q'.2]
      exact Quotient.sound ((hclass _ _).2 e')
    · exact absurd (hdown _ _ (hout' q'.2) (Setoid.symm' _ e')).1 (rep q.1 q.2).2
    · exact absurd (hdown _ _ (hout' q.2) e').1 (rep q'.1 q'.2).2
    · refine congrArg Sum.inr (Subtype.ext ?_)
      rw [← Quotient.out_eq q.1, ← Quotient.out_eq q'.1]
      exact Quotient.sound (hdown _ _ (hout' q.2) e').2
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with | _ x => ?_
    by_cases hx : ∃ y, ¬ A y ∧ circleSetoid a₁ a₂ x y
    · obtain ⟨y, hy, hxy⟩ := hx
      have hyc : ¬ ∃ z, b₂ z = z ∧
          Quotient.mk (circleSetoid b₁ b₂) z = Quotient.mk _ (ι ⟨y, hy⟩) :=
        fun ⟨z, hz, e⟩ => by
          obtain ⟨w, hw, hyw⟩ :=
            (hclosed ⟨y, hy⟩).1 ⟨z, hz, Setoid.symm' _ (Quotient.exact e)⟩
          exact hq ⟨w, hw, Quotient.sound (Setoid.symm' _ (Setoid.trans' _ hxy hyw))⟩
      refine ⟨.inl ⟨_, hyc⟩, Subtype.ext (Quotient.sound ?_)⟩
      exact Setoid.trans' _ ((hclass _ ⟨y, hy⟩).1 (Quotient.exact (hrep _ hyc)))
        (Setoid.symm' _ hxy)
    · have hall : ∀ y, circleSetoid a₁ a₂ x y → A y :=
        fun y h => not_not.1 fun hy => hx ⟨y, hy, h⟩
      have hxc : ¬ ∃ w, c₂ w = w ∧
          Quotient.mk (circleSetoid c₁ c₂) w =
            Quotient.mk _ ⟨x, hall x (Setoid.refl' _ _)⟩ := by
        rintro ⟨w, hw, e⟩
        have hxw : circleSetoid a₁ a₂ x w.1 :=
          Setoid.symm' _ (hlift (Quotient.exact e))
        refine hq ⟨w.1, ?_, Quotient.sound (Setoid.symm' _ hxw)⟩
        rw [← hc₂ w (hall _ (Setoid.trans' _ hxw (circleSetoid_right _ _ _))), hw]
      refine ⟨.inr ⟨_, hxc⟩, Subtype.ext (Quotient.sound ?_)⟩
      exact hlift (Quotient.mk_out _)

/-- **The flags at inner sides** of the old surface are those of the new one and of the part. -/
private theorem card_moved [Finite Φ] [Finite Ψ] :
    Nat.card {x // a₂ x ≠ x} = Nat.card {z // b₂ z ≠ z} + Nat.card {u // c₂ u ≠ u} := by
  classical
  have hne : ∀ {x : {x // ¬ A x}}, A (a₂ x.1) → a₂ x.1 ≠ x.1 := fun {x} hx e => x.2 (e ▸ hx)
  have hjunction := @S.junction
  obtain ⟨hΦ, hΨ, -, -, -, hc₂, hcut, hι, -, -, hin, hout, hfree, -, -, -⟩ := id S
  let φ : Ψ → Option Φ := fun z =>
    if h : z ∈ Set.range ι then some h.choose.1
    else if h : b₂ z ∈ Set.range ι then some (a₂ h.choose.1) else none
  have hφold : ∀ x, φ (ι x) = some x.1 := fun x => by
    have h : ι x ∈ Set.range ι := ⟨x, rfl⟩
    simp only [φ, dif_pos h]
    rw [hι h.choose_spec]
  have hφnew : ∀ x, A (a₂ x.1) → φ (b₂ (ι x)) = some (a₂ x.1) := fun x hx => by
    have h : b₂ (b₂ (ι x)) ∈ Set.range ι := ⟨x, (hΨ.invol₂ _).symm⟩
    simp only [φ, dif_neg (hout x hx), dif_pos h]
    rw [hι (h.choose_spec.trans (hΨ.invol₂ _))]
  have hcases : ∀ z, b₂ z ≠ z → ∃ v, φ z = some v ∧ a₂ v ≠ v ∧ ¬ (A v ∧ A (a₂ v)) ∧
      ((∃ x, z = ι x) ∨ ∃ x : {x // ¬ A x}, A (a₂ x.1) ∧ z = b₂ (ι x)) := by
    intro z hz
    by_cases hzr : z ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hzr
      refine ⟨x.1, hφold x, fun e => ?_, fun e => x.2 e.1, .inl ⟨x, rfl⟩⟩
      by_cases hx : A (a₂ x.1)
      · exact hne hx e
      · exact hz ((hin x hx).trans (congrArg ι (Subtype.ext e)))
    obtain ⟨x, e⟩ := (hfree z hzr).resolve_left hz
    obtain ⟨hx, rfl⟩ := hjunction hzr e.symm
    refine ⟨a₂ x.1, hφnew x hx, fun h => hne hx ?_, fun h => ?_, .inr ⟨x, hx, rfl⟩⟩
    · rw [hΦ.invol₂] at h
      exact h.symm
    · exact x.2 (hΦ.invol₂ x.1 ▸ h.2)
  choose val hval hmov hnin hshape using hcases
  have hval_eq : ∀ {z v} (hz : b₂ z ≠ z), φ z = some v → val z hz = v := fun hz e =>
    Option.some.inj ((hval _ hz).symm.trans e)
  have hinside : ∀ u : {u // c₂ u ≠ u}, A (a₂ u.1.1) := fun u =>
    by_contra fun h => u.2 (hcut u.1 h)
  rw [← Nat.card_sum]
  refine (Nat.card_eq_of_bijective (Sum.elim
    (fun z => (⟨val z.1 z.2, hmov z.1 z.2⟩ : {x // a₂ x ≠ x}))
    fun u => ⟨u.1.1, fun e => u.2 (Subtype.ext ((hc₂ _ (hinside u)).trans e))⟩) ⟨?_, ?_⟩).symm
  · rintro (z | u) (z' | u') e <;> have e' := congrArg Subtype.val e
    · refine congrArg Sum.inl (Subtype.ext ?_)
      change val z.1 z.2 = val z'.1 z'.2 at e'
      rcases hshape z.1 z.2 with ⟨x, hx⟩ | ⟨x, hxA, hx⟩ <;>
        rcases hshape z'.1 z'.2 with ⟨y, hy⟩ | ⟨y, hyA, hy⟩
      · rw [hval_eq z.2 (hx ▸ hφold x), hval_eq z'.2 (hy ▸ hφold y)] at e'
        rw [hx, hy, Subtype.ext e']
      · rw [hval_eq z.2 (hx ▸ hφold x), hval_eq z'.2 (hy ▸ hφnew y hyA)] at e'
        exact absurd (e'.symm ▸ hyA) x.2
      · rw [hval_eq z.2 (hx ▸ hφnew x hxA), hval_eq z'.2 (hy ▸ hφold y)] at e'
        exact absurd (e' ▸ hxA) y.2
      · rw [hval_eq z.2 (hx ▸ hφnew x hxA), hval_eq z'.2 (hy ▸ hφnew y hyA)] at e'
        rw [hx, hy, Subtype.ext (a₂.injective e')]
    · change val z.1 z.2 = u'.1.1 at e'
      exact absurd ⟨e'.symm ▸ u'.1.2, e'.symm ▸ hinside u'⟩ (hnin z.1 z.2)
    · change u.1.1 = val z'.1 z'.2 at e'
      exact absurd ⟨e' ▸ u.1.2, e' ▸ hinside u⟩ (hnin z'.1 z'.2)
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext e'))
  · rintro ⟨v, hv⟩
    by_cases hvA : A v
    · by_cases hvA' : A (a₂ v)
      · exact ⟨.inr ⟨⟨v, hvA⟩, fun e =>
          hv ((hc₂ ⟨v, hvA⟩ hvA').symm.trans (congrArg Subtype.val e))⟩, rfl⟩
      · have hy : A (a₂ (⟨a₂ v, hvA'⟩ : {x // ¬ A x}).1) := by rw [hΦ.invol₂]; exact hvA
        have hz : b₂ (b₂ (ι ⟨a₂ v, hvA'⟩)) ≠ b₂ (ι ⟨a₂ v, hvA'⟩) := fun e =>
          hout _ hy ⟨_, ((hΨ.invol₂ _).symm.trans e)⟩
        exact ⟨.inl ⟨_, hz⟩, Subtype.ext ((hval_eq hz (hφnew _ hy)).trans (hΦ.invol₂ v))⟩
    · have hz : b₂ (ι ⟨v, hvA⟩) ≠ ι ⟨v, hvA⟩ := fun e => by
        by_cases hvA' : A (a₂ v)
        · exact hout ⟨v, hvA⟩ hvA' ⟨_, e.symm⟩
        · exact hv (congrArg Subtype.val (hι ((hin ⟨v, hvA⟩ hvA').symm.trans e)))
      exact ⟨.inl ⟨_, hz⟩, Subtype.ext (hval_eq hz (hφold _))⟩

/-- **The polygons**: one more in the old surface than in the new one and the part together. -/
private theorem card_polygons [Finite Φ] [Finite Ψ] :
    numCircles b₀ b₁ + numCircles c₀ c₁ = numCircles a₀ a₁ + 1 := by
  classical
  obtain ⟨hA₀, hA₁⟩ := S.mem_iff
  obtain ⟨hb₀r, hb₁r⟩ := S.range_iff
  obtain ⟨-, -, -, hc₀, hc₁, -, -, hι, hb₀, hb₁, -, -, -, hface, -, -⟩ := id S
  have eA := FlagMove.numCircles_eq_add (a := a₀) (b := a₁) (K := {x | A x}) hA₀ hA₁
  have eB := FlagMove.numCircles_eq_add (a := b₀) (b := b₁) (K := Set.range ι) hb₀r hb₁r
  have hC : numCircles (a₀.subtypePerm hA₀) (a₁.subtypePerm hA₁) = numCircles c₀ c₁ := by
    rw [show c₀ = a₀.subtypePerm hA₀ from Equiv.ext fun x => Subtype.ext (hc₀ x),
      show c₁ = a₁.subtypePerm hA₁ from Equiv.ext fun x => Subtype.ext (hc₁ x)]
  have hS : numCircles (b₀.subtypePerm hb₀r) (b₁.subtypePerm hb₁r) =
      numCircles (a₀.subtypePerm (FlagMove.apply_mem_compl_iff (K := {x | A x}) hA₀))
        (a₁.subtypePerm (FlagMove.apply_mem_compl_iff (K := {x | A x}) hA₁)) := by
    let b₀' := b₀.subtypePerm hb₀r
    let b₁' := b₁.subtypePerm hb₁r
    let a₀' := a₀.subtypePerm (FlagMove.apply_mem_compl_iff (K := {x | A x}) hA₀)
    let a₁' := a₁.subtypePerm (FlagMove.apply_mem_compl_iff (K := {x | A x}) hA₁)
    let e : ↥({x | A x}ᶜ : Set Φ) ≃ ↥(Set.range ι) := Equiv.ofInjective ι hι
    have he₀ : ∀ x, e (a₀' x) = b₀' (e x) := fun x =>
      Subtype.ext (hb₀ x fun h => x.2 ((hA₀ _).1 h)).symm
    have he₁ : ∀ x, e (a₁' x) = b₁' (e x) := fun x =>
      Subtype.ext (hb₁ x fun h => x.2 ((hA₁ _).1 h)).symm
    refine (Nat.card_congr (Quotient.congr e fun x y =>
      ⟨fun h => NormalSurfaces.circleSetoid_map e he₀ he₁ h,
      fun h => ?_⟩)).symm
    have := NormalSurfaces.circleSetoid_map (a := b₀') (b := b₁') (a' := a₀') (b' := a₁') e.symm
      (fun z => e.injective (by rw [he₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))
      (fun z => e.injective (by rw [he₁, Equiv.apply_symm_apply, Equiv.apply_symm_apply])) h
    simpa using this
  have hone : numCircles (b₀.subtypePerm (FlagMove.apply_mem_compl_iff hb₀r))
      (b₁.subtypePerm (FlagMove.apply_mem_compl_iff hb₁r)) = 1 := by
    obtain ⟨z₀, hz₀, hall⟩ := hface
    rw [numCircles, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun u v => ?_⟩, ⟨Quotient.mk _ ⟨z₀, hz₀⟩⟩⟩
    induction u using Quotient.inductionOn with | _ u => ?_
    induction v using Quotient.inductionOn with | _ v => ?_
    refine Quotient.sound ?_
    show circleSetoid _ _ u v
    rw [FlagMove.circleSetoid_subtypePerm, Setoid.comap_rel]
    exact Setoid.trans' _ (Setoid.symm' _ (hall u.1 u.2)) (hall v.1 v.2)
  omega

end IsPolygonSurgery

/-- **A disc replaced by a polygon.** A surface `b` is a surface `a` off a set `A` of whole
polygons that make a disc, and one further polygon glued where the disc was glued, its corners
joining the ends of these sides that a corner of the disc joins, and lying in the boundary where
the corner reaches it. Then the two have the same Euler characteristic. -/
theorem eulerChar_eq_of_polygon [Finite Φ] [Finite Ψ] {a₀ a₁ a₂ : Perm Φ} {b₀ b₁ b₂ : Perm Ψ}
    (hΦ : IsBorderedSurface a₀ a₁ a₂) (hΨ : IsBorderedSurface b₀ b₁ b₂) {A : Φ → Prop}
    {c₀ c₁ c₂ : Perm {x // A x}} (hc : IsBorderedSurface c₀ c₁ c₂)
    (hc₀ : ∀ x, (c₀ x).1 = a₀ x.1) (hc₁ : ∀ x, (c₁ x).1 = a₁ x.1)
    (hc₂ : ∀ x : {x // A x}, A (a₂ x.1) → (c₂ x).1 = a₂ x.1)
    (hcut : ∀ x : {x // A x}, ¬ A (a₂ x.1) → c₂ x = x)
    (hdisc : eulerChar c₀ c₁ c₂ = 1)
    {ι : {x // ¬ A x} → Ψ} (hι : Function.Injective ι)
    (hb₀ : ∀ x, ∀ hx : ¬ A (a₀ x.1), b₀ (ι x) = ι ⟨a₀ x.1, hx⟩)
    (hb₁ : ∀ x, ∀ hx : ¬ A (a₁ x.1), b₁ (ι x) = ι ⟨a₁ x.1, hx⟩)
    (hin : ∀ x, ∀ hx : ¬ A (a₂ x.1), b₂ (ι x) = ι ⟨a₂ x.1, hx⟩)
    (hout : ∀ x, A (a₂ x.1) → b₂ (ι x) ∉ Set.range ι)
    (hfree : ∀ z ∉ Set.range ι, b₂ z = z ∨ b₂ z ∈ Set.range ι)
    (hface : ∃ z₀ ∉ Set.range ι, ∀ z ∉ Set.range ι, circleSetoid b₀ b₁ z₀ z)
    (hcorner : ∀ x y, ∀ hx : A (a₂ x.1), ∀ hy : A (a₂ y.1), x ≠ y →
      circleSetoid c₁ c₂ ⟨a₂ x.1, hx⟩ ⟨a₂ y.1, hy⟩ → b₁ (b₂ (ι x)) = b₂ (ι y))
    (hend : ∀ x, ∀ hx : A (a₂ x.1), ∀ w : {x // A x}, circleSetoid c₁ c₂ ⟨a₂ x.1, hx⟩ w →
      a₂ w.1 = w.1 → b₂ (b₁ (b₂ (ι x))) = b₁ (b₂ (ι x))) :
    eulerChar b₀ b₁ b₂ = eulerChar a₀ a₁ a₂ := by
  have S : IsPolygonSurgery a₀ a₁ a₂ b₀ b₁ b₂ A c₀ c₁ c₂ ι :=
    ⟨hΦ, hΨ, hc, hc₀, hc₁, hc₂, hcut, hι, hb₀, hb₁, hin, hout, hfree, hface, hcorner, hend⟩
  have hcount := S.card_closed
  have hmoved := S.card_moved
  have hpoly := S.card_polygons
  have e₁ := hΦ.four_mul_eulerChar_eq_closed
  have e₂ := hΨ.four_mul_eulerChar_eq_closed
  have e₃ := hc.four_mul_eulerChar_eq_closed
  rw [hdisc] at e₃
  omega

end NormalSurfaces.Knottedness.IsBorderedSurface
