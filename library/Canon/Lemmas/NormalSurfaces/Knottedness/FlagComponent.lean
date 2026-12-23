/-
One component of a surface given by flags.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.FlagReplace
import Canon.Lemmas.Combinatorics.FlagSurfaceCover

/-!
# Components of flag surfaces

A set of flags closed under the three involutions is a flag surface by itself, and the counts of
the whole are the sums of the counts on the set and off it. So on a surface all of whose components
are spheres each component has Euler characteristic two, and closed cochains are exact.

## Main results

* `NormalSurfaces.FlagMove.eulerChar_eq_add`: Euler characteristics add.
* `NormalSurfaces.FlagMove.IsSpherical.eulerChar_component`: each component is a sphere.
* `NormalSurfaces.FlagMove.IsSpherical.exists_potential`, `exists_potential_int`: closed cochains
  in a finite group or in the integers are exact.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.FlagMove

variable {Φ : Type*} {a b r₀ r₁ r₂ : Perm Φ} {K : Set Φ}

/-- The circles of two involutions on a set closed under both are those of the whole. -/
theorem circleSetoid_subtypePerm (ha : ∀ x, a x ∈ K ↔ x ∈ K) (hb : ∀ x, b x ∈ K ↔ x ∈ K) :
    circleSetoid (a.subtypePerm ha) (b.subtypePerm hb) =
      (circleSetoid a b).comap Subtype.val := by
  refine le_antisymm (circleSetoid_le (fun x => circleSetoid_left a b x.1)
    fun x => circleSetoid_right a b x.1) fun u v h => ?_
  suffices ∀ x y, circleSetoid a b x y → (x ∈ K ↔ y ∈ K) ∧ ∀ (hx : x ∈ K) (hy : y ∈ K),
      circleSetoid (a.subtypePerm ha) (b.subtypePerm hb) ⟨x, hx⟩ ⟨y, hy⟩ from
    (this u.1 v.1 h).2 u.2 v.2
  intro x y hxy
  induction hxy with
  | rel p q e =>
    rcases e with rfl | rfl
    · exact ⟨(ha p).symm, fun hx _ => circleSetoid_left (a.subtypePerm ha) (b.subtypePerm hb)
        ⟨p, hx⟩⟩
    · exact ⟨(hb p).symm, fun hx _ => circleSetoid_right (a.subtypePerm ha) (b.subtypePerm hb)
        ⟨p, hx⟩⟩
  | refl p => exact ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩
  | symm p q _ ih => exact ⟨ih.1.symm, fun hx hy => Setoid.symm' _ (ih.2 hy hx)⟩
  | trans p q r _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hx hy =>
      Setoid.trans' _ (ih.2 hx (ih.1.1 hx)) (ih'.2 (ih.1.1 hx) hy)⟩

/-- Closed sets are closed off themselves. -/
theorem apply_mem_compl_iff (ha : ∀ x, a x ∈ K ↔ x ∈ K) (x : Φ) : a x ∈ Kᶜ ↔ x ∈ Kᶜ :=
  not_congr (ha x)

/-- The circles on a closed set and off it make up all of them. -/
theorem numCircles_eq_add [Finite Φ] (ha : ∀ x, a x ∈ K ↔ x ∈ K) (hb : ∀ x, b x ∈ K ↔ x ∈ K) :
    numCircles a b = numCircles (a.subtypePerm ha) (b.subtypePerm hb) +
      numCircles (a.subtypePerm (apply_mem_compl_iff ha))
        (b.subtypePerm (apply_mem_compl_iff hb)) := by
  have hle : circleSetoid a b ≤ Setoid.ker fun x => x ∈ K :=
    circleSetoid_le (fun x => propext (ha x).symm) fun x => propext (hb x).symm
  rw [numCircles, NormalSurfaces.card_quotient_eq_add_of_isSaturated _ (K := K)
    fun x y e hx => cast (hle e) hx]
  simp only [numCircles, circleSetoid_subtypePerm]

/-- The flags of a closed set are a flag surface. -/
theorem isFlagSurface_subtypePerm (h : IsFlagSurface r₀ r₁ r₂) (h₀ : ∀ x, r₀ x ∈ K ↔ x ∈ K)
    (h₁ : ∀ x, r₁ x ∈ K ↔ x ∈ K) (h₂ : ∀ x, r₂ x ∈ K ↔ x ∈ K) :
    IsFlagSurface (r₀.subtypePerm h₀) (r₁.subtypePerm h₁) (r₂.subtypePerm h₂) where
  invol₀ _ := Subtype.ext (h.invol₀ _)
  invol₁ _ := Subtype.ext (h.invol₁ _)
  invol₂ _ := Subtype.ext (h.invol₂ _)
  ne₀ _ e := h.ne₀ _ (congrArg Subtype.val e)
  ne₁ _ e := h.ne₁ _ (congrArg Subtype.val e)
  ne₂ _ e := h.ne₂ _ (congrArg Subtype.val e)
  comm _ := Subtype.ext (h.comm _)
  ne₀₂ _ e := h.ne₀₂ _ (congrArg Subtype.val e)

/-- Euler characteristics on a closed set and off it add up. -/
theorem eulerChar_eq_add [Finite Φ] (h₀ : ∀ x, r₀ x ∈ K ↔ x ∈ K) (h₁ : ∀ x, r₁ x ∈ K ↔ x ∈ K)
    (h₂ : ∀ x, r₂ x ∈ K ↔ x ∈ K) :
    eulerChar r₀ r₁ r₂ =
      eulerChar (r₀.subtypePerm h₀) (r₁.subtypePerm h₁) (r₂.subtypePerm h₂) +
        eulerChar (r₀.subtypePerm (apply_mem_compl_iff h₀))
          (r₁.subtypePerm (apply_mem_compl_iff h₁)) (r₂.subtypePerm (apply_mem_compl_iff h₂)) := by
  simp only [eulerChar, numCircles_eq_add h₁ h₂, numCircles_eq_add h₀ h₂, numCircles_eq_add h₀ h₁]
  push_cast
  ring

/-- The classes of flags of a closed set are those of the whole. -/
theorem flagSetoid_subtypePerm (h₀ : ∀ x, r₀ x ∈ K ↔ x ∈ K) (h₁ : ∀ x, r₁ x ∈ K ↔ x ∈ K)
    (h₂ : ∀ x, r₂ x ∈ K ↔ x ∈ K) :
    flagSetoid (r₀.subtypePerm h₀) (r₁.subtypePerm h₁) (r₂.subtypePerm h₂) =
      (flagSetoid r₀ r₁ r₂).comap Subtype.val := by
  set t := flagSetoid (r₀.subtypePerm h₀) (r₁.subtypePerm h₁) (r₂.subtypePerm h₂)
  refine le_antisymm (flagSetoid_le (fun x => flagSetoid_apply₀ r₀ r₁ r₂ x.1)
    (fun x => flagSetoid_apply₁ r₀ r₁ r₂ x.1) fun x => flagSetoid_apply₂ r₀ r₁ r₂ x.1)
    fun u v e => ?_
  let R : Setoid Φ :=
    { r := fun x y => (x ∈ K ↔ y ∈ K) ∧ ∀ hx hy, t ⟨x, hx⟩ ⟨y, hy⟩
      iseqv :=
        ⟨fun x => ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩,
          fun h => ⟨h.1.symm, fun hx hy => Setoid.symm' _ (h.2 hy hx)⟩,
          fun h h' => ⟨h.1.trans h'.1, fun hx hy =>
            Setoid.trans' _ (h.2 hx (h.1.1 hx)) (h'.2 (h.1.1 hx) hy)⟩⟩ }
  have hle : flagSetoid r₀ r₁ r₂ ≤ R := flagSetoid_le
    (fun x => ⟨(h₀ x).symm, fun hx _ => flagSetoid_apply₀ _ _ _ (⟨x, hx⟩ : K)⟩)
    (fun x => ⟨(h₁ x).symm, fun hx _ => flagSetoid_apply₁ _ _ _ (⟨x, hx⟩ : K)⟩)
    (fun x => ⟨(h₂ x).symm, fun hx _ => flagSetoid_apply₂ _ _ _ (⟨x, hx⟩ : K)⟩)
  exact (hle e).2 u.2 v.2

/-- A class of flags is closed under each involution. -/
theorem apply_mem_class_iff {r : Perm Φ} (h : ∀ x, flagSetoid r₀ r₁ r₂ x (r x)) (φ₀ x : Φ) :
    r x ∈ {y | flagSetoid r₀ r₁ r₂ φ₀ y} ↔ x ∈ {y | flagSetoid r₀ r₁ r₂ φ₀ y} :=
  ⟨fun e => Setoid.trans' _ e (Setoid.symm' _ (h x)), fun e => Setoid.trans' _ e (h x)⟩

/-- The flags of one class. -/
abbrev Component (r₀ r₁ r₂ : Perm Φ) (φ₀ : Φ) : Set Φ := {y | flagSetoid r₀ r₁ r₂ φ₀ y}

/-- The change of the end on one class. -/
def componentPerm₀ (r₀ r₁ r₂ : Perm Φ) (φ₀ : Φ) : Perm (Component r₀ r₁ r₂ φ₀) :=
  r₀.subtypePerm (apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ r₂) φ₀)

/-- The change of the side on one class. -/
def componentPerm₁ (r₀ r₁ r₂ : Perm Φ) (φ₀ : Φ) : Perm (Component r₀ r₁ r₂ φ₀) :=
  r₁.subtypePerm (apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ r₂) φ₀)

/-- The change of the polygon on one class. -/
def componentPerm₂ (r₀ r₁ r₂ : Perm Φ) (φ₀ : Φ) : Perm (Component r₀ r₁ r₂ φ₀) :=
  r₂.subtypePerm (apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ r₂) φ₀)

/-- A class is connected. -/
theorem isConnected_component (r₀ r₁ r₂ : Perm Φ) (φ₀ : Φ) :
    IsConnected (componentPerm₀ r₀ r₁ r₂ φ₀) (componentPerm₁ r₀ r₁ r₂ φ₀)
      (componentPerm₂ r₀ r₁ r₂ φ₀) := fun u v => by
  unfold componentPerm₀ componentPerm₁ componentPerm₂
  rw [flagSetoid_subtypePerm]
  exact Setoid.trans' (flagSetoid r₀ r₁ r₂) (Setoid.symm' _ u.2) v.2

/-- One class of a flag surface is a flag surface. -/
theorem isFlagSurface_component (h : IsFlagSurface r₀ r₁ r₂) (φ₀ : Φ) :
    IsFlagSurface (componentPerm₀ r₀ r₁ r₂ φ₀) (componentPerm₁ r₀ r₁ r₂ φ₀)
      (componentPerm₂ r₀ r₁ r₂ φ₀) :=
  isFlagSurface_subtypePerm h _ _ _

/-- **Each component of a spherical surface is a sphere.** -/
theorem IsSpherical.eulerChar_component [Finite Φ] (h : IsFlagSurface r₀ r₁ r₂)
    (hs : IsSpherical r₀ r₁ r₂) (φ₀ : Φ) :
    eulerChar (componentPerm₀ r₀ r₁ r₂ φ₀) (componentPerm₁ r₀ r₁ r₂ φ₀)
      (componentPerm₂ r₀ r₁ r₂ φ₀) = 2 := by
  have hadd := eulerChar_eq_add (apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ r₂) φ₀)
    (apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ r₂) φ₀)
    (apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ r₂) φ₀)
  have hrest := defect_nonneg (isFlagSurface_subtypePerm h
    (apply_mem_compl_iff (apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ r₂) φ₀))
    (apply_mem_compl_iff (apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ r₂) φ₀))
    (apply_mem_compl_iff (apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ r₂) φ₀)))
  have hle := (isFlagSurface_component h φ₀).eulerChar_le_two
    (isConnected_component r₀ r₁ r₂ φ₀)
  have hcard := NormalSurfaces.card_quotient_eq_add_of_isSaturated (flagSetoid r₀ r₁ r₂)
    (K := Component r₀ r₁ r₂ φ₀)
    fun x y e hx => Setoid.trans' (flagSetoid r₀ r₁ r₂) hx e
  have hone : Nat.card (Quotient ((flagSetoid r₀ r₁ r₂).comap
      (Subtype.val : Component r₀ r₁ r₂ φ₀ → Φ))) = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩,
      ⟨Quotient.mk _ ⟨φ₀, (flagSetoid r₀ r₁ r₂).refl' φ₀⟩⟩⟩
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    rename_i x y
    exact Quotient.sound (Setoid.trans' (flagSetoid r₀ r₁ r₂)
      (Setoid.symm' (flagSetoid r₀ r₁ r₂) x.2) y.2)
  unfold IsSpherical defect at hs
  unfold defect at hrest
  rw [flagSetoid_subtypePerm] at hrest
  rw [hadd, hcard, hone] at hs
  unfold componentPerm₀ componentPerm₁ componentPerm₂ at hle ⊢
  omega

/-- A cochain is exact when it is on each class. -/
theorem isExact_of_component {G : Type*} [AddCommGroup G] {c : Φ → G}
    (key : ∀ φ₀ : Φ, IsExact (componentPerm₀ r₀ r₁ r₂ φ₀) (componentPerm₁ r₀ r₁ r₂ φ₀)
      (componentPerm₂ r₀ r₁ r₂ φ₀) fun x => c x.1) :
    IsExact r₀ r₁ r₂ c := by
  set s := flagSetoid r₀ r₁ r₂
  choose P hP₁ hP₂ hP₀ using key
  let pot : Φ → G := fun x =>
    P (Quotient.mk s x).out ⟨x, Quotient.mk_out (s := s) x⟩
  have hpot : ∀ (φ₀ x : Φ), φ₀ = (Quotient.mk s x).out → ∀ hx, pot x = P φ₀ ⟨x, hx⟩ := by
    rintro _ x rfl hx
    rfl
  have hrep : ∀ {r : Perm Φ}, (∀ x, s x (r x)) → ∀ x,
      (Quotient.mk s x).out = (Quotient.mk s (r x)).out := fun hr x => by
    rw [Quotient.sound (hr x)]
  refine ⟨pot, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have hx := Quotient.mk_out (s := s) x
    rw [hpot _ x rfl hx, hpot _ _ (hrep (flagSetoid_apply₁ r₀ r₁ r₂) x)
      (Setoid.trans' _ hx (flagSetoid_apply₁ r₀ r₁ r₂ x))]
    exact hP₁ _ ⟨x, hx⟩
  · have hx := Quotient.mk_out (s := s) x
    rw [hpot _ x rfl hx, hpot _ _ (hrep (flagSetoid_apply₂ r₀ r₁ r₂) x)
      (Setoid.trans' _ hx (flagSetoid_apply₂ r₀ r₁ r₂ x))]
    exact hP₂ _ ⟨x, hx⟩
  · have hx := Quotient.mk_out (s := s) x
    rw [hpot _ x rfl hx, hpot _ _ (hrep (flagSetoid_apply₀ r₀ r₁ r₂) x)
      (Setoid.trans' _ hx (flagSetoid_apply₀ r₀ r₁ r₂ x))]
    exact hP₀ _ ⟨x, hx⟩

/-- A closed cochain is closed on each class. -/
theorem isClosed_component {G : Type*} [AddCommGroup G] {c : Φ → G}
    (hcl : FlagSurface.IsClosed r₀ r₁ c) (φ₀ : Φ) :
    FlagSurface.IsClosed (componentPerm₀ r₀ r₁ r₂ φ₀) (componentPerm₁ r₀ r₁ r₂ φ₀)
      fun x => c x.1 := by
  intro x t t' e
  refine hcl x.1 t t' ?_
  have hle : circleSetoid (liftPerm (componentPerm₀ r₀ r₁ r₂ φ₀) fun y => c y.1)
      (liftPerm (componentPerm₁ r₀ r₁ r₂ φ₀) (0 : Component r₀ r₁ r₂ φ₀ → G)) ≤
      (circleSetoid (liftPerm r₀ c) (liftPerm r₁ (0 : Φ → G))).comap
        fun y : Component r₀ r₁ r₂ φ₀ × G => (y.1.1, y.2) :=
    circleSetoid_le (fun y => circleSetoid_left (liftPerm r₀ c) (liftPerm r₁ 0) (y.1.1, y.2))
      fun y => circleSetoid_right (liftPerm r₀ c) (liftPerm r₁ 0) (y.1.1, y.2)
  exact hle e

/-- **Closed cochains on a spherical surface are exact.** -/
theorem IsSpherical.exists_potential [Finite Φ] {G : Type*} [AddCommGroup G] [Finite G]
    (h : IsFlagSurface r₀ r₁ r₂) (hs : IsSpherical r₀ r₁ r₂) {c : Φ → G}
    (hc : IsCochain r₀ r₂ c) (hcl : FlagSurface.IsClosed r₀ r₁ c) : IsExact r₀ r₁ r₂ c :=
  isExact_of_component fun φ₀ => isExact_of_eulerChar_eq_two (isFlagSurface_component h φ₀)
    (isConnected_component r₀ r₁ r₂ φ₀) ⟨fun x => hc.apply₀ x.1, fun x => hc.apply₂ x.1⟩
    (isClosed_component hcl φ₀) (hs.eulerChar_component h φ₀)

/-- **Closed integral cochains on a spherical surface are exact.** -/
theorem IsSpherical.exists_potential_int [Finite Φ] (h : IsFlagSurface r₀ r₁ r₂)
    (hs : IsSpherical r₀ r₁ r₂) {c : Φ → ℤ} (hc : IsCochain r₀ r₂ c)
    (hcl : FlagSurface.IsClosed r₀ r₁ c) : IsExact r₀ r₁ r₂ c :=
  isExact_of_component fun φ₀ => isExact_int_of_one_le_eulerChar (isFlagSurface_component h φ₀)
    (isConnected_component r₀ r₁ r₂ φ₀) ⟨fun x => hc.apply₀ x.1, fun x => hc.apply₂ x.1⟩
    (isClosed_component hcl φ₀) (by rw [hs.eulerChar_component h φ₀]; norm_num)

end NormalSurfaces.FlagMove
