/-
A disc cut along a simple closed path in its interior.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Glue

/-!
# A disc cut along a closed path

A simple closed path of sides off the boundary cuts a disc into two parts: a disc and an annulus
that holds the boundary.

## Main definitions

* `LowDimensionalTopology.Matching.IsCutCycle`: the flags of a simple closed path off the boundary.
* `LowDimensionalTopology.Matching.IsCutCycle.cut`: the change of the polygon that stops at the path.

## Main results

* `LowDimensionalTopology.Matching.IsCutCycle.exists_inner`: **the two parts**.
* `LowDimensionalTopology.Matching.IsCutCycle.exists_piece`: the inner part as a piece.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness NormalSurfaces.FlagMove

variable {Φ : Type*} {r₀ r₁ r₂ : Perm Φ} {M : Set Φ}

/-- The flags of a simple closed path of sides off the boundary. -/
structure IsCutCycle (r₀ r₁ r₂ : Perm Φ) (M : Set Φ) : Prop where
  /-- The other end of a side of the path. -/
  apply₀ : ∀ x ∈ M, r₀ x ∈ M
  /-- The other polygon at a side of the path. -/
  apply₂ : ∀ x ∈ M, r₂ x ∈ M
  /-- The points of the path are off the boundary. -/
  interior : ∀ x ∈ M, ∀ y, circleSetoid r₁ r₂ x y → r₂ y ≠ y
  /-- Two sides of the path meet at each of its points. -/
  card_point : ∀ x ∈ M, Nat.card {y // y ∈ M ∧ circleSetoid r₁ r₂ x y} = 4
  /-- The path is one. -/
  connected : ∀ x ∈ M, ∀ y ∈ M, Relation.EqvGen
    (fun a b => a ∈ M ∧ b ∈ M ∧ (b = r₀ a ∨ b = r₂ a ∨ circleSetoid r₁ r₂ a b)) x y

namespace IsCutCycle

open scoped Classical in
/-- The change of the polygon, stopped at the path. -/
noncomputable def cut (hC : IsCutCycle r₀ r₁ r₂ M) (h : IsBorderedSurface r₀ r₁ r₂) : Perm Φ :=
  Function.Involutive.toPerm (fun x => if x ∈ M then x else r₂ x) fun x => by
    by_cases hx : x ∈ M
    · simp [hx]
    · have : r₂ x ∉ M := fun hx' => hx (h.invol₂ x ▸ hC.apply₂ _ hx')
      simp [hx, this, h.invol₂]

variable (hC : IsCutCycle r₀ r₁ r₂ M) (h : IsBorderedSurface r₀ r₁ r₂)

/-- The stopped change at a flag of the path. -/
theorem cut_of_mem {x : Φ} (hx : x ∈ M) : hC.cut h x = x := by
  classical
  exact if_pos hx

/-- The stopped change off the path. -/
theorem cut_of_notMem {x : Φ} (hx : x ∉ M) : hC.cut h x = r₂ x := by
  classical
  exact if_neg hx

include hC h in
/-- A flag of the path with its other polygon and other end. -/
theorem apply₀_mem_iff (x : Φ) : r₀ x ∈ M ↔ x ∈ M :=
  ⟨fun hx => h.invol₀ x ▸ hC.apply₀ _ hx, hC.apply₀ x⟩

/-- The surface cut along the path. -/
theorem isBorderedSurface_cut : IsBorderedSurface r₀ r₁ (hC.cut h) where
  invol₀ := h.invol₀
  invol₁ := h.invol₁
  invol₂ := Function.Involutive.toPerm_involutive _
  ne₀ := h.ne₀
  ne₁ := h.ne₁
  comm x := by
    by_cases hx : x ∈ M
    · rw [hC.cut_of_mem h hx, hC.cut_of_mem h (hC.apply₀ x hx)]
    · rw [hC.cut_of_notMem h hx, hC.cut_of_notMem h (mt (hC.apply₀_mem_iff h x).1 hx), h.comm]
  ne₀₂ x := by
    by_cases hx : x ∈ M
    · rw [hC.cut_of_mem h hx]
      exact h.ne₀ x
    · rw [hC.cut_of_notMem h hx]
      exact h.ne₀₂ x

/-- A fixed flag is off the path. -/
theorem notMem_of_fixed {x : Φ} (hC : IsCutCycle r₀ r₁ r₂ M) (hx : r₂ x = x) : x ∉ M := fun hM =>
  hC.interior x hM x (Setoid.refl' _ _) hx

/-- The points after the cut refine those before. -/
theorem circle_cut_le : circleSetoid r₁ (hC.cut h) ≤ circleSetoid r₁ r₂ :=
  circleSetoid_le (circleSetoid_left r₁ r₂) fun x => by
    by_cases hx : x ∈ M
    · rw [hC.cut_of_mem h hx]
    · rw [hC.cut_of_notMem h hx]
      exact circleSetoid_right r₁ r₂ x

/-- The boundary of the cut at a point of the path is on the path. -/
theorem mem_of_cut_fixed {x z : Φ} (hx : x ∈ M) (hxz : circleSetoid r₁ r₂ x z)
    (hz : hC.cut h z = z) : z ∈ M := by
  by_contra hzM
  rw [hC.cut_of_notMem h hzM] at hz
  exact hC.interior x hx z hxz hz

/-- **The two corners of the cut at a point of the path.** Their four flags are all the flags of
the path at the point. -/
theorem exists_corner [Finite Φ] {x : Φ} (hx : x ∈ M) :
    ∃ y ∈ M, circleSetoid r₁ (hC.cut h) x y ∧ circleSetoid r₁ (hC.cut h) (r₂ x) (r₂ y) ∧
      ∀ z ∈ M, circleSetoid r₁ r₂ x z → z = x ∨ z = r₂ x ∨ z = y ∨ z = r₂ y := by
  classical
  have := Fintype.ofFinite Φ
  set s := hC.cut h
  have hs : IsBorderedSurface r₀ r₁ s := hC.isBorderedSurface_cut h
  have hle := hC.circle_cut_le h
  have hcard := hC.card_point x hx
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  obtain ⟨y, ⟨hyx, hsy, hxy⟩, huniq⟩ :=
    existsUnique_other_fixed h.invol₁ h.ne₁ hs.invol₂ (hC.cut_of_mem h hx)
  have hyM := hC.mem_of_cut_fixed h hx (hle hxy) hsy
  have honly : ∀ z, z ∈ M → circleSetoid r₁ s x z → z = x ∨ z = y := fun z hz hxz => by
    by_cases e : z = x
    · exact Or.inl e
    · exact Or.inr (huniq z ⟨e, hC.cut_of_mem h hz, hxz⟩)
  have hr₂x : r₂ x ≠ x := fun e => hC.notMem_of_fixed e hx
  have hne2 : ¬ circleSetoid r₁ s x (r₂ x) := fun hx2 => by
    have hy : y = r₂ x := ((honly _ (hC.apply₂ x hx) hx2).resolve_left hr₂x).symm
    have hpair : ∀ z, z ∈ M → circleSetoid r₁ s x z → circleSetoid r₁ s x (r₂ z) := fun z hz e => by
      rcases honly z hz e with rfl | rfl
      · exact hx2
      · rw [hy, h.invol₂]
    have hclosed : circleSetoid r₁ r₂ ≤ Setoid.ker fun z => circleSetoid r₁ s x z := by
      refine circleSetoid_le (fun z => ?_) fun z => ?_
      · exact propext ⟨fun e => Setoid.trans' _ e (circleSetoid_left _ _ z),
          fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left _ _ z))⟩
      by_cases hz : z ∈ M
      · exact propext ⟨hpair z hz, fun e => h.invol₂ z ▸ hpair _ (hC.apply₂ z hz) e⟩
      · have hstep : circleSetoid r₁ s z (s z) := circleSetoid_right r₁ s z
        rw [show s z = r₂ z from hC.cut_of_notMem h hz] at hstep
        exact propext ⟨fun e => Setoid.trans' _ e hstep,
          fun e => Setoid.trans' _ e (Setoid.symm' _ hstep)⟩
    have hsub : (Finset.univ.filter fun z => z ∈ M ∧ circleSetoid r₁ r₂ x z) ⊆ {x, y} :=
      fun z hz => by
        obtain ⟨hzM, hxz⟩ := (Finset.mem_filter.1 hz).2
        simpa using honly z hzM ((Iff.of_eq (hclosed hxz)).1 (Setoid.refl' _ _))
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hy2 : y ≠ r₂ x := fun e => hne2 (e ▸ hxy)
  have hr₂y : r₂ y ≠ y := fun e => hC.notMem_of_fixed e hyM
  have hxy₂ : x ≠ r₂ y := fun e => hy2 (by rw [e, h.invol₂])
  have hfour : (Finset.univ.filter fun z => z ∈ M ∧ circleSetoid r₁ r₂ x z) =
      {x, r₂ x, y, r₂ y} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨hx, Setoid.refl' _ _⟩
      · exact ⟨hC.apply₂ x hx, circleSetoid_right _ _ x⟩
      · exact ⟨hyM, hle hxy⟩
      · exact ⟨hC.apply₂ y hyM, Setoid.trans' _ (hle hxy) (circleSetoid_right _ _ y)⟩
    · rw [hcard, Finset.card_eq_four.2 ⟨_, _, _, _, hr₂x.symm, hyx.symm, hxy₂, hy2.symm,
        fun e => hyx (r₂.injective e).symm, hr₂y.symm, rfl⟩]
  obtain ⟨w, ⟨hwx, hw, hxw⟩, -⟩ := existsUnique_other_fixed h.invol₁ h.ne₁ hs.invol₂
    (hC.cut_of_mem h (hC.apply₂ x hx))
  have hxw' : circleSetoid r₁ r₂ x w := Setoid.trans' _ (circleSetoid_right _ _ x) (hle hxw)
  have hwM := hC.mem_of_cut_fixed h hx hxw' hw
  have hall : ∀ z ∈ M, circleSetoid r₁ r₂ x z → z = x ∨ z = r₂ x ∨ z = y ∨ z = r₂ y := by
    intro z hz hxz
    have : z ∈ Finset.univ.filter fun z => z ∈ M ∧ circleSetoid r₁ r₂ x z :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hz, hxz⟩
    simpa [hfour] using this
  refine ⟨y, hyM, hxy, ?_, hall⟩
  rcases hall w hwM hxw' with rfl | rfl | rfl | rfl
  · exact absurd (Setoid.symm' _ hxw) hne2
  · exact absurd rfl hwx
  · exact absurd (Setoid.trans' _ hxy (Setoid.symm' _ hxw)) hne2
  · exact hxw

include hC h in
/-- As many sides as points on the path. -/
theorem card_sides_eq_points [Finite Φ] :
    Nat.card {q : MeetingClasses r₀ r₂ M //
        ∀ y, r₂ y = y → Quotient.mk (circleSetoid r₀ r₂) y ≠ q.1} =
      Nat.card {q : MeetingClasses r₁ r₂ M //
        ∀ y, r₂ y = y → Quotient.mk (circleSetoid r₁ r₂) y ≠ q.1} := by
  classical
  have := Fintype.ofFinite Φ
  have key : ∀ (a : Perm Φ), (∀ x ∈ M, ∀ y, circleSetoid a r₂ x y → r₂ y ≠ y) →
      (∀ x ∈ M, Nat.card {y // y ∈ M ∧ circleSetoid a r₂ x y} = 4) →
      4 * Nat.card {q : MeetingClasses a r₂ M //
        ∀ y, r₂ y = y → Quotient.mk (circleSetoid a r₂) y ≠ q.1} = Nat.card M := by
    intro a hint h4
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun q => by
      obtain ⟨x, hx, e⟩ := q.2
      exact fun y hy e' => hint x hx y (Quotient.exact (e.trans e'.symm)) hy)]
    rw [mul_comm, ← Nat.card_fin 4, ← Nat.card_prod]
    refine Nat.card_congr (Equiv.trans ?_ (Equiv.sigmaFiberEquiv fun x : M =>
      (⟨Quotient.mk _ x.1, x.1, x.2, rfl⟩ : MeetingClasses a r₂ M)))
    refine (Equiv.sigmaEquivProd _ _).symm.trans (Equiv.sigmaCongrRight fun q => ?_)
    refine Nonempty.some (Finite.card_eq.1 ?_)
    obtain ⟨_, x, hx, rfl⟩ := q
    rw [Nat.card_fin, ← h4 x hx]
    exact Nat.card_congr
      { toFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext (Quotient.sound (Setoid.symm' _ y.2.2))⟩
        invFun := fun y => ⟨y.1.1, y.1.2,
          Setoid.symm' _ (Quotient.exact (congrArg Subtype.val y.2))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hside : ∀ x ∈ M, ∀ y, circleSetoid r₀ r₂ x y →
      y = x ∨ y = r₀ x ∨ y = r₂ x ∨ y = r₀ (r₂ x) := fun x hx y hxy => by
    let F : Finset Φ := {x, r₀ x, r₂ x, r₀ (r₂ x)}
    have hmem : ∀ z ∈ F, r₀ z ∈ F ∧ r₂ z ∈ F := fun z hz => by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl <;> simp [h.invol₀, h.invol₂, h.comm]
    have := circleSetoid_le (r := Setoid.ker fun z => z ∈ F)
      (fun z => propext ⟨fun e => (hmem z e).1, fun e => h.invol₀ z ▸ (hmem _ e).1⟩)
      (fun z => propext ⟨fun e => (hmem z e).2, fun e => h.invol₂ z ▸ (hmem _ e).2⟩) hxy
    simpa [F] using (Iff.of_eq this).1 (by simp [F])
  have hne : ∀ x ∈ M, r₂ x ≠ x := fun x hx e => hC.notMem_of_fixed e hx
  have h₀ := key r₀ (fun x hx y hxy e => by
    have hy : y ∈ M := by
      rcases hside x hx y hxy with rfl | rfl | rfl | rfl
      exacts [hx, hC.apply₀ _ hx, hC.apply₂ _ hx, hC.apply₀ _ (hC.apply₂ _ hx)]
    exact hne y hy e) fun x hx => by
    have : (Finset.univ.filter fun y => y ∈ M ∧ circleSetoid r₀ r₂ x y) =
        {x, r₀ x, r₂ x, r₀ (r₂ x)} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun e => hside x hx y e.2, ?_⟩
      rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hx, Setoid.refl' _ _⟩
      · exact ⟨hC.apply₀ _ hx, circleSetoid_left _ _ x⟩
      · exact ⟨hC.apply₂ _ hx, circleSetoid_right _ _ x⟩
      · exact ⟨hC.apply₀ _ (hC.apply₂ _ hx),
          Setoid.trans' _ (circleSetoid_right _ _ x) (circleSetoid_left _ _ _)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, this, Finset.card_eq_four.2]
    refine ⟨_, _, _, _, (h.ne₀ x).symm, (hne x hx).symm, fun e => h.ne₀₂ x ?_, h.ne₀₂ x,
      fun e => hne x hx (r₀.injective e).symm, (h.ne₀ _).symm, rfl⟩
    conv_lhs => rw [e, h.invol₀]
  have h₁ := key r₁ hC.interior hC.card_point
  omega

/-- Cutting along the path keeps the Euler characteristic. -/
theorem eulerChar_cut [Finite Φ] : eulerChar r₀ r₁ (hC.cut h) = eulerChar r₀ r₁ r₂ := by
  have hs := hC.isBorderedSurface_cut h
  have hne : ∀ x ∈ M, r₂ x ≠ x := fun x hx e => hC.notMem_of_fixed e hx
  have h₁ := numCircles_cut_add_of_fixed h.invol₁ h.ne₁ h.invol₂ hne hs.invol₂
    (fun x hx => hC.cut_of_mem h hx) fun x hx => hC.cut_of_notMem h hx
  have h₀ := numCircles_cut_add_of_fixed h.invol₀ h.ne₀ h.invol₂ hne hs.invol₂
    (fun x hx => hC.cut_of_mem h hx) fun x hx => hC.cut_of_notMem h hx
  have := hC.card_sides_eq_points h
  simp only [eulerChar]
  omega

/-- **A disc cut along a simple closed path falls into two parts.** The part of every flag in the
boundary is one annulus, the other part is a disc, and every side of the path has the disc on one
side and the annulus on the other. -/
theorem exists_inner [Finite Φ] (hc : IsConnected r₀ r₁ r₂) (hχ : eulerChar r₀ r₁ r₂ = 1)
    {φ₀ : Φ} (hφ₀ : r₂ φ₀ = φ₀) {m : Φ} (hm : m ∈ M) :
    ∃ x ∈ M, (∀ z, z ∈ Component r₀ r₁ (hC.cut h) x ↔ z ∉ Component r₀ r₁ (hC.cut h) φ₀) ∧
      eulerChar (componentPerm₀ r₀ r₁ (hC.cut h) x) (componentPerm₁ r₀ r₁ (hC.cut h) x)
        (componentPerm₂ r₀ r₁ (hC.cut h) x) = 1 ∧
      eulerChar (componentPerm₀ r₀ r₁ (hC.cut h) φ₀) (componentPerm₁ r₀ r₁ (hC.cut h) φ₀)
        (componentPerm₂ r₀ r₁ (hC.cut h) φ₀) = 0 ∧
      (∀ z, r₂ z = z → z ∈ Component r₀ r₁ (hC.cut h) φ₀) ∧
      ∀ z ∈ M, (z ∈ Component r₀ r₁ (hC.cut h) x ↔ r₂ z ∉ Component r₀ r₁ (hC.cut h) x) := by
  classical
  set s := hC.cut h
  have hs : IsBorderedSurface r₀ r₁ s := hC.isBorderedSurface_cut h
  set T := flagSetoid r₀ r₁ s
  have hfixM : ∀ z, r₂ z = z → z ∉ M := fun z hz => hC.notMem_of_fixed hz
  have hfix : ∀ z, r₂ z = z → s z = z := fun z hz => by
    rw [show s z = r₂ z from hC.cut_of_notMem h (hfixM z hz), hz]
  have hM : ∀ z ∈ M, s z = z := fun z hz => hC.cut_of_mem h hz
  have hbd : ∀ z, ∃ w, w ∈ M ∧ T z w := by
    intro z
    by_contra hno
    push Not at hno
    have hle : flagSetoid r₀ r₁ r₂ ≤ Setoid.ker fun w => T z w := by
      refine flagSetoid_le (fun w => ?_) (fun w => ?_) fun w => ?_
      · exact propext ⟨fun e => Setoid.trans' _ e (flagSetoid_apply₀ _ _ _ w),
          fun e => Setoid.trans' _ e (Setoid.symm' _ (flagSetoid_apply₀ _ _ _ w))⟩
      · exact propext ⟨fun e => Setoid.trans' _ e (flagSetoid_apply₁ _ _ _ w),
          fun e => Setoid.trans' _ e (Setoid.symm' _ (flagSetoid_apply₁ _ _ _ w))⟩
      · by_cases hw : w ∈ M
        · exact propext ⟨fun e => absurd e (hno w hw), fun e => absurd e (hno _ (hC.apply₂ w hw))⟩
        · have hstep : T w (s w) := flagSetoid_apply₂ _ _ _ w
          rw [show s w = r₂ w from hC.cut_of_notMem h hw] at hstep
          exact propext ⟨fun e => Setoid.trans' _ e hstep,
            fun e => Setoid.trans' _ e (Setoid.symm' _ hstep)⟩
    exact hno m hm ((Iff.of_eq (hle (hc z m))).1 (Setoid.refl' _ _))
  have hpair : ∀ z ∈ M, (T m z ∧ T (r₂ m) (r₂ z)) ∨ (T m (r₂ z) ∧ T (r₂ m) z) := by
    intro z hz
    let Q : Φ → Prop := fun z => (T m z ∧ T (r₂ m) (r₂ z)) ∨ (T m (r₂ z) ∧ T (r₂ m) z)
    have hQ : ∀ a b, Relation.EqvGen (fun a b => a ∈ M ∧ b ∈ M ∧
        (b = r₀ a ∨ b = r₂ a ∨ circleSetoid r₁ r₂ a b)) a b → (Q a ↔ Q b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨ha, hb, hab⟩ := hab
        have htrans : ∀ {a b}, T a b → T (r₂ a) (r₂ b) → (Q a ↔ Q b) := fun {a b} e e' => by
          constructor <;> rintro (⟨u, v⟩ | ⟨u, v⟩)
          · exact .inl ⟨Setoid.trans' _ u e, Setoid.trans' _ v e'⟩
          · exact .inr ⟨Setoid.trans' _ u e', Setoid.trans' _ v e⟩
          · exact .inl ⟨Setoid.trans' _ u (Setoid.symm' _ e), Setoid.trans' _ v (Setoid.symm' _ e')⟩
          · exact .inr ⟨Setoid.trans' _ u (Setoid.symm' _ e'), Setoid.trans' _ v (Setoid.symm' _ e)⟩
        have hswap : ∀ a, Q a ↔ Q (r₂ a) := fun a => by
          simp only [Q, h.invol₂]
          exact or_comm
        rcases hab with rfl | rfl | hab
        · refine htrans (flagSetoid_apply₀ _ _ _ a) ?_
          rw [← h.comm]
          exact flagSetoid_apply₀ _ _ _ _
        · exact hswap a
        · obtain ⟨w, -, haw, haw₂, hall⟩ := hC.exists_corner h ha
          have hQw : Q a ↔ Q w := htrans ((le_sup_right : circleSetoid r₁ s ≤ T) haw)
            ((le_sup_right : circleSetoid r₁ s ≤ T) haw₂)
          rcases hall b hb hab with rfl | rfl | rfl | rfl
          · exact Iff.rfl
          · exact hswap a
          · exact hQw
          · exact hQw.trans (hswap w)
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (hQ m z (hC.connected m hm z hz)).1 (.inl ⟨Setoid.refl' _ _, Setoid.refl' _ _⟩)
  have htwo : ∀ z, T m z ∨ T (r₂ m) z := fun z => by
    obtain ⟨w, hw, hzw⟩ := hbd z
    rcases hpair w hw with ⟨e, -⟩ | ⟨-, e⟩
    exacts [.inl (Setoid.trans' _ e (Setoid.symm' _ hzw)),
      .inr (Setoid.trans' _ e (Setoid.symm' _ hzw))]
  have htwoCircles : ∀ a, (∃ z, r₂ z = z ∧ T a z) →
      eulerChar (componentPerm₀ r₀ r₁ s a) (componentPerm₁ r₀ r₁ s a) (componentPerm₂ r₀ r₁ s a)
        ≤ 0 := by
    rintro a ⟨z, hz, haz⟩
    obtain ⟨w, hw, haw⟩ := hbd a
    have hcomp : IsBorderedSurface (componentPerm₀ r₀ r₁ s a) (componentPerm₁ r₀ r₁ s a)
        (componentPerm₂ r₀ r₁ s a) := hs.subtypePerm _ _ _
    have hconn := isConnected_component r₀ r₁ s a
    have hzs : componentPerm₂ r₀ r₁ s a ⟨z, haz⟩ = ⟨z, haz⟩ := Subtype.ext (hfix z hz)
    have hle := hcomp.eulerChar_le_one hconn hzs
    by_contra hpos
    have hB := hcomp.boundarySetoid_of_eulerChar_eq_one hconn (by omega) hzs
      (show componentPerm₂ r₀ r₁ s a ⟨w, haw⟩ = ⟨w, haw⟩ from Subtype.ext (hM w hw))
    have hkeep : ∀ u v, Relation.EqvGen (fun u v : Component r₀ r₁ s a =>
        componentPerm₂ r₀ r₁ s a u = u ∧ componentPerm₂ r₀ r₁ s a v = v ∧
          (v = componentPerm₀ r₀ r₁ s a u ∨
            circleSetoid (componentPerm₁ r₀ r₁ s a) (componentPerm₂ r₀ r₁ s a) u v)) u v →
        ((u : Φ) ∈ M ↔ (v : Φ) ∈ M) := by
      intro u v e
      induction e with
      | rel u v e =>
        obtain ⟨hu, hv, rfl | e⟩ := e
        · exact (hC.apply₀_mem_iff h _).symm
        · have e' : circleSetoid r₁ r₂ (u : Φ) (v : Φ) := hC.circle_cut_le h
            ((circleSetoid_le (r := (circleSetoid r₁ s).comap Subtype.val)
              (fun x : Component r₀ r₁ s a => circleSetoid_left r₁ s x.1)
              fun x => circleSetoid_right r₁ s x.1) e)
          exact ⟨fun hu' => hC.mem_of_cut_fixed h hu' e' (congrArg Subtype.val hv),
            fun hv' => hC.mem_of_cut_fixed h hv' (Setoid.symm' _ e') (congrArg Subtype.val hu)⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact hfixM z hz ((hkeep _ _ hB).2 hw)
  have hsep : ¬ (T φ₀ m ∧ T φ₀ (r₂ m)) := by
    rintro ⟨h₁, h₂⟩
    have hall : ∀ z, T φ₀ z := fun z =>
      (htwo z).elim (Setoid.trans' _ h₁) (Setoid.trans' _ h₂)
    have hle := htwoCircles φ₀ ⟨φ₀, hφ₀, Setoid.refl' _ _⟩
    have hadd := eulerChar_eq_add (apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ s) φ₀)
      (apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ s) φ₀)
      (apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ s) φ₀)
    have hempty : IsEmpty ↥(Component r₀ r₁ s φ₀)ᶜ := ⟨fun z => z.2 (hall z.1)⟩
    rw [show eulerChar r₀ r₁ s = 1 from (hC.eulerChar_cut h).trans hχ] at hadd
    unfold componentPerm₀ componentPerm₁ componentPerm₂ at hle
    simp only [eulerChar, numCircles, Nat.card_of_isEmpty] at hadd hle
    omega
  obtain ⟨x, hxM, hxφ, hx₂⟩ : ∃ x ∈ M, ¬ T φ₀ x ∧ T φ₀ (r₂ x) := by
    rcases htwo φ₀ with e | e
    · exact ⟨r₂ m, hC.apply₂ m hm, fun e' => hsep ⟨Setoid.symm' _ e, e'⟩,
        (h.invol₂ m).symm ▸ Setoid.symm' _ e⟩
    · exact ⟨m, hm, fun e' => hsep ⟨e', Setoid.symm' _ e⟩, Setoid.symm' _ e⟩
  have hcover : ∀ z, T x z ∨ T φ₀ z := fun z => by
    rcases hpair x hxM with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases htwo z with g | g
    · exact .inl (Setoid.trans' _ (Setoid.symm' _ e) g)
    · exact .inr (Setoid.trans' _ (Setoid.trans' _ hx₂ (Setoid.symm' _ e')) g)
    · exact .inr (Setoid.trans' _ (Setoid.trans' _ hx₂ (Setoid.symm' _ e)) g)
    · exact .inl (Setoid.trans' _ (Setoid.symm' _ e') g)
  have hpart : ∀ z, z ∈ Component r₀ r₁ s x ↔ z ∉ Component r₀ r₁ s φ₀ := fun z =>
    ⟨fun e e' => hxφ (Setoid.trans' _ e' (Setoid.symm' _ e)), (hcover z).resolve_right⟩
  have hadd := eulerChar_eq_add (apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ s) φ₀)
    (apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ s) φ₀)
    (apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ s) φ₀)
  have hcongr : ∀ (K : Set Φ) (k₀ : ∀ z, r₀ z ∈ K ↔ z ∈ K) (k₁ : ∀ z, r₁ z ∈ K ↔ z ∈ K)
      (k₂ : ∀ z, s z ∈ K ↔ z ∈ K), K = Component r₀ r₁ s x →
      eulerChar (r₀.subtypePerm k₀) (r₁.subtypePerm k₁) (s.subtypePerm k₂) =
        eulerChar (componentPerm₀ r₀ r₁ s x) (componentPerm₁ r₀ r₁ s x)
          (componentPerm₂ r₀ r₁ s x) := by
    rintro K k₀ k₁ k₂ rfl
    rfl
  rw [hcongr _ _ _ _ (Set.ext fun z => (hpart z).symm), hC.eulerChar_cut h, hχ] at hadd
  have hO := htwoCircles φ₀ ⟨φ₀, hφ₀, Setoid.refl' _ _⟩
  have hB := (hs.subtypePerm (apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ s) x)
    (apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ s) x)
    (apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ s) x)).eulerChar_le_one
      (isConnected_component r₀ r₁ s x) (φ₀ := ⟨x, Setoid.refl' T x⟩) (Subtype.ext (hM x hxM))
  unfold componentPerm₀ componentPerm₁ componentPerm₂ at hO
  refine ⟨x, hxM, hpart, ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · unfold componentPerm₀ componentPerm₁ componentPerm₂ at hadd ⊢
    omega
  · unfold componentPerm₀ componentPerm₁ componentPerm₂ at hadd ⊢
    omega
  · by_contra hzO
    have := htwoCircles x ⟨z, hz, (hpart z).2 hzO⟩
    unfold componentPerm₀ componentPerm₁ componentPerm₂ at this hadd
    omega
  · have hne : ¬ T x (r₂ x) := fun e => hxφ (Setoid.trans' _ hx₂ (Setoid.symm' _ e))
    have hrel : (T x z ∧ T (r₂ x) (r₂ z)) ∨ (T x (r₂ z) ∧ T (r₂ x) z) := by
      rcases hpair x hxM with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases hpair z hz with ⟨g, g'⟩ | ⟨g, g'⟩
      · exact .inl ⟨Setoid.trans' _ (Setoid.symm' _ e) g, Setoid.trans' _ (Setoid.symm' _ e') g'⟩
      · exact .inr ⟨Setoid.trans' _ (Setoid.symm' _ e) g, Setoid.trans' _ (Setoid.symm' _ e') g'⟩
      · exact .inr ⟨Setoid.trans' _ (Setoid.symm' _ e') g', Setoid.trans' _ (Setoid.symm' _ e) g⟩
      · exact .inl ⟨Setoid.trans' _ (Setoid.symm' _ e') g', Setoid.trans' _ (Setoid.symm' _ e) g⟩
    rcases hrel with ⟨g, g'⟩ | ⟨g, g'⟩
    · exact iff_of_true g fun e => hne (Setoid.trans' _ e (Setoid.symm' _ g'))
    · exact iff_of_false (fun e => hne (Setoid.trans' _ e (Setoid.symm' _ g'))) (not_not.2 g)

include hC in
/-- **The inner part is a piece.** Its frontier is the path, and it is a connected disc. -/
theorem exists_piece [Finite Φ] (hc : IsConnected r₀ r₁ r₂) (hχ : eulerChar r₀ r₁ r₂ = 1)
    {φ₀ : Φ} (hφ₀ : r₂ φ₀ = φ₀) {m : Φ} (hm : m ∈ M) :
    ∃ K, ∃ hK : IsPiece r₀ r₁ r₂ h.invol₂ K,
      (∀ φ, ¬ (φ ∈ K ↔ r₂ φ ∈ K) ↔ φ ∈ M) ∧
      IsConnected (r₀.subtypePerm hK.mem₀) (r₁.subtypePerm hK.mem₁)
        ((cutPerm r₂ h.invol₂ K).subtypePerm (cutPerm_mem_iff h.invol₂)) ∧
      eulerChar (r₀.subtypePerm hK.mem₀) (r₁.subtypePerm hK.mem₁)
        ((cutPerm r₂ h.invol₂ K).subtypePerm (cutPerm_mem_iff h.invol₂)) = 1 := by
  classical
  obtain ⟨x, -, hpart, hχK, -, hbd, hpath⟩ := hC.exists_inner h hc hχ hφ₀ hm
  set K := Component r₀ r₁ (hC.cut h) x with hKdef
  have hfr : ∀ φ, ¬ (φ ∈ K ↔ r₂ φ ∈ K) ↔ φ ∈ M := fun φ => by
    by_cases hφ : φ ∈ M
    · exact iff_of_true (fun e => iff_not_self (e.symm.trans (hpath φ hφ))) hφ
    · refine iff_of_false (not_not.2 ?_) hφ
      have := apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ (hC.cut h)) x φ
      rw [hC.cut_of_notMem h hφ] at this
      exact this.symm
  have heq : cutPerm r₂ h.invol₂ K = hC.cut h := Equiv.ext fun φ => by
    by_cases hφ : φ ∈ M
    · rw [cutPerm_of_not_same h.invol₂ ((hfr φ).2 hφ), hC.cut_of_mem h hφ]
    · rw [cutPerm_of_same h.invol₂ (not_not.1 (mt (hfr φ).1 hφ)), hC.cut_of_notMem h hφ]
  have hMK : ∀ φ, φ ∈ K → r₂ φ ∉ K → φ ∈ M := fun φ h₁ h₂ =>
    (hfr φ).1 fun e => h₂ (e.1 h₁)
  have hK : IsPiece r₀ r₁ r₂ h.invol₂ K :=
    { mem₀ := apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ (hC.cut h)) x
      mem₁ := apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ (hC.cut h)) x
      interior := fun φ hφ e => (hpart φ).1 hφ (hbd φ e)
      frontier_interior := fun φ hφ hφ' => hC.interior φ (hMK φ hφ hφ')
      simple := fun φ hφ hφ' ψ hψ hψ' e => by
        rw [heq]
        have hφM := hMK φ hφ hφ'
        obtain ⟨y, hy, hφy, -, hall⟩ := hC.exists_corner h hφM
        rcases hall ψ (hMK ψ hψ hψ') e with rfl | rfl | rfl | rfl
        · exact Setoid.refl' _ _
        · exact absurd hψ hφ'
        · exact hφy
        · have hyK : y ∈ K := Setoid.trans' _ hφ ((le_sup_right :
            circleSetoid r₁ (hC.cut h) ≤ flagSetoid r₀ r₁ (hC.cut h)) hφy)
          exact absurd hψ ((hpath y hy).1 hyK) }
  have hcongr : ∀ (s : Perm Φ) (k : ∀ z, s z ∈ K ↔ z ∈ K), s = hC.cut h →
      IsConnected (r₀.subtypePerm hK.mem₀) (r₁.subtypePerm hK.mem₁) (s.subtypePerm k) ∧
      eulerChar (r₀.subtypePerm hK.mem₀) (r₁.subtypePerm hK.mem₁) (s.subtypePerm k) = 1 := by
    rintro s k rfl
    exact ⟨isConnected_component r₀ r₁ (hC.cut h) x, hχK⟩
  exact ⟨K, hK, hfr, hcongr _ (cutPerm_mem_iff h.invol₂) heq⟩

end IsCutCycle

end LowDimensionalTopology.Matching
