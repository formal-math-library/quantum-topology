/-
Cutting a surface given by flags along the frontier of a piece.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutSphere
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent

/-!
# Cutting off a piece

A piece of a surface with boundary is a set of flags with whole polygons and without a side of the
boundary.  Cutting along its frontier leaves the piece and the rest; when the piece touches each
point of the frontier in one sector, the Euler characteristic of the surface is the sum of those
of the two parts.

## Main definitions

* `LowDimensionalTopology.Matching.cutPerm`: the change of the polygon after the cut.
* `LowDimensionalTopology.Matching.IsPiece`: a piece that is simple along its frontier.

## Main results

* `LowDimensionalTopology.Matching.IsPiece.eulerChar_eq_add`: the Euler characteristics add.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness NormalSurfaces.FlagMove

variable {Φ : Type*}

open scoped Classical in
/-- The change of the polygon after cutting along the frontier of a set of flags. -/
noncomputable def cutPerm (r₂ : Perm Φ) (h₂ : ∀ φ, r₂ (r₂ φ) = φ) (K : Set Φ) : Perm Φ :=
  Function.Involutive.toPerm (fun φ => if φ ∈ K ↔ r₂ φ ∈ K then r₂ φ else φ) fun φ => by
    by_cases h : φ ∈ K ↔ r₂ φ ∈ K
    · simp [h, h₂]
    · simp [h]

variable {r₀ r₁ r₂ : Perm Φ} {K : Set Φ} (h₂ : ∀ φ, r₂ (r₂ φ) = φ)

open scoped Classical in
/-- The cut change of the polygon, evaluated. -/
theorem cutPerm_apply (φ : Φ) :
    cutPerm r₂ h₂ K φ = if φ ∈ K ↔ r₂ φ ∈ K then r₂ φ else φ :=
  rfl

/-- The cut keeps both sides. -/
theorem cutPerm_mem_iff (φ : Φ) : cutPerm r₂ h₂ K φ ∈ K ↔ φ ∈ K := by
  rw [cutPerm_apply]
  split
  · exact (Iff.symm ‹_›)
  · exact Iff.rfl

/-- The cut changes nothing but the frontier. -/
theorem cutPerm_of_same {φ : Φ} (h : φ ∈ K ↔ r₂ φ ∈ K) : cutPerm r₂ h₂ K φ = r₂ φ := by
  simp [cutPerm_apply, h]

/-- The frontier lies in the boundary after the cut. -/
theorem cutPerm_of_not_same {φ : Φ} (h : ¬ (φ ∈ K ↔ r₂ φ ∈ K)) : cutPerm r₂ h₂ K φ = φ := by
  simp [cutPerm_apply, h]

/-- A piece of a surface with boundary: whole polygons, off the boundary, and touching each point
of its frontier in one sector. -/
structure IsPiece (r₀ r₁ r₂ : Perm Φ) (h₂ : ∀ φ, r₂ (r₂ φ) = φ) (K : Set Φ) : Prop where
  /-- The other end of a flag of the piece is in it. -/
  mem₀ : ∀ φ, r₀ φ ∈ K ↔ φ ∈ K
  /-- The other side at a flag of the piece is in it. -/
  mem₁ : ∀ φ, r₁ φ ∈ K ↔ φ ∈ K
  /-- No side of the piece is in the boundary. -/
  interior : ∀ φ ∈ K, r₂ φ ≠ φ
  /-- The points of the frontier are not in the boundary. -/
  frontier_interior : ∀ φ ∈ K, r₂ φ ∉ K → ∀ ψ, circleSetoid r₁ r₂ φ ψ → r₂ ψ ≠ ψ
  /-- The piece touches a point of the frontier in one sector. -/
  simple : ∀ φ ∈ K, r₂ φ ∉ K → ∀ ψ ∈ K, r₂ ψ ∉ K → circleSetoid r₁ r₂ φ ψ →
    circleSetoid r₁ (cutPerm r₂ h₂ K) φ ψ

namespace IsPiece

variable {h₂}

/-- The surface after the cut. -/
theorem isBorderedSurface_cut (hs : IsBorderedSurface r₀ r₁ r₂) (h : IsPiece r₀ r₁ r₂ h₂ K) :
    IsBorderedSurface r₀ r₁ (cutPerm r₂ h₂ K) where
  invol₀ := hs.invol₀
  invol₁ := hs.invol₁
  invol₂ φ := Function.Involutive.toPerm_involutive _ φ
  ne₀ := hs.ne₀
  ne₁ := hs.ne₁
  comm φ := by
    by_cases hφ : φ ∈ K ↔ r₂ φ ∈ K
    · have hφ' : r₀ φ ∈ K ↔ r₂ (r₀ φ) ∈ K := by
        rw [← hs.comm, h.mem₀, h.mem₀]; exact hφ
      rw [cutPerm_of_same h₂ hφ, cutPerm_of_same h₂ hφ', hs.comm]
    · have hφ' : ¬ (r₀ φ ∈ K ↔ r₂ (r₀ φ) ∈ K) := by
        rw [← hs.comm, h.mem₀, h.mem₀]; exact hφ
      rw [cutPerm_of_not_same h₂ hφ, cutPerm_of_not_same h₂ hφ']
  ne₀₂ φ := by
    rw [cutPerm_apply]
    split
    · exact hs.ne₀₂ φ
    · exact hs.ne₀ φ

/-- The points and sides along the frontier are equally many. -/
theorem card_meetingClasses_eq [Finite Φ] (hs : IsBorderedSurface r₀ r₁ r₂)
    (h : IsPiece r₀ r₁ r₂ h₂ K) :
    Nat.card (MeetingClasses r₁ r₂ {φ | ¬ (φ ∈ K ↔ r₂ φ ∈ K)}) =
      Nat.card (MeetingClasses r₀ r₂ {φ | ¬ (φ ∈ K ↔ r₂ φ ∈ K)}) := by
  classical
  set M : Set Φ := {φ | ¬ (φ ∈ K ↔ r₂ φ ∈ K)} with hM
  set s₂ := cutPerm r₂ h₂ K
  have hb := h.isBorderedSurface_cut hs
  have h₂K : ∀ φ, s₂ φ ∈ K ↔ φ ∈ K := cutPerm_mem_iff h₂
  -- the frontier in the piece
  have hfix : ∀ φ, φ ∈ K → (s₂ φ = φ ↔ r₂ φ ∉ K) := fun φ hφ => by
    by_cases hψ : r₂ φ ∈ K
    · rw [cutPerm_of_same h₂ (iff_of_true hφ hψ)]
      exact iff_of_false (h.interior φ hφ) (not_not_intro hψ)
    · rw [cutPerm_of_not_same h₂ fun e => hψ (e.1 hφ)]
      simp [hψ]
  let b : Perm K := s₂.subtypePerm h₂K
  have key : ∀ (r : Perm Φ) (hr : ∀ φ, r φ ∈ K ↔ φ ∈ K), (∀ φ, r (r φ) = φ) → (∀ φ, r φ ≠ φ) →
      (∀ φ ∈ K, r₂ φ ∉ K → ∀ ψ ∈ K, r₂ ψ ∉ K → circleSetoid r r₂ φ ψ →
        circleSetoid r s₂ φ ψ) →
      2 * Nat.card (MeetingClasses r r₂ M) = Nat.card {x : K // b x = x} := by
    intro r hr hinv hne hsimple
    rw [← two_mul_card_fixed_classes (a := r.subtypePerm hr) (b := b)
      (fun _ => Subtype.ext (hinv _))
      (fun x e => hne x.1 (congrArg Subtype.val e)) fun _ => Subtype.ext (hb.invol₂ _)]
    congr 1
    have hmap : ∀ x y : K, circleSetoid (r.subtypePerm hr) b x y → circleSetoid r r₂ x.1 y.1 :=
      fun x y e => by
      have e' : circleSetoid r s₂ x.1 y.1 := by
        rw [circleSetoid_subtypePerm hr h₂K] at e; exact e
      refine circleSetoid_le (r := circleSetoid r r₂) (circleSetoid_left r r₂) (fun u => ?_) e'
      rw [cutPerm_apply]
      split
      · exact circleSetoid_right r r₂ u
      · exact Setoid.refl' _ _
    let f : {q : Quotient (circleSetoid (r.subtypePerm hr) b) //
        ∃ x, b x = x ∧ Quotient.mk _ x = q} → MeetingClasses r r₂ M := fun q =>
      ⟨Quotient.map' Subtype.val (fun x y e => hmap x y e) q.1, by
        obtain ⟨_, x, hx, rfl⟩ := q
        exact ⟨x.1, fun e => (hfix x.1 x.2).1 (congrArg Subtype.val hx) (e.1 x.2), rfl⟩⟩
    refine (Nat.card_eq_of_bijective f ⟨?_, ?_⟩).symm
    · rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ e
      have e' : circleSetoid r r₂ x.1 y.1 := Quotient.exact (congrArg Subtype.val e)
      refine Subtype.ext (Quotient.sound ?_)
      rw [circleSetoid_subtypePerm hr h₂K]
      exact hsimple x.1 x.2 ((hfix x.1 x.2).1 (congrArg Subtype.val hx)) y.1 y.2
        ((hfix y.1 y.2).1 (congrArg Subtype.val hy)) e'
    · rintro ⟨_, φ, hφ, rfl⟩
      have hkey : ∀ ψ : Φ, ψ ∈ K → r₂ ψ ∉ K → circleSetoid r r₂ φ ψ →
          ∃ q, f q = ⟨Quotient.mk _ φ, φ, hφ, rfl⟩ := fun ψ hψ hψ' e =>
        ⟨⟨Quotient.mk _ ⟨ψ, hψ⟩, ⟨ψ, hψ⟩, Subtype.ext ((hfix ψ hψ).2 hψ'), rfl⟩,
          Subtype.ext (Quotient.sound (Setoid.symm' _ e))⟩
      by_cases hφK : φ ∈ K
      · exact hkey φ hφK (fun e => hφ (iff_of_true hφK e)) (Setoid.refl' _ _)
      · have hφ' : r₂ φ ∈ K := not_not.1 fun e => hφ (iff_of_false hφK e)
        exact hkey _ hφ' (by rwa [h₂]) (circleSetoid_right r r₂ φ)
  have h₀ := key r₀ h.mem₀ hs.invol₀ hs.ne₀ fun φ hφ hφ' ψ _ hψ' e => by
    have hclosed : ∀ u v, circleSetoid r₀ r₂ u v → v = u ∨ v = r₀ u ∨ v = r₂ u ∨ v = r₀ (r₂ u) := by
      intro u v huv
      induction huv with
      | rel a b hab => rcases hab with rfl | rfl <;> simp
      | refl a => exact Or.inl rfl
      | symm a b _ ih =>
        rcases ih with rfl | rfl | rfl | rfl <;> simp [hs.invol₀, hs.invol₂, hs.comm]
      | trans a b c _ _ ih ih' =>
        rcases ih with rfl | rfl | rfl | rfl <;> rcases ih' with rfl | rfl | rfl | rfl <;>
          simp [hs.invol₀, hs.invol₂, hs.comm]
    rcases hclosed φ ψ e with rfl | rfl | rfl | rfl
    · exact Setoid.refl' _ _
    · exact circleSetoid_left r₀ _ φ
    · exact absurd ‹_› hφ'
    · exact absurd ((h.mem₀ _).1 ‹_›) hφ'
  have h₁ := key r₁ h.mem₁ hs.invol₁ hs.ne₁ h.simple
  omega

/-- **The Euler characteristics of the piece and the rest add up to the whole.** -/
theorem eulerChar_eq_add [Finite Φ] (hs : IsBorderedSurface r₀ r₁ r₂)
    (h : IsPiece r₀ r₁ r₂ h₂ K) :
    eulerChar r₀ r₁ r₂ =
      eulerChar (r₀.subtypePerm h.mem₀) (r₁.subtypePerm h.mem₁)
          ((cutPerm r₂ h₂ K).subtypePerm (cutPerm_mem_iff h₂)) +
        eulerChar (r₀.subtypePerm (apply_mem_compl_iff h.mem₀))
          (r₁.subtypePerm (apply_mem_compl_iff h.mem₁))
          ((cutPerm r₂ h₂ K).subtypePerm (apply_mem_compl_iff (cutPerm_mem_iff h₂))) := by
  classical
  rw [← NormalSurfaces.FlagMove.eulerChar_eq_add h.mem₀ h.mem₁ (cutPerm_mem_iff h₂)]
  set M : Set Φ := {φ | ¬ (φ ∈ K ↔ r₂ φ ∈ K)}
  have hM : ∀ φ ∈ M, cutPerm r₂ h₂ K φ = φ := fun φ hφ => cutPerm_of_not_same h₂ hφ
  have hU : ∀ φ ∉ M, cutPerm r₂ h₂ K φ = r₂ φ := fun φ hφ => cutPerm_of_same h₂ (not_not.1 hφ)
  have hMb : ∀ φ ∈ M, r₂ φ ≠ φ := fun φ hφ e => hφ (by rw [e])
  have hall : ∀ (r : Perm Φ), (∀ φ ∈ M, ∀ ψ, circleSetoid r r₂ φ ψ → r₂ ψ ≠ ψ) →
      Nat.card {q : MeetingClasses r r₂ M //
        ∀ x, r₂ x = x → Quotient.mk (circleSetoid r r₂) x ≠ q.1} =
      Nat.card (MeetingClasses r r₂ M) := fun r hr => by
    refine Nat.card_congr (Equiv.subtypeUnivEquiv fun q x hx e => ?_)
    obtain ⟨_, φ, hφ, rfl⟩ := q
    exact hr φ hφ x (Setoid.symm' _ (Quotient.exact e)) hx
  have hb := h.isBorderedSurface_cut hs
  have e₁ := numCircles_cut_add_of_fixed hs.invol₁ hs.ne₁ hs.invol₂ hMb hb.invol₂ hM hU
  have e₀ := numCircles_cut_add_of_fixed hs.invol₀ hs.ne₀ hs.invol₂ hMb hb.invol₂ hM hU
  rw [hall r₁ fun φ hφ ψ e => ?_] at e₁
  · rw [hall r₀ fun φ hφ ψ e => ?_] at e₀
    · have : Nat.card (MeetingClasses r₁ r₂ M) = Nat.card (MeetingClasses r₀ r₂ M) :=
        h.card_meetingClasses_eq hs
      simp only [eulerChar]
      omega
    · have hstay : circleSetoid r₀ r₂ ≤ Setoid.ker fun u => r₂ u = u :=
        circleSetoid_le
          (fun u => propext ⟨fun (e : r₂ u = u) => show r₂ (r₀ u) = r₀ u by rw [← hs.comm, e],
            fun (e : r₂ (r₀ u) = r₀ u) => r₀.injective (by rw [hs.comm, e])⟩)
          (fun u => propext ⟨fun (e : r₂ u = u) => show r₂ (r₂ u) = r₂ u by rw [e, e],
            fun (e : r₂ (r₂ u) = r₂ u) => r₂.injective e⟩)
      exact fun hψ => hMb φ hφ (Eq.mpr (hstay e : (r₂ φ = φ) = (r₂ ψ = ψ)) hψ)
  · by_cases hφK : φ ∈ K
    · exact h.frontier_interior φ hφK (fun e' => hφ (iff_of_true hφK e')) ψ e
    · have hφ' : r₂ φ ∈ K := not_not.1 fun e' => hφ (iff_of_false hφK e')
      exact h.frontier_interior _ hφ' (by rwa [h₂]) ψ
        (Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right r₁ r₂ φ)) e)

end IsPiece

end LowDimensionalTopology.Matching
