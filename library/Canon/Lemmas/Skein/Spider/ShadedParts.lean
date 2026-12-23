/-
Shadings of the parts of a planar web.
-/
import Canon.Lemmas.Skein.Spider.FollowStrand
import Canon.Lemmas.Skein.Spider.Shading

/-!
# Shadings of the parts of a planar web

A shading of the regions of a web restricts to a shading of each part, where the regions beside the
part go on from below it to above it.

## Main results

* `Skein.PlanarWebSignature.Shaded.continues`: regions beside a part of a web.
* `Skein.PlanarWebSignature.Shaded.of_shift`: the shading of a part.
* `Skein.PlanarWebSignature.Shaded.arc_gaps`: the gaps beside the legs of an arc.
* `Skein.PlanarWebSignature.Shaded.of_arc`: shadings that do not reach the ends of an arc.
-/

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {τ : ℕ → (ℕ → Bool) → S.Piece → ℕ} {a b : List S.Slice}
  {g h : ℕ → Bool} {n i : ℕ} {p : Prop} {s t l r w : List S.Colour}

/-- The regions beside a part of a web go on from below it to above it. -/
theorem Shaded.continues [DecidableEq S.Colour]
    (hs : Shaded τ (PlanarWebSignature.shift i a) g h n p) (ha : run s a = some t) :
    Continues i s.length t.length g h := by
  induction a generalizing g s n p with
  | nil =>
    obtain ⟨rfl, -, -⟩ := shaded_nil_iff.1 hs
    obtain rfl := Option.some.inj ha
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons x a ih =>
    obtain ⟨k, y⟩ := x
    obtain ⟨u, v, rfl, rfl, h'⟩ := runs_cons_iff.1 ha
    obtain ⟨g', n', p', h₁, h₂, -, -⟩ := shaded_cons_iff.1 hs
    obtain ⟨h₃, h₄⟩ := ih h₂ h'
    refine ⟨fun j hj => (h₃ j hj).trans (h₁.1 j (by omega)), fun j hj => (h₄ j hj).trans ?_⟩
    have h₅ := h₁.2 (j + u.length + v.length) (by omega)
    simp only [List.length_append] at h₅ ⊢
    convert h₅ using 2 <;> omega

/-- The shading of a part of a web. -/
theorem Shaded.of_shift [IsWeight τ] (hs : Shaded τ (PlanarWebSignature.shift i a) g h n p) :
    ∃ p', Shaded τ a (fun j => g (i + j)) (fun j => h (i + j)) n p' ∧
      (p → (∃ j < i, g j = true) ∨ p') := by
  have key {g : ℕ → Bool} : (∃ j, g j = true) → (∃ j < i, g j = true) ∨ ∃ j, g (i + j) = true :=
    fun ⟨j, hj⟩ => (lt_or_ge j i).imp (fun h => ⟨j, h, hj⟩)
      fun h => ⟨j - i, by rwa [Nat.add_sub_cancel' h]⟩
  induction a generalizing g n p with
  | nil =>
    obtain ⟨rfl, rfl, e⟩ := shaded_nil_iff.1 hs
    exact ⟨_, .nil _, fun hp => key (e.1 hp)⟩
  | cons x a ih =>
    obtain ⟨k, y⟩ := x
    obtain ⟨g', n', p', h₁, h₂, rfl, e⟩ := shaded_cons_iff.1 hs
    obtain ⟨p'', h₃, h₄⟩ := ih h₂
    refine ⟨_, shaded_cons_iff.2 ⟨_, _, _, ⟨fun j hj => h₁.1 _ (by omega), fun j hj => ?_⟩, h₃,
      congrArg (· + n') (IsWeight.congr fun s _ => congrArg g' (Nat.add_assoc i k s)), Iff.rfl⟩,
      fun hp => ?_⟩
    · simpa [Nat.add_assoc] using h₁.2 (i + j) (by omega)
    · rcases e.1 hp with hp | hp
      · exact (key hp).imp_right .inl
      · refine (h₄ hp).imp (fun ⟨j, hj, h⟩ => ⟨j, hj, ?_⟩) .inr
        rwa [← h₁.1 j (by omega)]

variable [IsWeight τ] [DecidableEq S.Colour] {x y : List S.Slice} {c : S.Colour}

/-- The shadings of a web that ends with an arc, with a web under it. -/
theorem shaded_arc_iff (hy : run [] y = some w) : Shaded τ (x ++ shift i ((0, .cup c) :: shift 1 y))
    g h n p ↔ ∃ m m' n₁ n₂ p₁ p₂, Shaded τ x g m n₁ p₁ ∧ Shaded τ (shift (i + 1) y) m' h n₂ p₂ ∧
      Continues i 0 2 m m' ∧ Continues (i + 1) 0 w.length m' h ∧ n = n₁ + n₂ ∧
        (p ↔ p₁ ∨ (∃ j, m j = true) ∨ p₂) := by
  have e : shift i ((0, .cup c) :: shift 1 y) = (i, .cup c) :: shift (i + 1) y := by
    simp [shift, Nat.add_assoc]
  rw [e, shaded_append_iff]
  simp only [shaded_cons_iff]
  constructor
  · rintro ⟨m, n₁, _, p₁, p₂, h₁, ⟨m', n₂, p₃, h₂, h₃, rfl, e₂⟩, rfl, e₁⟩
    exact ⟨m, m', n₁, n₂, p₁, p₃, h₁, h₃, h₂, h₃.continues hy, by simp [IsWeight.cup],
      by rw [e₁, e₂]⟩
  · rintro ⟨m, m', n₁, n₂, p₁, p₂, h₁, h₂, h₃, -, rfl, e₁⟩
    exact ⟨m, n₁, n₂, p₁, _, h₁, ⟨m', n₂, p₂, h₃, h₂, by simp [IsWeight.cup], Iff.rfl⟩, rfl, e₁⟩

/-- The gaps beside the legs of an arc. -/
theorem Shaded.arc_gaps (hy : run [] y = some w) (hs : Shaded τ
    (x ++ PlanarWebSignature.shift i ((0, .cup c) :: PlanarWebSignature.shift 1 y)) g h n p) :
    h (i + w.length + 2) = h i ∧ h (i + w.length + 1) = h (i + 1) := by
  obtain ⟨m, m', -, -, -, -, -, -, h₁, h₂, -, -⟩ := (shaded_arc_iff hy).1 hs
  refine ⟨?_, ?_⟩
  · have h₃ := (h₂.2 (i + 2) (by omega)).trans (h₁.2 i le_rfl)
    rw [Nat.add_right_comm] at h₃
    exact h₃.trans ((h₂.1 i (by omega)).trans (h₁.1 i le_rfl)).symm
  · have h₃ := h₂.2 (i + 1) le_rfl
    rw [Nat.add_right_comm] at h₃
    exact h₃.trans (h₂.1 _ le_rfl).symm

/-- If nothing is shaded above an arc, then a shading consists of one of the web below the arc and
one of the web under it. -/
theorem Shaded.of_arc (hy : run [] y = some w) (hs : Shaded τ (x ++ PlanarWebSignature.shift i
      ((0, .cup c) :: PlanarWebSignature.shift 1 y)) g (fun _ => false) n p) :
    ∃ n₁ n₂ p₁ p₂, Shaded τ x g (fun _ => false) n₁ p₁ ∧
      Shaded τ y (fun _ => false) (fun _ => false) n₂ p₂ ∧ n = n₁ + n₂ ∧ (p → p₁ ∨ p₂) := by
  obtain ⟨m, m', n₁, n₂, p₁, p₂, h₁, h₂, h₃, h₄, rfl, e⟩ := (shaded_arc_iff hy).1 hs
  obtain rfl : m' = fun _ => false := funext fun j => by
    rcases le_total j (i + 1) with hj | hj
    exacts [(h₄.1 j hj).symm, (h₄.2 j hj).symm]
  obtain rfl : m = fun _ => false := funext fun j => by
    rcases le_total j i with hj | hj
    exacts [(h₃.1 j hj).symm, (h₃.2 j hj).symm]
  obtain ⟨p₃, h₅, h₆⟩ := h₂.of_shift
  exact ⟨n₁, n₂, p₁, p₃, h₁, h₅, rfl, fun hp => (e.1 hp).imp_right fun h => by
    simpa using h.imp_right h₆⟩

end Skein.PlanarWebSignature
