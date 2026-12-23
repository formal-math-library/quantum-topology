import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.JoinColours
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CirclePairing
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.PairingJoin
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.SymmetrizationPairing

/-!
# The pairing at one circle, as an endomorphism

Pairing at a circle `x` leaves no legs at `x`, so closing it again gives an endomorphism of the
diagrams on circles, and these steps can be iterated over the rings without reindexing.

## Main definitions

* `SkeinStructure.LoopExpansion.ringStep k x n`: the endomorphism.
* `SkeinStructure.LoopExpansion.ringSteps k n l`: the composite over a list of circles.

## Main statements

* `SkeinStructure.LoopExpansion.ringStep_join`: the step is local.
* `SkeinStructure.LoopExpansion.ringStep_symmetrizeOn`: on symmetrized colours it is the pairing
  with struts at the colour.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S]

/-- The pairing with `n` struts at the circle `x`, the circle being kept without legs. -/
def ringStep (x : S) (n : ℕ) : TangleSpace k (allCircles S) →ₗ[k] TangleSpace k (allCircles S) :=
  symmetrizationAt k x (plainAt x) (allCircles S) (Or.inr ⟨Or.inl (plainAt_self x), rfl⟩)
      (fun _ ht => (plainAt_of_ne ht).symm) ∘ₗ
    circlePairing k x n

/-- The pairings with `n x` struts at the circles `x` of a list. -/
def ringSteps (n : S → ℕ) :
    List S → (TangleSpace k (allCircles S) →ₗ[k] TangleSpace k (allCircles S))
  | [] => LinearMap.id
  | x :: l => ringStep k x (n x) ∘ₗ ringSteps n l

/-- **The step is local**: at a circle that is one piece of its own it is, on the pieces, the
pairing at the colour, symmetrized again. -/
theorem ringStep_join {T : Type} [DecidableEq T] {c : S → List (Option T)} {x : S}
    (hx : c x = [none])
    (hX : IsColouredJoining (besideColour T) (plainAt x) c)
    (hc : IsColouredJoining (fun _ : Option T => SiteKind.interval) (allCircles S) c)
    (n : ℕ) (f : TangleSpace k (besideColour T)) :
    ringStep k x n (joinColours k hc
        (symmetrizationAt k none (besideColour T) (fun _ : Option T => SiteKind.interval)
          (Or.inl ⟨besideColour_none T, rfl⟩)
          (fun t ht => by cases t; exacts [absurd rfl ht, rfl]) f)) =
      joinColours k hc
        (symmetrizationAt k none (besideColour T) (fun _ : Option T => SiteKind.interval)
          (Or.inl ⟨besideColour_none T, rfl⟩)
          (fun t ht => by cases t; exacts [absurd rfl ht, rfl])
          (strutPairing (besideColour T) none (Or.inl (besideColour_none T)) n f)) := by
  rw [joinColours_symmetrizationAt k hX hc hx (Or.inl ⟨besideColour_none T, rfl⟩) _
      (Or.inr ⟨Or.inl (plainAt_self x), rfl⟩) (fun _ ht => (plainAt_of_ne ht).symm),
    joinColours_symmetrizationAt k hX hc hx (Or.inl ⟨besideColour_none T, rfl⟩) _
      (Or.inr ⟨Or.inl (plainAt_self x), rfl⟩) (fun _ ht => (plainAt_of_ne ht).symm),
    ringStep, LinearMap.comp_apply, circlePairing_symmetrizationAt, strutPairing_apply,
    strutPairing_apply, joinColours_legFree k hX hx (besideColour_none T) (plainAt_self _),
    joinColours_diffOp k hX hx (besideColour_none T) (plainAt_self _)]

/-- The colours of `κ` on the list become circles of `κ'`; the other kinds agree. -/
structure IsPlainOn (l : List S) (κ κ' : S → SiteKind) : Prop where
  nodup : l.Nodup
  plain : ∀ s ∈ l, κ s = SiteKind.asterisk
  circle : ∀ s ∈ l, κ' s = SiteKind.circle
  others : ∀ s, s ∉ l → κ' s = κ s

variable {k} {a : S} {l : List S} {κ κ' : S → SiteKind}

omit [DecidableEq S] in
/-- Without colours the kinds agree. -/
theorem IsPlainOn.nil_eq (h : IsPlainOn ([] : List S) κ κ') : κ = κ' :=
  funext fun s => (h.others s List.not_mem_nil).symm

/-- The head is closed first. -/
theorem IsPlainOn.tail (h : IsPlainOn (a :: l) κ κ') :
    IsPlainOn l (Function.update κ a SiteKind.circle) κ' where
  nodup := (List.nodup_cons.mp h.nodup).2
  plain s hs := by
    rw [Function.update_of_ne fun e => (List.nodup_cons.mp h.nodup).1 (by rw [← e]; exact hs)]
    exact h.plain s (List.mem_cons_of_mem a hs)
  circle s hs := h.circle s (List.mem_cons_of_mem a hs)
  others s hs := by
    by_cases e : s = a
    · subst e
      rw [Function.update_self, h.circle s List.mem_cons_self]
    · rw [Function.update_of_ne e,
        h.others s fun h' => (List.mem_cons.mp h').elim e hs]

/-- The symmetrization at the head. -/
theorem IsPlainOn.head (h : IsPlainOn (a :: l) κ κ') :
    PlacesAt a κ (Function.update κ a SiteKind.circle) :=
  Or.inr ⟨Or.inl (h.plain a List.mem_cons_self), Function.update_self _ _ _⟩

variable (k) in
/-- The symmetrizations to circles at the colours of a list, the head first. -/
def symmetrizeOn : (l : List S) → (κ κ' : S → SiteKind) → IsPlainOn l κ κ' →
    (TangleSpace k κ →ₗ[k] TangleSpace k κ')
  | [], _, _, h => castKinds k h.nil_eq
  | a :: l, κ, κ', h =>
    symmetrizeOn l (Function.update κ a SiteKind.circle) κ' h.tail ∘ₗ
      symmetrizationAt k a κ _ h.head fun _ ht => Function.update_of_ne ht _ _

/-- Symmetrizing commutes with pairing at a colour outside the list. -/
theorem symmetrizeOn_strutPairing {x : S} (n : ℕ) :
    ∀ (l : List S) (κ κ' : S → SiteKind) (h : IsPlainOn l κ κ') (_ : x ∉ l)
      (hx : κ x = SiteKind.asterisk) (hx' : κ' x = SiteKind.asterisk) (f : TangleSpace k κ),
      symmetrizeOn k l κ κ' h (strutPairing κ x (Or.inl hx) n f) =
        strutPairing κ' x (Or.inl hx') n (symmetrizeOn k l κ κ' h f)
  | [], κ, κ', h, _, hx, hx', f => by
    obtain rfl := h.nil_eq
    rfl
  | a :: l, κ, κ', h, hxl, hx, hx', f => by
    rw [symmetrizeOn, LinearMap.comp_apply, LinearMap.comp_apply,
      symmetrizationAt_strutPairing h.head _ (fun e => hxl (e ▸ List.mem_cons_self)) hx,
      symmetrizeOn_strutPairing n l _ κ' h.tail (fun e => hxl (List.mem_cons_of_mem a e))
        ((Function.update_of_ne (a := x) (fun e => hxl (by simp [e])) _ _).trans hx) hx']

/-- A colour outside the list may be symmetrized first or last. -/
theorem symmetrizeOn_symmetrizationAt {b : S} :
    ∀ (l : List S) (κ κ₁ κ₂ κ' : S → SiteKind) (_ : b ∉ l) (h : IsPlainOn l κ₁ κ')
      (h₂ : IsPlainOn l κ κ₂) (hb : PlacesAt b κ κ₁) (hκ₁ : ∀ u, u ≠ b → κ₁ u = κ u)
      (hb₂ : PlacesAt b κ₂ κ') (hκ' : ∀ u, u ≠ b → κ' u = κ₂ u) (f : TangleSpace k κ),
      symmetrizeOn k l κ₁ κ' h (symmetrizationAt k b κ κ₁ hb hκ₁ f) =
        symmetrizationAt k b κ₂ κ' hb₂ hκ' (symmetrizeOn k l κ κ₂ h₂ f)
  | [], κ, κ₁, κ₂, κ', _, h, h₂, hb, hκ₁, hb₂, hκ', f => by
    obtain rfl := h.nil_eq
    obtain rfl := h₂.nil_eq
    rfl
  | a :: l, κ, κ₁, κ₂, κ', hbl, h, h₂, hb, hκ₁, hb₂, hκ', f => by
    have hba : b ≠ a := fun e => hbl (e ▸ List.mem_cons_self)
    rw [symmetrizeOn, symmetrizeOn, LinearMap.comp_apply, LinearMap.comp_apply,
      symmetrizationAt_comm hba hb hκ₁ h.head _ h₂.head _ (κ₂ := Function.update κ a _)]
    · exact symmetrizeOn_symmetrizationAt l _ _ κ₂ κ' (fun e => hbl (List.mem_cons_of_mem a e))
        h.tail h₂.tail _ _ hb₂ hκ' _
    · rcases hb with hb | hb
      · exact Or.inl ⟨(Function.update_of_ne hba _ _).trans hb.1,
          (Function.update_of_ne hba _ _).trans hb.2⟩
      · exact Or.inr ⟨(Function.update_of_ne hba _ _).symm ▸ hb.1,
          (Function.update_of_ne hba _ _).trans hb.2⟩
    · intro u hu
      by_cases e : u = a
      · rw [e, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne e, Function.update_of_ne e, hκ₁ u hu]

/-- **On symmetrized colours the step is the pairing with struts at the colour.** -/
theorem ringStep_symmetrizeOn {x : S} (n : ℕ) :
    ∀ (l : List S) (κ : S → SiteKind) (h : IsPlainOn l κ (allCircles S)) (hx : x ∈ l)
      (f : TangleSpace k κ),
      ringStep k x n (symmetrizeOn k l κ (allCircles S) h f) =
        symmetrizeOn k l κ (allCircles S) h (strutPairing κ x (Or.inl (h.plain x hx)) n f)
  | [], _, _, hx, _ => absurd hx List.not_mem_nil
  | a :: l, κ, h, hx, f => by
    rw [symmetrizeOn, LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases e : x = a
    · subst e
      have hxl := (List.nodup_cons.mp h.nodup).1
      have h₂ : IsPlainOn l κ (plainAt x) :=
        { nodup := (List.nodup_cons.mp h.nodup).2
          plain := fun s hs => h.plain s (List.mem_cons_of_mem x hs)
          circle := fun s hs => plainAt_of_ne fun e => hxl (e ▸ hs)
          others := fun s hs => by
            by_cases e : s = x
            · rw [e, plainAt_self, h.plain x List.mem_cons_self]
            · rw [plainAt_of_ne e]
              exact h.others s fun h' => (List.mem_cons.mp h').elim e hs }
      have hcomm := symmetrizeOn_symmetrizationAt (k := k) l κ _ (plainAt x) _ hxl h.tail h₂
        h.head (fun _ ht => Function.update_of_ne ht _ _)
        (Or.inr ⟨Or.inl (plainAt_self x), rfl⟩) (fun _ ht => (plainAt_of_ne ht).symm)
      rw [hcomm, hcomm, ringStep, LinearMap.comp_apply, circlePairing_symmetrizationAt,
        symmetrizeOn_strutPairing n l κ (plainAt x) h₂ hxl (h.plain x hx) (plainAt_self x)]
    · rw [ringStep_symmetrizeOn n l _ h.tail ((List.mem_cons.mp hx).resolve_left e),
        symmetrizationAt_strutPairing h.head _ e (h.plain x hx)]

end SkeinStructure.LoopExpansion

end
