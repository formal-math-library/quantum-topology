/-
The faces of one colour, counted by the falls of a height.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Depth

/-!
# Counting faces by falls

Let the arcs of a pattern be those of a height that is never negative and is zero somewhere in
every region of a set of darts. A face of these regions at height zero is told by its region and
a face higher up by its fall to the height below, so the faces of one colour are as many as the
falls of that colour and the regions with a zero of that colour.

## Main results

* `PatternedComplex.IsHeight.card_faces`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.IsHeight

open Equiv Function

variable {C : PatternedComplex} {P : C.Pattern} {h : Place P.count → ℤ}

/-- A face lies in one region. -/
theorem sameRegion_of_faceSetoid {x y : Place P.count} (hxy : P.faceSetoid x y) :
    C.SameRegion x.1 y.1 := by
  induction hxy with
  | rel a b hab =>
    subst hab
    unfold Pattern.nextGap
    split
    · next hlt => exact P.sameRegion_arc ⟨a.1, ⟨a.2.1, hlt⟩⟩
    · exact ⟨1, by simp⟩
  | refl => exact Perm.SameCycle.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable (hh : IsHeight h) (harc : ∀ p, P.arc p = hh.arcFun p)
include hh harc

/-- The falls of one face are one. -/
theorem isFall_of_faceSetoid {x y : Place P.count} {l : ℤ} {q : Point P.count}
    (hxy : P.faceSetoid x y) (hl : l < h x) : IsFall h x l q ↔ IsFall h y l q := by
  induction hxy with
  | rel a b hab => rw [hab, hh.isFall_nextGap harc hl]
  | refl => rfl
  | symm a b hab ih => exact (ih (by rwa [hh.apply_eq_of_faceSetoid harc hab])).symm
  | trans a b c hab _ ih ih' =>
    exact (ih hl).trans (ih' (by rwa [← hh.apply_eq_of_faceSetoid harc hab]))

/-- **The faces of one colour by their falls.** -/
theorem card_faces (hnn : ∀ x, 0 ≤ h x) {S : Fin C.size → Prop}
    (hS : ∀ d e, C.SameRegion d e → (S d ↔ S e))
    (hzero : ∀ d, S d → ∃ x : Place P.count, C.SameRegion d x.1 ∧ h x = 0)
    {col : Place P.count → Bool} (hcol : ∀ x y, S x.1 → P.faceSetoid x y → col x = col y) :
    Nat.card (Quotient (P.faceSetoid.comap
      (Subtype.val : {x : Place P.count // S x.1 ∧ col x = true} → Place P.count))) =
      Nat.card {q : Point P.count // S q.1 ∧ ¬ IsUp h q ∧ col q.before = true} +
        Nat.card {l : Quotient (Perm.SameCycle.setoid C.next) //
          ∃ x : Place P.count, ⟦x.1⟧ = l ∧ S x.1 ∧ h x = 0 ∧ col x = true} := by
  rw [← Nat.card_sum]
  let T := {x : Place P.count // S x.1 ∧ col x = true}
  let F := Quotient (P.faceSetoid.comap (Subtype.val : T → Place P.count))
  let f : {q : Point P.count // S q.1 ∧ ¬ IsUp h q ∧ col q.before = true} ⊕
      {l : Quotient (Perm.SameCycle.setoid C.next) //
        ∃ x : Place P.count, ⟦x.1⟧ = l ∧ S x.1 ∧ h x = 0 ∧ col x = true} → F :=
    Sum.elim (fun q => ⟦⟨q.1.before, q.2.1, q.2.2.2⟩⟧)
      fun l => ⟦⟨l.2.choose, l.2.choose_spec.2.1, l.2.choose_spec.2.2.2⟩⟧
  have hpos : ∀ q : Point P.count, ¬ IsUp h q → 1 ≤ h q.before := fun q hq => by
    have := hh.of_not_isUp hq
    have := hnn q.place
    omega
  have hown : ∀ q : Point P.count, ¬ IsUp h q → IsFall h q.before (h q.place) q := fun q hq => by
    refine ⟨0, rfl, fun j hj => ?_, le_rfl⟩
    obtain rfl : j = 0 := by omega
    have := hh.of_not_isUp hq
    rw [iterate_zero, id]
    omega
  refine (Nat.card_eq_of_bijective f ⟨?_, ?_⟩).symm
  · rintro (q | l) (q' | l') e
    · have hq := hh.of_not_isUp q.2.2.1
      have hq' := hh.of_not_isUp q'.2.2.1
      have hf : P.faceSetoid q.1.before q'.1.before :=
        Quotient.exact (s := P.faceSetoid.comap (Subtype.val : T → Place P.count)) e
      have he := hh.apply_eq_of_faceSetoid harc hf
      have h₁ := (hh.isFall_of_faceSetoid harc hf (l := h q.1.place) (by omega)).1
        (hown _ q.2.2.1)
      have h₂ := hown _ q'.2.2.1
      rw [show h q'.1.place = h q.1.place by omega] at h₂
      exact congrArg Sum.inl (Subtype.ext (isFall_unique h₁ h₂))
    · have hf : P.faceSetoid q.1.before l'.2.choose :=
        Quotient.exact (s := P.faceSetoid.comap (Subtype.val : T → Place P.count)) e
      have := hh.apply_eq_of_faceSetoid harc hf
      have := l'.2.choose_spec.2.2.1
      have := hpos _ q.2.2.1
      omega
    · have hf : P.faceSetoid l.2.choose q'.1.before :=
        Quotient.exact (s := P.faceSetoid.comap (Subtype.val : T → Place P.count)) e
      have := hh.apply_eq_of_faceSetoid harc hf
      have := l.2.choose_spec.2.2.1
      have := hpos _ q'.2.2.1
      omega
    · have hf : P.faceSetoid l.2.choose l'.2.choose :=
        Quotient.exact (s := P.faceSetoid.comap (Subtype.val : T → Place P.count)) e
      refine congrArg Sum.inr (Subtype.ext ?_)
      rw [← l.2.choose_spec.1, ← l'.2.choose_spec.1]
      exact Quotient.sound (sameRegion_of_faceSetoid hf)
  · intro z
    obtain ⟨⟨x, hx, hcx⟩, rfl⟩ := Quotient.exists_rep z
    by_cases h0 : h x = 0
    · let l : {l : Quotient (Perm.SameCycle.setoid C.next) //
          ∃ x : Place P.count, ⟦x.1⟧ = l ∧ S x.1 ∧ h x = 0 ∧ col x = true} :=
        ⟨⟦x.1⟧, x, rfl, hx, h0, hcx⟩
      refine ⟨.inr l, Quotient.sound ?_⟩
      obtain ⟨hreg, -, hz, -⟩ := l.2.choose_spec
      obtain ⟨n, hn⟩ := exists_iterate_succPlace_eq (Quotient.exact hreg)
      exact hh.faceSetoid_of_stretch harc hn (h0.trans hz.symm) fun j _ => le_of_eq_of_le hz (hnn _)
    · obtain ⟨y, hy, hy0⟩ := hzero x.1 hx
      have := hnn x
      obtain ⟨q, hq⟩ := hh.exists_isFall (x := x) hy (l := h x - 1) (by omega) (by omega)
      obtain ⟨hv, hb, hup⟩ := hh.apply_fall hq
      have hface : P.faceSetoid x q.before := by
        obtain ⟨n, hn, habove, -⟩ := hq
        exact hh.faceSetoid_of_stretch harc hn (by omega) fun j hj => by
          have := habove j hj
          omega
      exact ⟨.inl ⟨q, (hS _ _ (IsFall.sameRegion hq)).1 hx, hup, (hcol x _ hx hface) ▸ hcx⟩,
        Quotient.sound (P.faceSetoid.iseqv.symm hface)⟩

end NormalSurfaces.Knottedness.PatternedComplex.IsHeight
