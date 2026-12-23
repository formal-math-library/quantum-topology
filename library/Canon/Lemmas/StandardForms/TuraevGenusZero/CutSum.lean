/-
Sums of two-cuts, and how they pass to connected sums, relabellings and larger codes.
-/
import Canon.Diagram.Alternating
import Canon.Lemmas.Diagram.ConnectSum
import Canon.Lemmas.StandardForms.TuraevGenusZero.CutFlows

/-!
# Sums of two-cuts

Turning over one side of a two-cut and then a side of another turns over the symmetric difference
of the two sides.  `IsCutSum D X` says that `X` is such a sum of two-cuts of `D`, and
`IsFlipAlternating D X` that the arcs of `D`, with the crossings `X` turned over, alternate.

* `StandardForms.TuraevGenusZero.IsCutSum`: a symmetric difference of two-cuts.
* `StandardForms.TuraevGenusZero.IsFlipAlternating`: alternation after turning over.
* `StandardForms.TuraevGenusZero.exists_flipAlternating_connectSum`: if two codes alternate after
  such turnings, so does their connected sum.
-/

open Diagram Diagram.PD

namespace StandardForms.TuraevGenusZero

/-- The indicator `X` is a symmetric difference of two-cuts of `D`. -/
inductive IsCutSum (D : PD) : (D.Crossing → Bool) → Prop
  | zero : IsCutSum D fun _ => false
  | add {S X : D.Crossing → Bool} {p q : D.Dart} (hS : IsTwoCut D S p q) (hX : IsCutSum D X) :
      IsCutSum D fun c => S c ^^ X c

/-- With the crossings `X c = true` turned over the arcs of `D` join over to under. -/
def IsFlipAlternating (D : PD) (X : D.Crossing → Bool) : Prop :=
  ∀ d : D.Dart, (D.isOver (D.edge d) ^^ X (D.edge d).1) = !(D.isOver d ^^ X d.1)

variable {D : PD}

/-- The symmetric difference of two sums of two-cuts is one. -/
theorem IsCutSum.xor {X Y : D.Crossing → Bool} (hX : IsCutSum D X) (hY : IsCutSum D Y) :
    IsCutSum D fun c => X c ^^ Y c := by
  induction hX with
  | zero => simpa using hY
  | add hS _ ih => simpa [Bool.xor_assoc] using ih.add hS

/-- An alternating code needs no turning. -/
theorem isFlipAlternating_false (h : D.IsAlternating) : IsFlipAlternating D fun _ => false :=
  fun d => by simpa using h d

section Sum

variable {D₁ D₂ : PD} {a : D₁.Dart} {b : D₂.Dart}

/-- An indicator on the crossings of a connected sum, from indicators on the two summands. -/
def sumBool (a : D₁.Dart) (b : D₂.Dart) (X : D₁.Crossing → Bool) (Y : D₂.Crossing → Bool) :
    (D₁.connectSum a D₂ b).Crossing → Bool :=
  Fin.addCases X Y

/-- On the first summand the combined indicator is the first one. -/
theorem sumBool_sumInl (X : D₁.Crossing → Bool) (Y : D₂.Crossing → Bool) (d : D₁.Dart) :
    sumBool a b X Y (sumInl a b d).1 = X d.1 := by
  obtain ⟨c, i⟩ := d
  rw [sumInl_mk]
  exact Fin.addCases_left c

/-- On the second summand the combined indicator is the second one. -/
theorem sumBool_sumInr (X : D₁.Crossing → Bool) (Y : D₂.Crossing → Bool) (d : D₂.Dart) :
    sumBool a b X Y (sumInr a b d).1 = Y d.1 := by
  obtain ⟨c, i⟩ := d
  rw [sumInr_mk]
  exact Fin.addCases_right c

/-- Combined indicators are added summand by summand. -/
theorem sumBool_xor (X X' : D₁.Crossing → Bool) (Y Y' : D₂.Crossing → Bool)
    (c : (D₁.connectSum a D₂ b).Crossing) :
    (sumBool a b X Y c ^^ sumBool a b X' Y' c) =
      sumBool a b (fun c => X c ^^ X' c) (fun c => Y c ^^ Y' c) c := by
  induction c using Fin.addCases <;> simp [sumBool]

/-- A two-cut of the first summand gives one of the connected sum, the second summand being put
on the side of both ends of the arc through `a` when this arc is inside. -/
theorem IsTwoCut.sumInl {S : D₁.Crossing → Bool} {p q : D₁.Dart} (h : IsTwoCut D₁ S p q)
    (a : D₁.Dart) (b : D₂.Dart) :
    ∃ p' q', IsTwoCut (D₁.connectSum a D₂ b)
      (sumBool a b S fun _ => S a.1 && S (D₁.edge a).1) p' q' := by
  obtain ⟨f, hf⟩ : ∃ f : D₁.Dart → (D₁.connectSum a D₂ b).Dart, f = fun x =>
      if x = a then PD.sumInr a b b else if x = D₁.edge a then PD.sumInr a b (D₂.edge b)
      else PD.sumInl a b x := ⟨_, rfl⟩
  have hfa : f a = PD.sumInr a b b := by simp [hf]
  have hfe : f (D₁.edge a) = PD.sumInr a b (D₂.edge b) := by simp [hf, D₁.edge_ne]
  have hfo : ∀ x, x ≠ a → x ≠ D₁.edge a → f x = PD.sumInl a b x := fun x h1 h2 => by
    simp [hf, h1, h2]
  have hout : ∀ x, S x.1 = false → S (D₁.edge x).1 = true →
      sumBool a b S (fun _ => S a.1 && S (D₁.edge a).1) (f x).1 = false ∧
      sumBool a b S (fun _ => S a.1 && S (D₁.edge a).1)
        ((D₁.connectSum a D₂ b).edge (f x)).1 = true := by
    intro x h₁ h₂
    by_cases e1 : x = a
    · subst e1
      rw [hfa, connectSum_edge_sumInr_self, sumBool_sumInr, sumBool_sumInl]
      simp [h₁, h₂]
    by_cases e2 : x = D₁.edge a
    · subst e2
      rw [D₁.edge_edge] at h₂
      rw [hfe, connectSum_edge_sumInr_edge, sumBool_sumInr, sumBool_sumInl]
      simp [h₁, h₂]
    rw [hfo x e1 e2, connectSum_edge_sumInl_of_ne e1 e2, sumBool_sumInl, sumBool_sumInl]
    exact ⟨h₁, h₂⟩
  obtain ⟨hp₁, hp₂⟩ := hout p h.outside_left h.inside_left
  obtain ⟨hq₁, hq₂⟩ := hout q h.outside_right h.inside_right
  refine ⟨f p, f q, hp₁, hq₁, hp₂, hq₂, fun e => h.ne ?_, fun d h₁ h₂ => ?_⟩
  · have hinj : Function.Injective f := by
      intro x y hxy
      simp only [hf] at hxy
      split_ifs at hxy with e1 e2 e3 e4 e5 e6
      all_goals first
        | exact (‹x = a›).trans (‹y = a›).symm
        | exact (‹x = D₁.edge a›).trans (‹y = D₁.edge a›).symm
        | exact PD.sumInl_injective hxy
        | exact absurd (PD.sumInr_injective hxy) (D₂.edge_ne b).symm
        | exact absurd (PD.sumInr_injective hxy) (D₂.edge_ne b)
        | exact absurd hxy (PD.sumInl_ne_sumInr _ _)
        | exact absurd hxy.symm (PD.sumInl_ne_sumInr _ _)
    exact hinj e
  · rcases exists_sumInl_or_sumInr d with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [sumBool_sumInl] at h₁
      by_cases e1 : x = a
      · rw [e1, connectSum_edge_sumInl_self, sumBool_sumInr] at h₂
        rw [e1] at h₁
        simp [h₁] at h₂
      by_cases e2 : x = D₁.edge a
      · rw [e2, connectSum_edge_sumInl_edge, sumBool_sumInr] at h₂
        rw [e2] at h₁
        simp [h₁] at h₂
      rw [connectSum_edge_sumInl_of_ne e1 e2, sumBool_sumInl] at h₂
      rw [← hfo x e1 e2]
      exact (h.boundary x h₁ h₂).imp (congrArg f) (congrArg f)
    · rw [sumBool_sumInr] at h₁
      by_cases e1 : y = b
      · rw [e1, connectSum_edge_sumInr_self, sumBool_sumInl] at h₂
        have ha : S a.1 = false := by simpa [h₂] using h₁
        rw [e1, ← hfa]
        exact (h.boundary a ha h₂).imp (congrArg f) (congrArg f)
      by_cases e2 : y = D₂.edge b
      · rw [e2, connectSum_edge_sumInr_edge, sumBool_sumInl] at h₂
        have ha : S (D₁.edge a).1 = false := by simpa [h₂] using h₁
        rw [e2, ← hfe]
        exact (h.boundary _ ha (by rw [D₁.edge_edge]; exact h₂)).imp (congrArg f) (congrArg f)
      rw [connectSum_edge_sumInr_of_ne e1 e2, sumBool_sumInr] at h₂
      exact absurd h₂ (by simp [h₁])

/-- A two-cut of the second summand gives one of the connected sum. -/
theorem IsTwoCut.sumInr {S : D₂.Crossing → Bool} {p q : D₂.Dart} (h : IsTwoCut D₂ S p q)
    (a : D₁.Dart) (b : D₂.Dart) :
    ∃ p' q', IsTwoCut (D₁.connectSum a D₂ b)
      (sumBool a b (fun _ => S b.1 && S (D₂.edge b).1) S) p' q' := by
  obtain ⟨f, hf⟩ : ∃ f : D₂.Dart → (D₁.connectSum a D₂ b).Dart, f = fun x =>
      if x = b then PD.sumInl a b a else if x = D₂.edge b then PD.sumInl a b (D₁.edge a)
      else PD.sumInr a b x := ⟨_, rfl⟩
  have hfa : f b = PD.sumInl a b a := by simp [hf]
  have hfe : f (D₂.edge b) = PD.sumInl a b (D₁.edge a) := by simp [hf, D₂.edge_ne]
  have hfo : ∀ x, x ≠ b → x ≠ D₂.edge b → f x = PD.sumInr a b x := fun x h1 h2 => by
    simp [hf, h1, h2]
  have hout : ∀ x, S x.1 = false → S (D₂.edge x).1 = true →
      sumBool a b (fun _ => S b.1 && S (D₂.edge b).1) S (f x).1 = false ∧
      sumBool a b (fun _ => S b.1 && S (D₂.edge b).1) S
        ((D₁.connectSum a D₂ b).edge (f x)).1 = true := by
    intro x h₁ h₂
    by_cases e1 : x = b
    · subst e1
      rw [hfa, connectSum_edge_sumInl_self, sumBool_sumInr, sumBool_sumInl]
      simp [h₁, h₂]
    by_cases e2 : x = D₂.edge b
    · subst e2
      rw [D₂.edge_edge] at h₂
      rw [hfe, connectSum_edge_sumInl_edge, sumBool_sumInr, sumBool_sumInl]
      simp [h₁, h₂]
    rw [hfo x e1 e2, connectSum_edge_sumInr_of_ne e1 e2, sumBool_sumInr, sumBool_sumInr]
    exact ⟨h₁, h₂⟩
  obtain ⟨hp₁, hp₂⟩ := hout p h.outside_left h.inside_left
  obtain ⟨hq₁, hq₂⟩ := hout q h.outside_right h.inside_right
  refine ⟨f p, f q, hp₁, hq₁, hp₂, hq₂, fun e => h.ne ?_, fun d h₁ h₂ => ?_⟩
  · have hinj : Function.Injective f := by
      intro x y hxy
      simp only [hf] at hxy
      split_ifs at hxy with e1 e2 e3 e4 e5 e6
      all_goals first
        | exact (‹x = b›).trans (‹y = b›).symm
        | exact (‹x = D₂.edge b›).trans (‹y = D₂.edge b›).symm
        | exact PD.sumInr_injective hxy
        | exact absurd (PD.sumInl_injective hxy) (D₁.edge_ne a).symm
        | exact absurd (PD.sumInl_injective hxy) (D₁.edge_ne a)
        | exact absurd hxy (PD.sumInl_ne_sumInr _ _)
        | exact absurd hxy.symm (PD.sumInl_ne_sumInr _ _)
    exact hinj e
  · rcases exists_sumInl_or_sumInr d with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [sumBool_sumInl] at h₁
      by_cases e1 : x = a
      · rw [e1, connectSum_edge_sumInl_self, sumBool_sumInr] at h₂
        have hb : S b.1 = false := by simpa [h₂] using h₁
        rw [e1, ← hfa]
        exact (h.boundary b hb h₂).imp (congrArg f) (congrArg f)
      by_cases e2 : x = D₁.edge a
      · rw [e2, connectSum_edge_sumInl_edge, sumBool_sumInr] at h₂
        have hb : S (D₂.edge b).1 = false := by simpa [h₂] using h₁
        rw [e2, ← hfe]
        exact (h.boundary _ hb (by rw [D₂.edge_edge]; exact h₂)).imp (congrArg f) (congrArg f)
      rw [connectSum_edge_sumInl_of_ne e1 e2, sumBool_sumInl] at h₂
      exact absurd h₂ (by simp [h₁])
    · rw [sumBool_sumInr] at h₁
      by_cases e1 : y = b
      · rw [e1, connectSum_edge_sumInr_self, sumBool_sumInl] at h₂
        rw [e1] at h₁
        simp [h₁] at h₂
      by_cases e2 : y = D₂.edge b
      · rw [e2, connectSum_edge_sumInr_edge, sumBool_sumInl] at h₂
        rw [e2] at h₁
        simp [h₁] at h₂
      rw [connectSum_edge_sumInr_of_ne e1 e2, sumBool_sumInr] at h₂
      rw [← hfo y e1 e2]
      exact (h.boundary y h₁ h₂).imp (congrArg f) (congrArg f)

/-- The second summand of a connected sum is a side of a two-cut. -/
theorem isTwoCut_sumBool (a : D₁.Dart) (b : D₂.Dart) :
    IsTwoCut (D₁.connectSum a D₂ b) (sumBool a b (fun _ => false) fun _ => true)
      (PD.sumInl a b a) (PD.sumInl a b (D₁.edge a)) where
  outside_left := sumBool_sumInl _ _ a
  outside_right := sumBool_sumInl _ _ (D₁.edge a)
  inside_left := by rw [connectSum_edge_sumInl_self, sumBool_sumInr]
  inside_right := by rw [connectSum_edge_sumInl_edge, sumBool_sumInr]
  ne e := D₁.edge_ne a (PD.sumInl_injective e).symm
  boundary d h₁ h₂ := by
    rcases exists_sumInl_or_sumInr d with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · by_cases e1 : x = a
      · exact Or.inl (by rw [e1])
      by_cases e2 : x = D₁.edge a
      · exact Or.inr (by rw [e2])
      rw [connectSum_edge_sumInl_of_ne e1 e2, sumBool_sumInl] at h₂
      exact absurd h₂ (by simp)
    · rw [sumBool_sumInr] at h₁
      exact absurd h₁ (by simp)

/-- A sum of two-cuts of the first summand is, on it, a sum of two-cuts of the connected sum. -/
theorem IsCutSum.exists_sumInl {X : D₁.Crossing → Bool} (h : IsCutSum D₁ X) (a : D₁.Dart)
    (b : D₂.Dart) : ∃ k, IsCutSum (D₁.connectSum a D₂ b) (sumBool a b X fun _ => k) := by
  induction h with
  | zero =>
    refine ⟨false, ?_⟩
    convert IsCutSum.zero (D := D₁.connectSum a D₂ b) using 1
    funext c
    induction c using Fin.addCases <;> simp [sumBool]
  | @add S X p q hS _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨p', q', hcut⟩ := hS.sumInl a b
    refine ⟨S a.1 && S (D₁.edge a).1 ^^ k, ?_⟩
    convert IsCutSum.add hcut hk using 1
    funext c
    exact (sumBool_xor _ _ _ _ c).symm

/-- A sum of two-cuts of the second summand is, on it, a sum of two-cuts of the connected sum. -/
theorem IsCutSum.exists_sumInr {X : D₂.Crossing → Bool} (h : IsCutSum D₂ X) (a : D₁.Dart)
    (b : D₂.Dart) : ∃ k, IsCutSum (D₁.connectSum a D₂ b) (sumBool a b (fun _ => k) X) := by
  induction h with
  | zero =>
    refine ⟨false, ?_⟩
    convert IsCutSum.zero (D := D₁.connectSum a D₂ b) using 1
    funext c
    induction c using Fin.addCases <;> simp [sumBool]
  | @add S X p q hS _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨p', q', hcut⟩ := hS.sumInr a b
    refine ⟨S b.1 && S (D₂.edge b).1 ^^ k, ?_⟩
    convert IsCutSum.add hcut hk using 1
    funext c
    exact (sumBool_xor _ _ _ _ c).symm

/-- **Turning over makes a connected sum of alternating codes alternating.**  If two codes
alternate after turning over sums of two-cuts, so does their connected sum. -/
theorem exists_flipAlternating_connectSum {X : D₁.Crossing → Bool} {Y : D₂.Crossing → Bool}
    (hX : IsCutSum D₁ X) (hY : IsCutSum D₂ Y) (hX' : IsFlipAlternating D₁ X)
    (hY' : IsFlipAlternating D₂ Y) (a : D₁.Dart) (b : D₂.Dart) :
    ∃ Z, IsCutSum (D₁.connectSum a D₂ b) Z ∧ IsFlipAlternating (D₁.connectSum a D₂ b) Z := by
  obtain ⟨k, hk⟩ := hX.exists_sumInl a b
  obtain ⟨l, hl⟩ := hY.exists_sumInr a b
  -- the turning of the whole second summand that mends the arc through `a`
  obtain ⟨m, hm⟩ : ∃ m, (D₂.isOver (D₂.edge b) ^^ Y (D₂.edge b).1 ^^ k ^^ m) =
      !(D₁.isOver a ^^ X a.1 ^^ l) :=
    ⟨(D₂.isOver (D₂.edge b) ^^ Y (D₂.edge b).1 ^^ k) ^^ !(D₁.isOver a ^^ X a.1 ^^ l), by
      rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]⟩
  have hT : IsCutSum (D₁.connectSum a D₂ b) (sumBool a b (fun _ => false) fun _ => m) := by
    cases m
    · convert IsCutSum.zero (D := D₁.connectSum a D₂ b) using 1
      funext c
      induction c using Fin.addCases <;> simp [sumBool]
    · convert IsCutSum.add (isTwoCut_sumBool a b) IsCutSum.zero using 1
      funext c
      simp
  refine ⟨_, (hk.xor hl).xor hT, fun d => ?_⟩
  simp only [sumBool_xor]
  rcases exists_sumInl_or_sumInr d with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · by_cases e1 : x = a
    · subst e1
      simp only [connectSum_edge_sumInl_self, sumBool_sumInl, sumBool_sumInr,
        connectSum_isOver_sumInl, connectSum_isOver_sumInr]
      clear hk hl hT
      revert hm
      generalize D₂.isOver (D₂.edge b) = u, Y (D₂.edge b).1 = v, D₁.isOver x = w, X x.1 = z
      revert u v w z k l m
      decide
    by_cases e2 : x = D₁.edge a
    · subst e2
      simp only [connectSum_edge_sumInl_edge, sumBool_sumInl, sumBool_sumInr,
        connectSum_isOver_sumInl, connectSum_isOver_sumInr]
      have h1 := hX' a
      have h2 := hY' b
      clear hk hl hT
      revert hm h1 h2
      generalize D₂.isOver (D₂.edge b) = u, Y (D₂.edge b).1 = v, D₁.isOver a = w, X a.1 = z,
        D₂.isOver b = u', Y b.1 = v', D₁.isOver (D₁.edge a) = w', X (D₁.edge a).1 = z'
      revert u v w z u' v' w' z' k l m
      decide
    · simp only [connectSum_edge_sumInl_of_ne e1 e2, sumBool_sumInl, connectSum_isOver_sumInl]
      have h1 := hX' x
      clear hk hl hT hm
      revert h1
      generalize D₁.isOver (D₁.edge x) = u, X (D₁.edge x).1 = v, D₁.isOver x = w, X x.1 = z
      revert u v w z k l m
      decide
  · by_cases e1 : y = b
    · subst e1
      simp only [connectSum_edge_sumInr_self, sumBool_sumInl, sumBool_sumInr,
        connectSum_isOver_sumInl, connectSum_isOver_sumInr]
      have h1 := hX' a
      have h2 := hY' y
      clear hk hl hT
      revert hm h1 h2
      generalize D₂.isOver (D₂.edge y) = u, Y (D₂.edge y).1 = v, D₁.isOver a = w, X a.1 = z,
        D₂.isOver y = u', Y y.1 = v', D₁.isOver (D₁.edge a) = w', X (D₁.edge a).1 = z'
      revert u v w z u' v' w' z' k l m
      decide
    by_cases e2 : y = D₂.edge b
    · subst e2
      simp only [connectSum_edge_sumInr_edge, sumBool_sumInl, sumBool_sumInr,
        connectSum_isOver_sumInl, connectSum_isOver_sumInr]
      clear hk hl hT
      revert hm
      generalize D₂.isOver (D₂.edge b) = u, Y (D₂.edge b).1 = v, D₁.isOver a = w, X a.1 = z
      revert u v w z k l m
      decide
    · simp only [connectSum_edge_sumInr_of_ne e1 e2, sumBool_sumInr, connectSum_isOver_sumInr]
      have h1 := hY' y
      clear hk hl hT hm
      revert h1
      generalize D₂.isOver (D₂.edge y) = u, Y (D₂.edge y).1 = v, D₂.isOver y = w, Y y.1 = z
      revert u v w z k l m
      decide

end Sum

section Transport

variable {D' : PD}

/-- A two-cut is carried to a two-cut of a code that contains the arcs of `D`, by a map of the
darts that keeps the crossings apart, the crossings outside being put outside. -/
theorem IsTwoCut.map {S : D.Crossing → Bool} {p q : D.Dart} (h : IsTwoCut D S p q)
    (ι : D.Crossing → D'.Crossing) (j : D.Dart → D'.Dart) (T : D'.Crossing → Bool)
    (hj : Function.Injective j) (hfst : ∀ d, (j d).1 = ι d.1)
    (hedge : ∀ d, D'.edge (j d) = j (D.edge d)) (hT : ∀ c, T (ι c) = S c)
    (hout : ∀ d : D'.Dart, T (D'.edge d).1 = true → ∃ d', j d' = d) :
    IsTwoCut D' T (j p) (j q) where
  outside_left := by rw [hfst, hT]; exact h.outside_left
  outside_right := by rw [hfst, hT]; exact h.outside_right
  inside_left := by rw [hedge, hfst, hT]; exact h.inside_left
  inside_right := by rw [hedge, hfst, hT]; exact h.inside_right
  ne e := h.ne (hj e)
  boundary d h₁ h₂ := by
    obtain ⟨d', rfl⟩ := hout d h₂
    rw [hfst, hT] at h₁
    rw [hedge, hfst, hT] at h₂
    exact (h.boundary d' h₁ h₂).imp (congrArg j) (congrArg j)

/-- Sums of two-cuts and alternation after turning over do not depend on the labels. -/
theorem exists_flipAlternating_of_iso (hi : D.Iso D') {X : D.Crossing → Bool}
    (hX : IsCutSum D X) (hX' : IsFlipAlternating D X) :
    ∃ Z, IsCutSum D' Z ∧ IsFlipAlternating D' Z := by
  obtain ⟨e, r, hv⟩ := (iso_iff _ _).1 hi
  have hfst : ∀ d, (hv.dartEquiv d).1 = e d.1 := fun d => by rw [hv.dartEquiv_apply]
  refine ⟨fun c => X (e.symm c), ?_, fun d => ?_⟩
  · clear hX'
    induction hX with
    | zero => exact IsCutSum.zero
    | add hS _ ih =>
      refine IsCutSum.add (hS.map e hv.dartEquiv _ hv.dartEquiv.injective hfst
        (fun d => hv.edge_dartEquiv d) (fun c => ?_) fun d _ => hv.dartEquiv.surjective d) ih
      rw [Equiv.symm_apply_apply]
  · obtain ⟨x, rfl⟩ := hv.dartEquiv.surjective d
    rw [hv.edge_dartEquiv, hv.isOver_dartEquiv, hv.isOver_dartEquiv, hfst, hfst]
    simpa using hX' x

end Transport

end StandardForms.TuraevGenusZero
