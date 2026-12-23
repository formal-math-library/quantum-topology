import Mathlib.Data.Set.Image
import Mathlib.Data.Sum.Basic

namespace RationalMapsDiscrete

variable {X Y : Type}

/-- A point of `Maps(X, Y)^rat_{X^I}` for a discrete `X`: marked points `x : I → X` and a map
`m` defined exactly off them, with value `none` exactly at the marked points. -/
def Pt (X Y : Type) (I : Type) : Type :=
  {q : (I → X) × (X → Option Y) // ∀ p, q.2 p = none ↔ p ∈ Set.range q.1}

/-- Two points with the same marked points and the same map are equal. -/
theorem Pt.ext {I : Type} {q q' : Pt X Y I} (h1 : q.1.1 = q'.1.1) (h2 : q.1.2 = q'.1.2) :
    q = q' :=
  Subtype.ext (Prod.ext h1 h2)

/-- Pull-back along a surjection `φ : I ↠ J`: the marked points `x ∘ φ`, the same map. -/
def pull {I J : Type} (φ : I → J) (hφ : Function.Surjective φ) (q : Pt X Y J) : Pt X Y I :=
  ⟨(q.1.1 ∘ φ, q.1.2), fun p => by rw [hφ.range_comp]; exact q.2 p⟩

/-- The restriction of a map `m` off the points `x' j`. -/
noncomputable def restrict {J : Type} (x' : J → X) (m : X → Option Y) : X → Option Y :=
  open Classical in fun p => if p ∈ Set.range x' then none else m p

/-- A restricted map is undefined exactly at the new points and where `m` was undefined. -/
theorem restrict_eq_none {J : Type} (x' : J → X) (m : X → Option Y) (p : X) :
    restrict x' m p = none ↔ p ∈ Set.range x' ∨ m p = none := by
  unfold restrict
  split_ifs with h <;> simp [h]

/-- `unit_{J,I}`: add the points `x' : J → X` and restrict the map off them. -/
noncomputable def unit {I J : Type} (x' : J → X) (q : Pt X Y I) : Pt X Y (J ⊕ I) :=
  ⟨(Sum.elim x' q.1.1, restrict x' q.1.2), fun p => by
    rw [restrict_eq_none, q.2 p, Set.Sum.elim_range]; rfl⟩

/-- Restriction off the points of `x' ∘ ψ` for a surjection `ψ` is restriction off `x'`. -/
theorem restrict_comp {J J' : Type} (x' : J' → X) (ψ : J → J') (hψ : Function.Surjective ψ)
    (m : X → Option Y) : restrict (x' ∘ ψ) m = restrict x' m := by
  unfold restrict
  rw [hψ.range_comp]

/-- The units are natural in surjections `φ : I ↠ I'`, `ψ : J ↠ J'`. -/
theorem unit_pull {I I' J J' : Type} (φ : I → I') (hφ : Function.Surjective φ) (ψ : J → J')
    (hψ : Function.Surjective ψ) (x' : J' → X) (q : Pt X Y I') :
    unit (x' ∘ ψ) (pull φ hφ q) = pull (Sum.map ψ φ) (hψ.sumMap hφ) (unit x' q) :=
  Pt.ext (funext fun k => by cases k <;> rfl) (restrict_comp x' ψ hψ q.1.2)

/-- Restricting off `x ⊔ y` is restricting off `y`, then off `x`. -/
theorem restrict_sumElim {K J : Type} (x : K → X) (y : J → X) (m : X → Option Y) :
    restrict (Sum.elim x y) m = restrict x (restrict y m) := by
  funext p
  unfold restrict
  rw [Set.Sum.elim_range]
  by_cases hx : p ∈ Set.range x <;> by_cases hy : p ∈ Set.range y <;> simp [hx, hy]

/-- The units are associative, up to `(K ⊔ J) ⊔ I ≅ K ⊔ (J ⊔ I)`. -/
theorem unit_assoc {K J I : Type} (x : K → X) (y : J → X) (q : Pt X Y I) :
    unit (Sum.elim x y) q = pull (Equiv.sumAssoc K J I) (Equiv.surjective _) (unit x (unit y q)) :=
  Pt.ext (funext fun k => by rcases k with (k | j) | i <;> rfl) (restrict_sumElim x y q.1.2)

/-- Restricting a point's map off its own marked points changes nothing. -/
theorem restrict_self {I : Type} (q : Pt X Y I) : restrict q.1.1 q.1.2 = q.1.2 := by
  funext p
  unfold restrict
  split_ifs with h
  · exact ((q.2 p).2 h).symm
  · rfl

/-- The strong unit law: `unit_{I,I}(f(I)(z), z) = Z(id ⊔ id)(z)`. -/
theorem unit_diag {I : Type} (q : Pt X Y I) :
    unit q.1.1 q = pull (Sum.elim id id) (fun i => ⟨.inl i, rfl⟩) q :=
  Pt.ext (funext fun k => by cases k <;> rfl) (restrict_self q)

/-- Condition (2): along a surjection `φ : I ↠ J`, `w ↦ (f(J)(w), Z(φ)(w))` is a bijection
`Pt J → X^J ×_{X^I} Pt I`. -/
theorem bijective_toFiber {I J : Type} (φ : I → J) (hφ : Function.Surjective φ) :
    Function.Bijective (fun w : Pt X Y J =>
      (⟨(w.1.1, pull φ hφ w), rfl⟩ :
        {r : (J → X) × Pt X Y I // (fun i => r.1 (φ i)) = r.2.1.1})) := by
  refine ⟨fun w w' h => ?_, fun r => ?_⟩
  · have h' : (w.1.1, pull φ hφ w) = (w'.1.1, pull φ hφ w') := congrArg Subtype.val h
    exact Pt.ext (q := w) (q' := w') (congrArg (fun r => r.1) h')
      (congrArg (fun r => r.2.1.2) h')
  · refine ⟨⟨(r.1.1, r.1.2.1.2), fun p => ?_⟩, ?_⟩
    · have e : Set.range r.1.1 = Set.range r.1.2.1.1 := by
        rw [← r.2, ← hφ.range_comp r.1.1]; rfl
      rw [e]; exact r.1.2.2 p
    · obtain ⟨⟨x, q⟩, hr⟩ := r
      exact Subtype.ext (Prod.ext rfl (Pt.ext hr rfl))

/-- Lemma 2.4.4 on points: for any map `φ : J → I`, adding the points `x ∘ φ` to `(x, m)` is the
pull-back along `φ ⊔ id : J ⊔ I ↠ I`; the map is not restricted further. -/
theorem unit_comp_self {I J : Type} (φ : J → I) (q : Pt X Y I) :
    unit (q.1.1 ∘ φ) q = pull (Sum.elim φ id) (fun i => ⟨.inr i, rfl⟩) q := by
  refine Pt.ext (funext fun k => by cases k <;> rfl) ?_
  funext p
  show restrict (q.1.1 ∘ φ) q.1.2 p = q.1.2 p
  unfold restrict
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact ((q.2 p).2 ⟨φ j, hj⟩).symm
  · rfl

/-- The point of `Maps(ℕ, Bool)^rat_{ℕ^pt}` marked at `0` whose map is constantly `b` off `0`. -/
def constOffZero (b : Bool) : Pt ℕ Bool Unit :=
  ⟨(fun _ => 0, fun p => if p = 0 then none else some b), fun p => by
    by_cases h : p = 0 <;> simp [h, eq_comm]⟩

/-- Two different rational maps with the same marked point: the projection to `ℕ^pt` forgets. -/
theorem constOffZero_ne : constOffZero true ≠ constOffZero false := fun h => by
  have := congrFun (congrArg (fun q : Pt ℕ Bool Unit => q.1.2) h) 1
  simp [constOffZero] at this

/-- The point of `Maps(ℕ, Bool)^rat_{ℕ^pt}` marked at `0` whose map is `b` at `1` and `true`
elsewhere off `0`. -/
def bumpAtOne (b : Bool) : Pt ℕ Bool Unit :=
  ⟨(fun _ => 0, fun p => if p = 0 then none else if p = 1 then some b else some true), fun p => by
    by_cases h : p = 0
    · simp [h]
    · by_cases h1 : p = 1 <;> simp [h, h1, eq_comm]⟩

/-- The two points `bumpAtOne true` and `bumpAtOne false` differ (at `1`). -/
theorem bumpAtOne_ne : bumpAtOne true ≠ bumpAtOne false := fun h => by
  have := congrFun (congrArg (fun q : Pt ℕ Bool Unit => q.1.2) h) 1
  simp [bumpAtOne] at this

/-- Adding the point `1` to `bumpAtOne true` and to `bumpAtOne false` gives the same point: the
restriction forgets the value at `1`. -/
theorem unit_bumpAtOne :
    unit (fun _ : Unit => (1 : ℕ)) (bumpAtOne true) = unit (fun _ => 1) (bumpAtOne false) := by
  refine Pt.ext rfl (funext fun p => ?_)
  show restrict _ (bumpAtOne true).1.2 p = restrict _ (bumpAtOne false).1.2 p
  unfold restrict
  by_cases h : p = 1
  · have hp : p ∈ Set.range (fun _ : Unit => (1 : ℕ)) := ⟨(), h.symm⟩
    rw [if_pos hp, if_pos hp]
  · have hp : p ∉ Set.range (fun _ : Unit => (1 : ℕ)) := fun ⟨_, e⟩ => h e.symm
    rw [if_neg hp, if_neg hp]
    simp [bumpAtOne, h]

end RationalMapsDiscrete
