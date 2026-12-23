import Canon.Other.Proofs.Lemmas.Knot.Tangle.GluedClasses
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RegionTree

/-!
# Regions of glued drawings

When drawings are placed into the holes of an arc diagram, the regions of the parts that meet along
glued stretches are joined. The classes so formed make a tree for the glued pieces, and they are
the only labelling that does.
-/

namespace Canon.ArcCode

open Function Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : Fin d → Type}

/-- The rotation round the vertices of the glued drawing. -/
def gluedTurn (τ : ∀ i, A i → A i) : Remaining l A → Remaining l A :=
  Sum.map (fun a => ⟨a.1, τ a.1 a.2⟩) (finRotate l).symm

/-- The rotation of a piece, whose rim is read backwards. -/
def pieceTurn (τ : ∀ i, A i → A i) (i : Fin d) : A i ⊕ Fin (k i) → A i ⊕ Fin (k i) :=
  Sum.map (τ i) (finRotate (k i)).symm

theorem pieceTurn_injective {τ : ∀ i, A i → A i} (hτ : ∀ i, Injective (τ i)) (i : Fin d) :
    Injective (pieceTurn (k := k) τ i) :=
  (hτ i).sumMap (finRotate (k i)).symm.injective

theorem gluedTurn_injective {τ : ∀ i, A i → A i} (hτ : ∀ i, Injective (τ i)) :
    Injective (gluedTurn (l := l) τ) :=
  (injective_id.sigma_map hτ).sumMap (finRotate l).symm.injective

/-- The sum of a fibre of a map on two kinds of points, over the first kind. -/
theorem sum_filter_inl {α β U W : Type*} [Fintype α] [Fintype β] [DecidableEq U] [DecidableEq W]
    (f : α → U) (g : β → W) (φ : α ⊕ β → ZMod 2) (u : U) :
    ∑ x with Sum.map f g x = inl u, φ x = ∑ a with f a = u, φ (inl a) := by
  simp [Finset.sum_filter, Fintype.sum_sum_type]

/-- The sum of a fibre of a map on two kinds of points, over a second kind with one vertex. -/
theorem sum_filter_inr {α β U : Type*} [Fintype α] [Fintype β] [DecidableEq U]
    (f : α → U) (φ : α ⊕ β → ZMod 2) :
    ∑ x with Sum.map f (fun _ => ()) x = inr (), φ x = ∑ b, φ (inr b) := by
  simp [Finset.sum_filter, Fintype.sum_sum_type]

/-- A function fixed by one turn round a cycle is constant. -/
theorem finRotate_invariant {n : ℕ} {X : Type*} (φ : Fin n → X)
    (h : ∀ j, φ (finRotate n j) = φ j) (i j : Fin n) : φ i = φ j := by
  suffices key : ∀ j : Fin n, φ j = φ ⟨0, j.pos⟩ by rw [key i, key j]
  intro j
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => rfl
  | succ m ih =>
    have hrot : finRotate n ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
      have : NeZero n := ⟨by omega⟩
      apply Fin.ext
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      exact Nat.mod_eq_of_lt hm
    rw [← hrot, h]
    exact ih (by omega)

variable {c₀ R₀ : ℕ} {c₁ R₁ : Fin d → ℕ} (r₀ : Point k l → Fin R₀)
  (q₀ : ∀ i, k i = 0 → Fin R₀) (z₀ : Fin c₀ → Bool → Fin R₀)
  (r₁ : ∀ i, A i ⊕ Fin (k i) → Fin (R₁ i)) (q₁ : ∀ i, k i = 0 → Fin (R₁ i))
  (z₁ : ∀ i, Fin (c₁ i) → Bool → Fin (R₁ i)) (τ : ∀ i, A i → A i)
  {X : Type*} (π : Fin R₀ → X) (π' : ∀ i, Fin (R₁ i) → X)

/-- The regions of the parts are mapped alike where they meet along a hole. -/
def Compatible : Prop :=
  (∀ i j, π' i (r₁ i (inr ((finRotate (k i)).symm j))) = π (r₀ (inl ⟨i, j⟩))) ∧
    ∀ i h, π' i (q₁ i h) = π (q₀ i h)

/-- The images of the two corners at a point of the parts. -/
def sidesOf : GluePlace k l A → X × X :=
  Sum.elim
    (fun x => (π' x.1 (r₁ x.1 x.2), π' x.1 (r₁ x.1 (pieceTurn τ x.1 x.2))))
    fun x => (π (r₀ x), π (r₀ (turn k l x)))

variable {r₀ q₀ z₀ r₁ q₁ z₁ τ π π'} (D : ArcCode k l) {e : ∀ i, Equiv.Perm (A i ⊕ Fin (k i))}
  (he : ∀ i x, e i (e i x) = x) (hne : ∀ i x, e i x ≠ x)
  (h₀ : ∀ x, r₀ (turn k l (D.arc x)) = r₀ x)
  (h₁ : ∀ i x, r₁ i (pieceTurn τ i (e i x)) = r₁ i x)
  (hπ : Compatible r₀ q₀ r₁ q₁ π π')

variable (r₀ q₀ r₁ q₁) in
/-- Regions of the parts that meet along a hole. -/
def Meet (a b : Fin R₀ ⊕ Σ i, Fin (R₁ i)) : Prop :=
  (∃ i j, a = inl (r₀ (inl ⟨i, j⟩)) ∧ b = inr ⟨i, r₁ i (inr ((finRotate (k i)).symm j))⟩) ∨
    ∃ i h, a = inl (q₀ i h) ∧ b = inr ⟨i, q₁ i h⟩

variable (r₀ q₀ r₁ q₁) in
/-- The number of regions after joining those that meet. -/
noncomputable def numJoined : ℕ :=
  Nat.card (Quotient (Relation.EqvGen.setoid (Meet r₀ q₀ r₁ q₁)))

variable (r₀ q₀ r₁ q₁) in
/-- The number of the joined region of a region of a part. -/
noncomputable def joined (a : Fin R₀ ⊕ Σ i, Fin (R₁ i)) : Fin (numJoined r₀ q₀ r₁ q₁) :=
  Finite.equivFin _ (Quotient.mk'' a)

theorem joined_surjective : Surjective (joined r₀ q₀ r₁ q₁) :=
  (Finite.equivFin _).surjective.comp Quotient.mk''_surjective

theorem compatible_joined :
    Compatible r₀ q₀ r₁ q₁ (fun a => joined r₀ q₀ r₁ q₁ (inl a))
      fun i a => joined r₀ q₀ r₁ q₁ (inr ⟨i, a⟩) :=
  ⟨fun i j => congrArg (Finite.equivFin _) (Quotient.sound
      (Relation.EqvGen.symm _ _ (.rel _ _ (.inl ⟨i, j, rfl, rfl⟩)))),
    fun i h => congrArg (Finite.equivFin _) (Quotient.sound
      (Relation.EqvGen.symm _ _ (.rel _ _ (.inr ⟨i, h, rfl, rfl⟩))))⟩

/-- Compatible maps agree on regions that are joined. -/
theorem elim_eq_of_joined_eq {η : Fin R₀ → X} {η' : ∀ i, Fin (R₁ i) → X}
    (hη : Compatible r₀ q₀ r₁ q₁ η η') {a b : Fin R₀ ⊕ Σ i, Fin (R₁ i)}
    (h : joined r₀ q₀ r₁ q₁ a = joined r₀ q₀ r₁ q₁ b) :
    Sum.elim η (fun y => η' y.1 y.2) a = Sum.elim η (fun y => η' y.1 y.2) b := by
  refine Setoid.eqvGen_le (s := Setoid.ker (Sum.elim η fun y => η' y.1 y.2)) ?_
    (Quotient.exact' ((Finite.equivFin _).injective h))
  rintro _ _ (⟨i, j, rfl, rfl⟩ | ⟨i, h, rfl, rfl⟩)
  exacts [(hη.1 i j).symm, (hη.2 i h).symm]

include he h₀ h₁ in
theorem sidesOf_glueArc (x : GluePlace k l A) :
    sidesOf r₀ r₁ τ π π' (D.glueArc e x) = (sidesOf r₀ r₁ τ π π' x).swap := by
  rcases x with ⟨i, x⟩ | x
  · have h := h₁ i (e i x)
    rw [he] at h
    exact Prod.ext (congrArg (π' i) h.symm) (congrArg (π' i) (h₁ i x))
  · have h := h₀ (D.arc x)
    rw [D.arc_arc] at h
    exact Prod.ext (congrArg π h.symm) (congrArg π (h₀ x))

include hπ in
theorem sidesOf_glueSwap (x : GluePlace k l A) (hx : glueSwap x ≠ x) :
    sidesOf r₀ r₁ τ π π' (glueSwap x) = (sidesOf r₀ r₁ τ π π' x).swap := by
  have key : ∀ i j, π' i (r₁ i (inr j)) = π (r₀ (inl ⟨i, finRotate (k i) j⟩)) := fun i j => by
    have := hπ.1 i (finRotate (k i) j)
    rwa [Equiv.symm_apply_apply] at this
  rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o
  · exact absurd rfl hx
  · exact Prod.ext (hπ.1 i j).symm (key i j).symm
  · exact Prod.ext (key i j) (hπ.1 i j)
  · exact absurd rfl hx

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

omit [∀ i, Fintype (A i)] in
include he h₀ h₁ hπ in
/-- Along a path or loop the pair of regions at the sides stays the same up to order. -/
theorem sidesOf_of_glueSetoid {x y : GluePlace k l A} (h : D.glueSetoid e x y) :
    s((sidesOf r₀ r₁ τ π π' x).1, (sidesOf r₀ r₁ τ π π' x).2) =
      s((sidesOf r₀ r₁ τ π π' y).1, (sidesOf r₀ r₁ τ π π' y).2) := by
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · rw [sidesOf_glueArc D he h₀ h₁]
      exact Sym2.eq_swap
    · by_cases hx : glueSwap x = x
      · rw [hx]
      · rw [sidesOf_glueSwap hπ x hx]
        exact Sym2.eq_swap
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include he h₀ h₁ hπ in
/-- At the two ends of a path the sides are exchanged. -/
theorem sidesOf_pathPartner (a : Remaining l A) :
    sidesOf r₀ r₁ τ π π' (remainingIncl k (D.pathPartner he hne a)) =
      (sidesOf r₀ r₁ τ π π' (remainingIncl k a)).swap := by
  classical
  set S := sidesOf r₀ r₁ τ π π'
  set b := D.pathPartner he hne a
  have hab : D.glueSetoid e (remainingIncl k a) (remainingIncl k b) :=
    (D.mem_glueClass_iff he).1 (D.pathJoins_pathPartner he hne a).2
  -- follow the indicator of one region along the path
  have key : ∀ u : X, (if (S (remainingIncl k b)).1 = u then (1 : ZMod 2) else 0) =
      if (S (remainingIncl k a)).2 = u then 1 else 0 := by
    intro u
    let f : X → ZMod 2 := fun y => if y = u then 1 else 0
    let sum : Sym2 X → ZMod 2 := Sym2.lift ⟨fun p q => f p + f q, fun p q => add_comm _ _⟩
    have hc : ∀ x, D.glueSetoid e (remainingIncl k a) x →
        f (S x).1 + f (S x).2 = f (S (remainingIncl k a)).1 + f (S (remainingIncl k a)).2 :=
      fun x hx => (congrArg sum (sidesOf_of_glueSetoid D he h₀ h₁ hπ hx)).symm
    have := D.apply_pathPartner he hne a (fun x => f (S x).1)
      (f (S (remainingIncl k a)).1 + f (S (remainingIncl k a)).2)
      (fun x hx => by
        show f (S (D.glueArc e x)).1 = _
        rw [show S (D.glueArc e x) = _ from sidesOf_glueArc D he h₀ h₁ x, ← hc x hx, ← add_assoc,
          CharTwo.add_self_eq_zero, zero_add]
        rfl)
      (fun x hx hx' => by
        show f (S (glueSwap x)).1 = _
        rw [show S (glueSwap x) = _ from sidesOf_glueSwap hπ x hx', ← hc x hx, ← add_assoc,
          CharTwo.add_self_eq_zero, zero_add]
        rfl)
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
    exact this
  have hfst : (S (remainingIncl k b)).1 = (S (remainingIncl k a)).2 := by
    have := key (S (remainingIncl k a)).2
    rw [if_pos rfl] at this
    by_contra h
    rw [if_neg h] at this
    exact zero_ne_one this
  refine Prod.ext hfst ?_
  rcases Sym2.eq_iff.1 (sidesOf_of_glueSetoid D he h₀ h₁ hπ hab) with ⟨p, q⟩ | ⟨p, q⟩
  · exact q.symm.trans (hfst.symm.trans p.symm)
  · exact p.symm

variable (r₀ r₁ τ π π') in
/-- The region at a point of the glued drawing. -/
def gluedRegion (a : Remaining l A) : X :=
  (sidesOf r₀ r₁ τ π π' (remainingIncl k a)).1

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem gluedRegion_turn (a : Remaining l A) :
    gluedRegion r₀ r₁ τ π π' (gluedTurn τ a) = (sidesOf r₀ r₁ τ π π' (remainingIncl k a)).2 := by
  rcases a with a | o <;> rfl

variable (z₀ z₁ r₀ r₁ τ π π') in
/-- The regions at the sides of a closed arc of the glued drawing: those of the parts, and for a
loop those at a chosen point of it. -/
def gluedCircle (pick : {S // S ∈ D.loops e} → GluePlace k l A) :
    Fin c₀ ⊕ (Σ i, Fin (c₁ i)) ⊕ {S // S ∈ D.loops e} → Bool → X :=
  Sum.elim (fun i s => π (z₀ i s))
    (Sum.elim (fun x s => π' x.1 (z₁ x.1 x.2 s)) fun S s =>
      if s then (sidesOf r₀ r₁ τ π π' (pick S)).2 else (sidesOf r₀ r₁ τ π π' (pick S)).1)

variable {V : Fin d → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {w : ∀ i, A i → V i}
  (hτ : ∀ i, Injective (τ i)) (hw : ∀ i a, w i (τ i a) = w i a)
  (hpiece : ∀ i (g : A i ⊕ Fin (k i) → ZMod 2), (∀ x, g (e i x) = g x) →
    (∀ u, ∑ a with w i a = u, g (inl a) = 0) → ∑ j, g (inr j) = 0 →
    ∃ F : A i ⊕ Fin (k i) → ZMod 2, (∀ a, F (inl (τ i a)) = F (inl a) + g (inl a)) ∧
      (∀ j, F (inr ((finRotate (k i)).symm j)) = F (inr j) + g (inr j)) ∧
      ∀ x, F (e i x) = F x + g x)
  (ht₀ : RegionTree.IsTree D.arc (turn k l) c₀ r₀ z₀)
  (ht₁ : ∀ i, RegionTree.IsTree (e i) (pieceTurn τ i) (c₁ i) (r₁ i) (z₁ i))

include hτ hw hpiece ht₀ ht₁ hne he in
/-- The regions of the parts, joined where they meet, make a tree for the glued drawing. -/
theorem isTree_joined {c : ℕ}
    (ι : Fin c₀ ⊕ (Σ i, Fin (c₁ i)) ⊕ {S // S ∈ D.loops e} ≃ Fin c)
    (pick : {S // S ∈ D.loops e} → GluePlace k l A) (hpick : ∀ S, pick S ∈ S.1) :
    let π := fun a => joined r₀ q₀ r₁ q₁ (inl a)
    let π' := fun i a => joined r₀ q₀ r₁ q₁ (inr ⟨i, a⟩)
    RegionTree.IsTree (D.pathPartner he hne) (gluedTurn τ) c (gluedRegion r₀ r₁ τ π π')
      fun i => D.gluedCircle r₀ z₀ r₁ z₁ τ π π' pick (ι.symm i) := by
  classical
  intro π π'
  have hπ : Compatible r₀ q₀ r₁ q₁ π π' := compatible_joined
  have hcover : ∀ r, (∃ a, π a = r) ∨ ∃ i a, π' i a = r := by
    intro r
    obtain ⟨a | ⟨i, a⟩, rfl⟩ := joined_surjective r
    exacts [.inl ⟨a, rfl⟩, .inr ⟨i, a, rfl⟩]
  set S := sidesOf r₀ r₁ τ π π'
  have hv₀ : ∀ x : Point k l,
      Sum.map Sigma.fst (fun _ => ()) (turn k l x) = Sum.map Sigma.fst (fun _ => ()) x := by
    rintro (⟨i, j⟩ | o) <;> rfl
  have hv₁ : ∀ i x,
      Sum.map (w i) (fun _ => ()) (pieceTurn (k := k) τ i x) = Sum.map (w i) (fun _ => ()) x := by
    rintro i (a | j)
    · exact congrArg inl (hw i a)
    · rfl
  let v : Remaining l A → (Σ i, V i) ⊕ Unit := Sum.map (fun a => ⟨a.1, w a.1 a.2⟩) fun _ => ()
  have hv : ∀ x, v (gluedTurn τ x) = v x := by
    rintro (⟨i, a⟩ | o)
    · simp [v, gluedTurn, hw]
    · rfl
  have hvi : ∀ (g : Remaining l A → ZMod 2) i u,
      ∑ x with v x = inl ⟨i, u⟩, g x = ∑ a with w i a = u, g (inl ⟨i, a⟩) := by
    intro g i u
    rw [show ∑ x with v x = inl ⟨i, u⟩, g x =
      ∑ y with (⟨y.1, w y.1 y.2⟩ : Σ i, V i) = ⟨i, u⟩, g (inl y) from
        sum_filter_inl _ (fun _ => ()) g (⟨i, u⟩ : Σ i, V i)]
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sigma,
      Finset.sum_eq_single i (fun i' _ h => Finset.sum_eq_zero fun a _ => if_neg (by simp [h]))
        (by simp)]
    simp
  have hpotD : ∀ g : Point k l → ZMod 2, (∀ x, g (D.arc x) = g x) →
      (∀ u, ∑ x with Sum.map Sigma.fst (fun _ => ()) x = u, g x = 0) →
      ∃ F : Point k l → ZMod 2,
        (∀ x, F (turn k l x) = F x + g x) ∧ ∀ x, F (D.arc x) = F x + g x := by
    intro g hg hs
    refine D.exists_faceFunction hg (fun i => ?_) ?_
    · have h := hs (inl i)
      rw [sum_filter_inl, Finset.sum_filter, Fintype.sum_sigma] at h
      rw [Finset.sum_eq_single i (fun i' _ h => Finset.sum_eq_zero fun a _ => if_neg h) (by simp)]
        at h
      simpa using h
    · have h := hs (inr ())
      rwa [sum_filter_inr] at h
  have hpot₁ : ∀ i (g : A i ⊕ Fin (k i) → ZMod 2), (∀ x, g (e i x) = g x) →
      (∀ u, ∑ x with Sum.map (w i) (fun _ => ()) x = u, g x = 0) →
      ∃ F : A i ⊕ Fin (k i) → ZMod 2,
        (∀ x, F (pieceTurn τ i x) = F x + g x) ∧ ∀ x, F (e i x) = F x + g x := by
    intro i g hg hs
    obtain ⟨F, hF₁, hF₂, hF₃⟩ := hpiece i g hg
      (fun u => by rw [← sum_filter_inl (w i) (fun _ => ())]; exact hs (inl u))
      (by rw [← sum_filter_inr (w i)]; exact hs (inr ()))
    exact ⟨F, fun x => by rcases x with a | j; exacts [hF₁ a, hF₂ j], hF₃⟩
  obtain ⟨hface₀, hR₀, hconn₀, hsurj₀⟩ := (RegionTree.isTree_iff
    (v := (Sum.map Sigma.fst fun _ => () : Point k l → Fin d ⊕ Unit)) D.arc_arc (turn k l).injective
    hv₀ hpotD r₀ z₀).1 ht₀
  have htree₁ := fun i => (RegionTree.isTree_iff
    (v := (Sum.map (w i) fun _ => () : A i ⊕ Fin (k i) → V i ⊕ Unit)) (he i)
    (pieceTurn_injective hτ i) (hv₁ i) (hpot₁ i) (r₁ i) (z₁ i)).1 (ht₁ i)
  have hsides := fun x y => sidesOf_of_glueSetoid D he hface₀ (fun i => (htree₁ i).1) hπ (x := x) (y := y)
  refine (RegionTree.isTree_iff (v := v) (D.pathPartner_pathPartner he hne)
    (gluedTurn_injective hτ) hv ?_ _ _).2 ⟨?_, ?_, ?_, ?_⟩
  · intro g hg hs
    obtain ⟨F, hF₁, hF₂, hF₃⟩ := D.exists_faceFunction_pathPartner he hne τ
      (fun i f => ∀ u, ∑ a with w i a = u, f a = 0)
      (fun i f hf => by
        rw [← Finset.sum_fiberwise (g := w i)]
        exact Finset.sum_eq_zero fun u _ => hf u)
      hpiece hg (fun i u => (hvi g i u).symm.trans (hs _))
      (by rw [← sum_filter_inr (fun a : Σ i, A i => (⟨a.1, w a.1 a.2⟩ : Σ i, V i))]; exact hs _)
    exact ⟨F, fun x => by rcases x with ⟨i, a⟩ | o; exacts [hF₁ i a, hF₂ o], hF₃⟩
  · intro a
    rw [gluedRegion_turn, sidesOf_pathPartner D he hne hface₀ (fun i => (htree₁ i).1) hπ]
    rfl
  · exact (π ⟨0, hR₀⟩).pos
  -- a set of regions without boundary is constant
  · intro f hf hc a b
    have hfS : ∀ x, f (S x).1 = f (S x).2 := by
      intro x
      have key : ∀ y, D.glueSetoid e x y → f (S y).1 = f (S y).2 → f (S x).1 = f (S x).2 := by
        intro y hy h
        rcases Sym2.eq_iff.1 (hsides x y hy) with ⟨p, q⟩ | ⟨p, q⟩
        · rw [p, q, h]
        · rw [p, q, h]
      rcases D.exists_glueSetoid_or_mem_loops he x with ⟨a, ha⟩ | hmem
      · refine key _ ha ?_
        have := hf a
        rwa [gluedRegion_turn] at this
      · refine key (pick ⟨_, hmem⟩) ((D.mem_glueClass_iff he).1 (hpick ⟨_, hmem⟩)) ?_
        have := hc (ι (inr (inr ⟨_, hmem⟩)))
        simpa [gluedCircle, S] using this
    have h0 : ∀ p q, f (π p) = f (π q) := by
      refine hconn₀ (fun r => f (π r)) (fun x => hfS (inr x)) fun i => ?_
      have := hc (ι (inl i))
      simpa [gluedCircle] using this
    have h1 : ∀ i p q, f (π' i p) = f (π' i q) := by
      intro i
      refine (htree₁ i).2.2.1 (fun r => f (π' i r)) (fun x => hfS (inl ⟨i, x⟩)) fun j => ?_
      have := hc (ι (inr (inl ⟨i, j⟩)))
      simpa [gluedCircle] using this
    suffices key : ∀ r, f r = f (π ⟨0, hR₀⟩) from (key a).trans (key b).symm
    intro r
    rcases hcover r with ⟨p, rfl⟩ | ⟨i, p, rfl⟩
    · exact h0 p _
    · by_cases hk : k i = 0
      · rw [h1 i p (q₁ i hk), hπ.2 i hk, h0]
      · have j : Fin (k i) := ⟨0, Nat.pos_of_ne_zero hk⟩
        rw [h1 i p (r₁ i (inr ((finRotate (k i)).symm j))), hπ.1 i j, h0]
  -- every cycle with values on the closed arcs is a boundary
  · intro g ω hg hs
    let G : GluePlace k l A → ZMod 2 := fun x =>
      if h : D.glueClass e x ∈ D.loops e then ω (ι (inr (inr ⟨_, h⟩)))
      else if hp : ∃ a, D.glueSetoid e x (remainingIncl k a) then g hp.choose else 0
    have hclass : ∀ x y, D.glueSetoid e x y → D.glueClass e x = D.glueClass e y := by
      intro x y h
      ext z
      rw [D.mem_glueClass_iff he, D.mem_glueClass_iff he]
      exact ⟨fun h' => .trans _ _ _ (.symm _ _ h) h', fun h' => .trans _ _ _ h h'⟩
    have hGa : ∀ x a, D.glueSetoid e x (remainingIncl k a) → G x = g a := by
      intro x a ha
      have hnot : D.glueClass e x ∉ D.loops e := fun h =>
        (Finset.mem_filter.1 h).2 a ((D.mem_glueClass_iff he).2 ha)
      have hp : ∃ a, D.glueSetoid e x (remainingIncl k a) := ⟨a, ha⟩
      show (if h : D.glueClass e x ∈ D.loops e then _ else _) = _
      rw [dif_neg hnot, dif_pos hp]
      rcases D.eq_or_eq_pathPartner he hne (.trans _ _ _ (.symm _ _ ha) hp.choose_spec) with h | h
      · rw [h]
      · rw [h, hg]
    have hGR : ∀ x y, D.glueSetoid e x y → G x = G y := by
      intro x y h
      rcases D.exists_glueSetoid_or_mem_loops he y with ⟨a, ha⟩ | hy
      · rw [hGa y a ha, hGa x a (.trans _ _ _ h ha)]
      · have hx : D.glueClass e x ∈ D.loops e := hclass x y h ▸ hy
        show (if h : D.glueClass e x ∈ D.loops e then _ else _) =
          if h : D.glueClass e y ∈ D.loops e then _ else _
        rw [dif_pos hx, dif_pos hy]
        simp only [hclass x y h]
    have harc : ∀ x, G (D.glueArc e x) = G x := fun x => (hGR _ _ (.rel _ _ (.inl rfl))).symm
    have hswap : ∀ x, G (glueSwap x) = G x := fun x => (hGR _ _ (.rel _ _ (.inr rfl))).symm
    have hGg : ∀ a, G (remainingIncl k a) = g a := fun a => hGa _ a (.refl _)
    have hinner : ∀ i u, ∑ a with w i a = u, G (inl ⟨i, inl a⟩) = 0 := fun i u => by
      rw [← hs (inl ⟨i, u⟩), hvi]
      exact Finset.sum_congr rfl fun a _ => hGg (inl ⟨i, a⟩)
    have hedge : ∀ i, ∑ j, G (inl ⟨i, inr j⟩) = 0 := by
      intro i
      have h : ∑ x : A i ⊕ Fin (k i), G (inl ⟨i, x⟩) = 0 :=
        Gluing.sum_eq_zero_of_invariant (p := e i) (he i) (hne i) fun x => harc (inl ⟨i, x⟩)
      rw [Fintype.sum_sum_type, ← Finset.sum_fiberwise (g := w i)
        (f := fun a => G (inl ⟨i, inl a⟩)), Finset.sum_eq_zero fun u _ => hinner i u, zero_add] at h
      exact h
    obtain ⟨f₀, hf₀, hfz₀⟩ := hsurj₀ (fun x => G (inr x)) (fun i => ω (ι (inl i)))
      (fun x => harc (inr x)) fun u => by
        rcases u with i | u
        · rw [sum_filter_inl, Finset.sum_filter, Fintype.sum_sigma,
            Finset.sum_eq_single i (fun i' _ h => Finset.sum_eq_zero fun a _ => if_neg h) (by simp)]
          rw [← hedge i]
          exact Finset.sum_congr rfl fun j _ => by simpa [glueSwap] using hswap (inl ⟨i, inr j⟩)
        · rw [sum_filter_inr, ← hs (inr ())]
          rw [show ∑ x with v x = inr (), g x = ∑ o, g (inr o) from sum_filter_inr _ g]
          exact Finset.sum_congr rfl fun o _ => hGg (inr o)
    choose f₁ hf₁ hfz₁ using fun i => (htree₁ i).2.2.2 (fun x => G (inl ⟨i, x⟩))
      (fun j => ω (ι (inr (inl ⟨i, j⟩)))) (fun x => harc (inl ⟨i, x⟩)) fun u => by
        rcases u with u | u
        · rw [sum_filter_inl]; exact hinner i u
        · rw [sum_filter_inr]; exact hedge i
    let φ : ∀ i, Fin (k i) → ZMod 2 := fun i j =>
      f₀ (r₀ (inl ⟨i, j⟩)) + f₁ i (r₁ i (inr ((finRotate (k i)).symm j)))
    have hφ : ∀ i j, φ i (finRotate (k i) j) = φ i j := by
      intro i j
      have h₁ := hf₀ (inl ⟨i, j⟩)
      have h₂ := hf₁ i (inr j)
      have h₃ : G (inr (inl ⟨i, j⟩)) = G (inl ⟨i, inr j⟩) := hswap (inl ⟨i, inr j⟩)
      simp only [pieceTurn, Sum.map_inr] at h₂
      show f₀ (r₀ (turn k l (inl ⟨i, j⟩))) + f₁ i _ = f₀ _ + f₁ i _
      rw [Equiv.symm_apply_apply]
      grind
    let shift : Fin d → ZMod 2 := fun i =>
      if h : k i = 0 then f₀ (q₀ i h) + f₁ i (q₁ i h) else φ i ⟨0, Nat.pos_of_ne_zero h⟩
    have hfit : Compatible r₀ q₀ r₁ q₁ f₀ fun i a => f₁ i a + shift i := by
      refine ⟨fun i j => ?_, fun i h => ?_⟩
      · have hj : shift i = φ i j := by
          simp only [shift, dif_neg j.pos.ne']
          exact finRotate_invariant (φ i) (hφ i) _ _
        show f₁ i _ + shift i = f₀ _
        rw [hj]
        grind
      · simp only [shift, dif_pos h]
        grind
    let F : Fin (numJoined r₀ q₀ r₁ q₁) → ZMod 2 := fun r =>
      Sum.elim f₀ (fun y => f₁ y.1 y.2 + shift y.1) (surjInv joined_surjective r)
    have hFπ : ∀ a, F (π a) = f₀ a := fun a =>
      elim_eq_of_joined_eq hfit (surjInv_eq joined_surjective (π a))
    have hFπ' : ∀ i a, F (π' i a) = f₁ i a + shift i := fun i a =>
      elim_eq_of_joined_eq hfit (surjInv_eq joined_surjective (π' i a))
    have hFS : ∀ x, F (S x).1 + F (S x).2 = G x := by
      rintro (⟨i, x⟩ | x)
      · show F (π' i _) + F (π' i _) = _
        rw [hFπ', hFπ', ← hf₁ i x]
        grind
      · show F (π _) + F (π _) = _
        rw [hFπ, hFπ, ← hf₀ x]
    refine ⟨F, fun a => ?_, fun i => ?_⟩
    · rw [gluedRegion_turn]
      exact (hFS _).trans (hGg a)
    · obtain ⟨z, rfl⟩ := ι.surjective i
      rw [Equiv.symm_apply_apply]
      rcases z with i | ⟨i, j⟩ | C
      · exact (congrArg₂ (· + ·) (hFπ _) (hFπ _)).trans (hfz₀ i)
      · refine (congrArg₂ (· + ·) (hFπ' i _) (hFπ' i _)).trans ?_
        rw [← hfz₁ i j]
        grind
      · have hC : D.glueClass e (pick C) = C.1 := by
          ext z
          rw [D.mem_glueClass_iff he, D.mem_loop_iff he C.2 (hpick C)]
        refine (hFS (pick C)).trans ?_
        show (if h : D.glueClass e (pick C) ∈ D.loops e then _ else _) = _
        rw [dif_pos (hC ▸ C.2)]
        simp only [hC]

include hτ hw hpiece ht₀ ht₁ hne he in
/-- Any tree for the glued drawing on which the regions of the parts are mapped compatibly is the
one got by joining them. -/
theorem existsUnique_relabelling {c c' R R' : ℕ} {π : Fin R₀ → Fin R}
    {π' : ∀ i, Fin (R₁ i) → Fin R} {z : Fin c → Bool → Fin R} {ψ : Fin R₀ → Fin R'}
    {ψ' : ∀ i, Fin (R₁ i) → Fin R'} {z' : Fin c' → Bool → Fin R'}
    (ι : Fin c₀ ⊕ (Σ i, Fin (c₁ i)) ⊕ {S // S ∈ D.loops e} ≃ Fin c)
    (ι' : Fin c₀ ⊕ (Σ i, Fin (c₁ i)) ⊕ {S // S ∈ D.loops e} ≃ Fin c')
    (pick : {S // S ∈ D.loops e} → GluePlace k l A) (hpick : ∀ S, pick S ∈ S.1)
    (hπ : Compatible r₀ q₀ r₁ q₁ π π') (hψ : Compatible r₀ q₀ r₁ q₁ ψ ψ')
    (hz : ∀ i, s(z (ι i) false, z (ι i) true) =
      s(D.gluedCircle r₀ z₀ r₁ z₁ τ π π' pick i false,
        D.gluedCircle r₀ z₀ r₁ z₁ τ π π' pick i true))
    (hz' : ∀ i, s(z' (ι' i) false, z' (ι' i) true) =
      s(D.gluedCircle r₀ z₀ r₁ z₁ τ ψ ψ' pick i false,
        D.gluedCircle r₀ z₀ r₁ z₁ τ ψ ψ' pick i true))
    (ht : RegionTree.IsTree (D.pathPartner he hne) (gluedTurn τ) c (gluedRegion r₀ r₁ τ π π') z)
    (ht' : RegionTree.IsTree (D.pathPartner he hne) (gluedTurn τ) c' (gluedRegion r₀ r₁ τ ψ ψ')
      z') :
    ∃! ρ : Fin R ≃ Fin R', (∀ a, ψ a = ρ (π a)) ∧ ∀ i a, ψ' i a = ρ (π' i a) := by
  classical
  obtain rfl : c = c' := Fin.equiv_iff_eq.1 ⟨ι.symm.trans ι'⟩
  have htP := D.isTree_joined (q₀ := q₀) (q₁ := q₁) he hne hτ hw hpiece ht₀ ht₁ ι pick hpick
  set RP := numJoined r₀ q₀ r₁ q₁
  have hRπ : R = RP := by have h₁ := ht.2.1; have h₂ := htP.2.1; omega
  have hRψ : R' = RP := by have h₁ := ht'.2.1; have h₂ := htP.2.1; omega
  -- the joined regions map onto those of both trees
  have main : ∀ {S : ℕ} {η : Fin R₀ → Fin S} {η' : ∀ i, Fin (R₁ i) → Fin S}
      {y : Fin c → Bool → Fin S} (κ : Fin c₀ ⊕ (Σ i, Fin (c₁ i)) ⊕ {S // S ∈ D.loops e} ≃ Fin c),
      S = RP → Compatible r₀ q₀ r₁ q₁ η η' →
      (∀ i, s(y (κ i) false, y (κ i) true) = s(D.gluedCircle r₀ z₀ r₁ z₁ τ η η' pick i false,
        D.gluedCircle r₀ z₀ r₁ z₁ τ η η' pick i true)) →
      RegionTree.IsTree (D.pathPartner he hne) (gluedTurn τ) c (gluedRegion r₀ r₁ τ η η') y →
      ∀ r, (∃ a, η a = r) ∨ ∃ i a, η' i a = r := by
    intro S η η' y κ hS hη hy hty r
    have hsides : ∀ x, (∃ a, η a = (sidesOf r₀ r₁ τ η η' x).1) ∨
        ∃ i a, η' i a = (sidesOf r₀ r₁ τ η η' x).1 := by
      rintro (⟨i, x⟩ | x)
      exacts [.inr ⟨i, _, rfl⟩, .inl ⟨_, rfl⟩]
    have hsides₂ : ∀ x, (∃ a, η a = (sidesOf r₀ r₁ τ η η' x).2) ∨
        ∃ i a, η' i a = (sidesOf r₀ r₁ τ η η' x).2 := by
      rintro (⟨i, x⟩ | x)
      exacts [.inr ⟨i, _, rfl⟩, .inl ⟨_, rfl⟩]
    rcases RegionTree.region_hit hty r with ⟨x, rfl⟩ | ⟨i, s, rfl⟩ | hS1
    · exact hsides _
    · obtain ⟨u, rfl⟩ := κ.surjective i
      have hmem : y (κ u) s = D.gluedCircle r₀ z₀ r₁ z₁ τ η η' pick u false ∨
          y (κ u) s = D.gluedCircle r₀ z₀ r₁ z₁ τ η η' pick u true := by
        rcases Sym2.eq_iff.1 (hy u) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> cases s <;> simp [h, h']
      rcases hmem with h | h <;> rw [h] <;> rcases u with i | ⟨i, j⟩ | C
      all_goals first
        | exact .inl ⟨_, rfl⟩
        | exact .inr ⟨_, _, rfl⟩
        | exact hsides _
        | exact hsides₂ _
    · have hR₀ : 0 < R₀ := RegionTree.pos_of_isTree ht₀
      exact .inl ⟨⟨0, hR₀⟩, Fin.ext (by have := (η ⟨0, hR₀⟩).isLt; have := r.isLt; omega)⟩
  have hcoverπ := main ι hRπ hπ hz ht
  have hcoverψ := main ι' hRψ hψ hz' ht'
  -- a compatible pair factors through the joined regions
  have factor : ∀ {S : ℕ} (η : Fin R₀ → Fin S) (η' : ∀ i, Fin (R₁ i) → Fin S),
      Compatible r₀ q₀ r₁ q₁ η η' →
      ∃ h : Fin RP → Fin S, (∀ a, h (joined r₀ q₀ r₁ q₁ (inl a)) = η a) ∧
        ∀ i a, h (joined r₀ q₀ r₁ q₁ (inr ⟨i, a⟩)) = η' i a := fun η η' hη =>
    ⟨fun r => Sum.elim η (fun y => η' y.1 y.2) (surjInv joined_surjective r),
      fun a => elim_eq_of_joined_eq hη (surjInv_eq joined_surjective _),
      fun i a => elim_eq_of_joined_eq hη (surjInv_eq joined_surjective _)⟩
  obtain ⟨hA, hA₀, hA₁⟩ := factor π π' hπ
  obtain ⟨hB, hB₀, hB₁⟩ := factor ψ ψ' hψ
  have hbij : ∀ {S : ℕ} (h : Fin RP → Fin S), S = RP → Surjective h → Bijective h := by
    intro S h hS hs
    subst hS
    exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  have hAbij := hbij hA hRπ fun r => by
    rcases hcoverπ r with ⟨a, rfl⟩ | ⟨i, a, rfl⟩
    exacts [⟨_, hA₀ a⟩, ⟨_, hA₁ i a⟩]
  have hBbij := hbij hB hRψ fun r => by
    rcases hcoverψ r with ⟨a, rfl⟩ | ⟨i, a, rfl⟩
    exacts [⟨_, hB₀ a⟩, ⟨_, hB₁ i a⟩]
  let ρ := (Equiv.ofBijective hA hAbij).symm.trans (Equiv.ofBijective hB hBbij)
  have hρ : ∀ r, ρ (hA r) = hB r := fun r => by
    show hB ((Equiv.ofBijective hA hAbij).symm (Equiv.ofBijective hA hAbij r)) = hB r
    rw [Equiv.symm_apply_apply]
  refine ⟨ρ, ⟨fun a => ?_, fun i a => ?_⟩, fun ρ' hρ' => Equiv.ext fun r => ?_⟩
  · rw [← hA₀, hρ, hB₀]
  · rw [← hA₁, hρ, hB₁]
  · rcases hcoverπ r with ⟨a, rfl⟩ | ⟨i, a, rfl⟩
    · rw [← hρ'.1, ← hA₀, hρ, hB₀]
    · rw [← hρ'.2, ← hA₁, hρ, hB₁]

end Canon.ArcCode
