/-
Monic Temperley–Lieb diagrams (link states): bending the last bottom point to the top, adding
a strand, and the dichotomy on the last top point.
-/
import Canon.Lemmas.TemperleyLieb.Rank
import Canon.TemperleyLieb.Standard
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Monic diagrams and the last-point dichotomy

A crossingless diagram from `t` to `n` points is *monic* when no arc joins two of its bottom
points; these diagrams are the link states on `n` points with `t` unpaired points. This file
works with the raw pairings of `Canon.TemperleyLieb.Diagram`.

* `bendEquiv`, `bendPartner`, `unbendPartner`: the last bottom point of a strip is moved to the
  right end of its top edge, and back; crossingless pairings stay crossingless.
* `dropStrand`, `tensorPartner_dropStrand`: a pairing whose last bottom point is joined to its
  last top point is a pairing with one strand added on the right.
* `MonicDiagram t n`: the finite type of monic diagrams.
* `MonicDiagram.split`: every monic diagram from `t + 1` to `n + 1` points is either a monic
  diagram from `t` to `n` points with a strand added, or a monic diagram from `t + 2` to `n`
  points bent once; `MonicDiagram.splitZero` is the case without bottom points.
* `MonicDiagram.card_succ_succ`, `MonicDiagram.card_zero_succ`, `MonicDiagram.card_self`,
  `MonicDiagram.card_of_lt`: the resulting count.
-/

namespace TemperleyLiebB


variable {t n : ℕ}

/-- Move the last bottom point of a strip to the right end of its top edge: the boundary points
of a strip with `t + 1` bottom and `n` top points, read as those of a strip with `t` bottom and
`n + 1` top points. Positions along the boundary do not change. -/
def bendEquiv (t n : ℕ) : Fin (t + 1) ⊕ Fin n ≃ Fin t ⊕ Fin (n + 1) where
  toFun := Sum.elim (Fin.lastCases (Sum.inr (Fin.last n)) Sum.inl) fun j => Sum.inr j.castSucc
  invFun := Sum.elim (fun i => Sum.inl i.castSucc) (Fin.lastCases (Sum.inl (Fin.last t)) Sum.inr)
  left_inv := by
    rintro (a | j)
    · induction a using Fin.lastCases with
      | last => simp
      | cast i => simp
    · simp
  right_inv := by
    rintro (i | b)
    · simp
    · induction b using Fin.lastCases with
      | last => simp
      | cast j => simp

/-- The last bottom point becomes the last top point. -/
theorem bendEquiv_inl_last : bendEquiv t n (Sum.inl (Fin.last t)) = Sum.inr (Fin.last n) := by
  simp [bendEquiv]

/-- The other bottom points stay bottom points. -/
theorem bendEquiv_inl_castSucc (i : Fin t) :
    bendEquiv t n (Sum.inl i.castSucc) = Sum.inl i := by
  simp [bendEquiv]

/-- The top points stay top points. -/
theorem bendEquiv_inr (j : Fin n) : bendEquiv t n (Sum.inr j) = Sum.inr j.castSucc := by
  simp [bendEquiv]

/-- The last top point comes from the last bottom point. -/
theorem bendEquiv_symm_inr_last :
    (bendEquiv t n).symm (Sum.inr (Fin.last n)) = Sum.inl (Fin.last t) := by
  simp [bendEquiv]

/-- The other top points were top points. -/
theorem bendEquiv_symm_inr_castSucc (j : Fin n) :
    (bendEquiv t n).symm (Sum.inr j.castSucc) = Sum.inr j := by
  simp [bendEquiv]

/-- The bottom points were bottom points. -/
theorem bendEquiv_symm_inl (i : Fin t) :
    (bendEquiv t n).symm (Sum.inl i) = Sum.inl i.castSucc := by
  simp [bendEquiv]

/-- Bending the last bottom point to the top does not change positions along the boundary. -/
theorem boundaryPos_bendEquiv (x : Fin (t + 1) ⊕ Fin n) :
    boundaryPos (bendEquiv t n x) = boundaryPos x := by
  rcases x with a | j
  · induction a using Fin.lastCases with
    | last => rw [bendEquiv_inl_last]; simp [boundaryPos]
    | cast i => rw [bendEquiv_inl_castSucc]; simp [boundaryPos]
  · rw [bendEquiv_inr]; simp only [boundaryPos, Fin.val_castSucc]; omega

/-- The pairing of a strip after its last bottom point has been bent to the top. -/
def bendPartner (f : Fin (t + 1) ⊕ Fin n → Fin (t + 1) ⊕ Fin n) :
    Fin t ⊕ Fin (n + 1) → Fin t ⊕ Fin (n + 1) :=
  fun x => bendEquiv t n (f ((bendEquiv t n).symm x))

/-- The pairing of a strip after its last top point has been bent to the bottom. -/
def unbendPartner (g : Fin t ⊕ Fin (n + 1) → Fin t ⊕ Fin (n + 1)) :
    Fin (t + 1) ⊕ Fin n → Fin (t + 1) ⊕ Fin n :=
  fun x => (bendEquiv t n).symm (g (bendEquiv t n x))

/-- Bending down undoes bending up. -/
theorem unbendPartner_bendPartner (f : Fin (t + 1) ⊕ Fin n → Fin (t + 1) ⊕ Fin n) :
    unbendPartner (bendPartner f) = f := by
  funext x; simp [unbendPartner, bendPartner]

/-- Bending up undoes bending down. -/
theorem bendPartner_unbendPartner (g : Fin t ⊕ Fin (n + 1) → Fin t ⊕ Fin (n + 1)) :
    bendPartner (unbendPartner g) = g := by
  funext x; simp [unbendPartner, bendPartner]

/-- The bent pairing acts on bent points as the pairing acts on the points. -/
theorem bendPartner_apply (f : Fin (t + 1) ⊕ Fin n → Fin (t + 1) ⊕ Fin n)
    (x : Fin (t + 1) ⊕ Fin n) : bendPartner f (bendEquiv t n x) = bendEquiv t n (f x) := by
  simp [bendPartner]

/-- Bending the last bottom point of a crossingless pairing to the top gives a crossingless
pairing. -/
theorem IsDiagram.bendPartner {f : Fin (t + 1) ⊕ Fin n → Fin (t + 1) ⊕ Fin n}
    (hf : IsDiagram f) : IsDiagram (bendPartner f) := by
  obtain ⟨f1, f2, f3⟩ := hf
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
  · simp [TemperleyLiebB.bendPartner, f1]
  · apply f2 ((bendEquiv t n).symm x)
    simpa [TemperleyLiebB.bendPartner, Equiv.eq_symm_apply] using hx
  · obtain ⟨x, rfl⟩ := (bendEquiv t n).surjective x
    obtain ⟨y, rfl⟩ := (bendEquiv t n).surjective y
    rw [bendPartner_apply, bendPartner_apply]
    simp only [boundaryPos_bendEquiv]
    exact f3 x y

/-- Bending the last top point of a crossingless pairing to the bottom gives a crossingless
pairing. -/
theorem IsDiagram.unbendPartner {g : Fin t ⊕ Fin (n + 1) → Fin t ⊕ Fin (n + 1)}
    (hg : IsDiagram g) : IsDiagram (unbendPartner g) := by
  obtain ⟨g1, g2, g3⟩ := hg
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
  · simp [TemperleyLiebB.unbendPartner, g1]
  · apply g2 (bendEquiv t n x)
    simpa [TemperleyLiebB.unbendPartner, Equiv.symm_apply_eq] using hx
  · have h : ∀ w, boundaryPos ((bendEquiv t n).symm w) = boundaryPos w := fun w => by
      rw [← boundaryPos_bendEquiv, Equiv.apply_symm_apply]
    simp only [TemperleyLiebB.unbendPartner, h]
    intro h1 h2 h3
    exact g3 (bendEquiv t n x) (bendEquiv t n y) (by simpa [boundaryPos_bendEquiv] using h1)
      (by simpa [boundaryPos_bendEquiv] using h2) h3

/-! ### Adding a strand on the right -/

/-- The last bottom point of a pairing with one more strand on the right is joined to the last
top point. -/
theorem tensorPartner_id_one_inl_last (x : Fin t ⊕ Fin n → Fin t ⊕ Fin n) :
    tensorPartner x (idPartner 1) (Sum.inl (Fin.last t)) = Sum.inr (Fin.last n) := by
  have h := tensorPartner_apply x (idPartner 1) (Sum.inr (Sum.inl (0 : Fin 1)))
  rw [tensorEquiv_inr_inl] at h
  have e : Fin.natAdd t (0 : Fin 1) = Fin.last t := Fin.ext (by simp)
  rw [e] at h
  rw [h]
  simp only [Sum.map_inr, idPartner, Sum.swap_inl, tensorEquiv_inr_inr]
  exact congrArg Sum.inr (Fin.ext (by simp))

/-- The last top point of a pairing with one more strand on the right is joined to the last
bottom point. -/
theorem tensorPartner_id_one_inr_last (x : Fin t ⊕ Fin n → Fin t ⊕ Fin n) :
    tensorPartner x (idPartner 1) (Sum.inr (Fin.last n)) = Sum.inl (Fin.last t) := by
  have h := tensorPartner_apply x (idPartner 1) (Sum.inr (Sum.inr (0 : Fin 1)))
  rw [tensorEquiv_inr_inr] at h
  have e : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext (by simp)
  rw [e] at h
  rw [h]
  simp only [Sum.map_inr, idPartner, Sum.swap_inr, tensorEquiv_inr_inl]
  exact congrArg Sum.inl (Fin.ext (by simp))

/-- On the old points, a pairing with one more strand on the right is the old pairing. -/
theorem tensorPartner_id_one_inl (x : Fin t ⊕ Fin n → Fin t ⊕ Fin n) (u : Fin t ⊕ Fin n) :
    tensorPartner x (idPartner 1) (tensorEquiv t n 1 1 (Sum.inl u)) =
      tensorEquiv t n 1 1 (Sum.inl (x u)) := by
  rw [tensorPartner_apply]; rfl

/-- The two new points, in the coordinates of the juxtaposition. -/
theorem tensorEquiv_one_one_inr (v : Fin 1 ⊕ Fin 1) :
    tensorEquiv t n 1 1 (Sum.inr v) = Sum.elim (fun _ => Sum.inl (Fin.last t))
      (fun _ => Sum.inr (Fin.last n)) v := by
  rcases v with i | j
  · rw [tensorEquiv_inr_inl]
    exact congrArg Sum.inl (Fin.ext (by simp))
  · rw [tensorEquiv_inr_inr]
    exact congrArg Sum.inr (Fin.ext (by simp))

/-- The pairing with the last strand removed (meaningful when the last bottom point is joined to
the last top point). -/
def dropStrand (z : Fin (t + 1) ⊕ Fin (n + 1) → Fin (t + 1) ⊕ Fin (n + 1)) :
    Fin t ⊕ Fin n → Fin t ⊕ Fin n :=
  fun u => Sum.elim id (fun _ => u)
    ((tensorEquiv t n 1 1).symm (z (tensorEquiv t n 1 1 (Sum.inl u))))

/-- A pairing whose last bottom point is joined to its last top point acts on the other points
as the pairing with the last strand removed. -/
theorem apply_tensorEquiv_inl {z : Fin (t + 1) ⊕ Fin (n + 1) → Fin (t + 1) ⊕ Fin (n + 1)}
    (h1 : ∀ w, z (z w) = w) (hlast : z (Sum.inr (Fin.last n)) = Sum.inl (Fin.last t))
    (u : Fin t ⊕ Fin n) :
    z (tensorEquiv t n 1 1 (Sum.inl u)) = tensorEquiv t n 1 1 (Sum.inl (dropStrand z u)) := by
  have hlast' : z (Sum.inl (Fin.last t)) = Sum.inr (Fin.last n) := by rw [← hlast, h1]
  rcases hw : (tensorEquiv t n 1 1).symm (z (tensorEquiv t n 1 1 (Sum.inl u))) with u' | v
  · have : dropStrand z u = u' := by simp [dropStrand, hw]
    rw [this, ← hw, Equiv.apply_symm_apply]
  · exfalso
    have h2 : z (tensorEquiv t n 1 1 (Sum.inl u)) = tensorEquiv t n 1 1 (Sum.inr v) := by
      rw [← hw, Equiv.apply_symm_apply]
    have h3 := congrArg z h2
    rw [h1, tensorEquiv_one_one_inr] at h3
    rcases v with i | j
    · simp only [Sum.elim_inl, hlast'] at h3
      have e : tensorEquiv t n 1 1 (Sum.inr (Sum.inr (0 : Fin 1))) = Sum.inr (Fin.last n) :=
        tensorEquiv_one_one_inr _
      rw [← e] at h3
      exact Sum.inl_ne_inr ((tensorEquiv t n 1 1).injective h3)
    · simp only [Sum.elim_inr, hlast] at h3
      have e : tensorEquiv t n 1 1 (Sum.inr (Sum.inl (0 : Fin 1))) = Sum.inl (Fin.last t) :=
        tensorEquiv_one_one_inr _
      rw [← e] at h3
      exact Sum.inl_ne_inr ((tensorEquiv t n 1 1).injective h3)

/-- A pairing whose last bottom point is joined to its last top point is the pairing with the
last strand removed, with a strand added on the right. -/
theorem tensorPartner_dropStrand {z : Fin (t + 1) ⊕ Fin (n + 1) → Fin (t + 1) ⊕ Fin (n + 1)}
    (h1 : ∀ w, z (z w) = w) (hlast : z (Sum.inr (Fin.last n)) = Sum.inl (Fin.last t)) :
    tensorPartner (dropStrand z) (idPartner 1) = z := by
  have hlast' : z (Sum.inl (Fin.last t)) = Sum.inr (Fin.last n) := by rw [← hlast, h1]
  funext w
  obtain ⟨w, rfl⟩ := (tensorEquiv t n 1 1).surjective w
  rcases w with u | v
  · rw [tensorPartner_id_one_inl, apply_tensorEquiv_inl h1 hlast]
  · rw [tensorEquiv_one_one_inr]
    rcases v with i | j
    · simp only [Sum.elim_inl, tensorPartner_id_one_inl_last, hlast']
    · simp only [Sum.elim_inr, tensorPartner_id_one_inr_last, hlast]

/-- Removing the strand added on the right gives the pairing back. -/
theorem dropStrand_tensorPartner (x : Fin t ⊕ Fin n → Fin t ⊕ Fin n) :
    dropStrand (tensorPartner x (idPartner 1)) = x := by
  funext u
  simp [dropStrand, tensorPartner_id_one_inl]

/-- Removing the last strand of a crossingless pairing, when it joins the last bottom point to
the last top point, gives a crossingless pairing. -/
theorem IsDiagram.dropStrand {z : Fin (t + 1) ⊕ Fin (n + 1) → Fin (t + 1) ⊕ Fin (n + 1)}
    (hz : IsDiagram z) (hlast : z (Sum.inr (Fin.last n)) = Sum.inl (Fin.last t)) :
    IsDiagram (dropStrand z) := by
  obtain ⟨h1, h2, h3⟩ := hz
  have key := apply_tensorEquiv_inl h1 hlast
  have hinj : ∀ u u' : Fin t ⊕ Fin n,
      tensorEquiv t n 1 1 (Sum.inl u) = tensorEquiv t n 1 1 (Sum.inl u') → u = u' :=
    fun u u' h => Sum.inl_injective ((tensorEquiv t n 1 1).injective h)
  refine ⟨fun u => hinj _ _ ?_, fun u hu => ?_, fun u u' g1 g2 g3 => ?_⟩
  · rw [← key, ← key, h1]
  · apply h2 (tensorEquiv t n 1 1 (Sum.inl u))
    rw [key, hu]
  · apply h3 (tensorEquiv t n 1 1 (Sum.inl u)) (tensorEquiv t n 1 1 (Sum.inl u'))
    · simp only [boundaryPos_tensorEquiv_inl]; split_ifs <;> omega
    · rw [key]; simp only [boundaryPos_tensorEquiv_inl]; split_ifs <;> omega
    · rw [key, key]; simp only [boundaryPos_tensorEquiv_inl]; split_ifs <;> omega

/-! ### Monic diagrams and the last top point -/

/-- A crossingless diagram from `t` to `n` points in which no arc joins two bottom points: each
of the `t` bottom points is joined to a top point. These diagrams are the link states on `n`
points with `t` unpaired points. -/
def MonicDiagram (t n : ℕ) : Type :=
  {d : Diagram t n // d.IsMonic}

instance MonicDiagram.decidableEq (t n : ℕ) : DecidableEq (MonicDiagram t n) := by
  unfold MonicDiagram
  infer_instance

instance MonicDiagram.fintype (t n : ℕ) : Fintype (MonicDiagram t n) := by
  unfold MonicDiagram
  infer_instance

/-- Two monic diagrams with the same pairing are equal. -/
theorem MonicDiagram.ext {x y : MonicDiagram t n} (h : x.1.1 = y.1.1) : x = y :=
  Subtype.ext (Subtype.ext h)

/-- A monic diagram with one more strand on the right. -/
def MonicDiagram.addStrand (x : MonicDiagram t n) : MonicDiagram (t + 1) (n + 1) :=
  ⟨x.1.tensor (Diagram.id 1), fun a => by
    induction a using Fin.lastCases with
    | last => exact ⟨Fin.last n, tensorPartner_id_one_inl_last _⟩
    | cast i =>
      obtain ⟨j, hj⟩ := x.2 i
      refine ⟨j.castSucc, ?_⟩
      have h := tensorPartner_id_one_inl x.1.1 (Sum.inl i)
      rw [hj, tensorEquiv_inl_inl, tensorEquiv_inl_inr] at h
      exact h⟩

/-- A diagram whose last bottom point has been bent to the right end of the top edge. -/
def Diagram.bend (d : Diagram (t + 1) n) : Diagram t (n + 1) :=
  ⟨bendPartner d.1, d.2.bendPartner⟩

/-- Bending the last bottom point to the top loses nothing. -/
theorem Diagram.bend_injective :
    Function.Injective (Diagram.bend : Diagram (t + 1) n → Diagram t (n + 1)) := by
  intro a b h
  apply Subtype.ext
  have h' : bendPartner a.1 = bendPartner b.1 := congrArg Subtype.val h
  rw [← unbendPartner_bendPartner a.1, h', unbendPartner_bendPartner]

/-- A monic diagram whose last bottom point has been bent to the top. -/
def MonicDiagram.bend (y : MonicDiagram (t + 1) n) : MonicDiagram t (n + 1) :=
  ⟨y.1.bend, fun i => by
    obtain ⟨j, hj⟩ := y.2 i.castSucc
    refine ⟨j.castSucc, ?_⟩
    change bendEquiv t n (y.1.1 ((bendEquiv t n).symm (Sum.inl i))) = _
    rw [bendEquiv_symm_inl, hj, bendEquiv_inr]⟩

/-- In a monic diagram with one more strand, the last top point is joined to a bottom point. -/
theorem MonicDiagram.addStrand_inr_last (x : MonicDiagram t n) :
    x.addStrand.1.1 (Sum.inr (Fin.last n)) = Sum.inl (Fin.last t) :=
  tensorPartner_id_one_inr_last _

/-- In a bent monic diagram, the last top point is joined to a top point. -/
theorem MonicDiagram.bend_inr_last (y : MonicDiagram (t + 1) n) :
    ∃ j, y.bend.1.1 (Sum.inr (Fin.last n)) = Sum.inr j := by
  obtain ⟨j, hj⟩ := y.2 (Fin.last t)
  refine ⟨j.castSucc, ?_⟩
  change bendEquiv t n (y.1.1 ((bendEquiv t n).symm (Sum.inr (Fin.last n)))) = _
  rw [bendEquiv_symm_inr_last, hj, bendEquiv_inr]

/-- Adding a strand is injective. -/
theorem MonicDiagram.addStrand_injective :
    Function.Injective (MonicDiagram.addStrand : MonicDiagram t n → _) := by
  intro x y h
  apply MonicDiagram.ext
  have h' : tensorPartner x.1.1 (idPartner 1) = tensorPartner y.1.1 (idPartner 1) :=
    congrArg (fun z : MonicDiagram (t + 1) (n + 1) => z.1.1) h
  rw [← dropStrand_tensorPartner x.1.1, h', dropStrand_tensorPartner]

/-- Bending is injective. -/
theorem MonicDiagram.bend_injective :
    Function.Injective (MonicDiagram.bend : MonicDiagram (t + 1) n → _) := by
  intro x y h
  apply MonicDiagram.ext
  have h' : bendPartner x.1.1 = bendPartner y.1.1 :=
    congrArg (fun z : MonicDiagram t (n + 1) => z.1.1) h
  rw [← unbendPartner_bendPartner x.1.1, h', unbendPartner_bendPartner]

/-- In a monic diagram, if the last top point is joined to a bottom point, that point is the
last bottom point. -/
theorem MonicDiagram.eq_last_of_inr_last (z : MonicDiagram (t + 1) (n + 1)) {i : Fin (t + 1)}
    (h : z.1.1 (Sum.inr (Fin.last n)) = Sum.inl i) : i = Fin.last t := by
  obtain ⟨h1, h2, h3⟩ := z.1.2
  by_contra hne
  have hi : (i : ℕ) < t := lt_of_le_of_ne (Fin.le_last i) (fun e => hne (Fin.ext e))
  obtain ⟨j, hj⟩ := z.2 (Fin.last t)
  have hi' : z.1.1 (Sum.inl i) = Sum.inr (Fin.last n) := by rw [← h, h1]
  have hj' : (j : ℕ) < n := by
    refine lt_of_le_of_ne (Fin.le_last j) (fun e => hne ?_)
    have : j = Fin.last n := Fin.ext e
    rw [this] at hj
    have := congrArg z.1.1 hj
    rw [h1, h] at this
    exact (Sum.inl_injective this).symm
  apply h3 (Sum.inl i) (Sum.inl (Fin.last t))
  · simp only [boundaryPos, Fin.val_last]; exact hi
  · rw [hi']; simp only [boundaryPos, Fin.val_last]; omega
  · rw [hi', hj]; simp only [boundaryPos, Fin.val_last]; omega

/-- **Last-point dichotomy.** Every monic diagram from `t + 1` to `n + 1` points is, in exactly
one way, a monic diagram from `t` to `n` points with a strand added on the right, or a monic
diagram from `t + 2` to `n` points with its last bottom point bent to the top. -/
theorem MonicDiagram.sumElim_bijective :
    Function.Bijective (Sum.elim MonicDiagram.addStrand MonicDiagram.bend :
      MonicDiagram t n ⊕ MonicDiagram (t + 2) n → MonicDiagram (t + 1) (n + 1)) := by
  constructor
  · rintro (x | y) (x' | y') h
    · exact congrArg Sum.inl (MonicDiagram.addStrand_injective h)
    · exfalso
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      obtain ⟨j, hj⟩ := y'.bend_inr_last
      rw [← h, x.addStrand_inr_last] at hj
      exact Sum.inl_ne_inr hj
    · exfalso
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      obtain ⟨j, hj⟩ := y.bend_inr_last
      rw [h, x'.addStrand_inr_last] at hj
      exact Sum.inl_ne_inr hj
    · exact congrArg Sum.inr (MonicDiagram.bend_injective h)
  · intro z
    obtain ⟨h1, h2, h3⟩ := z.1.2
    rcases hz : z.1.1 (Sum.inr (Fin.last n)) with i | j
    · have hi := z.eq_last_of_inr_last hz
      rw [hi] at hz
      have key := apply_tensorEquiv_inl h1 hz
      refine ⟨Sum.inl ⟨⟨dropStrand z.1.1, z.1.2.dropStrand hz⟩, fun a => ?_⟩, ?_⟩
      · obtain ⟨b, hb⟩ := z.2 a.castSucc
        have := key (Sum.inl a)
        rw [tensorEquiv_inl_inl] at this
        change z.1.1 (Sum.inl a.castSucc) = _ at this
        rw [hb] at this
        rcases hd : dropStrand z.1.1 (Sum.inl a) with a' | b'
        · rw [hd, tensorEquiv_inl_inl] at this
          exact absurd this Sum.inr_ne_inl
        · exact ⟨b', hd⟩
      · apply MonicDiagram.ext
        exact tensorPartner_dropStrand h1 hz
    · have hjn : j ≠ Fin.last n := fun e => h2 _ (by rw [hz, e])
      refine ⟨Sum.inr ⟨⟨unbendPartner z.1.1, z.1.2.unbendPartner⟩, fun a => ?_⟩, ?_⟩
      · change ∃ b, (bendEquiv (t + 1) n).symm (z.1.1 (bendEquiv (t + 1) n (Sum.inl a))) = Sum.inr b
        induction a using Fin.lastCases with
        | last =>
          rw [bendEquiv_inl_last, hz]
          induction j using Fin.lastCases with
          | last => exact absurd rfl hjn
          | cast j' => exact ⟨j', bendEquiv_symm_inr_castSucc j'⟩
        | cast i =>
          rw [bendEquiv_inl_castSucc]
          obtain ⟨b, hb⟩ := z.2 i
          rw [hb]
          induction b using Fin.lastCases with
          | last =>
            exfalso
            have := congrArg z.1.1 hb
            rw [h1, hz] at this
            exact Sum.inl_ne_inr this
          | cast b' => exact ⟨b', bendEquiv_symm_inr_castSucc b'⟩
      · apply MonicDiagram.ext
        exact bendPartner_unbendPartner z.1.1

/-- The last-point dichotomy as a bijection. -/
noncomputable def MonicDiagram.split (t n : ℕ) :
    MonicDiagram t n ⊕ MonicDiagram (t + 2) n ≃ MonicDiagram (t + 1) (n + 1) :=
  Equiv.ofBijective _ MonicDiagram.sumElim_bijective

/-- The first summand of the dichotomy: a strand is added. -/
theorem MonicDiagram.split_inl (x : MonicDiagram t n) :
    MonicDiagram.split t n (Sum.inl x) = x.addStrand := rfl

/-- The second summand of the dichotomy: the last bottom point is bent to the top. -/
theorem MonicDiagram.split_inr (y : MonicDiagram (t + 2) n) :
    MonicDiagram.split t n (Sum.inr y) = y.bend := rfl

/-- Without bottom points, every monic diagram is a bent one. -/
theorem MonicDiagram.bend_bijective_zero :
    Function.Bijective (MonicDiagram.bend : MonicDiagram 1 n → MonicDiagram 0 (n + 1)) := by
  refine ⟨MonicDiagram.bend_injective, fun z => ?_⟩
  obtain ⟨h1, h2, h3⟩ := z.1.2
  rcases hz : z.1.1 (Sum.inr (Fin.last n)) with i | j
  · exact i.elim0
  · have hjn : j ≠ Fin.last n := fun e => h2 _ (by rw [hz, e])
    refine ⟨⟨⟨unbendPartner z.1.1, z.1.2.unbendPartner⟩, fun a => ?_⟩, ?_⟩
    · change ∃ b, (bendEquiv 0 n).symm (z.1.1 (bendEquiv 0 n (Sum.inl a))) = Sum.inr b
      have ha : a = Fin.last 0 := Fin.ext (by have := a.isLt; simp only [Fin.val_last]; omega)
      rw [ha, bendEquiv_inl_last, hz]
      induction j using Fin.lastCases with
      | last => exact absurd rfl hjn
      | cast j' => exact ⟨j', bendEquiv_symm_inr_castSucc j'⟩
    · apply MonicDiagram.ext
      exact bendPartner_unbendPartner z.1.1

/-- The dichotomy without bottom points, as a bijection. -/
noncomputable def MonicDiagram.splitZero (n : ℕ) : MonicDiagram 1 n ≃ MonicDiagram 0 (n + 1) :=
  Equiv.ofBijective _ MonicDiagram.bend_bijective_zero

/-- The bijection without bottom points is bending. -/
theorem MonicDiagram.splitZero_apply (y : MonicDiagram 1 n) :
    MonicDiagram.splitZero n y = y.bend := rfl

/-! ### Counting monic diagrams -/

/-- The number of monic diagrams obeys the recursion of the last-point dichotomy. -/
theorem MonicDiagram.card_succ_succ (t n : ℕ) :
    Fintype.card (MonicDiagram (t + 1) (n + 1)) =
      Fintype.card (MonicDiagram t n) + Fintype.card (MonicDiagram (t + 2) n) := by
  rw [← Fintype.card_sum]
  exact (Fintype.card_congr (MonicDiagram.split t n)).symm

/-- The number of monic diagrams without bottom points. -/
theorem MonicDiagram.card_zero_succ (n : ℕ) :
    Fintype.card (MonicDiagram 0 (n + 1)) = Fintype.card (MonicDiagram 1 n) :=
  (Fintype.card_congr (MonicDiagram.splitZero n)).symm

/-- The identity diagram, as a monic diagram. -/
def MonicDiagram.one (n : ℕ) : MonicDiagram n n :=
  ⟨⟨idPartner n, isDiagram_idPartner n⟩, fun i => ⟨i, rfl⟩⟩

/-- The only monic diagram between equal numbers of points is the identity. -/
theorem MonicDiagram.eq_one (x : MonicDiagram n n) : x = MonicDiagram.one n := by
  apply MonicDiagram.ext
  refine x.1.2.eq_idPartner fun a a' h => ?_
  obtain ⟨j, hj⟩ := x.2 a
  rw [hj] at h
  exact Sum.inr_ne_inl h

/-- There is exactly one monic diagram between equal numbers of points. -/
theorem MonicDiagram.card_self (n : ℕ) : Fintype.card (MonicDiagram n n) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨MonicDiagram.one n, MonicDiagram.eq_one⟩

/-- There is no monic diagram with more bottom points than top points. -/
theorem MonicDiagram.isEmpty_of_lt (h : n < t) : IsEmpty (MonicDiagram t n) :=
  ⟨fun x => by
    obtain ⟨a, a', ha⟩ := exists_inl_inl_of_lt x.1.2.1 h
    obtain ⟨j, hj⟩ := x.2 a
    rw [hj] at ha
    exact Sum.inr_ne_inl ha⟩

/-- The number of monic diagrams with more bottom points than top points is zero. -/
theorem MonicDiagram.card_of_lt (h : n < t) : Fintype.card (MonicDiagram t n) = 0 := by
  have := MonicDiagram.isEmpty_of_lt h
  exact Fintype.card_eq_zero

end TemperleyLiebB
