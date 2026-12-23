/-
Caps and cups under the closure of strands to several circles.
-/
import Canon.Lemmas.StrandChord.Closures
import Canon.Lemmas.StrandChord.GlueBead
import Canon.Lemmas.ChordDiagram.Splice

/-!
# Caps and cups under the closure to several circles

Turn some strands of a chord diagram upside down and join the strands of each circle to a closed
curve, in the order of a list.  The result does not change when the strands are first glued end
to end into longer strands, as long as the pieces of each glued strand follow one another in the
list of their circle from the top piece down (`ChordAlgebra.closures_glue`), nor when the lists
of the circles are rotated (`ChordAlgebra.closures_of_isRotated`).  Hence the rules for caps and
cups of a gluing hold for the closure: when a turned strand `u` is followed on its circle by a
strand `y` that is not turned, an upper factor cabled along `u` and `y` may be replaced by the
same factor with these two strands deleted (`ChordAlgebra.closures_glue_pull_mul_of_cap`), and
when `u` is not turned and `y` is turned the same holds for lower factors
(`ChordAlgebra.closures_glue_mul_pull_of_cup`).  With the rule for factors placed on the two
strands of a cap or of a cup, this says that every linear map that factors through the closure
has a cap, or a cup, on these strands (`ChordAlgebra.hasCap_comp_closures_comp_glue`,
`ChordAlgebra.hasCup_comp_closures_comp_glue`).

The proofs glue the strands of each circle into one strand
(`ChordAlgebra.circlePiece`, `ChordAlgebra.closures_glue_circlePiece`), after a rotation that
brings the two strands to the head of the list of their circle.
-/

namespace StrandChord

open ChordDiagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {k : ℕ}

attribute [local instance] decidableEqPlace

namespace Diagram

variable (R : Type*) [CommRing R]

/-- The class of the closure of a glued diagram: it is the class of the closure of the diagram,
each strand turned as in the gluing, along lists of the strands in which a strand comes before
another when its glued strand comes first, or when both are pieces of one glued strand and it is
the higher piece. -/
theorem closuresClass_glue {comp : ι → Fin k} {o : Fin k → List ι} (ho : ∀ s, s ∈ o (comp s))
    {comp' : κ → Fin k} {o' : Fin k → List κ} (ho' : ∀ s, s ∈ o' (comp' s)) {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) (hcomp : ∀ s, comp' (p s).1 = comp s)
    (horder : ∀ a b, comp a = comp b → (o (comp a)).idxOf a < (o (comp a)).idxOf b →
      (o' (comp a)).idxOf (p a).1 < (o' (comp a)).idxOf (p b).1 ∨
        ((p a).1 = (p b).1 ∧ (p b).2 < (p a).2))
    (D : Diagram ι) :
    (D.glue p r).closuresClass R comp' o' =
      (D.glue (fun s => (s, 0)) r).closuresClass R comp o := by
  have hp0 : Function.Injective (fun s : ι => (s, 0)) := fun a b h => (Prod.mk.inj h).1
  unfold glue
  rw [closuresClass_ofRaw R ho' (isValid_image_gluePt hp r D),
    closuresClass_ofRaw R ho (isValid_image_gluePt hp0 r D), Finset.image_image,
    Finset.image_image, ← Sym2.map_comp, ← Sym2.map_comp]
  set M := 2 * D.degree with hM
  refine Space.ofLines_image_congr R D.chords (walksKey comp o ∘ gluePt (fun s => (s, 0)) r M)
    (walksKey comp' o' ∘ gluePt p r M) walksCirc walksCirc (Raw.points D.chords : Set (ι × ℕ))
    (fun c hc x hx => Raw.mem_points.mpr ⟨c, hc, hx⟩) ?_ (fun x _ => hcomp x.1) ?_
  · intro x hx y hy h
    exact gluePt_injOn hp0 r (D.snd_lt_two_mul_degree hx) (D.snd_lt_two_mul_degree hy)
      (walksKey_injective ho h)
  · intro x hx y hy hc h
    have hx' := D.snd_lt_two_mul_degree hx
    have hy' := D.snd_lt_two_mul_degree hy
    have hc' : comp x.1 = comp y.1 := hc
    have h0 := (walksKey_lt_walksKey (x := gluePt (fun s => (s, 0)) r M x)
      (y := gluePt (fun s => (s, 0)) r M y) hc').mp h
    have hc'' : comp' (p x.1).1 = comp' (p y.1).1 := by rw [hcomp, hcomp, hc']
    refine (walksKey_lt_walksKey (x := gluePt p r M x) (y := gluePt p r M y) hc'').mpr ?_
    have e1 : comp' (gluePt p r M x).1 = comp x.1 := hcomp x.1
    rw [e1]
    rcases h0 with h1 | ⟨h1, h2⟩
    · rcases horder x.1 y.1 hc' h1 with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      · exact Or.inr ⟨congrArg (fun a => (o' (comp x.1)).idxOf a) h3,
          (gluePt_lt_iff hp r hy' hx' h3.symm).mpr (Or.inl h4)⟩
    · have hxy : x.1 = y.1 := (List.idxOf_inj (ho x.1)).1 h1
      have h5 := (gluePt_lt_iff hp0 r hy' hx' hxy.symm).mp h2
      rcases h5 with h5 | h5
      · exact absurd h5 (lt_irrefl _)
      · exact Or.inr ⟨congrArg (fun a => (o' (comp x.1)).idxOf (p a).1) hxy,
          (gluePt_lt_iff hp r hy' hx' (by rw [hxy])).mpr (Or.inr h5)⟩

/-- Rotating the lists of the circles does not change the class of the closure. -/
theorem closuresClass_of_isRotated {comp : ι → Fin k} {o o₂ : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (hrot : ∀ i, o i ~r o₂ i)
    (D : Diagram ι) : D.closuresClass R comp o₂ = D.closuresClass R comp o := by
  classical
  have ho₂ : ∀ s i, s ∈ o₂ i ↔ comp s = i := fun s i => (hrot i).mem_iff.symm.trans (ho s i)
  have hnd₂ : ∀ i, (o₂ i).Nodup := fun i => (hrot i).nodup_iff.mp (hnd i)
  have hD : D.glue (fun s => (s, 0)) (fun _ => false) = D :=
    glue_eq_self fun _ _ => ⟨rfl, rfl⟩
  set S : List (Finset (Sym2 (ι × ℕ))) :=
    ((chordPoints D.chords).image (chordsAt D.chords)).toList with hS
  have ha : ∀ x ∈ chordPoints D.chords, ∀ z ∈ chordPoints D.chords,
      S.idxOf (chordsAt D.chords x) = S.idxOf (chordsAt D.chords z) →
        chordsAt D.chords x = chordsAt D.chords z := by
    intro x hx z _ h
    refine (List.idxOf_inj ?_).1 h
    rw [hS, Finset.mem_toList]
    exact Finset.mem_image_of_mem _ hx
  have h1 := closuresClass_glue_turn R ho hnd (fun _ => false) D S.idxOf ha
  have h2 := closuresClass_glue_turn R ho₂ hnd₂ (fun _ => false) D S.idxOf ha
  rw [hD] at h1 h2
  rw [h1, h2]
  refine Space.ofWords_of_isRotated R fun i => ?_
  have h3 : ∀ l l' : List ι, l ~r l' → (l.flatMap fun x =>
      if (fun _ : ι => false) x = true then (D.strandLetters x).reverse
      else D.strandLetters x) ~r (l'.flatMap fun x =>
      if (fun _ : ι => false) x = true then (D.strandLetters x).reverse
      else D.strandLetters x) := by
    rintro l l' ⟨n, rfl⟩
    rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
    conv_lhs => rw [← List.take_append_drop (n % l.length) l, List.flatMap_append]
    exact List.isRotated_append
  exact (h3 _ _ (hrot i)).map _

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- **The closure after gluing.**  The closure of a glued element is the closure of the element,
each strand turned as in the gluing, along lists of the strands in which a strand comes before
another when its glued strand comes first, or when both are pieces of one glued strand and it is
the higher piece. -/
theorem closures_glue {comp : ι → Fin k} {o : Fin k → List ι} (ho : ∀ s, s ∈ o (comp s))
    {comp' : κ → Fin k} {o' : Fin k → List κ} (ho' : ∀ s, s ∈ o' (comp' s)) {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) (hcomp : ∀ s, comp' (p s).1 = comp s)
    (horder : ∀ a b, comp a = comp b → (o (comp a)).idxOf a < (o (comp a)).idxOf b →
      (o' (comp a)).idxOf (p a).1 < (o' (comp a)).idxOf (p b).1 ∨
        ((p a).1 = (p b).1 ∧ (p b).2 < (p a).2))
    (x : ChordAlgebra R ι) :
    closures R comp' o' (glue R p r x) = closures R comp o (glue R (fun s => (s, 0)) r x) := by
  have hp0 : Function.Injective (fun s : ι => (s, 0)) := fun a b h => (Prod.mk.inj h).1
  have key : (closures R comp' o').comp (glue R p r) =
      (closures R comp o).comp (glue R (fun s => (s, 0)) r) := by
    refine LinearMap.ext_on (span_range_of R) ?_
    rintro _ ⟨D, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, glue_of R hp, glue_of R hp0, map_zsmul,
      map_zsmul, closures_of R ho', closures_of R ho,
      Diagram.closuresClass_glue R ho ho' hp r hcomp horder]
  exact DFunLike.congr_fun key x

/-- Rotating the lists of the circles does not change the closure. -/
theorem closures_of_isRotated {comp : ι → Fin k} {o o₂ : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (hrot : ∀ i, o i ~r o₂ i) :
    closures R comp o₂ = closures R comp o := by
  have ho' : ∀ s : ι, s ∈ o (comp s) := fun s => (ho s _).mpr rfl
  have ho₂' : ∀ s : ι, s ∈ o₂ (comp s) := fun s => (hrot _).mem_iff.mp (ho' s)
  refine LinearMap.ext_on (span_range_of R) ?_
  rintro _ ⟨D, rfl⟩
  rw [closures_of R ho₂', closures_of R ho', Diagram.closuresClass_of_isRotated R ho hnd hrot]

/-- The gluing of the strands of each circle into one strand: the strands of the list of a
circle are its pieces, the first strand of the list on top. -/
def circlePiece (comp : ι → Fin k) (o : Fin k → List ι) (s : ι) : Fin k × ℕ :=
  (comp s, (o (comp s)).length - (o (comp s)).idxOf s)

/-- Different strands are different pieces of the circles. -/
theorem circlePiece_injective {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s, s ∈ o (comp s)) : Function.Injective (circlePiece comp o) := by
  intro a b h
  have h1 : comp a = comp b := (Prod.mk.inj h).1
  have h2 : (o (comp a)).length - (o (comp a)).idxOf a =
      (o (comp b)).length - (o (comp b)).idxOf b := (Prod.mk.inj h).2
  rw [← h1] at h2
  have ha : (o (comp a)).idxOf a < (o (comp a)).length := List.idxOf_lt_length_of_mem (ho a)
  have hb : (o (comp a)).idxOf b < (o (comp a)).length :=
    List.idxOf_lt_length_of_mem (h1 ▸ ho b)
  exact (List.idxOf_inj (ho a)).1 (by omega)

/-- The closure of the strands, each turned or not, is the closure of the circles after the
strands of each circle are glued into one strand. -/
theorem closures_glue_circlePiece {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s, s ∈ o (comp s)) (r : ι → Bool) (x : ChordAlgebra R ι) :
    closures R (id : Fin k → Fin k) (fun i => [i]) (glue R (circlePiece comp o) r x) =
      closures R comp o (glue R (fun s => (s, 0)) r x) := by
  refine closures_glue R ho (fun s => List.mem_singleton_self s) (circlePiece_injective ho) r
    (fun _ => rfl) (fun a b hab hlt => Or.inr ⟨hab, ?_⟩) x
  have hb : (o (comp a)).idxOf b < (o (comp a)).length :=
    List.idxOf_lt_length_of_mem (hab ▸ ho b)
  show (o (comp b)).length - (o (comp b)).idxOf b < (o (comp a)).length - (o (comp a)).idxOf a
  rw [← hab]
  omega

/-- The two pieces at the head of the list of a circle, and the other pieces of the circle. -/
private theorem circlePiece_head {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) {u y : ι} (huy : u ≠ y) {l : List ι}
    (hhead : o (comp u) = u :: y :: l) :
    (circlePiece comp o y).1 = (circlePiece comp o u).1 ∧
      (circlePiece comp o y).2 < (circlePiece comp o u).2 ∧
      ∀ a, (circlePiece comp o a).1 = (circlePiece comp o u).1 →
        (circlePiece comp o a).2 ≤ (circlePiece comp o y).2 ∨
          (circlePiece comp o u).2 ≤ (circlePiece comp o a).2 := by
  have hyc : comp y = comp u := (ho y _).mp (by rw [hhead]; simp)
  have hiu : (o (comp u)).idxOf u = 0 := by rw [hhead, List.idxOf_cons_self]
  have hiy : (o (comp u)).idxOf y = 1 := by
    rw [hhead, List.idxOf_cons_ne _ huy, List.idxOf_cons_self]
  have hlen : (o (comp u)).length = l.length + 2 := by rw [hhead]; rfl
  refine ⟨hyc, ?_, fun a ha => ?_⟩
  · show (o (comp y)).length - (o (comp y)).idxOf y <
      (o (comp u)).length - (o (comp u)).idxOf u
    rw [hyc, hiu, hiy, hlen]
    omega
  · have hac : comp a = comp u := ha
    show (o (comp a)).length - (o (comp a)).idxOf a ≤
        (o (comp y)).length - (o (comp y)).idxOf y ∨
      (o (comp u)).length - (o (comp u)).idxOf u ≤
        (o (comp a)).length - (o (comp a)).idxOf a
    rw [hac, hyc, hiu, hiy]
    by_cases hau : a = u
    · right
      rw [hau, hiu]
    · left
      have : (o (comp u)).idxOf a ≠ 0 := by
        rw [hhead, List.idxOf_cons_ne _ (Ne.symm hau)]
        exact Nat.succ_ne_zero _
      omega

/-- A turned strand `u` followed by a strand `y` that is not turned, at the head of the list of
their circle, form a cap of the gluing of the circles. -/
theorem isCap_circlePiece {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) {r : ι → Bool} {u y : ι} (hu : r u = true)
    (hy : r y = false) {l : List ι} (hhead : o (comp u) = u :: y :: l) :
    IsCap (circlePiece comp o) r y u := by
  have huy : u ≠ y := fun h => by
    rw [h, hy] at hu
    exact Bool.false_ne_true hu
  obtain ⟨h1, h2, h3⟩ := circlePiece_head ho huy hhead
  exact ⟨h1.symm, h2, hy, hu, fun a ha => h3 a (ha.trans h1)⟩

/-- A strand `u` that is not turned followed by a turned strand `y`, at the head of the list of
their circle, form a cup of the gluing of the circles. -/
theorem isCup_circlePiece {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) {r : ι → Bool} {u y : ι} (hu : r u = false)
    (hy : r y = true) {l : List ι} (hhead : o (comp u) = u :: y :: l) :
    IsCup (circlePiece comp o) r u y := by
  have huy : u ≠ y := fun h => by
    rw [h, hy] at hu
    exact Bool.false_ne_true hu.symm
  obtain ⟨h1, h2, h3⟩ := circlePiece_head ho huy hhead
  exact ⟨h1, h2, hu, hy, h3⟩

/-- The lists of the circles with the list of one circle replaced by a rotation of it. -/
theorem exists_lists_of_isRotated {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) {u : ι} {l' : List ι}
    (hrot : o (comp u) ~r l') :
    ∃ o₂ : Fin k → List ι, (∀ s i, s ∈ o₂ i ↔ comp s = i) ∧ o₂ (comp u) = l' ∧
      closures R comp o₂ = closures R comp o := by
  have hrot' : ∀ i, o i ~r Function.update o (comp u) l' i := fun i => by
    by_cases hi : i = comp u
    · subst hi
      rw [Function.update_self]
      exact hrot
    · rw [Function.update_of_ne hi]
  exact ⟨Function.update o (comp u) l', fun s i => (hrot' i).mem_iff.symm.trans (ho s i),
    Function.update_self .., closures_of_isRotated R ho hnd hrot'⟩

variable [Fintype ι] {V : Type*} [AddCommGroup V] [Module R V]

/-- When a turned strand `u` is followed on its circle by a strand `y` that is not turned, a
linear map that factors through the closure of the strands has a cap on `y` and `u`. -/
theorem hasCap_comp_closures_comp_glue {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (r : ι → Bool) {u y : ι}
    (hu : r u = true) (hy : r y = false) {l : List ι} (hrot : o (comp u) ~r u :: y :: l)
    (L : ChordDiagram.Space R k →ₗ[R] V) :
    HasCap R (L ∘ₗ closures R comp o ∘ₗ glue R (fun s => (s, 0)) r) y u := by
  obtain ⟨o₂, ho₂, hhead, he⟩ := exists_lists_of_isRotated R ho hnd hrot
  have ho₂' : ∀ s : ι, s ∈ o₂ (comp s) := fun s => (ho₂ s _).mpr rfl
  have e : L ∘ₗ closures R comp o ∘ₗ glue R (fun s => (s, 0)) r =
      (L ∘ₗ closures R (id : Fin k → Fin k) fun i => [i]) ∘ₗ glue R (circlePiece comp o₂) r := by
    refine LinearMap.ext fun x => ?_
    rw [← he]
    exact congrArg L (closures_glue_circlePiece R ho₂' r x).symm
  rw [e]
  exact hasCap_comp_glue (circlePiece_injective ho₂') (isCap_circlePiece ho₂ hu hy hhead) _

/-- When a strand `u` that is not turned is followed on its circle by a turned strand `y`, a
linear map that factors through the closure of the strands has a cup on `u` and `y`. -/
theorem hasCup_comp_closures_comp_glue {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (r : ι → Bool) {u y : ι}
    (hu : r u = false) (hy : r y = true) {l : List ι} (hrot : o (comp u) ~r u :: y :: l)
    (L : ChordDiagram.Space R k →ₗ[R] V) :
    HasCup R (L ∘ₗ closures R comp o ∘ₗ glue R (fun s => (s, 0)) r) u y := by
  obtain ⟨o₂, ho₂, hhead, he⟩ := exists_lists_of_isRotated R ho hnd hrot
  have ho₂' : ∀ s : ι, s ∈ o₂ (comp s) := fun s => (ho₂ s _).mpr rfl
  have e : L ∘ₗ closures R comp o ∘ₗ glue R (fun s => (s, 0)) r =
      (L ∘ₗ closures R (id : Fin k → Fin k) fun i => [i]) ∘ₗ glue R (circlePiece comp o₂) r := by
    refine LinearMap.ext fun x => ?_
    rw [← he]
    exact congrArg L (closures_glue_circlePiece R ho₂' r x).symm
  rw [e]
  exact hasCup_comp_glue (circlePiece_injective ho₂') (isCup_circlePiece ho₂ hu hy hhead) _

variable {ι₀ : Type*} [DecidableEq ι₀]

/-- **The rule for caps under the closure to several circles.**  When a turned strand `u` is
followed on its circle by a strand `y` that is not turned, so that their tops are joined, an
upper factor that is cabled along `u` and `y` may be replaced by the same factor with these two
strands deleted. -/
theorem closures_glue_pull_mul_of_cap {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (r : ι → Bool) {u y : ι}
    (hu : r u = true) (hy : r y = false) {l : List ι} (hrot : o (comp u) ~r u :: y :: l)
    {f : ι → Option ι₀} (hf : f u = f y) (C : ChordAlgebra R ι₀) (X : ChordAlgebra R ι) :
    closures R comp o (glue R (fun s => (s, 0)) r (pull R f C * X)) =
      closures R comp o (glue R (fun s => (s, 0)) r
        (pull R (fun a => if a = u ∨ a = y then none else f a) C * X)) := by
  obtain ⟨o₂, ho₂, hhead, he⟩ := exists_lists_of_isRotated R ho hnd hrot
  have ho₂' : ∀ s : ι, s ∈ o₂ (comp s) := fun s => (ho₂ s _).mpr rfl
  have hfun : (fun a => if a = y ∨ a = u then none else f a) =
      fun a => if a = u ∨ a = y then none else f a :=
    funext fun a => by simp only [or_comm]
  rw [← he, ← closures_glue_circlePiece R ho₂' r, ← closures_glue_circlePiece R ho₂' r,
    glue_pull_mul_of_isCap R (circlePiece_injective ho₂') (isCap_circlePiece ho₂ hu hy hhead)
      hf.symm C X, hfun]

/-- **The rule for cups under the closure to several circles.**  When a strand `u` that is not
turned is followed on its circle by a turned strand `y`, so that their bottoms are joined, a
lower factor that is cabled along `u` and `y` may be replaced by the same factor with these two
strands deleted. -/
theorem closures_glue_mul_pull_of_cup {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (r : ι → Bool) {u y : ι}
    (hu : r u = false) (hy : r y = true) {l : List ι} (hrot : o (comp u) ~r u :: y :: l)
    {f : ι → Option ι₀} (hf : f u = f y) (X : ChordAlgebra R ι) (C : ChordAlgebra R ι₀) :
    closures R comp o (glue R (fun s => (s, 0)) r (X * pull R f C)) =
      closures R comp o (glue R (fun s => (s, 0)) r
        (X * pull R (fun a => if a = u ∨ a = y then none else f a) C)) := by
  obtain ⟨o₂, ho₂, hhead, he⟩ := exists_lists_of_isRotated R ho hnd hrot
  have ho₂' : ∀ s : ι, s ∈ o₂ (comp s) := fun s => (ho₂ s _).mpr rfl
  rw [← he, ← closures_glue_circlePiece R ho₂' r, ← closures_glue_circlePiece R ho₂' r,
    glue_mul_pull_of_isCup R (circlePiece_injective ho₂') (isCup_circlePiece ho₂ hu hy hhead)
      hf X C]

end ChordAlgebra

end StrandChord
