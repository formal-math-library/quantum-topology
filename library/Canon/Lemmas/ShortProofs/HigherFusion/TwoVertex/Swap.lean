import Canon.HigherFusion.FusionTwo.Classification.UnitMap
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Gray

/-!
# The braiding and the exchanges with a 1-morphism in the two-vertex model

The entries of the braiding of the endomorphisms of a unit and of the exchanges of such an
endomorphism with a 1-morphism.

## Main results

* `ShortProofs.HigherFusion.TwoVertex.toFun_braiding`, `toFun_swapLeft`, `toFun_swapRight`.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion

namespace ShortProofs.HigherFusion.TwoVertex

variable {k : Type u} [Field k] {i j : Fin 2}

/-- Equal 2-morphisms between the same words have the same entries. -/
theorem toFun_of_heq {x y x' y' : Obj k i j} (hx : x = x') (hy : y = y') {V W : Arrow x y}
    {V' W' : Arrow x' y'} (hV : V.word = V'.word) (hW : W.word = W'.word) {f : V ⟶ W}
    {g : V' ⟶ W'} (h : HEq f g) : Mat.toFun f = Mat.toFun g := by
  subst hx; subst hy
  obtain rfl := Arrow.ext hV
  obtain rfl := Arrow.ext hW
  rw [eq_of_heq h]

omit [Field k] in
theorem map_padLeft_unit (i : Fin 2) (w : List Atom) :
    w.map (padLeft ((unitObj k i).bits - i.val)) = w := by simp [unitObj, padLeft_zero]

omit [Field k] in
theorem map_padRight_unit (i : Fin 2) (w : List Atom) :
    w.map (padRight ((unitObj k i).bits - i.val)) = w := by simp [unitObj, padRight_zero]

theorem word_castEnd {a b : (gray k).hom i j} (h : a = b) (p : a ⟶ a) :
    Arrow.word (k := k) ((LinearTwoCat.castEnd h).obj p) = Arrow.word (k := k) p := by
  subst h; rfl

theorem toFun_castEnd {a b : (gray k).hom i j} (h : a = b) {p q : a ⟶ a} (η : p ⟶ q) :
    Mat.toFun (k := k) ((LinearTwoCat.castEnd h).map η) = Mat.toFun (k := k) η := by
  subst h; rfl

theorem word_actLeft (x : (gray k).hom i j) (z : (gray k).EndUnit j) :
    Arrow.word (k := k) (((gray k).actLeft x).obj z) =
      (Arrow.word (k := k) z).map (padLeft (x.bits - j.val)) :=
  (word_castEnd _ _).trans rfl

theorem word_actRight (x : (gray k).hom i j) (z : (gray k).EndUnit i) :
    Arrow.word (k := k) (((gray k).actRight x).obj z) =
      (Arrow.word (k := k) z).map (padRight (x.bits - i.val)) :=
  (word_castEnd _ _).trans rfl

theorem toFun_actLeft (x : (gray k).hom i j) {z z' : (gray k).EndUnit j} (η : z ⟶ z')
    {s : State} (hs : s ∈ states x.bits) :
    Mat.toFun (k := k) (((gray k).actLeft x).map η) s =
      Mat.toFun (k := k) η (s.drop (x.bits - j.val)) := by
  refine (congrFun (toFun_castEnd _ _) s).trans (funext fun a => funext fun b => ?_)
  change (if s ∈ _ then _ else _) = _
  exact if_pos ((congrArg (fun o : Obj k i j => s ∈ states o.bits) (tensorObj_unit x)).mpr hs)

theorem toFun_actRight (x : (gray k).hom i j) {z z' : (gray k).EndUnit i} (η : z ⟶ z')
    {s : State} (hs : s ∈ states x.bits) :
    Mat.toFun (k := k) (((gray k).actRight x).map η) s =
      Mat.toFun (k := k) η (s.take i.val) := by
  refine (congrFun (toFun_castEnd _ _) s).trans (funext fun a => funext fun b => ?_)
  change (if s ∈ _ then _ else _) = _
  exact if_pos ((congrArg (fun o : Obj k i j => s ∈ states o.bits) (unit_tensorObj x)).mpr hs)

section

variable {l : Fin 2} {a a' : Obj k i j} {b b' : Obj k j l} (V : Arrow a a') (W : Arrow b b')

/-- The entries of the inverse interchange on lines of the second order. -/
theorem toFun_interchange_inv {s : State} (hs : s ∈ states (tensorObj a b).bits) {d c : List ℕ}
    (p : List ℕ) (hq : d ++ c ∈ basis (compArrow (leftArrow a W) (rightArrow b' V)).word s)
    (hl : d.length = W.word.length) :
    Mat.toFun (interchange V W).inv s (d ++ c) p =
      if c ++ flipBy (flux V.word c) W.word d = p then
        unitSign k (flux V.word c * sign W.word d + parity V.word c * parity W.word d) else 0 := by
  have hlc : c.length = V.word.length := by
    have h := length_of_mem hq
    simp [compArrow, leftArrow, rightArrow] at h; omega
  obtain ⟨hd, hc⟩ :=
    (append_mem_basis (v := (leftArrow a W).word) (hl.trans (by simp [leftArrow]))).1 hq
  have hd' := (second_facts W (a := a) (b := b) hs hd).1
  simp only [interchange, BasisEquiv.iso, BasisEquiv.inv, monomial, interchangeEquiv,
    List.take_left' hl, List.drop_left' hl, hs, hq, true_and, List.take_left' hlc,
    List.drop_left' hlc, sign_flipBy _ hd', parity_flipBy _ hd']

end

/-- The entries of the braiding of the endomorphisms of a unit. -/
theorem toFun_braiding (z z' : (gray k).EndUnit i) {s : State} (hs : s ∈ states i.val)
    {d c : List ℕ} (q : List ℕ) (hd : d ∈ basis (Arrow.word (k := k) z) s)
    (hc : c ∈ basis (Arrow.word (k := k) z')
      (endState (Arrow.word (k := k) z) s d)) :
    Mat.toFun (k := k) (β_ z z').hom s (d ++ c) q =
      if c ++ flipBy (flux (Arrow.word (k := k) z') c) (Arrow.word (k := k) z) d = q then
        unitSign k (flux (Arrow.word (k := k) z') c * sign (Arrow.word (k := k) z) d +
          parity (Arrow.word (k := k) z') c * parity (Arrow.word (k := k) z) d) else 0 := by
  let u : Obj k i i := unitObj k i
  let Z : Arrow u u := z
  let Z' : Arrow u u := z'
  have hu : tensorObj u u = u := unit_tensorObj u
  have h : HEq (β_ z z').hom (interchange Z' Z).inv :=
    ((gray k).grayMonoid i).endUnitBraiding_inv z' z
  have e : Mat.toFun (k := k) (β_ z z').hom = Mat.toFun (interchange Z' Z).inv := by
    refine toFun_of_heq hu.symm hu.symm ?_ ?_ h
    · change Z.word ++ Z'.word = (leftArrow u Z).word ++ (rightArrow u Z').word
      simp only [leftArrow, rightArrow, u, map_padLeft_unit, map_padRight_unit]
    · change Z'.word ++ Z.word = (rightArrow u Z').word ++ (leftArrow u Z).word
      simp only [leftArrow, rightArrow, u, map_padLeft_unit, map_padRight_unit]
  rw [e]
  refine toFun_interchange_inv Z' Z (by rw [hu]; exact hs) q ?_ (length_of_mem hd)
  change d ++ c ∈ basis ((leftArrow u Z).word ++ (rightArrow u Z').word) s
  simp only [leftArrow, rightArrow, u, map_padLeft_unit, map_padRight_unit]
  exact (append_mem_basis (length_of_mem hd)).2 ⟨hd, hc⟩

/-- The entries of the exchange of a 1-morphism past an endomorphism of the unit of the
source. -/
theorem toFun_swapRight {x y : (gray k).hom i j} (f : x ⟶ y) (z : (gray k).EndUnit i) {s : State}
    (hs : s ∈ states x.bits) {d c : List ℕ} (q : List ℕ)
    (hd : d ∈ basis ((Arrow.word (k := k) z).map (padRight (x.bits - i.val))) s)
    (hc : c ∈ basis (Arrow.word (k := k) f)
      (endState ((Arrow.word (k := k) z).map (padRight (x.bits - i.val))) s d)) :
    Mat.toFun (k := k) ((gray k).swapRight z f).hom s (d ++ c) q =
      if flipBy (flux (Arrow.word (k := k) z) d) (Arrow.word (k := k) f) c ++ d = q then
        unitSign k (flux (Arrow.word (k := k) z) d * sign (Arrow.word (k := k) f) c +
          parity (Arrow.word (k := k) z) d * parity (Arrow.word (k := k) f) c) else 0 := by
  let Z : Arrow (unitObj k i) (unitObj k i) := z
  let F : Arrow (k := k) x y := f
  have e : Mat.toFun (k := k) ((gray k).swapRight z f).hom =
      Mat.toFun (interchange Z F).hom := by
    refine toFun_of_heq (unit_tensorObj x).symm (unit_tensorObj y).symm ?_ ?_
      (LinearTwoCat.castSquare_hom_heq (B := (gray k).hom i j) _ _ _ _)
    · change Arrow.word (k := k) (((gray k).actRight x).obj z) ++ (Arrow.word (k := k) f) =
        (rightArrow x Z).word ++ (leftArrow (k := k) (unitObj k i) (F : Arrow _ _)).word
      rw [word_actRight]
      simp only [leftArrow, rightArrow, map_padLeft_unit]
      rfl
    · change (Arrow.word (k := k) f) ++ Arrow.word (k := k) (((gray k).actRight y).obj z) =
        (leftArrow (k := k) (unitObj k i) (F : Arrow _ _)).word ++ (rightArrow y Z).word
      rw [word_actRight]
      simp only [leftArrow, rightArrow, map_padLeft_unit]
      rfl
  rw [e]
  refine toFun_interchange Z F
    ((congrArg (fun o : Obj k i j => s ∈ states o.bits) (unit_tensorObj x)).mpr hs) q ?_
    ((length_of_mem hd).trans (by simp [Z]))
  change d ++ c ∈ basis
    ((rightArrow x Z).word ++ (leftArrow (k := k) (unitObj k i) (F : Arrow _ _)).word) s
  simp only [leftArrow, rightArrow, map_padLeft_unit]
  exact (append_mem_basis (length_of_mem hd)).2 ⟨hd, hc⟩

/-- The entries of the exchange of a 1-morphism past an endomorphism of the unit of the
target. -/
theorem toFun_swapLeft {x y : (gray k).hom i j} (f : x ⟶ y) (z : (gray k).EndUnit j) {s : State}
    (hs : s ∈ states x.bits) {d c : List ℕ} (q : List ℕ)
    (hd : d ∈ basis ((Arrow.word (k := k) z).map (padLeft (x.bits - j.val))) s)
    (hc : c ∈ basis (Arrow.word (k := k) f)
      (endState ((Arrow.word (k := k) z).map (padLeft (x.bits - j.val))) s d)) :
    Mat.toFun (k := k) ((gray k).swapLeft z f).hom s (d ++ c) q =
      if c ++ flipBy (flux (Arrow.word (k := k) f) c) (Arrow.word (k := k) z) d = q then
        unitSign k (flux (Arrow.word (k := k) f) c * sign (Arrow.word (k := k) z) d +
          parity (Arrow.word (k := k) f) c * parity (Arrow.word (k := k) z) d) else 0 := by
  let Z : Arrow (unitObj k j) (unitObj k j) := z
  let F : Arrow (k := k) x y := f
  have e : Mat.toFun (k := k) ((gray k).swapLeft z f).hom =
      Mat.toFun (interchange F Z).inv := by
    refine toFun_of_heq (tensorObj_unit x).symm (tensorObj_unit y).symm ?_ ?_
      (LinearTwoCat.castSquare_hom_heq (B := (gray k).hom i j) _ _ _ _)
    · change Arrow.word (k := k) (((gray k).actLeft x).obj z) ++ (Arrow.word (k := k) f) =
        (leftArrow x Z).word ++ (rightArrow (k := k) (unitObj k j) (F : Arrow _ _)).word
      rw [word_actLeft]
      simp only [leftArrow, rightArrow, map_padRight_unit]
      rfl
    · change (Arrow.word (k := k) f) ++ Arrow.word (k := k) (((gray k).actLeft y).obj z) =
        (rightArrow (k := k) (unitObj k j) (F : Arrow _ _)).word ++ (leftArrow y Z).word
      rw [word_actLeft]
      simp only [leftArrow, rightArrow, map_padRight_unit]
      rfl
  rw [e]
  refine toFun_interchange_inv F Z
    ((congrArg (fun o : Obj k i j => s ∈ states o.bits) (tensorObj_unit x)).mpr hs) q ?_
    ((length_of_mem hd).trans (by simp [Z]))
  change d ++ c ∈ basis
    ((leftArrow x Z).word ++ (rightArrow (k := k) (unitObj k j) (F : Arrow _ _)).word) s
  simp only [leftArrow, rightArrow, map_padRight_unit]
  exact (append_mem_basis (length_of_mem hd)).2 ⟨hd, hc⟩

end ShortProofs.HigherFusion.TwoVertex
