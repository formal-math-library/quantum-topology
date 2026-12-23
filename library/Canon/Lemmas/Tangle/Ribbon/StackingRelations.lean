import Canon.Lemmas.Tangle.Ribbon.BlackboardClasses
import Canon.Lemmas.Tangle.ElementaryProducts
import Canon.Lemmas.Tangle.FramedBraid
import Canon.Lemmas.Tangle.FramedCapSlide
import Canon.Lemmas.Tangle.FramedCurls

/-!
# The relations between the classes of the elementary framed tangles

Let a composition and a tensor product of classes of framed tangles be given, such that every
composite of two classes (the class of a product of members) is their composition and every
tensor product of two classes is their tensor product. Then the classes of the crossings, the
cups and the caps satisfy the relations of the presented ribbon category: the zig-zag
identities, the cancellation of opposite crossings, the Yang–Baxter relation, the passage of a
strand across a cup or a cap, and the relations of the curls. These are the relation fields of
`TangleB.FramedHom.Stacking`.

Each relation is the corresponding isotopy of framed tangles with the blackboard framing
(`Canon.Lemmas.Tangle.FramedRelations`, `Canon.Lemmas.Tangle.FramedBraid`,
`Canon.Lemmas.Tangle.FramedCapSlide`, `Canon.Lemmas.Tangle.FramedCurls`), read on classes: the
products of the levels exist for all directions of the strands
(`Canon.Lemmas.Tangle.ElementaryProducts`), and the class of the blackboard framing on such a
product is the composite of the classes of the levels
(`Canon.Lemmas.Tangle.Ribbon.BlackboardClasses`).
-/

open Set

namespace TangleB

namespace FramedHom

variable {comp : ∀ {u v w : List Bool}, FramedHom u v → FramedHom v w → FramedHom u w}
  {tensor : ∀ {u v w z : List Bool}, FramedHom u v → FramedHom w z → FramedHom (u ++ w) (v ++ z)}
  (hcomp : ∀ {u v w : List Bool} (f : FramedHom u v) (g : FramedHom v w) (h : FramedHom u w),
    f.IsComp g h → h = comp f g)
  (htensor : ∀ {u v w z : List Bool} (f : FramedHom u v) (g : FramedHom w z)
    (h : FramedHom (u ++ w) (v ++ z)), f.IsTensor g h → h = tensor f g)

/-! ### The zig-zag identities -/

include hcomp htensor in
/-- The zig-zag identity for the strand of sign `s`: a cup with a strand to its right, followed
by a strand with a cap to its right, is the strand. -/
theorem zig_of_isComp_isTensor (s : Bool) :
    comp (u := [s]) (v := [s, !s, s]) (w := [s])
      (tensor (u := []) (v := [s, !s]) (cup s) (strands [s]))
      (tensor (w := [!s, s]) (z := []) (strands [s]) (cap s)) = strands [s] := by
  have key : ∀ up : Bool, comp (u := [!up]) (v := [!up, !!up, !up]) (w := [!up])
      (tensor (u := []) (v := [!up, !!up]) (cup (!up)) (strands [!up]))
      (tensor (w := [!!up, !up]) (z := []) (strands [!up]) (cap (!up))) = strands [!up] := by
    intro up
    have tA := TangleB.isTensor_tensor (TangleB.strands [!up]) (TangleB.cap (!up)) rfl
    have tB := TangleB.isTensor_tensor (TangleB.cup (!up)) (TangleB.strands [!up]) rfl
    have hZ := TangleB.isProduct_zigzagLeft up tA tB
    refine (((isBlackboardOn_cup (!up)).of_isTensor htensor (isBlackboardOn_strands [!up])
      tB).of_isProduct hcomp ((isBlackboardOn_strands [!up]).of_isTensor htensor
        (isBlackboardOn_cap (!up)) tA) hZ).eq (isBlackboardOn_strands [!up])
      fun U V hU hV bU bV => ?_
    exact FramedTangleB.freeEndIsotopic_strands_of_isProduct_cup_cap up bU tA tB (hU ▸ hZ) bV hV
  cases s
  · exact key true
  · exact key false

include hcomp htensor in
/-- The zig-zag identity for the strand of sign `!s`: a strand with a cup to its right,
followed by a cap with a strand to its right, is the strand. -/
theorem zag_of_isComp_isTensor (s : Bool) :
    comp (u := [!s]) (v := [!s, s, !s]) (w := [!s])
      (tensor (w := []) (z := [s, !s]) (strands [!s]) (cup s))
      (tensor (u := [!s, s]) (v := []) (cap s) (strands [!s])) = strands [!s] := by
  have tA := TangleB.isTensor_tensor (TangleB.cap s) (TangleB.strands [!s]) rfl
  have tB := TangleB.isTensor_tensor (TangleB.strands [!s]) (TangleB.cup s) rfl
  have hZ := TangleB.isProduct_zigzagRight s tA tB
  refine (((isBlackboardOn_strands [!s]).of_isTensor htensor (isBlackboardOn_cup s)
    tB).of_isProduct hcomp ((isBlackboardOn_cap s).of_isTensor htensor
      (isBlackboardOn_strands [!s]) tA) hZ).eq (isBlackboardOn_strands [!s])
    fun U V hU hV bU bV => ?_
  exact FramedTangleB.freeEndIsotopic_strands_of_isProduct_cap_cup s bU tA tB (hU ▸ hZ) bV hV

/-! ### Opposite crossings -/

include hcomp in
/-- A crossing followed by the opposite crossing is the class of the vertical strands. -/
theorem crossing_inv_of_isComp (p s t : Bool) :
    comp (crossing p s t) (crossing (!p) t s) = strands [s, t] := by
  obtain ⟨U₀, hU₀⟩ := exists_isProduct_crossing_crossing p s t
  refine (((isBlackboardOn_crossing p s t).of_isProduct hcomp (isBlackboardOn_crossing (!p) t s)
    hU₀).eq (isBlackboardOn_strands [s, t]) fun U V hU hV bU bV => ?_)
  subst hU
  exact (FramedTangleB.isotopic_of_isProduct_crossing_crossing p s t bU hU₀ bV hV).freeEndIsotopic

/-! ### The Yang–Baxter relation -/

include hcomp htensor in
/-- The Yang–Baxter relation for the classes of the crossings `X₊`, for all signs of the three
strands. -/
theorem yangBaxter_of_isComp_isTensor (s t u : Bool) :
    comp (u := [s, t, u]) (v := [t, s, u]) (w := [u, t, s])
        (tensor (crossing true s t) (strands [u]))
        (comp (v := [t, u, s]) (tensor (strands [t]) (crossing true s u))
          (tensor (crossing true t u) (strands [s]))) =
      comp (u := [s, t, u]) (v := [s, u, t]) (w := [u, t, s])
        (tensor (strands [s]) (crossing true t u))
        (comp (v := [u, s, t]) (tensor (crossing true s u) (strands [t]))
          (tensor (strands [u]) (crossing true s t))) := by
  have tA₁ := TangleB.isTensor_tensor (TangleB.crossing true (!s) (!t)) (TangleB.strands [u]) rfl
  have tA₂ := TangleB.isTensor_tensor (TangleB.strands [t]) (TangleB.crossing true (!s) (!u)) rfl
  have tA₃ := TangleB.isTensor_tensor (TangleB.crossing true (!t) (!u)) (TangleB.strands [s]) rfl
  have tB₁ := TangleB.isTensor_tensor (TangleB.strands [s]) (TangleB.crossing true (!t) (!u)) rfl
  have tB₂ := TangleB.isTensor_tensor (TangleB.crossing true (!s) (!u)) (TangleB.strands [t]) rfl
  have tB₃ := TangleB.isTensor_tensor (TangleB.strands [u]) (TangleB.crossing true (!s) (!t)) rfl
  obtain ⟨m, n, P, U, hP, hU⟩ := TangleB.exists_isProduct_braid_left s t u tA₁ tA₂ tA₃
  obtain ⟨m', n', P', V, hP', hV⟩ := TangleB.exists_isProduct_braid_right s t u tB₁ tB₂ tB₃
  have bA₁ := (isBlackboardOn_crossing true s t).of_isTensor htensor (isBlackboardOn_strands [u])
    tA₁
  have bA₂ := (isBlackboardOn_strands [t]).of_isTensor htensor (isBlackboardOn_crossing true s u)
    tA₂
  have bA₃ := (isBlackboardOn_crossing true t u).of_isTensor htensor (isBlackboardOn_strands [s])
    tA₃
  have bB₁ := (isBlackboardOn_strands [s]).of_isTensor htensor (isBlackboardOn_crossing true t u)
    tB₁
  have bB₂ := (isBlackboardOn_crossing true s u).of_isTensor htensor (isBlackboardOn_strands [t])
    tB₂
  have bB₃ := (isBlackboardOn_strands [u]).of_isTensor htensor (isBlackboardOn_crossing true s t)
    tB₃
  refine (bA₁.of_isProduct hcomp (bA₂.of_isProduct hcomp bA₃ hP) hU).eq
    (bB₁.of_isProduct hcomp (bB₂.of_isProduct hcomp bB₃ hP') hV) fun U' V' hU' hV' bU bV => ?_
  subst hU' hV'
  exact (FramedTangleB.fixedEndIsotopic_of_isProduct_braid s t u bU bV tA₁ tA₂ tA₃ hP hU tB₁ tB₂
    tB₃ hP' hV).isotopic.freeEndIsotopic

/-! ### A strand across a cap or a cup: two levels -/

include hcomp htensor in
/-- A strand passes across a cap: a crossing under the left leg of the cap equals the opposite
crossing under its right leg. -/
theorem capSlide_of_isComp_isTensor (p s t : Bool) :
    comp (u := [!s, t, s]) (v := [t, !s, s]) (w := [t])
        (tensor (crossing p (!s) t) (strands [s]))
        (tensor (w := [!s, s]) (z := []) (strands [t]) (cap s)) =
      comp (u := [!s, t, s]) (v := [!s, s, t]) (w := [t])
        (tensor (strands [!s]) (crossing (!p) t s))
        (tensor (u := [!s, s]) (v := []) (cap s) (strands [t])) := by
  have tA := TangleB.isTensor_tensor (TangleB.strands [t]) (TangleB.cap s) rfl
  have tB := TangleB.isTensor_tensor (TangleB.crossing p s (!t)) (TangleB.strands [s]) rfl
  have tA' := TangleB.isTensor_tensor (TangleB.cap s) (TangleB.strands [t]) rfl
  have tB' := TangleB.isTensor_tensor (TangleB.strands [!s]) (TangleB.crossing (!p) (!t) (!s)) rfl
  obtain ⟨U, hU⟩ := TangleB.exists_isProduct_capSlide_left p s t tA tB
  obtain ⟨V, hV⟩ := TangleB.exists_isProduct_capSlide_right p s t tA' tB'
  have bX : (crossing p (!s) t).IsBlackboardOn (TangleB.crossing p s (!t)) := by
    simpa using isBlackboardOn_crossing p (!s) t
  have bA := (isBlackboardOn_strands [t]).of_isTensor htensor (isBlackboardOn_cap s) tA
  have bB := bX.of_isTensor htensor (isBlackboardOn_strands [s]) tB
  have bA' := (isBlackboardOn_cap s).of_isTensor htensor (isBlackboardOn_strands [t]) tA'
  have bB' := (isBlackboardOn_strands [!s]).of_isTensor htensor
    (isBlackboardOn_crossing (!p) t s) tB'
  refine (bB.of_isProduct hcomp bA hU).eq (bB'.of_isProduct hcomp bA' hV)
    fun U' V' hU' hV' bU bV => ?_
  subst hU' hV'
  exact FramedTangleB.freeEndIsotopic_of_isProduct_capSlide p s t bU bV tA tB tA' tB' hU hV

include hcomp htensor in
/-- A strand passes across a cup: a crossing on the right leg of the cup equals the opposite
crossing on its left leg. -/
theorem cupSlide_of_isComp_isTensor (q s t : Bool) :
    comp (u := [t]) (v := [t, s, !s]) (w := [s, t, !s])
        (tensor (w := []) (z := [s, !s]) (strands [t]) (cup s))
        (tensor (crossing q t s) (strands [!s])) =
      comp (u := [t]) (v := [s, !s, t]) (w := [s, t, !s])
        (tensor (u := []) (v := [s, !s]) (cup s) (strands [t]))
        (tensor (strands [s]) (crossing (!q) (!s) t)) := by
  have tA := TangleB.isTensor_tensor (TangleB.strands [t]) (TangleB.cup s) rfl
  have tB := TangleB.isTensor_tensor (TangleB.crossing q (!t) (!s)) (TangleB.strands [!s]) rfl
  have tA' := TangleB.isTensor_tensor (TangleB.cup s) (TangleB.strands [t]) rfl
  have tB' := TangleB.isTensor_tensor (TangleB.strands [s]) (TangleB.crossing (!q) s (!t)) rfl
  obtain ⟨U, hU⟩ := TangleB.exists_isProduct_cupSlide_left q s t tA tB
  obtain ⟨V, hV⟩ := TangleB.exists_isProduct_cupSlide_right q s t tA' tB'
  have bX : (crossing (!q) (!s) t).IsBlackboardOn (TangleB.crossing (!q) s (!t)) := by
    simpa using isBlackboardOn_crossing (!q) (!s) t
  have bA := (isBlackboardOn_strands [t]).of_isTensor htensor (isBlackboardOn_cup s) tA
  have bB := (isBlackboardOn_crossing q t s).of_isTensor htensor (isBlackboardOn_strands [!s]) tB
  have bA' := (isBlackboardOn_cup s).of_isTensor htensor (isBlackboardOn_strands [t]) tA'
  have bB' := (isBlackboardOn_strands [s]).of_isTensor htensor bX tB'
  refine (bA.of_isProduct hcomp bB hU).eq (bA'.of_isProduct hcomp bB' hV)
    fun U' V' hU' hV' bU bV => ?_
  subst hU' hV'
  exact FramedTangleB.freeEndIsotopic_of_isProduct_cupSlide q s t bU bV tA tB tA' tB' hU hV

/-! ### A strand across a cap or a cup: three levels

With the laws of a strict monoidal category for the two operations, the two-level slides and the
cancellation of opposite crossings give the slides in three levels: a strand that crosses both
legs of a cup or a cap passes to its other side. -/

section Laws

variable (hassoc : ∀ {u v w z : List Bool} (f : FramedHom u v) (g : FramedHom v w)
    (h : FramedHom w z), comp (comp f g) h = comp f (comp g h))
  (htc : ∀ {u v w x y z : List Bool} (f : FramedHom u v) (f' : FramedHom v w)
    (g : FramedHom x y) (g' : FramedHom y z),
    tensor (comp f f') (comp g g') = comp (tensor f g) (tensor f' g'))
  (hsc : ∀ {u v : List Bool} (f : FramedHom u v), comp (strands u) f = f)
  (hcs : ∀ {u v : List Bool} (f : FramedHom u v), comp f (strands v) = f)
  (hts : ∀ u v : List Bool, tensor (strands u) (strands v) = strands (u ++ v))

include hcomp htc hsc hts in
/-- A strand beside a crossing, followed by the strand beside the opposite crossing, is the
class of the vertical strands. -/
theorem comp_tensor_strands_crossing (x p s t : Bool) :
    comp (u := [x, s, t]) (v := [x, t, s]) (w := [x, s, t])
      (tensor (strands [x]) (crossing p s t)) (tensor (strands [x]) (crossing (!p) t s)) =
      strands [x, s, t] :=
  calc comp (u := [x, s, t]) (v := [x, t, s]) (w := [x, s, t])
        (tensor (strands [x]) (crossing p s t)) (tensor (strands [x]) (crossing (!p) t s))
      = tensor (comp (strands [x]) (strands [x])) (comp (crossing p s t) (crossing (!p) t s)) :=
        (htc _ _ _ _).symm
    _ = tensor (strands [x]) (strands [s, t]) := by
        rw [hsc, crossing_inv_of_isComp hcomp]
    _ = strands [x, s, t] := hts [x] [s, t]

include hcomp htc hsc hts in
/-- A crossing beside a strand, followed by the opposite crossing beside the strand, is the
class of the vertical strands. -/
theorem comp_tensor_crossing_strands (p s t x : Bool) :
    comp (u := [s, t, x]) (v := [t, s, x]) (w := [s, t, x])
      (tensor (crossing p s t) (strands [x])) (tensor (crossing (!p) t s) (strands [x])) =
      strands [s, t, x] :=
  calc comp (u := [s, t, x]) (v := [t, s, x]) (w := [s, t, x])
        (tensor (crossing p s t) (strands [x])) (tensor (crossing (!p) t s) (strands [x]))
      = tensor (comp (crossing p s t) (crossing (!p) t s)) (comp (strands [x]) (strands [x])) :=
        (htc _ _ _ _).symm
    _ = tensor (strands [s, t]) (strands [x]) := by
        rw [hsc, crossing_inv_of_isComp hcomp]
    _ = strands [s, t, x] := hts [s, t] [x]

include hassoc hcs in
/-- If `f` followed by `g` is `f'` followed by `g'`, and `g'` followed by `h` is the identity,
then `f` followed by `g` and `h` is `f'`. -/
theorem comp_comp_eq_of_comp_eq_strands {u v v' w : List Bool} {f : FramedHom u v}
    {g : FramedHom v w} {h : FramedHom w v'} {f' : FramedHom u v'} {g' : FramedHom v' w}
    (h₁ : comp f g = comp f' g') (h₂ : comp g' h = strands v') : comp f (comp g h) = f' := by
  rw [← hassoc, h₁, hassoc, h₂, hcs]

include hassoc hsc in
/-- If `g` followed by `h` is `f'` followed by `h'`, and `f` followed by `f'` is the identity,
then `f` followed by `g` and `h` is `h'`. -/
theorem comp_comp_eq_of_strands_comp_eq {u v v' w : List Bool} {f : FramedHom u v}
    {g : FramedHom v v'} {h : FramedHom v' w} {f' : FramedHom v u} {h' : FramedHom u w}
    (h₁ : comp g h = comp f' h') (h₂ : comp f f' = strands u) : comp f (comp g h) = h' := by
  rw [h₁, ← hassoc, h₂, hsc]

include hcomp htensor hassoc htc hsc hcs hts in
/-- A strand on the left of a cup passes to its right. -/
theorem cupRight_of_laws (s t : Bool) :
    comp (u := [t]) (v := [t, s, !s]) (w := [s, !s, t])
        (tensor (w := []) (z := [s, !s]) (strands [t]) (cup s))
        (comp (v := [s, t, !s]) (tensor (crossing true t s) (strands [!s]))
          (tensor (strands [s]) (crossing true t (!s)))) =
      tensor (u := []) (v := [s, !s]) (cup s) (strands [t]) :=
  comp_comp_eq_of_comp_eq_strands hassoc hcs (cupSlide_of_isComp_isTensor hcomp htensor true s t)
    (comp_tensor_strands_crossing hcomp htc hsc hts s false (!s) t)

include hcomp htensor hassoc htc hsc hcs hts in
/-- A strand on the right of a cup passes to its left. -/
theorem cupLeft_of_laws (s t : Bool) :
    comp (u := [t]) (v := [s, !s, t]) (w := [t, s, !s])
        (tensor (u := []) (v := [s, !s]) (cup s) (strands [t]))
        (comp (v := [s, t, !s]) (tensor (strands [s]) (crossing true (!s) t))
          (tensor (crossing true s t) (strands [!s]))) =
      tensor (w := []) (z := [s, !s]) (strands [t]) (cup s) :=
  comp_comp_eq_of_comp_eq_strands hassoc hcs
    (cupSlide_of_isComp_isTensor hcomp htensor false s t).symm
    (comp_tensor_crossing_strands hcomp htc hsc hts false t s (!s))

include hcomp htensor hassoc htc hsc hts in
/-- A strand on the left of a cap passes to its right. -/
theorem capRight_of_laws (s t : Bool) :
    comp (u := [t, !s, s]) (v := [!s, t, s]) (w := [t])
        (tensor (crossing true t (!s)) (strands [s]))
        (comp (v := [!s, s, t]) (tensor (strands [!s]) (crossing true t s))
          (tensor (u := [!s, s]) (v := []) (cap s) (strands [t]))) =
      tensor (w := [!s, s]) (z := []) (strands [t]) (cap s) :=
  comp_comp_eq_of_strands_comp_eq hassoc hsc
    (capSlide_of_isComp_isTensor hcomp htensor false s t).symm
    (comp_tensor_crossing_strands hcomp htc hsc hts true t (!s) s)

include hcomp htensor hassoc htc hsc hts in
/-- A strand on the right of a cap passes to its left. -/
theorem capLeft_of_laws (s t : Bool) :
    comp (u := [!s, s, t]) (v := [!s, t, s]) (w := [t])
        (tensor (strands [!s]) (crossing true s t))
        (comp (v := [t, !s, s]) (tensor (crossing true (!s) t) (strands [s]))
          (tensor (w := [!s, s]) (z := []) (strands [t]) (cap s))) =
      tensor (u := [!s, s]) (v := []) (cap s) (strands [t]) :=
  comp_comp_eq_of_strands_comp_eq hassoc hsc (capSlide_of_isComp_isTensor hcomp htensor true s t)
    (comp_tensor_strands_crossing hcomp htc hsc hts (!s) true s t)

end Laws

/-! ### The curls -/

include hcomp htensor in
/-- The class of the curl to the right of the strand of sign `s`, with the crossing `X₊`
(`p = true`) or `X₋`, is the class of every framed vertical strand of the letter `s` whose
framing makes one full turn: `TangleB.Curve.turningFrame 1` when `p = s`, and
`TangleB.Curve.turningFrame (-1)` otherwise. -/
theorem isClassOf_curlR (p s : Bool) {V : FramedTangleB 1 0}
    (hV : V.toTangleB = TangleB.strands [s])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      V.arcFrame 0 t = TangleB.Curve.turningFrame (if p = s then 1 else -1) t) :
    (comp (u := [s]) (v := [s, s, !s]) (w := [s])
      (tensor (w := []) (z := [s, !s]) (strands [s]) (cup s))
      (comp (v := [s, s, !s]) (tensor (crossing p s s) (strands [!s]))
        (tensor (w := [s, !s]) (z := []) (strands [s]) (cap' s)))).IsClassOf V := by
  have tA := TangleB.isTensor_tensor (TangleB.strands [s]) (TangleB.cap (!s)) rfl
  have tB := TangleB.isTensor_tensor (TangleB.crossing p (!s) (!s)) (TangleB.strands [!s]) rfl
  have tC := TangleB.isTensor_tensor (TangleB.strands [s]) (TangleB.cup s) rfl
  obtain ⟨m, n, m', n', P, P', U, hP, hU, hP', hU'⟩ :=
    TangleB.exists_isProduct_rightCurl p s tA tB tC
  have bA := (isBlackboardOn_strands [s]).of_isTensor htensor (isBlackboardOn_cap' s) tA
  have bB := (isBlackboardOn_crossing p s s).of_isTensor htensor (isBlackboardOn_strands [!s]) tB
  have bC := (isBlackboardOn_strands [s]).of_isTensor htensor (isBlackboardOn_cup s) tC
  refine (bC.of_isProduct hcomp (bB.of_isProduct hcomp bA hP') hU').isClassOf
    fun U' hU'' bU' => ?_
  subst hU''
  exact FramedTangleB.freeEndIsotopic_of_isProduct_rightCurl p s bU' tA tB tC hP hU hV hF

include hcomp htensor in
/-- The class of the curl to the left of the strand of sign `s`, with the crossing `X₊`
(`p = true`) or `X₋`, is the class of every framed vertical strand of the letter `s` whose
framing makes one full turn: `TangleB.Curve.turningFrame 1` when `p = s`, and
`TangleB.Curve.turningFrame (-1)` otherwise. -/
theorem isClassOf_curlL (p s : Bool) {V : FramedTangleB 1 0}
    (hV : V.toTangleB = TangleB.strands [s])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      V.arcFrame 0 t = TangleB.Curve.turningFrame (if p = s then 1 else -1) t) :
    (comp (u := [s]) (v := [!s, s, s]) (w := [s])
      (tensor (u := []) (v := [!s, s]) (cup' s) (strands [s]))
      (comp (v := [!s, s, s]) (tensor (strands [!s]) (crossing p s s))
        (tensor (u := [!s, s]) (v := []) (cap s) (strands [s])))).IsClassOf V := by
  have tA := TangleB.isTensor_tensor (TangleB.cap s) (TangleB.strands [s]) rfl
  have tB := TangleB.isTensor_tensor (TangleB.strands [!s]) (TangleB.crossing p (!s) (!s)) rfl
  have tC := TangleB.isTensor_tensor (TangleB.cup (!s)) (TangleB.strands [s]) rfl
  obtain ⟨m, n, m', n', P, P', U, hP, hU, hP', hU'⟩ :=
    TangleB.exists_isProduct_leftCurl p s tA tB tC
  have bA := (isBlackboardOn_cap s).of_isTensor htensor (isBlackboardOn_strands [s]) tA
  have bB := (isBlackboardOn_strands [!s]).of_isTensor htensor (isBlackboardOn_crossing p s s) tB
  have bC := (isBlackboardOn_cup' s).of_isTensor htensor (isBlackboardOn_strands [s]) tC
  refine (bC.of_isProduct hcomp (bB.of_isProduct hcomp bA hP') hU').isClassOf
    fun U' hU'' bU' => ?_
  subst hU''
  exact FramedTangleB.freeEndIsotopic_of_isProduct_leftCurl p s bU' tA tB tC hP hU hV hF

include hcomp htensor in
/-- The curls on the two sides of a strand agree. -/
theorem curlL_eq_curlR_of_isComp_isTensor (p s : Bool) :
    comp (u := [s]) (v := [!s, s, s]) (w := [s])
        (tensor (u := []) (v := [!s, s]) (cup' s) (strands [s]))
        (comp (v := [!s, s, s]) (tensor (strands [!s]) (crossing p s s))
          (tensor (u := [!s, s]) (v := []) (cap s) (strands [s]))) =
      comp (u := [s]) (v := [s, s, !s]) (w := [s])
        (tensor (w := []) (z := [s, !s]) (strands [s]) (cup s))
        (comp (v := [s, s, !s]) (tensor (crossing p s s) (strands [!s]))
          (tensor (w := [s, !s]) (z := []) (strands [s]) (cap' s))) := by
  obtain ⟨V, hV, hF⟩ := FramedTangleB.exists_turningFrame s (if p = s then 1 else -1)
  exact (isClassOf_curlL hcomp htensor p s hV hF).eq (isClassOf_curlR hcomp htensor p s hV hF)

include hcomp in
/-- Turns of the framing add up on classes: the class of a framed vertical strand whose framing
makes `n` turns, followed by the class of one whose framing makes `m` turns, is the class of
every framed vertical strand whose framing makes `m + n` turns. -/
theorem isClassOf_comp_turningFrame (s : Bool) (m n : ℤ) {f g : FramedHom [s] [s]}
    {Y₁ Y₂ Y₃ : FramedTangleB 1 0} (h₁ : Y₁.toTangleB = TangleB.strands [s])
    (hF₁ : ∀ t ∈ Icc (0 : ℝ) 1, Y₁.arcFrame 0 t = TangleB.Curve.turningFrame m t)
    (h₂ : Y₂.toTangleB = TangleB.strands [s])
    (hF₂ : ∀ t ∈ Icc (0 : ℝ) 1, Y₂.arcFrame 0 t = TangleB.Curve.turningFrame n t)
    (h₃ : Y₃.toTangleB = TangleB.strands [s])
    (hF₃ : ∀ t ∈ Icc (0 : ℝ) 1, Y₃.arcFrame 0 t = TangleB.Curve.turningFrame (m + n) t)
    (hf : f.IsClassOf Y₂) (hg : g.IsClassOf Y₁) : (comp f g).IsClassOf Y₃ := by
  obtain ⟨W, hW, hWf, hiso⟩ := FramedTangleB.exists_isProduct_turns_freeEndIsotopic s m n h₁ hF₁
    h₂ hF₂ h₃ hF₃
  have hWe : W.HasEnds [s] [s] :=
    ⟨by show W.toTangleB.botWord = _; rw [hW.botWord_eq, TangleB.strands_botWord],
      by show W.toTangleB.topWord = _; rw [hW.topWord_eq, TangleB.strands_topWord]⟩
  have hprod : Y₁.IsProduct Y₂ W := ⟨by rw [h₁, h₂]; exact hW, hWf⟩
  rw [← hcomp f g (mk W hWe) ⟨_, _, _, _, _, _, Y₂, Y₁, W, hf, hg, isClassOf_mk W hWe, hprod⟩]
  exact (isClassOf_mk W hWe).of_freeEndIsotopic hiso

include hcomp htensor in
/-- A curl followed by the curl with the opposite crossing is the strand. -/
theorem curlR_comp_curlR_of_isComp_isTensor (p s : Bool) :
    comp
        (comp (u := [s]) (v := [s, s, !s]) (w := [s])
          (tensor (w := []) (z := [s, !s]) (strands [s]) (cup s))
          (comp (v := [s, s, !s]) (tensor (crossing p s s) (strands [!s]))
            (tensor (w := [s, !s]) (z := []) (strands [s]) (cap' s))))
        (comp (u := [s]) (v := [s, s, !s]) (w := [s])
          (tensor (w := []) (z := [s, !s]) (strands [s]) (cup s))
          (comp (v := [s, s, !s]) (tensor (crossing (!p) s s) (strands [!s]))
            (tensor (w := [s, !s]) (z := []) (strands [s]) (cap' s)))) =
      strands [s] := by
  obtain ⟨Y₂, h₂, hF₂⟩ := FramedTangleB.exists_turningFrame s (if p = s then 1 else -1)
  obtain ⟨Y₁, h₁, hF₁⟩ := FramedTangleB.exists_turningFrame s (if (!p) = s then 1 else -1)
  have hk : (if (!p) = s then (1 : ℤ) else -1) + (if p = s then 1 else -1) = 0 := by
    cases p <;> cases s <;> rfl
  exact (isClassOf_comp_turningFrame hcomp s _ _ h₁ hF₁ h₂ hF₂ (Y₃ := FramedTangleB.strands [s])
    rfl (fun t _ => by
      rw [hk, TangleB.Curve.turningFrame_zero_turns]
      rfl) (isClassOf_curlR hcomp htensor p s h₂ hF₂)
    (isClassOf_curlR hcomp htensor (!p) s h₁ hF₁)).eq (isClassOf_mk _ _)

include hcomp htensor in
/-- The curl to the right with the crossing `X₊`, on the strand directed downwards, is the
strand with one full turn of the framing. -/
theorem curlR_eq_twist_of_isComp_isTensor :
    comp (u := [true]) (v := [true, true, false]) (w := [true])
        (tensor (w := []) (z := [true, false]) (strands [true]) (cup true))
        (comp (v := [true, true, false]) (tensor (crossing true true true) (strands [false]))
          (tensor (w := [true, false]) (z := []) (strands [true]) (cap false))) =
      twist :=
  (isClassOf_curlR hcomp htensor true true (V := FramedTangleB.twist 1) rfl
    (fun _ _ => rfl)).eq (isClassOf_mk _ _)

end FramedHom

end TangleB
