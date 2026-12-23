import Canon.Lemmas.Autonomous.StrictEval
import Canon.Lemmas.Tangle.Ribbon.Classes
import Canon.Lemmas.Tangle.Ribbon.Twist
import Canon.Lemmas.Tangle.Ribbon.Word

/-!
# Stacking and juxtaposition of framed tangles on the presented ribbon category

Stacking and juxtaposition of framed tangles induce a composition and a tensor product on the
classes of framed tangles. `TangleB.FramedHom.Stacking` collects these two operations with the
laws of a strict monoidal category and with the relations between the classes of the elementary
framed tangles: the zig-zag identities, the cancellation of opposite crossings, the Yang–Baxter
relation, the passage of a strand across a cup or a cap, and the curls. From these the morphisms
of the presented ribbon category `TangleB.RibbonCat` have classes of framed tangles
(`Stacking.real`), compatibly with composition, the tensor product and the generators; this map is
bijective when the words of slabs exhaust the classes and words with the same class give the same
morphism (`Stacking.bijective_real`).
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

namespace TangleB

namespace RibbonCat

/-- The class of framed tangles of a generator: a crossing, a cup or a cap. -/
noncomputable def genClass : (g : Gen sig) → FramedHom g.dom g.cod
  | .box (p, s, t) => FramedHom.crossing p s t
  | .cup s => FramedHom.cup s
  | .cap s => FramedHom.cap s

end RibbonCat

namespace FramedHom

/-- Stacking and juxtaposition on classes of framed tangles: a composition and a tensor product
of classes, which are the classes of the products and of the tensor products of framed tangles,
which satisfy the laws of a strict monoidal category on the sign words, with the vertical strands
as identities, and for which the classes of the crossings, the cups and the caps satisfy the
relations of the presented ribbon category and the positive curl of the strand directed
downwards is the strand with one full turn of the framing. -/
structure Stacking where
  /-- the composite of two classes: the second on top of the first -/
  comp : ∀ {u v w : List Bool}, FramedHom u v → FramedHom v w → FramedHom u w
  /-- the tensor product of two classes: the second to the right of the first -/
  tensor : ∀ {u v w z : List Bool}, FramedHom u v → FramedHom w z → FramedHom (u ++ w) (v ++ z)
  /-- the composite is the one class that is a composite -/
  isComp_iff : ∀ {u v w : List Bool} (f : FramedHom u v) (g : FramedHom v w) (h : FramedHom u w),
    f.IsComp g h ↔ h = comp f g
  /-- the tensor product is the one class that is a tensor product -/
  isTensor_iff : ∀ {u v w z : List Bool} (f : FramedHom u v) (g : FramedHom w z)
    (h : FramedHom (u ++ w) (v ++ z)), f.IsTensor g h ↔ h = tensor f g
  strands_comp : ∀ {u v : List Bool} (f : FramedHom u v), comp (strands u) f = f
  comp_strands : ∀ {u v : List Bool} (f : FramedHom u v), comp f (strands v) = f
  comp_assoc : ∀ {u v w z : List Bool} (f : FramedHom u v) (g : FramedHom v w)
    (h : FramedHom w z), comp (comp f g) h = comp f (comp g h)
  tensor_strands : ∀ u v : List Bool, tensor (strands u) (strands v) = strands (u ++ v)
  tensor_comp : ∀ {u v w x y z : List Bool} (f : FramedHom u v) (f' : FramedHom v w)
    (g : FramedHom x y) (g' : FramedHom y z),
    tensor (comp f f') (comp g g') = comp (tensor f g) (tensor f' g')
  tensor_assoc : ∀ {u v w z x y : List Bool} (f : FramedHom u v) (g : FramedHom w z)
    (h : FramedHom x y), HEq (tensor (tensor f g) h) (tensor f (tensor g h))
  strands_nil_tensor : ∀ {u v : List Bool} (f : FramedHom u v), tensor (strands []) f = f
  tensor_strands_nil : ∀ {u v : List Bool} (f : FramedHom u v), HEq (tensor f (strands [])) f
  /-- the zig-zag identity for the strand of sign `s` -/
  zig : ∀ s : Bool, comp (u := [s]) (v := [s, !s, s]) (w := [s])
    (tensor (u := []) (v := [s, !s]) (cup s) (strands [s]))
    (tensor (w := [!s, s]) (z := []) (strands [s]) (cap s)) = strands [s]
  /-- the zig-zag identity for the strand of sign `!s` -/
  zag : ∀ s : Bool, comp (u := [!s]) (v := [!s, s, !s]) (w := [!s])
    (tensor (w := []) (z := [s, !s]) (strands [!s]) (cup s))
    (tensor (u := [!s, s]) (v := []) (cap s) (strands [!s])) = strands [!s]
  /-- a crossing followed by the opposite crossing is the identity -/
  crossing_inv : ∀ p s t : Bool, comp (crossing p s t) (crossing (!p) t s) = strands [s, t]
  /-- the Yang–Baxter relation -/
  yangBaxter : ∀ s t u : Bool,
    comp (u := [s, t, u]) (v := [t, s, u]) (w := [u, t, s])
        (tensor (crossing true s t) (strands [u]))
        (comp (v := [t, u, s]) (tensor (strands [t]) (crossing true s u))
          (tensor (crossing true t u) (strands [s]))) =
      comp (u := [s, t, u]) (v := [s, u, t]) (w := [u, t, s])
        (tensor (strands [s]) (crossing true t u))
        (comp (v := [u, s, t]) (tensor (crossing true s u) (strands [t]))
          (tensor (strands [u]) (crossing true s t)))
  /-- a strand on the left of a cup passes to its right -/
  cupRight : ∀ s t : Bool,
    comp (u := [t]) (v := [t, s, !s]) (w := [s, !s, t])
        (tensor (w := []) (z := [s, !s]) (strands [t]) (cup s))
        (comp (v := [s, t, !s]) (tensor (crossing true t s) (strands [!s]))
          (tensor (strands [s]) (crossing true t (!s)))) =
      tensor (u := []) (v := [s, !s]) (cup s) (strands [t])
  /-- a strand on the right of a cup passes to its left -/
  cupLeft : ∀ s t : Bool,
    comp (u := [t]) (v := [s, !s, t]) (w := [t, s, !s])
        (tensor (u := []) (v := [s, !s]) (cup s) (strands [t]))
        (comp (v := [s, t, !s]) (tensor (strands [s]) (crossing true (!s) t))
          (tensor (crossing true s t) (strands [!s]))) =
      tensor (w := []) (z := [s, !s]) (strands [t]) (cup s)
  /-- a strand on the left of a cap passes to its right -/
  capRight : ∀ s t : Bool,
    comp (u := [t, !s, s]) (v := [!s, t, s]) (w := [t])
        (tensor (crossing true t (!s)) (strands [s]))
        (comp (v := [!s, s, t]) (tensor (strands [!s]) (crossing true t s))
          (tensor (u := [!s, s]) (v := []) (cap s) (strands [t]))) =
      tensor (w := [!s, s]) (z := []) (strands [t]) (cap s)
  /-- a strand on the right of a cap passes to its left -/
  capLeft : ∀ s t : Bool,
    comp (u := [!s, s, t]) (v := [!s, t, s]) (w := [t])
        (tensor (strands [!s]) (crossing true s t))
        (comp (v := [t, !s, s]) (tensor (crossing true (!s) t) (strands [s]))
          (tensor (w := [!s, s]) (z := []) (strands [t]) (cap s))) =
      tensor (u := [!s, s]) (v := []) (cap s) (strands [t])
  /-- the curls on the two sides of a strand agree -/
  curlL_eq_curlR : ∀ p s : Bool,
    comp (u := [s]) (v := [!s, s, s]) (w := [s])
        (tensor (u := []) (v := [!s, s]) (cup' s) (strands [s]))
        (comp (v := [!s, s, s]) (tensor (strands [!s]) (crossing p s s))
          (tensor (u := [!s, s]) (v := []) (cap s) (strands [s]))) =
      comp (u := [s]) (v := [s, s, !s]) (w := [s])
        (tensor (w := []) (z := [s, !s]) (strands [s]) (cup s))
        (comp (v := [s, s, !s]) (tensor (crossing p s s) (strands [!s]))
          (tensor (w := [s, !s]) (z := []) (strands [s]) (cap' s)))
  /-- a curl followed by the opposite curl is the identity -/
  curlR_comp_curlR : ∀ p s : Bool,
    comp
        (comp (u := [s]) (v := [s, s, !s]) (w := [s])
          (tensor (w := []) (z := [s, !s]) (strands [s]) (cup s))
          (comp (v := [s, s, !s]) (tensor (crossing p s s) (strands [!s]))
            (tensor (w := [s, !s]) (z := []) (strands [s]) (cap' s))))
        (comp (u := [s]) (v := [s, s, !s]) (w := [s])
          (tensor (w := []) (z := [s, !s]) (strands [s]) (cup s))
          (comp (v := [s, s, !s]) (tensor (crossing (!p) s s) (strands [!s]))
            (tensor (w := [s, !s]) (z := []) (strands [s]) (cap' s)))) =
      strands [s]
  /-- the positive curl of the strand directed downwards is one full turn of the framing -/
  curlR_eq_twist :
    comp (u := [true]) (v := [true, true, false]) (w := [true])
        (tensor (w := []) (z := [true, false]) (strands [true]) (cup true))
        (comp (v := [true, true, false]) (tensor (crossing true true true) (strands [false]))
          (tensor (w := [true, false]) (z := []) (strands [true]) (cap false))) =
      twist

namespace Stacking

open RibbonCat

variable (G : Stacking)

/-- The strict model of the generating data of the presented ribbon category given by stacking
and juxtaposition of classes of framed tangles. -/
noncomputable def model : StrictModel sig FramedHom where
  id := strands
  comp := G.comp
  tensor := G.tensor
  id_comp := G.strands_comp
  comp_id := G.comp_strands
  assoc := G.comp_assoc
  tensor_id := G.tensor_strands
  tensor_comp := G.tensor_comp
  tensor_assoc := G.tensor_assoc
  id_nil_tensor := G.strands_nil_tensor
  tensor_id_nil := G.tensor_strands_nil
  gen := genClass
  zig := G.zig
  zag := G.zag

/-- The class of framed tangles of a planar diagram of crossings, cups and caps. -/
noncomputable def eval {A B : Diag} (f : A ⟶ B) : FramedHom A.as B.as := G.model.eval f

theorem eval_id (A : Diag) : G.eval (𝟙 A) = strands A.as := G.model.eval_id A

theorem eval_comp {A B C : Diag} (f : A ⟶ B) (g : B ⟶ C) :
    G.eval (f ≫ g) = G.comp (G.eval f) (G.eval g) := G.model.eval_comp f g

theorem eval_whiskerLeft (Z : Diag) {A B : Diag} (f : A ⟶ B) :
    G.eval (Z ◁ f) = G.tensor (strands Z.as) (G.eval f) := G.model.eval_whiskerLeft Z f

theorem eval_whiskerRight {A B : Diag} (f : A ⟶ B) (Z : Diag) :
    G.eval (f ▷ Z) = G.tensor (G.eval f) (strands Z.as) := G.model.eval_whiskerRight f Z

theorem eval_tensorHom {A₁ B₁ A₂ B₂ : Diag} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    G.eval (f ⊗ₘ g) = G.tensor (G.eval f) (G.eval g) := G.model.eval_tensorHom f g

theorem eval_cross (p s t : Bool) : G.eval (Diag.cross p s t) = crossing p s t :=
  G.model.eval_genHom _

theorem eval_cup (s : Bool) : G.eval (Diag.cup s) = cup s := G.model.eval_genHom _

theorem eval_cap (s : Bool) : G.eval (Diag.cap s) = cap s := G.model.eval_genHom _

theorem eval_associator_hom (s t u : Bool) :
    G.eval (α_ (Diag.pt s) (Diag.pt t) (Diag.pt u)).hom = strands [s, t, u] :=
  eq_of_heq (G.model.eval_ofEq _)

theorem eval_associator_inv (s t u : Bool) :
    G.eval (α_ (Diag.pt s) (Diag.pt t) (Diag.pt u)).inv = strands [s, t, u] :=
  eq_of_heq (G.model.eval_ofEq _)

theorem eval_leftUnitor_hom (s : Bool) : G.eval (λ_ (Diag.pt s)).hom = strands [s] :=
  eq_of_heq (G.model.eval_ofEq _)

theorem eval_leftUnitor_inv (s : Bool) : G.eval (λ_ (Diag.pt s)).inv = strands [s] :=
  eq_of_heq (G.model.eval_ofEq _)

theorem eval_rightUnitor_hom (s : Bool) : G.eval (ρ_ (Diag.pt s)).hom = strands [s] :=
  eq_of_heq (G.model.eval_ofEq _)

theorem eval_rightUnitor_inv (s : Bool) : G.eval (ρ_ (Diag.pt s)).inv = strands [s] :=
  eq_of_heq (G.model.eval_ofEq _)

theorem eval_cup' (s : Bool) : G.eval (Diag.cup' s) = cup' s := by
  cases s
  · exact G.eval_cup true
  · exact G.eval_cup false

theorem eval_cap' (s : Bool) : G.eval (Diag.cap' s) = cap' s := by
  cases s
  · exact G.eval_cap true
  · exact G.eval_cap false

/-- The class of the right curl of a strand. -/
theorem eval_curlR (p s : Bool) :
    G.eval (Diag.curlR p s) =
      G.comp (u := [s]) (v := [s, s, !s]) (w := [s])
        (G.tensor (w := []) (z := [s, !s]) (strands [s]) (cup s))
        (G.comp (v := [s, s, !s]) (G.tensor (crossing p s s) (strands [!s]))
          (G.tensor (w := [s, !s]) (z := []) (strands [s]) (cap' s))) := by
  simp only [Diag.curlR, G.eval_comp, G.eval_whiskerLeft, G.eval_whiskerRight, G.eval_cross,
    G.eval_cup, G.eval_cap', G.eval_associator_hom, G.eval_associator_inv,
    G.eval_rightUnitor_hom, G.eval_rightUnitor_inv]
  repeat erw [G.strands_comp]
  repeat erw [G.comp_strands]
  rfl

/-- The class of the left curl of a strand. -/
theorem eval_curlL (p s : Bool) :
    G.eval (Diag.curlL p s) =
      G.comp (u := [s]) (v := [!s, s, s]) (w := [s])
        (G.tensor (u := []) (v := [!s, s]) (cup' s) (strands [s]))
        (G.comp (v := [!s, s, s]) (G.tensor (strands [!s]) (crossing p s s))
          (G.tensor (u := [!s, s]) (v := []) (cap s) (strands [s]))) := by
  simp only [Diag.curlL, G.eval_comp, G.eval_whiskerLeft, G.eval_whiskerRight, G.eval_cross,
    G.eval_cup', G.eval_cap, G.eval_associator_hom, G.eval_associator_inv,
    G.eval_leftUnitor_hom, G.eval_leftUnitor_inv]
  repeat erw [G.strands_comp]
  repeat erw [G.comp_strands]
  rfl

/-- The classes of framed tangles of two planar diagrams related by a relation of the presented
ribbon category are equal. -/
theorem eval_eq_of_rel {A B : Diag} {f g : A ⟶ B} (h : Rel f g) : G.eval f = G.eval g := by
  cases h with
  | inv p s t =>
    rw [G.eval_comp, G.eval_cross, G.eval_cross, G.eval_id]
    exact G.crossing_inv p s t
  | yangBaxter s t u =>
    simp only [G.eval_comp, G.eval_whiskerLeft, G.eval_whiskerRight, G.eval_cross,
      G.eval_associator_hom, G.eval_associator_inv]
    repeat erw [G.strands_comp]
    repeat erw [G.comp_strands]
    exact G.yangBaxter s t u
  | cupRight s t =>
    simp only [G.eval_comp, G.eval_whiskerLeft, G.eval_whiskerRight, G.eval_cross, G.eval_cup,
      G.eval_associator_hom, G.eval_associator_inv, G.eval_rightUnitor_hom,
      G.eval_leftUnitor_inv]
    repeat erw [G.strands_comp]
    repeat erw [G.comp_strands]
    exact G.cupRight s t
  | cupLeft s t =>
    simp only [G.eval_comp, G.eval_whiskerLeft, G.eval_whiskerRight, G.eval_cross, G.eval_cup,
      G.eval_associator_hom, G.eval_associator_inv, G.eval_leftUnitor_hom,
      G.eval_rightUnitor_inv]
    repeat erw [G.strands_comp]
    repeat erw [G.comp_strands]
    exact G.cupLeft s t
  | capRight s t =>
    simp only [G.eval_comp, G.eval_whiskerLeft, G.eval_whiskerRight, G.eval_cross, G.eval_cap,
      G.eval_associator_hom, G.eval_associator_inv, G.eval_rightUnitor_hom,
      G.eval_leftUnitor_inv]
    repeat erw [G.strands_comp]
    repeat erw [G.comp_strands]
    exact G.capRight s t
  | capLeft s t =>
    simp only [G.eval_comp, G.eval_whiskerLeft, G.eval_whiskerRight, G.eval_cross, G.eval_cap,
      G.eval_associator_hom, G.eval_associator_inv, G.eval_leftUnitor_hom,
      G.eval_rightUnitor_inv]
    repeat erw [G.strands_comp]
    repeat erw [G.comp_strands]
    exact G.capLeft s t
  | curlL_pos s =>
    rw [G.eval_curlL, G.eval_curlR]
    exact G.curlL_eq_curlR true s
  | curlL_neg s =>
    rw [G.eval_curlL, G.eval_curlR]
    exact G.curlL_eq_curlR false s
  | curlR_pos_neg s =>
    rw [G.eval_comp, G.eval_curlR, G.eval_curlR, G.eval_id]
    exact G.curlR_comp_curlR true s
  | curlR_neg_pos s =>
    rw [G.eval_comp, G.eval_curlR, G.eval_curlR, G.eval_id]
    exact G.curlR_comp_curlR false s

theorem eval_eq_of_closure {A B : Diag} {f g : A ⟶ B} (h : MonoidalQuotient.Closure Rel f g) :
    G.eval f = G.eval g := by
  induction h with
  | of h => exact G.eval_eq_of_rel h
  | whiskerLeft X _ ih => rw [G.eval_whiskerLeft, G.eval_whiskerLeft, ih]
  | whiskerRight Z _ ih => rw [G.eval_whiskerRight, G.eval_whiskerRight, ih]
  | comp_left f _ ih => rw [G.eval_comp, G.eval_comp, ih]
  | comp_right g _ ih => rw [G.eval_comp, G.eval_comp, ih]

/-- The class of framed tangles of a morphism of the presented ribbon category. -/
noncomputable def real {v w : RibbonCat} (f : v ⟶ w) : FramedHom v w :=
  Quot.lift (fun f' : v.as ⟶ w.as => G.eval f') (fun _ _ h => G.eval_eq_of_closure h) f

theorem real_id (v : RibbonCat) : G.real (𝟙 v) = strands v := G.eval_id v

theorem real_comp {u v w : RibbonCat} (f : u ⟶ v) (g : v ⟶ w) :
    G.real (f ≫ g) = G.comp (G.real f) (G.real g) := by
  induction f using MonoidalQuotient.hom_induction with | _ f =>
  induction g using MonoidalQuotient.hom_induction with | _ g =>
  exact G.eval_comp f g

theorem real_tensorHom {u v w z : RibbonCat} (f : u ⟶ v) (g : w ⟶ z) :
    G.real (f ⊗ₘ g) = G.tensor (G.real f) (G.real g) := by
  induction f using MonoidalQuotient.hom_induction with | _ f =>
  induction g using MonoidalQuotient.hom_induction with | _ g =>
  have e : RibbonCat.proj.map f ⊗ₘ RibbonCat.proj.map g = RibbonCat.proj.map (f ⊗ₘ g) :=
    (MonoidalQuotient.functor_map_tensorHom Rel f g).symm
  exact (congrArg (fun k => G.real k) e).trans (G.eval_tensorHom f g)

theorem real_whiskerLeft (u : RibbonCat) {v w : RibbonCat} (f : v ⟶ w) :
    G.real (u ◁ f) = G.tensor (strands u) (G.real f) := by
  induction f using MonoidalQuotient.hom_induction with | _ f =>
  exact G.eval_whiskerLeft u.as f

theorem real_whiskerRight {v w : RibbonCat} (f : v ⟶ w) (u : RibbonCat) :
    G.real (f ▷ u) = G.tensor (G.real f) (strands u) := by
  induction f using MonoidalQuotient.hom_induction with | _ f =>
  exact G.eval_whiskerRight f u.as

theorem real_X_hom (s t : Bool) : G.real (X s t).hom = crossing true s t := G.eval_cross true s t

theorem real_X_inv (s t : Bool) : G.real (X s t).inv = crossing false t s :=
  G.eval_cross false t s

theorem real_cup (s : Bool) : G.real (RibbonCat.cup s) = cup s := G.eval_cup s

theorem real_cap (s : Bool) : G.real (RibbonCat.cap s) = cap s := G.eval_cap s

theorem real_twistPt : G.real (twistPt true).hom = twist :=
  (G.eval_curlR true true).trans G.curlR_eq_twist

/-- The class of a slab: the class of its generator between vertical strands. -/
noncomputable def slabClass (s : Slab sig) : FramedHom s.src s.tgt :=
  G.tensor (strands s.left) (G.tensor (genClass s.gen) (strands s.right))

/-- The class of a word of slabs: the composite of the classes of its slabs. -/
noncomputable def wordClass (W : List (Slab sig)) {v w : List Bool} (h : IsPath v W w) :
    FramedHom v w :=
  G.model.path W h

theorem wordClass_nil (v : List Bool) (h : IsPath (S := sig) v [] v) :
    G.wordClass [] h = strands v := rfl

theorem wordClass_cons (s : Slab sig) (W : List (Slab sig)) {w : List Bool}
    (h : IsPath s.src (s :: W) w) :
    G.wordClass (s :: W) h = G.comp (G.slabClass s) (G.wordClass W h.2) := rfl

/-- The class of the morphism of a word of slabs is the class of the word. -/
theorem real_ofWord {v w : List Bool} (W : List (Slab sig)) (h : IsPath v W w) :
    G.real (ofWord W h) = G.wordClass W h :=
  G.model.eval_mk ⟨W, h⟩

/-- The classes of the morphisms of the presented ribbon category are pairwise different and
exhaust the classes of framed tangles as soon as every class of framed tangles is the class of a
word of slabs, and two words with the same class give the same morphism of the presented
category. -/
theorem bijective_real
    (honto : ∀ {v w : List Bool} (f : FramedHom v w),
      ∃ (W : List (Slab sig)) (h : IsPath v W w), G.wordClass W h = f)
    (hinj : ∀ {v w : List Bool} (W W' : List (Slab sig)) (h : IsPath v W w)
      (h' : IsPath v W' w), G.wordClass W h = G.wordClass W' h' → ofWord W h = ofWord W' h')
    (v w : RibbonCat) : Function.Bijective (G.real : (v ⟶ w) → FramedHom v w) := by
  have hword : ∀ f : v ⟶ w, ∃ (W : List (Slab sig)) (h : IsPath (S := sig) v W w),
      f = ofWord W h := by
    intro f
    induction f using MonoidalQuotient.hom_induction with | _ f =>
    induction f using Autonomous.WordCat.hom_induction with | _ a =>
    exact ⟨a.slabs, a.isPath, rfl⟩
  constructor
  · intro f g hfg
    obtain ⟨W, h, rfl⟩ := hword f
    obtain ⟨W', h', rfl⟩ := hword g
    exact hinj W W' h h' ((G.real_ofWord W h).symm.trans (hfg.trans (G.real_ofWord W' h')))
  · intro f
    obtain ⟨W, h, rfl⟩ := honto f
    exact ⟨ofWord W h, G.real_ofWord W h⟩

end Stacking

end FramedHom

end TangleB
