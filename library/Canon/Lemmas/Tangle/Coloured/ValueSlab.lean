/-
The value of the class of a slab and of a word of slabs of coloured framed tangles.
-/
import Canon.Lemmas.Tangle.Coloured.ValueBasic
import Canon.Lemmas.Tangle.Coloured.ValueTensor
import Canon.Lemmas.Autonomous.ListCross

/-!
# The value of a slab and of a word of slabs

Let `C` be a ribbon category. The value `TangleB.FramedHom.cval` of the class of a slab, a
generator between vertical strands, is the value of the generator with the colours of the
passive strands on its two sides, and the value of the class of a word of slabs is the composite
of the values of its slabs.

* `TangleB.FramedHom.cval_strands_tensor`, `TangleB.FramedHom.cval_tensor_strands`: vertical
  strands on the left or on the right of a class.
* `TangleB.FramedHom.cval_slabClass`: the value of the class of a slab.
* `TangleB.FramedHom.cval_wordClass_cons`: the value of the class of a word with a first slab.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

namespace TangleB

namespace FramedHom

open RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) {x y : List Bool}

/-- The value of a class at two coloured words given up to equality: the value at the equal
words, between the transports of the products of the words. -/
theorem cval_castIso {v w : List Bool} (f : FramedHom v w) {vb vb' vt vt' : List (C × Bool)}
    (eb : vb = vb') (et : vt = vt') :
    f.cval hθ vb vt =
      (castIso signedObj eb).hom ≫ f.cval hθ vb' vt' ≫ (castIso signedObj et.symm).hom := by
  subst eb et
  simp

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- Vertical strands admit their own colours on the two lines. -/
theorem admits_strands_map (Lc : List (C × Bool)) :
    (strands (Lc.map Prod.snd)).Admits (Lc.map Prod.fst) (Lc.map Prod.fst) :=
  haveI : Nonempty C := ⟨𝟙_ C⟩
  (admits_strands_iff _).2 ⟨rfl, by simp⟩

/-- **Vertical strands on the left.** The value of a class with vertical strands on its left is
the value of the class with the colours of the strands as passive factors on the left. -/
theorem cval_strands_tensor {f : FramedHom x y} (Lc : List (C × Bool))
    (hc : (FramedHom.stacking.tensor (strands (Lc.map Prod.snd)) f).NoCircles)
    {vb vt : List (C × Bool)} (hf : f.Admits (vb.map Prod.fst) (vt.map Prod.fst))
    (hx : vb.map Prod.snd = x) (hy : vt.map Prod.snd = y) :
    (FramedHom.stacking.tensor (strands (Lc.map Prod.snd)) f).cval hθ (Lc ++ vb) (Lc ++ vt) =
      listWhiskerLeft signedObj Lc (f.cval hθ vb vt) := by
  rw [cval_tensor hθ hc (admits_strands_map Lc) hf rfl rfl hx hy, cval_strands,
    listWhiskerLeft_eq, id_tensorHom]

/-- **Vertical strands on the right.** The value of a class with vertical strands on its right
is the value of the class whiskered by the product of the colours of the strands, between the
comparisons of the products of the concatenations. -/
theorem cval_tensor_strands {f : FramedHom x y} (Rc : List (C × Bool))
    (hc : (FramedHom.stacking.tensor f (strands (Rc.map Prod.snd))).NoCircles)
    {vb vt : List (C × Bool)} (hf : f.Admits (vb.map Prod.fst) (vt.map Prod.fst))
    (hx : vb.map Prod.snd = x) (hy : vt.map Prod.snd = y) :
    (FramedHom.stacking.tensor f (strands (Rc.map Prod.snd))).cval hθ (vb ++ Rc) (vt ++ Rc) =
      (appIso signedObj vb Rc).hom ≫ f.cval hθ vb vt ▷ listObj signedObj Rc ≫
        (appIso signedObj vt Rc).inv := by
  rw [cval_tensor hθ hc hf (admits_strands_map Rc) hx hy rfl rfl, cval_strands,
    tensorHom_id]

/-- **The value of the class of a slab**: the value of its generator, whiskered by the product
of the colours of the passive strands on the right, with the colours of the passive strands on
the left as passive factors. -/
theorem cval_slabClass (s : Slab sig) (hc : (FramedHom.stacking.slabClass s).NoCircles)
    (Lc Mc Mc' Rc : List (C × Bool)) (hl : Lc.map Prod.snd = s.left)
    (hr : Rc.map Prod.snd = s.right) (hm : Mc.map Prod.snd = s.gen.dom)
    (hm' : Mc'.map Prod.snd = s.gen.cod)
    (hg : (genClass s.gen).Admits (Mc.map Prod.fst) (Mc'.map Prod.fst)) :
    (FramedHom.stacking.slabClass s).cval hθ (Lc ++ (Mc ++ Rc)) (Lc ++ (Mc' ++ Rc)) =
      listWhiskerLeft signedObj Lc ((appIso signedObj Mc Rc).hom ≫
        (genClass s.gen).cval hθ Mc Mc' ▷ listObj signedObj Rc ≫
          (appIso signedObj Mc' Rc).inv) := by
  obtain ⟨l, g, r⟩ := s
  change Lc.map Prod.snd = l at hl
  change Rc.map Prod.snd = r at hr
  subst hl hr
  change (FramedHom.stacking.tensor (strands (Lc.map Prod.snd))
    (FramedHom.stacking.tensor (genClass g) (strands (Rc.map Prod.snd)))).NoCircles at hc
  have hc' := (FramedHom.stacking.noCircles_tensor hc).2
  have hA : (FramedHom.stacking.tensor (genClass g) (strands (Rc.map Prod.snd))).Admits
      ((Mc ++ Rc).map Prod.fst) ((Mc' ++ Rc).map Prod.fst) := by
    rw [List.map_append, List.map_append]
    exact (FramedHom.stacking.admits_tensor_iff _ _).2
      ⟨_, _, _, _, rfl, rfl, hg, admits_strands_map Rc⟩
  change (FramedHom.stacking.tensor (strands (Lc.map Prod.snd))
    (FramedHom.stacking.tensor (genClass g) (strands (Rc.map Prod.snd)))).cval hθ
      (Lc ++ (Mc ++ Rc)) (Lc ++ (Mc' ++ Rc)) = _
  rw [cval_strands_tensor hθ Lc hc hA (by rw [List.map_append, hm])
    (by rw [List.map_append, hm']), cval_tensor_strands hθ Rc hc' hg hm hm']

/-- **The value of the class of a word with a first slab**, without closed components: the value
of the slab followed by the value of the rest of the word, the colours of the strings between
them being given by the coloured word in the middle. -/
theorem cval_wordClass_cons (s : Slab sig) (W : List (Slab sig)) {w : List Bool}
    (h : IsPath s.src (s :: W) w) (hc : (FramedHom.stacking.wordClass (s :: W) h).NoCircles)
    {vb vm vt : List (C × Bool)}
    (hf : (FramedHom.stacking.slabClass s).Admits (vb.map Prod.fst) (vm.map Prod.fst))
    (hg : (FramedHom.stacking.wordClass W h.2).Admits (vm.map Prod.fst) (vt.map Prod.fst))
    (hu : vb.map Prod.snd = s.src) (hv : vm.map Prod.snd = s.tgt)
    (hw : vt.map Prod.snd = w) :
    (FramedHom.stacking.wordClass (s :: W) h).cval hθ vb vt =
      (FramedHom.stacking.slabClass s).cval hθ vb vm ≫
        (FramedHom.stacking.wordClass W h.2).cval hθ vm vt :=
  cval_comp hθ hc hf hg hu hv hw

end FramedHom

end TangleB
