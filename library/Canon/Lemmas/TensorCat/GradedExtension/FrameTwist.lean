/-
Twisted equivalences of extensions from frames whose associativity isomorphisms differ by a twist.
-/
import Canon.Lemmas.TensorCat.GradedExtension.FrameTensor
import Canon.Lemmas.TensorCat.GradedExtension.TensoratorIncl

/-!
# Twisted equivalences from frames

* `TensorCat.GradedExtension.TwistedEquiv ω E E'`: a degree preserving linear equivalence with a
  tensorator coherent up to `ω`, compatible with the identifications with `C`.
* `TensorCat.GradedExtension.Frame.exists_twistedEquiv`: two frames whose associativity
  isomorphisms differ by a unital `ω` give one, carrying one frame to the other.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]

namespace GradedExtension

/-- A degree preserving linear equivalence between extensions, with a tensorator coherent up to
`ω` on homogeneous objects, compatible with the identifications with `C`. -/
structure TwistedEquiv (ω : G → G → G → kˣ) (E E' : GradedExtension C G)
    extends Tensorator ω E E' where
  /-- It is an equivalence. -/
  isEquivalence : functor.IsEquivalence
  /-- It preserves degrees. -/
  map_component (g : G) (x : E.total.carrier) :
    E.grading.component g x → E'.grading.component g (functor.obj x)
  /-- The compatibility with the identifications with `C`. -/
  inclIso : E.incl ⋙ functor ≅ E'.incl
  /-- It respects the tensor products. -/
  inclIso_tensor (b b' : C.carrier) :
    (tensorIso (E.incl.obj b) (E.incl.obj b')).hom ≫
        functor.map (Functor.LaxMonoidal.μ E.incl b b') ≫ inclIso.hom.app (b ⊗ b') =
      (inclIso.hom.app b ⊗ₘ inclIso.hom.app b') ≫ Functor.LaxMonoidal.μ E'.incl b b'

namespace Frame

variable {M : G → FinBimodCat k C C} {E E' : GradedExtension C G}
  {c : ∀ {g h m : G}, g * h = m → FinBimodCat.Composite (M g) (M h) (M m)}
  {ω : G → G → G → kˣ}

/-- Frames whose associativity isomorphisms differ by `ω` are related by a twisted equivalence
that carries the comparisons and both lineators of the one to those of the other. -/
theorem exists_twistedEquiv [Finite G] (K : E.Frame c) (K' : E'.Frame c)
    (hω₁ : ∀ g h, ω 1 g h = 1) (hω₂ : ∀ g h, ω g 1 h = 1)
    (hK : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m) (u : (M g).carrier) (v : (M h).carrier) (r : (M l).carrier),
      (Comparison.assocMap (K'.cmp p) (K'.cmp p') (K'.cmp q) (K'.cmp q') u v r).hom =
        (ω g h l : k) •
          (Comparison.assocMap (K.cmp p) (K.cmp p') (K.cmp q) (K.cmp q') u v r).hom) :
    ∃ (e : TwistedEquiv ω E E')
      (η : ∀ g, intoTotal (K.map g) ⋙ e.functor ≅ intoTotal (K'.map g)),
      e.toTensorator.Matches η K.cmp K'.cmp ∧
        (∀ g b m, e.toTensorator.CarriesLeft η (fun b => e.inclIso.app b) g b m) ∧
        ∀ g m b, e.toTensorator.CarriesRight η (fun b => e.inclIso.app b) g m b := by
  classical
  have := Fintype.ofFinite G
  let t := K.toTensorator K' hK
  have : t.functor.IsEquivalence := isEquivalence_functor K K'
  have hm : t.Matches (K.functorIso K') K.cmp K'.cmp := fun p u v =>
    K.map_cmp_tensorator K' p u v
  obtain ⟨j, hj, hl, hr⟩ := hm.exists_inclIso (K.map_mem) hω₁ hω₂ K.full K.faithful
    fun x hx => (K.essImage 1 x).1 hx
  exact ⟨⟨t, inferInstance, fun g x hx => K.functor_mem K' hx, j, hj⟩,
    K.functorIso K', hm, hl, hr⟩

end Frame

end GradedExtension

end TensorCat

end
