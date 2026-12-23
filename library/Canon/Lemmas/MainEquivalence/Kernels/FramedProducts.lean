import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ChainChanges
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.StrictSquares
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedRestriction

/-!
# Squares of powers of the affine Grassmannian

A framed chain of `n` bundles consists of `n` points of the affine Grassmannian.  The maps that
forget some of the points form strict pullbacks, with each other and with the chains of loops.

## Main definitions and results

* `SatakeTheory.OneLabel.pointsToLoops`, `SatakeTheory.OneLabel.isPullback_pointsToLoops`: points of the
  affine Grassmannian are a pullback of chains of loops.
* `SatakeTheory.OneLabel.isPullback_framedRestrict`: three points are two pairs with one in common.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

namespace SatakeTheory.OneLabel

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The bundles after the framed one. -/
@[reducible] def pointsToLoops (n : ℕ) :
    (framedChains k H n).toBasedCategory ⥤ᵇ (loopPrestack k H (Fin n)).toBasedCategory :=
  (framedToLoops k H n).comp (LoopChain.restrict Fin.succ)

variable {k H}

/-- **Framed chains are a fibre product** of chains, for any part of the bundles. -/
theorem isPullback_pointsToLoops {m n : ℕ} (φ : Fin m → Fin n) :
    IsPullback (nerveMap (pointsToLoops k H n).toFunctor)
      (nerveMap (framedRestrict k H φ).toFunctor)
      (nerveMap (LoopChain.restrict (k := k) (H := H) φ).toFunctor)
      (nerveMap (pointsToLoops k H m).toFunctor) := by
  refine isPullback_nerveMap_of_existsUnique rfl (fun (e : LoopChain k H (Fin n))
      (a : FramedChain k H m) h => ?_) fun {x y : FramedChain k H n} f f' h => ?_
  · obtain ⟨R, l⟩ := e
    obtain ⟨R', l'⟩ := a
    obtain ⟨rfl, h⟩ := LoopChain.mk.inj h
    replace h := eq_of_heq h
    refine ⟨(⟨R, l⟩ : FramedChain k H n), ⟨rfl, congrArg (FramedChain.mk R) h⟩,
      fun (d : FramedChain k H n) hd => ?_⟩
    obtain ⟨R', l''⟩ := d
    obtain ⟨rfl, h'⟩ := LoopChain.mk.inj hd.1
    exact congrArg (FramedChain.mk R') (eq_of_heq h')
  · obtain ⟨h₁, h₂⟩ := LoopChain.change_eq _ _ h
    let base : ((framedRestrict k H φ).obj x ⟶ (framedRestrict k H φ).obj y) →
      (x.base ⟶ y.base) := FramedChain.Hom.base
    have h₁ : LoopChain.Hom.change f = DiscChange.ofUnit (base f') 1 := h₁
    have h₂ : LoopChain.Hom.shift f = 1 := h₂
    refine ⟨(⟨base f', fun i => ?_⟩ : FramedChain.Hom x y),
      ⟨LoopChain.Hom.ext h₁.symm h₂.symm, rfl⟩,
      fun t ht => FramedChain.Hom.ext (congrArg base ht.2)⟩
    have h₃ := LoopChain.Hom.isArc f i
    rw [h₁, h₂, mul_one] at h₃
    exact h₃

/-- The pair of loops of two points of the affine Grassmannian. -/
theorem lastPair_eq_pointsToLoops : lastPair k H = pointsToLoops k H 2 :=
  congrArg (fun φ => (framedToLoops k H 2).comp (LoopChain.restrict φ))
    (funext fun i => by fin_cases i <;> rfl)

/-- Morphisms that are equal up to equalities of framed chains over one algebra are the same map of
algebras. -/
theorem FramedChain.base_eq {n : ℕ} {R S : CommAlgCat.{u} k} {a a' : Fin n → LoopGroup k H R}
    {b b' : Fin n → LoopGroup k H S} (ha : (⟨R, a⟩ : FramedChain k H n) = ⟨R, a'⟩)
    (hb : (⟨S, b'⟩ : FramedChain k H n) = ⟨S, b⟩) {f : (⟨R, a⟩ : FramedChain k H n) ⟶ ⟨S, b⟩}
    {f' : (⟨R, a'⟩ : FramedChain k H n) ⟶ ⟨S, b'⟩} (h : f = eqToHom ha ≫ f' ≫ eqToHom hb) :
    Hom.base f = Hom.base f' := by
  obtain rfl := eq_of_heq (FramedChain.mk.inj ha).2
  obtain rfl := eq_of_heq (FramedChain.mk.inj hb).2
  obtain rfl : f = f' := h.trans ((Category.id_comp _).trans (Category.comp_id _))
  rfl

/-- Morphisms between equal framed chains over the same map of algebras are equal. -/
theorem FramedChain.hom_heq {n : ℕ} {R S : CommAlgCat.{u} k} {a a' : Fin n → LoopGroup k H R}
    {b b' : Fin n → LoopGroup k H S} (ha : a = a') (hb : b = b')
    {f : (⟨R, a⟩ : FramedChain k H n) ⟶ ⟨S, b⟩} {f' : (⟨R, a'⟩ : FramedChain k H n) ⟶ ⟨S, b'⟩}
    (h : Hom.base f = Hom.base f') : HEq f f' := by
  subst ha hb
  exact heq_of_eq (Hom.ext h)

/-- The bundle in common of the first two and the last two of three. -/
theorem framedRestrict_comp : (framedRestrict k H ![(1 : Fin 3), 2]).comp
    (framedRestrict k H ![(0 : Fin 2)]) =
      (framedRestrict k H ![(0 : Fin 3), 1]).comp (framedRestrict k H ![(1 : Fin 2)]) :=
  have w {X : Type u} (l : Fin 3 → X) : (l ∘ ![1, 2]) ∘ ![(0 : Fin 2)] =
      (l ∘ ![0, 1]) ∘ ![(1 : Fin 2)] := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    rfl
  based_ext <| CategoryTheory.Functor.hext
    (fun P : FramedChain k H 3 => congrArg (FramedChain.mk P.base) (w P.loop))
    fun (P Q : FramedChain k H 3) _ => FramedChain.hom_heq (w P.loop) (w Q.loop) rfl

/-- **Three bundles** are two pairs with one bundle in common. -/
theorem isPullback_framedRestrict :
    IsPullback (nerveMap (framedRestrict k H ![(1 : Fin 3), 2]).toFunctor)
      (nerveMap (framedRestrict k H ![(0 : Fin 3), 1]).toFunctor)
      (nerveMap (framedRestrict k H ![(0 : Fin 2)]).toFunctor)
      (nerveMap (framedRestrict k H ![(1 : Fin 2)]).toFunctor) := by
  refine isPullback_nerveMap_of_existsUnique (congrArg BasedFunctor.toFunctor framedRestrict_comp)
    (fun (e : FramedChain k H 2) (a : FramedChain k H 2) h => ?_)
    fun {x y : FramedChain k H 3}
      (f : FramedChain.Hom ⟨x.base, x.loop ∘ ![1, 2]⟩ ⟨y.base, y.loop ∘ ![1, 2]⟩)
      (f' : FramedChain.Hom ⟨x.base, x.loop ∘ ![0, 1]⟩ ⟨y.base, y.loop ∘ ![0, 1]⟩) h => ?_
  · obtain ⟨R, l⟩ := e
    obtain ⟨R', l'⟩ := a
    obtain ⟨rfl, h⟩ := FramedChain.mk.inj h
    replace h : l 0 = l' 1 := congrFun (eq_of_heq h) 0
    refine ⟨(⟨R, ![l' 0, l 0, l 1]⟩ : FramedChain k H 3),
      ⟨congrArg (FramedChain.mk R) (funext fun i => by fin_cases i <;> rfl),
        congrArg (FramedChain.mk R) (funext fun i => by fin_cases i <;> [rfl; exact h])⟩,
      fun (d : FramedChain k H 3) hd => ?_⟩
    obtain ⟨R', l''⟩ := d
    obtain ⟨rfl, h'⟩ := FramedChain.mk.inj hd.1
    replace h' := eq_of_heq h'
    have h'' := eq_of_heq (FramedChain.mk.inj hd.2).2
    exact congrArg (FramedChain.mk R') (funext fun i => by
      fin_cases i <;> [exact congrFun h'' 0; exact congrFun h' 0; exact congrFun h' 1])
  · have h₁ := FramedChain.base_eq _ _ h
    replace h₁ : f.base = f'.base := h₁
    have h₂ := f'.isArc 0
    rw [← h₁] at h₂
    exact ⟨(⟨f.base, Fin.forall_fin_succ.2 ⟨h₂, Fin.forall_fin_two.2 ⟨f.isArc 0, f.isArc 1⟩⟩⟩ :
      FramedChain.Hom x y),
      ⟨rfl, FramedChain.Hom.ext h₁⟩, fun t ht => FramedChain.Hom.ext (congrArg
        (FramedChain.Hom.base (P := ⟨x.base, x.loop ∘ ![1, 2]⟩)
          (Q := ⟨y.base, y.loop ∘ ![1, 2]⟩)) ht.1)⟩

end SatakeTheory.OneLabel

end
