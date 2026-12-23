import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.LabelledPower
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.PowerMaps

/-!
# Powers with constant exponent

Over a space over which the exponent is a disjoint union of sections, a map to the power is a family
of maps, one for each section.

## Main results

* `SatakeTheory.variablePower.existsUnique_of_sections`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat

noncomputable section

namespace SatakeTheory.variablePower

variable {N S A W T K : SSet.{u}} {p : N ⟶ S} {a : S ⟶ A} {q : W ⟶ A} {J : Type*} {t : T ⟶ S}
  {s : J → (T ⟶ N)}

/-- Simplices of the exponent lie on one section when vertices do. -/
theorem existsUnique_section (hp : IsDiscreteRightFibration p) (hs : ∀ j, s j ≫ p = t)
    (hu : ∀ (x : T _⦋0⦌) (z : N _⦋0⦌), p.app _ z = t.app _ x → ∃! j, (s j).app _ x = z)
    {n : SimplexCategoryᵒᵖ} (x : T.obj n) (z : N.obj n) (h : p.app n z = t.app n x) :
    ∃! j, (s j).app n x = z := by
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  obtain ⟨j, hj, hj'⟩ := hu (vertexOf x (Fin.last n)) (vertexOf z (Fin.last n)) (by
    rw [← vertexOf_app, h, vertexOf_app])
  refine ⟨j, hp.eq_of_app_eq ?_ ?_, fun j' h' => hj' j' ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hs j) _) x).trans h.symm
  · rw [vertexOf_app, hj]
  · change (s j').app _ (vertexOf x _) = _
    rw [← vertexOf_app, h']

/-- **Maps to a power whose exponent is a disjoint union of sections** are families of maps. -/
theorem existsUnique_of_sections (hp : IsDiscreteRightFibration p) (hs : ∀ j, s j ≫ p = t)
    (hu : ∀ (x : T _⦋0⦌) (z : N _⦋0⦌), p.app _ z = t.app _ x → ∃! j, (s j).app _ x = z)
    (r : K ⟶ T) (g : J → (K ⟶ W)) (hg : ∀ j, g j ≫ q = r ≫ t ≫ a) :
    ∃! f : K ⟶ variablePower p a q, ∃ hf : f ≫ hom p a q = r ≫ t, ∀ j,
      pullback.lift f (r ≫ s j) (by rw [hf, Category.assoc, hs]) ≫ ev p a q = g j := by
  let u := pullback.fst (r ≫ t) p
  let v := pullback.snd (r ≫ t) p
  choose l hl hl' using fun {n : SimplexCategoryᵒᵖ} (w : (pullback (r ≫ t) p).obj n) =>
    existsUnique_section hp hs hu (r.app n (u.app n w)) (v.app n w) (app_snd_pullback (r ≫ t) p w)
  have hlθ : ∀ {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (w : (pullback (r ≫ t) p).obj n),
      l ((pullback (r ≫ t) p).map θ w) = l w := fun {n m} θ w => (hl' _ _
    ((congrArg (fun x => (s (l w)).app m (r.app m x)) (NatTrans.naturality_apply u θ w)).trans
      ((congrArg ((s (l w)).app m) (NatTrans.naturality_apply r θ _)).trans
        ((NatTrans.naturality_apply (s (l w)) θ _).trans
          ((congrArg (N.map θ) (hl w)).trans (NatTrans.naturality_apply v θ w).symm))))).symm
  let G : pullback (r ≫ t) p ⟶ W :=
    { app := fun n => ↾fun w => (g (l w)).app n (u.app n w)
      naturality := fun n m θ => ConcreteCategory.hom_ext _ _ fun w =>
        (congrArg (fun j => (g j).app m (u.app m _)) (hlθ θ w)).trans
          ((congrArg ((g (l w)).app m) (NatTrans.naturality_apply u θ w)).trans
            (NatTrans.naturality_apply (g (l w)) θ _)) }
  have hG : G ≫ q = u ≫ (r ≫ t) ≫ a := NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun w =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (hg (l w)) n) (u.app n w))
  let i := fun j => pullback.lift (f := r ≫ t) (g := p) (𝟙 K) (r ≫ s j)
    (by rw [Category.id_comp, Category.assoc, hs])
  have hi₁ : ∀ j, i j ≫ u = 𝟙 K := fun j => pullback.lift_fst _ _ _
  have hi₂ : ∀ j, i j ≫ v = r ≫ s j := fun j => pullback.lift_snd _ _ _
  have hi : ∀ {n : SimplexCategoryᵒᵖ} (w : (pullback (r ≫ t) p).obj n),
      (i (l w)).app n (u.app n w) = w := fun {n} w => app_ext_of_isPullback
    (IsPullback.of_hasPullback (r ≫ t) p)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hi₁ (l w)) n) (u.app n w))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (hi₂ (l w)) n) (u.app n w)).trans (hl w))
  have key : ∀ (f : K ⟶ variablePower p a q) (hf : f ≫ hom p a q = r ≫ t),
      evalMap f hf = G ↔ ∀ j,
        pullback.lift f (r ≫ s j) (by rw [hf, Category.assoc, hs]) ≫ ev p a q = g j := by
    intro f hf
    have he : ∀ j, pullback.lift f (r ≫ s j) (by rw [hf, Category.assoc, hs]) ≫ ev p a q =
        i j ≫ evalMap f hf := fun j => by
      refine Eq.trans (congrArg (· ≫ ev p a q) (pullback.hom_ext ?_ ?_)) (Category.assoc _ _ _)
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          Category.id_comp]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    constructor
    · intro h j
      rw [he, h]
      refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
      have hx : u.app n ((i j).app n x) = x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (hi₁ j) n) x
      have hj : j = l ((i j).app n x) := hl' _ _
        ((congrArg ((s j).app n) (congrArg (r.app n) hx)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (hi₂ j) n) x).symm)
      exact congrArg₂ (fun j x => (g j).app n x) hj.symm hx
    · intro h
      refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun w => ?_)
      refine (congrArg ((evalMap f hf).app n) (hi w)).symm.trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app ((he (l w)).symm.trans (h (l w))) n)
        (u.app n w)
  exact ⟨lift (r ≫ t) G hG,
    ⟨lift_hom _ _ _, (key _ _).1 ((eq_lift_iff (lift_hom _ _ _) hG).1 rfl)⟩,
    fun f ⟨hf, hf'⟩ => (eq_lift_iff hf hG).2 ((key f hf).2 hf')⟩

end SatakeTheory.variablePower
