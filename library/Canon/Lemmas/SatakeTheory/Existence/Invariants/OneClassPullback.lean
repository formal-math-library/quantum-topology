import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.SatakeTheory.Existence.Representations.OneClass
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.PowerMaps

/-!
# Spaces of points with one class of labels

A power with only one simplex in the exponent is a base change.  So the spectral space over the
tuples with one class of labels is the fibre product of these tuples and `W`.

## Main results

* `SatakeTheory.variablePower.isPullback_lift_ev`
* `SatakeTheory.isPullback_oneClassValue`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits InfinityCat SSet DerivedGeometry
  LanglandsStatement

noncomputable section

namespace SatakeTheory

section Power

open variablePower

variable {N S A W T L : SSet.{u}} {p : N ⟶ S} {a : S ⟶ A} {q : W ⟶ A} {t : T ⟶ S} {s : T ⟶ N}

/-- **The power with one simplex in the exponent** is the base change of `W`. -/
theorem variablePower.isPullback_lift_ev (hs : s ≫ p = t)
    (hu : ∀ {n : SimplexCategoryᵒᵖ} (x : T.obj n) (z : N.obj n), p.app n z = t.app n x →
      z = s.app n x) {l : L ⟶ variablePower p a q} {f : L ⟶ T} (sq : IsPullback l f (hom p a q) t)
    (w : l ≫ hom p a q = (f ≫ s) ≫ p) :
    IsPullback (pullback.lift l (f ≫ s) w ≫ ev p a q) f q (t ≫ a) := by
  have hsnd : ∀ {C : SSet.{u}} (x : C ⟶ T), pullback.snd (x ≫ t) p = pullback.fst _ _ ≫ x ≫ s := by
    intro C x
    ext n z
    exact hu _ _ (app_snd_pullback (x ≫ t) p z)
  have hev : ∀ {C : SSet.{u}} (m : C ⟶ L) {x : C ⟶ T} {g : C ⟶ variablePower p a q}
      (h : g ≫ hom p a q = x ≫ t), m ≫ f = x → m ≫ l = g →
        evalMap g h = pullback.fst _ _ ≫ m ≫ pullback.lift l (f ≫ s) w ≫ ev p a q := by
    rintro C m _ _ h rfl rfl
    refine (congrArg (· ≫ ev p a q) (pullback.hom_ext ?_ ?_ : _ = pullback.fst _ _ ≫ m ≫
      pullback.lift l (f ≫ s) w)).trans (by simp)
    · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (pullback.fst _ _ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (m ≫ ·) (pullback.lift_fst _ _ _))))).symm
    · exact ((pullback.lift_snd _ _ _).trans (hsnd (m ≫ f))).trans ((Category.assoc _ _ _).trans
        (congrArg (pullback.fst _ _ ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (m ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm)))).symm
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => sq.lift (lift (c.snd ≫ t)
    (pullback.fst _ _ ≫ c.fst) ?_) c.snd (lift_hom _ _ _)) ?_ ?_ ?_⟩⟩
  · rw [Category.assoc, ev_comp, pullback.lift_fst_assoc, reassoc_of% sq.w]
  · rw [Category.assoc, c.condition, Category.assoc]
  · intro c
    let m := sq.lift (lift (c.snd ≫ t) (pullback.fst _ _ ≫ c.fst) (by
      rw [Category.assoc, c.condition, Category.assoc])) c.snd (lift_hom _ _ _)
    have h := (hev m (lift_hom _ _ _) (sq.lift_snd _ _ _) (sq.lift_fst _ _ _)).symm.trans
      ((eq_lift_iff (lift_hom _ _ _) _).1 rfl)
    have e : pullback.lift (𝟙 c.pt) (c.snd ≫ s) (by simp [hs]) ≫ pullback.fst (c.snd ≫ t) p =
      𝟙 _ := pullback.lift_fst _ _ _
    have := pullback.lift (𝟙 c.pt) (c.snd ≫ s) (by simp [hs]) ≫= h
    rwa [reassoc_of% e, reassoc_of% e] at this
  · exact fun c => sq.lift_snd _ _ _
  · intro c m h₁ h₂
    refine sq.hom_ext ?_ (h₂.trans (sq.lift_snd _ _ _).symm)
    rw [sq.lift_fst, eq_lift_iff (by rw [Category.assoc, sq.w, reassoc_of% h₂]),
      hev m _ h₂ rfl, h₁]

end Power

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The points over the tuples with one class of labels** are these tuples with a point of `W`. -/
theorem isPullback_oneClassValue : IsPullback (oneClassValue X W) (Subcomplex.fromPreimage _ _)
    W.proj ((onePreimage (classesOver X).hom).ι ≫ operationTuples.toAlgebras X) :=
  variablePower.isPullback_lift_ev (preimageSection_comp (isDiscreteRightFibration_classesOver X))
    (fun x _ h => (existsUnique_preimage (isDiscreteRightFibration_classesOver X) x.2).unique h
      (existsUnique_preimage (isDiscreteRightFibration_classesOver X) x.2).choose_spec.1)
    (LeftLocalization.isPullback_fromPreimage _ _) _

end SatakeTheory
