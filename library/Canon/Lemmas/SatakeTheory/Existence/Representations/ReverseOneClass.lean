import Canon.Lemmas.SatakeTheory.Existence.Representations.OneClass
import Canon.Lemmas.SatakeTheory.Existence.Representations.ReverseEvaluated
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.ReverseSheaves

/-!
# The point at the only class of labels does not see the orders of operations

Turning the orders of operations round keeps the tuples with one class of labels, and the points of
the spectral space over them keep their point of `W`.  So the sheaves on these points that a tuple
of sheaves on `W` gives are taken to those over the chain of operators turned round.

## Main results

* `SatakeTheory.reverseSpectral_oneClassValue`: the points are kept.
* `SatakeTheory.reverseSheaves_evaluatedFamily`: the sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet FactorisationOperad

noncomputable section

namespace SatakeTheory

namespace variablePower

variable {N S A W : SSet.{u}} {p : N ⟶ S} {a : S ⟶ A} {q : W ⟶ A} {s : S ⟶ S} {c : N ⟶ N}
  (hp : c ≫ p = p ≫ s) (hs : s ≫ s = 𝟙 S) (ha : s ≫ a = a) {n : SimplexCategoryᵒᵖ}

/-- Values at simplices moved by the involutions are kept. -/
theorem ev_twist (hc : c ≫ c = 𝟙 N) {w w' : (pullback (hom p a q) p).obj n}
    (h₁ : (pullback.fst (hom p a q) p).app n w' =
      (twist hp hs ha).app n ((pullback.fst (hom p a q) p).app n w))
    (h₂ : (pullback.snd (hom p a q) p).app n w' = c.app n ((pullback.snd (hom p a q) p).app n w)) :
    (ev p a q).app n w' = (ev p a q).app n w := by
  let x : PowerSimplex p a q n := (pullback.fst (hom p a q) p).app n w
  let z := (pullback.snd (hom p a q) p).app n w
  have hz : c.app n (c.app n z) = z := ConcreteCategory.congr_hom (NatTrans.congr_app hc n) z
  have h := (app_snd_pullback (hom p a q) p w).trans (Functor.map_id_apply S n _).symm
  have h' : p.app n (c.app n z) = S.map (𝟙 n) (twistSimplex hp hs ha x).base :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hp n) z).trans
      ((congrArg (s.app n) (app_snd_pullback (hom p a q) p w)).trans
        (Functor.map_id_apply S n _).symm)
  refine (PowerSimplex.value_congr (p := p) (a := a) (q := q) h₁ rfl h₂ _ h').trans ?_
  exact PowerSimplex.value_congr (x := x) (y := x) rfl rfl hz _ h

end variablePower

section OnePreimage

variable {N S : SSet.{u}} {g : N ⟶ S} {s : S ⟶ S} {c : N ⟶ N} (hg : c ≫ g = g ≫ s)
  (hs : s ≫ s = 𝟙 S) (hc : c ≫ c = 𝟙 N)

include hg hs hc in
/-- An involution keeps the simplices whose vertices have one preimage. -/
theorem app_mem_onePreimage {d : SimplexCategoryᵒᵖ} {x : S.obj d} (h : x ∈ (onePreimage g).obj d) :
    s.app d x ∈ (onePreimage g).obj d := fun θ => by
  have hs' := fun t => ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) t
  have hc' := fun y => ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌)) y
  have hg' := fun y => ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) y
  obtain ⟨y, hy, hu⟩ := h θ
  refine ⟨c.app _ y, ?_, fun y' hy' => ?_⟩
  · exact (hg' y).trans ((congrArg (s.app _) hy).trans (NatTrans.naturality_apply s θ x))
  · refine (hc' y').symm.trans (congrArg (c.app _) (hu _ ?_))
    refine (hg' y').trans ((congrArg (s.app _) (hy'.trans ?_)).trans (hs' (S.map θ x)))
    exact (NatTrans.naturality_apply s θ x).symm

end OnePreimage

section Value

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- Turning the orders round keeps the points over tuples with one class of labels. -/
theorem range_reverseSpectral_le :
    Subcomplex.range ((oneClassPoints X W).ι ≫ reverseSpectral X W) ≤ oneClassPoints X W := by
  rintro d _ ⟨x, rfl⟩
  exact app_mem_onePreimage (reverseClasses_hom X) (reverseTuples_comp_self X)
    (reverseClasses_comp_self X) x.2

theorem oneClassPoint_condition : (oneClassPoints X W).ι ≫ (spectralSpace X W).hom =
    (Subcomplex.fromPreimage _ _ ≫ preimageSection (isDiscreteRightFibration_classesOver X)) ≫
      (classesOver X).hom := by
  rw [Category.assoc, preimageSection_comp]
  rfl

/-- **The point at the only class of labels is kept.** -/
theorem reverseSpectral_oneClassValue :
    Subcomplex.lift _ (range_reverseSpectral_le X W) ≫ oneClassValue X W = oneClassValue X W := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h₁ := fun y => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _
    (oneClassPoint_condition X W)) d) y
  have h₂ := fun y => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _
    (oneClassPoint_condition X W)) d) y
  refine variablePower.ev_twist (reverseClasses_hom X) (reverseTuples_comp_self X)
    (reverseTuples_hom_assoc X _) (reverseClasses_comp_self X) ?_ ?_
  · exact (h₁ _).trans (congrArg ((reverseSpectral X W).app d) (h₁ x)).symm
  · refine (h₂ _).trans (Eq.trans ?_ (congrArg ((reverseClasses X).app d) (h₂ x)).symm)
    have h := fun y => ConcreteCategory.congr_hom (NatTrans.congr_app
      (preimageSection_comp (isDiscreteRightFibration_classesOver X)) d) y
    let y := (Subcomplex.fromPreimage (onePreimage (classesOver X).hom) (spectralSpace X W).hom).app
      d x
    let y' := (Subcomplex.fromPreimage (onePreimage (classesOver X).hom)
      (spectralSpace X W).hom).app d ((Subcomplex.lift _ (range_reverseSpectral_le X W)).app d x)
    refine (existsUnique_preimage (isDiscreteRightFibration_classesOver X) y'.2).unique (h y') ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (reverseClasses_hom X) d) _).trans
      (congrArg ((reverseTuples X).app d) (h y))

end Value

section DGPoints

variable {k : Type u} [Field k] {T : SSet.{u + 1}} {a : T ⟶ animatedAlgebras k} {V : T.Subcomplex}
  {W : Prestack k} {v : (V : SSet.{u + 1}) ⟶ W.points} (hv : v ≫ W.proj = V.ι ≫ a) {g : T ⟶ T}
  (ha : g ≫ a = a) (hV : Subcomplex.range (V.ι ≫ g) ≤ V)

include hV in
/-- A map that keeps a part of a space keeps its dg points. -/
theorem range_dgPointsOverMap_le :
    Subcomplex.range ((dgPart a V).ι ≫ dgPointsOverMap g ha) ≤ dgPart a V := by
  rintro d _ ⟨x, rfl⟩
  exact (congrArg (· ∈ V.obj d) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (dgPointsOverMap_fst ha) d) x.1)).mpr (hV _ ⟨⟨_, x.2⟩, rfl⟩)

/-- A map that keeps the points of `W` at the points of a part keeps the dg points of `W`. -/
theorem lift_dgValue (hgv : Subcomplex.lift _ hV ≫ v = v) :
    Subcomplex.lift _ (range_dgPointsOverMap_le ha hV) ≫ dgValue v hv = dgValue v hv := by
  have h : Subcomplex.lift _ (range_dgPointsOverMap_le ha hV) ≫ Subcomplex.fromPreimage _ _ =
      Subcomplex.fromPreimage _ _ ≫ Subcomplex.lift _ hV := by
    refine (cancel_mono V.ι).1 ?_
    rw [Category.assoc, Subcomplex.fromPreimage_ι, Subcomplex.lift_ι_assoc, Category.assoc,
      Category.assoc, Subcomplex.lift_ι, Subcomplex.fromPreimage_ι_assoc, dgPointsOverMap_fst]
  refine (cancel_mono (Prestack.dgPoints W).ι).1 ?_
  rw [Category.assoc, dgValue, Subcomplex.lift_ι, comp_lift, reassoc_of% h, hgv,
    Subcomplex.lift_ι_assoc, Category.assoc, dgPointsOverMap_snd]

end DGPoints

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
  (r : middleObjects (coCartesianSectionsProj (moduleFamilyProj k)
      (Prestack.dgPoints.algebra W ▷ NFin.{u + 1})) ⟶
    (coCartesianSections (moduleFamilyProj k) (Prestack.dgPoints.algebra W ▷ NFin.{u + 1}) :
      SSet.{u + 1}))
  (hp : IsCoCartesianFibration (moduleFamilyProj k))
  (hr : r ≫ coCartesianSectionsProj _ _ = pullback.fst _ _ ≫ leafNerve)
  (hrc : ∀ e, IsCoCartesianEdge (coCartesianSectionsProj _ _)
    ((pullback.snd middleNerve.{u + 1} _).app _ e) →
      IsCoCartesianEdge (coCartesianSectionsProj _ _) (r.app _ e))

/-- **Tuples of sheaves on `W` over chains with one class of labels** are taken to those over the
chains turned round. -/
theorem reverseSheaves_evaluatedFamily {d : SimplexCategoryᵒᵖ}
    (x x' : (chainObjects (pullback.fst _ (toAnimated k) ≫ spectralSpace.toOperation X W)
      (dgPart (spectralSpace.toAlgebras X W) (oneClassPoints X W)) _).obj d)
    (h : ((chainObjects.toChain _).app d x').1 =
      (nerveMap reverseOrders).app d ((chainObjects.toChain _).app d x).1)
    (h' : (chainObjects.toObject _).app d x' = (chainObjects.toObject _).app d x) :
    (reverseSheaves (reverseSpectral_toOperation X W) (reverseSpectral_toAlgebras X W)).app d
      ((evaluatedFamily (dgValue _ (oneClassValue_proj X W)) r hp (dgValue_algebra _ _) hr
        hrc).app d x) =
      (evaluatedFamily (dgValue _ (oneClassValue_proj X W)) r hp (dgValue_algebra _ _) hr
        hrc).app d x' :=
  reverseFamily_evaluatedFamily _ _ (lift_dgValue _ _ _ (reverseSpectral_oneClassValue X W)) r hp _
    _ hr hrc x x' h h'

end SatakeTheory

end
