import Canon.Lemmas.FoundationalLemmas.Cofinal.RightFibrationBaseChange
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.PowerMaps

/-!
# Powers with a variable exponent and maps of their targets

A map `W' ⟶ W` over `A` gives one of the powers by the same exponent.  It is a left fibration when
the map is one and the exponent is a discrete right fibration.

## Main definitions and results

* `SatakeTheory.variablePower.map`: the map of powers.
* `SatakeTheory.variablePower.leftFibrations_map`
* `SatakeTheory.variablePower.rlp_monomorphisms_hom`: powers of a trivial fibration.
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat

noncomputable section

namespace SatakeTheory.variablePower

variable {N S A W W' T : SSet.{u}} (p : N ⟶ S) (a : S ⟶ A) {q : W ⟶ A} {q' : W' ⟶ A} (r : W' ⟶ W)
  (hr : r ≫ q = q')

/-- The map of the powers by `N` that a map of their targets gives. -/
def map : variablePower p a q' ⟶ variablePower p a q where
  app n := ↾fun x : PowerSimplex p a q' n =>
    { base := x.base
      value := fun {m} θ z h => r.app m (x.value θ z h)
      app_value := fun {m} θ z h =>
        (ConcreteCategory.congr_hom (NatTrans.congr_app hr m) _).trans (x.app_value θ z h)
      map_value := fun θ φ z h h' => (NatTrans.naturality_apply r φ _).symm.trans
        (congrArg (r.app _) (x.map_value θ φ z h h')) : PowerSimplex p a q n }
  naturality _ _ _ := rfl

/-- It lies over the base. -/
@[reassoc]
theorem map_hom : map p a r hr ≫ hom p a q = hom p a q' :=
  rfl

variable {p a}

/-- Its values are the images of values. -/
theorem value_map_app {n : SimplexCategoryᵒᵖ} (x : (variablePower p a q').obj n) (z : N.obj n)
    (h : p.app n z = (hom p a q').app n x) :
    value ((map p a r hr).app n x) z h = r.app n (value x z h) :=
  rfl

/-- The values of a composite with it. -/
theorem evalMap_map (f : T ⟶ variablePower p a q') {t : T ⟶ S} (hf : f ≫ hom p a q' = t) :
    evalMap (f ≫ map p a r hr) ((Category.assoc _ _ _).trans hf) = evalMap f hf ≫ r := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun w => ?_)
  obtain ⟨x, z, h, rfl⟩ : ∃ (x : T.obj n) (z : N.obj n) (h : p.app n z = t.app n x),
      pullbackPoint t p x z h = w :=
    ⟨_, _, app_snd_pullback _ _ w, pullbackPoint_ext _ _ (fst_pullbackPoint _ _ _ _ _)
      (snd_pullbackPoint _ _ _ _ _)⟩
  have h' : p.app n z = (hom p a q').app n (f.app n x) :=
    h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hf n) x).symm
  exact (evalMap_pullbackPoint (f ≫ map p a r hr) _ x z h h').trans
    (congrArg (r.app n) (evalMap_pullbackPoint f hf x z h h').symm)

/-- The constant section with the image of a section as values. -/
theorem constant_map (v : A ⟶ W') (hv : v ≫ q' = 𝟙 A) :
    constant p a v hv ≫ map p a r hr =
      constant p a (v ≫ r) ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·) hr).trans hv)) :=
  rfl

/-- The values depend only on the map. -/
theorem evalMap_congr {f f' : T ⟶ variablePower p a q} (h : f = f') {t : T ⟶ S}
    (hf : f ≫ hom p a q = t) (hf' : f' ≫ hom p a q = t) : evalMap f hf = evalMap f' hf' := by
  subst h
  rfl

/-- **Maps of powers are left fibrations** when the map of targets is one and the exponent is a
discrete right fibration. -/
theorem leftFibrations_map (hp : IsDiscreteRightFibration p) (h : SSet.leftFibrations r) :
    SSet.leftFibrations (map p a r hr) := by
  intro P T i hi
  refine ⟨fun {f g} sq => ?_⟩
  let t : T ⟶ S := g ≫ hom p a q
  have hf : f ≫ hom p a q' = i ≫ t := sq.w =≫ hom p a q
  have w : evalMap f hf ≫ r = pullbackMap i t p ≫ evalMap g rfl := by
    rw [← evalMap_map r hr f hf, ← evalMap_restrict i g rfl (Category.assoc _ _ _)]
    exact evalMap_congr sq.w _ _
  have hj : SSet.leftAnodyne (pullbackMap i t p) :=
    FoundationalLemmas.Cofinal.leftAnodyne_of_isPullback
      (SSet.leftHornInclusions_le_leftAnodyne _ hi)
      (isDiscreteRightFibration_pullback_fst hp t).isRightFibration (a := pullback.fst _ _)
      (.of_right (by rw [pullbackMap_snd]; exact (IsPullback.of_hasPullback (i ≫ t) p).flip)
        (pullbackMap_fst i t p) (IsPullback.of_hasPullback t p).flip)
  obtain ⟨⟨l, h₁, h₂⟩⟩ := ((hj r h).sq_hasLift ⟨w⟩).exists_lift
  have hl : l ≫ q' = pullback.fst _ _ ≫ t ≫ a := by
    rw [← hr, ← Category.assoc, h₂, evalMap_comp]
  have hv : evalMap (lift t l hl) (lift_hom t l hl) = l := (eq_lift_iff (lift_hom t l hl) hl).1 rfl
  refine ⟨⟨⟨lift t l hl, ext_of_evalMap (t := i ≫ t) (Category.assoc _ _ _) hf ?_,
    ext_of_evalMap rfl rfl ?_⟩⟩⟩
  · exact (evalMap_restrict i _ (lift_hom t l hl) _).trans ((congrArg (_ ≫ ·) hv).trans h₁)
  · exact (evalMap_map r hr _ (lift_hom t l hl)).trans ((congrArg (· ≫ r) hv).trans h₂)

/-- Powers of a trivial fibration are trivial fibrations. -/
theorem rlp_monomorphisms_hom (h : (MorphismProperty.monomorphisms SSet.{u}).rlp q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (hom p a q) := by
  intro P T i hi
  have : Mono i := hi
  refine ⟨fun {f t} sq => ?_⟩
  obtain ⟨v, hv, hv'⟩ := exists_extension (i := i) (t := t) (fun g hg => by
    have sq' : CommSq g (pullbackMap i t p) q (pullback.fst _ _ ≫ t ≫ a) :=
      ⟨by rw [hg, pullbackMap_fst_assoc, Category.assoc]⟩
    obtain ⟨⟨l, h₁, h₂⟩⟩ := ((h _ (MorphismProperty.monomorphisms.infer_property
      (pullbackMap i t p))).sq_hasLift sq').exists_lift
    exact ⟨l, h₁, h₂⟩) sq.w
  exact ⟨⟨⟨v, hv, hv'⟩⟩⟩

end SatakeTheory.variablePower
