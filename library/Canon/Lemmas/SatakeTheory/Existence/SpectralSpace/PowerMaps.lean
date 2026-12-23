import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantPower

/-!
# Maps to powers with a variable exponent

A map to the power of `W` by `N` over `S` is a map to `S` with values in `W` at the simplices of `N`
over those of its source.  It extends along a map when the values do.

## Main definitions and results

* `SatakeTheory.variablePower.evalMap`: the values of a map to the power.
* `SatakeTheory.variablePower.eq_lift_iff`: a map is given by its values.
* `SatakeTheory.variablePower.exists_extension`: extension of maps.
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat

noncomputable section

namespace SatakeTheory.variablePower

variable {N S A W T P : SSet.{u}} {p : N ⟶ S} {a : S ⟶ A} {q : W ⟶ A}

/-- Maps to the power with the same bases and values are equal. -/
theorem hom_ext {f f' : T ⟶ variablePower p a q} (hb : f ≫ hom p a q = f' ≫ hom p a q)
    (hv : ∀ {n : SimplexCategoryᵒᵖ} (x : T.obj n) (z : N.obj n)
      (h : p.app n z = (hom p a q).app n (f.app n x))
      (h' : p.app n z = (hom p a q).app n (f'.app n x)),
      value (f.app n x) z h = value (f'.app n x) z h') : f = f' := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine ext_of (ConcreteCategory.congr_hom (NatTrans.congr_app hb n) x) fun {m} θ z h h' => ?_
  have e := (NatTrans.naturality_apply f θ x).symm
  have e' := (NatTrans.naturality_apply f' θ x).symm
  have h₁ := h.trans (congrArg ((hom p a q).app m) e)
  have h₂ := h'.trans (congrArg ((hom p a q).app m) e')
  exact (value_congr e z h h₁).trans ((hv _ z h₁ h₂).trans (value_congr e' z h' h₂).symm)

/-- The values of a map to the power. -/
abbrev evalMap (f : T ⟶ variablePower p a q) {t : T ⟶ S} (hf : f ≫ hom p a q = t) :
    pullback t p ⟶ W :=
  pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
    (by rw [Category.assoc, hf, pullback.condition]) ≫ ev p a q

/-- The values lie over `A`. -/
theorem evalMap_comp (f : T ⟶ variablePower p a q) {t : T ⟶ S} (hf : f ≫ hom p a q = t) :
    evalMap f hf ≫ q = pullback.fst _ _ ≫ t ≫ a := by
  rw [evalMap, Category.assoc, ev_comp, pullback.lift_fst_assoc, Category.assoc, reassoc_of% hf]

/-- The value at a simplex. -/
theorem evalMap_pullbackPoint (f : T ⟶ variablePower p a q) {t : T ⟶ S} (hf : f ≫ hom p a q = t)
    {n : SimplexCategoryᵒᵖ} (x : T.obj n) (z : N.obj n) (h : p.app n z = t.app n x)
    (h' : p.app n z = (hom p a q).app n (f.app n x)) :
    (evalMap f hf).app n (pullbackPoint t p x z h) = value (f.app n x) z h' := by
  let l : pullback t p ⟶ pullback (hom p a q) p := pullback.lift (pullback.fst t p ≫ f)
    (pullback.snd t p) (by rw [Category.assoc, hf, pullback.condition])
  have h₁ : l ≫ pullback.fst _ _ = pullback.fst t p ≫ f := pullback.lift_fst _ _ _
  have h₂ : l ≫ pullback.snd _ _ = pullback.snd t p := pullback.lift_snd _ _ _
  have e : l.app n (pullbackPoint t p x z h) = pullbackPoint (hom p a q) p (f.app n x) z h' := by
    refine pullbackPoint_ext _ _ ?_ ?_
    · rw [fst_pullbackPoint]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) _).trans
        (congrArg (f.app n) (fst_pullbackPoint _ _ _ _ _))
    · rw [snd_pullbackPoint]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) _).trans
        (snd_pullbackPoint _ _ _ _ _)
  refine (congrArg ((ev p a q).app n) e).trans ?_
  exact PowerSimplex.value_congr (p := p) (a := a) (q := q) (fst_pullbackPoint _ _ _ _ _) rfl
    (snd_pullbackPoint _ _ _ _ _) _ _

/-- A map to the power is given by its values. -/
theorem eq_lift_iff {t : T ⟶ S} {f : T ⟶ variablePower p a q} (hf : f ≫ hom p a q = t)
    {g : pullback t p ⟶ W} (hg : g ≫ q = pullback.fst _ _ ≫ t ≫ a) :
    f = lift t g hg ↔ evalMap f hf = g := by
  constructor
  · rintro rfl
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun w => ?_)
    obtain ⟨x, z, h, rfl⟩ : ∃ (x : T.obj n) (z : N.obj n) (h : p.app n z = t.app n x),
        pullbackPoint t p x z h = w :=
      ⟨_, _, app_snd_pullback _ _ w, pullbackPoint_ext _ _ (fst_pullbackPoint _ _ _ _ _)
        (snd_pullbackPoint _ _ _ _ _)⟩
    exact (evalMap_pullbackPoint _ hf x z h h).trans (value_lift t g hg x z h)
  · rintro rfl
    refine hom_ext (hf.trans (lift_hom t _ _).symm) fun x z h h' => ?_
    exact (evalMap_pullbackPoint f hf x z h' h).symm.trans (value_lift t _ _ x z h').symm

/-- Maps to the power with the same values are equal. -/
theorem ext_of_evalMap {t : T ⟶ S} {f f' : T ⟶ variablePower p a q}
    (hf : f ≫ hom p a q = t) (hf' : f' ≫ hom p a q = t) (h : evalMap f hf = evalMap f' hf') :
    f = f' :=
  ((eq_lift_iff hf (evalMap_comp f' hf')).2 h).trans
    ((eq_lift_iff hf' (evalMap_comp f' hf')).2 rfl).symm

/-- The map of fibre products of a map to their first factor. -/
def pullbackMap (i : P ⟶ T) (t : T ⟶ S) (p : N ⟶ S) : pullback (i ≫ t) p ⟶ pullback t p :=
  pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

@[reassoc]
theorem pullbackMap_fst (i : P ⟶ T) (t : T ⟶ S) (p : N ⟶ S) :
    pullbackMap i t p ≫ pullback.fst _ _ = pullback.fst _ _ ≫ i :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem pullbackMap_snd (i : P ⟶ T) (t : T ⟶ S) (p : N ⟶ S) :
    pullbackMap i t p ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

instance (i : P ⟶ T) [Mono i] (t : T ⟶ S) (p : N ⟶ S) : Mono (pullbackMap i t p) :=
  ⟨fun l l' h => pullback.hom_ext ((cancel_mono i).1 (by
    simpa only [Category.assoc, pullbackMap_fst] using h =≫ pullback.fst t p)) (by
      simpa only [Category.assoc, pullbackMap_snd] using h =≫ pullback.snd t p)⟩

/-- The values of a restricted map. -/
theorem evalMap_restrict (i : P ⟶ T) (f : T ⟶ variablePower p a q) {t : T ⟶ S}
    (hf : f ≫ hom p a q = t) (hf' : (i ≫ f) ≫ hom p a q = i ≫ t) :
    evalMap (i ≫ f) hf' = pullbackMap i t p ≫ evalMap f hf := by
  refine Eq.trans (congrArg (· ≫ ev p a q) (pullback.hom_ext ?_ ?_)) (Category.assoc _ _ _)
  · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (pullbackMap i t p ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullbackMap_fst_assoc _ _ _ _))).symm
  · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (pullbackMap i t p ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullbackMap_snd _ _ _))).symm

/-- Maps to the power extend when their values do. -/
theorem exists_extension {i : P ⟶ T} {t : T ⟶ S}
    (h : ∀ g : pullback (i ≫ t) p ⟶ W, g ≫ q = pullback.fst _ _ ≫ (i ≫ t) ≫ a →
      ∃ g' : pullback t p ⟶ W, pullbackMap i t p ≫ g' = g ∧ g' ≫ q = pullback.fst _ _ ≫ t ≫ a)
    {w : P ⟶ variablePower p a q} (hw : w ≫ hom p a q = i ≫ t) :
    ∃ v : T ⟶ variablePower p a q, i ≫ v = w ∧ v ≫ hom p a q = t := by
  obtain ⟨g, hg, hgq⟩ := h (evalMap w hw) (evalMap_comp w hw)
  refine ⟨lift t g hgq, ?_, lift_hom _ _ _⟩
  have h' : (i ≫ lift t g hgq) ≫ hom p a q = i ≫ t := by rw [Category.assoc, lift_hom]
  rw [(eq_lift_iff hw (evalMap_comp w hw)).2 rfl, eq_lift_iff h',
    evalMap_restrict i _ (lift_hom t g hgq), (eq_lift_iff (lift_hom t g hgq) hgq).1 rfl, hg]

end SatakeTheory.variablePower
