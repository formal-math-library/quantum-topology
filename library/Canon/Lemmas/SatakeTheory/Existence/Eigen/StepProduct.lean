import Canon.Lemmas.SatakeTheory.Existence.Eigen.DiagonalSystem
import Canon.Lemmas.SatakeTheory.Existence.Eigen.Generators
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Convolution as an associative product

Let a category lie over the operators of the factorisation operad and have tuples over steps.  The
universal images of pairs under the convolution of both steps are an associative product on the
objects over one step.  Maps out of it are known from maps of pairs.

See more: Lurie, *Higher algebra*, Section 4.1.3.

## Main definitions and results

* `SatakeTheory.StepPair M x y z`: a pair of objects over one step with a product.
* `SatakeTheory.StepPair.Induces`, `SatakeTheory.StepPair.Associates`: maps of pairs, and comparisons of
  the two products of a triple.
* `SatakeTheory.StepProduct M`: convolution as an associative product.
* `SatakeTheory.HasStepTuples.nonempty_stepProduct`: it exists.
-/

universe w v u

open CategoryTheory Functor MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

noncomputable section

namespace SatakeTheory

variable {ℳ : Type u} [Category.{v} ℳ] (M : ℳ ⥤ FactorisationOperad.{w})

/-- A pair of objects over one step with an arrow over the convolution of both steps. -/
structure StepPair (x y z : ℳ) where
  /-- The pair. -/
  pair : ℳ
  /-- The first member. -/
  fst : pair ⟶ x
  /-- The last member. -/
  snd : pair ⟶ y
  /-- The product. -/
  mul : pair ⟶ z
  isStronglyCocartesian_fst : M.IsStronglyCocartesian (firstSteps 1) fst
  isStronglyCocartesian_snd : M.IsStronglyCocartesian (lastSteps 1) snd
  isHomLift_mul : M.IsHomLift (convolveSteps 1) mul

namespace StepPair

attribute [local instance] isStronglyCocartesian_fst isStronglyCocartesian_snd isHomLift_mul

variable {M} {x y z x' y' z' x'' y'' z'' : ℳ} (p : StepPair M x y z) (p' : StepPair M x' y' z')
  (p'' : StepPair M x'' y'' z'')

/-- Its product is the universal image of the pair. -/
class IsUniversal : Prop where
  isStronglyCocartesian_mul : M.IsStronglyCocartesian (convolveSteps 1) p.mul

attribute [local instance] IsUniversal.isStronglyCocartesian_mul

/-- A map of pairs with given members induces a given map. -/
def Induces (f : x ⟶ x') (g : y ⟶ y') (d : z ⟶ z') : Prop :=
  ∃ h : p.pair ⟶ p'.pair, M.IsHomLift (𝟙 (steps 2)) h ∧ h ≫ p'.fst = p.fst ≫ f ∧
    h ≫ p'.snd = p.snd ≫ g ∧ h ≫ p'.mul = p.mul ≫ d

variable {p p' p''}

theorem Induces.refl : p.Induces p (𝟙 x) (𝟙 y) (𝟙 z) :=
  ⟨𝟙 _, IsHomLift.id (IsHomLift.domain_eq M (firstSteps 1) p.fst), by simp, by simp, by simp⟩

theorem Induces.trans {f : x ⟶ x'} {g : y ⟶ y'} {d : z ⟶ z'} {f' : x' ⟶ x''} {g' : y' ⟶ y''}
    {d' : z' ⟶ z''} (h : p.Induces p' f g d) (h' : p'.Induces p'' f' g' d') :
    p.Induces p'' (f ≫ f') (g ≫ g') (d ≫ d') := by
  obtain ⟨h, hh, h₁, h₂, h₃⟩ := h
  obtain ⟨h', hh', h₁', h₂', h₃'⟩ := h'
  exact ⟨h ≫ h', isHomLift_comp hh hh' (Category.id_comp _).symm, by
    rw [Category.assoc, h₁', reassoc_of% h₁], by rw [Category.assoc, h₂', reassoc_of% h₂],
    by rw [Category.assoc, h₃', reassoc_of% h₃]⟩

theorem Induces.trans_id {f : x ⟶ x'} {g : y ⟶ y'} {d : z ⟶ z'} {d' : z' ⟶ z''}
    {p'' : StepPair M x' y' z''} (h : p.Induces p' f g d) (h' : p'.Induces p'' (𝟙 x') (𝟙 y') d') :
    p.Induces p'' f g (d ≫ d') := by
  simpa only [Category.comp_id] using h.trans h'

theorem Induces.id_trans {d : z ⟶ z'} {p' : StepPair M x y z'} {f : x ⟶ x''} {g : y ⟶ y''}
    {d' : z' ⟶ z''} (h : p.Induces p' (𝟙 x) (𝟙 y) d) (h' : p'.Induces p'' f g d') :
    p.Induces p'' f g (d ≫ d') := by
  simpa only [Category.id_comp] using h.trans h'

/-- The members of a map of pairs determine the map of their universal images. -/
theorem Induces.eq (hM : HasStepTuples M) [p.IsUniversal] {f : x ⟶ x'} {g : y ⟶ y'} {d d' : z ⟶ z'}
    (hd : M.IsHomLift (𝟙 (steps 1)) d) (hd' : M.IsHomLift (𝟙 (steps 1)) d')
    (h : p.Induces p' f g d) (h' : p.Induces p' f g d') : d = d' := by
  obtain ⟨h, hh, h₁, h₂, h₃⟩ := h
  obtain ⟨h', hh', h₁', h₂', h₃'⟩ := h'
  obtain rfl : h = h' := hM.pair_ext p'.fst p'.snd (𝟙 (steps 2)) (h₁.trans h₁'.symm)
    (h₂.trans h₂'.symm)
  exact eq_of_fac (f := convolveSteps 1) inferInstance hd hd' (h₃.symm.trans h₃')

variable (p p') in
/-- **Maps of members** induce a map of universal images. -/
theorem exists_induces (hM : HasStepTuples M) [p.IsUniversal] (f : x ⟶ x') (g : y ⟶ y')
    [M.IsHomLift (𝟙 (steps 1)) f] [M.IsHomLift (𝟙 (steps 1)) g] :
    ∃ d : z ⟶ z', M.IsHomLift (𝟙 (steps 1)) d ∧ p.Induces p' f g d := by
  obtain ⟨h, ⟨hh, h₁, h₂⟩, -⟩ := hM.existsUnique_pair p'.fst p'.snd (𝟙 (steps 2)) (p.fst ≫ f)
    (p.snd ≫ g)
  obtain ⟨d, hd, h₃⟩ := exists_fac (f := convolveSteps 1) (φ := p.mul) (g := 𝟙 (steps 1))
    inferInstance (isHomLift_comp hh p'.isHomLift_mul (Category.id_comp _).symm)
      (Category.comp_id _).symm
  exact ⟨d, hd, h, hh, h₁, h₂, h₃.symm⟩

section Triple

variable {u v s s' : ℳ} (p : StepPair M x y u) (q : StepPair M u z s) (p' : StepPair M y z v)
  (q' : StepPair M x v s')

/-- A map from the product of the product of two objects and a third one to that of the first one
and the product of the others compares the two products of every triple. -/
def Associates (e : s ⟶ s') : Prop :=
  ∀ ⦃T : ℳ⦄ (a : T ⟶ p.pair) (b : T ⟶ p'.pair) (l : T ⟶ q.pair) (r : T ⟶ q'.pair),
    M.IsHomLift (firstSteps 2) a → M.IsHomLift (lastSteps 2) b →
    M.IsHomLift (stepsMap joinFirst surjective_joinFirst) l →
    M.IsHomLift (stepsMap joinLast surjective_joinLast) r → a ≫ p.snd = b ≫ p'.fst →
    l ≫ q.fst = a ≫ p.mul → l ≫ q.snd = b ≫ p'.snd → r ≫ q'.fst = a ≫ p.fst →
    r ≫ q'.snd = b ≫ p'.mul → l ≫ q.mul ≫ e = r ≫ q'.mul

variable (hM : HasStepTuples M) [p.IsUniversal] [q.IsUniversal] [p'.IsUniversal]

include hM

/-- **The two products of three objects are isomorphic.** -/
theorem exists_associates [q'.IsUniversal] :
    ∃ e : s ⟶ s', IsIso e ∧ M.IsHomLift (𝟙 (steps 1)) e ∧ p.Associates q p' q' e := by
  obtain ⟨T, a, b, l, r, ha, hb, hl, hr, hab, ⟨l₁, l₂⟩, r₁, r₂⟩ := hM.exists_bracketings p.fst p.snd
    p'.fst p'.snd p.mul p'.mul q.fst q.snd q'.fst q'.snd
  have hlq : M.IsStronglyCocartesian (stepsMap joinFirst surjective_joinFirst ≫ convolveSteps 1)
    (l ≫ q.mul) := inferInstance
  have hrq : M.IsStronglyCocartesian (stepsMap joinFirst surjective_joinFirst ≫ convolveSteps 1)
    (r ≫ q'.mul) := joinFirst_convolveSteps ▸ inferInstance
  obtain ⟨e, he, hlr⟩ := exists_fac (g := 𝟙 (steps 1)) hlq hrq.toIsHomLift (Category.comp_id _).symm
  refine ⟨e, ?_, he, fun T' a' b' l' r' ha' hb' hl' hr' hab' l₁' l₂' r₁' r₂' => ?_⟩
  · have := isStronglyCocartesian_of_fac hlq he (hlr.symm ▸ hrq) (Category.comp_id _).symm
    exact IsStronglyCocartesian.isIso_of_base_isIso M (𝟙 (steps 1)) e
  · obtain ⟨t, ht, rfl, rfl⟩ := hM.exists_tripleMap p.fst p.snd p'.fst p'.snd a b hab a' b' hab'
    have htl : M.IsHomLift (stepsMap joinFirst surjective_joinFirst) (t ≫ l) :=
      isHomLift_comp ht hl.toIsHomLift (Category.id_comp _).symm
    have htr : M.IsHomLift (stepsMap joinLast surjective_joinLast) (t ≫ r) :=
      isHomLift_comp ht hr.toIsHomLift (Category.id_comp _).symm
    obtain rfl : l' = t ≫ l := hM.pair_ext q.fst q.snd (stepsMap joinFirst surjective_joinFirst)
      (by rw [l₁', Category.assoc, Category.assoc, l₁])
      (by rw [l₂', Category.assoc, Category.assoc, l₂])
    obtain rfl : r' = t ≫ r := hM.pair_ext q'.fst q'.snd (stepsMap joinLast surjective_joinLast)
      (by rw [r₁', Category.assoc, Category.assoc, r₁])
      (by rw [r₂', Category.assoc, Category.assoc, r₂])
    rw [Category.assoc, Category.assoc, ← hlr, Category.assoc]

variable {p q p' q'} {x₁ y₁ z₁ u₁ v₁ s₁ s₁' : ℳ} {p₁ : StepPair M x₁ y₁ u₁}
  {q₁ : StepPair M u₁ z₁ s₁} {p₁' : StepPair M y₁ z₁ v₁} {q₁' : StepPair M x₁ v₁ s₁'}

/-- **The comparison of the two products is natural.** -/
theorem Associates.natural {e : s ⟶ s'} {e₁ : s₁ ⟶ s₁'} (he : p.Associates q p' q' e)
    (he₁ : p₁.Associates q₁ p₁' q₁' e₁) {f : x ⟶ x₁} {g : y ⟶ y₁} {h : z ⟶ z₁} {d : u ⟶ u₁}
    {d' : v ⟶ v₁} {k : s ⟶ s₁} {k' : s' ⟶ s₁'} (hd : p.Induces p₁ f g d) (hk : q.Induces q₁ d h k)
    (hd' : p'.Induces p₁' g h d') (hk' : q'.Induces q₁' f d' k')
    (hke : M.IsHomLift (𝟙 (steps 1)) (k ≫ e₁)) (hek : M.IsHomLift (𝟙 (steps 1)) (e ≫ k')) :
    k ≫ e₁ = e ≫ k' := by
  obtain ⟨T, a, b, l, r, ha, hb, hl, hr, hab, ⟨l₁, l₂⟩, r₁, r₂⟩ := hM.exists_bracketings p.fst p.snd
    p'.fst p'.snd p.mul p'.mul q.fst q.snd q'.fst q'.snd
  obtain ⟨i, hi, i₁, i₂, i₃⟩ := hd
  obtain ⟨j, hj, j₁, j₂, j₃⟩ := hk
  obtain ⟨i', hi', i₁', i₂', i₃'⟩ := hd'
  obtain ⟨j', hj', j₁', j₂', j₃'⟩ := hk'
  have key := he₁ (a ≫ i) (b ≫ i') (l ≫ j) (r ≫ j')
    (isHomLift_comp ha.toIsHomLift hi (Category.comp_id _).symm)
    (isHomLift_comp hb.toIsHomLift hi' (Category.comp_id _).symm)
    (isHomLift_comp hl.toIsHomLift hj (Category.comp_id _).symm)
    (isHomLift_comp hr.toIsHomLift hj' (Category.comp_id _).symm)
    (by rw [Category.assoc, i₂, reassoc_of% hab, Category.assoc, i₁'])
    (by rw [Category.assoc, j₁, reassoc_of% l₁, Category.assoc, i₃])
    (by rw [Category.assoc, j₂, reassoc_of% l₂, Category.assoc, i₂'])
    (by rw [Category.assoc, j₁', reassoc_of% r₁, Category.assoc, i₁])
    (by rw [Category.assoc, j₂', reassoc_of% r₂, Category.assoc, i₃'])
  refine eq_of_fac (f := stepsMap joinFirst surjective_joinFirst ≫ convolveSteps 1)
    (φ := l ≫ q.mul) inferInstance hke hek ?_
  have h₀ := he a b l r ha.toIsHomLift hb.toIsHomLift hl.toIsHomLift hr.toIsHomLift hab l₁ l₂ r₁ r₂
  rw [Category.assoc, Category.assoc, reassoc_of% h₀, ← reassoc_of% j₃]
  simpa [j₃'] using key

end Triple

end StepPair

open StepPair

/-- An associative product on the objects over one step that is convolution. -/
structure StepProduct extends AssocProduct (M.Fiber (steps 1)) where
  /-- The pairs. -/
  pair (x y : M.Fiber (steps 1)) : StepPair M x.1 y.1 (obj x y).1
  isUniversal_pair (x y : M.Fiber (steps 1)) : (pair x y).IsUniversal
  induces {x x' y y' : M.Fiber (steps 1)} (f : x ⟶ x') (g : y ⟶ y') :
    (pair x y).Induces (pair x' y') f.1 g.1 (map f g).1
  associates (x y z : M.Fiber (steps 1)) :
    (pair x y).Associates (pair (obj x y) z) (pair y z) (pair x (obj y z)) (assoc x y z).hom.1

attribute [local instance] StepProduct.isUniversal_pair

variable {M}

/-- **Convolution is an associative product** on the objects over one step. -/
theorem HasStepTuples.nonempty_stepProduct (hM : HasStepTuples M) : Nonempty (StepProduct M) := by
  have key : ∀ x y : M.Fiber (steps 1), ∃ (z : M.Fiber (steps 1)) (p : StepPair M x.1 y.1 z.1),
      p.IsUniversal := fun x y => by
    obtain ⟨Z, a, b, ha, hb⟩ := hM.exists_pair x.2 y.2
    obtain ⟨z, m, hm⟩ := hM.exists_lift (convolveSteps 1) (IsHomLift.domain_eq M (firstSteps 1) a)
    exact ⟨⟨z, IsHomLift.codomain_eq M (convolveSteps 1) m⟩, ⟨Z, a, b, m, ha, hb, hm.toIsHomLift⟩,
      ⟨hm⟩⟩
  choose o P hP using key
  choose m hm hmP using fun {x x' y y' : M.Fiber (steps 1)} (f : x ⟶ x') (g : y ⟶ y') =>
    have := f.2
    have := g.2
    (P x y).exists_induces (P x' y') hM f.1 g.1
  choose e he hel hea using fun x y z =>
    (P x y).exists_associates (P (o x y) z) (P y z) (P x (o y z)) hM
  have hid : ∀ {a b c : ℳ} (u : a ⟶ b) (v : b ⟶ c), M.IsHomLift (𝟙 (steps 1)) u →
      M.IsHomLift (𝟙 (steps 1)) v → M.IsHomLift (𝟙 (steps 1)) (u ≫ v) := fun u v hu hv =>
    isHomLift_comp hu hv (Category.id_comp _).symm
  exact ⟨{
    obj := o
    map := fun f g => ⟨m f g, hm f g⟩
    map_id := fun x y => Subtype.ext
      (Induces.eq hM (hm _ _) (IsHomLift.id (o x y).2) (hmP _ _) .refl)
    map_comp := fun f f' g g' => Subtype.ext (Induces.eq hM (hid _ _ (hm _ _) (hm _ _))
      (hm _ _) ((hmP f g).trans (hmP f' g')) (hmP (f ≫ f') (g ≫ g')))
    assoc := fun x y z => ⟨⟨e x y z, hel x y z⟩, ⟨inv (e x y z),
      IsHomLift.lift_id_inv_isIso M (steps 1) (e x y z)⟩, Subtype.ext (IsIso.hom_inv_id _),
        Subtype.ext (IsIso.inv_hom_id _)⟩
    assoc_natural := fun {x x' y y' z z'} f g h => Subtype.ext (Associates.natural hM
      (hea x y z) (hea x' y' z') (hmP f g) (hmP (⟨m f g, hm f g⟩ : o x y ⟶ o x' y') h) (hmP g h)
        (hmP f (⟨m g h, hm g h⟩ : o y z ⟶ o y' z')) (hid _ _ (hm _ _) (hel _ _ _))
          (hid _ _ (hel _ _ _) (hm _ _)))
    pair := P
    isUniversal_pair := hP
    induces := fun f g => hmP f g
    associates := hea }⟩

namespace StepProduct

variable (t : StepProduct M) (hM : HasStepTuples M) {x y z : M.Fiber (steps 1)}

include hM

/-- Maps out of a convolution are known from a map of pairs. -/
theorem hom_eq {x' y' : ℳ} {p : StepPair M x' y' z.1} {f : x.1 ⟶ x'} {g : y.1 ⟶ y'}
    {d d' : t.obj x y ⟶ z} (h : (t.pair x y).Induces p f g d.1)
    (h' : (t.pair x y).Induces p f g d'.1) : d = d' :=
  Subtype.ext (h.eq hM d.2 d'.2 h')

/-- The map out of a convolution given by an arrow out of a pair. -/
theorem exists_desc (p : StepPair M x.1 y.1 z.1) :
    ∃ d : t.obj x y ⟶ z, (t.pair x y).Induces p (𝟙 x.1) (𝟙 y.1) d.1 := by
  have := IsHomLift.id x.2
  have := IsHomLift.id y.2
  obtain ⟨d, hd, h⟩ := (t.pair x y).exists_induces p hM (𝟙 x.1) (𝟙 y.1)
  exact ⟨⟨d, hd⟩, h⟩

/-- A universal arrow out of a pair gives an isomorphism. -/
theorem exists_descIso (p : StepPair M x.1 y.1 z.1) (hp : p.IsUniversal) :
    ∃ e : t.obj x y ≅ z, (t.pair x y).Induces p (𝟙 x.1) (𝟙 y.1) e.hom.1 := by
  obtain ⟨d, h⟩ := t.exists_desc hM p
  have := IsHomLift.id x.2
  have := IsHomLift.id y.2
  obtain ⟨d', hd', h'⟩ := p.exists_induces (t.pair x y) hM (𝟙 x.1) (𝟙 y.1)
  have hdd : M.IsHomLift (𝟙 (steps 1)) (d' ≫ d.1) :=
    isHomLift_comp hd' d.2 (Category.id_comp _).symm
  exact ⟨⟨d, ⟨d', hd'⟩, t.hom_eq hM (h.trans_id h') .refl,
    Subtype.ext ((h'.trans_id h).eq hM hdd (IsHomLift.id z.2) .refl)⟩, h⟩

/-- The associativity of convolution in terms of other pairs. -/
theorem map_comp_assoc {u v s s' : M.Fiber (steps 1)} {p : StepPair M x.1 y.1 u.1}
    {q : StepPair M u.1 z.1 s.1} {p' : StepPair M y.1 z.1 v.1} {q' : StepPair M x.1 v.1 s'.1}
    {e : s ⟶ s'} (he : p.Associates q p' q' e.1) {d : t.obj x y ⟶ u} {k : t.obj u z ⟶ s}
    {d' : t.obj y z ⟶ v} {k' : t.obj x v ⟶ s'} (hd : (t.pair x y).Induces p (𝟙 x.1) (𝟙 y.1) d.1)
    (hk : (t.pair u z).Induces q (𝟙 u.1) (𝟙 z.1) k.1)
    (hd' : (t.pair y z).Induces p' (𝟙 y.1) (𝟙 z.1) d'.1)
    (hk' : (t.pair x v).Induces q' (𝟙 x.1) (𝟙 v.1) k'.1) :
    t.map d (𝟙 z) ≫ k ≫ e = (t.assoc x y z).hom ≫ t.map (𝟙 x) d' ≫ k' :=
  (Category.assoc _ _ _).symm.trans (Subtype.ext (Associates.natural hM (t.associates x y z) he hd
    ((t.induces d (𝟙 z)).trans_id hk) hd' ((t.induces (𝟙 x) d').trans_id hk')
      ((t.map d (𝟙 z) ≫ k) ≫ e).2 ((t.assoc x y z).hom ≫ t.map (𝟙 x) d' ≫ k').2))

end StepProduct

end SatakeTheory
