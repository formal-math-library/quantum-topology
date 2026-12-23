import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Windows.FourProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Windows.LevelProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabelTriples

/-!
# Monoidal functors over one label from products at all levels

Let a functor from a semisimple monoidal category to the objects over one label be fully faithful.
For triples of levels with large gaps let arrows from the pairs of its values to the values of
tensor products be universal images under convolution, natural and associative up to constants that
depend on levels alone.  Then the functor is monoidal over one label.  So one may compute the
convolution of each two values on a large enough level, and no comparison of levels is needed.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main definition and results

* `SatakeTheory.StepPair.comp`: a product followed by a map.
* `SatakeTheory.StepProduct.isStrictAt`: convolution that is associative up to an automorphism.
* `SatakeTheory.exists_oneLabelFunctor_of_levels`: the monoidal functor over one label.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory Functor MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}

namespace StepPair

attribute [local instance] isStronglyCocartesian_fst isStronglyCocartesian_snd isHomLift_mul
  IsUniversal.isStronglyCocartesian_mul

variable {x y z x' y' z' a a' : 𝒳}

/-- A product followed by a map. -/
def comp (p : StepPair P x y z) (e : z ⟶ a) (he : P.IsHomLift (𝟙 (steps 1)) e) :
    StepPair P x y a where
  pair := p.pair
  fst := p.fst
  snd := p.snd
  mul := p.mul ≫ e
  isStronglyCocartesian_fst := inferInstance
  isStronglyCocartesian_snd := inferInstance
  isHomLift_mul := isHomLift_comp inferInstance he (Category.comp_id _).symm

variable {p : StepPair P x y z} {p' : StepPair P x' y' z'} {e : z ⟶ a} {e' : z' ⟶ a'}
  (he : P.IsHomLift (𝟙 (steps 1)) e)

theorem isUniversal_comp [p.IsUniversal] [IsIso e] : (p.comp e he).IsUniversal :=
  ⟨isStronglyCocartesian_comp (f := convolveSteps 1) (φ := p.mul) inferInstance
    (IsStronglyCocartesian.of_isIso P (𝟙 (steps 1)) e) (Category.comp_id _).symm⟩

theorem Induces.comp {f : x ⟶ x'} {g : y ⟶ y'} {d : z ⟶ z'} {d' : a ⟶ a'} (h : p.Induces p' f g d)
    (he' : P.IsHomLift (𝟙 (steps 1)) e') (hd : d ≫ e' = e ≫ d') :
    (p.comp e he).Induces (p'.comp e' he') f g d' := by
  obtain ⟨i, hi, h₁, h₂, h₃⟩ := h
  exact ⟨i, hi, h₁, h₂, by simp [StepPair.comp, reassoc_of% h₃, hd]⟩

theorem induces_comp : p.Induces (p.comp e he) (𝟙 x) (𝟙 y) e :=
  ⟨𝟙 _, IsHomLift.id (IsHomLift.domain_eq P (firstSteps 1) p.fst), by simp [StepPair.comp],
    by simp [StepPair.comp], by simp [StepPair.comp]⟩

/-- A comparison of the two products of one universal triple compares those of all. -/
theorem associates_of_triple (hP : HasStepTuples P) {u v s s' T : 𝒳} {p : StepPair P x y u}
    {q : StepPair P u z s} {p' : StepPair P y z v} {q' : StepPair P x v s'} {a : T ⟶ p.pair}
    {b : T ⟶ p'.pair} {l : T ⟶ q.pair} {r : T ⟶ q'.pair}
    (ha : P.IsStronglyCocartesian (firstSteps 2) a) (hb : P.IsStronglyCocartesian (lastSteps 2) b)
    (hl : P.IsHomLift (stepsMap joinFirst surjective_joinFirst) l)
    (hr : P.IsHomLift (stepsMap joinLast surjective_joinLast) r) (hab : a ≫ p.snd = b ≫ p'.fst)
    (l₁ : l ≫ q.fst = a ≫ p.mul) (l₂ : l ≫ q.snd = b ≫ p'.snd) (r₁ : r ≫ q'.fst = a ≫ p.fst)
    (r₂ : r ≫ q'.snd = b ≫ p'.mul) {e : s ⟶ s'} (h : l ≫ q.mul ≫ e = r ≫ q'.mul) :
    p.Associates q p' q' e := by
  intro T' a' b' l' r' ha' hb' hl' hr' hab' l₁' l₂' r₁' r₂'
  obtain ⟨t, ht, rfl, rfl⟩ := hP.exists_tripleMap p.fst p.snd p'.fst p'.snd a b hab a' b' hab'
  have := isHomLift_comp ht hl (Category.id_comp _).symm
  have := isHomLift_comp ht hr (Category.id_comp _).symm
  obtain rfl : l' = t ≫ l := hP.pair_ext q.fst q.snd (stepsMap joinFirst surjective_joinFirst)
    (by simp only [l₁', Category.assoc, l₁]) (by simp only [l₂', Category.assoc, l₂])
  obtain rfl : r' = t ≫ r := hP.pair_ext q'.fst q'.snd (stepsMap joinLast surjective_joinLast)
    (by simp only [r₁', Category.assoc, r₁]) (by simp only [r₂', Category.assoc, r₂])
  rw [Category.assoc, h, Category.assoc]

end StepPair

open StepPair

attribute [local instance] isStronglyCocartesian_fst isStronglyCocartesian_snd isHomLift_mul
  IsUniversal.isStronglyCocartesian_mul StepProduct.isUniversal_pair

variable (hP : HasStepTuples P)

include hP

namespace StepProduct

variable (t : StepProduct P) {x y z u v s s' : P.Fiber (steps 1)}

/-- Products that satisfy the equation of associativity are associative. -/
theorem associates_comp {d : t.obj x y ⟶ u} {i : t.obj u z ⟶ s} {d' : t.obj y z ⟶ v}
    {i' : t.obj x v ⟶ s'} [IsIso d] [IsIso i] [IsIso d'] [IsIso i'] {e : s ⟶ s'}
    (h : t.map d (𝟙 z) ≫ i ≫ e = (t.assoc x y z).hom ≫ t.map (𝟙 x) d' ≫ i') :
    ((t.pair x y).comp d.1 d.2).Associates ((t.pair u z).comp i.1 i.2)
      ((t.pair y z).comp d'.1 d'.2) ((t.pair x v).comp i'.1 i'.2) e.1 := by
  have hi : ∀ {a b : P.Fiber (steps 1)} (f : a ⟶ b) [IsIso f], IsIso f.1 := fun f _ =>
    inferInstanceAs (IsIso (Fiber.fiberInclusion.map f))
  have := hi d
  have := hi i
  have := hi d'
  have := hi i'
  have := isUniversal_comp (p := t.pair x y) d.2
  have := isUniversal_comp (p := t.pair u z) i.2
  have := isUniversal_comp (p := t.pair y z) d'.2
  have := isUniversal_comp (p := t.pair x v) i'.2
  obtain ⟨e', -, he, h'⟩ := ((t.pair x y).comp d.1 d.2).exists_associates
    ((t.pair u z).comp i.1 i.2) ((t.pair y z).comp d'.1 d'.2) ((t.pair x v).comp i'.1 i'.2) hP
  have key := t.map_comp_assoc hP (e := ⟨e', he⟩) h' (induces_comp d.2) (induces_comp i.2)
    (induces_comp d'.2) (induces_comp i'.2)
  rw [← h, cancel_epi, cancel_epi] at key
  rwa [← key]

/-- **Convolution that is associative up to an automorphism** is associative. -/
theorem isStrictAt (x : P.Fiber (steps 1)) : t.IsStrictAt x := fun e r _ _ hl hr h => by
  have : IsIso e.1 := inferInstanceAs (IsIso (Fiber.fiberInclusion.map e))
  have : IsIso r.1 := inferInstanceAs (IsIso (Fiber.fiberInclusion.map r))
  have := isUniversal_comp (p := t.pair x x) e.2
  exact Subtype.ext (eq_id_of_associates hP r.2 (t.associates_comp hP h)
    ((t.induces r (𝟙 x)).comp e.2 e.2 (congrArg Subtype.val hl))
    ((t.induces (𝟙 x) r).comp e.2 e.2 (congrArg Subtype.val hr)))

end StepProduct

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Universal products of values that are natural and associative make a functor monoidal over one
label. -/
theorem exists_oneLabelFunctor {F : C ⥤ 𝒳}
    (hF : ∀ {V W : C} (f : V ⟶ W), P.IsHomLift (𝟙 (steps 1)) (F.map f))
    (q : ∀ V W : C, StepPair P (F.obj V) (F.obj W) (F.obj (V ⊗ W)))
    (hq : ∀ V W, (q V W).IsUniversal)
    (hnat : ∀ {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W'),
      (q V W).Induces (q V' W') (F.map f) (F.map g) (F.map (f ⊗ₘ g)))
    (hassoc : ∀ U V W, (q U V).Associates (q (U ⊗ V) W) (q V W) (q U (V ⊗ W))
      (F.map (α_ U V W).hom)) : ∃ S : OneLabelFunctor C P, S.toFunctor = F := by
  refine ⟨hP.oneLabelFunctor F hF (fun V W => (q V W).pair)
    (fun V W => (q V W).fst) (fun V W => (q V W).snd) (fun V W => (q V W).isStronglyCocartesian_fst)
    (fun V W => (q V W).isStronglyCocartesian_snd) (fun V W => (q V W).mul)
    (fun V W => (hq V W).isStronglyCocartesian_mul) hnat fun U V W => ?_, rfl⟩
  obtain ⟨T, a, b, l, r, ha, hb, hl, hr, hab, ⟨l₁, l₂⟩, r₁, r₂⟩ := hP.exists_bracketings (q U V).fst
    (q U V).snd (q V W).fst (q V W).snd (q U V).mul (q V W).mul (q (U ⊗ V) W).fst (q (U ⊗ V) W).snd
    (q U (V ⊗ W)).fst (q U (V ⊗ W)).snd
  exact ⟨T, a, b, l, r, ha, hb, hl.toIsHomLift, hr.toIsHomLift, hab, l₁, l₂, r₁, r₂,
    hassoc U V W a b l r ha.toIsHomLift hb.toIsHomLift hl.toIsHomLift hr.toIsHomLift hab l₁ l₂ r₁
      r₂⟩

variable {k : Type*} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [TensorCat.IsLocallyFinite k C] [TensorCat.IsSemisimple C] [Simple (𝟙_ C)]
  {F : C ⥤ 𝒳} (hF : ∀ {V W : C} (f : V ⟶ W), P.IsHomLift (𝟙 (steps 1)) (F.map f))
  (hF' : ∀ {V W : C} (g : F.obj V ⟶ F.obj W), P.IsHomLift (𝟙 (steps 1)) g → ∃! f, F.map f = g)

include hF hF'

/-- Universal products of values at all levels make a functor monoidal over one label. -/
theorem exists_oneLabelFunctor_of_stepPairs
    (μ : ℕ × ℕ × ℕ → ∀ V W : C, StepPair P (F.obj V) (F.obj W) (F.obj (V ⊗ W)))
    (hμ : ∀ V W, ∃ n, ∀ l ∈ wideTriples n, (μ l V W).IsUniversal)
    (hnat : ∀ V V' W W' : C, ∃ n, ∀ l ∈ wideTriples n, ∀ (f : V ⟶ V') (g : W ⟶ W'),
      (μ l V W).Induces (μ l V' W') (F.map f) (F.map g) (F.map (f ⊗ₘ g)))
    (r : ℕ → ℕ → ℕ → ℕ → k)
    (hassoc : ∀ U V W : C, ∃ n, ∀ a b c e : ℕ, a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e →
      (μ (b, c, e) U V).Associates (μ (a, b, e) (U ⊗ V) W) (μ (a, b, c) V W) (μ (a, c, e) U (V ⊗ W))
        (F.map (r a b c e • (α_ U V W).hom))) :
    ∃ S : OneLabelFunctor C P, S.toFunctor = F := by
  obtain ⟨t⟩ := hP.nonempty_stepProduct
  have hFo : ∀ V, P.obj (F.obj V) = steps 1 := fun V =>
    have := hF (𝟙 V)
    IsHomLift.domain_eq P (𝟙 (steps 1)) (F.map (𝟙 V))
  let F' : C ⥤ P.Fiber (steps 1) :=
    { obj := fun V => ⟨F.obj V, hFo V⟩
      map := fun f => ⟨F.map f, hF f⟩
      map_id := fun V => Subtype.ext (F.map_id V)
      map_comp := fun f g => Subtype.ext (F.map_comp f g) }
  have : F'.Full := ⟨fun g => ⟨_, Subtype.ext (hF' g.1 g.2).choose_spec.1⟩⟩
  have : F'.Faithful :=
    ⟨fun {V W f g} h => (hF' (F.map g) (hF g)).unique (congrArg Subtype.val h) rfl⟩
  choose φ hφ using fun l V W => t.exists_desc hP (x := F'.obj V) (y := F'.obj W)
    (z := F'.obj (V ⊗ W)) (μ l V W)
  have h₁ : ∀ V W, ∃ n, ∀ l ∈ wideTriples n, IsIso (φ l V W) := fun V W =>
    (hμ V W).imp fun n h l hl => by
      obtain ⟨e, he⟩ := t.exists_descIso hP (x := F'.obj V) (y := F'.obj W) (z := F'.obj (V ⊗ W))
        (μ l V W) (h l hl)
      have e' : φ l V W = e.hom := t.hom_eq hP (hφ l V W) he
      exact e' ▸ inferInstance
  have h₂ : ∀ V V' W W' : C, ∃ n, ∀ l ∈ wideTriples n, ∀ (f : V ⟶ V') (g : W ⟶ W'),
      t.map (F'.map f) (F'.map g) ≫ φ l V' W' = φ l V W ≫ F'.map (f ⊗ₘ g) := fun V V' W W' =>
    (hnat V V' W W').imp fun n h l hl f g => t.hom_eq hP (p := μ l V' W') (f := F.map f)
      (g := F.map g) ((t.induces (F'.map f) (F'.map g)).trans_id (hφ l V' W'))
      ((hφ l V W).id_trans (h l hl f g))
  have h₃ : ∀ U V W : C, ∃ n, ∀ a b c e : ℕ, a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e →
      t.map (φ (b, c, e) U V) (𝟙 _) ≫ φ (a, b, e) (U ⊗ V) W ≫ F'.map (r a b c e • (α_ U V W).hom) =
        (t.assoc _ _ _).hom ≫ t.map (𝟙 _) (φ (a, b, c) V W) ≫ φ (a, c, e) U (V ⊗ W) := fun U V W =>
    (hassoc U V W).imp fun n h a b c e hl =>
      t.map_comp_assoc hP (h a b c e hl) (hφ _ _ _) (hφ _ _ _) (hφ _ _ _) (hφ _ _ _)
  obtain ⟨m, hm, hm', hm''⟩ :=
    exists_product_of_levels t.toAssocProduct F' h₁ h₂ (t.isStrictAt hP _) h₃
  exact exists_oneLabelFunctor hP hF
    (fun V W => (t.pair (F'.obj V) (F'.obj W)).comp (m V W).1 (m V W).2)
    (fun V W =>
      have := hm V W
      have : IsIso (m V W).1 := inferInstanceAs (IsIso (Fiber.fiberInclusion.map (m V W)))
      isUniversal_comp (m V W).2)
    (fun f g => (t.induces (F'.map f) (F'.map g)).comp _ _ (congrArg Subtype.val (hm' f g)))
    fun U V W => t.associates_comp hP (hm'' U V W)

/-- **Products at all levels make a functor monoidal over one label** when they are natural and
associative up to constants that depend on levels alone. -/
theorem exists_oneLabelFunctor_of_levels {pair : C → C → 𝒳} {fst : ∀ V W, pair V W ⟶ F.obj V}
    {snd : ∀ V W, pair V W ⟶ F.obj W}
    (hfst : ∀ V W, P.IsStronglyCocartesian (firstSteps 1) (fst V W))
    (hsnd : ∀ V W, P.IsStronglyCocartesian (lastSteps 1) (snd V W))
    {μ : ℕ × ℕ × ℕ → ∀ V W : C, pair V W ⟶ F.obj (V ⊗ W)}
    (hμ : ∀ V W, ∃ n, ∀ l ∈ wideTriples n, P.IsStronglyCocartesian (convolveSteps 1) (μ l V W))
    (hnat : ∀ V V' W W' : C, ∃ n, ∀ l ∈ wideTriples n, ∀ (f : V ⟶ V') (g : W ⟶ W'),
      ∃ h : pair V W ⟶ pair V' W', P.IsHomLift (𝟙 (steps 2)) h ∧ h ≫ fst V' W' = fst V W ≫ F.map f ∧
        h ≫ snd V' W' = snd V W ≫ F.map g ∧ h ≫ μ l V' W' = μ l V W ≫ F.map (f ⊗ₘ g))
    {t : ℕ → ℕ → ℕ → ℕ → kˣ}
    (hassoc : ∀ U V W : C, ∃ n, ∀ a b c e : ℕ, a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e →
      ∃ (T : 𝒳) (x : T ⟶ pair U V) (y : T ⟶ pair V W) (l : T ⟶ pair (U ⊗ V) W)
        (r : T ⟶ pair U (V ⊗ W)), P.IsStronglyCocartesian (firstSteps 2) x ∧
        P.IsStronglyCocartesian (lastSteps 2) y ∧
        P.IsHomLift (stepsMap joinFirst surjective_joinFirst) l ∧
        P.IsHomLift (stepsMap joinLast surjective_joinLast) r ∧ x ≫ snd U V = y ≫ fst V W ∧
        l ≫ fst (U ⊗ V) W = x ≫ μ (b, c, e) U V ∧ l ≫ snd (U ⊗ V) W = y ≫ snd V W ∧
        r ≫ fst U (V ⊗ W) = x ≫ fst U V ∧ r ≫ snd U (V ⊗ W) = y ≫ μ (a, b, c) V W ∧
        l ≫ μ (a, b, e) (U ⊗ V) W ≫ F.map (α_ U V W).hom =
          r ≫ μ (a, c, e) U (V ⊗ W) ≫ F.map ((t a b c e : k) • 𝟙 _)) :
    ∃ S : OneLabelFunctor C P, S.toFunctor = F := by
  have hν : ∀ l V W, ∃ ν : pair V W ⟶ F.obj (V ⊗ W), P.IsHomLift (convolveSteps 1) ν ∧
      (P.IsHomLift (convolveSteps 1) (μ l V W) → ν = μ l V W) := fun l V W => by
    by_cases h : P.IsHomLift (convolveSteps 1) (μ l V W)
    · exact ⟨_, h, fun _ => rfl⟩
    · obtain ⟨n, hn⟩ := hμ V W
      exact ⟨_, (hn (0, n, n + n) (mem_wideTriples.2 (by omega))).toIsHomLift,
        fun h' => (h h').elim⟩
  choose ν hν hνμ using hν
  have hνμ : ∀ V W, ∃ n, ∀ l ∈ wideTriples n, ν l V W = μ l V W := fun V W =>
    (hμ V W).imp fun n h l hl => hνμ l V W (h l hl).toIsHomLift
  refine exists_oneLabelFunctor_of_stepPairs hP hF hF'
    (fun l V W => ⟨pair V W, fst V W, snd V W, ν l V W, hfst V W, hsnd V W, hν l V W⟩)
    (fun V W => ?_) (fun V V' W W' => ?_) (fun a b c e => ((t a b c e)⁻¹ : kˣ).1) fun U V W => ?_
  · obtain ⟨n, h⟩ := hμ V W
    obtain ⟨n', h'⟩ := hνμ V W
    refine ⟨max n n', fun l hl => ⟨?_⟩⟩
    have := h l (antitone_wideTriples (by omega) hl)
    rwa [← h' l (antitone_wideTriples (by omega) hl)] at this
  · obtain ⟨n, h⟩ := hnat V V' W W'
    obtain ⟨n₁, h₁⟩ := hνμ V W
    obtain ⟨n₂, h₂⟩ := hνμ V' W'
    refine ⟨max n (max n₁ n₂), fun l hl f g => ?_⟩
    have := h l (antitone_wideTriples (by omega) hl) f g
    rwa [← h₁ l (antitone_wideTriples (by omega) hl),
      ← h₂ l (antitone_wideTriples (by omega) hl)] at this
  · obtain ⟨n, h⟩ := hassoc U V W
    obtain ⟨n₁, h₁⟩ := hνμ U V
    obtain ⟨n₂, h₂⟩ := hνμ (U ⊗ V) W
    obtain ⟨n₃, h₃⟩ := hνμ V W
    obtain ⟨n₄, h₄⟩ := hνμ U (V ⊗ W)
    refine ⟨max n (max (max n₁ n₂) (max n₃ n₄)), fun a b c e hl => ?_⟩
    obtain ⟨T, x, y, l, r, hx, hy, hl', hr, hxy, l₁, l₂, r₁, r₂, key⟩ := h a b c e (by omega)
    rw [← h₁ _ (mem_wideTriples.2 (by omega))] at l₁
    rw [← h₃ _ (mem_wideTriples.2 (by omega))] at r₂
    rw [← h₂ _ (mem_wideTriples.2 (by omega)), ← h₄ _ (mem_wideTriples.2 (by omega))] at key
    refine associates_of_triple hP hx hy hl' hr hxy l₁ l₂ r₁ r₂ ?_
    have e' : (((t a b c e)⁻¹ : kˣ) : k) • (α_ U V W).hom =
        (α_ U V W).hom ≫ ((((t a b c e)⁻¹ : kˣ) : k) • 𝟙 _) := by simp
    rw [e', F.map_comp, reassoc_of% key, ← F.map_comp]
    simp [smul_smul]

end SatakeTheory
