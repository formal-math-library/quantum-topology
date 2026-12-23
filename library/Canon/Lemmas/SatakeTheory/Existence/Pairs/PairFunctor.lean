import Canon.Lemmas.CategoryTheory.FiberedCategory.PullbackFunctor
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.SatakeTheory.Existence.Exchange.CommonJoin

/-!
# Pairs of monoidal functors to the objects over one label

Let a category over the operators of the factorisation operad be the pullback of two others.  Two
monoidal functors to the objects over one label of the factors give one on the product of their
sources, whose values are the pairs of values.

## Main definitions and results

* `SatakeTheory.PairOver`: an object of a pullback of categories with given members.
* `SatakeTheory.OneLabelFunctor.prod`: the pair of two monoidal functors.
* `SatakeTheory.OneLabelFunctor.prodFst`, `SatakeTheory.OneLabelFunctor.prodSnd`: its members.
* `SatakeTheory.OneLabelFunctor.IsExchangedBy.prod`: its convolutions in both orders.
-/

universe w v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory Functor MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

section PairOver

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒜 : Type u₃}
  [Category.{v₃} 𝒜] {ℬ : Type u₄} [Category.{v₄} ℬ]

/-- An object of a category over `𝒮` with given members over an object of `𝒮` in two others. -/
structure PairOver (Φ : 𝒳 ⥤ 𝒜) (Ψ : 𝒳 ⥤ ℬ) (A : 𝒜 ⥤ 𝒮) (B : ℬ ⥤ 𝒮) (R : 𝒮) (a : 𝒜) (b : ℬ) where
  /-- The object. -/
  obj : 𝒳
  /-- Its first member. -/
  fst : Φ.obj obj ≅ a
  /-- Its second member. -/
  snd : Ψ.obj obj ≅ b
  isHomLift_fst : A.IsHomLift (𝟙 R) fst.hom
  isHomLift_snd : B.IsHomLift (𝟙 R) snd.hom

namespace PairOver

variable {Φ : 𝒳 ⥤ 𝒜} {Ψ : 𝒳 ⥤ ℬ} {A : 𝒜 ⥤ 𝒮} {B : ℬ ⥤ 𝒮} {R S T : 𝒮} {a a' a'' : 𝒜} {b b' b'' : ℬ}

attribute [local instance] isHomLift_fst isHomLift_snd

/-- The first member of an arrow. -/
def fstMap (x : PairOver Φ Ψ A B R a b) (y : PairOver Φ Ψ A B S a' b') (u : x.obj ⟶ y.obj) :
    a ⟶ a' :=
  x.fst.inv ≫ Φ.map u ≫ y.fst.hom

/-- The second member of an arrow. -/
def sndMap (x : PairOver Φ Ψ A B R a b) (y : PairOver Φ Ψ A B S a' b') (u : x.obj ⟶ y.obj) :
    b ⟶ b' :=
  x.snd.inv ≫ Ψ.map u ≫ y.snd.hom

variable (x : PairOver Φ Ψ A B R a b) (y : PairOver Φ Ψ A B S a' b')
  (z : PairOver Φ Ψ A B T a'' b'')

@[simp]
theorem fstMap_id : x.fstMap x (𝟙 _) = 𝟙 a := by
  simp [fstMap]

@[simp]
theorem sndMap_id : x.sndMap x (𝟙 _) = 𝟙 b := by
  simp [sndMap]

@[reassoc]
theorem fstMap_comp (u : x.obj ⟶ y.obj) (v : y.obj ⟶ z.obj) :
    x.fstMap z (u ≫ v) = x.fstMap y u ≫ y.fstMap z v := by
  simp [fstMap]

@[reassoc]
theorem sndMap_comp (u : x.obj ⟶ y.obj) (v : y.obj ⟶ z.obj) :
    x.sndMap z (u ≫ v) = x.sndMap y u ≫ y.sndMap z v := by
  simp [sndMap]

variable {x y} (h : IsPullbackFunctor Φ Ψ B A)
include h

/-- Arrows are equal when both members are. -/
theorem hom_ext {u u' : x.obj ⟶ y.obj} (h₁ : x.fstMap y u = x.fstMap y u')
    (h₂ : x.sndMap y u = x.sndMap y u') : u = u' := by
  have e₁ : Φ.map u = Φ.map u' := by simpa [fstMap] using h₁
  have e₂ : Ψ.map u = Ψ.map u' := by simpa [sndMap] using h₂
  exact h.hom_ext (Ψ.map u) inferInstance (e₂ ▸ inferInstance) e₁

/-- A pair of arrows over one arrow of the base comes from an arrow. -/
theorem exists_map (f : R ⟶ S) {u₁ : a ⟶ a'} {u₂ : b ⟶ b'} (h₁ : A.IsHomLift f u₁)
    (h₂ : B.IsHomLift f u₂) : ∃ u : x.obj ⟶ y.obj, (Ψ ⋙ B).IsHomLift f u ∧
      x.fstMap y u = u₁ ∧ x.sndMap y u = u₂ := by
  have k₁ : A.IsHomLift f (x.fst.hom ≫ u₁ ≫ y.fst.inv) := by
    simpa using (inferInstance : A.IsHomLift (𝟙 R ≫ f ≫ 𝟙 S) (x.fst.hom ≫ u₁ ≫ y.fst.inv))
  have k₂ : B.IsHomLift f (x.snd.hom ≫ u₂ ≫ y.snd.inv) := by
    simpa using (inferInstance : B.IsHomLift (𝟙 R ≫ f ≫ 𝟙 S) (x.snd.hom ≫ u₂ ≫ y.snd.inv))
  obtain ⟨u, ⟨hu, e₁⟩, -⟩ := h.existsUnique_hom (x.snd.hom ≫ u₂ ≫ y.snd.inv) rfl rfl
    (x.fst.hom ≫ u₁ ≫ y.fst.inv) (isHomLift_of_arrowMk_eq
      ((arrowMk_eq_of_isHomLift A f _).trans (arrowMk_eq_of_isHomLift B f _).symm))
  have e₂ := IsHomLift.eq_of_isHomLift Ψ (x.snd.hom ≫ u₂ ≫ y.snd.inv) u
  refine ⟨u, isHomLift_of_arrowMk_eq ?_, by simp [fstMap, e₁], by simp [sndMap, ← e₂]⟩
  rw [Functor.comp_map, ← e₂]
  exact arrowMk_eq_of_isHomLift B f _

/-- The first member of an arrow lies over the same arrow of the base. -/
theorem isHomLift_fstMap {f : R ⟶ S} {u : x.obj ⟶ y.obj} (hu : (Ψ ⋙ B).IsHomLift f u) :
    A.IsHomLift f (x.fstMap y u) := by
  have : A.IsHomLift f (Φ.map u) := by
    have := h.isHomLift_map (Ψ.map u) u inferInstance
    exact isHomLift_of_arrowMk_eq ((arrowMk_eq_of_isHomLift A (B.map (Ψ.map u)) (Φ.map u)).trans
      (arrowMk_eq_of_isHomLift (Ψ ⋙ B) f u))
  simpa [fstMap] using
    (inferInstance : A.IsHomLift (𝟙 R ≫ f ≫ 𝟙 S) (x.fst.inv ≫ Φ.map u ≫ y.fst.hom))

omit h in
/-- The second member of an arrow lies over the same arrow of the base. -/
theorem isHomLift_sndMap {f : R ⟶ S} {u : x.obj ⟶ y.obj} (hu : (Ψ ⋙ B).IsHomLift f u) :
    B.IsHomLift f (x.sndMap y u) := by
  have := isHomLift_map_of_comp Ψ B f u
  simpa [sndMap] using
    (inferInstance : B.IsHomLift (𝟙 R ≫ f ≫ 𝟙 S) (x.snd.inv ≫ Ψ.map u ≫ y.snd.hom))

/-- An object with its own members. -/
def self {c : 𝒳} {R : 𝒮} (hc : B.obj (Ψ.obj c) = R) :
    PairOver Φ Ψ A B R (Φ.obj c) (Ψ.obj c) where
  obj := c
  fst := Iso.refl _
  snd := Iso.refl _
  isHomLift_fst := by
    have := h.isHomLift_map (𝟙 (Ψ.obj c)) (𝟙 c) (IsHomLift.id rfl)
    exact IsHomLift.id ((IsHomLift.domain_eq A (B.map (𝟙 (Ψ.obj c))) (Φ.map (𝟙 c))).trans hc)
  isHomLift_snd := IsHomLift.id hc

/-- An arrow is universal when both members are. -/
theorem isStronglyCocartesian {f : R ⟶ S} {u : x.obj ⟶ y.obj}
    (h₁ : A.IsStronglyCocartesian f (x.fstMap y u))
    (h₂ : B.IsStronglyCocartesian f (x.sndMap y u)) : (Ψ ⋙ B).IsStronglyCocartesian f u := by
  have hu : (Ψ ⋙ B).IsHomLift f u := by
    obtain ⟨u', hu', e₁, e₂⟩ := exists_map (x := x) (y := y) h f h₁.toIsHomLift h₂.toIsHomLift
    exact hom_ext h e₁ e₂ ▸ hu'
  refine { toIsHomLift := hu, universal_property' := fun {c} g v hv => ?_ }
  let z := self h (c := c) rfl
  have k₁ := isHomLift_fstMap (x := x) (y := z) h hv
  have k₂ := isHomLift_sndMap (x := x) (y := z) hv
  obtain ⟨χ, hχ, e₁, e₂⟩ := exists_map (x := y) (y := z) h g
    (IsStronglyCocartesian.map_isHomLift A f (x.fstMap y u) rfl (x.fstMap z v))
    (IsStronglyCocartesian.map_isHomLift B f (x.sndMap y u) rfl (x.sndMap z v))
  refine ⟨χ, ⟨hχ, hom_ext (x := x) (y := z) h ?_ ?_⟩, fun χ' ⟨hχ', e⟩ =>
    hom_ext (x := y) (y := z) h ?_ ?_⟩
  · exact (fstMap_comp x y z u χ).trans
      ((congrArg (_ ≫ ·) e₁).trans (IsStronglyCocartesian.fac A f _ rfl _))
  · exact (sndMap_comp x y z u χ).trans
      ((congrArg (_ ≫ ·) e₂).trans (IsStronglyCocartesian.fac B f _ rfl _))
  · have := isHomLift_fstMap (x := y) (y := z) h hχ'
    rw [e₁]
    exact IsStronglyCocartesian.map_uniq A f _ rfl _ _ ((fstMap_comp x y z u χ').symm.trans
      (congrArg (x.fstMap z) e))
  · have := isHomLift_sndMap (x := y) (y := z) hχ'
    rw [e₂]
    exact IsStronglyCocartesian.map_uniq B f _ rfl _ _ ((sndMap_comp x y z u χ').symm.trans
      (congrArg (x.sndMap z) e))

/-- The arrow with given members. -/
def map (x : PairOver Φ Ψ A B R a b) (y : PairOver Φ Ψ A B S a' b') (f : R ⟶ S) {u₁ : a ⟶ a'}
    {u₂ : b ⟶ b'} (h₁ : A.IsHomLift f u₁) (h₂ : B.IsHomLift f u₂) : x.obj ⟶ y.obj :=
  (exists_map (x := x) (y := y) h f h₁ h₂).choose

section Map

variable (f : R ⟶ S) {u₁ : a ⟶ a'} {u₂ : b ⟶ b'} (h₁ : A.IsHomLift f u₁) (h₂ : B.IsHomLift f u₂)

theorem isHomLift_map : (Ψ ⋙ B).IsHomLift f (map h x y f h₁ h₂) :=
  (exists_map (x := x) (y := y) h f h₁ h₂).choose_spec.1

@[simp]
theorem fstMap_map : x.fstMap y (map h x y f h₁ h₂) = u₁ :=
  (exists_map (x := x) (y := y) h f h₁ h₂).choose_spec.2.1

@[simp]
theorem sndMap_map : x.sndMap y (map h x y f h₁ h₂) = u₂ :=
  (exists_map (x := x) (y := y) h f h₁ h₂).choose_spec.2.2

@[simp]
theorem fstMap_comp_map (v : z.obj ⟶ x.obj) :
    z.fstMap y (v ≫ map h x y f h₁ h₂) = z.fstMap x v ≫ u₁ := by
  rw [fstMap_comp z x y, fstMap_map]

@[simp]
theorem sndMap_comp_map (v : z.obj ⟶ x.obj) :
    z.sndMap y (v ≫ map h x y f h₁ h₂) = z.sndMap x v ≫ u₂ := by
  rw [sndMap_comp z x y, sndMap_map]

/-- Composites with arrows that have given members are equal when both members are. -/
theorem comp_map_eq_iff {R' : 𝒮} {c : 𝒜} {d : ℬ} {x' : PairOver Φ Ψ A B R' c d} {f' : R' ⟶ S}
    {u₁' : c ⟶ a'} {u₂' : d ⟶ b'} {h₁' : A.IsHomLift f' u₁'} {h₂' : B.IsHomLift f' u₂'}
    {v : z.obj ⟶ x.obj} {v' : z.obj ⟶ x'.obj} :
    v ≫ map h x y f h₁ h₂ = v' ≫ map h x' y f' h₁' h₂' ↔
      z.fstMap x v ≫ u₁ = z.fstMap x' v' ≫ u₁' ∧ z.sndMap x v ≫ u₂ = z.sndMap x' v' ≫ u₂' := by
  refine ⟨fun e => ⟨?_, ?_⟩, fun e => hom_ext h ?_ ?_⟩
  · simpa using congrArg (z.fstMap y) e
  · simpa using congrArg (z.sndMap y) e
  · simpa using e.1
  · simpa using e.2

end Map

/-- Two objects over one object of the base are the members of an object. -/
theorem nonempty {R : 𝒮} {a : 𝒜} {b : ℬ} (ha : A.obj a = R) (hb : B.obj b = R) :
    Nonempty (PairOver Φ Ψ A B R a b) := by
  obtain ⟨c, rfl, rfl⟩ := h.exists_obj b a (ha.trans hb.symm)
  exact ⟨self h hb⟩

end PairOver

end PairOver

namespace OneLabelFunctor

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒜 : Type u₃} [Category.{v₃} 𝒜] {ℬ : Type u₄}
  [Category.{v₄} ℬ] {Φ : 𝒳 ⥤ 𝒜} {Ψ : 𝒳 ⥤ ℬ} {A : 𝒜 ⥤ FactorisationOperad.{w}}
  {B : ℬ ⥤ FactorisationOperad.{w}} {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {C : Type u₅} [Category.{v₅} C] [MonoidalCategory C] {D : Type u₆} [Category.{v₆} D]
  [MonoidalCategory D] (h : IsPullbackFunctor Φ Ψ B A) (hP : Ψ ⋙ B = P) (F : OneLabelFunctor C A)
  (G : OneLabelFunctor D B)

attribute [local instance] isHomLift_map isStronglyCocartesian_fst isStronglyCocartesian_snd
  isStronglyCocartesian_mul

/-- The pair of two values. -/
def prodObj (V : C × D) :
    PairOver Φ Ψ A B (steps 1) (F.toFunctor.obj V.1) (G.toFunctor.obj V.2) :=
  (PairOver.nonempty h (IsHomLift.domain_eq A (𝟙 _) (F.toFunctor.map (𝟙 V.1)))
    (IsHomLift.domain_eq B (𝟙 _) (G.toFunctor.map (𝟙 V.2)))).some

/-- The pair of two pairs. -/
def prodPair (V W : C × D) : PairOver Φ Ψ A B (steps (1 + 1)) (F.pair V.1 W.1) (G.pair V.2 W.2) :=
  (PairOver.nonempty h (obj_pair V.1 W.1) (obj_pair V.2 W.2)).some

/-- The pair of two monoidal functors, as a functor. -/
abbrev prodFunctor : C × D ⥤ 𝒳 where
  obj V := (prodObj h F G V).obj
  map {V W} f := PairOver.map h (prodObj h F G V) (prodObj h F G W) (𝟙 _) (F.isHomLift_map f.1)
    (G.isHomLift_map f.2)
  map_id V := PairOver.hom_ext h (by simp) (by simp)
  map_comp f g := PairOver.hom_ext h (by simp) (by simp)

/-- **The pair of two monoidal functors** to the objects over one label. -/
def prod : OneLabelFunctor (C × D) P where
  toFunctor := prodFunctor h F G
  isHomLift_map f := hP ▸ PairOver.isHomLift_map h _ (F.isHomLift_map f.1) (G.isHomLift_map f.2)
  pair V W := (prodPair h F G V W).obj
  fst V W := PairOver.map h (prodPair h F G V W) (prodObj h F G V) (firstSteps 1)
    (u₁ := F.fst V.1 W.1) (u₂ := G.fst V.2 W.2) inferInstance inferInstance
  snd V W := PairOver.map h (prodPair h F G V W) (prodObj h F G W) (lastSteps 1)
    (u₁ := F.snd V.1 W.1) (u₂ := G.snd V.2 W.2) inferInstance inferInstance
  isStronglyCocartesian_fst V W := hP ▸ PairOver.isStronglyCocartesian h
    (by simpa using F.isStronglyCocartesian_fst V.1 W.1)
    (by simpa using G.isStronglyCocartesian_fst V.2 W.2)
  isStronglyCocartesian_snd V W := hP ▸ PairOver.isStronglyCocartesian h
    (by simpa using F.isStronglyCocartesian_snd V.1 W.1)
    (by simpa using G.isStronglyCocartesian_snd V.2 W.2)
  mul V W := PairOver.map h (prodPair h F G V W) (prodObj h F G (V ⊗ W)) (convolveSteps 1)
    (u₁ := F.mul V.1 W.1) (u₂ := G.mul V.2 W.2) inferInstance inferInstance
  isStronglyCocartesian_mul V W := hP ▸ PairOver.isStronglyCocartesian h
    (by simpa using F.isStronglyCocartesian_mul V.1 W.1)
    (by simpa using G.isStronglyCocartesian_mul V.2 W.2)
  mul_natural {V V' W W'} f g k hk h₁ h₂ := by
    subst hP
    have := PairOver.isHomLift_fstMap h (x := prodPair h F G V W) (y := prodPair h F G V' W') hk
    have := PairOver.isHomLift_sndMap (x := prodPair h F G V W) (y := prodPair h F G V' W') hk
    rw [PairOver.comp_map_eq_iff, PairOver.fstMap_map, PairOver.sndMap_map] at h₁ h₂ ⊢
    exact ⟨F.mul_natural f.1 g.1 _ h₁.1 h₂.1, G.mul_natural f.2 g.2 _ h₁.2 h₂.2⟩
  mul_assoc {U V W T} a b l r ha hb hl hr hab l₁ l₂ r₁ r₂ := by
    subst hP
    obtain ⟨_, _, t, rfl⟩ : ∃ x y, ∃ t : PairOver Φ Ψ A B (steps 3) x y, t.obj = T :=
      ⟨_, _, PairOver.self h (IsHomLift.domain_eq (Ψ ⋙ B) (firstSteps 2) a), rfl⟩
    have := PairOver.isHomLift_fstMap h (x := t) (y := prodPair h F G U V) ha
    have := PairOver.isHomLift_fstMap h (x := t) (y := prodPair h F G V W) hb
    have := PairOver.isHomLift_fstMap h (x := t) (y := prodPair h F G (U ⊗ V) W) hl
    have := PairOver.isHomLift_fstMap h (x := t) (y := prodPair h F G U (V ⊗ W)) hr
    have := PairOver.isHomLift_sndMap (x := t) (y := prodPair h F G U V) ha
    have := PairOver.isHomLift_sndMap (x := t) (y := prodPair h F G V W) hb
    have := PairOver.isHomLift_sndMap (x := t) (y := prodPair h F G (U ⊗ V) W) hl
    have := PairOver.isHomLift_sndMap (x := t) (y := prodPair h F G U (V ⊗ W)) hr
    rw [PairOver.comp_map_eq_iff] at hab l₁ l₂ r₁ r₂
    rw [← Category.assoc, PairOver.comp_map_eq_iff, PairOver.fstMap_comp_map,
      PairOver.sndMap_comp_map, Category.assoc, Category.assoc]
    exact ⟨F.mul_assoc _ _ _ _ hab.1 l₁.1 l₂.1 r₁.1 r₂.1,
      G.mul_assoc _ _ _ _ hab.2 l₁.2 l₂.2 r₁.2 r₂.2⟩

/-- The first members of the pairs of values are the values of the first functor. -/
def prodFst : (prod h hP F G).toFunctor ⋙ Φ ≅ CategoryTheory.Prod.fst C D ⋙ F.toFunctor :=
  NatIso.ofComponents (fun V => (prodObj h F G V).fst) fun {V W} f =>
    (Iso.inv_comp_eq _).1 (PairOver.fstMap_map h (x := prodObj h F G V) (y := prodObj h F G W)
      (𝟙 _) (F.isHomLift_map f.1) (G.isHomLift_map f.2))

/-- The second members of the pairs of values are the values of the second functor. -/
def prodSnd : (prod h hP F G).toFunctor ⋙ Ψ ≅ CategoryTheory.Prod.snd C D ⋙ G.toFunctor :=
  NatIso.ofComponents (fun V => (prodObj h F G V).snd) fun {V W} f =>
    (Iso.inv_comp_eq _).1 (PairOver.sndMap_map h (x := prodObj h F G V) (y := prodObj h F G W)
      (𝟙 _) (F.isHomLift_map f.1) (G.isHomLift_map f.2))

variable {F G}

/-- **The convolutions of pairs in both orders** are compared by pairs of maps. -/
theorem IsExchangedBy.prod {V W : C × D} {c : V ⊗ W ⟶ W ⊗ V} (h₁ : F.IsExchangedBy c.1)
    (h₂ : G.IsExchangedBy c.2) : (prod h hP F G).IsExchangedBy c := by
  subst hP
  intro s s₁ s₂
  simp only [OneLabelFunctor.prod] at s s₁ s₂ ⊢
  obtain ⟨J, J', a, a', ρ, δ, ha, ha', hρ, hδ, e₁, e₂, e₃⟩ :=
    h₁ ((prodPair h F G V W).fstMap (prodPair h F G W V) s)
      (by simpa using congrArg ((prodPair h F G V W).fstMap _) s₁)
      (by simpa using congrArg ((prodPair h F G V W).fstMap _) s₂)
  obtain ⟨K, K', b, b', σ, ε, hb, hb', hσ, hε, l₁, l₂, l₃⟩ :=
    h₂ ((prodPair h F G V W).sndMap (prodPair h F G W V) s)
      (by simpa using congrArg ((prodPair h F G V W).sndMap _) s₁)
      (by simpa using congrArg ((prodPair h F G V W).sndMap _) s₂)
  obtain ⟨z⟩ := PairOver.nonempty h (IsHomLift.domain_eq A (mergeLabels 1) δ)
    (IsHomLift.domain_eq B (mergeLabels 1) ε)
  obtain ⟨z'⟩ := PairOver.nonempty h (IsHomLift.codomain_eq A (separateLabels 1) ρ)
    (IsHomLift.codomain_eq B (separateLabels 1) σ)
  refine ⟨z.obj, z'.obj, PairOver.map h _ z (joinSteps 1 (Equiv.refl _)) ha.toIsHomLift
    hb.toIsHomLift, PairOver.map h _ z (joinSteps 1 (Equiv.swap 0 1)) ha'.toIsHomLift
    hb'.toIsHomLift, PairOver.map h z z' (separateLabels 1) hρ.toIsHomLift hσ.toIsHomLift,
    PairOver.map h z (prodObj h F G _) (mergeLabels 1) hδ.toIsHomLift hε.toIsHomLift,
    PairOver.isStronglyCocartesian h (by simpa) (by simpa),
    PairOver.isStronglyCocartesian h (by simpa) (by simpa),
    PairOver.isStronglyCocartesian h (by simpa) (by simpa),
    PairOver.isStronglyCocartesian h (by simpa) (by simpa), ?_, ?_, ?_⟩
  · exact PairOver.hom_ext h (by simpa) (by simpa)
  · exact PairOver.hom_ext h (by simpa) (by simpa)
  · rw [← Category.assoc, PairOver.comp_map_eq_iff, PairOver.fstMap_comp_map,
      PairOver.sndMap_comp_map, PairOver.fstMap_map, PairOver.sndMap_map, Category.assoc,
      Category.assoc]
    exact ⟨e₃, l₃⟩

end OneLabelFunctor

end SatakeTheory
