import Canon.CategoryTheory.Idempotents.HigherCondensation
import Canon.HigherFusion.Condensation.Condenses
import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.VertexFibre

/-!
# Condensations in presented Segal spaces

Objects, 1-morphisms, identities and composites at every level, a `PreNCategory n`, present an
n-fold Segal space when they give its objects and arrows up to paths.  A condensation in the
Segal space is then the same as one in the presentation.  Every n-fold Segal space has such a
presentation, and the nerve of a category is presented by the category.

## Main definitions

* `SharedLemmasB.Presents C X F`: the structure `C` presents the n-uple simplicial space `X`.

## Main results

* `SharedLemmasB.Presents.condenses_iff`: the two notions of a condensation agree.
* `SharedLemmasB.exists_presents`: every n-fold Segal space has a presentation.
* `SharedLemmasB.presents_nerve`: a category presents its nerve.
-/

universe t w u v

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion

namespace SharedLemmasB

/-! ### Condensations and paths -/

/-- Every composition witness is a triangle with paths from its vertices to the three objects. -/
theorem exists_eq_compSpace_pathPoint {X : SimplicialObject SSet.{u}} {x y z : (X _⦋0⦌) _⦋0⦌}
    (φ : Δ[0] ⟶ compSpace X x y z) :
    ∃ (a : (X _⦋2⦌) _⦋0⦌) (p q r : Δ[1] ⟶ X _⦋0⦌)
      (hp₀ : intervalVertex 0 ≫ p = SSet.const (triangleVertex X a 0))
      (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
      (hq₀ : intervalVertex 0 ≫ q = SSet.const (triangleVertex X a 1))
      (hq₁ : intervalVertex 1 ≫ q = SSet.const y)
      (hr₀ : intervalVertex 0 ≫ r = SSet.const (triangleVertex X a 2))
      (hr₁ : intervalVertex 1 ≫ r = SSet.const z),
      φ = compSpace.pathPoint X a p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ := by
  obtain ⟨ρ, hρ⟩ := pathSpace.exists_ofHom_eq (φ ≫ hoPullback.path _ _)
  have ha := eq_const_yonedaEquiv (φ ≫ hoPullback.fst _ _)
  have c₀ : (φ ≫ hoPullback.fst _ _) ≫ lift (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) =
      (φ ≫ hoPullback.path _ _) ≫ pathSpace.ev _ 0 :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hoPullback.condition₀ _ _)).trans
      (Category.assoc _ _ _).symm)
  have c₁ : (φ ≫ hoPullback.snd _ _) ≫
      (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) :
        Δ[0] ⟶ X _⦋0⦌ ⊗ (X _⦋0⦌ ⊗ X _⦋0⦌)) =
      (φ ≫ hoPullback.path _ _) ≫ pathSpace.ev _ 1 :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hoPullback.condition₁ _ _)).trans
      (Category.assoc _ _ _).symm)
  rw [← hρ, pathSpace.ofHom_ev] at c₀ c₁
  rw [ha] at c₀
  have hb : φ ≫ hoPullback.snd _ _ = 𝟙 Δ[0] := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hb, Category.id_comp] at c₁
  refine ⟨SSet.yonedaEquiv (φ ≫ hoPullback.fst _ _), ρ ≫ fst _ _, ρ ≫ snd _ _ ≫ fst _ _,
    ρ ≫ snd _ _ ≫ snd _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← c₀, Category.assoc, lift_fst, SSet.const_comp]
  · rw [← Category.assoc, ← c₁, lift_fst]
  · rw [← Category.assoc, ← c₀, Category.assoc, lift_snd_assoc, lift_fst, SSet.const_comp]
  · rw [← Category.assoc, ← c₁, lift_snd_assoc, lift_fst]
  · rw [← Category.assoc, ← c₀, Category.assoc, lift_snd_assoc, lift_snd, SSet.const_comp]
  · rw [← Category.assoc, ← c₁, lift_snd_assoc, lift_snd]
  · refine (hoPullback.mk_eta φ).symm.trans (hoPullback.mk_congr _ _ ha hb ?_)
    refine hρ.symm.trans (congrArg pathSpace.ofHom ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst]) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- A composition witness can be moved along a path of its middle object without a change of its
composite. -/
theorem exists_witness_of_π₀_eq {X : SimplicialObject SSet.{u}} [SSet.KanComplex (X _⦋0⦌)]
    {x y y' z : (X _⦋0⦌) _⦋0⦌} (h : SSet.π₀.mk y = SSet.π₀.mk y') (t : (compSpace X x y z) _⦋0⦌) :
    ∃ t' : (compSpace X x y' z) _⦋0⦌, (compSpace.composite X x y' z).app (op ⦋0⦌) t' =
      (compSpace.composite X x y z).app (op ⦋0⦌) t := by
  obtain ⟨a, p, q, r, hp₀, hp₁, hq₀, hq₁, hr₀, hr₁, ht⟩ :=
    exists_eq_compSpace_pathPoint (SSet.yonedaEquiv.symm t)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (X _⦋0⦌) h
  have h₀ := SSet.stdSimplex.δ_one_eq_const.{u}
  have h₁ := SSet.stdSimplex.δ_zero_eq_const.{u}
  obtain ⟨q', hq₀', hq₁'⟩ := exists_comp_edge (X _⦋0⦌) q (SSet.yonedaEquiv.symm e.edge) (by
    rw [h₀, h₁]
    exact hq₁.trans (intervalVertex_zero_comp_edge e).symm)
  rw [h₀] at hq₀'
  rw [h₁] at hq₁'
  refine ⟨SSet.yonedaEquiv (compSpace.pathPoint X a p q' r hp₀ hp₁ (hq₀'.trans hq₀)
    (hq₁'.trans (intervalVertex_one_comp_edge e)) hr₀ hr₁), ?_⟩
  rw [← SSet.yonedaEquiv_comp, compSpace.pathPoint_composite,
    ← compSpace.pathPoint_composite X a p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁, ← ht, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]

/-- The object that condenses may be moved along a path. -/
theorem condenses_of_π₀_eq {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (hX : ∀ K, SSet.KanComplex (X.obj K)) {x x' y : X.Obj} (h : SSet.π₀.mk x = SSet.π₀.mk x')
    (hc : Condenses X x y) : Condenses X x' y := by
  cases n with
  | zero =>
    obtain ⟨e⟩ := hc
    have := hX (op (zeroIndex 0))
    exact nonempty_edge_of_π₀_mk_eq _ (h.symm.trans (SSet.π₀.sound e))
  | succ n =>
    obtain ⟨t, c⟩ := hc
    have : SSet.KanComplex (X.zeroSlice _⦋0⦌) := hX _
    have h' : (SSet.π₀.mk (X.objZero x) : SSet.π₀ (X.zeroSlice _⦋0⦌)) = SSet.π₀.mk (X.objZero x') :=
      congrArg (SSet.mapπ₀ (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)) h
    obtain ⟨t', ht'⟩ := exists_witness_of_π₀_eq (X := X.zeroSlice) (x := X.objZero y)
      (z := X.objZero y) h' t
    have ht : objMap (X.compComposite y x' y) t' = objMap (X.compComposite y x y) t := ht'
    exact ⟨t', ht ▸ c⟩

/-! ### Presentations -/

/-- A structure `C` of objects, 1-morphisms, identities and composites presents the n-uple
simplicial space `X` by the objects `F a`.  For `n = 0` these are one point for each path component.
For `n + 1` every object of `X` is joined to some `F a`, the morphisms from `a` to `b` present the
arrows from `F a` to `F b`, identities give the identity arrows, and composites give composites up
to paths. -/
def Presents : ∀ {n : ℕ} (C : PreNCategory.{w} n) (X : NUpleSimplicialSpace.{u} n),
    (C.Obj → X.Obj) → Prop
  | 0, _, X, F =>
    Function.Bijective fun a => (SSet.π₀.mk (F a) : SSet.π₀ (X.obj (op (zeroIndex 0))))
  | _ + 1, C, X, F => (∀ x, ∃ a, SSet.π₀.mk (F a) = SSet.π₀.mk x) ∧
      ∃ G : ∀ a b : C.Obj, (C.Hom a b).Obj → (X.homSpace (F a) (F b)).Obj,
        (∀ a b, Presents (C.Hom a b) (X.homSpace (F a) (F b)) (G a b)) ∧
        (∀ a, G a a (C.id a) = X.idHom (F a)) ∧
        ∀ (a b c : C.Obj) (f : (C.Hom a b).Obj) (g : (C.Hom b c).Obj),
          IsComposite X.zeroSlice (x := X.objZero (F a)) (y := X.objZero (F b))
            (z := X.objZero (F c)) (SSet.π₀.mk (G a b f)) (SSet.π₀.mk (G b c g))
            (SSet.π₀.mk (G a c (C.comp f g)))

/-- A presentation in `n + 1` directions in terms of those of the arrows. -/
theorem presents_succ_iff {n : ℕ} {C : PreNCategory.{w} (n + 1)}
    {X : NUpleSimplicialSpace.{u} (n + 1)} {F : C.Obj → X.Obj} :
    Presents C X F ↔ (∀ x, ∃ a, SSet.π₀.mk (F a) = SSet.π₀.mk x) ∧
      ∃ G : ∀ a b : C.Obj, (C.Hom a b).Obj → (X.homSpace (F a) (F b)).Obj,
        (∀ a b, Presents (C.Hom a b) (X.homSpace (F a) (F b)) (G a b)) ∧
        (∀ a, G a a (C.id a) = X.idHom (F a)) ∧
        ∀ (a b c : C.Obj) (f : (C.Hom a b).Obj) (g : (C.Hom b c).Obj),
          IsComposite X.zeroSlice (x := X.objZero (F a)) (y := X.objZero (F b))
            (z := X.objZero (F c)) (SSet.π₀.mk (G a b f)) (SSet.π₀.mk (G b c g))
            (SSet.π₀.mk (G a c (C.comp f g))) :=
  Iff.rfl

/-- Every object is joined to one of the presentation. -/
theorem Presents.exists_π₀_eq {n : ℕ} {C : PreNCategory.{w} n} {X : NUpleSimplicialSpace.{u} n}
    {F : C.Obj → X.Obj} (h : Presents C X F) (x : X.Obj) :
    ∃ a, SSet.π₀.mk (F a) = SSet.π₀.mk x := by
  cases n with
  | zero => exact h.2 _
  | succ n => exact h.1 x

/-- **Condensations in an n-fold Segal space are those in a presentation.** -/
theorem Presents.condenses_iff : ∀ {n : ℕ} {C : PreNCategory.{w} n}
    {X : NUpleSimplicialSpace.{u} n} {F : C.Obj → X.Obj}, Presents C X F → IsNFoldSegal X →
      (∀ K, SSet.KanComplex (X.obj K)) →
        ∀ a b, Condenses X (F a) (F b) ↔ Nonempty (PreNCategory.Condensation C a b)
  | 0, C, X, F, h, _, hK, a, b => by
    have := hK (op (zeroIndex 0))
    constructor
    · rintro ⟨e⟩
      exact ⟨⟨⟨h.1 (SSet.π₀.sound e)⟩⟩⟩
    · rintro ⟨⟨⟨e⟩⟩⟩
      exact nonempty_edge_of_π₀_mk_eq _ (congrArg (fun a => SSet.π₀.mk (F a)) e)
  | n + 1, C, X, F, ⟨hF, G, hG, hid, hcomp⟩, hX, hK, a, b => by
    have hKb := kanComplex_homSpace_obj hK (F b) (F b)
    have ih := (hG b b).condenses_iff (hX.homSpace _ _) hKb
    constructor
    · rintro ⟨t, c⟩
      obtain ⟨g, hg⟩ := (hG b a).exists_π₀_eq (objMap (X.compFirst _ _ _) t)
      obtain ⟨f, hf⟩ := (hG a b).exists_π₀_eq (objMap (X.compSecond _ _ _) t)
      have e := (SegalComposition.existsUnique (hX.isSegalSpace_curry_comp_evaluation _) _ _).unique
        (hcomp b a b g f) ⟨t, hg.symm, hf.symm, rfl⟩
      obtain ⟨c'⟩ := (ih (C.comp g f) (C.id b)).1 (by
        rw [hid]
        exact condenses_of_π₀_eq hKb e.symm ⟨c⟩)
      exact ⟨⟨f, g, c'⟩⟩
    · rintro ⟨f, g, c⟩
      obtain ⟨t, -, -, ht⟩ := hcomp b a b g f
      have h1 := (ih (C.comp g f) (C.id b)).2 ⟨c⟩
      rw [hid] at h1
      obtain ⟨d⟩ := condenses_of_π₀_eq hKb ht.symm h1
      exact ⟨⟨t, d⟩⟩

/-! ### Existence -/

/-- The path components of a simplicial set have representatives, one of which can be prescribed. -/
theorem exists_representatives {K : SSet.{u}} {s : Set (K _⦋0⦌)} (hs : s.Subsingleton) :
    ∃ F : SSet.π₀ K → K _⦋0⦌, (∀ c, SSet.π₀.mk (F c) = c) ∧ ∀ e ∈ s, F (SSet.π₀.mk e) = e := by
  classical
  refine ⟨fun c => if h : ∃ e ∈ s, SSet.π₀.mk e = c then h.choose
    else (SSet.π₀.mk_surjective c).choose, fun c => ?_, fun e he => ?_⟩
  · by_cases h : ∃ e ∈ s, SSet.π₀.mk e = c
    · exact (congrArg SSet.π₀.mk (dif_pos h)).trans h.choose_spec.2
    · exact (congrArg SSet.π₀.mk (dif_neg h)).trans (SSet.π₀.mk_surjective c).choose_spec
  · have h : ∃ e' ∈ s, SSet.π₀.mk e' = SSet.π₀.mk e := ⟨e, he, rfl⟩
    exact (dif_pos h).trans (hs h.choose_spec.1 he)

/-- **Every n-fold Segal space has a presentation**, in which one object can be prescribed. -/
theorem exists_presents : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n), IsNFoldSegal X →
    ∀ s : Set X.Obj, s.Subsingleton →
      ∃ (C : PreNCategory.{u} n) (F : C.Obj → X.Obj), Presents C X F ∧ s ⊆ Set.range F
  | 0, X, _, s, hs => by
    obtain ⟨F, hF, hs'⟩ := exists_representatives hs
    exact ⟨SSet.π₀ (X.obj (op (zeroIndex 0))), F,
      Function.bijective_iff_has_inverse.2 ⟨_root_.id, hF, hF⟩, fun e he => ⟨_, hs' e he⟩⟩
  | n + 1, X, hX, s, _ => by
    have key (x y : X.Obj) : ∃ (C : PreNCategory.{u} n) (G : C.Obj → (X.homSpace x y).Obj),
        Presents C (X.homSpace x y) G ∧ {e | ∃ h : x = y, h ▸ X.idHom x = e} ⊆ Set.range G :=
      exists_presents (X.homSpace x y) (hX.homSpace x y) _ fun e he e' he' =>
        he.choose_spec.symm.trans he'.choose_spec
    choose C G hG hs using key
    choose i hi using fun x => hs x x ⟨rfl, rfl⟩
    have hcomp (x y z : X.Obj) (f : (C x y).Obj) (g : (C y z).Obj) : ∃ h : (C x z).Obj,
        IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
          (SSet.π₀.mk (G x y f)) (SSet.π₀.mk (G y z g)) (SSet.π₀.mk (G x z h)) := by
      obtain ⟨w, hw, -⟩ := SegalComposition.existsUnique
        (hX.isSegalSpace_curry_comp_evaluation (op (zeroIndex n))) (x := X.objZero x)
        (y := X.objZero y) (z := X.objZero z) (SSet.π₀.mk (G x y f)) (SSet.π₀.mk (G y z g))
      obtain ⟨k, rfl⟩ := SSet.π₀.mk_surjective w
      obtain ⟨h, hh⟩ := (hG x z).exists_π₀_eq k
      exact ⟨h, hh ▸ hw⟩
    choose c hc using hcomp
    exact ⟨PreNCategory.mk X.Obj C i c, _root_.id, ⟨fun x => ⟨x, rfl⟩, G, hG, hi, hc⟩,
      fun x _ => ⟨x, rfl⟩⟩

/-! ### Categories -/

/-- **A category presents its nerve.** -/
theorem presents_nerve (C : Type u) [Category.{v} C] :
    Presents (PreNCategory.ofCategory.{t} C) (discreteSpace.obj (nerve C))
      fun x => nerveEquiv.symm x.down := by
  have hbij (x y : C) : Function.Bijective fun f : x ⟶ y =>
      (SSet.π₀.mk ((discreteSpace.nerveHomEquiv x y).symm f) :
        SSet.π₀ (((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x)
          (nerveEquiv.symm y)).obj (op (zeroIndex 0)))) := by
    refine ⟨fun f g h => ?_, fun q => ?_⟩
    · have := (discreteSpace.nerve_π₀_mk_eq_iff _ _).1 h
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    · obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective q
      exact ⟨discreteSpace.nerveHomEquiv x y e, congrArg SSet.π₀.mk (Equiv.symm_apply_apply _ _)⟩
  refine (presents_succ_iff (n := 0)).2 ⟨fun x => ⟨⟨nerveEquiv x⟩, ?_⟩,
    fun a b f => (discreteSpace.nerveHomEquiv a.down b.down).symm f.down, fun a b => ?_,
    fun a => ?_, fun a b c f g => ?_⟩
  · exact congrArg SSet.π₀.mk (nerveEquiv.symm_apply_apply x)
  · exact (hbij a.down b.down).comp Equiv.ulift.bijective
  · exact (Equiv.symm_apply_eq _).2 (discreteSpace.nerveHomEquiv_idHom a.down).symm
  · exact (discreteSpace.nerve_exists_comp_iff (x := a.down) (y := b.down) (z := c.down)
      ((discreteSpace.nerveHomEquiv a.down b.down).symm f.down)
      ((discreteSpace.nerveHomEquiv b.down c.down).symm g.down)
      ((discreteSpace.nerveHomEquiv a.down c.down).symm (f.down ≫ g.down))).2 (by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- Condensations in a category and in its nerve are the same. -/
theorem condenses_nerve_iff_condensation (C : Type u) [Category.{v} C] (x y : C) :
    Condenses (discreteSpace.obj (nerve C)) (nerveEquiv.symm x) (nerveEquiv.symm y) ↔
      Nonempty (PreNCategory.Condensation (PreNCategory.ofCategory.{t} C) ⟨x⟩ ⟨y⟩) :=
  (presents_nerve C).condenses_iff (discreteSpace.isNFoldSegal_nerve C)
    (fun K => (discreteSpace.isNFoldSegal_nerve C).1.kanComplex_obj 0 K.unop) ⟨x⟩ ⟨y⟩

end SharedLemmasB
