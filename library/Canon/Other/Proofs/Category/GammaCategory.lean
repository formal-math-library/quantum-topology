import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option

/-!
# Categories over Segal's category

A diagram of categories over finite pointed sets whose Segal functors are equivalences makes the
category at `⟨1⟩` symmetric monoidal: the tensor product lifts a pair to `⟨2⟩` and folds it, and
all coherences come from the uniqueness of lifts.

## Main definitions

* `Canon.GammaCategory`, with `Underlying` and its symmetric monoidal structure.
-/

open CategoryTheory MonoidalCategory

namespace Canon

namespace SegalGamma

variable {m k : ℕ}

/-- The map sending every point other than the base point to `1`. -/
def sumMap (m : ℕ) : mk m ⟶ mk 1 := { toFun := fun _ ↦ some 0 }

/-- The map to `⟨0⟩`. -/
def toZero (m : ℕ) : mk m ⟶ mk 0 := { toFun := fun _ ↦ none }

/-- The map sending every point to the base point. -/
def base (m : ℕ) : mk m ⟶ mk 1 := { toFun := fun _ ↦ none }

/-- `c` is the sum of `a` and `b`: they are supported on disjoint sets of points, whose union
supports `c`. -/
def IsSum (a b c : mk m ⟶ mk 1) : Prop :=
  ∀ i, a.toFun i = none ∧ c.toFun i = b.toFun i ∨ b.toFun i = none ∧ c.toFun i = a.toFun i

/-- The map to `⟨2⟩` with components `a` and `b`. -/
def pair (a b : mk m ⟶ mk 1) : mk m ⟶ mk 2 :=
  { toFun := fun i ↦ (a.toFun i).elim ((b.toFun i).map fun _ ↦ 1) fun _ ↦ some 0 }

/-- The map to `⟨3⟩` with components `a`, `b` and `c`. -/
def triple (a b c : mk m ⟶ mk 1) : mk m ⟶ mk 3 :=
  { toFun := fun i ↦ (a.toFun i).elim
      ((b.toFun i).elim ((c.toFun i).map fun _ ↦ 2) fun _ ↦ some 1) fun _ ↦ some 0 }

theorem hom_ext {a b : mk m ⟶ mk k} (h : ∀ i, a.toFun i = b.toFun i) : a = b :=
  Hom.ext (funext h)

theorem comp_apply {l : ℕ} (h : mk m ⟶ mk k) (a : mk k ⟶ mk l) (i : Fin m) :
    (h ≫ a).toFun i = (h.toFun i).bind a.toFun :=
  rfl

theorem eq_some_zero {a : Option (Fin 1)} (h : a ≠ none) : a = some 0 := by
  cases a with
  | none => exact absurd rfl h
  | some v => exact congrArg some (Subsingleton.elim _ _)

theorem IsSum.comp {a b c : mk k ⟶ mk 1} (e : IsSum a b c) (h : mk m ⟶ mk k) :
    IsSum (h ≫ a) (h ≫ b) (h ≫ c) := fun i ↦ by
  simp only [comp_apply]
  cases h.toFun i with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some j => exact e j

theorem IsSum.symm {a b c : mk m ⟶ mk 1} (e : IsSum a b c) : IsSum b a c := fun i ↦ (e i).symm

theorem isSum_base_left (a : mk m ⟶ mk 1) : IsSum (base m) a a := fun _ ↦ Or.inl ⟨rfl, rfl⟩

theorem isSum_base_right (a : mk m ⟶ mk 1) : IsSum a (base m) a := fun _ ↦ Or.inr ⟨rfl, rfl⟩

theorem toZero_comp_fold : toZero m ≫ sumMap 0 = base m := rfl

theorem comp_base (h : mk m ⟶ mk k) : h ≫ base k = base m :=
  hom_ext fun i ↦ by rw [comp_apply]; cases h.toFun i <;> rfl

theorem comp_toZero (h : mk m ⟶ mk k) : h ≫ toZero k = toZero m :=
  hom_ext fun i ↦ by rw [comp_apply]; cases h.toFun i <;> rfl

theorem comp_proj_one (a : mk m ⟶ mk 1) : a ≫ proj 1 0 = a :=
  hom_ext fun i ↦ by
    rw [comp_apply]
    cases a.toFun i with
    | none => rfl
    | some j => simp [proj, Subsingleton.elim j 0]

theorem IsSum.pair_proj_zero {a b c : mk m ⟶ mk 1} (_ : IsSum a b c) :
    pair a b ≫ proj 2 0 = a :=
  hom_ext fun i ↦ by
    rw [comp_apply]
    rcases ha : a.toFun i with _ | v
    · rcases hb : b.toFun i with _ | w <;> simp [pair, proj, ha, hb]
    · simp [pair, proj, ha, Subsingleton.elim v 0]

theorem IsSum.pair_proj_one {a b c : mk m ⟶ mk 1} (e : IsSum a b c) :
    pair a b ≫ proj 2 1 = b :=
  hom_ext fun i ↦ by
    rw [comp_apply]
    rcases ha : a.toFun i with _ | v
    · rcases hb : b.toFun i with _ | w <;> simp [pair, proj, ha, hb]
      exact Subsingleton.elim _ _
    · rcases e i with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd (h.symm.trans ha) (by simp)
      · simp [pair, proj, ha, h]

theorem IsSum.pair_fold {a b c : mk m ⟶ mk 1} (e : IsSum a b c) : pair a b ≫ sumMap 2 = c :=
  hom_ext fun i ↦ by
    rw [comp_apply]
    rcases e i with ⟨h, hc⟩ | ⟨h, hc⟩
    · rcases hb : b.toFun i with _ | w <;> simp [pair, sumMap, h, hb, hc]
      exact Subsingleton.elim _ _
    · rcases ha : a.toFun i with _ | v <;> simp [pair, sumMap, h, ha, hc]
      exact Subsingleton.elim _ _

/-- The sum of the first two of three points. -/
def first₂ : mk 3 ⟶ mk 1 := { toFun := ![some 0, some 0, none] }

/-- The sum of the last two of three points. -/
def last₂ : mk 3 ⟶ mk 1 := { toFun := ![none, some 0, some 0] }

theorem isSum_two : IsSum (proj 2 0) (proj 2 1) (sumMap 2) := by unfold IsSum; decide

theorem isSum_first₂ : IsSum (proj 3 0) (proj 3 1) first₂ := by unfold IsSum; decide

theorem isSum_last₂ : IsSum (proj 3 1) (proj 3 2) last₂ := by unfold IsSum; decide

theorem isSum_first₂_last : IsSum first₂ (proj 3 2) (sumMap 3) := by unfold IsSum; decide

theorem isSum_first_last₂ : IsSum (proj 3 0) last₂ (sumMap 3) := by unfold IsSum; decide

set_option synthInstance.maxSize 1000 in
theorem triple_comp {a b c ab bc abc : mk m ⟶ mk 1} (h₁ : IsSum a b ab) (h₂ : IsSum b c bc)
    (h₃ : IsSum ab c abc) (h₄ : IsSum a bc abc) :
    triple a b c ≫ proj 3 0 = a ∧ triple a b c ≫ proj 3 1 = b ∧ triple a b c ≫ proj 3 2 = c ∧
      triple a b c ≫ first₂ = ab ∧ triple a b c ≫ last₂ = bc ∧ triple a b c ≫ sumMap 3 = abc := by
  have key : ∀ A B C AB BC ABC : Option (Fin 1),
      (A = none ∧ AB = B ∨ B = none ∧ AB = A) → (B = none ∧ BC = C ∨ C = none ∧ BC = B) →
      (AB = none ∧ ABC = C ∨ C = none ∧ ABC = AB) → (A = none ∧ ABC = BC ∨ BC = none ∧ ABC = A) →
      ∀ t : Option (Fin 3),
      A.elim (B.elim (C.map fun _ ↦ 2) fun _ ↦ some 1) (fun _ ↦ some 0) = t →
      t.bind (proj 3 0).toFun = A ∧ t.bind (proj 3 1).toFun = B ∧ t.bind (proj 3 2).toFun = C ∧
        t.bind first₂.toFun = AB ∧ t.bind last₂.toFun = BC ∧ t.bind (sumMap 3).toFun = ABC := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine hom_ext fun i ↦ ?_
  · exact (key _ _ _ _ _ _ (h₁ i) (h₂ i) (h₃ i) (h₄ i) _ rfl).1
  · exact (key _ _ _ _ _ _ (h₁ i) (h₂ i) (h₃ i) (h₄ i) _ rfl).2.1
  · exact (key _ _ _ _ _ _ (h₁ i) (h₂ i) (h₃ i) (h₄ i) _ rfl).2.2.1
  · exact (key _ _ _ _ _ _ (h₁ i) (h₂ i) (h₃ i) (h₄ i) _ rfl).2.2.2.1
  · exact (key _ _ _ _ _ _ (h₁ i) (h₂ i) (h₃ i) (h₄ i) _ rfl).2.2.2.2.1
  · exact (key _ _ _ _ _ _ (h₁ i) (h₂ i) (h₃ i) (h₄ i) _ rfl).2.2.2.2.2

end SegalGamma

open SegalGamma

/-- A diagram of categories over Segal's category of finite pointed sets whose Segal functors
`P⟨m⟩ ⥤ P⟨1⟩^m` are equivalences, for every `m`.


-/
structure GammaCategory where
  /-- The diagram of categories. -/
  diagram : SegalGamma ⥤ Cat.{0, 0}
  /-- The Segal functors are equivalences. -/
  segal : ∀ m, (Functor.pi' fun β : Fin m ↦
    (diagram.map (SegalGamma.proj m β)).toFunctor).IsEquivalence

namespace GammaCategory

variable (P : GammaCategory)

/-- The category at `⟨m⟩`. -/
abbrev Level (m : ℕ) : Type := P.diagram.obj (SegalGamma.mk m)

/-- The category underlying a diagram of categories over finite pointed sets: the one at `⟨1⟩`. -/
def Underlying : Type := P.diagram.obj (SegalGamma.mk 1)

instance : Category.{0} P.Underlying := Cat.str (P.diagram.obj (SegalGamma.mk 1))

variable {P} {m k : ℕ}

/-- The functor of levels induced by a map of finite pointed sets. -/
abbrev levelFunctor (P : GammaCategory) {m k : ℕ} (f : SegalGamma.mk m ⟶ SegalGamma.mk k) : P.Level m ⥤ P.Level k :=
  (P.diagram.map f).toFunctor

/-- The functor to the underlying category induced by a map to `⟨1⟩`. -/
def pr (P : GammaCategory) {m : ℕ} (a : SegalGamma.mk m ⟶ SegalGamma.mk 1) : P.Level m ⥤ P.Underlying :=
  (P.diagram.map a).toFunctor

/-- The Segal functor. -/
abbrev segalFunctor (P : GammaCategory) (m : ℕ) : P.Level m ⥤ (Fin m → P.Underlying) :=
  Functor.pi' fun β ↦ P.pr (proj m β)

instance (m : ℕ) : (P.segalFunctor m).IsEquivalence := P.segal m

/-- Composable maps of finite pointed sets give equal functors. -/
theorem levelFunctor_comp_pr (h : SegalGamma.mk m ⟶ SegalGamma.mk k) (a : SegalGamma.mk k ⟶ SegalGamma.mk 1) {a' : SegalGamma.mk m ⟶ SegalGamma.mk 1}
    (e : h ≫ a = a') : P.levelFunctor h ⋙ P.pr a = P.pr a' := by
  subst e
  exact (congrArg Cat.Hom.toFunctor (P.diagram.map_comp h a)).symm

/-- The identification of the two functors of a composite. -/
def cmp (h : SegalGamma.mk m ⟶ SegalGamma.mk k) (a : SegalGamma.mk k ⟶ SegalGamma.mk 1) {a' : SegalGamma.mk m ⟶ SegalGamma.mk 1} (e : h ≫ a = a') :
    P.levelFunctor h ⋙ P.pr a ≅ P.pr a' :=
  eqToIso (levelFunctor_comp_pr h a e)

theorem cmp_hom_app (h : SegalGamma.mk m ⟶ SegalGamma.mk k) (a : SegalGamma.mk k ⟶ SegalGamma.mk 1) {a' : SegalGamma.mk m ⟶ SegalGamma.mk 1} (e : h ≫ a = a')
    (W : P.Level m) :
    (cmp (P := P) h a e).hom.app W =
      eqToHom (Functor.congr_obj (levelFunctor_comp_pr h a e) W) :=
  eqToHom_app (levelFunctor_comp_pr h a e) W

/-- The morphism between objects of a level with prescribed images under the projections. -/
noncomputable def liftHom {W W' : P.Level m}
    (u : ∀ i, (P.pr (proj m i)).obj W ⟶ (P.pr (proj m i)).obj W') : W ⟶ W' :=
  (P.segalFunctor m).preimage u

theorem pr_liftHom {W W' : P.Level m}
    (u : ∀ i, (P.pr (proj m i)).obj W ⟶ (P.pr (proj m i)).obj W') (i : Fin m) :
    (P.pr (proj m i)).map (liftHom u) = u i :=
  congrFun ((P.segalFunctor m).map_preimage u) i

theorem level_hom_ext {W W' : P.Level m} {f g : W ⟶ W'}
    (h : ∀ i, (P.pr (proj m i)).map f = (P.pr (proj m i)).map g) : f = g :=
  (P.segalFunctor m).map_injective (funext h)

/-- The isomorphism between objects of a level with prescribed images under the projections. -/
noncomputable def liftIsoOf {W W' : P.Level m}
    (u : ∀ i, (P.pr (proj m i)).obj W ≅ (P.pr (proj m i)).obj W') : W ≅ W' where
  hom := liftHom fun i ↦ (u i).hom
  inv := liftHom fun i ↦ (u i).inv
  hom_inv_id := level_hom_ext fun i ↦ by simp [pr_liftHom]
  inv_hom_id := level_hom_ext fun i ↦ by simp [pr_liftHom]

/-- A chosen object of a level with given images under the projections. -/
noncomputable def lift (x : Fin m → P.Underlying) : P.Level m :=
  (P.segalFunctor m).objPreimage x

/-- The images of the chosen lift under the projections. -/
noncomputable def liftIso (x : Fin m → P.Underlying) (i : Fin m) :
    (P.pr (proj m i)).obj (lift x) ≅ x i :=
  Pi.isoApp ((P.segalFunctor m).objObjPreimageIso x) i

/-- The image of a pair's lift under the first projection. -/
noncomputable def fstIso (x y : P.Underlying) : (P.pr (proj 2 0)).obj (lift ![x, y]) ≅ x :=
  liftIso ![x, y] 0

/-- The image of a pair's lift under the second projection. -/
noncomputable def sndIso (x y : P.Underlying) : (P.pr (proj 2 1)).obj (lift ![x, y]) ≅ y :=
  liftIso ![x, y] 1

/-- The morphism of `P⟨2⟩` with two prescribed images. -/
noncomputable def liftHom₂ {W W' : P.Level 2}
    (u : (P.pr (proj 2 0)).obj W ⟶ (P.pr (proj 2 0)).obj W')
    (v : (P.pr (proj 2 1)).obj W ⟶ (P.pr (proj 2 1)).obj W') : W ⟶ W' :=
  liftHom (Fin.cons u (Fin.cons v fun i ↦ i.elim0))

@[simp] theorem pr_liftHom₂_zero {W W' : P.Level 2}
    (u : (P.pr (proj 2 0)).obj W ⟶ (P.pr (proj 2 0)).obj W')
    (v : (P.pr (proj 2 1)).obj W ⟶ (P.pr (proj 2 1)).obj W') :
    (P.pr (proj 2 0)).map (liftHom₂ u v) = u :=
  pr_liftHom _ 0

@[simp] theorem pr_liftHom₂_one {W W' : P.Level 2}
    (u : (P.pr (proj 2 0)).obj W ⟶ (P.pr (proj 2 0)).obj W')
    (v : (P.pr (proj 2 1)).obj W ⟶ (P.pr (proj 2 1)).obj W') :
    (P.pr (proj 2 1)).map (liftHom₂ u v) = v :=
  pr_liftHom _ 1

theorem level_two_ext {W W' : P.Level 2} {f g : W ⟶ W'}
    (h₀ : (P.pr (proj 2 0)).map f = (P.pr (proj 2 0)).map g)
    (h₁ : (P.pr (proj 2 1)).map f = (P.pr (proj 2 1)).map g) : f = g :=
  level_hom_ext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

/-- The map of lifts of pairs induced by two morphisms. -/
noncomputable def pairMap {x x' y y' : P.Underlying} (f : x ⟶ x') (g : y ⟶ y') :
    lift ![x, y] ⟶ lift ![x', y'] :=
  liftHom₂ ((fstIso x y).hom ≫ f ≫ (fstIso x' y').inv)
    ((sndIso x y).hom ≫ g ≫ (sndIso x' y').inv)

/-- The tensor product of two objects: their lift to `⟨2⟩`, folded. -/
noncomputable def tensor (x y : P.Underlying) : P.Underlying :=
  (P.pr (sumMap 2)).obj (lift ![x, y])

/-- The tensor product of two morphisms. -/
noncomputable def tensorMap {x x' y y' : P.Underlying} (f : x ⟶ x') (g : y ⟶ y') :
    tensor x y ⟶ tensor x' y' :=
  (P.pr (sumMap 2)).map (pairMap f g)

theorem tensorMap_comp {x x' x'' y y' y'' : P.Underlying} (f : x ⟶ x') (g : y ⟶ y')
    (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    tensorMap f g ≫ tensorMap f' g' = tensorMap (f ≫ f') (g ≫ g') :=
  ((P.pr (sumMap 2)).map_comp _ _).symm.trans
    (congrArg _ (level_two_ext (by simp [pairMap]) (by simp [pairMap])))

theorem tensorMap_id (x y : P.Underlying) : tensorMap (𝟙 x) (𝟙 y) = 𝟙 (tensor x y) :=
  (congrArg _ (level_two_ext (by simp [pairMap]) (by simp [pairMap]))).trans
    ((P.pr (sumMap 2)).map_id _)

/-- The tensor product of two isomorphisms. -/
@[simps]
noncomputable def tensorIso' {x x' y y' : P.Underlying} (f : x ≅ x') (g : y ≅ y') :
    tensor x y ≅ tensor x' y' where
  hom := tensorMap f.hom g.hom
  inv := tensorMap f.inv g.inv
  hom_inv_id := by rw [tensorMap_comp, f.hom_inv_id, g.hom_inv_id, tensorMap_id]
  inv_hom_id := by rw [tensorMap_comp, f.inv_hom_id, g.inv_hom_id, tensorMap_id]

variable {a b c ab bc abc : SegalGamma.mk m ⟶ SegalGamma.mk 1}

/-- The comparison of the lift of two images of an object with its image at `⟨2⟩`. -/
noncomputable def pairLiftIso (e : IsSum a b c) (W : P.Level m) :
    lift ![(P.pr a).obj W, (P.pr b).obj W] ≅ (P.levelFunctor (pair a b)).obj W where
  hom := liftHom₂ ((fstIso _ _).hom ≫ (cmp _ _ e.pair_proj_zero).inv.app W)
    ((sndIso _ _).hom ≫ (cmp _ _ e.pair_proj_one).inv.app W)
  inv := liftHom₂ ((cmp _ _ e.pair_proj_zero).hom.app W ≫ (fstIso _ _).inv)
    ((cmp _ _ e.pair_proj_one).hom.app W ≫ (sndIso _ _).inv)
  hom_inv_id := level_two_ext (by simp [cmp, eqToHom_app]) (by simp [cmp, eqToHom_app])
  inv_hom_id := level_two_ext (by simp [cmp, eqToHom_app]) (by simp [cmp, eqToHom_app])

/-- The comparison `aW ⊗ bW ≅ cW` of an object with a decomposition `c = a + b`. -/
noncomputable def sumIso (e : IsSum a b c) (W : P.Level m) :
    tensor ((P.pr a).obj W) ((P.pr b).obj W) ≅ (P.pr c).obj W :=
  (P.pr (sumMap 2)).mapIso (pairLiftIso e W) ≪≫ (cmp _ _ e.pair_fold).app W

theorem sumIso_naturality (e : IsSum a b c) {W W' : P.Level m} (φ : W ⟶ W') :
    tensorMap ((P.pr a).map φ) ((P.pr b).map φ) ≫ (sumIso e W').hom =
      (sumIso e W).hom ≫ (P.pr c).map φ := by
  have h : pairMap ((P.pr a).map φ) ((P.pr b).map φ) ≫ (pairLiftIso e W').hom =
      (pairLiftIso e W).hom ≫ (P.levelFunctor (pair a b)).map φ := by
    refine level_two_ext ?_ ?_
    · have hn := (cmp (P := P) _ _ e.pair_proj_zero).inv.naturality φ
      simp only [pairMap, pairLiftIso, Functor.map_comp, pr_liftHom₂_zero, Category.assoc,
        Iso.inv_hom_id_assoc]
      exact congrArg (_ ≫ ·) hn
    · have hn := (cmp (P := P) _ _ e.pair_proj_one).inv.naturality φ
      simp only [pairMap, pairLiftIso, Functor.map_comp, pr_liftHom₂_one, Category.assoc,
        Iso.inv_hom_id_assoc]
      exact congrArg (_ ≫ ·) hn
  calc _ = (P.pr (sumMap 2)).map (pairMap ((P.pr a).map φ) ((P.pr b).map φ) ≫
          (pairLiftIso e W').hom) ≫ (cmp _ _ e.pair_fold).hom.app W' :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Functor.map_comp _ _ _).symm)
    _ = (P.pr (sumMap 2)).map (pairLiftIso e W).hom ≫
          (P.levelFunctor (pair a b) ⋙ P.pr (sumMap 2)).map φ ≫
            (cmp _ _ e.pair_fold).hom.app W' := by
        rw [h, Functor.map_comp, Category.assoc, Functor.comp_map]
    _ = _ := (congrArg (_ ≫ ·) ((cmp _ _ e.pair_fold).hom.naturality φ)).trans
        (Category.assoc _ _ _).symm

/-- Comparisons commute with maps of levels. -/
theorem sumIso_levelFunctor {a' b' c' : SegalGamma.mk k ⟶ SegalGamma.mk 1} (e : IsSum a' b' c')
    (h : SegalGamma.mk m ⟶ SegalGamma.mk k) (ha : h ≫ a' = a) (hb : h ≫ b' = b) (hc : h ≫ c' = c)
    (e' : IsSum a b c) (W : P.Level m) :
    tensorMap ((cmp h a' ha).hom.app W) ((cmp h b' hb).hom.app W) ≫ (sumIso e' W).hom =
      (sumIso e ((P.levelFunctor h).obj W)).hom ≫ (cmp h c' hc).hom.app W := by
  subst ha hb hc
  have hp : h ≫ pair a' b' = pair (h ≫ a') (h ≫ b') := SegalGamma.hom_ext fun i ↦ by
    simp only [comp_apply, pair]
    cases h.toFun i <;> rfl
  have hF : (P.levelFunctor (pair (h ≫ a') (h ≫ b'))).obj W =
      (P.levelFunctor (pair a' b')).obj ((P.levelFunctor h).obj W) := by
    rw [← hp]
    exact Functor.congr_obj (congrArg Cat.Hom.toFunctor (P.diagram.map_comp h (pair a' b'))) W
  have key : pairMap ((cmp h a' rfl).hom.app W) ((cmp h b' rfl).hom.app W) ≫
      (pairLiftIso e' W).hom = (pairLiftIso e ((P.levelFunctor h).obj W)).hom ≫ eqToHom hF.symm := by
    refine level_two_ext ?_ ?_ <;>
      simp [pairMap, pairLiftIso, cmp, eqToHom_app, eqToHom_map]
  calc _ = (P.pr (sumMap 2)).map (pairMap ((cmp h a' rfl).hom.app W) ((cmp h b' rfl).hom.app W) ≫
          (pairLiftIso e' W).hom) ≫ (cmp _ _ e'.pair_fold).hom.app W :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Functor.map_comp _ _ _).symm)
    _ = (P.pr (sumMap 2)).map (pairLiftIso e ((P.levelFunctor h).obj W)).hom ≫
          ((cmp _ _ e.pair_fold).hom.app ((P.levelFunctor h).obj W) ≫
            (cmp h c' rfl).hom.app W) := by
        rw [key, Functor.map_comp, Category.assoc]
        simp [cmp, eqToHom_app, eqToHom_map]
    _ = _ := (Category.assoc _ _ _).symm

/-- The unit object: the lift of the empty family, folded. -/
noncomputable def unitObj (P : GammaCategory) : P.Underlying :=
  (P.pr (sumMap 0)).obj (lift fun i ↦ i.elim0)

/-- The unit is the image under the map sending every point to the base point. -/
noncomputable def baseIso (W : P.Level m) : P.unitObj ≅ (P.pr (base m)).obj W :=
  (P.pr (sumMap 0)).mapIso (liftIsoOf fun i ↦ i.elim0) ≪≫ (cmp _ _ toZero_comp_fold).app W

theorem baseIso_naturality {W W' : P.Level m} (φ : W ⟶ W') :
    (baseIso W).hom ≫ (P.pr (base m)).map φ = (baseIso W').hom :=
  calc _ = (P.pr (sumMap 0)).map (liftIsoOf fun i ↦ i.elim0).hom ≫
          (P.levelFunctor (toZero m) ⋙ P.pr (sumMap 0)).map φ ≫
            (cmp _ _ toZero_comp_fold).hom.app W' :=
        (Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) ((cmp _ _ toZero_comp_fold).hom.naturality φ).symm)
    _ = _ := by
        rw [Functor.comp_map, ← Category.assoc, ← Functor.map_comp]
        exact congrArg (fun f ↦ (P.pr (sumMap 0)).map f ≫ _) (level_hom_ext fun i ↦ i.elim0)

theorem baseIso_levelFunctor (h : SegalGamma.mk m ⟶ SegalGamma.mk k) (W : P.Level m) :
    (baseIso ((P.levelFunctor h).obj W)).hom ≫ (cmp h (base k) (comp_base h)).hom.app W =
      (baseIso W).hom := by
  have hF : (P.levelFunctor (toZero k)).obj ((P.levelFunctor h).obj W) =
      (P.levelFunctor (toZero m)).obj W := by
    rw [← comp_toZero h]
    exact (Functor.congr_obj (congrArg Cat.Hom.toFunctor
      (P.diagram.map_comp h (toZero k))) W).symm
  have key : (liftIsoOf (W := lift fun i ↦ i.elim0)
        (W' := (P.levelFunctor (toZero k)).obj ((P.levelFunctor h).obj W)) fun i ↦ i.elim0).hom ≫
      eqToHom hF = (liftIsoOf fun i ↦ i.elim0).hom := level_hom_ext fun i ↦ i.elim0
  refine (Category.assoc _ _ _).trans (Eq.trans ?_
    (congrArg (fun f ↦ (P.pr (sumMap 0)).map f ≫ _) key))
  rw [Functor.map_comp, Category.assoc]
  simp [cmp, eqToHom_app, eqToHom_map]
  rfl

/-- The associativity comparison of an object with decompositions `ab + c = a + bc`. -/
noncomputable def assocAt (h₁ : IsSum a b ab) (h₂ : IsSum b c bc) (h₃ : IsSum ab c abc)
    (h₄ : IsSum a bc abc) (W : P.Level m) :
    tensor (tensor ((P.pr a).obj W) ((P.pr b).obj W)) ((P.pr c).obj W) ≅
      tensor ((P.pr a).obj W) (tensor ((P.pr b).obj W) ((P.pr c).obj W)) :=
  tensorIso' (sumIso h₁ W) (Iso.refl _) ≪≫ sumIso h₃ W ≪≫
    (tensorIso' (Iso.refl _) (sumIso h₂ W) ≪≫ sumIso h₄ W).symm

theorem assocAt_eq_iff (h₁ : IsSum a b ab) (h₂ : IsSum b c bc) (h₃ : IsSum ab c abc)
    (h₄ : IsSum a bc abc) (W : P.Level m)
    (f : tensor (tensor ((P.pr a).obj W) ((P.pr b).obj W)) ((P.pr c).obj W) ⟶
      tensor ((P.pr a).obj W) (tensor ((P.pr b).obj W) ((P.pr c).obj W))) :
    f = (assocAt h₁ h₂ h₃ h₄ W).hom ↔
      f ≫ tensorMap (𝟙 _) (sumIso h₂ W).hom ≫ (sumIso h₄ W).hom =
        tensorMap (sumIso h₁ W).hom (𝟙 _) ≫ (sumIso h₃ W).hom := by
  rw [← cancel_mono ((tensorIso' (Iso.refl _) (sumIso h₂ W) ≪≫ sumIso h₄ W).hom)]
  simp only [assocAt, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, tensorIso'_hom, tensorIso'_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [← Category.assoc (tensorMap (𝟙 _) (sumIso h₂ W).inv), tensorMap_comp, Iso.inv_hom_id,
    Category.comp_id, tensorMap_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

/-- The image of a triple's lift under the first projection. -/
noncomputable def tripleIso₀ (x y z : P.Underlying) :
    (P.pr (proj 3 0)).obj (lift ![x, y, z]) ≅ x :=
  liftIso ![x, y, z] 0

/-- The image of a triple's lift under the second projection. -/
noncomputable def tripleIso₁ (x y z : P.Underlying) :
    (P.pr (proj 3 1)).obj (lift ![x, y, z]) ≅ y :=
  liftIso ![x, y, z] 1

/-- The image of a triple's lift under the third projection. -/
noncomputable def tripleIso₂ (x y z : P.Underlying) :
    (P.pr (proj 3 2)).obj (lift ![x, y, z]) ≅ z :=
  liftIso ![x, y, z] 2

/-- The morphism of `P⟨3⟩` with three prescribed images. -/
noncomputable def liftHom₃ {W W' : P.Level 3}
    (u : (P.pr (proj 3 0)).obj W ⟶ (P.pr (proj 3 0)).obj W')
    (v : (P.pr (proj 3 1)).obj W ⟶ (P.pr (proj 3 1)).obj W')
    (w : (P.pr (proj 3 2)).obj W ⟶ (P.pr (proj 3 2)).obj W') : W ⟶ W' :=
  liftHom (Fin.cons u (Fin.cons v (Fin.cons w fun i ↦ i.elim0)))

theorem pr_liftHom₃ {W W' : P.Level 3}
    (u : (P.pr (proj 3 0)).obj W ⟶ (P.pr (proj 3 0)).obj W')
    (v : (P.pr (proj 3 1)).obj W ⟶ (P.pr (proj 3 1)).obj W')
    (w : (P.pr (proj 3 2)).obj W ⟶ (P.pr (proj 3 2)).obj W') :
    (P.pr (proj 3 0)).map (liftHom₃ u v w) = u ∧ (P.pr (proj 3 1)).map (liftHom₃ u v w) = v ∧
      (P.pr (proj 3 2)).map (liftHom₃ u v w) = w :=
  ⟨pr_liftHom _ 0, pr_liftHom _ 1, pr_liftHom _ 2⟩

/-- The associator: the comparison of the two decompositions of a lift to `⟨3⟩`. -/
noncomputable def assocIso (x y z : P.Underlying) :
    tensor (tensor x y) z ≅ tensor x (tensor y z) :=
  tensorIso' (tensorIso' (tripleIso₀ x y z).symm (tripleIso₁ x y z).symm)
      (tripleIso₂ x y z).symm ≪≫
    assocAt isSum_first₂ isSum_last₂ isSum_first₂_last isSum_first_last₂ (lift ![x, y, z]) ≪≫
      tensorIso' (tripleIso₀ x y z) (tensorIso' (tripleIso₁ x y z) (tripleIso₂ x y z))

theorem assocAt_naturality (h₁ : IsSum a b ab) (h₂ : IsSum b c bc) (h₃ : IsSum ab c abc)
    (h₄ : IsSum a bc abc) {W W' : P.Level m} (φ : W ⟶ W') :
    tensorMap (tensorMap ((P.pr a).map φ) ((P.pr b).map φ)) ((P.pr c).map φ) ≫
        (assocAt h₁ h₂ h₃ h₄ W').hom =
      (assocAt h₁ h₂ h₃ h₄ W).hom ≫
        tensorMap ((P.pr a).map φ) (tensorMap ((P.pr b).map φ) ((P.pr c).map φ)) := by
  have e := ((assocAt_eq_iff h₁ h₂ h₃ h₄ W' _).1 rfl)
  have e' := ((assocAt_eq_iff h₁ h₂ h₃ h₄ W _).1 rfl)
  rw [← cancel_mono (tensorIso' (Iso.refl _) (sumIso h₂ W')).hom,
    ← cancel_mono (sumIso h₄ W').hom]
  simp only [Category.assoc, tensorIso'_hom, Iso.refl_hom]
  rw [e, ← Category.assoc, tensorMap_comp, sumIso_naturality, Category.comp_id]
  rw [← Category.assoc (tensorMap ((P.pr a).map φ) _), tensorMap_comp, sumIso_naturality,
    Category.comp_id]
  conv_rhs => rw [← Category.id_comp ((P.pr a).map φ), ← tensorMap_comp, Category.assoc,
    sumIso_naturality, ← Category.assoc (tensorMap _ _) (sumIso h₄ W).hom, ← Category.assoc, e',
    Category.assoc, ← sumIso_naturality, ← Category.assoc, tensorMap_comp, Category.id_comp]

theorem assocIso_pr (W : P.Level 3) :
    assocIso ((P.pr (proj 3 0)).obj W) ((P.pr (proj 3 1)).obj W) ((P.pr (proj 3 2)).obj W) =
      assocAt isSum_first₂ isSum_last₂ isSum_first₂_last isSum_first_last₂ W := by
  obtain ⟨h₀, h₁, h₂⟩ := pr_liftHom₃ (tripleIso₀ _ _ _).hom (tripleIso₁ _ _ _).hom
    (tripleIso₂ ((P.pr (proj 3 0)).obj W) ((P.pr (proj 3 1)).obj W) ((P.pr (proj 3 2)).obj W)).hom
  have := assocAt_naturality isSum_first₂ isSum_last₂ isSum_first₂_last isSum_first_last₂
    (liftHom₃ (W' := W) (tripleIso₀ _ _ _).hom (tripleIso₁ _ _ _).hom
      (tripleIso₂ ((P.pr (proj 3 0)).obj W) ((P.pr (proj 3 1)).obj W)
        ((P.pr (proj 3 2)).obj W)).hom)
  rw [h₀, h₁, h₂] at this
  apply Iso.ext
  simp only [assocIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Category.assoc]
  rw [← this, ← Category.assoc, tensorMap_comp, tensorMap_comp]
  simp [tensorMap_id]

/-- The associator is natural. -/
theorem assocIso_naturality {x x' y y' z z' : P.Underlying} (f : x ⟶ x') (g : y ⟶ y')
    (h : z ⟶ z') :
    tensorMap (tensorMap f g) h ≫ (assocIso x' y' z').hom =
      (assocIso x y z).hom ≫ tensorMap f (tensorMap g h) := by
  let u := (tripleIso₀ x y z).hom ≫ f ≫ (tripleIso₀ x' y' z').inv
  let v := (tripleIso₁ x y z).hom ≫ g ≫ (tripleIso₁ x' y' z').inv
  let w := (tripleIso₂ x y z).hom ≫ h ≫ (tripleIso₂ x' y' z').inv
  obtain ⟨h₀, h₁, h₂⟩ := pr_liftHom₃ u v w
  have := assocAt_naturality isSum_first₂ isSum_last₂ isSum_first₂_last isSum_first_last₂
    (liftHom₃ u v w)
  rw [h₀, h₁, h₂] at this
  simp only [assocIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Category.assoc]
  calc _ = tensorMap (tensorMap (tripleIso₀ x y z).inv (tripleIso₁ x y z).inv)
          (tripleIso₂ x y z).inv ≫ (tensorMap (tensorMap u v) w ≫
            (assocAt isSum_first₂ isSum_last₂ isSum_first₂_last isSum_first_last₂
              (lift ![x', y', z'])).hom) ≫
          tensorMap (tripleIso₀ x' y' z').hom
            (tensorMap (tripleIso₁ x' y' z').hom (tripleIso₂ x' y' z').hom) := by
        simp only [← Category.assoc, tensorMap_comp]
        simp [u, v, w]
    _ = _ := by
        rw [this]
        simp only [Category.assoc, tensorMap_comp]
        simp [u, v, w]

/-- The associator at the images of one object is its comparison. -/
theorem assocIso_eq (h₁ : IsSum a b ab) (h₂ : IsSum b c bc) (h₃ : IsSum ab c abc)
    (h₄ : IsSum a bc abc) (W : P.Level m) :
    (assocIso ((P.pr a).obj W) ((P.pr b).obj W) ((P.pr c).obj W)).hom ≫
        tensorMap (𝟙 _) (sumIso h₂ W).hom ≫ (sumIso h₄ W).hom =
      tensorMap (sumIso h₁ W).hom (𝟙 _) ≫ (sumIso h₃ W).hom := by
  obtain ⟨ea, eb, ec, eab, ebc, eabc⟩ := triple_comp h₁ h₂ h₃ h₄
  let V := (P.levelFunctor (triple a b c)).obj W
  let A := (cmp (P := P) _ _ ea).app W
  let B := (cmp (P := P) _ _ eb).app W
  let C := (cmp (P := P) _ _ ec).app W
  have base := (assocAt_eq_iff isSum_first₂ isSum_last₂ isSum_first₂_last isSum_first_last₂ V _).1
    (congrArg Iso.hom (assocIso_pr V))
  have s₁ := sumIso_levelFunctor isSum_first₂ _ ea eb eab h₁ W
  have s₂ := sumIso_levelFunctor isSum_last₂ _ eb ec ebc h₂ W
  have s₃ := sumIso_levelFunctor isSum_first₂_last _ eab ec eabc h₃ W
  have s₄ := sumIso_levelFunctor isSum_first_last₂ _ ea ebc eabc h₄ W
  rw [← cancel_epi (tensorIso' (tensorIso' A B) C).hom, tensorIso'_hom, tensorIso'_hom,
    ← Category.assoc, assocIso_naturality A.hom B.hom C.hom, Category.assoc, ← Category.assoc
    (tensorMap A.hom _), tensorMap_comp, ← Category.assoc (tensorMap _ C.hom), tensorMap_comp]
  simp only [Category.comp_id, A, B, C, Iso.app_hom, s₁, s₂]
  conv_lhs =>
    rw [← Category.id_comp ((cmp (P := P) _ _ ea).hom.app W), ← tensorMap_comp, Category.assoc, s₄]
  conv_rhs =>
    rw [← Category.id_comp ((cmp (P := P) _ _ ec).hom.app W), ← tensorMap_comp, Category.assoc, s₃]
  simp only [← Category.assoc]
  exact congrArg (· ≫ _) ((Category.assoc _ _ _).trans base)

theorem pentagon_pr (W : P.Level 4) {q₀₁ q₁₂ q₂₃ q₀₁₂ q₁₂₃ q : SegalGamma.mk 4 ⟶ SegalGamma.mk 1}
    (e₀₁ : IsSum (proj 4 0) (proj 4 1) q₀₁) (e₁₂ : IsSum (proj 4 1) (proj 4 2) q₁₂)
    (e₂₃ : IsSum (proj 4 2) (proj 4 3) q₂₃) (d₀₁₂ : IsSum q₀₁ (proj 4 2) q₀₁₂)
    (d₀₁₂' : IsSum (proj 4 0) q₁₂ q₀₁₂) (d₁₂₃ : IsSum q₁₂ (proj 4 3) q₁₂₃)
    (d₁₂₃' : IsSum (proj 4 1) q₂₃ q₁₂₃) (t₁ : IsSum q₀₁₂ (proj 4 3) q)
    (t₂ : IsSum (proj 4 0) q₁₂₃ q) (t₃ : IsSum q₀₁ q₂₃ q) :
    ∀ w x y z : P.Underlying, w = (P.pr (proj 4 0)).obj W → x = (P.pr (proj 4 1)).obj W →
      y = (P.pr (proj 4 2)).obj W → z = (P.pr (proj 4 3)).obj W →
    tensorMap (assocIso w x y).hom (𝟙 z) ≫ (assocIso w (tensor x y) z).hom ≫
        tensorMap (𝟙 w) (assocIso x y z).hom =
      (assocIso (tensor w x) y z).hom ≫ (assocIso w x (tensor y z)).hom := by
  rintro w x y z rfl rfl rfl rfl
  rw [← cancel_mono (tensorIso' (Iso.refl ((P.pr (proj 4 0)).obj W))
    (tensorIso' (Iso.refl ((P.pr (proj 4 1)).obj W)) (sumIso e₂₃ W) ≪≫ sumIso d₁₂₃' W) ≪≫
      sumIso t₂ W).hom]
  simp only [Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Category.assoc]
  conv_lhs =>
    rw [← Category.assoc (tensorMap (𝟙 ((P.pr (proj 4 0)).obj W)) (assocIso ((P.pr (proj 4 1)).obj W) ((P.pr (proj 4 2)).obj W) ((P.pr (proj 4 3)).obj W)).hom), tensorMap_comp,
      assocIso_eq e₁₂ e₂₃ d₁₂₃ d₁₂₃' W, ← tensorMap_comp, Category.assoc,
      ← Category.assoc (assocIso ((P.pr (proj 4 0)).obj W) (tensor ((P.pr (proj 4 1)).obj W) ((P.pr (proj 4 2)).obj W)) ((P.pr (proj 4 3)).obj W)).hom, ← assocIso_naturality, Category.assoc,
      assocIso_eq d₀₁₂' d₁₂₃ t₁ t₂ W, ← Category.assoc, ← Category.assoc, tensorMap_comp,
      tensorMap_comp, Category.assoc (assocIso _ _ _).hom, assocIso_eq e₀₁ e₁₂ d₀₁₂ d₀₁₂' W]
  conv_rhs =>
    rw [← Category.id_comp (𝟙 ((P.pr (proj 4 0)).obj W)), ← tensorMap_comp, Category.assoc,
      ← Category.assoc (assocIso ((P.pr (proj 4 0)).obj W) ((P.pr (proj 4 1)).obj W) (tensor ((P.pr (proj 4 2)).obj W) ((P.pr (proj 4 3)).obj W))).hom, ← assocIso_naturality, Category.assoc,
      assocIso_eq e₀₁ d₁₂₃' t₃ t₂ W, ← Category.assoc (tensorMap (tensorMap (𝟙 ((P.pr (proj 4 0)).obj W)) (𝟙 ((P.pr (proj 4 1)).obj W))) _),
      tensorMap_comp, tensorMap_id, Category.id_comp, Category.comp_id,
      ← Category.comp_id (sumIso e₀₁ W).hom, ← Category.id_comp (sumIso e₂₃ W).hom,
      ← tensorMap_comp, Category.assoc, ← tensorMap_id ((P.pr (proj 4 2)).obj W)
        ((P.pr (proj 4 3)).obj W), ← Category.assoc (assocIso (tensor ((P.pr (proj 4 0)).obj W) ((P.pr (proj 4 1)).obj W)) ((P.pr (proj 4 2)).obj W) ((P.pr (proj 4 3)).obj W)).hom,
      ← assocIso_naturality, Category.assoc, assocIso_eq d₀₁₂ e₂₃ t₁ t₃ W, ← Category.assoc,
      tensorMap_comp]
  simp

/-- The pentagon identity. -/
theorem pentagon_assocIso (w x y z : P.Underlying) :
    tensorMap (assocIso w x y).hom (𝟙 z) ≫ (assocIso w (tensor x y) z).hom ≫
        tensorMap (𝟙 w) (assocIso x y z).hom =
      (assocIso (tensor w x) y z).hom ≫ (assocIso w x (tensor y z)).hom := by
  have key := pentagon_pr (lift ![w, x, y, z])
    (q₀₁ := { toFun := ![some 0, some 0, none, none] })
    (q₁₂ := { toFun := ![none, some 0, some 0, none] })
    (q₂₃ := { toFun := ![none, none, some 0, some 0] })
    (q₀₁₂ := { toFun := ![some 0, some 0, some 0, none] })
    (q₁₂₃ := { toFun := ![none, some 0, some 0, some 0] }) (q := sumMap 4)
    (by unfold IsSum; decide) (by unfold IsSum; decide) (by unfold IsSum; decide)
    (by unfold IsSum; decide) (by unfold IsSum; decide) (by unfold IsSum; decide)
    (by unfold IsSum; decide) (by unfold IsSum; decide) (by unfold IsSum; decide)
    (by unfold IsSum; decide) _ _ _ _ rfl rfl rfl rfl
  let A : _ ≅ w := liftIso ![w, x, y, z] 0
  let B : _ ≅ x := liftIso ![w, x, y, z] 1
  let C : _ ≅ y := liftIso ![w, x, y, z] 2
  let D : _ ≅ z := liftIso ![w, x, y, z] 3
  rw [← cancel_epi (tensorIso' (tensorIso' (tensorIso' A B) C) D).hom]
  simp only [tensorIso'_hom]
  conv_lhs =>
    rw [← Category.assoc, tensorMap_comp, Category.comp_id, assocIso_naturality,
      ← Category.id_comp D.hom, ← tensorMap_comp, Category.assoc,
      ← Category.assoc (tensorMap (tensorMap A.hom (tensorMap B.hom C.hom)) D.hom),
      assocIso_naturality, Category.assoc, tensorMap_comp, Category.comp_id, assocIso_naturality,
      ← Category.id_comp A.hom, ← tensorMap_comp]
  conv_rhs =>
    rw [← Category.assoc, assocIso_naturality, Category.assoc, assocIso_naturality]
  simp only [← Category.assoc]
  simp only [Category.assoc] at key ⊢
  exact (congrArg (· ≫ tensorMap A.hom (tensorMap B.hom (tensorMap C.hom D.hom))) key |>.trans
    (Category.assoc _ _ _)) |> fun h ↦ by simpa only [Category.assoc] using h

/-- The image of the lift of one object under the projection. -/
noncomputable def singleIso (x : P.Underlying) : (P.pr (proj 1 0)).obj (lift ![x]) ≅ x :=
  liftIso ![x] 0

/-- The morphism of `P⟨1⟩` with a prescribed image. -/
noncomputable def liftHom₁ {W W' : P.Level 1}
    (u : (P.pr (proj 1 0)).obj W ⟶ (P.pr (proj 1 0)).obj W') : W ⟶ W' :=
  liftHom (Fin.cons u fun i ↦ i.elim0)

theorem pr_liftHom₁ {W W' : P.Level 1}
    (u : (P.pr (proj 1 0)).obj W ⟶ (P.pr (proj 1 0)).obj W') :
    (P.pr (proj 1 0)).map (liftHom₁ u) = u :=
  pr_liftHom _ 0

/-- The left unit comparison at an image of an object. -/
noncomputable def leftAt (a : SegalGamma.mk m ⟶ SegalGamma.mk 1) (W : P.Level m) :
    tensor P.unitObj ((P.pr a).obj W) ≅ (P.pr a).obj W :=
  tensorIso' (baseIso W) (Iso.refl _) ≪≫ sumIso (isSum_base_left a) W

/-- The right unit comparison at an image of an object. -/
noncomputable def rightAt (a : SegalGamma.mk m ⟶ SegalGamma.mk 1) (W : P.Level m) :
    tensor ((P.pr a).obj W) P.unitObj ≅ (P.pr a).obj W :=
  tensorIso' (Iso.refl _) (baseIso W) ≪≫ sumIso (isSum_base_right a) W

theorem leftAt_naturality (a : SegalGamma.mk m ⟶ SegalGamma.mk 1) {W W' : P.Level m}
    (φ : W ⟶ W') :
    tensorMap (𝟙 _) ((P.pr a).map φ) ≫ (leftAt a W').hom = (leftAt a W).hom ≫ (P.pr a).map φ := by
  simp only [leftAt, Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Category.assoc]
  rw [← sumIso_naturality, ← Category.assoc, tensorMap_comp, ← Category.assoc, tensorMap_comp,
    baseIso_naturality, Category.id_comp, Category.id_comp, Category.comp_id]

theorem rightAt_naturality (a : SegalGamma.mk m ⟶ SegalGamma.mk 1) {W W' : P.Level m}
    (φ : W ⟶ W') :
    tensorMap ((P.pr a).map φ) (𝟙 _) ≫ (rightAt a W').hom =
      (rightAt a W).hom ≫ (P.pr a).map φ := by
  simp only [rightAt, Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Category.assoc]
  rw [← sumIso_naturality, ← Category.assoc, tensorMap_comp, ← Category.assoc, tensorMap_comp,
    baseIso_naturality, Category.id_comp, Category.id_comp, Category.comp_id]

/-- The left unitor. -/
noncomputable def leftIso (x : P.Underlying) : tensor P.unitObj x ≅ x :=
  tensorIso' (Iso.refl _) (singleIso x).symm ≪≫ leftAt (proj 1 0) (lift ![x]) ≪≫ singleIso x

/-- The right unitor. -/
noncomputable def rightIso (x : P.Underlying) : tensor x P.unitObj ≅ x :=
  tensorIso' (singleIso x).symm (Iso.refl _) ≪≫ rightAt (proj 1 0) (lift ![x]) ≪≫ singleIso x

theorem leftIso_naturality {x y : P.Underlying} (f : x ⟶ y) :
    tensorMap (𝟙 _) f ≫ (leftIso y).hom = (leftIso x).hom ≫ f := by
  let u := (singleIso x).hom ≫ f ≫ (singleIso y).inv
  have h := leftAt_naturality (proj 1 0) (liftHom₁ u)
  rw [pr_liftHom₁] at h
  simp only [leftIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Iso.refl_hom, Category.assoc]
  calc _ = tensorMap (𝟙 _) (singleIso x).inv ≫
          (tensorMap (𝟙 _) u ≫ (leftAt (proj 1 0) (lift ![y])).hom) ≫ (singleIso y).hom := by
        simp only [← Category.assoc, tensorMap_comp]
        simp [u]
    _ = _ := by rw [h]; simp [u]

theorem rightIso_naturality {x y : P.Underlying} (f : x ⟶ y) :
    tensorMap f (𝟙 _) ≫ (rightIso y).hom = (rightIso x).hom ≫ f := by
  let u := (singleIso x).hom ≫ f ≫ (singleIso y).inv
  have h := rightAt_naturality (proj 1 0) (liftHom₁ u)
  rw [pr_liftHom₁] at h
  simp only [rightIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Iso.refl_hom, Category.assoc]
  calc _ = tensorMap (singleIso x).inv (𝟙 _) ≫
          (tensorMap u (𝟙 _) ≫ (rightAt (proj 1 0) (lift ![y])).hom) ≫ (singleIso y).hom := by
        simp only [← Category.assoc, tensorMap_comp]
        simp [u]
    _ = _ := by rw [h]; simp [u]

/-- The left unitor at an image of an object is the comparison there. -/
theorem leftIso_eq (a : SegalGamma.mk m ⟶ SegalGamma.mk 1) (W : P.Level m) :
    (leftIso ((P.pr a).obj W)).hom = (leftAt a W).hom := by
  let V := (P.levelFunctor a).obj W
  let A : (P.pr (proj 1 0)).obj V ≅ (P.pr a).obj W :=
    (cmp (P := P) a (proj 1 0) (comp_proj_one a)).app W
  have hV : (leftIso ((P.pr (proj 1 0)).obj V)).hom = (leftAt (proj 1 0) V).hom := by
    have h := leftAt_naturality (proj 1 0)
      (liftHom₁ (W := lift ![(P.pr (proj 1 0)).obj V]) (W' := V) (singleIso _).hom)
    rw [pr_liftHom₁] at h
    simp only [leftIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Iso.refl_hom]
    rw [← h, ← Category.assoc, tensorMap_comp, Iso.inv_hom_id, Category.comp_id, tensorMap_id,
      Category.id_comp]
  have hs := sumIso_levelFunctor (isSum_base_left (proj 1 0)) a (comp_base a) (comp_proj_one a)
    (comp_proj_one a) (isSum_base_left a) W
  rw [← cancel_epi (tensorIso' (Iso.refl P.unitObj) A).hom, tensorIso'_hom, Iso.refl_hom,
    leftIso_naturality, hV]
  simp only [leftAt, Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Category.assoc, A, Iso.app_hom]
  rw [← hs, ← Category.assoc, tensorMap_comp, ← Category.assoc, tensorMap_comp,
    baseIso_levelFunctor, Category.id_comp, Category.id_comp, Category.comp_id]

/-- The right unitor at an image of an object is the comparison there. -/
theorem rightIso_eq (a : SegalGamma.mk m ⟶ SegalGamma.mk 1) (W : P.Level m) :
    (rightIso ((P.pr a).obj W)).hom = (rightAt a W).hom := by
  let V := (P.levelFunctor a).obj W
  let A : (P.pr (proj 1 0)).obj V ≅ (P.pr a).obj W :=
    (cmp (P := P) a (proj 1 0) (comp_proj_one a)).app W
  have hV : (rightIso ((P.pr (proj 1 0)).obj V)).hom = (rightAt (proj 1 0) V).hom := by
    have h := rightAt_naturality (proj 1 0)
      (liftHom₁ (W := lift ![(P.pr (proj 1 0)).obj V]) (W' := V) (singleIso _).hom)
    rw [pr_liftHom₁] at h
    simp only [rightIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Iso.refl_hom]
    rw [← h, ← Category.assoc, tensorMap_comp, Iso.inv_hom_id, Category.comp_id, tensorMap_id,
      Category.id_comp]
  have hs := sumIso_levelFunctor (isSum_base_right (proj 1 0)) a (comp_proj_one a) (comp_base a)
    (comp_proj_one a) (isSum_base_right a) W
  rw [← cancel_epi (tensorIso' A (Iso.refl P.unitObj)).hom, tensorIso'_hom, Iso.refl_hom,
    rightIso_naturality, hV]
  simp only [rightAt, Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Category.assoc, A, Iso.app_hom]
  rw [← hs, ← Category.assoc, tensorMap_comp, ← Category.assoc, tensorMap_comp,
    baseIso_levelFunctor, Category.id_comp, Category.id_comp, Category.comp_id]

theorem triangle_pr {a b c : SegalGamma.mk m ⟶ SegalGamma.mk 1} (e : IsSum a b c)
    (W : P.Level m) :
    (assocIso ((P.pr a).obj W) P.unitObj ((P.pr b).obj W)).hom ≫
        tensorMap (𝟙 _) (leftIso ((P.pr b).obj W)).hom =
      tensorMap (rightIso ((P.pr a).obj W)).hom (𝟙 _) := by
  have h := assocIso_eq (isSum_base_right a) (isSum_base_left b) e e W
  have n := assocIso_naturality (𝟙 ((P.pr a).obj W)) (baseIso W).hom (𝟙 ((P.pr b).obj W))
  have h' := congrArg (tensorMap (tensorMap (𝟙 _) (baseIso W).hom) (𝟙 _) ≫ ·) h
  simp only [← Category.assoc, n, tensorMap_comp, Category.comp_id, cancel_mono] at h'
  rw [Category.assoc, tensorMap_comp, Category.id_comp] at h'
  rw [leftIso_eq, rightIso_eq]
  exact h'

/-- The triangle identity. -/
theorem triangle_assocIso (x y : P.Underlying) :
    (assocIso x P.unitObj y).hom ≫ tensorMap (𝟙 x) (leftIso y).hom =
      tensorMap (rightIso x).hom (𝟙 y) := by
  have h := triangle_pr isSum_two (lift ![x, y])
  let A := fstIso x y
  let B := sndIso x y
  rw [← cancel_epi (tensorIso' (tensorIso' A (Iso.refl P.unitObj)) B).hom]
  simp only [tensorIso'_hom, Iso.refl_hom]
  rw [← Category.assoc, assocIso_naturality, Category.assoc, tensorMap_comp, leftIso_naturality,
    tensorMap_comp, rightIso_naturality, Category.comp_id, Category.comp_id]
  calc _ = ((assocIso _ P.unitObj _).hom ≫
          tensorMap (𝟙 _) (leftIso ((P.pr (proj 2 1)).obj (lift ![x, y]))).hom) ≫
            tensorMap A.hom B.hom := by
        rw [Category.assoc, tensorMap_comp, Category.id_comp]
    _ = _ := by rw [h, tensorMap_comp, Category.id_comp]

/-- The exchange comparison of an object with a decomposition `c = a + b`. -/
noncomputable def swapAt (e : IsSum a b c) (W : P.Level m) :
    tensor ((P.pr a).obj W) ((P.pr b).obj W) ≅ tensor ((P.pr b).obj W) ((P.pr a).obj W) :=
  sumIso e W ≪≫ (sumIso e.symm W).symm

theorem swapAt_naturality (e : IsSum a b c) {W W' : P.Level m} (φ : W ⟶ W') :
    tensorMap ((P.pr a).map φ) ((P.pr b).map φ) ≫ (swapAt e W').hom =
      (swapAt e W).hom ≫ tensorMap ((P.pr b).map φ) ((P.pr a).map φ) := by
  rw [← cancel_mono (sumIso e.symm W').hom]
  simp only [swapAt, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [sumIso_naturality, sumIso_naturality, Iso.inv_hom_id_assoc]

/-- The braiding: the exchange of the two points of a lift to `⟨2⟩`. -/
noncomputable def braidIso (x y : P.Underlying) : tensor x y ≅ tensor y x :=
  tensorIso' (fstIso x y).symm (sndIso x y).symm ≪≫ swapAt isSum_two (lift ![x, y]) ≪≫
    tensorIso' (sndIso x y) (fstIso x y)

theorem braidIso_naturality {x x' y y' : P.Underlying} (f : x ⟶ x') (g : y ⟶ y') :
    tensorMap f g ≫ (braidIso x' y').hom = (braidIso x y).hom ≫ tensorMap g f := by
  let u := (fstIso x y).hom ≫ f ≫ (fstIso x' y').inv
  let v := (sndIso x y).hom ≫ g ≫ (sndIso x' y').inv
  have h := swapAt_naturality isSum_two (liftHom₂ u v)
  rw [pr_liftHom₂_zero, pr_liftHom₂_one] at h
  simp only [braidIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Category.assoc]
  calc _ = tensorMap (fstIso x y).inv (sndIso x y).inv ≫
          (tensorMap u v ≫ (swapAt isSum_two (lift ![x', y'])).hom) ≫
            tensorMap (sndIso x' y').hom (fstIso x' y').hom := by
        simp only [← Category.assoc, tensorMap_comp]
        simp [u, v]
    _ = _ := by
        rw [h]
        simp only [Category.assoc, tensorMap_comp]
        simp [u, v]

/-- The braiding at the images of one object is the exchange comparison. -/
theorem braidIso_eq (e : IsSum a b c) (W : P.Level m) :
    (braidIso ((P.pr a).obj W) ((P.pr b).obj W)).hom ≫ (sumIso e.symm W).hom =
      (sumIso e W).hom := by
  let V := (P.levelFunctor (pair a b)).obj W
  let A : (P.pr (proj 2 0)).obj V ≅ (P.pr a).obj W := (cmp (P := P) _ _ e.pair_proj_zero).app W
  let B : (P.pr (proj 2 1)).obj V ≅ (P.pr b).obj W := (cmp (P := P) _ _ e.pair_proj_one).app W
  have hV : (braidIso ((P.pr (proj 2 0)).obj V) ((P.pr (proj 2 1)).obj V)).hom =
      (swapAt isSum_two V).hom := by
    have h := swapAt_naturality isSum_two (liftHom₂
      (W := lift ![(P.pr (proj 2 0)).obj V, (P.pr (proj 2 1)).obj V]) (W' := V)
      (fstIso _ _).hom (sndIso _ _).hom)
    rw [pr_liftHom₂_zero, pr_liftHom₂_one] at h
    simp only [braidIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom]
    rw [← h, ← Category.assoc, tensorMap_comp, Iso.inv_hom_id, Iso.inv_hom_id, tensorMap_id,
      Category.id_comp]
  have s₁ := sumIso_levelFunctor isSum_two _ e.pair_proj_zero e.pair_proj_one e.pair_fold e W
  have s₂ := sumIso_levelFunctor isSum_two.symm _ e.pair_proj_one e.pair_proj_zero e.pair_fold
    e.symm W
  rw [← cancel_epi (tensorIso' A B).hom, tensorIso'_hom, ← Category.assoc, braidIso_naturality, hV,
    Category.assoc]
  simp only [A, B, Iso.app_hom]
  rw [s₁, s₂, ← Category.assoc]
  simp only [swapAt, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  exact congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc (sumIso isSum_two.symm V) _)

theorem braidIso_symm (x y : P.Underlying) :
    (braidIso x y).hom ≫ (braidIso y x).hom = 𝟙 _ := by
  let A := fstIso x y
  let B := sndIso x y
  have h : (braidIso ((P.pr (proj 2 0)).obj (lift ![x, y]))
      ((P.pr (proj 2 1)).obj (lift ![x, y]))).hom ≫ (braidIso _ _).hom = 𝟙 _ := by
    rw [← cancel_mono (sumIso isSum_two (lift ![x, y])).hom, Category.assoc,
      braidIso_eq isSum_two.symm, braidIso_eq isSum_two, Category.id_comp]
  rw [← cancel_epi (tensorIso' A B).hom, tensorIso'_hom, ← Category.assoc, braidIso_naturality,
    Category.assoc, braidIso_naturality, ← Category.assoc, h, Category.id_comp, Category.comp_id]

theorem hexagon_pr (W : P.Level 3) {q : SegalGamma.mk 3 ⟶ SegalGamma.mk 1}
    (e : IsSum (proj 3 2) (proj 3 0) q) (t : IsSum (proj 3 1) q (sumMap 3))
    (f : IsSum (proj 3 0) (proj 3 2) q) :
    let x := (P.pr (proj 3 0)).obj W
    let y := (P.pr (proj 3 1)).obj W
    let z := (P.pr (proj 3 2)).obj W
    (assocIso x y z).hom ≫ (braidIso x (tensor y z)).hom ≫ (assocIso y z x).hom =
      tensorMap (braidIso x y).hom (𝟙 z) ≫ (assocIso y x z).hom ≫
        tensorMap (𝟙 y) (braidIso x z).hom := by
  intro x y z
  rw [← cancel_mono (tensorIso' (Iso.refl ((P.pr (proj 3 1)).obj W)) (sumIso e W) ≪≫
    sumIso t W).hom]
  simp only [Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Category.assoc, x, y, z]
  conv_lhs =>
    rw [assocIso_eq isSum_last₂ e isSum_first_last₂.symm t W,
      ← Category.assoc (braidIso _ _).hom, ← braidIso_naturality, Category.assoc,
      braidIso_eq isSum_first_last₂ W, assocIso_eq isSum_first₂ isSum_last₂ isSum_first₂_last
      isSum_first_last₂ W]
  conv_rhs =>
    rw [← Category.assoc (tensorMap _ (braidIso _ _).hom), tensorMap_comp, Category.id_comp,
      braidIso_eq f W,
      assocIso_eq isSum_first₂.symm f isSum_first₂_last t W, ← Category.assoc, tensorMap_comp,
      Category.id_comp, braidIso_eq isSum_first₂ W]

/-- The first hexagon identity. -/
theorem hexagon_assocIso (x y z : P.Underlying) :
    (assocIso x y z).hom ≫ (braidIso x (tensor y z)).hom ≫ (assocIso y z x).hom =
      tensorMap (braidIso x y).hom (𝟙 z) ≫ (assocIso y x z).hom ≫
        tensorMap (𝟙 y) (braidIso x z).hom := by
  have h := hexagon_pr (lift ![x, y, z]) (q := { toFun := ![some 0, none, some 0] })
    (by unfold IsSum; decide) (by unfold IsSum; decide) (by unfold IsSum; decide)
  let A := tripleIso₀ x y z
  let B := tripleIso₁ x y z
  let C := tripleIso₂ x y z
  rw [← cancel_epi (tensorIso' (tensorIso' A B) C).hom]
  simp only [tensorIso'_hom]
  have l : tensorMap (tensorMap A.hom B.hom) C.hom ≫ (assocIso x y z).hom ≫
        (braidIso x (tensor y z)).hom ≫ (assocIso y z x).hom =
      ((assocIso _ _ _).hom ≫ (braidIso _ _).hom ≫ (assocIso _ _ _).hom) ≫
        tensorMap B.hom (tensorMap C.hom A.hom) := by
    rw [← Category.assoc, assocIso_naturality, Category.assoc, ← Category.assoc (tensorMap A.hom _),
      braidIso_naturality, Category.assoc, assocIso_naturality]
    simp only [Category.assoc]
  have r : tensorMap (tensorMap A.hom B.hom) C.hom ≫ tensorMap (braidIso x y).hom (𝟙 z) ≫
        (assocIso y x z).hom ≫ tensorMap (𝟙 y) (braidIso x z).hom =
      (tensorMap (braidIso _ _).hom (𝟙 _) ≫ (assocIso _ _ _).hom ≫
          tensorMap (𝟙 _) (braidIso _ _).hom) ≫ tensorMap B.hom (tensorMap C.hom A.hom) := by
    rw [← Category.assoc, tensorMap_comp, braidIso_naturality, Category.comp_id,
      ← Category.id_comp C.hom, ← tensorMap_comp, Category.assoc, ← Category.assoc
      (tensorMap (tensorMap B.hom A.hom) C.hom), assocIso_naturality, Category.assoc,
      tensorMap_comp, braidIso_naturality, Category.comp_id, ← Category.id_comp B.hom,
      ← tensorMap_comp]
    simp only [Category.assoc, Category.id_comp]
  dsimp only at h
  rw [l, r, h]

theorem hexagon_assocIso_inv (x y z : P.Underlying) :
    (assocIso x y z).inv ≫ (braidIso (tensor x y) z).hom ≫ (assocIso z x y).inv =
      tensorMap (𝟙 x) (braidIso y z).hom ≫ (assocIso x z y).inv ≫
        tensorMap (braidIso x z).hom (𝟙 y) := by
  have h := hexagon_assocIso z x y
  have hi : (assocIso z x y ≪≫ braidIso z (tensor x y) ≪≫ assocIso x y z) =
      (tensorIso' (braidIso z x) (Iso.refl y) ≪≫ assocIso x z y ≪≫
        tensorIso' (Iso.refl x) (braidIso z y)) := Iso.ext h
  have hb : ∀ a b : P.Underlying, (braidIso a b).inv = (braidIso b a).hom := fun a b ↦ by
    rw [← cancel_epi (braidIso a b).hom, Iso.hom_inv_id, braidIso_symm]
  have h' := congrArg Iso.inv hi
  simp only [Iso.trans_inv, tensorIso'_inv, Iso.refl_inv, hb, Category.assoc] at h'
  exact h'

noncomputable instance : MonoidalCategoryStruct P.Underlying where
  tensorObj := tensor
  tensorHom f g := tensorMap f g
  whiskerLeft x _ _ g := tensorMap (𝟙 x) g
  whiskerRight f y := tensorMap f (𝟙 y)
  tensorUnit := P.unitObj
  associator := assocIso
  leftUnitor := leftIso
  rightUnitor := rightIso

/-- The monoidal structure of the category underlying a diagram of categories over finite pointed
sets: the tensor product of a pair is its lift to `⟨2⟩`, folded; the unit is the lift to `⟨0⟩`,
folded, and the coherences compare the decompositions of lifts to `⟨3⟩`.


-/
noncomputable instance monoidalCategory : MonoidalCategory P.Underlying :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorMap_id)
    (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := tensorMap_comp)
    (associator_naturality := assocIso_naturality)
    (leftUnitor_naturality := leftIso_naturality)
    (rightUnitor_naturality := rightIso_naturality)
    (pentagon := pentagon_assocIso)
    (triangle := triangle_assocIso)

/-- The braiding of the category underlying a diagram of categories over finite pointed sets: it
comes from exchanging the two points of `⟨2⟩`.

-/
noncomputable instance symmetricCategory : SymmetricCategory P.Underlying where
  braiding := braidIso
  braiding_naturality_right x _ _ f := braidIso_naturality (𝟙 x) f
  braiding_naturality_left f z := braidIso_naturality f (𝟙 z)
  hexagon_forward := hexagon_assocIso
  hexagon_reverse := hexagon_assocIso_inv
  symmetry := braidIso_symm

end GammaCategory

end Canon
