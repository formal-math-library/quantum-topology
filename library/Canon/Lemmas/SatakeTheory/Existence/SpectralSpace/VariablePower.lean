import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.DiscreteRightFibration
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Powers with a variable exponent

For maps `p : N ⟶ S`, `a : S ⟶ A` and `q : W ⟶ A` of simplicial sets the power of `W` by `N` is a
simplicial set over `S`; its fibre over a vertex `s` is the simplicial set of maps from the fibre of
`N` at `s` to the fibre of `W` at `a s`.  It is described by families of simplices of `W`, so that
its simplices can be evaluated strictly.

## Main definitions

* `SatakeTheory.variablePower p a q`: the power, with its projection `SatakeTheory.variablePower.hom`.
* `SatakeTheory.variablePower.ev`: the evaluation at the simplices of `N`.
* `SatakeTheory.variablePower.lift`: the map to it given by a map out of a fibre product.

## Main results

* `SatakeTheory.variablePower.leftFibrations_hom`: the power of a left fibration by a discrete right
  fibration is a left fibration.
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat

noncomputable section

namespace SatakeTheory

variable {N S A W T : SSet.{u}} (p : N ⟶ S) (a : S ⟶ A) (q : W ⟶ A)

/-- A simplex of the power of `W` by `N`: a simplex of `S` with, for each simplex of `N` over one
of its restrictions, a simplex of `W` over the same simplex of `A`, compatible with restriction. -/
structure PowerSimplex (n : SimplexCategoryᵒᵖ) : Type u where
  /-- The simplex of the base. -/
  base : S.obj n
  /-- The value at a simplex of `N`. -/
  value {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (z : N.obj m) (h : p.app m z = S.map θ base) : W.obj m
  app_value {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (z : N.obj m) (h : p.app m z = S.map θ base) :
    q.app m (value θ z h) = a.app m (p.app m z)
  map_value {m m' : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (φ : m ⟶ m') (z : N.obj m)
    (h : p.app m z = S.map θ base) (h' : p.app m' (N.map φ z) = S.map (θ ≫ φ) base) :
    W.map φ (value θ z h) = value (θ ≫ φ) (N.map φ z) h'

namespace PowerSimplex

variable {p a q} {n m : SimplexCategoryᵒᵖ}

theorem ext_of {x y : PowerSimplex p a q n} (hb : x.base = y.base)
    (hv : ∀ {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (z : N.obj m) (h : p.app m z = S.map θ x.base)
      (h' : p.app m z = S.map θ y.base), x.value θ z h = y.value θ z h') : x = y := by
  obtain ⟨b, v, _, _⟩ := x
  obtain ⟨b', v', _, _⟩ := y
  obtain rfl : b = b' := hb
  obtain rfl : @v = @v' := by
    funext m θ z h
    exact hv θ z h h
  rfl

/-- The value depends only on the simplices. -/
theorem value_congr {x y : PowerSimplex p a q n} (hxy : x = y) {θ θ' : n ⟶ m} (hθ : θ = θ')
    {z z' : N.obj m} (hz : z = z') (h : p.app m z = S.map θ x.base)
    (h' : p.app m z' = S.map θ' y.base) : x.value θ z h = y.value θ' z' h' := by
  subst hxy hθ hz
  rfl

/-- Restriction of a simplex of the power. -/
def restrict (θ : n ⟶ m) (x : PowerSimplex p a q n) : PowerSimplex p a q m where
  base := S.map θ x.base
  value φ z h := x.value (θ ≫ φ) z (by rw [h, Functor.map_comp_apply])
  app_value φ z h := x.app_value _ _ _
  map_value φ ψ z h h' := by
    have e := x.map_value (θ ≫ φ) ψ z (by rw [h, Functor.map_comp_apply])
      (by rw [h', Category.assoc, Functor.map_comp_apply S θ])
    rw [e]
    congr 1

end PowerSimplex

/-- The *power of `W` by `N`* over `S`, with variable exponent: over a simplex of `S` its simplices
are the maps to `W` over `A` from the part of `N` over that simplex. -/
def variablePower : SSet.{u} where
  obj n := PowerSimplex p a q n
  map θ := ↾fun x => x.restrict θ
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun (x : PowerSimplex p a q n) => ?_
    refine PowerSimplex.ext_of (x := x.restrict (𝟙 n)) (y := x) ?_ fun θ z h h' => ?_
    · exact Functor.map_id_apply S n x.base
    · exact PowerSimplex.value_congr rfl (Category.id_comp θ) rfl _ _
  map_comp θ φ := by
    refine ConcreteCategory.hom_ext _ _ fun (x : PowerSimplex p a q _) => ?_
    refine PowerSimplex.ext_of (x := x.restrict (θ ≫ φ)) (y := (x.restrict θ).restrict φ) ?_
      fun ψ z h h' => ?_
    · exact Functor.map_comp_apply S θ φ x.base
    · exact PowerSimplex.value_congr rfl (Category.assoc _ _ _) rfl _ _

namespace variablePower

/-- The projection of the power to the base. -/
def hom : variablePower p a q ⟶ S where
  app n := ↾fun x : PowerSimplex p a q n => x.base

variable {p a q}

/-- The value of a simplex of the power at a simplex of `N` over the same simplex of the base. -/
def value {n : SimplexCategoryᵒᵖ} (x : (variablePower p a q).obj n) (z : N.obj n)
    (h : p.app n z = (hom p a q).app n x) : W.obj n :=
  PowerSimplex.value (p := p) (a := a) (q := q) x (𝟙 n) z
    (h.trans (Functor.map_id_apply S n _).symm)

theorem app_value {n : SimplexCategoryᵒᵖ} (x : (variablePower p a q).obj n) (z : N.obj n)
    (h : p.app n z = (hom p a q).app n x) : q.app n (value x z h) = a.app n (p.app n z) :=
  PowerSimplex.app_value (p := p) (a := a) (q := q) x _ _ _

/-- The value of a simplex at a simplex over one of its restrictions. -/
theorem value_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : (variablePower p a q).obj n)
    (z : N.obj m) (h : p.app m z = (hom p a q).app m ((variablePower p a q).map θ x)) :
    value ((variablePower p a q).map θ x) z h =
      PowerSimplex.value (p := p) (a := a) (q := q) x θ z h :=
  PowerSimplex.value_congr (p := p) (a := a) (q := q) rfl (Category.comp_id θ) rfl _ _

/-- Values are compatible with restriction. -/
theorem map_value {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : (variablePower p a q).obj n)
    (z : N.obj n) (h : p.app n z = (hom p a q).app n x)
    (h' : p.app m (N.map θ z) = (hom p a q).app m ((variablePower p a q).map θ x)) :
    W.map θ (value x z h) = value ((variablePower p a q).map θ x) (N.map θ z) h' := by
  rw [value_map]
  refine (PowerSimplex.map_value (p := p) (a := a) (q := q) x _ θ z _ ?_).trans
    (PowerSimplex.value_congr (p := p) (a := a) (q := q) rfl (Category.id_comp θ) rfl _ _)
  rw [Category.id_comp]
  exact h'

/-- Simplices of the power are equal when their bases and values are. -/
theorem ext_of {n : SimplexCategoryᵒᵖ} {x y : (variablePower p a q).obj n}
    (hb : (hom p a q).app n x = (hom p a q).app n y)
    (hv : ∀ {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (z : N.obj m)
      (h : p.app m z = (hom p a q).app m ((variablePower p a q).map θ x))
      (h' : p.app m z = (hom p a q).app m ((variablePower p a q).map θ y)),
      value ((variablePower p a q).map θ x) z h = value ((variablePower p a q).map θ y) z h') :
    x = y :=
  PowerSimplex.ext_of (p := p) (a := a) (q := q) hb fun θ z h h' =>
    (value_map θ x z h).symm.trans ((hv θ z h h').trans (value_map θ y z h'))

/-- The two simplices of a simplex of a fibre product have the same image. -/
theorem app_snd_pullback (t : T ⟶ S) (p : N ⟶ S) {n : SimplexCategoryᵒᵖ}
    (w : (pullback t p).obj n) :
    p.app n ((pullback.snd t p).app n w) = t.app n ((pullback.fst t p).app n w) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := t) (g := p)) n) w).symm

/-- The evaluation of the power at the simplices of `N`. -/
def ev (p : N ⟶ S) (a : S ⟶ A) (q : W ⟶ A) : pullback (hom p a q) p ⟶ W where
  app n := ↾fun w => value ((pullback.fst (hom p a q) p).app n w)
    ((pullback.snd (hom p a q) p).app n w) (app_snd_pullback _ _ w)
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    have h₁ := NatTrans.naturality_apply (pullback.fst (hom p a q) p) θ w
    have h₂ := NatTrans.naturality_apply (pullback.snd (hom p a q) p) θ w
    have h := app_snd_pullback (hom p a q) p ((pullback (hom p a q) p).map θ w)
    refine Eq.trans ?_ (map_value θ ((pullback.fst (hom p a q) p).app n w)
      ((pullback.snd (hom p a q) p).app n w) (app_snd_pullback _ _ w) (by rw [← h₁, ← h₂, h])).symm
    exact PowerSimplex.value_congr (p := p) (a := a) (q := q) h₁ rfl h₂ _ _

/-- The evaluation lies over `A`. -/
theorem ev_comp : ev p a q ≫ q = pullback.fst (hom p a q) p ≫ hom p a q ≫ a := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun w => ?_)
  exact (app_value ((pullback.fst (hom p a q) p).app n w) ((pullback.snd (hom p a q) p).app n w)
    (app_snd_pullback _ _ w)).trans (congrArg (a.app n) (app_snd_pullback _ _ w))

/-- A simplex of a fibre product from two simplices with the same image. -/
def pullbackPoint (t : T ⟶ S) (p : N ⟶ S) {n : SimplexCategoryᵒᵖ} (x : T.obj n) (z : N.obj n)
    (h : p.app n z = t.app n x) : (pullback t p).obj n :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm z)
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h])))

theorem fst_pullbackPoint (t : T ⟶ S) (p : N ⟶ S) {n : SimplexCategoryᵒᵖ} (x : T.obj n)
    (z : N.obj n) (h : p.app n z = t.app n x) :
    (pullback.fst t p).app n (pullbackPoint t p x z h) = x := by
  rw [pullbackPoint, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem snd_pullbackPoint (t : T ⟶ S) (p : N ⟶ S) {n : SimplexCategoryᵒᵖ} (x : T.obj n)
    (z : N.obj n) (h : p.app n z = t.app n x) :
    (pullback.snd t p).app n (pullbackPoint t p x z h) = z := by
  rw [pullbackPoint, ← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

theorem pullbackPoint_ext (t : T ⟶ S) (p : N ⟶ S) {n : SimplexCategoryᵒᵖ}
    {w w' : (pullback t p).obj n} (h₁ : (pullback.fst t p).app n w = (pullback.fst t p).app n w')
    (h₂ : (pullback.snd t p).app n w = (pullback.snd t p).app n w') : w = w' :=
  SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    (SSet.yonedaEquiv.injective (by
      rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]))
    (SSet.yonedaEquiv.injective (by
      rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply])))

/-- The simplex of the power that a map out of the fibre product gives at a simplex of `T`. -/
def liftSimplex (t : T ⟶ S) (g : pullback t p ⟶ W) (hg : g ≫ q = pullback.fst t p ≫ t ≫ a)
    {n : SimplexCategoryᵒᵖ} (x : T.obj n) : PowerSimplex p a q n where
  base := t.app n x
  value θ z h := g.app _ (pullbackPoint t p (T.map θ x) z
    (h.trans (NatTrans.naturality_apply t θ x).symm))
  app_value θ z h := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hg _) _).trans ?_
    refine congrArg (a.app _) ((congrArg (t.app _) (fst_pullbackPoint _ _ _ _ _)).trans ?_)
    exact (h.trans (NatTrans.naturality_apply t θ x).symm).symm
  map_value θ φ z h h' := by
    refine (NatTrans.naturality_apply g φ _).symm.trans (congrArg (g.app _) ?_)
    refine pullbackPoint_ext t p ?_ ?_
    · rw [NatTrans.naturality_apply, fst_pullbackPoint, fst_pullbackPoint,
        Functor.map_comp_apply]
    · rw [NatTrans.naturality_apply, snd_pullbackPoint, snd_pullbackPoint]

/-- The map to the power that a map out of the fibre product gives. -/
def lift (t : T ⟶ S) (g : pullback t p ⟶ W) (hg : g ≫ q = pullback.fst t p ≫ t ≫ a) :
    T ⟶ variablePower p a q where
  app n := ↾fun x => liftSimplex t g hg x
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine PowerSimplex.ext_of (x := liftSimplex t g hg (T.map θ x))
      (y := (liftSimplex t g hg x).restrict θ) ?_
      fun φ z h h' => congrArg (g.app _) (pullbackPoint_ext t p ?_ ?_)
    · exact NatTrans.naturality_apply t θ x
    · rw [fst_pullbackPoint, fst_pullbackPoint, Functor.map_comp_apply]
    · rw [snd_pullbackPoint, snd_pullbackPoint]

section Lift

variable (t : T ⟶ S) (g : pullback t p ⟶ W) (hg : g ≫ q = pullback.fst t p ≫ t ≫ a)

@[reassoc]
theorem lift_hom : lift t g hg ≫ hom p a q = t :=
  rfl

theorem value_lift {n : SimplexCategoryᵒᵖ} (x : T.obj n) (z : N.obj n)
    (h : p.app n z = t.app n x) :
    value ((lift t g hg).app n x) z h = g.app n (pullbackPoint t p x z h) := by
  refine congrArg (g.app n) (pullbackPoint_ext t p ?_ ?_)
  · rw [fst_pullbackPoint, fst_pullbackPoint, Functor.map_id_apply]
  · rw [snd_pullbackPoint, snd_pullbackPoint]

end Lift

/-- A simplex over a restriction of `s` that meets the last vertex extends uniquely to one over
`s`. -/
theorem existsUnique_of_last (hp : IsDiscreteRightFibration p) {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (s : S _⦋n⦌) (θ : op ⦋n⦌ ⟶ m) (hθ : θ.unop.toOrderHom (Fin.last _) = Fin.last n) (z : N.obj m)
    (h : p.app m z = S.map θ s) : ∃! x : N _⦋n⦌, p.app _ x = s ∧ N.map θ x = z := by
  have hv : p.app _ (vertexOf z (Fin.last _)) = vertexOf s (Fin.last n) := by
    rw [← vertexOf_app, h, vertexOf_map, hθ]
  obtain ⟨x, ⟨hx, hxv⟩, hu⟩ := hp n s _ hv
  refine ⟨x, ⟨hx, ?_⟩, fun x' hx' => hu x' ⟨hx'.1, ?_⟩⟩
  · induction m using Opposite.rec with | _ m =>
    induction m using SimplexCategory.rec with | _ m =>
    refine hp.eq_of_app_eq ?_ ?_
    · rw [NatTrans.naturality_apply, hx, h]
    · rw [vertexOf_map]
      exact (congrArg (vertexOf x) hθ).trans hxv
  · rw [← hx'.2, vertexOf_map]
    exact (congrArg (vertexOf x') hθ).symm

/-- A simplex of the standard simplex outside a horn at an index that is not the last one meets the
last vertex. -/
theorem last_of_notMem_horn {n : ℕ} {k : Fin (n + 2)} (hk : k < Fin.last (n + 1))
    {m : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ m)
    (hθ : SSet.stdSimplex.objEquiv.symm θ.unop ∉ (SSet.horn.{u} (n + 1) k).obj m) :
    θ.unop.toOrderHom (Fin.last _) = Fin.last (n + 1) := by
  rw [SSet.mem_horn_iff, not_not, Set.eq_univ_iff_forall] at hθ
  obtain ⟨j, hj⟩ | h := hθ (Fin.last _)
  · exact le_antisymm (Fin.le_last _)
      (hj.symm.le.trans (θ.unop.toOrderHom.monotone (Fin.le_last j)))
  · exact absurd h.symm hk.ne


/-- **The power of a left fibration by a discrete right fibration is a left fibration.** -/
theorem leftFibrations_hom (hp : IsDiscreteRightFibration p) (hq : SSet.leftFibrations q) :
    SSet.leftFibrations (hom p a q) := by
  classical
  rintro _ _ _ ⟨k, hk⟩
  refine ⟨fun {σ b} sq ↦ ?_⟩
  rename_i n
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  let Λ := SSet.horn.{u} (n + 1) k
  have hσ : ∀ {m : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ m)
      (h : SSet.stdSimplex.objEquiv.symm θ.unop ∈ Λ.obj m),
      (hom p a q).app m (σ.app m ⟨_, h⟩) = S.map θ s := fun θ h =>
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) (⟨_, h⟩ : (Λ : SSet.{u}).obj _)
  -- the lifts at the simplices of `N` over `s`
  have hl : ∀ x : N _⦋n + 1⦌, p.app _ x = s → ∃ l : W _⦋n + 1⦌, q.app _ l = a.app _ s ∧
      ∀ {m : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ m)
        (h : SSet.stdSimplex.objEquiv.symm θ.unop ∈ Λ.obj m)
        (h' : p.app m (N.map θ x) = (hom p a q).app m (σ.app m ⟨_, h⟩)),
        W.map θ l = value (σ.app m ⟨_, h⟩) (N.map θ x) h' := fun x hx => by
    have w : σ ≫ hom p a q = (Λ.ι ≫ SSet.yonedaEquiv.symm x) ≫ p := by
      rw [sq.w, Category.assoc, SSet.yonedaEquiv_symm_comp, hx]
    have sq' : CommSq (pullback.lift σ (Λ.ι ≫ SSet.yonedaEquiv.symm x) w ≫ ev p a q) Λ.ι q
        (SSet.yonedaEquiv.symm (a.app _ s)) := ⟨by
      rw [Category.assoc, ev_comp, pullback.lift_fst_assoc, ← Category.assoc, sq.w, Category.assoc,
        SSet.yonedaEquiv_symm_comp]⟩
    obtain ⟨⟨l, h₁, h₂⟩⟩ := ((hq _ ⟨k, hk⟩).sq_hasLift sq').exists_lift
    obtain ⟨l, rfl⟩ := SSet.yonedaEquiv.symm.surjective l
    rw [SSet.yonedaEquiv_symm_comp] at h₂
    refine ⟨l, SSet.yonedaEquiv.symm.injective h₂, fun {m} θ h h' => ?_⟩
    let v : (Λ : SSet.{u}).obj m := ⟨_, h⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) v).trans ?_
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst σ (Λ.ι ≫ SSet.yonedaEquiv.symm x) w) m) v
    have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd σ (Λ.ι ≫ SSet.yonedaEquiv.symm x) w) m) v
    exact PowerSimplex.value_congr (p := p) (a := a) (q := q) e₁ rfl e₂ _ _
  choose l hlq hlΛ using hl
  -- the simplex of `N` over `s` that restricts to a given one outside the horn
  have ht : ∀ {m : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ m) (z : N.obj m),
      p.app m z = S.map θ s → SSet.stdSimplex.objEquiv.symm θ.unop ∉ Λ.obj m →
      ∃! x : N _⦋n + 1⦌, p.app _ x = s ∧ N.map θ x = z := fun θ z h hθ =>
    existsUnique_of_last hp s θ (last_of_notMem_horn hk θ hθ) z h
  let f : ∀ {m : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ m) (z : N.obj m), p.app m z = S.map θ s →
      W.obj m := fun {m} θ z h =>
    if hθ : SSet.stdSimplex.objEquiv.symm θ.unop ∈ Λ.obj m then
      value (σ.app m ⟨_, hθ⟩) z (h.trans (hσ θ hθ).symm)
    else W.map θ (l (ht θ z h hθ).choose (ht θ z h hθ).choose_spec.1.1)
  -- the value at a restriction of a simplex over `s`
  have hf : ∀ {m : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ m) (z : N.obj m) (h : p.app m z = S.map θ s)
      (x : N _⦋n + 1⦌) (hx : p.app _ x = s), N.map θ x = z → f θ z h = W.map θ (l x hx) := by
    rintro m θ _ h x hx rfl
    by_cases hθ : SSet.stdSimplex.objEquiv.symm θ.unop ∈ Λ.obj m
    · exact (dif_pos hθ).trans (hlΛ x hx θ hθ _).symm
    · refine (dif_neg hθ).trans ?_
      have := (ht θ _ h hθ).unique (ht θ _ h hθ).choose_spec.1 ⟨hx, rfl⟩
      congr!
  -- restrictions of simplices of the horn
  have hΛ : ∀ {m m' : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ m) (φ : m ⟶ m')
      (h : SSet.stdSimplex.objEquiv.symm θ.unop ∈ Λ.obj m),
      SSet.stdSimplex.objEquiv.symm (θ ≫ φ).unop ∈ Λ.obj m' := fun θ φ h => Λ.map φ h
  have hσΛ : ∀ {m m' : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ m) (φ : m ⟶ m')
      (h : SSet.stdSimplex.objEquiv.symm θ.unop ∈ Λ.obj m),
      (variablePower p a q).map φ (σ.app m ⟨_, h⟩) = σ.app m' ⟨_, hΛ θ φ h⟩ := fun θ φ h =>
    (NatTrans.naturality_apply σ φ (⟨_, h⟩ : (Λ : SSet.{u}).obj _)).symm
  let X : PowerSimplex p a q (op ⦋n + 1⦌) :=
    { base := s
      value := f
      app_value := fun {m} θ z h => by
        by_cases hθ : SSet.stdSimplex.objEquiv.symm θ.unop ∈ Λ.obj m
        · refine (congrArg (q.app m) (dif_pos hθ)).trans (app_value _ _ _)
        · obtain ⟨x, ⟨hx, rfl⟩, -⟩ := ht θ z h hθ
          rw [hf θ _ h x hx rfl, NatTrans.naturality_apply, hlq, h, NatTrans.naturality_apply]
      map_value := fun {m m'} θ φ z h h' => by
        by_cases hθ : SSet.stdSimplex.objEquiv.symm θ.unop ∈ Λ.obj m
        · refine (congrArg (W.map φ) (dif_pos hθ)).trans (Eq.trans ?_ (dif_pos (hΛ θ φ hθ)).symm)
          refine (map_value φ _ z _ ?_).trans (PowerSimplex.value_congr (p := p) (a := a) (q := q)
            (hσΛ θ φ hθ) rfl rfl _ _)
          rw [hσΛ θ φ hθ, h', hσ _ (hΛ θ φ hθ)]
        · obtain ⟨x, ⟨hx, rfl⟩, -⟩ := ht θ z h hθ
          rw [hf θ _ h x hx rfl, hf (θ ≫ φ) _ h' x hx (Functor.map_comp_apply N θ φ x),
            Functor.map_comp_apply] }
  refine ⟨⟨⟨SSet.yonedaEquiv.symm X, ?_, ?_⟩⟩⟩
  · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun v => ?_)
    obtain ⟨v, hv⟩ := v
    obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective v
    refine PowerSimplex.ext_of (x := X.restrict θ.op) (y := σ.app m ⟨_, hv⟩)
      (hσ θ.op hv).symm fun φ z h h' => ?_
    refine (dif_pos (hΛ θ.op φ hv)).trans ?_
    refine Eq.trans ?_ (value_map φ (σ.app m ⟨_, hv⟩) z h')
    exact PowerSimplex.value_congr (p := p) (a := a) (q := q) (hσΛ θ.op φ hv).symm rfl rfl _ _
  · exact SSet.yonedaEquiv_symm_comp _ _

end variablePower

/-- Discrete right fibrations are stable under base change. -/
theorem isDiscreteRightFibration_pullback_fst {p : N ⟶ S} (hp : IsDiscreteRightFibration p)
    (t : T ⟶ S) : IsDiscreteRightFibration (pullback.fst t p) := by
  intro n τ x hx
  have hx' : p.app _ ((pullback.snd t p).app _ x) = vertexOf (t.app _ τ) (Fin.last n) := by
    rw [vertexOf_app, ← hx, variablePower.app_snd_pullback]
  obtain ⟨z, ⟨hz, hzv⟩, hu⟩ := hp n _ _ hx'
  refine ⟨variablePower.pullbackPoint t p τ z hz, ⟨variablePower.fst_pullbackPoint _ _ _ _ _,
    variablePower.pullbackPoint_ext t p ?_ ?_⟩,
    fun y hy => variablePower.pullbackPoint_ext t p ?_ ?_⟩
  · rw [← vertexOf_app, variablePower.fst_pullbackPoint, hx]
  · rw [← vertexOf_app, variablePower.snd_pullbackPoint, hzv]
  · rw [hy.1, variablePower.fst_pullbackPoint]
  · rw [variablePower.snd_pullbackPoint]
    refine hu _ ⟨?_, by rw [vertexOf_app, hy.2]⟩
    rw [variablePower.app_snd_pullback, hy.1]

end SatakeTheory
