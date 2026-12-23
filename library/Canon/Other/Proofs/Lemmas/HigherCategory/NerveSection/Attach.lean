import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Gluing sections of relative nerves

Sections over the pieces of a cover of a subcomplex glue when their values agree. So a section on
a subcomplex extends over attached cells, and over one cell whose new simplices all end at one
object it extends by a map into the value there.

## Main results

* `Canon.NerveSection.exists_of_cover`
* `Canon.NerveSection.exists_attach`
* `Canon.NerveSection.exists_of_stages`
* `Canon.NerveSection.exists_of_map`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- Values of a section at equal simplices are equal. -/
theorem app_congr_heq (s : NerveSection p F) {m : SimplexCategoryᵒᵖ} {x y : X.obj m} (h : x = y) :
    HEq (s.app x) (s.app y) := by
  subst h
  rfl

/-- The restriction condition only sees the simplices and the values. -/
theorem compat_of_heq {Y : SSet.{0}} {φ : Y ⟶ X} (t : NerveSection (φ ≫ p) F)
    {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') {x : X.obj m} {y : Y.obj m} (h : φ.app m y = x)
    {a : (F.obj (chain p x).right).obj m} {b : (F.obj (chain p (X.map g x)).right).obj m'}
    (ha : HEq a (t.app y)) (hb : HEq b (t.app (Y.map g y))) :
    (F.map (lastHom p g x)).app m' b = (F.obj (chain p x).right).map g a := by
  subst h
  obtain rfl := eq_of_heq ha
  have key : ∀ (x' : X.obj m') (hx : x' = φ.app m' (Y.map g y))
      (b : (F.obj (chain p x').right).obj m') (_ : HEq b (t.app (Y.map g y)))
      (l : (chain p x').right ⟶ (chain p (φ.app m y)).right)
      (_ : l = eqToHom (congrArg (fun z ↦ (chain p z).right) hx) ≫ lastHom (φ ≫ p) g y),
      (F.map l).app m' b = (F.obj _).map g (t.app y) := by
    rintro x' rfl b hb l rfl
    obtain rfl := eq_of_heq hb
    refine Eq.trans ?_ (t.compat g y)
    exact congrArg (fun l ↦ (F.map l).app m' (t.app (Y.map g y))) (Category.id_comp _)
  refine key _ (NatTrans.naturality_apply φ g y).symm b hb _ ?_
  exact ((eqToHom_trans_assoc _ _ _).trans rfl).symm

/-- Sections over the pieces of a cover of a subcomplex which agree where the pieces meet glue to
one on the subcomplex. -/
theorem exists_of_cover {κ : Type*} {Y : κ → SSet.{0}} (φ : ∀ i, Y i ⟶ X) {Q : X.Subcomplex}
    (hQ : ∀ i {m : SimplexCategoryᵒᵖ} (y : (Y i).obj m), (φ i).app m y ∈ Q.obj m)
    (hcover : ∀ {m : SimplexCategoryᵒᵖ}, ∀ x ∈ Q.obj m, ∃ i y, (φ i).app m y = x)
    (t : ∀ i, NerveSection (φ i ≫ p) F)
    (hagree : ∀ i k {m : SimplexCategoryᵒᵖ} (y : (Y i).obj m) (y' : (Y k).obj m),
      (φ i).app m y = (φ k).app m y' → HEq ((t i).app y) ((t k).app y')) :
    ∃ s : NerveSection (Q.ι ≫ p) F,
      ∀ i {m : SimplexCategoryᵒᵖ} (y : (Y i).obj m), s.app ⟨_, hQ i y⟩ = (t i).app y := by
  classical
  choose ι γ hγ using fun (m : SimplexCategoryᵒᵖ) (x : X.obj m) (hx : x ∈ Q.obj m) ↦ hcover x hx
  let v : ∀ {m : SimplexCategoryᵒᵖ} (x : (Q : SSet).obj m),
      (F.obj (chain p x.1).right).obj m := fun {m} x ↦
    cast (congrArg (fun z ↦ (F.obj (chain p z).right).obj m) (hγ m x.1 x.2))
      ((t (ι m x.1 x.2)).app (γ m x.1 x.2))
  have hv : ∀ i {m : SimplexCategoryᵒᵖ} (y : (Y i).obj m) (x : (Q : SSet).obj m),
      (φ i).app m y = x.1 → HEq (v x) ((t i).app y) := fun i {m} y x e ↦
    (cast_heq _ _).trans (hagree _ _ _ _ ((hγ m x.1 x.2).trans e.symm))
  refine ⟨⟨fun {m} x ↦ v x, fun {m m'} g x ↦ ?_⟩, fun i {m} y ↦ eq_of_heq (hv i y _ rfl)⟩
  exact compat_of_heq (t _) g (hγ m x.1 x.2) (hv _ _ x (hγ m x.1 x.2))
    (hv _ _ ((Q : SSet).map g x) ((NatTrans.naturality_apply (φ _) g _).trans
      (congrArg (X.map g) (hγ m x.1 x.2))))

/-- A section on a subcomplex extends over cells whose sections agree with it, when different
points of the cells go to different simplices outside the subcomplex. -/
theorem exists_attach {κ : Type*} {Y : κ → SSet.{0}} (φ : ∀ i, Y i ⟶ X) {P Q : X.Subcomplex}
    (hPQ : P ≤ Q) (hQ : ∀ i {m : SimplexCategoryᵒᵖ} (y : (Y i).obj m), (φ i).app m y ∈ Q.obj m)
    (hcover : ∀ {m : SimplexCategoryᵒᵖ}, ∀ x ∈ Q.obj m, x ∈ P.obj m ∨ ∃ i y, (φ i).app m y = x)
    (s : NerveSection (P.ι ≫ p) F) (t : ∀ i, NerveSection (φ i ≫ p) F)
    (hs : ∀ i {m : SimplexCategoryᵒᵖ} (y : (Y i).obj m) (h : (φ i).app m y ∈ P.obj m),
      (t i).app y = s.app ⟨_, h⟩)
    (hinj : ∀ i k {m : SimplexCategoryᵒᵖ} (y : (Y i).obj m) (y' : (Y k).obj m),
      (φ i).app m y = (φ k).app m y' → (φ i).app m y ∉ P.obj m →
        (⟨i, y⟩ : Σ i, (Y i).obj m) = ⟨k, y'⟩) :
    ∃ s' : NerveSection (Q.ι ≫ p) F,
      (∀ {m : SimplexCategoryᵒᵖ} (x : (P : SSet).obj m),
        s'.app ⟨x.1, hPQ m x.2⟩ = s.app x) ∧
      ∀ i {m : SimplexCategoryᵒᵖ} (y : (Y i).obj m), s'.app ⟨_, hQ i y⟩ = (t i).app y := by
  let Z : Option κ → SSet.{0} := fun o ↦ Option.rec (P : SSet) Y o
  let ψ : ∀ o, Z o ⟶ X := fun o ↦ Option.rec P.ι φ o
  let r : ∀ o, NerveSection (ψ o ≫ p) F := fun o ↦ Option.rec s t o
  have hP : ∀ {m : SimplexCategoryᵒᵖ} (x : (P : SSet).obj m) i (y : (Y i).obj m),
      (φ i).app m y = x.1 → HEq (s.app x) ((t i).app y) := fun x i y e ↦ by
    rw [hs i y (e ▸ x.2)]
    exact app_congr_heq s (Subtype.ext e.symm)
  obtain ⟨s', hs'⟩ := exists_of_cover (p := p) (F := F) ψ (Q := Q)
    (fun o {m} y ↦ match o, y with
      | none, y => hPQ m y.2
      | some i, y => hQ i y)
    (fun {m} x hx ↦ (hcover x hx).elim (fun h ↦ ⟨none, ⟨x, h⟩, rfl⟩)
      fun ⟨i, y, e⟩ ↦ ⟨some i, y, e⟩)
    r (fun o o' {m} y y' e ↦ match o, o', y, y', e with
      | none, none, y, y', e => app_congr_heq s (Subtype.ext e)
      | none, some k, y, y', e => hP y k y' e.symm
      | some i, none, y, y', e => (hP y' i y e).symm
      | some i, some k, y, y', e => by
        by_cases h : (φ i).app m y ∈ P.obj m
        · exact (hP ⟨_, h⟩ i y rfl).symm.trans (hP ⟨_, h⟩ k y' e.symm)
        · obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 (hinj i k y y' e h)
          exact app_congr_heq (t i) (eq_of_heq hy))
  exact ⟨s', fun {_} x ↦ hs' none x, fun i {_} y ↦ hs' (some i) y⟩

/-- A section on a subcomplex extends to a union of increasing subcomplexes when it extends from
each of them to the next, keeping a property. -/
theorem exists_of_stages (P : ℕ → X.Subcomplex) (hP : ∀ n, P n ≤ P (n + 1)) {Q : X.Subcomplex}
    (hPQ : ∀ n, P n ≤ Q)
    (hcover : ∀ {m : SimplexCategoryᵒᵖ}, ∀ x ∈ Q.obj m, ∃ n, x ∈ (P n).obj m)
    (Φ : ∀ n, NerveSection ((P n).ι ≫ p) F → Prop) (s₀ : NerveSection ((P 0).ι ≫ p) F)
    (h₀ : Φ 0 s₀)
    (step : ∀ n (s : NerveSection ((P n).ι ≫ p) F), Φ n s →
      ∃ s' : NerveSection ((P (n + 1)).ι ≫ p) F, Φ (n + 1) s' ∧
        ∀ {m : SimplexCategoryᵒᵖ} (x : (P n : SSet).obj m),
          s'.app ⟨x.1, hP n m x.2⟩ = s.app x) :
    ∃ s : NerveSection (Q.ι ≫ p) F,
      (∀ {m : SimplexCategoryᵒᵖ} (x : (P 0 : SSet).obj m),
        s.app ⟨x.1, hPQ 0 m x.2⟩ = s₀.app x) ∧
      ∀ n, ∃ t : NerveSection ((P n).ι ≫ p) F, Φ n t ∧
        ∀ {m : SimplexCategoryᵒᵖ} (x : (P n : SSet).obj m),
          s.app ⟨x.1, hPQ n m x.2⟩ = t.app x := by
  choose next hnext hnext' using step
  let T : ∀ n, {t : NerveSection ((P n).ι ≫ p) F // Φ n t} := fun n ↦
    n.rec ⟨s₀, h₀⟩ fun n t ↦ ⟨next n t.1 t.2, hnext n t.1 t.2⟩
  have hle : ∀ n d, P n ≤ P (n + d) := fun n d ↦ by
    induction d with
    | zero => exact le_rfl
    | succ d hd => exact hd.trans (hP _)
  have key : ∀ n d {m : SimplexCategoryᵒᵖ} (x : (P n : SSet).obj m),
      (T (n + d)).1.app ⟨x.1, hle n d m x.2⟩ = (T n).1.app x := fun n d {m} x ↦ by
    induction d with
    | zero => rfl
    | succ d hd => exact (hnext' (n + d) _ _ ⟨x.1, hle n d m x.2⟩).trans hd
  have h : ∀ n k {m : SimplexCategoryᵒᵖ} (x : (P n : SSet).obj m) (y : (P k : SSet).obj m),
      x.1 = y.1 → HEq ((T n).1.app x) ((T k).1.app y) := fun n k {m} x y e ↦ by
    have same : ∀ a b, a = b → ∀ (xa : (P a : SSet).obj m) (xb : (P b : SSet).obj m),
        xa.1 = xb.1 → HEq ((T a).1.app xa) ((T b).1.app xb) := by
      rintro a _ rfl xa xb e
      exact app_congr_heq _ (Subtype.ext e)
    exact ((heq_of_eq (key n k x)).symm.trans (same _ _ (Nat.add_comm n k) _ _ e)).trans
      (heq_of_eq (key k n y))
  obtain ⟨s, hs⟩ := exists_of_cover (p := p) (F := F) (fun n ↦ (P n).ι) (Q := Q)
    (fun n {m} y ↦ hPQ n m y.2) (fun {m} x hx ↦ (hcover x hx).elim fun n h ↦ ⟨n, ⟨x, h⟩, rfl⟩)
    (fun n ↦ (T n).1) (fun n k {m} y y' e ↦ h n k y y' e)
  exact ⟨s, fun {_} x ↦ hs 0 x, fun n ↦ ⟨(T n).1, (T n).2, fun {_} x ↦ hs n x⟩⟩

/-- A section on a subcomplex outside which the simplices end at an object `c` extends when its
pushforward to `c` extends to a map into the value at `c`. -/
theorem exists_of_map {Y : SSet.{0}} {q : Y ⟶ nerve I} {S : Y.Subcomplex}
    (s : NerveSection (S.ι ≫ q) F) {c : I}
    (α : ∀ {m : SimplexCategoryᵒᵖ} (y : Y.obj m), (chain q y).right ⟶ c)
    (hα : ∀ {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (y : Y.obj m),
      α (Y.map g y) = lastHom q g y ≫ α y)
    (hiso : ∀ {m : SimplexCategoryᵒᵖ} (y : Y.obj m), y ∉ S.obj m →
      ∃ e : (chain q y).right = c, α y = eqToHom e)
    (g : SSet.uliftFunctor.{u, 0}.obj Y ⟶ F.obj c)
    (hg : ∀ {m : SimplexCategoryᵒᵖ} (y : (S : SSet).obj m),
      g.app m ⟨y.1⟩ = (F.map (α y.1)).app m (s.app y)) :
    ∃ t : NerveSection q F, (∀ {m : SimplexCategoryᵒᵖ} (y : (S : SSet).obj m),
        t.app y.1 = s.app y) ∧
      ∀ {m : SimplexCategoryᵒᵖ} (y : Y.obj m), (F.map (α y)).app m (t.app y) = g.app m ⟨y⟩ := by
  classical
  let v : ∀ {m : SimplexCategoryᵒᵖ} (y : Y.obj m), (F.obj (chain q y).right).obj m :=
    fun {m} y ↦ if h : y ∈ S.obj m then s.app ⟨y, h⟩
      else (F.map (eqToHom (hiso y h).1.symm)).app m (g.app m ⟨y⟩)
  have hvS : ∀ {m : SimplexCategoryᵒᵖ} (y : Y.obj m) (h : y ∈ S.obj m),
      v y = s.app ⟨y, h⟩ := fun y h ↦ dif_pos h
  have hv : ∀ {m : SimplexCategoryᵒᵖ} (y : Y.obj m),
      (F.map (α y)).app m (v y) = g.app m ⟨y⟩ := fun {m} y ↦ by
    by_cases h : y ∈ S.obj m
    · rw [hvS y h]
      exact (hg ⟨y, h⟩).symm
    · obtain ⟨e, he⟩ := hiso y h
      rw [he, show v y = _ from dif_neg h]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) m) _).symm.trans ?_
      rw [eqToHom_trans, eqToHom_refl, F.map_id]
      rfl
  refine ⟨⟨fun {m} y ↦ v y, fun {m m'} a y ↦ ?_⟩, fun y ↦ dif_pos y.2, fun y ↦ hv y⟩
  by_cases h : y ∈ S.obj m
  · have h' : Y.map a y ∈ S.obj m' := S.map a h
    rw [hvS y h, hvS _ h']
    exact s.compat a ⟨y, h⟩
  · obtain ⟨e, he⟩ := hiso y h
    have : IsIso (α y) := he ▸ inferInstance
    refine ((((F.mapIso (asIso (α y))).app m').toEquiv).injective ?_)
    show (F.map (α y)).app m' ((F.map (lastHom q a y)).app m' (v (Y.map a y))) =
      (F.map (α y)).app m' ((F.obj _).map a (v y))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) m') _).symm.trans ?_
    rw [← hα a y, hv (Y.map a y), NatTrans.naturality_apply, hv y]
    exact NatTrans.naturality_apply g a (⟨y⟩ : (SSet.uliftFunctor.{u, 0}.obj Y).obj m)

end Canon.NerveSection
