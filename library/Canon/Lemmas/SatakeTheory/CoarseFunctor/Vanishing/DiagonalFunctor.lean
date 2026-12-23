import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Coherence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.DiagonalDerivations
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# The class of the diagonal of a curve under a bifunctor

Let `B` be a functor in two variables, contravariant in the first one, with values in modules, let
`N a` be a sequence of objects and `x X` a family of elements of the values `B X X` that is natural
in `X`, like the units of an adjunction. As `a` goes to `-∞` the elements `x (N a)` define an
element of the colimit of the values `B (N a) Q` for every cocone `Q` of the sequence. A map that
acts on the sequence and on `Q` acts on this element alike through both variables.

If `N a` are the sections with poles of order at most `a` at the ends of an affine curve and `Q` is
their union, this element is zero.

## Main results

* `SatakeTheory.CoarseFunctor.exists_map_diagonal_eq_zero`: the elements `x (N (-n))` become zero in
  `B (N (-n)) (N n)` for some `n`.
-/

universe v

open CategoryTheory Limits Opposite

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The predecessor of an integer. -/
abbrev predFunctor : ℤ ⥤ ℤ where
  obj a := a - 1
  map g := homOfLE (sub_le_sub_right (leOfHom g) 1)

variable {D : Type*} [Category D] {E : Type v} [Ring E] (B : Dᵒᵖ ⥤ D ⥤ ModuleCat.{v} E) (N : ℤ ⥤ D)

/-- The colimit of the functors `B (N a)` as `a` goes to `-∞`. -/
abbrev leftColimit : D ⥤ ModuleCat.{v} E :=
  colimit (N.op ⋙ B)

/-- The map from a term to the colimit. -/
abbrev toLeftColimit (a : ℤ) : B.obj (op (N.obj a)) ⟶ leftColimit B N :=
  colimit.ι (N.op ⋙ B) (op a)

theorem map_toLeftColimit {a b : ℤ} (g : a ⟶ b) :
    B.map (N.map g).op ≫ toLeftColimit B N a = toLeftColimit B N b :=
  colimit.w (N.op ⋙ B) g.op

instance [Preadditive D] [∀ X, (B.obj X).Additive] : (leftColimit B N).Additive where
  map_add {Y Y' f g} := by
    refine (isColimitOfPreserves ((evaluation _ _).obj Y) (colimit.isColimit (N.op ⋙ B))).hom_ext
      fun a => ?_
    change (toLeftColimit B N a.unop).app Y ≫ _ = (toLeftColimit B N a.unop).app Y ≫ _
    rw [← NatTrans.naturality, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp,
      NatTrans.naturality, NatTrans.naturality]

variable {B N} in
/-- An element that is zero in the colimit is zero at a finite stage. -/
theorem exists_map_eq_zero {a : ℤ} {Q : D} {y : (B.obj (op (N.obj a))).obj Q}
    (hy : (toLeftColimit B N a).app Q y = 0) :
    ∃ (b : ℤ) (g : b ⟶ a), (B.map (N.map g).op).app Q y = 0 := by
  have := preservesFilteredColimitsOfSize_shrink.{0, v, 0, v} (forget (ModuleCat.{v} E))
  obtain ⟨b, g, g', h⟩ := Concrete.isColimit_exists_of_rep_eq
    ((N.op ⋙ B) ⋙ (evaluation _ _).obj Q) (i := op a) (j := op a)
    (isColimitOfPreserves ((evaluation _ _).obj Q) (colimit.isColimit (N.op ⋙ B))) y 0
    (hy.trans (map_zero _).symm)
  exact ⟨b.unop, g.unop, h.trans (map_zero _)⟩

variable {N}

/-- The action on the colimit of a map to the sequence from its translate. -/
def leftAct (f : predFunctor ⋙ N ⟶ N) : leftColimit B N ⟶ leftColimit B N :=
  colimMap (Functor.whiskerRight (NatTrans.op f) B) ≫ colimit.pre (N.op ⋙ B) predFunctor.op

theorem toLeftColimit_leftAct (f : predFunctor ⋙ N ⟶ N) (a : ℤ) :
    toLeftColimit B N a ≫ leftAct B f = B.map (f.app a).op ≫ toLeftColimit B N (a - 1) := by
  rw [leftAct, ι_colimMap_assoc]
  exact congrArg (_ ≫ ·) (colimit.ι_pre (N.op ⋙ B) predFunctor.op (op a))

variable {B} {x : ∀ X, (B.obj (op X)).obj X}
  (hx : ∀ ⦃X' X⦄ (α : X' ⟶ X), (B.map α.op).app X (x X) = (B.obj (op X')).map α (x X'))

include hx

theorem map_app_map_diagonal {X' X Y : D} (α : X' ⟶ X) (β : X ⟶ Y) :
    (B.map α.op).app Y ((B.obj (op X)).map β (x X)) = (B.obj (op X')).map (α ≫ β) (x X') := by
  rw [← ConcreteCategory.comp_apply, NatTrans.naturality, ConcreteCategory.comp_apply, hx,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]

/-- The elements of the colimit given by the diagonal agree. -/
theorem toLeftColimit_diagonal (c : Cocone N) {a b : ℤ} (g : a ⟶ b) :
    (toLeftColimit B N a).app c.pt ((B.obj (op (N.obj a))).map (c.ι.app a) (x (N.obj a))) =
      (toLeftColimit B N b).app c.pt ((B.obj (op (N.obj b))).map (c.ι.app b) (x (N.obj b))) := by
  rw [← map_toLeftColimit B N g, NatTrans.comp_app, ConcreteCategory.comp_apply,
    map_app_map_diagonal hx, c.w]

/-- A map of the sequence that is induced by an endomorphism of the cocone acts on the diagonal
through both variables alike. -/
theorem leftAct_diagonal (c : Cocone N) {f : predFunctor ⋙ N ⟶ N} {F : c.pt ⟶ c.pt}
    (hf : ∀ a, f.app a ≫ c.ι.app a = c.ι.app (a - 1) ≫ F) (a : ℤ) :
    (leftAct B f).app c.pt
        ((toLeftColimit B N a).app c.pt ((B.obj (op (N.obj a))).map (c.ι.app a) (x (N.obj a)))) =
      (leftColimit B N).map F ((toLeftColimit B N a).app c.pt
        ((B.obj (op (N.obj a))).map (c.ι.app a) (x (N.obj a)))) := by
  have h (y : (B.obj (op (N.obj a))).obj c.pt) : (leftAct B f).app c.pt
      ((toLeftColimit B N a).app c.pt y) =
        (toLeftColimit B N (a - 1)).app c.pt ((B.map (f.app a).op).app c.pt y) :=
    congr(($(toLeftColimit_leftAct B f a)).app c.pt y)
  rw [h, map_app_map_diagonal hx, hf, Functor.map_comp, ConcreteCategory.comp_apply,
    ← toLeftColimit_diagonal hx c (homOfLE (sub_one_lt a).le)]
  exact ConcreteCategory.congr_hom ((toLeftColimit B N (a - 1)).naturality F) _

omit hx

/-- The action of the endomorphisms of an object on the value of a functor. -/
def endAction [Preadditive D] (G : D ⥤ ModuleCat.{v} E) [G.Additive] (Q : D) :
    End Q →+* Module.End E (G.obj Q) where
  toFun F := (G.map F).hom
  map_one' := congrArg ModuleCat.Hom.hom (G.map_id Q)
  map_mul' F F' := congrArg ModuleCat.Hom.hom (G.map_comp F' F)
  map_zero' := congrArg ModuleCat.Hom.hom (G.map_zero Q Q)
  map_add' _ _ := congrArg ModuleCat.Hom.hom G.map_add

/-- Modules over a ring in which the positive integers are invertible have no torsion. -/
theorem isAddTorsionFree_of_isUnit (hE : ∀ n : ℕ, n ≠ 0 → IsUnit (n : E)) (M : Type*)
    [AddCommGroup M] [Module E M] : IsAddTorsionFree M where
  nsmul_right_injective n hn x y h := (hE n hn).smul_left_cancel.1 <| by
    simpa only [Nat.cast_smul_eq_nsmul] using h

/-- The inclusion of a term of a sequence in the next one. -/
abbrev nextMap (N : ℤ ⥤ D) (a : ℕ) : N.obj a ⟶ N.obj (a + 1 : ℕ) :=
  N.map (homOfLE (Int.ofNat_le.2 a.le_succ))

/-- **The diagonal of a curve vanishes at a finite stage.** -/
theorem exists_map_diagonal_eq_zero [Preadditive D] [∀ X, (B.obj X).Additive] [IsNoetherianRing E]
    (hE : ∀ n : ℕ, n ≠ 0 → IsUnit (n : E)) {N : ℤ ⥤ D} {x : ∀ X, (B.obj (op X)).obj X}
    (hx : ∀ ⦃X' X⦄ (α : X' ⟶ X), (B.map α.op).app X (x X) = (B.obj (op X')).map α (x X'))
    (c : Cocone N) {O : Type*} [CommRing O] {j : O →+* End c.pt} {ι : Type*}
    {θ : ι → Derivation ℤ O O} {d : ι → End c.pt} (hd : ∀ i r, d i * j r = j r * d i + j (θ i r))
    {f : ι → O} (hθ : Ideal.span (Set.range fun i ↦ θ i (f i)) = ⊤)
    {F : ι → (predFunctor ⋙ N ⟶ N)}
    (hF : ∀ i a, (F i).app a ≫ c.ι.app a = c.ι.app (a - 1) ≫ j (f i)) {t : O}
    {T : ∀ a : ℕ, N.obj a ⟶ N.obj (a + 1 : ℕ)}
    (hT : ∀ a : ℕ, T a ≫ c.ι.app (a + 1 : ℕ) = c.ι.app a ≫ j t) {Z : D} {r : ∀ a : ℕ, N.obj a ⟶ Z}
    (hr : ∀ a, nextMap N a ≫ r (a + 1) = r a)
    (hZ : ∀ (a : ℕ) y, (B.obj (op (N.obj 0))).map (r (a + 1)) y = 0 →
      ∃ z, (B.obj (op (N.obj 0))).map (T a) z = y)
    [∀ a : ℕ, Module.Finite E ((B.obj (op (N.obj 0))).obj (N.obj a))]
    [Module.Finite E ((B.obj (op (N.obj 0))).obj Z)]
    (hQ : ∀ z : (B.obj (op (N.obj 0))).obj c.pt,
      ∃ (a : ℕ) (y : _), (B.obj (op (N.obj 0))).map (c.ι.app a) y = z)
    (hQ₀ : ∀ (a : ℤ) y, (B.obj (op (N.obj a))).map (c.ι.app 0) y = 0 →
      ∃ b : ℕ, (B.obj (op (N.obj a))).map (N.map (homOfLE b.cast_nonneg)) y = 0) :
    ∃ n : ℕ, (B.obj (op (N.obj (-n)))).map
      (N.map (homOfLE ((neg_nonpos.2 n.cast_nonneg).trans n.cast_nonneg)))
        (x (N.obj (-n))) = 0 := by
  have : IsAddTorsionFree ((leftColimit B N).obj c.pt) := isAddTorsionFree_of_isUnit hE _
  let B₀ := B.obj (op (N.obj 0))
  obtain ⟨a, ha⟩ := exists_iSup_map_pow_eq_top (E := E)
    (s := fun a ↦ (B₀.map (nextMap N a)).hom) (f := fun a ↦ (B₀.map (T a)).hom)
    (r := fun a ↦ (B₀.map (r a)).hom) (κ := fun a : ℕ ↦ (B₀.map (c.ι.app a)).hom)
    (t := endAction B₀ c.pt (j t))
    (fun a y ↦ congr($((B₀.map_comp _ _).symm.trans (congrArg B₀.map (hr a))) y)) hZ
    (fun a y ↦ congr($((B₀.map_comp _ _).symm.trans (congrArg B₀.map (c.w _))) y))
    (fun a y ↦ congr($((B₀.map_comp _ _).symm.trans
      ((congrArg B₀.map (hT a)).trans (B₀.map_comp _ _))) y)) hQ
  have h := apply_eq_zero_of_derivation (φ := ((toLeftColimit B N 0).app c.pt).hom)
    (ρ := endAction B₀ c.pt) (ρ' := endAction (leftColimit B N) c.pt) (g := fun i ↦
      ((leftAct B (F i)).app c.pt).hom) (x := B₀.map (c.ι.app 0) (x (N.obj 0)))
    (fun F y ↦ ConcreteCategory.congr_hom ((toLeftColimit B N 0).naturality F) y)
    (Module.Finite.iff_fg.1 inferInstance) ha hd hθ
    (fun i G y ↦ ConcreteCategory.congr_hom ((leftAct B (F i)).naturality G) y)
    (fun i ↦ leftAct_diagonal hx c (hF i) 0)
  obtain ⟨b, g, hb⟩ := exists_map_eq_zero h
  rw [map_app_map_diagonal hx, Functor.map_comp, ConcreteCategory.comp_apply] at hb
  obtain ⟨m, hm⟩ := hQ₀ b _ hb
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← N.map_comp] at hm
  let n := max m (-b).toNat
  let α : (-n : ℤ) ⟶ b := homOfLE (by omega)
  let β : (m : ℤ) ⟶ n := homOfLE (by omega)
  have e := map_app_map_diagonal hx (N.map α) (N.map (g ≫ homOfLE m.cast_nonneg) ≫ N.map β)
  rw [Functor.map_comp, ConcreteCategory.comp_apply, hm, map_zero, map_zero, ← N.map_comp,
    ← N.map_comp] at e
  exact ⟨n, e.symm⟩

end SatakeTheory.CoarseFunctor
