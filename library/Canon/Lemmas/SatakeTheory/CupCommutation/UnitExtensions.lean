import Canon.Lemmas.LanglandsSatake.Fibre.ChernCentral
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionFormula

/-!
# Products of two extensions of a unit by a unit are central

Let `T` be a bifunctor on an abelian category with a right unit `v` and a left unit `l` at `o`
which agree at `o`, and `0 → N → D → o → 0`, `0 → o → E → N → 0` short exact sequences that stay
short exact under every `T M` and whose terms make `T (-) N`, `T (-) D` and `T (-) E` exact. The
product of their two classes then commutes with every class in `Ext (o, o)`: it is the value at
`o` of natural classes `M ⟶ M` of degree two, which commute with all classes.

## Main results

* `SatakeTheory.extClass_comp_mapExactFunctor`: a natural short exact sequence of exact functors
  gives classes that commute with all classes up to sign.
* `SatakeTheory.extClass_comp_extClass_central`: the product of the two classes is central.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Abelian

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]

section Sequence

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] {F₁ F₂ F₃ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteLimits F₂] [PreservesFiniteLimits F₃]
  [PreservesFiniteColimits F₁] [PreservesFiniteColimits F₂] [PreservesFiniteColimits F₃]
  {f : F₁ ⟶ F₂} {g : F₂ ⟶ F₃} {z : ∀ Y, f.app Y ≫ g.app Y = 0}
  (h : ∀ Y, (ShortComplex.mk (f.app Y) (g.app Y) (z Y)).ShortExact)

include h in
/-- The classes of a natural short exact sequence of exact functors commute with every class up to
the sign of its degree. -/
theorem extClass_comp_mapExactFunctor {M N : C} {n m : ℕ} (x : Ext.{w} M N n) (hm : n + 1 = m) :
    (x.mapExactFunctor F₃).comp (h N).extClass hm =
      ((-1 : ℤ) ^ n) • (h M).extClass.comp (x.mapExactFunctor F₁) ((add_comm 1 n).trans hm) := by
  have := LanglandsSatake.comp_commutes_signed F₃ F₁ (q := 1) (fun Y => (h Y).extClass)
    (fun {M N} φ => (ShortComplex.ShortExact.extClass_naturality (h M) (h N)
      { τ₁ := F₁.map φ
        τ₂ := F₂.map φ
        τ₃ := F₃.map φ
        comm₁₂ := f.naturality φ
        comm₂₃ := g.naturality φ }).symm)
    (fun {S} hS => by
      rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass, pow_one, neg_one_smul]
      exact eq_neg_of_add_eq_zero_right (ExtExternal.extClass_anticomm h hS))
    x hm
  rwa [one_mul] at this

end Sequence

/-- The identity functor maps every class to itself. -/
theorem mapExactFunctor_id {M N : C} {n : ℕ} (x : Ext.{w} M N n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing N with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective M N).2 x
    exact Ext.mapExactFunctor_mk₀ _ _
  | succ n ih =>
    obtain ⟨y, rfl⟩ := ExtExternal.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, ih]
    rfl

variable (T : C ⥤ C ⥤ C) [∀ M, (T.obj M).Additive] [∀ M, (T.flip.obj M).Additive] {o N D E : C}
  (v : 𝟭 C ≅ T.flip.obj o) (l : 𝟭 C ≅ T.obj o)
  {i : N ⟶ D} {p : D ⟶ o} {w₁ : i ≫ p = 0} (h₁ : (ShortComplex.mk i p w₁).ShortExact)
  {j : o ⟶ E} {q : E ⟶ N} {w₂ : j ≫ q = 0} (h₂ : (ShortComplex.mk j q w₂).ShortExact)

/-- **The product of the classes of two extensions by a unit is central.** -/
theorem extClass_comp_extClass_central (hvl : l.hom.app o = v.hom.app o)
    [PreservesFiniteLimits (T.flip.obj N)] [PreservesFiniteColimits (T.flip.obj N)]
    [PreservesFiniteLimits (T.flip.obj D)] [PreservesFiniteColimits (T.flip.obj D)]
    [PreservesFiniteLimits (T.flip.obj E)] [PreservesFiniteColimits (T.flip.obj E)]
    (hT₁ : ∀ M, ((ShortComplex.mk i p w₁).map (T.obj M)).ShortExact)
    (hT₂ : ∀ M, ((ShortComplex.mk j q w₂).map (T.obj M)).ShortExact)
    {n m : ℕ} (x : Ext.{w} o o n) (hm : n + 2 = m) :
    (h₁.extClass.comp h₂.extClass rfl).comp x ((add_comm 2 n).trans hm) =
      x.comp (h₁.extClass.comp h₂.extClass rfl) hm := by
  have : PreservesFiniteLimits (T.flip.obj o) := preservesFiniteLimits_of_natIso v
  have : PreservesFiniteColimits (T.flip.obj o) := preservesFiniteColimits_of_natIso v
  let A (M : C) : Ext.{w} ((T.flip.obj o).obj M) ((T.flip.obj N).obj M) 1 := (hT₁ M).extClass
  let B (M : C) : Ext.{w} ((T.flip.obj N).obj M) ((T.flip.obj o).obj M) 1 := (hT₂ M).extClass
  let τ (M : C) : Ext.{w} ((T.flip.obj o).obj M) ((T.flip.obj o).obj M) 2 :=
    (A M).comp (B M) rfl
  have hτ : (τ o).comp (x.mapExactFunctor (T.flip.obj o)) ((add_comm 2 n).trans hm) =
      (x.mapExactFunctor (T.flip.obj o)).comp (τ o) hm := by
    have e₁ : (x.mapExactFunctor (T.flip.obj o)).comp (A o) rfl =
        ((-1 : ℤ) ^ n) • (A o).comp (x.mapExactFunctor (T.flip.obj N)) (add_comm 1 n) :=
      extClass_comp_mapExactFunctor (f := T.flip.map i) (g := T.flip.map p)
        (z := fun M => ((ShortComplex.mk i p w₁).map (T.obj M)).zero) hT₁ x rfl
    have e₂ : (x.mapExactFunctor (T.flip.obj N)).comp (B o) rfl =
        ((-1 : ℤ) ^ n) • (B o).comp (x.mapExactFunctor (T.flip.obj o)) (add_comm 1 n) :=
      extClass_comp_mapExactFunctor (f := T.flip.map j) (g := T.flip.map q)
        (z := fun M => ((ShortComplex.mk j q w₂).map (T.obj M)).zero) hT₂ x rfl
    symm
    simp only [τ]
    rw [← Ext.comp_assoc (a₁₂ := n + 1) _ _ _ rfl rfl (by omega), e₁, ExtExternal.zsmul_comp,
      Ext.comp_assoc (a₂₃ := n + 1) _ _ _ (add_comm 1 n) rfl (by omega), e₂,
      ExtExternal.comp_zsmul, smul_smul, ← pow_add, (Even.add_self n).neg_one_pow, one_smul,
      ← Ext.comp_assoc (a₁₂ := 2) _ _ _ rfl (add_comm 1 n) (by omega)]
  have hx : x.comp (Ext.mk₀ (l.hom.app o)) (add_zero n) =
      (Ext.mk₀ (l.hom.app o)).comp (x.mapExactFunctor (T.flip.obj o)) (zero_add n) := by
    rw [hvl]
    exact (congrArg (fun y => Ext.comp y _ _) (mapExactFunctor_id x).symm).trans
      (ExtExternal.mapExactFunctor_naturality v.hom x)
  have hc : (h₁.extClass.comp h₂.extClass rfl).comp (Ext.mk₀ (l.hom.app o)) (add_zero 2) =
      (Ext.mk₀ (l.hom.app o)).comp (τ o) (zero_add 2) :=
    LanglandsSatake.comp_comp_mk₀
      (ShortComplex.ShortExact.extClass_naturality h₁ (hT₁ o)
        ((ShortComplex.mk i p w₁).mapNatTrans l.hom))
      (ShortComplex.ShortExact.extClass_naturality h₂ (hT₂ o)
        ((ShortComplex.mk j q w₂).mapNatTrans l.hom))
  have hinj {a : ℕ} {y z : Ext.{w} o o a} (h : y.comp (Ext.mk₀ (l.hom.app o)) (add_zero a) =
      z.comp (Ext.mk₀ (l.hom.app o)) (add_zero a)) : y = z := by
    simpa using congrArg (fun e => e.comp (Ext.mk₀ (l.inv.app o)) (add_zero a)) h
  refine hinj ?_
  rw [Ext.comp_assoc _ _ _ ((add_comm 2 n).trans hm) (add_zero n) (by omega), hx,
    ← Ext.comp_assoc _ _ _ (add_zero 2) (zero_add n) (by omega), hc,
    Ext.comp_assoc _ _ _ (zero_add 2) ((add_comm 2 n).trans hm) (by omega), hτ,
    ← Ext.comp_assoc _ _ _ (zero_add n) hm (by omega), ← hx,
    Ext.comp_assoc _ _ _ (add_zero n) (zero_add 2) (by omega), ← hc,
    Ext.comp_assoc _ _ _ hm (add_zero 2) (by omega)]

end SatakeTheory

end
