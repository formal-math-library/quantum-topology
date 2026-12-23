import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Convolution.NormalisedPointStep
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphSpaces
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.WindowStepLevel
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FunctionsAction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FundamentalRaise

/-!
# The normalised step for universal classes of a window

Universal classes of a product with a module whose lift is that of delta, graded by codimension,
are universal classes into the products with the lift of delta.  So one natural comparison of the
product with the inclusion of windows makes them, followed by one class into the point, move a
class raised by a fundamental class to the product of one nonzero class and the class.

## Main results

* `LanglandsSatake.exists_windowStep_at`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

open AlgebraicGeometry (ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Formal

universe w w₁ w₂ w₃ v v₁ v₂ u' u₁ u₂

variable {C : Type u'} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {D : Type u₁} [Category.{v₁} D] [Abelian D] [HasExt.{w₁} D] [EnoughInjectives D]
  {E : Type u₂} [Category.{v₂} E] [Abelian E] [HasExt.{w₂} E]

omit [EnoughInjectives D] [Abelian C] [HasExt.{w} C] [EnoughInjectives C] in
/-- A family followed by an isomorphism vanishes only where the family does. -/
theorem eq_zero_of_gradedPost_eq_zero {A B B' : D} (i : B ≅ B') {x : ∀ n, Ext.{w₁} A B n}
    {n : ℕ} (h : gradedPost x i.hom n = 0) : x n = 0 := by
  rw [← Ext.comp_mk₀_id (x n), ← i.hom_inv_id, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero]
  exact (congrArg (fun y => Ext.comp y _ _) h).trans (Ext.zero_comp _ _ _ _ _)

omit [EnoughInjectives D] [Abelian C] [HasExt.{w} C] [EnoughInjectives C] in
/-- A family preceded by an isomorphism vanishes only where the family does. -/
theorem eq_zero_of_gradedPre_eq_zero {A A' B : D} (g : A ⟶ A') [IsIso g]
    {x : ∀ n, Ext.{w₁} A' B n} {n : ℕ} (h : gradedPre g x n = 0) : x n = 0 := by
  have h' := congrArg (fun y => (Ext.mk₀ (inv g)).comp y (zero_add n)) h
  simpa [gradedPre, Ext.mk₀_comp_mk₀_assoc] using h'

omit [EnoughInjectives D] [Abelian C] [HasExt.{w} C] [EnoughInjectives C] in
/-- A natural family of classes followed by a natural isomorphism is natural, degree by degree. -/
theorem natural_gradedPost {S S' N N' M M' : D} {a : S ⟶ S'} {x : ∀ n, Ext.{w₁} S N n}
    {x' : ∀ n, Ext.{w₁} S' N' n} {b : N ⟶ N'} (h : gradedPre a x' = gradedPost x b) {i : N ⟶ M}
    {i' : N' ⟶ M'} {b' : M ⟶ M'} (sq : b ≫ i' = i ≫ b') (n : ℕ) :
    (Ext.mk₀ a).comp (gradedPost x' i' n) (zero_add n) =
      (gradedPost x i n).comp (Ext.mk₀ b') (add_zero n) := by
  have hn := congrFun h n
  simp only [gradedPre, gradedPost] at hn ⊢
  rw [← Ext.comp_assoc_of_third_deg_zero, hn, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, sq]

omit [EnoughInjectives D] [Abelian C] [HasExt.{w} C] [EnoughInjectives C] in
/-- Universal families followed by an isomorphism are universal. -/
theorem bijOn_gradedPre_gradedPost {T : Type*} {S S' N N' : D} (g : T → (S' ⟶ S))
    {x : ∀ n, Ext.{w₁} S N n} (i : N ≅ N') {K : Set (∀ n, Ext.{w₁} S' N n)}
    {K' : Set (∀ n, Ext.{w₁} S' N' n)} (hK : ∀ y ∈ K, gradedPost y i.hom ∈ K')
    (hK' : ∀ y ∈ K', gradedPost y i.inv ∈ K)
    (h : Set.BijOn (fun t => gradedPre (g t) x) Set.univ K) :
    Set.BijOn (fun t => gradedPre (g t) (gradedPost x i.hom)) Set.univ K' := by
  refine (Set.BijOn.comp (g := fun y => gradedPost y i.hom) ?_ h).congr fun t _ => ?_
  · refine ⟨hK, fun y _ y' _ e => ?_, fun y hy => ⟨gradedPost y i.inv, hK' y hy, ?_⟩⟩
    · funext n
      have := congrArg (fun z => Ext.comp z (Ext.mk₀ i.inv) (add_zero n)) (congrFun e n)
      simpa [gradedPost, Ext.comp_assoc_of_third_deg_zero] using this
    · funext n
      simp [gradedPost]
  · funext n
    simp [gradedPre, gradedPost, Ext.comp_assoc_of_third_deg_zero]

variable (P : C ⥤ D) (Q : D ⥤ E) [Q.Additive] [PreservesFiniteLimits Q]
  [PreservesFiniteColimits Q]

omit [Abelian C] [HasExt.{w} C] [EnoughInjectives C] [EnoughInjectives D] in
/-- The image of a class, read on another spelling of the composite functor. -/
theorem exists_class_of_comp {R : C ⥤ E} (hR : R = P ⋙ Q) {O : C} {OY : D} {OW : E} {c : ℕ}
    (γ : Ext.{w₁} OY (P.obj O) c) (v : Q.obj OY ≅ OW) :
    ∃ γ' : Ext.{w₂} OW (R.obj O) c,
      HEq γ' ((Ext.mk₀ v.inv).comp (γ.mapExactFunctor Q) (zero_add c)) := by
  subst hR
  exact ⟨_, HEq.rfl⟩

omit [Abelian C] [HasExt.{w} C] [EnoughInjectives C] in
/-- A class that endomorphisms move bijectively does so after an equivalence. -/
theorem bijective_comp_map_of_equivalence [Q.IsEquivalence] {R : C ⥤ E} (hR : R = P ⋙ Q) {O : C}
    {OY : D} {OW : E} {c : ℕ} (γ : Ext.{w₁} OY (P.obj O) c) (v : Q.obj OY ≅ OW)
    {γ' : Ext.{w₂} OW (R.obj O) c}
    (hγ' : HEq γ' ((Ext.mk₀ v.inv).comp (γ.mapExactFunctor Q) (zero_add c)))
    (hγ : Function.Bijective fun f : O ⟶ O => γ.comp (Ext.mk₀ (P.map f)) (add_zero c)) :
    Function.Bijective fun f : O ⟶ O => γ'.comp (Ext.mk₀ (R.map f)) (add_zero c) := by
  subst hR hγ'
  have h := (bijective_comp_mapExactFunctor.{w₁, w₂} Q v.inv (𝟙 (Q.obj (P.obj O))) c).comp hγ
  refine cast (congrArg Function.Bijective (funext fun f => ?_)) h
  simp only [Function.comp_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.comp_id, Functor.comp_map]

omit [EnoughInjectives D] in
/-- An equation of raised classes read on isomorphic functions is one of the raised classes. -/
theorem eq_of_raise_transport [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [(P ⋙ Q).Additive] [PreservesFiniteLimits (P ⋙ Q)] [PreservesFiniteColimits (P ⋙ Q)]
    {F : Type*} [Category F] [Abelian F] [HasExt.{w₃} F] (G : E ⥤ F) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {O A : C} {OY : D} {OW : E} {c l r d q : ℕ} (γ : Ext.{w₁} OY (P.obj O) c)
    (z : Ext.{w} O A l) (v : Q.obj OY ≅ OW) {T U : F} (u : G.obj (Q.obj OY) ≅ U)
    (a : Ext.{w₃} (G.obj (Q.obj (P.obj A))) T d) (hr : c + l = r) (hq : r + d = q) {m : ℕ}
    (b : Ext.{w₃} U T m) (hm : 0 + m = q)
    (h : ((((Ext.mk₀ v.inv).comp (γ.mapExactFunctor Q) (zero_add c)).comp
        (z.mapExactFunctor (P ⋙ Q)) hr).mapExactFunctor G).comp a hq =
      (Ext.mk₀ ((G.mapIso v).symm ≪≫ u).hom).comp b hm) :
    (((γ.comp (z.mapExactFunctor P) hr).mapExactFunctor Q).mapExactFunctor G).comp a hq =
      (Ext.mk₀ u.hom).comp b hm := by
  obtain rfl : m = q := by omega
  have e : (((Ext.mk₀ v.inv).comp (γ.mapExactFunctor Q) (zero_add c)).comp
      (z.mapExactFunctor (P ⋙ Q)) hr).mapExactFunctor G =
      (Ext.mk₀ (G.map v.inv)).comp (((γ.comp (z.mapExactFunctor P) hr).mapExactFunctor Q
        ).mapExactFunctor G) (zero_add r) := by
    rw [ExtAction.mapExactFunctor_comp_functor P Q, Ext.comp_assoc _ _ _ (zero_add c) hr (by omega),
      ← Ext.mapExactFunctor_comp Q, Ext.mapExactFunctor_comp G, Ext.mapExactFunctor_mk₀]
  rw [e, Ext.comp_assoc _ _ _ (zero_add r) hq (by omega)] at h
  have h' := congrArg (fun y => (Ext.mk₀ (G.map v.hom)).comp y (zero_add m)) h
  simpa [Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp] using h'

omit [EnoughInjectives C] [EnoughInjectives D] [Abelian E] [HasExt.{w₂} E] in
/-- A class preceded by an isomorphism acts as the class after the family preceded by it. -/
theorem comp_mapExactFunctor_of_precomp [P.Additive] [PreservesFiniteLimits P]
    [PreservesFiniteColimits P] {Y Δ Dp : C} (e : Y ⟶ Δ) {δ n q : ℕ} (κ : Ext.{w} Δ Dp δ)
    {S T : D} (m : P.obj Dp ⟶ T) (x : Ext.{w₁} S (P.obj Y) n) (hn : n + δ = q) :
    x.comp ((((Ext.mk₀ e).comp κ (zero_add δ)).mapExactFunctor P).comp (Ext.mk₀ m)
        (add_zero δ)) hn =
      (x.comp (Ext.mk₀ (P.map e)) (add_zero n)).comp
        ((κ.mapExactFunctor P).comp (Ext.mk₀ m) (add_zero δ)) hn := by
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]

end Formal

section Comp

variable {C : Type*} [Category* C] {S S' T W Y L : C}

/-- A composite does not depend on the spelling of the middle object. -/
private theorem comp_eq_of_heq {s : T ⟶ S} {h : S ⟶ W} {x : T ⟶ W} (e : s ≫ h = x) (hS : S = S')
    {s' : T ⟶ S'} (hs : HEq s s') {h' : S' ⟶ W} (hh : HEq h h') : s' ≫ h' = x := by
  subst hS hs hh
  exact e

/-- A square over an isomorphism, for two spellings of its source. -/
private theorem comp_eq_comp_inv {a : S ⟶ W} {g : W ⟶ Y} {q : Y ⟶ L} [IsIso q] {h : S' ⟶ T}
    {i : T ⟶ L} {x : S ⟶ L} (e : a ≫ g ≫ q = x) (hx : HEq x (h ≫ i)) (hS : S' = S) {h' : S ⟶ T}
    (hh : HEq h h') : a ≫ g = h' ≫ i ≫ inv q := by
  subst hS hh hx
  rw [← Category.assoc, IsIso.eq_comp_inv, Category.assoc, e]

end Comp

section StepAlgebra

universe w w₁ w₂ w₃ w₄ w₅ v v₀ v₁ v₂ v₃ v₄ v₅ u' u₀ u₁ u₂ u₃ u₄ u₅

variable {C : Type u'} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {C' : Type u₁} [Category.{v₁} C'] [Abelian C'] [HasExt.{w₁} C']
  {E : Type u₂} [Category.{v₂} E] [Abelian E] [HasExt.{w₂} E]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w₃} D]
  {M₁ : Type u₄} [Category.{v₄} M₁] [Abelian M₁] [HasExt.{w₄} M₁]
  {M₀ : Type u₅} [Category.{v₅} M₀] [Abelian M₀] [HasExt.{w₅} M₀]
  {W : Type u₀} [Category.{v₀} W] (B : M₁ ⥤ M₀ ⥤ D) {L : W ⥤ M₀}

omit [Abelian M₁] [HasExt.{w₄} M₁] [Abelian M₀] [HasExt.{w₅} M₀] in
/-- Natural families into products followed by a map of the first factor are natural. -/
theorem natural_gradedPost_bifunctor {M Δ : M₁} (e : M ≅ Δ) {A A' : W} (g : A ⟶ A') {S S' : D}
    {a : S ⟶ S'} {x : ∀ n, Ext.{w₃} S ((B.obj M).obj (L.obj A)) n}
    {x' : ∀ n, Ext.{w₃} S' ((B.obj M).obj (L.obj A')) n}
    (h : gradedPre a x' = gradedPost x ((B.obj M).map (L.map g))) (n : ℕ) :
    (Ext.mk₀ a).comp (gradedPost x' ((B.mapIso e).app (L.obj A')).hom n) (zero_add n) =
      (gradedPost x ((B.mapIso e).app (L.obj A)).hom n).comp
        (Ext.mk₀ ((B.obj Δ).map (L.map g))) (add_zero n) :=
  natural_gradedPost h ((B.map e.hom).naturality _) n

variable (P : C ⥤ C') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (Q' : C' ⥤ E) [Q'.Additive] [PreservesFiniteLimits Q'] [PreservesFiniteColimits Q']
  [(P ⋙ Q').Additive] [PreservesFiniteLimits (P ⋙ Q')] [PreservesFiniteColimits (P ⋙ Q')]
  (G : E ⥤ D) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]
  [∀ M, (B.obj M).Additive] [∀ M, PreservesFiniteLimits (B.obj M)]
  [∀ M, PreservesFiniteColimits (B.obj M)]
  [∀ N, (B.flip.obj N).Additive] [∀ N, PreservesFiniteLimits (B.flip.obj N)]
  [∀ N, PreservesFiniteColimits (B.flip.obj N)]
  (Q : C ⥤ M₀) [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]

/-- The equation of the step for families into products with an isomorphic first factor. -/
theorem eq_of_step_transport {O : C} {OY : C'} {OW : E} {U M Δ Dp : M₁} (e : M ≅ Δ)
    [(Q ⋙ B.obj Dp).Additive] [PreservesFiniteLimits (Q ⋙ B.obj Dp)]
    [PreservesFiniteColimits (Q ⋙ B.obj Dp)] {Φ : W ⥤ C} {T : W ⥤ E}
    (ε : T ≅ Φ ⋙ P ⋙ Q') (l₀ : L ≅ Φ ⋙ Q) {c n δ d dd : ℕ} (hn : n + δ = d)
    (ψ : ∀ A m, Ext.{w₃} (G.obj (T.obj A)) ((B.obj M).obj (L.obj A)) m)
    (κ : Ext.{w₄} Δ Dp δ) (w : Ext.{w₄} U Dp dd)
    (γ : Ext.{w₁} OY (P.obj O) c) (v : Q'.obj OY ≅ OW)
    (u : G.obj (Q'.obj OY) ≅ (B.obj U).obj (Q.obj O)) (A : W) {l r q : ℕ}
    (z : Ext.{w} O (Φ.obj A) l) (hr : c + l = r) (hq : r + d = q) (hm : 0 + (dd + l) = q)
    (h : ((((Ext.mk₀ v.inv).comp (γ.mapExactFunctor Q') (zero_add c)).comp
        (z.mapExactFunctor (P ⋙ Q')) hr).mapExactFunctor G).comp
      ((Ext.mk₀ (G.map (ε.inv.app A))).comp
        ((gradedPost (ψ A) ((B.mapIso e).app (L.obj A)).hom n).comp
          ((κ.mapExactFunctor (B.flip.obj (L.obj A))).comp
            (Ext.mk₀ ((B.obj Dp).map (l₀.hom.app A))) (add_zero δ)) hn) (zero_add d)) hq =
      (Ext.mk₀ ((G.mapIso v).symm ≪≫ u).hom).comp
        ((w.mapExactFunctor (B.flip.obj (Q.obj O))).comp
          (z.mapExactFunctor (Q ⋙ B.obj Dp)) rfl) hm) :
    (((γ.comp (z.mapExactFunctor P) hr).mapExactFunctor Q').mapExactFunctor G).comp
      ((Ext.mk₀ (G.map (ε.inv.app A))).comp
        ((ψ A n).comp
          ((((Ext.mk₀ e.hom).comp κ (zero_add δ)).mapExactFunctor (B.flip.obj (L.obj A))).comp
            (Ext.mk₀ ((B.obj Dp).map (l₀.hom.app A))) (add_zero δ)) hn) (zero_add d)) hq =
      (Ext.mk₀ u.hom).comp ((w.mapExactFunctor (B.flip.obj (Q.obj O))).comp
        ((z.mapExactFunctor Q).mapExactFunctor (B.obj Dp)) rfl) hm := by
  have e₁ : (ψ A n).comp
      ((((Ext.mk₀ e.hom).comp κ (zero_add δ)).mapExactFunctor (B.flip.obj (L.obj A))).comp
        (Ext.mk₀ ((B.obj Dp).map (l₀.hom.app A))) (add_zero δ)) hn =
      (gradedPost (ψ A) ((B.mapIso e).app (L.obj A)).hom n).comp
        ((κ.mapExactFunctor (B.flip.obj (L.obj A))).comp
          (Ext.mk₀ ((B.obj Dp).map (l₀.hom.app A))) (add_zero δ)) hn :=
    comp_mapExactFunctor_of_precomp (B.flip.obj (L.obj A)) e.hom κ _ (ψ A n) hn
  rw [← ExtAction.mapExactFunctor_comp_functor Q (B.obj Dp), e₁]
  exact eq_of_raise_transport P Q' G γ z v u _ hr hq _ hm h

omit [(P ⋙ Q').Additive] [PreservesFiniteLimits (P ⋙ Q')] [PreservesFiniteColimits (P ⋙ Q')] in
/-- **The step for families into products with an isomorphic first factor**, from the step for the
families into the products themselves. -/
theorem exists_step_of_transport {Z : ObjectProperty C} {V : Type*} [Category* V] {K : V ⥤ E}
    {T : Z.FullSubcategory ⥤ V} {L : Z.FullSubcategory ⥤ M₀} {R : C ⥤ E} [R.Additive]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R] (hR : R = P ⋙ Q') {O : C} {OY : C'}
    {OW : E} {U M Δ Dp : M₁} (e : M ≅ Δ) [(Q ⋙ B.obj Dp).Additive]
    [PreservesFiniteLimits (Q ⋙ B.obj Dp)] [PreservesFiniteColimits (Q ⋙ B.obj Dp)]
    (l₀ : L ≅ Z.ι ⋙ Q) {c n δ d : ℕ} (hn : n + δ = d)
    (ψ : ∀ (A : Z.FullSubcategory) m,
      Ext.{w₃} (G.obj (K.obj (T.obj A))) ((B.obj M).obj (L.obj A)) m)
    (hψ : ∀ A m, m ≠ n → ψ A m = 0)
    (hnat : ∀ {A A' : Z.FullSubcategory} (g : A ⟶ A'), gradedPre (G.map (K.map (T.map g))) (ψ A') =
      gradedPost (ψ A) ((B.obj M).map (L.map g)))
    (κ : Ext.{w₄} Δ Dp δ) {w : Ext.{w₄} U Dp (d + c)} (hw : w ≠ 0) (γ : Ext.{w₁} OY (P.obj O) c)
    (v : Q'.obj OY ≅ OW) {γ' : Ext.{w₂} OW (R.obj O) c}
    (hγ' : HEq γ' ((Ext.mk₀ v.inv).comp (γ.mapExactFunctor Q') (zero_add c)))
    (u : G.obj (Q'.obj OY) ≅ (B.obj U).obj (Q.obj O))
    (h : ∀ (u' : G.obj OW ≅ (Q ⋙ B.obj U).obj O)
      (p : ∀ A, Ext.{w₃} (G.obj ((T ⋙ K).obj A)) ((B.obj Δ).obj (L.obj A)) n),
      (∀ A, p A = gradedPost (ψ A) ((B.mapIso e).app (L.obj A)).hom n) →
      (∀ {A A' : Z.FullSubcategory} (g : A ⟶ A'),
        (Ext.mk₀ (G.map ((T ⋙ K).map g))).comp (p A') (zero_add n) =
          (p A).comp (Ext.mk₀ ((B.obj Δ).map (L.map g))) (add_zero n)) →
      ∃ ε : T ⋙ K ≅ Z.ι ⋙ R, ∀ (A : Z.FullSubcategory) {l r q : ℕ}
        (z : Ext.{w} O (Z.ι.obj A) l) (hr : c + l = r) (hq : r + d = q),
        ((γ'.comp (z.mapExactFunctor R) hr).mapExactFunctor G).comp
          ((Ext.mk₀ (G.map (ε.inv.app A))).comp ((p A).comp
            ((κ.mapExactFunctor (B.flip.obj (L.obj A))).comp
              (Ext.mk₀ ((B.obj Dp).map (l₀.hom.app A))) (add_zero δ)) hn) (zero_add d)) hq =
          (Ext.mk₀ u'.hom).comp ((w.mapExactFunctor (B.flip.obj (Q.obj O))).comp
            (z.mapExactFunctor (Q ⋙ B.obj Dp)) (rfl : d + c + l = d + c + l))
            (show 0 + (d + c + l) = q by omega)) :
    ∃ (n : ℕ) (hn : n + δ = d) (ε : T ⋙ K ≅ Z.ι ⋙ P ⋙ Q') (κ : Ext.{w₄} M Dp δ)
      (w : Ext.{w₄} U Dp (d + c)), w ≠ 0 ∧ (∀ A m, m ≠ n → ψ A m = 0) ∧
      ∀ (A : Z.FullSubcategory) {l r q : ℕ} (z : Ext.{w} O A.obj l) (hr : c + l = r)
        (hq : r + d = q),
        (((γ.comp (z.mapExactFunctor P) hr).mapExactFunctor Q').mapExactFunctor G).comp
          ((Ext.mk₀ (G.map (ε.inv.app A))).comp ((ψ A n).comp
            ((κ.mapExactFunctor (B.flip.obj (L.obj A))).comp
              (Ext.mk₀ ((B.obj Dp).map (l₀.hom.app A))) (add_zero δ)) hn) (zero_add d)) hq =
          (Ext.mk₀ u.hom).comp ((w.mapExactFunctor (B.flip.obj (Q.obj O))).comp
            ((z.mapExactFunctor Q).mapExactFunctor (B.obj Dp)) rfl)
            (show 0 + (d + c + l) = q by omega) := by
  subst hR hγ'
  obtain ⟨ε, hε⟩ := h ((G.mapIso v).symm ≪≫ u)
    (fun A => gradedPost (ψ A) ((B.mapIso e).app (L.obj A)).hom n) (fun _ => rfl)
    fun {A A'} g => natural_gradedPost_bifunctor B e g (hnat g) n
  exact ⟨n, hn, ε, (Ext.mk₀ e.hom).comp κ (zero_add δ), w, hw, hψ, fun A {_ _ _} z hr hq =>
    eq_of_step_transport B P Q' G Q e (T := T ⋙ K) (Φ := Z.ι) ε l₀ hn ψ κ w γ v u A z hr hq _
      (hε A z hr hq)⟩

omit [HasExt.{w} C] [EnoughInjectives C] [Abelian C] [HasExt.{w₅} M₀] [Q.Additive]
  [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] [Abelian M₀] [∀ M, (B.obj M).Additive]
  [∀ M, PreservesFiniteLimits (B.obj M)] [∀ M, PreservesFiniteColimits (B.obj M)] in
/-- A class kills no endomorphism in the full subcategory when it kills none of the module. -/
theorem injective_fullSubcategory {Z : ObjectProperty C} (A : Z.FullSubcategory) {U Dp : M₁}
    {d : ℕ} (w : Ext.{w₄} U Dp d)
    (h : Function.Injective fun f : A.obj ⟶ A.obj => (Ext.mk₀ ((B.obj U).map (Q.map f))).comp
      (w.mapExactFunctor (B.flip.obj (Q.obj A.obj))) (zero_add d)) :
    Function.Injective fun f : Z.ι.obj A ⟶ Z.ι.obj A =>
      (Ext.mk₀ ((Q ⋙ B.obj U).map f)).comp
        (w.mapExactFunctor (B.flip.obj (Q.obj (Z.ι.obj A)))) (zero_add d) :=
  h

end StepAlgebra

section Transport

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] {f : X ⟶ Y} {δ : ℕ}

/-- Universal families of classes graded by codimension stay so after an isomorphism. -/
theorem bijOn_gradedPost_codimensionClasses {T : Type*}
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (g : T → ((transferBimodule f).sheafTensorOnSheaves.obj M' ⟶
      (transferBimodule f).sheafTensorOnSheaves.obj M))
    {x : ∀ n, Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) N n} (i : N ≅ N')
    (h : Set.BijOn (fun t => gradedPre (g t) x) Set.univ (codimensionClasses f δ M' N : Set _)) :
    Set.BijOn (fun t => gradedPre (g t) (gradedPost x i.hom)) Set.univ
      (codimensionClasses f δ M' N' : Set _) :=
  bijOn_gradedPre_gradedPost g i (fun _ => gradedPost_mem_codimensionClasses i.hom)
    (fun _ => gradedPost_mem_codimensionClasses i.inv) h

end Transport

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient_prod
  MatrixRealisation.isProper_latticeAmbient smooth_graphAmbient SheafOfModules.hasExt
  LanglandsSatake.smooth_rationalPoint smooth_graphLattice smooth_graphComp
  comp_preservesFiniteLimits comp_preservesFiniteColimits preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (c : ℕ)

omit [IsAlgClosed k] in
/-- The fundamental class of a step, read on the graphs of level zero, is moved bijectively by the
endomorphisms of the functions. -/
theorem bijective_comp_map_stepPush
    [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
    [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
    (γ : Ext (structureModule (ρ.latticeAmbient (c + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion c k)).obj
        (structureModule (ρ.latticeAmbient c k))) (stepCodimension ρ c))
    (hγ : IsFundamentalClass γ)
    {γ' : Ext (structureModule (graphAmbient ρ 0 (c + 1)))
      ((stepPush ρ c).obj (structureModule (ρ.latticeAmbient c k))) (stepCodimension ρ c)}
    (hγ' : HEq γ' ((Ext.mk₀ (transferPullbackEvalIso (graphLattice ρ 0 (c + 1))).inv).comp
      (γ.mapExactFunctor (modulePullback (graphLattice ρ 0 (c + 1)))) (zero_add _))) :
    Function.Bijective fun f : structureModule (ρ.latticeAmbient c k) ⟶
        structureModule (ρ.latticeAmbient c k) =>
      γ'.comp (Ext.mk₀ ((stepPush ρ c).map f)) (add_zero _) := by
  have := ρ.isClosedImmersion_ambientInclusion c k
  have := isIso_graphLattice_zero ρ (c + 1)
  have : IsIso (graphLattice ρ 0 (c + 1)).left := isIso_over_left _
  have := isEquivalence_modulePullback_of_isIso (graphLattice ρ 0 (c + 1))
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient (c + 1) k))
  have hc : ∀ q, dimensionLocus (ρ.latticeAmbient c k) q ≤ (ρ.ambientInclusion c k).left ⁻¹ᵁ
      dimensionLocus (ρ.latticeAmbient (c + 1) k) (q + stepCodimension ρ c) := fun q => by
    rw [stepCodimension_eq]
    exact ρ.dimensionLocus_le_preimage_ambientInclusion c q
  exact bijective_comp_map_of_equivalence (pushforwardDModule (ρ.ambientInclusion c k))
    (modulePullback (graphLattice ρ 0 (c + 1))) (R := stepPush ρ c) rfl γ _ hγ'
    (bijective_comp_map_of_isFundamentalClass (ρ.ambientInclusion c k) hc hγ)

variable [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]

omit [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))] in
include hG in
/-- Universal classes of a product live in one degree. -/
theorem eq_zero_of_step_universal
    (T : (windowModules ρ P 0 c).FullSubcategory ⥤ (windowModules ρ P 0 (c + 1)).FullSubcategory)
    (A : (windowModules ρ P 0 c).FullSubcategory)
    {D : SheafOfModules.{u}
      (differentialOperatorSheaf (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c))}
    (hD : D = deltaProductLeft ρ c A.obj)
    (ψ : ∀ n : ℕ, Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((moduleWindowLift ρ P 0 (c + 1)).obj (T.obj A))) D n)
    (huniv : ∀ Z, Set.BijOn
      (fun f : Z ⟶ T.obj A => gradedPre ((modulePullback (graphComp ρ 0 c (c + 1))).map
        ((moduleWindowLift ρ P 0 (c + 1)).map f)) ψ)
      Set.univ (codimensionClasses (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c))
        ((moduleWindowLift ρ P 0 (c + 1)).obj Z) D : Set _))
    {n : ℕ} (hn : n + jetsDimension k H (2 * c) = stepDimension ρ c) {m : ℕ} (hm : m ≠ n) :
    ψ m = 0 := by
  have h := (mem_codimensionClasses_iff_of_isZeroOn n (isZeroOn_stepProduct ρ c hG P A hD hn)).1
    ((huniv (T.obj A)).mapsTo (Set.mem_univ (𝟙 _))) m hm
  exact eq_zero_of_gradedPre_eq_zero
    ((modulePullback (graphComp ρ 0 c (c + 1))).map
      ((moduleWindowLift ρ P 0 (c + 1)).map (𝟙 (T.obj A)))) h

omit [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))] in
include hG in
/-- The product with the lift of delta is a direct image from the jets. -/
theorem nonempty_stepDeltaProduct_iso [Algebra.Smooth k (JetAlgebra k H (2 * c))]
    (A : (windowModules ρ P 0 c).FullSubcategory) :
    haveI := (smoothSeparated_familySource ρ (JetAlgebra k H (2 * c)) c).1
    Nonempty (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
        (stepDeltaModule ρ c)).obj ((graphLift ρ 0 c).obj A.obj) ≅
      (pushforwardDModule (jetsWindowMap ρ c ≫ jetsGraphPair ρ c)).obj
        ((modulePullback (ρ.ambientAction c)).obj A.obj)) :=
  (stepProduct_eq ρ c P A).symm ▸ nonempty_deltaProductLeft_iso hG P ρ c A.property

omit [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))] in
include hG in
/-- The classes of the step lift along those into the products with the point, read on the
windows. -/
theorem exists_stepLift
    (l₀ : moduleWindowLift ρ P 0 c ≅
      (windowModules ρ P 0 c).ι ⋙ modulePullback (graphLattice ρ 0 c))
    (κ : Ext (stepDeltaModule ρ c) (stepPointModule ρ c) (jetsDimension k H (2 * c)))
    (A : (windowModules ρ P 0 c).FullSubcategory)
    (hκ : Function.Injective fun f : A.obj ⟶ A.obj =>
      (Ext.mk₀ (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
        (stepDeltaModule ρ c)).map ((graphLift ρ 0 c).map f))).comp
        (κ.mapExactFunctor ((externalProduct (graphAmbient ρ c (c + 1))
          (graphAmbient ρ 0 c)).flip.obj ((graphLift ρ 0 c).obj A.obj)))
        (zero_add (jetsDimension k H (2 * c))))
    {n : ℕ} (hn : n + jetsDimension k H (2 * c) = stepDimension ρ c)
    (χ : Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((stepPush ρ c).obj ((windowModules ρ P 0 c).ι.obj A)))
      ((modulePullback (graphLattice ρ 0 c) ⋙ (externalProduct (graphAmbient ρ c (c + 1))
        (graphAmbient ρ 0 c)).obj (stepPointModule ρ c)).obj ((windowModules ρ P 0 c).ι.obj A))
      (stepDimension ρ c)) :
    ∃ φ : Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((stepPush ρ c).obj ((windowModules ρ P 0 c).ι.obj A)))
      (((externalProduct _ _).obj (stepDeltaModule ρ c)).obj
        ((moduleWindowLift ρ P 0 c).obj A)) n,
      φ.comp ((κ.mapExactFunctor
          ((externalProduct _ _).flip.obj ((moduleWindowLift ρ P 0 c).obj A))).comp
        (Ext.mk₀ (((externalProduct _ _).obj (stepPointModule ρ c)).map (l₀.hom.app A)))
          (add_zero _)) hn = χ := by
  have : Algebra.Smooth k H := hG.1
  have := smoothOfRelativeDimension_jets hG (2 * c)
  have : Algebra.Smooth k (JetAlgebra k H (2 * c)) := JetAlgebra.smooth k H (2 * c)
  have := isIso_graphLattice_zero ρ c
  have := isIso_graphLattice_zero ρ (c + 1)
  have : Smooth (graphLattice ρ 0 c).left := smooth_graphLattice ρ 0 c
  have hS₀ := smoothSeparated_familySource ρ (JetAlgebra k H (2 * c)) c
  have := hS₀.1
  have : IsClosedImmersion (jetsWindowMap ρ c ≫ jetsGraphPair ρ c).left :=
    isClosedImmersion_jetsWindowMap_pair ρ c
  have : IsClosedImmersion
      (ρ.jetSlice c (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * c))).left :=
    ρ.isClosedImmersion_jetSlice c (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * c))
  have : IsIso (inv (graphLattice ρ 0 (c + 1))).left := isIso_over_left _
  have : IsClosedImmersion (ρ.ambientInclusion c k ≫ inv (graphLattice ρ 0 (c + 1))).left :=
    @IsClosedImmersion.comp _ _ _ (ρ.ambientInclusion c k).left
      (inv (graphLattice ρ 0 (c + 1))).left (ρ.isClosedImmersion_ambientInclusion c k)
      inferInstance
  have hh : SmoothOfRelativeDimension (jetsDimension k H (2 * c)) (ρ.ambientAction c).left :=
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange (jetsDimension k H (2 * c))
    MorphismProperty.of_isPullback
      (isPullback_familyMap ρ c (Algebra.ofId k (JetAlgebra k H (2 * c)))
        (fun j => ρ.jetMatrix j c) fun j => ρ.jetMatrix_rightInverse j c).flip ‹_›
  have hlin := linear_graphLift ρ 0 c
  have := finiteDimensional_hom_of_isSatakeModule hG P ρ c A.property.1 A.property.1
  exact exists_comp_eq_of_section_window (Sv := graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c)
    (Tv := graphAmbient ρ 0 (c + 1)) (S₀v := familySource ρ (JetAlgebra k H (2 * c)) c)
    (T₀v := ρ.latticeAmbient c k) (stepPairVariety ρ c).property
    (smoothSeparated_graphAmbient ρ 0 (c + 1)) hS₀ (ambientVariety ρ c).property
    (graphComp ρ 0 c (c + 1)) (jetsWindowMap ρ c ≫ jetsGraphPair ρ c)
    (ρ.ambientInclusion c k ≫ inv (graphLattice ρ 0 (c + 1))) (ρ.ambientAction c)
    (ρ.jetSlice c (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * c)))
    (comp_eq_comp_inv (jetsWindowMap_graphComp ρ c) HEq.rfl rfl HEq.rfl)
    (comp_eq_of_heq (S' := familySource ρ (JetAlgebra k H (2 * c)) c) (jetSlice_unitArc_action ρ c)
      rfl HEq.rfl HEq.rfl) (t := stepPoint ρ c) rfl (stepPart ρ c)
    (isClosed_stepPart ρ c)
    (by
      rintro _ ⟨y, rfl⟩
      exact range_jetsGraphPair_subset_stepPart ρ c ⟨_, rfl⟩) hn
    (smoothOfRelativeDimension_stepPart_graphComp ρ c)
    (externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)) (Δ := stepDeltaModule ρ c)
    (E := stepPointModule ρ c) (graphLift ρ 0 c) (L := moduleWindowLift ρ P 0 c) rfl
    (Q := modulePullback (graphLattice ρ 0 c)) l₀ (R := stepPush ρ c) (nonempty_stepPush_iso ρ c) A
    A.property.1.1 (nonempty_stepDeltaProduct_iso ρ c hG P A)
    (nonempty_pointProduct_iso ρ c P A.property) κ hκ χ

omit [ConnectedSpace (PrimeSpectrum H)]
  [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))] in
/-- The classes of the windows of a step are those graded by codimension. -/
theorem coe_windowKinds_step (Z : (windowModules ρ P 0 (c + 1)).FullSubcategory)
    (Y : (windowModules ρ P c (c + 1)).FullSubcategory)
    (A : (windowModules ρ P 0 c).FullSubcategory) :
    SetLike.coe (windowKinds ρ P Z Y A) =
      SetLike.coe (codimensionClasses (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c))
        ((moduleWindowLift ρ P 0 (c + 1)).obj Z)
        (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
          ((moduleWindowLift ρ P c (c + 1)).obj Y)).obj ((moduleWindowLift ρ P 0 c).obj A))) :=
  rfl

omit [ConnectedSpace (PrimeSpectrum H)]
  [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))] in
/-- Universal classes of a window are universal after the comparison with the lift of delta. -/
theorem bijOn_step_gradedPost (Y : (windowModules ρ P c (c + 1)).FullSubcategory)
    (e : (moduleWindowLift ρ P c (c + 1)).obj Y ≅ stepDeltaModule ρ c)
    (T : (windowModules ρ P 0 c).FullSubcategory ⥤ (windowModules ρ P 0 (c + 1)).FullSubcategory)
    (ψ : ∀ (A : (windowModules ρ P 0 c).FullSubcategory) (n : ℕ),
      Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
          ((moduleWindowLift ρ P 0 (c + 1)).obj (T.obj A)))
        (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
          ((moduleWindowLift ρ P c (c + 1)).obj Y)).obj ((moduleWindowLift ρ P 0 c).obj A)) n)
    (K : ∀ (Z : (windowModules ρ P 0 (c + 1)).FullSubcategory)
      (A : (windowModules ρ P 0 c).FullSubcategory),
      Set (∀ n, Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
          ((moduleWindowLift ρ P 0 (c + 1)).obj Z))
        (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
          ((moduleWindowLift ρ P c (c + 1)).obj Y)).obj ((moduleWindowLift ρ P 0 c).obj A)) n))
    (hK : ∀ Z A, HEq (K Z A) (SetLike.coe (windowKinds ρ P Z Y A)))
    (huniv : ∀ A Z, Set.BijOn
      (fun f : Z ⟶ T.obj A => gradedPre ((modulePullback (graphComp ρ 0 c (c + 1))).map
        ((moduleWindowLift ρ P 0 (c + 1)).map f)) (ψ A)) Set.univ (K Z A))
    (A : (windowModules ρ P 0 c).FullSubcategory)
    (Z : (windowModules ρ P 0 (c + 1)).FullSubcategory) :
    Set.BijOn
      (fun f : Z ⟶ T.obj A => gradedPre ((modulePullback (graphComp ρ 0 c (c + 1))).map
        ((moduleWindowLift ρ P 0 (c + 1)).map f)) (gradedPost (ψ A)
          (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).mapIso e).app
            ((moduleWindowLift ρ P 0 c).obj A)).hom))
      Set.univ (codimensionClasses (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c))
        ((moduleWindowLift ρ P 0 (c + 1)).obj Z)
        (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
          (stepDeltaModule ρ c)).obj ((moduleWindowLift ρ P 0 c).obj A)) : Set _) :=
  bijOn_gradedPost_codimensionClasses
    (fun f : Z ⟶ T.obj A => (modulePullback (graphComp ρ 0 c (c + 1))).map
      ((moduleWindowLift ρ P 0 (c + 1)).map f)) _
    (((eq_of_heq (hK Z A)).trans (coe_windowKinds_step ρ c P Z Y A)) ▸ huniv A Z)

set_option maxHeartbeats 400000 in
-- the instances of six categories of modules are found
include hG in
/-- **The normalised step for universal classes of a window.** -/
theorem exists_windowStep_at
    (Y : (windowModules ρ P c (c + 1)).FullSubcategory)
    (e : (moduleWindowLift ρ P c (c + 1)).obj Y ≅ stepDeltaModule ρ c)
    (T : (windowModules ρ P 0 c).FullSubcategory ⥤ (windowModules ρ P 0 (c + 1)).FullSubcategory)
    (G : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 (c + 1))) ⥤
      SheafOfModules.{u}
        (differentialOperatorSheaf (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c)))
    (hGdef : G = modulePullback (graphComp ρ 0 c (c + 1)))
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (B : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ c (c + 1))) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 c)) ⥤
        SheafOfModules.{u}
          (differentialOperatorSheaf (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c)))
    (hB : B = externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c))
    [∀ M, (B.obj M).Additive] [∀ M, PreservesFiniteLimits (B.obj M)]
    [∀ M, PreservesFiniteColimits (B.obj M)]
    [∀ N, (B.flip.obj N).Additive] [∀ N, PreservesFiniteLimits (B.flip.obj N)]
    [∀ N, PreservesFiniteColimits (B.flip.obj N)]
    (ψ : ∀ (A : (windowModules ρ P 0 c).FullSubcategory) (n : ℕ),
      Ext (G.obj ((moduleWindowLift ρ P 0 (c + 1)).obj (T.obj A)))
        ((B.obj ((moduleWindowLift ρ P c (c + 1)).obj Y)).obj
          ((moduleWindowLift ρ P 0 c).obj A)) n)
    (K : ∀ (Z : (windowModules ρ P 0 (c + 1)).FullSubcategory)
      (A : (windowModules ρ P 0 c).FullSubcategory),
      Set (∀ n, Ext (G.obj ((moduleWindowLift ρ P 0 (c + 1)).obj Z))
        ((B.obj ((moduleWindowLift ρ P c (c + 1)).obj Y)).obj
          ((moduleWindowLift ρ P 0 c).obj A)) n))
    (hK : ∀ Z A, HEq (K Z A) (SetLike.coe (windowKinds ρ P Z Y A)))
    (huniv : ∀ A Z, Set.BijOn
      (fun f : Z ⟶ T.obj A =>
        gradedPre (G.map ((moduleWindowLift ρ P 0 (c + 1)).map f)) (ψ A))
      Set.univ (K Z A))
    (hnat : ∀ {A A' : (windowModules ρ P 0 c).FullSubcategory} (g : A ⟶ A'),
      gradedPre (G.map ((moduleWindowLift ρ P 0 (c + 1)).map (T.map g))) (ψ A') =
        gradedPost (ψ A) ((B.obj ((moduleWindowLift ρ P c (c + 1)).obj Y)).map
          ((moduleWindowLift ρ P 0 c).map g)))
    (l₀ : (windowModules ρ P 0 c).ι ⋙ graphLift ρ 0 c ≅
      (windowModules ρ P 0 c).ι ⋙ modulePullback (graphLattice ρ 0 c))
    (l₁ : (windowModules ρ P 0 (c + 1)).ι ⋙ graphLift ρ 0 (c + 1) ≅
      (windowModules ρ P 0 (c + 1)).ι ⋙ modulePullback (graphLattice ρ 0 (c + 1)))
    (γ : Ext (structureModule (ρ.latticeAmbient (c + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion c k)).obj
        (structureModule (ρ.latticeAmbient c k))) (stepCodimension ρ c))
    (hγ : IsFundamentalClass γ)
    (u : G.obj ((modulePullback (graphLattice ρ 0 (c + 1))).obj
        (structureModule (ρ.latticeAmbient (c + 1) k))) ≅
      (B.obj (structureModule (graphAmbient ρ c (c + 1)))).obj
        ((modulePullback (graphLattice ρ 0 c)).obj (structureModule (ρ.latticeAmbient c k)))) :
    ∃ (n : ℕ) (hn : n + jetsDimension k H (2 * c) = stepDimension ρ c)
      (ε : T ⋙ moduleWindowLift ρ P 0 (c + 1) ≅ (windowModules ρ P 0 c).ι ⋙ stepPush ρ c)
      (κ : Ext ((moduleWindowLift ρ P c (c + 1)).obj Y) (stepPointModule ρ c)
        (jetsDimension k H (2 * c)))
      (w : Ext (structureModule (graphAmbient ρ c (c + 1))) (stepPointModule ρ c)
        (stepDimension ρ c + stepCodimension ρ c)),
      w ≠ 0 ∧ (∀ A m, m ≠ n → ψ A m = 0) ∧
      ∀ (A : (windowModules ρ P 0 c).FullSubcategory) {l r q : ℕ}
        (z : Ext (structureModule (ρ.latticeAmbient c k)) A.obj l)
        (hr : stepCodimension ρ c + l = r) (hq : r + stepDimension ρ c = q),
        (((γ.comp (z.mapExactFunctor (pushforwardDModule (ρ.ambientInclusion c k)))
            hr).mapExactFunctor (modulePullback (graphLattice ρ 0 (c + 1)))).mapExactFunctor G).comp
          ((Ext.mk₀ (G.map (ε.inv.app A))).comp ((ψ A n).comp
            ((κ.mapExactFunctor (B.flip.obj ((moduleWindowLift ρ P 0 c).obj A))).comp
              (Ext.mk₀ ((B.obj (stepPointModule ρ c)).map (l₀.hom.app A))) (add_zero _)) hn)
              (zero_add _)) hq =
          (Ext.mk₀ u.hom).comp
            ((w.mapExactFunctor (B.flip.obj ((modulePullback (graphLattice ρ 0 c)).obj
                (structureModule (ρ.latticeAmbient c k))))).comp
              ((z.mapExactFunctor (modulePullback (graphLattice ρ 0 c))).mapExactFunctor
                (B.obj (stepPointModule ρ c))) rfl)
            (show 0 + (stepDimension ρ c + stepCodimension ρ c + l) = q by omega) := by
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient c k))
  have hn : stepDimension ρ c - jetsDimension k H (2 * c) + jetsDimension k H (2 * c) =
      stepDimension ρ c :=
    Nat.sub_add_cancel (jetsDimension_le_stepDimension ρ c)
  refine (exists_stepPointClass ρ c).elim fun w hw => ?_
  refine (exists_stepKappa_injective ρ c hG P).elim fun κ hκ => ?_
  obtain ⟨γ', hγ'⟩ := exists_class_of_comp (pushforwardDModule (ρ.ambientInclusion c k))
    (modulePullback (graphLattice ρ 0 (c + 1))) (R := stepPush ρ c) rfl γ
    (transferPullbackEvalIso (graphLattice ρ 0 (c + 1)))
  refine exists_step_of_transport B (pushforwardDModule (ρ.ambientInclusion c k))
    (modulePullback (graphLattice ρ 0 (c + 1))) G (modulePullback (graphLattice ρ 0 c))
    (K := moduleWindowLift ρ P 0 (c + 1)) (L := moduleWindowLift ρ P 0 c) (R := stepPush ρ c) rfl
    e l₀ hn ψ ?_ hnat κ hw γ (transferPullbackEvalIso (graphLattice ρ 0 (c + 1))) hγ' u ?_
  · intro A m hm
    subst hGdef hB
    exact eq_zero_of_gradedPost_eq_zero
      (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).mapIso e).app
        ((moduleWindowLift ρ P 0 c).obj A)) (eq_zero_of_step_universal ρ c hG P T A
          (stepProduct_eq ρ c P A) _ (bijOn_step_gradedPost ρ c P Y e T ψ K hK huniv A) hn hm)
  · subst hGdef hB
    intro u' p hp hpn
    have := isClosedImmersion_stepPoint ρ c
    have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (stepPoint ρ c)
    have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion (stepPoint ρ c)
    have := SheafOfModules.isGrothendieckAbelian
      (differentialOperatorSheaf (graphAmbient ρ c (c + 1)))
    have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (graphAmbient ρ 0 c))
    refine (exists_stepPushClasses ρ c).elim fun τ hτ => ?_
    refine (exists_stepUnitClasses ρ c).elim fun σ hσ => ?_
    have : ∀ A : (windowModules ρ P 0 c).FullSubcategory, FiniteDimensional k
        ((windowModules ρ P 0 c).ι.obj A ⟶ (windowModules ρ P 0 c).ι.obj A) :=
      fun A => finiteDimensional_hom_of_isSatakeModule hG P ρ c
        (M := (windowModules ρ P 0 c).ι.obj A) (N := (windowModules ρ P 0 c).ι.obj A)
        A.property.1 A.property.1
    have : ∀ A : (windowModules ρ P 0 c).FullSubcategory, FiniteDimensional k
        ((stepPush ρ c).obj ((windowModules ρ P 0 c).ι.obj A) ⟶
          (stepPush ρ c).obj ((windowModules ρ P 0 c).ι.obj A)) :=
      finiteDimensional_hom_stepPush ρ c hG P
    have hbij := bijOn_step_gradedPost ρ c P Y e T ψ K hK huniv
    exact exists_normalised_point_step (modulePullback (graphComp ρ 0 c (c + 1))) (stepPush ρ c)
      (pushforwardDModule (stepPoint ρ c))
      (externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c))
      (modulePullback (graphLattice ρ 0 c)) k (windowModules ρ P 0 c).ι (moduleWindowLift ρ P 0 c)
      (T ⋙ moduleWindowLift ρ P 0 (c + 1)) p
      (fun A => surjective_step_universal ρ c hG P T A (stepProduct_eq ρ c P A) _ (hbij A) l₁ hn
        (hp A))
      hpn κ l₀ hn (fun A => exists_stepLift ρ c hG P l₀ κ A (hκ A) hn)
      (fun A => nonempty_step_universal_iso ρ c hG P T A (stepProduct_eq ρ c P A) _ (hbij A) l₁)
      (even_stepDimension ρ c) τ hτ.1 hτ.2.1 hτ.2.2.1 σ hσ.1 hσ.2.1 hσ.2.2 w
      (fun A => injective_fullSubcategory
        (externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c))
        (modulePullback (graphLattice ρ 0 c)) A w (injective_comp_stepPointClass ρ c hG P hw A))
      (fun A => (nonempty_pointProduct_pullback_iso P ρ c A.property l₀).some)
      (surjective_map_pushforward_stepPoint ρ c P) u' γ' (add_comm _ _)
      (hτ.2.2.2 _ _ _ _ (add_comm _ _)) (bijective_comp_map_stepPush ρ c γ hγ hγ')
      exists_natIso_app_structureModule

end SatakePackage.LanglandsSatake

end
