import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.CycleImages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.RestrictedClasses

/-!
# Direct images of the classes of Koszul cycles

The classes of the Koszul cycles of a cube are extensions of the value of an exact functor on the
first vertex, as in `Closing.RestrictedClasses`. They are compatible with the direct images of
extensions for two other exact functors, as the restrictions to an open part.

## Main results

* `StatementNotions.WebsterWilliamson.extPull_extImage`: inverse images and direct images of classes
  commute.
* `StatementNotions.WebsterWilliamson.extImage_mem_restrictedClasses`: direct images respect the
  classes of Koszul cycles.
-/

universe w w' v v' u u'

open CategoryTheory Abelian Limits TensorProduct

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Edge EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B] {A₁ : Type u} [Category.{v} A₁] [Abelian A₁] [HasExt.{w} A₁]
  {B₁ : Type u'} [Category.{v'} B₁] [Abelian B₁] [HasExt.{w'} B₁] {R : Type} [CommRing R]
  [Linear R A] [Linear R B] [Linear R A₁] [Linear R B₁] {K : Type} [Field K] [Algebra R K]
  {G : A ⥤ B} [G.Additive] [G.Linear R] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {G₁ : A₁ ⥤ B₁} [G₁.Additive] [G₁.Linear R] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  (V : A ⥤ A₁) [V.Additive] [V.Linear R] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  (W : B ⥤ B₁) [W.Additive] [W.Linear R] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  (β : V ⋙ G₁ ⟶ G ⋙ W) {L M L₂ : A} {L₁ : A₁} {L' M' L₂' : B} {L₁' : B₁} {f : V.obj L ≅ L₁}
  {r : L ⟶ M} (hM : ∀ X n, Function.Bijective (V.mapExtAddHom X M n)) {f' : W.obj L' ≅ L₁'}
  {r' : L' ⟶ M'} (hM' : ∀ X n, Function.Bijective (W.mapExtAddHom X M' n)) {d : ℕ}
  {τ : Ext M L₂ d} {τ' : Ext M' L₂' d} {e₁ : G₁.obj L₁ ⟶ L₁'} {e₂ : G.obj L₂ ⟶ L₂'}
  {m : G.obj M ⟶ M'}
  (hm : G₁.map (f.inv ≫ V.map r) ≫ β.app M ≫ W.map m = e₁ ≫ f'.inv ≫ W.map r')
  (hτ : (τ.mapExactFunctor G).comp (Ext.mk₀ e₂) (add_zero d) =
    (Ext.mk₀ m).comp τ' (zero_add d))

include hm hτ in
/-- Inverse images and direct images of classes commute. -/
theorem extPull_extImage [EnoughInjectives A] {Y : A} {Y₁ : A₁} {Y' : B} {Y₁' : B₁}
    {s : Y' ⟶ G.obj Y} {s₁ : Y₁' ⟶ G₁.obj Y₁} {p : V.obj Y ≅ Y₁} {q : W.obj Y' ≅ Y₁'}
    (hs : s₁ ≫ G₁.map p.inv ≫ β.app Y = q.inv ≫ W.map s) {n n' : ℕ} (h : n + d = n')
    (y : K ⊗[R] Ext Y₁ L₁ n) :
    extPull G R K (Ext.mk₀ e₂) s (add_zero n') (extImage R K V f r hM τ p h y) =
      extImage R K W f' r' hM' τ' q h (extPull G₁ R K (Ext.mk₀ e₁) s₁ (add_zero n) y) := by
  have := comp_preservesFiniteLimits V G₁
  have := comp_preservesFiniteColimits V G₁
  have := comp_preservesFiniteLimits G W
  have := comp_preservesFiniteColimits G W
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a y =>
    refine congrArg (a ⊗ₜ ·) ?_
    let z := extLift R V p f r (hM Y) n y
    let z' := extLift R W q f' r' (hM' Y') n (((Ext.mk₀ s₁).comp (y.mapExactFunctor G₁)
      (zero_add n)).comp (Ext.mk₀ e₁) (add_zero n))
    change ((Ext.mk₀ s).comp ((z.comp τ h).mapExactFunctor G) (zero_add n')).comp (Ext.mk₀ e₂)
      (add_zero n') = z'.comp τ' h
    have hz : ((Ext.mk₀ s).comp (z.mapExactFunctor G) (zero_add n)).comp (Ext.mk₀ m)
        (add_zero n) = z' := by
      have h₁ := mapExactFunctor_comp_mk₀_app β z
      have h₂ := congrArg (Ext.mapExactFunctor G₁)
        (extMap_extLift (e := p) (f := f) (r := r) (h := hM Y) R V y)
      rw [mapExactFunctor_functor_comp, mapExactFunctor_functor_comp] at h₁
      rw [extMap_apply, Iso.refl_hom, Ext.comp_mk₀_id, Ext.mapExactFunctor_comp,
        Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀] at h₂
      refine (eq_extLift_iff R W).2 ?_
      rw [extMap_apply, Iso.refl_hom, Ext.comp_mk₀_id]
      simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀,
        Ext.comp_assoc_of_third_deg_zero, ← hm, Ext.mk₀_comp_mk₀_assoc, ← hs]
      rw [← Ext.mk₀_comp_mk₀_assoc s₁, ← Ext.mk₀_comp_mk₀_assoc (G₁.map p.inv),
        ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (β.app Y)), ← h₁,
        Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero
          (Ext.mk₀ (G₁.map p.inv)), h₂, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    rw [← hz, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero,
      Ext.comp_assoc_of_third_deg_zero, hτ, Ext.comp_assoc_of_third_deg_zero]
    rw [← Ext.comp_assoc_of_second_deg_zero]
    exact (Ext.comp_assoc _ _ _ (zero_add n) h (by omega)).symm

variable {N : ℕ} {Z : Finset (Fin N) ⥤ A ⥤ A} {Y : A} {t : Y ⟶ Y} {X : A} {s : X ⟶ (Z.obj ∅).obj Y}
  {X' : B} {g : X' ⟶ G.obj X} {α : K} {j n n' : ℕ} (hn : n + d = n')
  {Z₁ : Finset (Fin N) ⥤ A₁ ⥤ A₁} {Y₁ : A₁} {t₁ : Y₁ ⟶ Y₁}
  {q : ∀ B : Finset (Fin N), V.obj ((Z.obj B).obj Y) ≅ (Z₁.obj B).obj Y₁}
  (hq : ∀ {B B' : Finset (Fin N)} (b : B ⟶ B'),
    (Z₁.map b).app Y₁ ≫ (q B').inv = (q B).inv ≫ V.map ((Z.map b).app Y))
  (ht : ∀ B, (Z₁.obj B).map t₁ ≫ (q B).inv = (q B).inv ≫ V.map ((Z.obj B).map t)) {X₁ : A₁}
  {s₁ : X₁ ⟶ (Z₁.obj ∅).obj Y₁} {p : X₁ ⟶ V.obj X} (hp : s₁ ≫ (q ∅).inv = p ≫ V.map s) {X₁' : B₁}
  {g₁ : X₁' ⟶ G₁.obj X₁} {i : W.obj X' ≅ X₁'}
  (hi : g₁ ≫ G₁.map p ≫ β.app X = i.inv ≫ W.map g)

include hm hτ hq ht hp hi in
/-- Direct images respect the classes of Koszul cycles. -/
theorem extImage_mem_restrictedClasses [EnoughInjectives A] [HasFiniteBiproducts A₁]
    (hP₁ : ∀ p : ℤ, 0 < p → (cubeComplex.obj (Z₁.flip.obj Y₁)).ExactAt p)
    (h₁ : IsIso (G₁.map (cyclesVertex (Z₁.flip.obj Y₁)))) (hn' : j + n + d = j + n')
    {v : ∀ B : Finset (Fin N), K ⊗[R] Ext ((Z₁.obj B).obj Y₁) L₁ (j + n)}
    {z : K ⊗[R] Ext X₁' L₁' n} (hv : (v, z) ∈ restrictedClasses R G₁ Z₁ t₁ s₁ g₁ e₁ α j n) :
    (fun B ↦ extImage R K V f r hM τ (q B) hn' (v B), extImage R K W f' r' hM' τ' i hn z) ∈
      restrictedClasses R G Z t s g e₂ α j n' := by
  have := Abelian.hasFiniteBiproducts (C := A)
  rw [restrictedClasses_eq hP₁ h₁] at hv
  refine (Submodule.mem_iInf _).2 fun hP ↦ (Submodule.mem_iInf _).2 fun h ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hv
  let P := Z.flip.obj Y
  let P₁ := Z₁.flip.obj Y₁
  let q' : P₁ ≅ P ⋙ V := NatIso.ofComponents (fun B ↦ (q B).symm) fun b ↦ hq b
  have hq' : Z₁.flip.map t₁ ≫ q'.hom = q'.hom ≫ Functor.whiskerRight (Z.flip.map t) V :=
    NatTrans.ext (funext ht)
  refine ⟨_, hy.image_vertexSum V f r hM τ q' hP hP₁ hq' hn hn' rfl, ?_⟩
  exact extPull_extImage V W β hM hM' hm hτ (toCubeCycles_naturality V q'.hom W β h h₁ hp hi) hn y

end StatementNotions.WebsterWilliamson
