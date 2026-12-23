import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransport
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionLift
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Pullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ChernCentral
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FundamentalFamilyDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PushforwardTransport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapMovedClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorSwap
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The exchange of the Künneth equivalences

Let `σ`, `σ'` be closed immersions of `X × Y` and `Y × X` and `t` an isomorphism of their targets
over the exchange of the factors.  If on the two modules the projections to the odd degrees exist,
one map of the direct images of `A ⊠ B` and `B ⊠ A` over `t` exchanges the Künneth equivalences of
the two, without sign, whatever fundamental families and isomorphisms of the sources these use.

## Main results

* `LanglandsSatake.exists_map_kunneth_exchange`: the map for formal data.
* `LanglandsSatake.exists_fundamentalFamily_exchange`: two fundamental families over `t` differ by
  a map of their sources.
* `LanglandsSatake.exists_swap_kunneth`: the exchange.
* `LanglandsSatake.symm_eq_comm_symm_of_exchange`, `LanglandsSatake.symm_movedBack_eq`: the same
  for the inverse equivalences, read on classes moved back.
-/

noncomputable section

universe t w w₁ w₂ v v' v₁ v₁' v₂ v₂' u u' u₁ u₁' u₂ u₂'

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Curry

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u}
  [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- An exchange of functors of pairs over the exchange of the arguments, curried. -/
def curryFlipExchangeIso (G : B × A ⥤ D) (H : A × B ⥤ C) (e : D ⥤ C)
    (κ : G ⋙ e ≅ CategoryTheory.Prod.swap B A ⋙ H) :
    Functor.curry.obj G ⋙ (Functor.whiskeringRight A D C).obj e ≅ (Functor.curry.obj H).flip :=
  NatIso.ofComponents
    (fun N => NatIso.ofComponents (fun M => κ.app (N, M)) fun {M M'} a => by
      simpa using κ.hom.naturality ((𝟙 N, a) : (N, M) ⟶ (N, M')))
    fun {N N'} b => by
      ext M
      simpa using κ.hom.naturality ((b, 𝟙 M) : (N, M) ⟶ (N', M))

/-- A symmetry of a curried functor of pairs, natural in both arguments, uncurried. -/
def curryUncurrySwapIso {E : Type u'} [Category.{v'} E] (T : A × A ⥤ E)
    (σ : ∀ M N, ((Functor.curry.obj T).obj M).obj N ≅ ((Functor.curry.obj T).obj N).obj M)
    (hl : ∀ {M M'} (φ : M ⟶ M') (N : A), ((Functor.curry.obj T).map φ).app N ≫ (σ M' N).hom =
      (σ M N).hom ≫ ((Functor.curry.obj T).obj N).map φ)
    (hr : ∀ {M M'} (N : A) (φ : M ⟶ M'), ((Functor.curry.obj T).obj N).map φ ≫ (σ N M').hom =
      (σ N M).hom ≫ ((Functor.curry.obj T).map φ).app N) :
    T ≅ CategoryTheory.Prod.swap A A ⋙ T :=
  NatIso.ofComponents (fun P => σ P.1 P.2) fun {P Q} g => by
    let G := Functor.curry.obj T
    have h : T.map g = (G.map g.1).app P.2 ≫ (G.obj Q.1).map g.2 := by
      change _ = T.map ((g.1, 𝟙 P.2) : P ⟶ (Q.1, P.2)) ≫ T.map ((𝟙 Q.1, g.2) : (Q.1, P.2) ⟶ Q)
      rw [← T.map_comp]
      exact congrArg T.map (Prod.ext (Category.comp_id g.1).symm (Category.id_comp g.2).symm)
    have h' : T.map ((CategoryTheory.Prod.swap A A).map g) =
        (G.obj P.2).map g.1 ≫ (G.map g.2).app Q.1 := by
      change _ = T.map ((𝟙 P.2, g.1) : (P.2, P.1) ⟶ (P.2, Q.1)) ≫
        T.map ((g.2, 𝟙 Q.1) : (P.2, Q.1) ⟶ (Q.2, Q.1))
      rw [← T.map_comp]
      exact congrArg T.map (Prod.ext (Category.id_comp g.2).symm (Category.comp_id g.1).symm)
    change T.map g ≫ (σ Q.1 Q.2).hom =
      (σ P.1 P.2).hom ≫ T.map ((CategoryTheory.Prod.swap A A).map g)
    rw [h, h', Category.assoc, hr Q.1 g.2, ← Category.assoc, hl g.1 P.2, Category.assoc]

/-- A natural isomorphism to a product of functors followed by a symmetric functor of pairs,
read over the exchange of the arguments. -/
def prodExchangeIso {E : Type u'} [Category.{v'} E] {Q : B × A ⥤ E} {r₁ : A ⥤ C} {r₂ : B ⥤ C}
    {q₁ : B ⥤ C} {q₂ : A ⥤ C} {T : C × C ⥤ E} (e : Q ≅ q₁.prod q₂ ⋙ T) (c₁ : q₁ ≅ r₂)
    (c₂ : q₂ ≅ r₁) (s : T ≅ CategoryTheory.Prod.swap C C ⋙ T) :
    Q ≅ CategoryTheory.Prod.swap B A ⋙ (r₁.prod r₂ ⋙ T) :=
  e ≪≫ Functor.isoWhiskerRight (NatIso.prod c₁ c₂) _ ≪≫ Functor.isoWhiskerLeft _ s

end Curry

section Products

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w} C₂] [EnoughInjectives C₂]
  {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  {D' : Type u'} [Category.{v'} D'] [Abelian D'] [Linear k D'] [HasExt.{w} D']
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B' : C₂ ⥤ C₁ ⥤ D') [∀ X, (B'.obj X).Additive] [∀ X, (B'.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B'.obj X)] [∀ X, PreservesFiniteColimits (B'.obj X)]
  [∀ Y, (B'.flip.obj Y).Additive] [∀ Y, (B'.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B'.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B'.flip.obj Y)]
  (G : D' ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : B' ⋙ (Functor.whiskeringRight C₁ D' D).obj G ≅ B.flip)

/-- **The exchange of products of families without sign.** -/
theorem exists_exchange_productClasses {O₁ M : C₁} {O₂ N : C₂} (π : M ⟶ M) (π' : N ⟶ N)
    (hπ : ∀ (p : ℕ) (a : Ext.{w} O₁ M p),
      a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0)
    (hπ' : ∀ (q : ℕ) (b : Ext.{w} O₂ N q),
      b.comp (Ext.mk₀ π') (add_zero q) = if Odd q then b else 0) :
    ∃ w : (B.obj M).obj N ⟶ G.obj ((B'.obj N).obj M), ∀ a b,
      gradedPost (productClasses k B O₁ M O₂ N a b) w =
        gradedPre ((η.inv.app O₂).app O₁) (LanglandsSatake.gradedMap G
            (productClasses k B' O₂ N O₁ M b a)) := by
  obtain ⟨w, hw⟩ := exists_exchange_map (k := k) B B' G η π π' hπ hπ'
  refine ⟨w, fun a b => funext fun n => ?_⟩
  simp only [productClasses, LinearMap.mk₂_apply, gradedPre, gradedPost, LanglandsSatake.gradedMap,
      gradedComp_eq]
  rw [finset_sum_comp]
  refine Eq.trans ?_ (congrArg (fun z => (Ext.mk₀ _).comp z (zero_add n))
    (map_sum (G.mapExtAddHom ((B'.obj O₂).obj O₁) ((B'.obj N).obj M) n) _ _)).symm
  rw [comp_finset_sum]
  refine Finset.sum_nbij' Prod.swap Prod.swap (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => x.swap_swap) (fun x _ => x.swap_swap) fun x hx => ?_
  · exact Finset.HasAntidiagonal.mem_antidiagonal.2 (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      dsimp only [Prod.fst_swap, Prod.snd_swap]
      omega)
  · exact Finset.HasAntidiagonal.mem_antidiagonal.2 (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      dsimp only [Prod.fst_swap, Prod.snd_swap]
      omega)
  · have h : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have h' : x.2 + x.1 = n := by omega
    simp only [compIn, Prod.fst_swap, Prod.snd_swap, dif_pos h, dif_pos h']
    exact hw h h' (a x.1) (b x.2)

end Products

section Moved

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  {C' : Type u₁'} [Category.{v₁'} C'] [Abelian C'] [EnoughInjectives C'] [HasExt.{w} C']
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w} D]
  {D' : Type u₂'} [Category.{v₂'} D'] [Abelian D'] [HasExt.{w} D']
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (F' : C' ⥤ D') [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  (G : C' ⥤ C) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (T : D' ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (ν : F' ⋙ T ≅ G ⋙ F) {O M : C} {O' M' : C'} {OW : D} {OW' : D'} (v : OW ⟶ T.obj OW')
  (γ : ∀ c, Ext.{w} OW (F.obj O) c) (γ' : ∀ c, Ext.{w} OW' (F'.obj O') c)
  (δ : O ≅ G.obj O') (w₁ : M ⟶ G.obj M')
  (hcentral : ∀ a : O ⟶ O, ∃ θ : 𝟭 C ⟶ 𝟭 C, θ.app O = a)
  (hψ : ∃ ψ : O ⟶ G.obj O',
    gradedPre v (gradedPost (LanglandsSatake.gradedMap T γ') (ν.hom.app O')) = gradedPost γ (F.map
        ψ))

include hcentral hψ in
/-- **The map that carries Gysin classes to moved Gysin classes.** The mismatch of the two families
acts through an endomorphism of the identity. -/
theorem exists_map_gysin_exchange : ∃ w₀ : F.obj M ⟶ T.obj (F'.obj M'),
    ∀ (z : ∀ l, Ext.{w} O M l) (z' : ∀ l, Ext.{w} O' M' l),
      gradedPost z w₁ = gradedPre δ.hom (LanglandsSatake.gradedMap G z') →
        gradedPost (gradedComp γ (LanglandsSatake.gradedMap F z)) w₀ =
          gradedPre v (LanglandsSatake.gradedMap T (gradedComp γ' (LanglandsSatake.gradedMap F'
              z'))) := by
  obtain ⟨ψ, hψ⟩ := hψ
  obtain ⟨θ, hθ⟩ := hcentral (ψ ≫ δ.inv)
  refine ⟨F.map (w₁ ≫ θ.app (G.obj M')) ≫ ν.inv.app M', fun z z' h => ?_⟩
  have hψ' : δ.hom ≫ θ.app (G.obj O') = ψ := by
    refine (θ.naturality δ.hom).trans ?_
    rw [hθ]
    exact (Category.assoc _ _ _).trans (by rw [Functor.id_map, δ.inv_hom_id, Category.comp_id])
  have hz : gradedPost z (w₁ ≫ θ.app (G.obj M')) = gradedPre ψ (LanglandsSatake.gradedMap G
      z') := by
    have hn := gradedMap_naturality θ (LanglandsSatake.gradedMap G z')
    rw [gradedMap_id] at hn
    rw [← gradedPost_gradedPost, h, gradedPre_gradedPost, ← hψ', ← gradedPre_gradedPre]
    exact congrArg (gradedPre δ.hom) hn
  have hsq := gradedMap_square F' T G F ν.hom z'
  rw [← gradedPost_gradedPost, ← gradedComp_gradedPost, ← gradedMap_gradedPost, hz,
    gradedMap_gradedPre, ← gradedPost_gradedComp, ← hψ, gradedPre_gradedComp,
    gradedPost_gradedComp, ← hsq, gradedComp_gradedPost, gradedPre_gradedPost,
    gradedPost_gradedPost, ν.hom_inv_id_app, gradedMap_gradedComp]
  exact congrArg (gradedPre v) (gradedPost_id _)

variable {k : Type t} [Field k] [Linear k D] [Linear k D']
  {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (f : HA → HB → ∀ l, Ext.{w} O M l) (f' : HB → HA → ∀ l, Ext.{w} O' M' l)
  (hf : ∀ x y, gradedPost (f x y) w₁ = gradedPre δ.hom (LanglandsSatake.gradedMap G (f' y x)))
  (e : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{w} OW (F.obj M) n)
  (he : ∀ x y, e (x ⊗ₜ y) = gradedComp γ (LanglandsSatake.gradedMap F (f x y)))
  (e' : HB ⊗[k] HA ≃ₗ[k] ∀ n, Ext.{w} OW' (F'.obj M') n)
  (he' : ∀ y x, e' (y ⊗ₜ x) = gradedComp γ' (LanglandsSatake.gradedMap F' (f' y x)))

include hcentral hψ hf he he' in
/-- **One map exchanges two Künneth equivalences.** -/
theorem exists_map_kunneth_exchange : ∃ w₀ : F.obj M ⟶ T.obj (F'.obj M'),
    ∀ z, gradedPost (e z) w₀ = gradedPre v (LanglandsSatake.gradedMap T
        (e' (TensorProduct.comm k _ _ z))) := by
  obtain ⟨w₀, hw⟩ := exists_map_gysin_exchange F F' G T ν v γ γ' δ w₁ hcentral hψ
  refine ⟨w₀, fun z => ?_⟩
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact funext fun n => by simp [gradedPre, gradedPost, LanglandsSatake.gradedMap,
        Ext.mapExactFunctor_zero]
  | tmul x y => rw [TensorProduct.comm_tmul, he, he', hw _ _ (hf x y)]
  | add z z' hz hz' =>
    simp only [map_add, gradedMap_add, gradedPre_add, ← hz, ← hz']
    exact funext fun n => Ext.add_comp _ _ _ _

variable {P : C} {P' : C'} (v₀ : O ≅ P) (v₀' : O' ≅ P') (δ₀ : P ≅ G.obj P')
  (p : HA → HB → ∀ l, Ext.{w} P M l) (p' : HB → HA → ∀ l, Ext.{w} P' M' l)
  (hp : ∀ x y, gradedPost (p x y) w₁ = gradedPre δ₀.hom (LanglandsSatake.gradedMap G (p' y x)))
  (hep : ∀ x y, e (x ⊗ₜ y) = gradedComp γ (LanglandsSatake.gradedMap F (gradedPre v₀.hom (p x y))))
  (hep' : ∀ y x, e' (y ⊗ₜ x) = gradedComp γ' (LanglandsSatake.gradedMap F' (gradedPre v₀'.hom
      (p' y x))))

omit δ in
include hcentral hψ hp hep hep' in
/-- **One map exchanges two Künneth equivalences of products.** The units of the two products may be
any isomorphisms. -/
theorem exists_map_products_exchange : ∃ w₀ : F.obj M ⟶ T.obj (F'.obj M'),
    ∀ z, gradedPost (e z) w₀ = gradedPre v (LanglandsSatake.gradedMap T
        (e' (TensorProduct.comm k _ _ z))) :=
  exists_map_kunneth_exchange F F' G T ν v γ γ' (v₀ ≪≫ δ₀ ≪≫ G.mapIso v₀'.symm) w₁ hcentral hψ
    (fun x y => gradedPre v₀.hom (p x y)) (fun y x => gradedPre v₀'.hom (p' y x))
    (fun x y => by
      rw [gradedPre_gradedPost, hp, gradedMap_gradedPre, gradedPre_gradedPre, gradedPre_gradedPre]
      refine congrArg (fun h => gradedPre h _) ?_
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
        ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id])
    e hep e' hep'

end Moved

section Symm

variable {k : Type t} [Field k] {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  [HasExt.{w} D] {D' : Type u₂'} [Category.{v₂'} D'] [Abelian D'] [Linear k D'] [HasExt.{w} D']
  (T : D' ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {OW N : D} {OW' N' : D'} {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB]
  [Module k HB] {e : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{w} OW N n}
  {e' : HB ⊗[k] HA ≃ₗ[k] ∀ n, Ext.{w} OW' N' n} {v : OW ⟶ T.obj OW'} {w₀ : N ⟶ T.obj N'}
  (hw : ∀ z, gradedPost (e z) w₀ = gradedPre v (LanglandsSatake.gradedMap T (e'
      (TensorProduct.comm k _ _ z))))
  (hinj : Function.Injective fun y : ∀ n, Ext.{w} OW' N' n => gradedPre v
      (LanglandsSatake.gradedMap T y))

include hw hinj in
/-- **The exchange of the inverse equivalences.** -/
theorem symm_eq_comm_symm_of_exchange {z : ∀ n, Ext.{w} OW N n}
    {y : ∀ n, Ext.{w} OW' N' n} (h : gradedPre v (LanglandsSatake.gradedMap T y) = gradedPost z
        w₀) :
    e'.symm y = TensorProduct.comm k _ _ (e.symm z) :=
  e'.symm_apply_eq.2 (hinj (h.trans (by
    conv_lhs => rw [← e.apply_symm_apply z]
    exact hw _)))

end Symm

section MovedBack

variable {k : Type t} [Field k] {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  [HasExt.{t} D] {D' : Type u₂'} [Category.{v₂'} D'] [Abelian D'] [Linear k D'] [HasExt.{t} D']
  (T : D' ⥤ D) [T.Additive] [T.Linear k] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {OW N : D} {OW' N' : D'} {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB]
  [Module k HB] {e : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{t} OW N n}
  {e' : HB ⊗[k] HA ≃ₗ[k] ∀ n, Ext.{t} OW' N' n} {v : OW ⟶ T.obj OW'} {w₀ : N ⟶ T.obj N'}
  (hS : ∀ M n, Function.Bijective fun y : Ext.{t} OW' M n =>
    (Ext.mk₀ v).comp (y.mapExactFunctor T) (zero_add n))
  (hw : ∀ z, gradedPost (e z) w₀ = gradedPre v (LanglandsSatake.gradedMap T (e'
      (TensorProduct.comm k _ _ z))))

include hw in
/-- **The exchange of the inverse equivalences on classes moved back.** -/
theorem symm_movedBack_eq (z : ∀ n, Ext.{t} OW N n) :
    e'.symm (((movedBack k T v hS).app N').hom (gradedPost z w₀)) =
      TensorProduct.comm k _ _ (e.symm z) :=
  symm_eq_comm_symm_of_exchange T hw (fun _ _ h => funext fun n => (hS N' n).1 (congrFun h n))
    ((movedForth k T v hS N').apply_symm_apply (gradedPost z w₀))

end MovedBack

section Composites

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w₁} C] {D : Type u₂}
  [Category.{v₂} D] [Abelian D] [HasExt.{w₂} D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The image of a class followed by a map. -/
theorem mapExactFunctor_comp_mk₀ {A M : C} {n : ℕ} (x : Ext A M n) {p : M ⟶ M}
    {q : F.obj M ⟶ F.obj M} (h : F.map p = q) :
    (x.mapExactFunctor F).comp (Ext.mk₀ q) (add_zero n) =
      (x.comp (Ext.mk₀ p) (add_zero n)).mapExactFunctor F := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, h]

end Composites

section Isomorphism

attribute [local instance 10000] instHasWeakSheafifyOfHasSheafify

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- The projection to a part commutes with the inverse image. -/
theorem modulePullback_map_clopenProjection {W : Y.left.Opens} {W' : X.left.Opens}
    (h : f.left ⁻¹ᵁ W = W') (hW : IsClosed (W : Set Y.left)) (hW' : IsClosed (W' : Set X.left))
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    (modulePullback f).map ((clopenProjection (differentialOperatorSheaf Y) hW).app M) =
      (clopenProjection (differentialOperatorSheaf X) hW').app ((modulePullback f).obj M) := by
  subst h
  exact sheafTensorOnSheaves_map_clopenProjection (transferBimodule f) hW hW' M

variable [Smooth X.hom] [Smooth Y.hom]

/-- A functor that commutes with the projections to parts commutes with those to degrees. -/
theorem degreeProjection_gradedMap_of_map (F : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X)) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {A M : SheafOfModules.{u} (differentialOperatorSheaf Y)} {e : ℤ}
    (hF : ∀ n, F.map ((clopenProjection (differentialOperatorSheaf Y)
        (isClosed_degreeLocus e n)).app M) =
      (clopenProjection (differentialOperatorSheaf X) (isClosed_degreeLocus e n)).app (F.obj M))
    (x : ∀ n, Ext A M n) :
    degreeProjection e (F.obj A) (F.obj M) (LanglandsSatake.gradedMap F x) =
      LanglandsSatake.gradedMap F (degreeProjection e A M x) :=
  funext fun n => (degreeProjection_apply _ n).trans
    ((mapExactFunctor_comp_mk₀ F (x n) (hF n)).trans
      (congrArg (fun z => Ext.mapExactFunctor F z) (degreeProjection_apply x n).symm))

variable [IsIso f.left]

/-- An isomorphism keeps the parts of the dimensions. -/
theorem preimage_dimensionLocus_of_isIso (m : ℕ) :
    f.left ⁻¹ᵁ dimensionLocus Y m = dimensionLocus X m := by
  have hle : ∀ m, f.left ⁻¹ᵁ dimensionLocus Y m ≤ dimensionLocus X m := fun m => by
    simpa only [Nat.zero_add] using preimage_dimensionLocus_le_add (d := 0) f m
  refine le_antisymm (hle m) fun x hx => ?_
  obtain ⟨d, hd⟩ := exists_mem_dimensionLocus (X := Y) (f.left x)
  exact dimensionLocus_unique hx (hle d hd) ▸ hd

/-- An isomorphism keeps the parts of the degrees. -/
theorem preimage_degreeLocus_of_isIso (e : ℤ) (n : ℕ) :
    f.left ⁻¹ᵁ degreeLocus Y e n = degreeLocus X e n := by
  ext x
  obtain ⟨d, hd⟩ := exists_mem_dimensionLocus (X := Y) (f.left x)
  exact (mem_degreeLocus_iff hd).trans
    (mem_degreeLocus_iff ((preimage_dimensionLocus_of_isIso f d).le hd)).symm

end Isomorphism

section Parts

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w₁} C] {D : Type u₂}
  [Category.{v₂} D] [Abelian D] [HasExt.{w₂} D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] {O O₁ : C} {OW : D}
  (γ : ∀ c, Ext OW (F.obj O) c) {y : ∀ c, Ext OW (F.obj O₁) c} {p : ℕ → (O₁ ⟶ O₁)} {S : Finset ℕ}
  (hS : ∑ m ∈ S, p m = 𝟙 O₁) (q : ℕ → (∀ l, Ext O O₁ l) → ∀ l, Ext O O₁ l)
  (Q : ℕ → (∀ l, Ext OW (F.obj O₁) l) → ∀ l, Ext OW (F.obj O₁) l)
  (hQ : ∀ m x, Q m (gradedComp γ (LanglandsSatake.gradedMap F x)) = gradedComp γ
      (LanglandsSatake.gradedMap F (q m x)))
  (hbij : Function.Bijective fun x : ∀ l, Ext O O₁ l => gradedComp γ
      (LanglandsSatake.gradedMap F x))
  (hy : ∀ m, Q m (gradedPost y (F.map (p m))) = gradedPost y (F.map (p m)))
  (hq : ∀ m x l, l ≠ 0 → q m (gradedPost x (p m)) l = 0)

include hS hQ hbij hy hq in
/-- Classes whose parts are of the degrees of a map are those of a map. -/
theorem exists_gradedPost_map_eq_of_parts : ∃ ψ : O ⟶ O₁, y = gradedPost γ (F.map ψ) := by
  obtain ⟨x, rfl⟩ := hbij.2 y
  dsimp only at hy ⊢
  -- on each part only the component of degree zero is left
  have hpart : ∀ (m l : ℕ), l ≠ 0 → (x l).comp (Ext.mk₀ (p m)) (add_zero l) = 0 := fun m l hl => by
    have h := hy m
    rw [← gradedComp_gradedPost, ← gradedMap_gradedPost, hQ] at h
    exact (congrFun (hbij.1 h) l).symm.trans (hq m x l hl)
  have hzero : ∀ l, l ≠ 0 → x l = 0 := fun l hl =>
    (sum_comp_mk₀_eq S _ hS (x l)).symm.trans (Finset.sum_eq_zero fun m _ => hpart m l hl)
  obtain ⟨ψ, hψ⟩ := (Ext.mk₀_bijective O O₁).2 (x 0)
  refine ⟨ψ, ?_⟩
  have hxψ : x = gradedOf ψ := funext fun l =>
    match l with
    | 0 => hψ.symm
    | l + 1 => hzero (l + 1) l.succ_ne_zero
  rw [hxψ, gradedMap_gradedOf, gradedComp_gradedOf]

end Parts

section Disjoint

attribute [local instance] SheafOfModules.hasExt

/-- A class through two parts without a common point is zero. -/
theorem comp_clopenProjection_comp_eq_zero {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {V W : Opens T}
    (hV : IsClosed (V : Set T)) (hW : IsClosed (W : Set T)) {A B : SheafOfModules.{u} R} {n : ℕ}
    (x : Ext A B n) (h : V ⊓ W = ⊥) :
    (x.comp (Ext.mk₀ ((clopenProjection R hV).app B)) (add_zero n)).comp
      (Ext.mk₀ ((clopenProjection R hW).app B)) (add_zero n) = 0 := by
  rw [comp_clopenProjection_comp, clopenProjection_congr h _
    (by rw [Opens.coe_bot]; exact isClosed_empty), clopenProjection_bot]
  exact (congrArg (fun z => x.comp z (add_zero n)) (Ext.mk₀_zero _ _)).trans
    (Ext.comp_zero _ _ _ _ _)

end Disjoint

section Families

attribute [local instance 10000] instHasWeakSheafifyOfHasSheafify

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {Z Z' W W' : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [CompactSpace Z.left] [Smooth Z'.hom] [Smooth W.hom] [Smooth W'.hom]
  (F : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf W))
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (F' : SheafOfModules.{u} (differentialOperatorSheaf Z') ⥤
    SheafOfModules.{u} (differentialOperatorSheaf W'))
  (T : SheafOfModules.{u} (differentialOperatorSheaf W') ⥤
    SheafOfModules.{u} (differentialOperatorSheaf W))
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (T₀ : SheafOfModules.{u} (differentialOperatorSheaf Z') ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z))
  (ν : F' ⋙ T ≅ T₀ ⋙ F)
  {O : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {O' : SheafOfModules.{u} (differentialOperatorSheaf Z')}
  {OW : SheafOfModules.{u} (differentialOperatorSheaf W)}
  {OW' : SheafOfModules.{u} (differentialOperatorSheaf W')} (v : OW ⟶ T.obj OW')
  (γ : ∀ c, Ext OW (F.obj O) c) (γ' : ∀ c, Ext OW' (F'.obj O') c)

omit [CompactSpace Z.left] [Smooth Z.hom] [Smooth Z'.hom] [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
/-- The moved family is, on the part of a projection, of the degree of the family. -/
theorem degreeProjection_moved {e : ℤ}
    (hT : ∀ x : ∀ n, Ext OW' (F'.obj O') n, degreeProjection e (T.obj OW') (T.obj (F'.obj O'))
      (LanglandsSatake.gradedMap T x) = LanglandsSatake.gradedMap T (degreeProjection e OW'
          (F'.obj O') x))
    {p' : O' ⟶ O'} {p : T₀.obj O' ⟶ T₀.obj O'} (hp : T₀.map p' = p)
    (hγ' : gradedPost γ' (F'.map p') ∈ degreeClasses e OW' (F'.obj O')) :
    degreeProjection e OW (F.obj (T₀.obj O'))
        (gradedPost (gradedPre v (gradedPost (LanglandsSatake.gradedMap T γ') (ν.hom.app O')))
            (F.map p)) =
      gradedPost (gradedPre v (gradedPost (LanglandsSatake.gradedMap T γ') (ν.hom.app O'))) (F.map
          p) := by
  have hν : ν.hom.app O' ≫ F.map p = T.map (F'.map p') ≫ ν.hom.app O' :=
    hp ▸ (ν.hom.naturality p').symm
  rw [gradedPre_gradedPost, gradedPost_gradedPost, hν, ← gradedPost_gradedPost,
    ← gradedMap_gradedPost, degreeProjection_gradedPre, degreeProjection_gradedPost, hT,
    mem_degreeClasses_iff.1 hγ']

variable {d : ℕ → (O ⟶ O)} {d' : ℕ → (O' ⟶ O')}
  (hd : ∀ m : ℕ, (clopenProjection (differentialOperatorSheaf Z)
    (isClosed_dimensionLocus' Z m)).app O = d m)
  (hd' : ∀ m : ℕ, (clopenProjection (differentialOperatorSheaf Z')
    (isClosed_dimensionLocus' Z' m)).app O' = d' m)
  (hγ : ∀ m : ℕ, gradedPost γ (F.map (d m)) ∈ degreeClasses (-(m : ℤ)) OW (F.obj O))
  (hbij : Function.Bijective fun x : ∀ l, Ext O (T₀.obj O') l => gradedComp γ
      (LanglandsSatake.gradedMap F x))
  (hγ' : ∀ m : ℕ, gradedPost γ' (F'.map (d' m)) ∈ degreeClasses (-(m : ℤ)) OW' (F'.obj O'))
  (hT : ∀ (e : ℤ) (x : ∀ n, Ext OW' (F'.obj O') n),
    degreeProjection e (T.obj OW') (T.obj (F'.obj O')) (LanglandsSatake.gradedMap T x) =
      LanglandsSatake.gradedMap T (degreeProjection e OW' (F'.obj O') x))
  (hT₀ : ∀ m : ℕ, T₀.map ((clopenProjection (differentialOperatorSheaf Z')
      (isClosed_dimensionLocus' Z' m)).app O') =
    (clopenProjection (differentialOperatorSheaf Z) (isClosed_dimensionLocus' Z m)).app (T₀.obj O'))

omit [CompactSpace Z.left] in
/-- On the part of dimension `m` a class of degree `-m` is of degree zero. -/
theorem degreeProjection_clopenProjection_eq_zero
    {O O₁ : SheafOfModules.{u} (differentialOperatorSheaf Z)} (m : ℕ) (x : ∀ l, Ext O O₁ l) (l : ℕ)
    (hl : l ≠ 0) : degreeProjection (-(m : ℤ)) O O₁ (gradedPost x ((clopenProjection
      (differentialOperatorSheaf Z) (isClosed_dimensionLocus' Z m)).app O₁)) l = 0 :=
  (degreeProjection_apply _ l).trans (comp_clopenProjection_comp_eq_zero _ _ (x l)
    (eq_bot_iff.2 fun z hz => (hl (by
      have := (mem_degreeLocus_iff hz.1).1 hz.2
      omega)).elim))

include hd hd' hγ hbij hγ' hT hT₀ in
/-- **Two fundamental families over isomorphisms differ by a map of their sources.** -/
theorem exists_fundamentalFamily_exchange : ∃ ψ : O ⟶ T₀.obj O',
    gradedPre v (gradedPost (LanglandsSatake.gradedMap T γ') (ν.hom.app O')) = gradedPost γ (F.map
        ψ) := by
  obtain rfl := funext hd
  obtain rfl := funext hd'
  obtain ⟨S, hS⟩ := exists_sum_clopenProjection_dimensionLocus (X := Z) (T₀.obj O')
  exact exists_gradedPost_map_eq_of_parts F γ hS
    (fun m => degreeProjection (-(m : ℤ)) O (T₀.obj O'))
    (fun m => degreeProjection (-(m : ℤ)) OW (F.obj (T₀.obj O')))
    (fun m x => degreeProjection_gradedComp_gradedMap F γ hγ x _) hbij
    (fun m => degreeProjection_moved F F' T T₀ ν v γ' (hT _) (hT₀ m) (hγ' m))
    degreeProjection_clopenProjection_eq_zero

end Families

section Geometric

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

/-- The tensor product over the functions is symmetric, naturally. -/
def tensorModulesSwapIso (Z : Over (Spec (CommRingCat.of k))) [Smooth Z.hom] :
    tensorModules Z ≅ CategoryTheory.Prod.swap _ _ ⋙ tensorModules Z :=
  curryUncurrySwapIso (tensorModules Z) (fun M N => asIso (tensorSwap M N))
    (fun φ N => tensorSwap_naturality_left φ N) (fun N φ => tensorSwap_naturality_right N φ)

variable (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
  [Smooth (X ⨯ Y).hom] [Smooth (Y ⨯ X).hom]

/-- The inverse image along the exchange of the factors on pairs of modules. -/
def externalProductBraidingIso :
    ((modulePullback (prod.fst : Y ⨯ X ⟶ Y)).prod (modulePullback (prod.snd : Y ⨯ X ⟶ X)) ⋙
        tensorModules (Y ⨯ X)) ⋙ modulePullback (prod.braiding X Y).hom ≅
      CategoryTheory.Prod.swap _ _ ⋙ ((modulePullback (prod.fst : X ⨯ Y ⟶ X)).prod
        (modulePullback (prod.snd : X ⨯ Y ⟶ Y)) ⋙ tensorModules (X ⨯ Y)) :=
  prodExchangeIso (externalProductPullbackIso _)
    (transferPullbackCongr
      (show (prod.braiding X Y).hom ≫ prod.fst = prod.snd from prod.lift_fst _ _))
    (transferPullbackCongr
      (show (prod.braiding X Y).hom ≫ prod.snd = prod.fst from prod.lift_snd _ _))
    (tensorModulesSwapIso (X ⨯ Y))

/-- **The inverse image of `N ⊠ M` along the exchange of the factors is `M ⊠ N`**, naturally. -/
def externalProductSwapIso :
    externalProduct Y X ⋙
        (Functor.whiskeringRight _ _ _).obj (modulePullback (prod.braiding X Y).hom) ≅
      (externalProduct X Y).flip :=
  curryFlipExchangeIso _ _ _ (externalProductBraidingIso X Y)

end Geometric

section Swap

attribute [local instance 10000] instHasWeakSheafifyOfHasSheafify

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]
  {X Y W W' : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth (X ⨯ Y).hom] [Smooth (Y ⨯ X).hom]
  [QuasiCompact (X ⨯ Y).hom] [QuasiCompact (Y ⨯ X).hom]
  [Smooth W.hom] [Smooth W'.hom]
  (σ : X ⨯ Y ⟶ W) [IsClosedImmersion σ.left]
  (σ' : Y ⨯ X ⟶ W') [IsClosedImmersion σ'.left]
  [PreservesFiniteLimits (pushforwardDModule σ)] [PreservesFiniteColimits (pushforwardDModule σ)]
  [PreservesFiniteLimits (pushforwardDModule σ')] [PreservesFiniteColimits (pushforwardDModule σ')]
  (g : W ⟶ W') [IsIso g.left] (hsq : σ ≫ g = (prod.braiding X Y).hom ≫ σ')
  [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
  (v : structureModule W ⟶ (modulePullback g).obj (structureModule W'))

variable {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (fA : HA → ∀ n, Ext (structureModule X) A n)
  (fB : HB → ∀ n, Ext (structureModule Y) B n)
  (v₀ : structureModule (X ⨯ Y) ≅
    ((externalProduct X Y).obj (structureModule X)).obj (structureModule Y))
  (v₀' : structureModule (Y ⨯ X) ≅
    ((externalProduct Y X).obj (structureModule Y)).obj (structureModule X))

variable (hπA : ∃ π : A ⟶ A, ∀ (p : ℕ) (a : Ext (structureModule X) A p),
    a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0)
  (hπB : ∃ π : B ⟶ B, ∀ (q : ℕ) (b : Ext (structureModule Y) B q),
    b.comp (Ext.mk₀ π) (add_zero q) = if Odd q then b else 0)

variable (γ : ∀ c, Ext (structureModule W)
    ((pushforwardDModule σ).obj (structureModule (X ⨯ Y))) c)
  (hγ : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)), Function.Bijective
    fun x : ∀ l, Ext (structureModule (X ⨯ Y)) M l =>
      gradedComp γ (LanglandsSatake.gradedMap (pushforwardDModule σ) x))
  (hdeg : ∀ m : ℕ, gradedPost γ
    ((pushforwardDModule σ).map (dimensionProjection (X ⨯ Y) m)) ∈
      degreeClasses (-(m : ℤ)) (structureModule W)
        ((pushforwardDModule σ).obj (structureModule (X ⨯ Y))))
  (γ' : ∀ c, Ext (structureModule W')
    ((pushforwardDModule σ').obj (structureModule (Y ⨯ X))) c)
  (hdeg' : ∀ m : ℕ, gradedPost γ'
    ((pushforwardDModule σ').map (dimensionProjection (Y ⨯ X) m)) ∈
      degreeClasses (-(m : ℤ)) (structureModule W')
        ((pushforwardDModule σ').obj (structureModule (Y ⨯ X))))

variable (e : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext (structureModule W)
    ((pushforwardDModule σ).obj (((externalProduct X Y).obj A).obj B)) n)
  (he : ∀ x y, e (x ⊗ₜ y) = gradedComp γ (LanglandsSatake.gradedMap (pushforwardDModule σ)
      (gradedPre v₀.hom
    (productClasses.{u, u} k (externalProduct X Y) (structureModule X) A
      (structureModule Y) B (fA x) (fB y)))))
  (e' : HB ⊗[k] HA ≃ₗ[k] ∀ n, Ext (structureModule W')
    ((pushforwardDModule σ').obj (((externalProduct Y X).obj B).obj A)) n)
  (he' : ∀ y x, e' (y ⊗ₜ x) = gradedComp γ' (LanglandsSatake.gradedMap (pushforwardDModule σ')
      (gradedPre v₀'.hom
    (productClasses.{u, u} k (externalProduct Y X) (structureModule Y) B
      (structureModule X) A (fB y) (fA x)))))

set_option maxHeartbeats 400000 in
-- the instances of the two products are found once for each of the many binders
include hsq hπA hπB hγ hdeg hdeg' he he' in
/-- **The exchange of the Künneth equivalences of two closed immersions.** -/
theorem exists_swap_kunneth :
    ∃ w₀ : (pushforwardDModule σ).obj (((externalProduct X Y).obj A).obj B) ⟶
      (modulePullback g).obj
        ((pushforwardDModule σ').obj (((externalProduct Y X).obj B).obj A)),
      ∀ z, gradedPost (e z) w₀ =
        gradedPre v (LanglandsSatake.gradedMap (modulePullback g)
            (e' (TensorProduct.comm k _ _ z))) := by
  let f := (prod.braiding X Y).hom
  have : IsIso f := (prod.braiding X Y).isIso_hom
  have : IsIso f.left := (Over.forget _).map_isIso f
  have := preservesFiniteLimits_transferPullback f
  have := preservesFiniteColimits_transferPullback f
  have : CompactSpace (X ⨯ Y).left :=
    (quasiCompact_iff_compactSpace (X ⨯ Y).hom).1 inferInstance
  have : CompactSpace (Y ⨯ X).left :=
    (quasiCompact_iff_compactSpace (Y ⨯ X).hom).1 inferInstance
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (X ⨯ Y))
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (Y ⨯ X))
  obtain ⟨c⟩ := nonempty_pushforwardDModule_restrictDModules_iso σ' σ f g hsq
  -- the two isomorphisms are used by their types alone
  obtain ⟨ν⟩ : Nonempty
      (pushforwardDModule σ' ⋙ modulePullback g ≅ modulePullback f ⋙ pushforwardDModule σ) :=
    ⟨Functor.isoWhiskerLeft _ (sheafTensorTransferIso g) ≪≫ c ≪≫
      Functor.isoWhiskerRight (sheafTensorTransferIso f).symm _⟩
  obtain ⟨η⟩ : Nonempty (externalProduct Y X ⋙
      (Functor.whiskeringRight _ _ _).obj (modulePullback f) ≅ (externalProduct X Y).flip) :=
    ⟨externalProductSwapIso X Y⟩
  obtain ⟨πA, hπA⟩ := hπA
  obtain ⟨πB, hπB⟩ := hπB
  obtain ⟨w₁, hw₁⟩ := exists_exchange_productClasses (k := k) (externalProduct X Y)
    (externalProduct Y X) (modulePullback f) η πA πB hπA hπB
  exact exists_map_products_exchange (pushforwardDModule σ) (pushforwardDModule σ')
    (modulePullback f) (modulePullback g) ν v γ γ' w₁ exists_natTrans_app_structureModule
    (exists_fundamentalFamily_exchange (pushforwardDModule σ) (pushforwardDModule σ')
      (modulePullback g) (modulePullback f) ν v γ γ' clopenProjection_app_structureModule
      clopenProjection_app_structureModule hdeg (hγ _) hdeg'
      (fun e => degreeProjection_gradedMap_of_map (modulePullback g) fun n =>
        modulePullback_map_clopenProjection g (preimage_degreeLocus_of_isIso g e n) _ _ _)
      fun m => modulePullback_map_clopenProjection f (preimage_dimensionLocus_of_isIso f m) _ _ _)
    e e' v₀ v₀' ((η.app (structureModule Y)).app (structureModule X)).symm
    (fun x y => productClasses.{u, u} k (externalProduct X Y) (structureModule X) A
      (structureModule Y) B (fA x) (fB y))
    (fun y x => productClasses.{u, u} k (externalProduct Y X) (structureModule Y) B
      (structureModule X) A (fB y) (fA x))
    (fun x y => hw₁ (fA x) (fB y)) he he'

end Swap

end SatakePackage.LanglandsSatake

end
