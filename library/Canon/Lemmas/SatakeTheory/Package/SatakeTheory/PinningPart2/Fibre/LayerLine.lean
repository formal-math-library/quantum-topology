import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Restriction
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Fibre.SupportKunneth
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.LayerClasses

/-!
# Classes of least degree on a product

For coherent modules `F₀` and `G₀` and quasi-coherent modules `F` and `G` without classes
`F₀ → F` below degree `i` and `G₀ → G` below degree `i'`, and one line of each in these degrees,
the classes of degree `i + i'` between the external products are one line, spanned by the product.
So along a chart which is a product a class of this degree which does not vanish there is the
product of generators, after changing the chart map by a scalar.

## Main results

* `SatakeTheory.bijective_product_of_isCoherent`
* `SatakeTheory.exists_iso_pairing_of_line`
-/

set_option maxSynthPendingDepth 3

universe w₁ w₂ w₃ t v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Abelian DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake SheafOfModules

open scoped DirectSum TensorProduct

noncomputable section

namespace SatakePackage.ExtExternal

open _root_.ExtExternal

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {X X' : C₁} {Y Y' : C₂}

/-- In the least degree the classes between products are the multiples of the product of the
generators. -/
theorem exists_smul_pairing_of_line {i j m : ℕ} (hm : i + j = m)
    (h : Function.Surjective (product (k := k) B X' Y Y' X m))
    (h₁ : ∀ q < i, Subsingleton (Ext.{w₁} X X' q)) (h₂ : ∀ q < j, Subsingleton (Ext.{w₂} Y Y' q))
    {α : Ext.{w₁} X X' i} {β : Ext.{w₂} Y Y' j} (hα : ∀ a, ∃ c : k, c • α = a)
    (hβ : ∀ b, ∃ c : k, c • β = b) (z : Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') m) :
    ∃ c : k, c • pairing (k := k) B hm α β = z := by
  refine mem_of_surjective_product B h
    (LinearMap.toSpanSingleton k _ (pairing (k := k) B hm α β)).range.toAddSubgroup
    (fun p q hpq a b => ?_) z
  by_cases hp : p < i
  · have := h₁ p hp
    rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply]
    exact zero_mem _
  by_cases hq : q < j
  · have := h₂ q hq
    rw [Subsingleton.elim b 0, map_zero]
    exact zero_mem _
  obtain rfl : p = i := by omega
  obtain rfl : q = j := by omega
  obtain ⟨c, rfl⟩ := hα a
  obtain ⟨d, rfl⟩ := hβ b
  exact ⟨c * d, by simp [mul_smul, smul_comm c d]⟩

/-- A non-zero class of the least degree between objects isomorphic to products is the product of
the generators, after changing one isomorphism by a scalar. -/
theorem exists_iso_pairing {i j m : ℕ} (hm : i + j = m)
    (h : Function.Surjective (product (k := k) B X' Y Y' X m))
    (h₁ : ∀ q < i, Subsingleton (Ext.{w₁} X X' q)) (h₂ : ∀ q < j, Subsingleton (Ext.{w₂} Y Y' q))
    {α : Ext.{w₁} X X' i} {β : Ext.{w₂} Y Y' j} (hα : ∀ a, ∃ c : k, c • α = a)
    (hβ : ∀ b, ∃ c : k, c • β = b) {S T : D} (θS : S ≅ (B.obj X).obj Y)
    (θT : T ≅ (B.obj X').obj Y') {v : Ext.{w₃} S T m} (hv : v ≠ 0) :
    ∃ θ : T ≅ (B.obj X').obj Y', v.comp (Ext.mk₀ θ.hom) (add_zero m) =
      (Ext.mk₀ θS.hom).comp (pairing (k := k) B hm α β) (zero_add m) := by
  obtain ⟨c, hc⟩ := exists_smul_pairing_of_line B hm h h₁ h₂ hα hβ
    (((Ext.mk₀ θS.inv).comp v (zero_add m)).comp (Ext.mk₀ θT.hom) (add_zero m))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    have h := congrArg (fun z => ((Ext.mk₀ θS.hom).comp z (zero_add m)).comp (Ext.mk₀ θT.inv)
      (add_zero m)) hc.symm
    exact hv (by simpa using h)
  have hθ : IsIso (c⁻¹ • θT.hom) :=
    ⟨c • θT.inv, by simp [smul_smul, hc0], by simp [smul_smul, hc0]⟩
  refine ⟨asIso (c⁻¹ • θT.hom), ?_⟩
  have h := congrArg (fun z => c⁻¹ • (Ext.mk₀ θS.hom).comp z (zero_add m)) hc.symm
  simpa [Ext.mk₀_smul, Ext.comp_smul, smul_smul, hc0] using h

/-- That products give all classes only depends on the sources up to isomorphism. -/
theorem bijective_product_of_iso [EnoughInjectives C₁] [EnoughInjectives C₂] {X₀ : C₁} {Y₀ : C₂}
    (e : X ≅ X₀) (e' : Y ≅ Y₀)
    (h : ∀ n, Function.Bijective (product (k := k) B X' Y Y' X n)) (n : ℕ) :
    Function.Bijective (product (k := k) B X' Y₀ Y' X₀ n) :=
  (bijective_product_flip B _ _ _ _ n).1 ((kunneth k _ _ _ _).prop_of_iso e'
    (fun l => (bijective_product_flip B _ _ _ _ l).2 ((kunneth k B _ _ _).prop_of_iso e h l)) n)

end SatakePackage.ExtExternal

namespace SatakePackage.SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt smooth_prod

variable {k : Type u} [Field k] [CharZero k] {U B : Over (Spec (CommRingCat.of k))}
  [Smooth U.hom] [Smooth B.hom] [QuasiCompact U.hom] [QuasiCompact B.hom]
  [LocallyOfFiniteType U.hom] [LocallyOfFiniteType B.hom]
  {F₀ F : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {G₀ G : SheafOfModules.{u} (differentialOperatorSheaf B)}
  (hF₀ : IsCoherentDModule F₀) (hG₀ : IsCoherentDModule G₀) (hF : isQuasicoherentDModule U F)
  (hG : isQuasicoherentDModule B G)

include hF₀ hG₀ hF hG in
/-- **The Künneth formula for coherent sources and quasi-coherent targets.** -/
theorem bijective_product_of_isCoherent (n : ℕ) :
    Function.Bijective (ExtExternal.product (k := k) (externalProduct U B) F G₀ G F₀ n) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf U)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf B)
  have h := bijective_product_extendByZero hF hG hF₀ hG₀
    (⊤ : U.left.Opens).isOpen.isLocallyClosed (⊤ : B.left.Opens).isOpen.isLocallyClosed
  have hι {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
      (M : SheafOfModules.{u} R) : IsIso (sectionsSupportedInι M ⊤) :=
    isIso_of_stalkAb _ fun _ => isIso_stalkAb_sectionsSupportedInι M trivial
  have hU := hι F₀
  have hB := hι G₀
  exact ExtExternal.bijective_product_of_iso (externalProduct U B)
    ((extendByZeroOpenIso ⊤ F₀).symm ≪≫ asIso (sectionsSupportedInι F₀ ⊤))
    ((extendByZeroOpenIso ⊤ G₀).symm ≪≫ asIso (sectionsSupportedInι G₀ ⊤)) h n

variable {P : Over (Spec (CommRingCat.of k))} (j : U ⨯ B ⟶ P) [IsOpenImmersion j.left]
  {A₀ M : SheafOfModules.{u} (differentialOperatorSheaf P)}
  (θA : (restrictDModules j).obj A₀ ≅ ((externalProduct U B).obj F₀).obj G₀)
  (θM : (restrictDModules j).obj M ≅ ((externalProduct U B).obj F).obj G)

include hF₀ hG₀ hF hG θA θM in
/-- **A class of least degree which does not vanish on a chart is a product there.** -/
theorem exists_iso_pairing_of_line {i i' p : ℕ} (hp : i + i' = p)
    (h₁ : ∀ q < i, Subsingleton (Ext F₀ F q)) (h₂ : ∀ q < i', Subsingleton (Ext G₀ G q))
    {α : Ext F₀ F i} {β : Ext G₀ G i'} (hα : ∀ a, ∃ c : k, c • α = a)
    (hβ : ∀ b, ∃ c : k, c • β = b) {v : Ext A₀ M p}
    (hv : v.mapExactFunctor (restrictDModules j) ≠ 0) :
    ∃ θ : (restrictDModules j).obj M ≅ ((externalProduct U B).obj F).obj G,
      (v.mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ θ.hom) (add_zero p) =
        (Ext.mk₀ θA.hom).comp (ExtExternal.pairing (k := k) (externalProduct U B) hp α β)
          (zero_add p) := by
  exact ExtExternal.exists_iso_pairing (externalProduct U B) hp
    (bijective_product_of_isCoherent hF₀ hG₀ hF hG p).2 h₁ h₂ hα hβ θA θM hv

end SatakePackage.SatakeTheory

end
