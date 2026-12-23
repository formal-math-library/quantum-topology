import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses

/-!
# Maps of quotient stacks related by elements of the group

Two maps of quotient stacks are related if natural elements of the group of the target carry the
images of the points under the one to those under the other. They then have the same inverse images
of sheaves, and of the classes of their cohomology.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.Translation`: elements of the group that relate two maps.
* `WebsterWilliamson.QuotientStack.Map.Translation.inverseImageIso`

## Main results

* `WebsterWilliamson.QuotientStack.Map.Translation.mapExactFunctor_comp_constantIso`
* `WebsterWilliamson.QuotientStack.Map.Translation.extMap_eq`: the inverse images of `ℓ`-adic
  cohomology classes.
-/

universe w

open CategoryTheory Abelian Opposite StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

section Chart

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {A : Type} [CommRing A] [Algebra k A] [Algebra F A]
  [IsScalarTower k F A] [Algebra.FiniteType F A] {x y : S.Points A}

/-- An element of the group that relates two points gives an isomorphism of charts. -/
def Chart.isoOfSMul (hx : IsSmooth x) (hy : IsSmooth y) (g : S.Group A) (e : g • x = y) (m : ℕ) :
    Chart.mk (F := F) A x hx m ≅ Chart.mk A y hy m where
  hom := .mk (AlgHom.id k A) 0 (fun _ ↦ rfl) g (e.trans (mapPoint_id y).symm) le_rfl
  inv := .mk (AlgHom.id k A) 0 (fun _ ↦ rfl) g⁻¹
    ((inv_smul_eq_iff.2 e.symm).trans (mapPoint_id x).symm) le_rfl
  hom_inv_id := Hom.ext rfl rfl <| by
    change mapGroup (AlgHom.id k A) g⁻¹ * g = 1
    rw [mapGroup_id, inv_mul_cancel]
  inv_hom_id := Hom.ext rfl rfl <| by
    change mapGroup (AlgHom.id k A) g * g⁻¹ = 1
    rw [mapGroup_id, mul_inv_cancel]

end Chart

namespace Map

/-- Natural elements of the group of the target that carry the image of every point under `φ` to its
image under `φ'`. -/
structure Translation {k : Type} [CommRing k] {S T : QuotientStack k} (φ φ' : Map S T) where
  /-- The element at a point. -/
  elem {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) : T.Group A
  elem_mapPoint {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (x : S.Points A) : elem (mapPoint f x) = mapGroup f (elem x)
  elem_smul_onPoints {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) :
    elem x • φ.onPoints x = φ'.onPoints x
  elem_smul {A : Type} [CommRing A] [Algebra k A] (g : S.Group A) (x : S.Points A) :
    elem (g • x) * φ.onGroup A g = φ'.onGroup A g * elem x

namespace Translation

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ φ' : Map S T} (h : Translation φ φ') (hφ : φ.IsSmooth)
  (hφ' : φ'.IsSmooth)

variable (F) in
/-- The images of a chart are isomorphic. -/
def chartMapIso : chartMap (F := F) hφ ≅ chartMap hφ' :=
  NatIso.ofComponents
    (fun p ↦ Chart.isoOfSMul (hφ p.isSmooth) (hφ' p.isSmooth) (h.elem p.point)
      (h.elem_smul_onPoints _) p.level)
    fun {p q} f ↦ Chart.Hom.ext rfl (add_comm _ _) <| by
      change mapGroup f.algHom (h.elem q.point) * φ.onGroup p.ring f.translation =
        mapGroup (AlgHom.id k p.ring) (φ'.onGroup p.ring f.translation) * h.elem p.point
      rw [← h.elem_mapPoint, ← f.translation_smul, h.elem_smul, mapGroup_id]

variable (F) (R : Type) [CommRing R]

/-- Related maps have the same inverse images of sheaves. -/
def inverseImageIso : inverseImage (F := F) hφ' R ≅ inverseImage hφ R :=
  NatIso.ofComponents
    (fun E ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (Functor.isoWhiskerRight (NatIso.op (h.chartMapIso F hφ hφ')) E.obj))
    fun g ↦ (fullyFaithfulSheafToPresheaf _ _).map_injective (by
      ext p : 2
      exact (g.hom.naturality _).symm)

variable {R} {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M)

/-- The inverse images of locally constant functions are the same functions. -/
theorem inverseImageIso_comp_locallyConstantIso {Z : Set (SemiInvariant T)}
    {Z' : Set (SemiInvariant S)} (h₁ : ∀ p : Chart S F, ((chartMap hφ).obj p).locus Z = p.locus Z')
    (h₂ : ∀ p : Chart S F, ((chartMap hφ').obj p).locus Z = p.locus Z') :
    (h.inverseImageIso F hφ hφ' R).hom.app (locallyConstantSheaf F M θ Z) ≫
      (locallyConstantIso hφ θ h₁).hom = (locallyConstantIso hφ' θ h₂).hom := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
  refine LocallyConstant.ext fun P ↦ ?_
  exact congr($(valueMap_id M θ p.unop) _)

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem inverseImageIso_comp_regularIso :
    (h.inverseImageIso F hφ hφ' ℤ_[ℓ]).hom.app (regularSheaf T F ℓ) ≫ (regularIso F hφ ℓ).hom =
      (regularIso F hφ' ℓ).hom :=
  h.inverseImageIso_comp_locallyConstantIso F hφ hφ' _ _ _

variable [NeZero (ℓ : k)] (b : ℤ)

theorem inverseImageIso_comp_constantIso :
    (h.inverseImageIso F hφ hφ' ℤ_[ℓ]).hom.app (Charts.constantSheaf F ℓ ∅ b) ≫
      (constantIso F hφ ℓ b).hom = (constantIso F hφ' ℓ b).hom :=
  h.inverseImageIso_comp_locallyConstantIso F hφ hφ' _ _ _

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {n : ℕ}

/-- Related maps have the same inverse images of the classes of maps to the constant sheaf. -/
theorem mapExactFunctor_comp_constantIso {X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
    (x : Ext X (Charts.constantSheaf F ℓ ∅ b) n) :
    (x.mapExactFunctor (inverseImage hφ' ℤ_[ℓ])).comp (Ext.mk₀ (constantIso F hφ' ℓ b).hom)
        (add_zero n) =
      (Ext.mk₀ ((h.inverseImageIso F hφ hφ' ℤ_[ℓ]).hom.app X)).comp
        ((x.mapExactFunctor (inverseImage hφ ℤ_[ℓ])).comp (Ext.mk₀ (constantIso F hφ ℓ b).hom)
          (add_zero n)) (zero_add n) := by
  rw [← h.inverseImageIso_comp_constantIso F hφ hφ' ℓ b, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero, mapExactFunctor_comp_mk₀_app,
    Ext.comp_assoc_of_third_deg_zero]

include h in
/-- **Related maps have the same inverse images of cohomology classes.** -/
theorem extMap_eq (x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
    (regularSheaf T F ℓ) (Charts.constantSheaf F ℓ ∅ b) n) :
    extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (regularIso F hφ ℓ) (constantIso F hφ ℓ b) n x =
      extMap ℤ_[ℓ] (inverseImage hφ' ℤ_[ℓ]) (regularIso F hφ' ℓ) (constantIso F hφ' ℓ b) n x := by
  have e : (regularIso F hφ' ℓ).inv ≫
      (h.inverseImageIso F hφ hφ' ℤ_[ℓ]).hom.app (regularSheaf T F ℓ) =
        (regularIso F hφ ℓ).inv := by
    rw [Iso.inv_comp_eq, ← h.inverseImageIso_comp_regularIso F hφ hφ' ℓ]
    simp
  rw [extMap_apply, extMap_apply, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, h.mapExactFunctor_comp_constantIso F hφ hφ',
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e]

end Translation

end Map

end WebsterWilliamson.QuotientStack
