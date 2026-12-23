import Canon.Lemmas.Supplements.WebsterWilliamson.FiniteAtlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraPoints
import Mathlib.RingTheory.Etale.Field

/-!
# Products in the lisse-étale site

The fibre product of two affine schemes over an algebraic quotient stack is affine: the space is
separated and the group is affine. So the lisse-étale site has products of two objects.

## Main results

* `WebsterWilliamson.QuotientStack.exists_translation`: the translations that take one point to
  another one are represented by an algebra.
* `WebsterWilliamson.QuotientStack.LisseEtale.exists_product`
-/

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Supplements.WebsterWilliamson (schemePoint mapPoint_schemePoint)

variable {k : Type} [Field k] {S : QuotientStack k} [S.IsAlgebraic]

variable (S) in
/-- An algebra of finite type corepresents the group of an algebraic quotient stack. -/
theorem exists_corepresentableBy_group : ∃ H : CommAlgCat.{0} k, Algebra.FiniteType k H ∧
    Nonempty ((S.group ⋙ forget GrpCat).CorepresentableBy H) := by
  obtain ⟨G, hG, hG', ⟨e⟩⟩ := IsAlgebraic.exists_group (S := S)
  obtain ⟨⟨H⟩, ⟨i⟩⟩ := essImage_algSpec.2 hG
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  have h : Smooth ((algSpec (.of k)).obj (op H)).hom := by
    rw [← Over.w i.hom]
    exact smooth_comp i.hom.left G.hom
  have : Algebra.Smooth k H := RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h)
  exact ⟨H, inferInstance, ⟨Functor.corepresentableByEquiv.symm (isoAlgSpec
    (Functor.corepresentableByEquiv.symm (Iso.refl (coyoneda.obj (op H)))) ≪≫
      Functor.isoWhiskerLeft _ (yoneda.mapIso i) ≪≫ e.symm)⟩⟩

/-- Two points of the space of an algebraic quotient stack agree on a closed subscheme. -/
theorem exists_equalizer {A : CommAlgCat.{0} k} (x y : S.Points A) :
    ∃ (E : CommAlgCat.{0} k) (φ : A ⟶ E), Function.Surjective φ ∧
      mapPoint φ.hom x = mapPoint φ.hom y ∧ ∀ (B : CommAlgCat.{0} k) (f : A ⟶ B),
        mapPoint f.hom x = mapPoint f.hom y → ∃ g, φ ≫ g = f := by
  obtain ⟨X, -, -, hX, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
  obtain ⟨x, rfl⟩ := (schemePoint e).surjective x
  obtain ⟨y, rfl⟩ := (schemePoint e).surjective y
  obtain ⟨h, -⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine (equalizer.ι x y).left
  obtain ⟨⟨E⟩, ⟨i⟩⟩ := essImage_algSpec.2 h
  let φ : A ⟶ E :=
    ((algSpec.fullyFaithful (R := .of k)).preimage (i.hom ≫ equalizer.ι x y)).unop
  have hφ : (algSpec (.of k)).map φ.op = i.hom ≫ equalizer.ι x y :=
    (algSpec.fullyFaithful (R := .of k)).map_preimage _
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  have h' : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)) := by
    change IsClosedImmersion ((algSpec (.of k)).map φ.op).left
    rw [hφ]
    exact inferInstanceAs (IsClosedImmersion (i.hom.left ≫ (equalizer.ι x y).left))
  have h₁ : Function.Surjective φ.hom := fun b ↦ by
    obtain ⟨a, ha⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine
      (Spec.map (CommRingCat.ofHom φ.hom.toRingHom))).2 ((Scheme.ΓSpecIso (.of E)).inv b)
    refine ⟨(Scheme.ΓSpecIso (.of A)).hom a, ?_⟩
    refine congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.hom.toRingHom)) a).symm.trans ?_
    exact (congrArg (Scheme.ΓSpecIso (.of E)).hom ha).trans
      congr($((Scheme.ΓSpecIso (.of E)).inv_hom_id) b)
  refine ⟨E, φ, h₁, ?_, fun B f hf ↦ ?_⟩
  · rw [mapPoint_schemePoint, mapPoint_schemePoint]
    exact congrArg _ (by
      rw [show CommAlgCat.ofHom φ.hom = φ from rfl, hφ, Category.assoc, Category.assoc,
        equalizer.condition])
  · rw [mapPoint_schemePoint, mapPoint_schemePoint] at hf
    have h₃ := (schemePoint e).injective hf
    let g := (algSpec.fullyFaithful (R := .of k)).preimage
      (equalizer.lift ((algSpec (.of k)).map (CommAlgCat.ofHom f.hom).op) h₃ ≫ i.inv)
    refine ⟨g.unop, Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := .of k)).map_injective ?_)⟩
    rw [op_comp, Functor.map_comp, hφ, Quiver.Hom.op_unop, Functor.FullyFaithful.map_preimage,
      Category.assoc, i.inv_hom_id_assoc, equalizer.lift_ι]
    rfl

/-- The translations that take one point of the space to another one are the points of an affine
scheme of finite type. -/
theorem exists_translation {A : CommAlgCat.{0} k} (x y : S.Points A) :
    ∃ (E : CommAlgCat.{0} k) (φ : A →ₐ[k] E) (t : S.Group E), φ.toRingHom.FiniteType ∧
      t • mapPoint φ x = mapPoint φ y ∧ ∀ (B : Type) [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
        (u : S.Group B), u • mapPoint f x = mapPoint f y →
          ∃! g : E →ₐ[k] B, g.comp φ = f ∧ mapGroup g t = u := by
  obtain ⟨H, hH, ⟨h⟩⟩ := exists_corepresentableBy_group S
  let C : CommAlgCat.{0} k := .of k (A ⊗[k] H)
  let i : A →ₐ[k] C := Algebra.TensorProduct.includeLeft
  let j : H →ₐ[k] C := Algebra.TensorProduct.includeRight
  let t : S.Group H := h.homEquiv (𝟙 H)
  have ht {B : Type} [CommRing B] [Algebra k B] (u : S.Group B) :
      ∃! g : H →ₐ[k] B, mapGroup g t = u := by
    have e (g : H ⟶ .of k B) : mapGroup g.hom t = h.homEquiv g := (h.homEquiv_eq g).symm
    exact ⟨(h.homEquiv.symm u).hom, (e _).trans (h.homEquiv.apply_symm_apply u), fun g hg ↦
      congrArg CommAlgCat.Hom.hom <| h.homEquiv.eq_symm_apply.2 <|
        (e (CommAlgCat.ofHom g)).symm.trans hg⟩
  obtain ⟨E, φ, hφ, e, he⟩ := exists_equalizer (A := C) (mapGroup j t • mapPoint i x) (mapPoint i y)
  refine ⟨E, φ.hom.comp i, mapGroup (φ.hom.comp j) t, ?_, ?_, fun B _ _ f u hu ↦ ?_⟩
  · exact .comp (.of_surjective _ hφ)
      (RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType A (A ⊗[k] H)))
  · rwa [mapGroup_comp, mapPoint_comp, ← mapPoint_smul, mapPoint_comp]
  · obtain ⟨v, rfl, hv⟩ := ht u
    let w : C →ₐ[k] B := Algebra.TensorProduct.productMap f v
    have h₁ : w.comp i = f := Algebra.TensorProduct.productMap_left ..
    have h₂ : w.comp j = v := Algebra.TensorProduct.productMap_right ..
    obtain ⟨g, hg⟩ := he (.of k B) (CommAlgCat.ofHom w) (by
      change mapPoint w _ = mapPoint w _
      rw [mapPoint_smul, ← mapGroup_comp, ← mapPoint_comp, ← mapPoint_comp, h₁, h₂, hu])
    have hg : g.hom.comp φ.hom = w := congrArg CommAlgCat.Hom.hom hg
    refine ⟨g.hom, ⟨by rw [← AlgHom.comp_assoc, hg, h₁], by
      rw [← mapGroup_comp, ← AlgHom.comp_assoc, hg, h₂]⟩, fun g' ⟨h₃, h₄⟩ ↦ ?_⟩
    have h₅ : g'.comp φ.hom = w := Algebra.TensorProduct.ext
      ((AlgHom.comp_assoc ..).trans (h₃.trans h₁.symm))
      (((AlgHom.comp_assoc ..).trans (hv _ ((mapGroup_comp ..).trans h₄))).trans h₂.symm)
    exact AlgHom.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := hφ x
      exact (congr($h₅ x)).trans (congr($hg x)).symm

namespace LisseEtale

variable {F : Type} [Field F] [Algebra k F] [Algebra.IsSeparable k F]

/-- The fibre product of two affine schemes over an algebraic quotient stack is affine. -/
theorem exists_productRing (p q : LisseEtale S F) :
    ∃ (E : CommAlgCat.{0} k) (i : p.ring →ₐ[k] E) (j : q.ring →ₐ[k] E) (t : S.Group E),
      (i.comp p.structureMap).toRingHom.FiniteType ∧
      j.comp q.structureMap = i.comp p.structureMap ∧
      t • mapPoint i p.point = mapPoint j q.point ∧
      ∀ (B : Type) [CommRing B] [Algebra k B] (f : p.ring →ₐ[k] B) (g : q.ring →ₐ[k] B)
        (u : S.Group B), g.comp q.structureMap = f.comp p.structureMap →
          u • mapPoint f p.point = mapPoint g q.point →
            ∃! a : E →ₐ[k] B, a.comp i = f ∧ a.comp j = g ∧ mapGroup a t = u := by
  let := p.structureMap.toRingHom.toAlgebra
  let := q.structureMap.toRingHom.toAlgebra
  have : IsScalarTower k F p.ring := .of_algebraMap_eq fun c ↦ (p.structureMap.commutes c).symm
  have : IsScalarTower k F q.ring := .of_algebraMap_eq fun c ↦ (q.structureMap.commutes c).symm
  let A : CommAlgCat.{0} k := .of k (p.ring ⊗[F] q.ring)
  let i : p.ring →ₐ[k] A := Algebra.TensorProduct.includeLeft
  let j : q.ring →ₐ[k] A := Algebra.TensorProduct.includeRight.restrictScalars k
  obtain ⟨E, φ, t, hφ, ht, hE⟩ := exists_translation (mapPoint i p.point) (mapPoint j q.point)
  refine ⟨E, φ.comp i, φ.comp j, t, ?_, ?_, by rwa [mapPoint_comp, mapPoint_comp],
    fun B _ _ f g u h hu ↦ ?_⟩
  · have : Algebra.FiniteType F q.ring := q.finiteType
    have h : i.toRingHom.FiniteType := RingHom.finiteType_algebraMap.2
      (inferInstance : Algebra.FiniteType p.ring (p.ring ⊗[F] q.ring))
    exact (hφ.comp h).comp p.finiteType
  · exact AlgHom.ext fun c ↦ congrArg φ
      ((Algebra.TensorProduct.includeRight (R := F) (A := p.ring)).commutes c)
  · let := (f.comp p.structureMap).toRingHom.toAlgebra
    have : IsScalarTower k F B :=
      .of_algebraMap_eq fun c ↦ ((f.comp p.structureMap).commutes c).symm
    let f' : p.ring →ₐ[F] B := ⟨f.toRingHom, fun c ↦ rfl⟩
    let g' : q.ring →ₐ[F] B := ⟨g.toRingHom, fun c ↦ congr($h c)⟩
    let b : A →ₐ[k] B := (Algebra.TensorProduct.productMap f' g').restrictScalars k
    have h₁ : b.comp i = f :=
      AlgHom.ext fun x ↦ congr($(Algebra.TensorProduct.productMap_left f' g') x)
    have h₂ : b.comp j = g :=
      AlgHom.ext fun x ↦ congr($(Algebra.TensorProduct.productMap_right f' g') x)
    obtain ⟨a, ⟨h₃, h₄⟩, h₅⟩ := hE B b u (by rwa [← mapPoint_comp, ← mapPoint_comp, h₁, h₂])
    refine ⟨a, ⟨by rw [← AlgHom.comp_assoc, h₃, h₁], by rw [← AlgHom.comp_assoc, h₃, h₂], h₄⟩,
      fun a' ⟨h₆, h₇, h₈⟩ ↦ h₅ a' ⟨AlgHom.coe_ringHom_injective
        (Algebra.TensorProduct.ringHom_ext ?_ ?_), h₈⟩⟩
    · exact congrArg AlgHom.toRingHom (h₆.trans h₁.symm)
    · exact congrArg AlgHom.toRingHom (h₇.trans h₂.symm)

/-- The lisse-étale site of an algebraic quotient stack has products of two objects. -/
theorem exists_product (p q : LisseEtale S F) : ∃ (r : LisseEtale S F) (u : r ⟶ p) (v : r ⟶ q),
    ∀ (s : LisseEtale S F) (f : s ⟶ p) (g : s ⟶ q), ∃! h : s ⟶ r, h ≫ u = f ∧ h ≫ v = g := by
  have := Algebra.FormallyUnramified.of_isSeparable k F
  obtain ⟨E, i, j, t, hfin, hF, ht, hE⟩ := exists_productRing p q
  have hsm : IsSmooth (mapPoint i p.point) := by
    intro B _ _ I hI y a g h
    let π := Ideal.Quotient.mkₐ k I
    rw [← mapPoint_comp] at h
    obtain ⟨f₁, g₁, h₁, h₂, h₃⟩ := p.isSmooth B I hI y (a.comp i) g h
    obtain ⟨f₂, g₂, h₄, h₅, h₆⟩ := q.isSmooth B I hI y (a.comp j) (g * (mapGroup a t)⁻¹) (by
      rw [mul_smul, mapPoint_comp, ← ht, mapPoint_smul, inv_smul_smul, ← mapPoint_comp, h])
    obtain ⟨f', ⟨h₇, h₈, h₉⟩, -⟩ := hE B f₁ f₂ (g₂⁻¹ * g₁)
      (Algebra.FormallyUnramified.ext I ⟨2, hI⟩ fun c ↦
        congr($h₄ (q.structureMap c)).trans ((congr(a ($hF c))).trans
          congr($h₁ (p.structureMap c)).symm))
      (by rw [mul_smul, h₃, ← h₆, inv_smul_smul])
    refine ⟨f', g₁, (hE _ (a.comp i) (a.comp j) (mapGroup a t)
      (by rw [AlgHom.comp_assoc, hF, AlgHom.comp_assoc])
      (by rw [mapPoint_comp, ← mapPoint_smul, ht, mapPoint_comp])).unique
        ⟨by rw [AlgHom.comp_assoc, h₇, h₁], by rw [AlgHom.comp_assoc, h₈, h₄], ?_⟩ ⟨rfl, rfl, rfl⟩,
      h₂, by rw [← mapPoint_comp, h₇, h₃]⟩
    rw [mapGroup_comp, h₉, map_mul, map_inv, h₂, h₅, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  let r : LisseEtale S F := ⟨⟨E, i.comp p.structureMap, mapPoint i p.point⟩, hfin, hsm⟩
  refine ⟨r, .mk (p := r) i rfl 1 (one_smul _ _), .mk (p := r) j hF t ht, fun s f g ↦ ?_⟩
  obtain ⟨a, ⟨h₁, h₂, h₃⟩, h₄⟩ := hE s.ring f.algHom g.algHom (g.translation * f.translation⁻¹)
    (g.comp_structureMap.trans f.comp_structureMap.symm)
    (by rw [mul_smul, ← f.translation_smul, inv_smul_smul, g.translation_smul])
  refine ⟨.mk (q := r) a ?_ f.translation ?_, ⟨Hom.ext h₁ ?_, Hom.ext h₂ ?_⟩, fun h ⟨h₅, h₆⟩ ↦ ?_⟩
  · exact (AlgHom.comp_assoc ..).symm.trans ((congrArg (·.comp p.structureMap) h₁).trans
      f.comp_structureMap)
  · exact f.translation_smul.trans
      ((congrArg (mapPoint · p.point) h₁.symm).trans (mapPoint_comp ..))
  · exact (congrArg (· * f.translation) (map_one (mapGroup a))).trans (one_mul _)
  · exact (congrArg (· * f.translation) h₃).trans (inv_mul_cancel_right _ _)
  · subst h₅ h₆
    have h₇ : mapGroup h.algHom (1 : S.Group E) * h.translation = h.translation :=
      (congrArg (· * h.translation) (map_one (mapGroup h.algHom))).trans (one_mul _)
    refine Hom.ext (h₄ _ ⟨rfl, rfl, ?_⟩) h₇.symm
    exact (mul_inv_cancel_right _ h.translation).symm.trans
      (congrArg (mapGroup h.algHom t * h.translation * ·⁻¹) h₇.symm)

end LisseEtale

end WebsterWilliamson.QuotientStack
