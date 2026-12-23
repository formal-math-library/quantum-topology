import Canon.Lemmas.Supplements.WebsterWilliamson.ConstructibleMembers
import Canon.Lemmas.Supplements.WebsterWilliamson.GeneratedComplexes
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ForgetGroup
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.Sites

/-!
# Constructible sheaves on a quotient stack and on its space

A sheaf on an algebraic quotient stack is constructible, if its inverse image on the space is: every
map of schemes over the quotient stack is a retract of a map of schemes over the space.

## Main results

* `WebsterWilliamson.QuotientStack.LisseEtale.exists_retract_hom`: the maps of schemes.
* `WebsterWilliamson.constructibleModule_of_fromSpace`: the constructible systems.
-/

open CategoryTheory Supplements.WebsterWilliamson Opposite FurtherNotions.WebsterWilliamson
  TensorProduct

noncomputable section

namespace WebsterWilliamson

section

open SchemeSite

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {Sp : C ⥤ TopCat.{0}}
  {W : MorphismProperty C} (hC : IsSchemeSite J Sp W)
  (hW : ∀ {p q r : C} (f : p ⟶ r) (h : q ⟶ r), W h →
    ∃ (s : C) (h' : s ⟶ p) (f' : s ⟶ q), W h' ∧ IsPullback h' f' f h)
  {R : Type} [CommRing R] {K : Cᵒᵖ ⥤ ModuleCat.{0} R}

include hC hW in
/-- If the sections of a sheaf are compatible with the inverse image under a map, then so they are
with the inverse images under the retracts of the map. -/
theorem IsSchemeSite.isInverseImageOnSections_of_retract {p q p' q' : C} {f : p ⟶ q} {f' : p' ⟶ q'}
    {i : p ⟶ p'} {r : p' ⟶ p} {j : q ⟶ q'} {s : q' ⟶ q} (hr : i ≫ r = 𝟙 p) (hs : j ≫ s = 𝟙 q)
    (h₁ : i ≫ f' = f ≫ j) (h₂ : r ≫ f = f' ≫ s) (h : IsInverseImageOnSections Sp W K f') :
    IsInverseImageOnSections Sp W K f := by
  refine fun T ↦ ⟨fun t ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨p₁, q₁, a, b, g, x, ha, hb, ⟨P, hP⟩, e, hx⟩ := (h (Sp.map i T)).1 (K.map r.op t)
    obtain ⟨p₂, a₂, c, T₂, ha₂, hc, hT₂, -⟩ := hC.exists_pullback i a ha T P hP.symm
    obtain ⟨q₂, b₂, d, hb₂, H⟩ := hW j b hb
    have hg : (a₂ ≫ f) ≫ j = (c ≫ g) ≫ b := by
      rw [Category.assoc, ← h₁, reassoc_of% hc, e, Category.assoc]
    refine ⟨p₂, q₂, a₂, b₂, H.lift _ _ hg, K.map d.op x, ha₂, hb₂, ⟨T₂, hT₂⟩,
      (H.lift_fst _ _ _).symm, ?_⟩
    have h₃ : K.map c.op (K.map a.op (K.map r.op t)) = K.map a₂.op t := by
      simp only [← Functor.map_comp_apply, ← op_comp]
      rw [← reassoc_of% hc, hr, Category.comp_id]
    rw [← h₃, hx, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      H.lift_snd]
  · have h₃ := (h (Sp.map i T)).2 (K.map s.op x) (by
      rw [← Functor.map_comp_apply, ← op_comp, ← h₂, op_comp, Functor.map_comp_apply]
      refine hC.vanishesAt_map _ ?_
      rwa [← Functor.map_comp_apply, hr, Functor.map_id_apply])
    rw [← Functor.map_comp_apply, h₁, Functor.map_comp_apply] at h₃
    have h₄ := hC.vanishesAt_map j h₃
    rwa [← Functor.map_comp_apply, ← op_comp, hs, op_id, Functor.map_id_apply] at h₄

end

/-- If the sections of the restriction of a sheaf are compatible with an inverse image, then so are
those of the sheaf. -/
theorem IsEtaleFibration.isInverseImageOnSections_map {C D : Type 1} [Category.{0} C]
    [Category.{0} D] {ρ : D ⥤ C} {V : MorphismProperty D} {W : MorphismProperty C}
    (hρ : IsEtaleFibration ρ V W)
    {Sp : C ⥤ TopCat.{0}} {R : Type} [CommRing R] {K : Cᵒᵖ ⥤ ModuleCat.{0} R} {p q : D} {f : p ⟶ q}
    (h : SchemeSite.IsInverseImageOnSections (ρ ⋙ Sp) V (ρ.op ⋙ K) f) :
    SchemeSite.IsInverseImageOnSections Sp W K (ρ.map f) := by
  refine fun T ↦ ⟨fun t ↦ ?_, fun s hs ↦ hρ.vanishesAt_iff.1 ((h T).2 s (hρ.vanishesAt_iff.2 hs))⟩
  obtain ⟨p', q', a, b, g, s, ha, hb, hT, e, hs⟩ := (h T).1 t
  exact ⟨_, _, ρ.map a, ρ.map b, ρ.map g, s, hρ.map_mem ha, hρ.map_mem hb, hT,
    by rw [← ρ.map_comp, e, ρ.map_comp], hs⟩

namespace QuotientStack.LisseEtale

open Algebra.TensorProduct (includeLeft includeRight)

variable {k : Type} [Field k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsSeparable k F] {p q : LisseEtale S F}

/-- Every map of schemes over an algebraic quotient stack is a retract of a map of schemes over the
space. -/
theorem exists_retract_hom (f : p ⟶ q) : ∃ (p' q' : LisseEtale S.spaceStack F) (f' : p' ⟶ q')
    (i : p ⟶ (lisseMap F S.isSmooth_fromSpace).obj p')
    (r : (lisseMap F S.isSmooth_fromSpace).obj p' ⟶ p)
    (j : q ⟶ (lisseMap F S.isSmooth_fromSpace).obj q')
    (s : (lisseMap F S.isSmooth_fromSpace).obj q' ⟶ q), i ≫ r = 𝟙 p ∧ j ≫ s = 𝟙 q ∧
      i ≫ (lisseMap F S.isSmooth_fromSpace).map f' = f ≫ j ∧
        r ≫ f = (lisseMap F S.isSmooth_fromSpace).map f' ≫ s := by
  obtain ⟨H, _, _, g, _, hg⟩ := exists_universal_group S
  choose u hu hu' using id hg
  let L (p : LisseEtale S F) : p.ring →ₐ[k] p.ring ⊗[k] H := includeLeft
  let M (p : LisseEtale S F) : H →ₐ[k] p.ring ⊗[k] H := includeRight
  have hfin (p : LisseEtale S F) : ((L p).comp p.structureMap).toRingHom.FiniteType := by
    refine RingHom.FiniteType.comp (g := (L p).toRingHom) ?_ p.finiteType
    exact RingHom.finiteType_algebraMap.2
      (inferInstanceAs (Algebra.FiniteType p.ring (p.ring ⊗[k] H)))
  let X (p : LisseEtale S F) : LisseEtale S.spaceStack F :=
    ⟨⟨.of k (p.ring ⊗[k] H), (L p).comp p.structureMap,
      (mapGroup (M p) g • mapPoint (L p) p.point : S.Points (p.ring ⊗[k] H))⟩, hfin p,
      (isUniversal_fromSpace hg p.point).isSmooth p.isSmooth⟩
  let r (p : LisseEtale S F) : (lisseMap F S.isSmooth_fromSpace).obj (X p) ⟶ p :=
    .mk (p := (lisseMap F S.isSmooth_fromSpace).obj (X p)) (L p) rfl (mapGroup (M p) g)⁻¹
      (inv_smul_smul _ _)
  let σ {p : LisseEtale S F} {B : Type} [CommRing B] [Algebra k B] (a : p.ring →ₐ[k] B)
    (t : S.Group B) : p.ring ⊗[k] H →ₐ[k] B := Algebra.TensorProduct.productMap a (u B t)
  have hL {p : LisseEtale S F} {B : Type} [CommRing B] [Algebra k B] (a : p.ring →ₐ[k] B)
      (t : S.Group B) : (σ a t).comp (L p) = a := Algebra.TensorProduct.productMap_left a (u B t)
  have hM {p : LisseEtale S F} {B : Type} [CommRing B] [Algebra k B] (a : p.ring →ₐ[k] B)
      (t : S.Group B) : mapGroup (σ a t) (mapGroup (M p) g) = t := by
    rw [← mapGroup_comp]
    exact (congrArg (mapGroup · g)
      (Algebra.TensorProduct.productMap_right a (u B t))).trans (hu B t)
  have hσ {p : LisseEtale S F} {B : Type} [CommRing B] [Algebra k B] (a : p.ring →ₐ[k] B)
      (t : S.Group B) : mapPoint (σ a t) (mapGroup (M p) g • mapPoint (L p) p.point) =
        t • mapPoint a p.point := by
    rw [mapPoint_smul, hM, ← mapPoint_comp, hL]
  have hext {p : LisseEtale S F} {B : Type} [CommRing B] [Algebra k B] {a b : p.ring ⊗[k] H →ₐ[k] B}
      (h : a.comp (L p) = b.comp (L p))
      (h' : mapGroup a (mapGroup (M p) g) = mapGroup b (mapGroup (M p) g)) : a = b := by
    rw [← mapGroup_comp, ← mapGroup_comp] at h'
    exact Algebra.TensorProduct.ext h ((hu' B _ _ h').trans (hu' B _ _ rfl).symm)
  let i (p : LisseEtale S F) (t : S.Group p.ring) :
      p ⟶ (lisseMap F S.isSmooth_fromSpace).obj (X p) :=
    .mk (q := (lisseMap F S.isSmooth_fromSpace).obj (X p)) (σ (.id k p.ring) t)
      ((AlgHom.comp_assoc ..).symm.trans (congrArg (AlgHom.comp · p.structureMap) (hL _ t))) t
      ((congrArg _ (mapPoint_id _).symm).trans (hσ (.id k p.ring) t).symm)
  let t : S.Group (p.ring ⊗[k] H) := mapGroup (M p) g * (mapGroup (L p) f.translation)⁻¹
  have ht : t • mapPoint ((L p).comp f.algHom) q.point =
      mapGroup (M p) g • mapPoint (L p) p.point := by
    rw [mapPoint_comp, ← f.translation_smul, mapPoint_smul, mul_smul, inv_smul_smul]
  let f' : X p ⟶ X q := .mk (p := X p) (q := X q) (σ ((L p).comp f.algHom) t)
    ((AlgHom.comp_assoc ..).symm.trans ((congrArg (AlgHom.comp · q.structureMap) (hL _ t)).trans
      ((AlgHom.comp_assoc ..).trans (congrArg _ f.comp_structureMap)))) 1
    ((one_smul (S.spaceStack.Group _) _).trans (ht.symm.trans (hσ _ t).symm))
  refine ⟨X p, X q, f', i p f.translation, r p, i q 1, r q, ?_, ?_, ?_, ?_⟩
  · refine Hom.ext (hL _ _) ?_
    change mapGroup (σ (.id k p.ring) f.translation) (mapGroup (M p) g)⁻¹ * f.translation = 1
    rw [map_inv, hM, inv_mul_cancel]
  · refine Hom.ext (hL _ _) ?_
    change mapGroup (σ (.id k q.ring) 1) (mapGroup (M q) g)⁻¹ * 1 = 1
    rw [map_inv, hM, inv_mul_cancel]
  · have h₀ : (σ (.id k p.ring) f.translation).comp ((L p).comp f.algHom) = f.algHom := by
      rw [← AlgHom.comp_assoc, hL, AlgHom.id_comp]
    have h₁ : mapGroup (σ (.id k p.ring) f.translation) t = 1 := by
      rw [map_mul, hM, map_inv, ← mapGroup_comp, hL, mapGroup_id, mul_inv_cancel]
    refine Hom.ext (hext (p := q) ?_ ?_) ?_
    · refine (AlgHom.comp_assoc ..).trans ((congrArg _ (hL _ t)).trans (h₀.trans ?_))
      exact ((AlgHom.comp_assoc ..).trans ((congrArg _ (hL _ 1)).trans (AlgHom.comp_id _))).symm
    · exact (mapGroup_comp _ _ _).trans ((congrArg _ (hM _ t)).trans (h₁.trans
        ((mapGroup_comp _ _ _).trans ((congrArg _ (hM _ 1)).trans (map_one _))).symm))
    · exact congrArg (· * f.translation) ((map_one _).trans (map_one _).symm)
  · refine Hom.ext (hL _ _).symm ?_
    change mapGroup (L p) f.translation * (mapGroup (M p) g)⁻¹ =
      mapGroup (σ ((L p).comp f.algHom) t) (mapGroup (M q) g)⁻¹ * 1
    rw [map_inv, hM, mul_one, mul_inv_rev, inv_inv]

end QuotientStack.LisseEtale

section

open QuotientStack LisseEtale Weil

variable {k : Type} [Field k] {S T : QuotientStack k} {F : Type} [Field F]
  [Algebra k F]

/-- The étale morphisms to a scheme over the source of a smooth map are those to the scheme over the
target. -/
theorem isEtaleFibration_lisseMap [Algebra.IsSeparable k F] {φ : Map S T} (hφ : φ.IsSmooth) :
    IsEtaleFibration (lisseMap F hφ) (etale S F) (etale T F) where
  map_mem hf := IsEtale.lisseMap hφ hf
  exists_lift b hb :=
    let ⟨p', a, e, _, ha, h, _⟩ := exists_isEtale_lisseMap hφ b hb
    ⟨p', a, asIso e, ha, h⟩
  exists_map _ _ _ _ e :=
    let ⟨g', h₁, h₂⟩ := exists_lisseMap_map_eq hφ e.symm
    ⟨g', h₂.symm, h₁⟩

variable [S.IsAlgebraic] [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]

/-- A sheaf on an algebraic quotient stack is constructible, if its inverse image on the space
is. -/
theorem constructibleSheaf_of_fromSpace {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (h : constructibleSheaf S.spaceStack F R ((sheafInverseImage F S.isSmooth_fromSpace R).obj K)) :
    constructibleSheaf S F R K := by
  rw [constructibleSheaf_iff] at h ⊢
  have hρ := isEtaleFibration_lisseMap (F := F) S.isSmooth_fromSpace
  have hK {p q : LisseEtale S F} (f : p ⟶ q) : IsInverseImage K f := by
    refine isInverseImage_of_sections (fun f ↦ ?_) f
    obtain ⟨p', q', f', i, r, j, s, hr, hs, h₁, h₂⟩ := exists_retract_hom f
    refine (isSchemeSite S F).isInverseImageOnSections_of_retract (fun f h hh ↦ ?_) hr hs h₁ h₂
      (hρ.isInverseImageOnSections_map (h.2 f').sections)
    obtain ⟨s, h', f', hh', H⟩ := IsEtale.exists_isBaseChange f hh
    exact ⟨s, h', f', hh', H.isPullback⟩
  refine ⟨fun p Z _ hZ ↦ hρ.exists_isLocallyConstantOn (isSchemeSite S F) hK (fun p P ↦ ?_) h.1 p Z
    hZ, hK⟩
  obtain ⟨p', -, -, i, -⟩ := exists_retract_hom (𝟙 p)
  refine ⟨p, 𝟙 p, p', (isSchemeSite S F).of_isIso _, ?_, ⟨P, ?_⟩, ⟨i⟩⟩ <;>
    rw [(toTop S F).map_id]
  exacts [.id, rfl]

end

/-- A system on an algebraic quotient stack has constructible members, if its inverse image on the
space has. -/
theorem constructibleModule_of_fromSpace {k : Type} [Field k] [Fintype k] {S : QuotientStack k}
    [S.IsAlgebraic] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {V : Adic.ModuleSystem S F E}
    (h : constructibleModule S.spaceStack F E
      ((adicInverseImage F S.isSmooth_fromSpace E).obj V)) :
    constructibleModule S F E V :=
  fun m ↦ constructibleSheaf_of_fromSpace (h m)

end WebsterWilliamson
