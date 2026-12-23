import Canon.StatementNotions.WebsterWilliamson.Stalk

/-!
# The images of the geometric points under the Frobenius map

The image of a geometric point under the Frobenius map is its conjugate. So the points over the
finite base field are isomorphic to their images.
-/

open CategoryTheory Limits Functor GrothendieckTopology Point

noncomputable section

namespace WebsterWilliamson.GrothendieckTopology.Point

variable {C N N' : Type*} [Category* C] [Category* N] [Category* N'] [LocallySmall.{0} C]
  [InitiallySmall.{0} N] [InitiallySmall.{0} N'] {p : N ⥤ C} {p' : N' ⥤ C} (t : N ⥤ N') [t.Initial]
  (e : t ⋙ p' ≅ p)

include e in
/-- The fibres of a point do not change on an initial subcategory of the neighbourhoods. -/
theorem nonempty_fiber_iso :
    Nonempty (ofIsCofiltered.fiber.{0} p ≅ ofIsCofiltered.fiber.{0} p') := by
  have : HasColimitsOfShape Nᵒᵖ Type := hasColimitsOfShape_of_finallySmall _ _
  have : HasColimitsOfShape N'ᵒᵖ Type := hasColimitsOfShape_of_finallySmall _ _
  exact ⟨isoWhiskerLeft shrinkYoneda.{0} (isoWhiskerRight ((whiskeringLeft _ _ _).mapIso
    (NatIso.op e)) colim ≪≫
      isoWhiskerLeft ((whiskeringLeft _ _ _).obj p'.op) (Final.colimIso t.op))⟩

omit [LocallySmall.{0} C] in
/-- Two points with isomorphic fibres are isomorphic. -/
theorem nonempty_iso_of_fiber_iso {J : GrothendieckTopology C} {Φ Ψ : Point.{0} J}
    (e : Φ.fiber ≅ Ψ.fiber) : Nonempty (Φ ≅ Ψ) :=
  ⟨⟨e.inv⟩, ⟨e.hom⟩, hom_ext e.hom_inv_id, hom_ext e.inv_hom_id⟩

instance {A B : C ⥤ Type} (α : A ⟶ B) [IsIso α] : (CategoryOfElements.map α).IsEquivalence where
  faithful := ⟨fun h ↦ Subtype.ext congr(($h).1)⟩
  full := ⟨fun {x y} f ↦ ⟨⟨f.1, ((isIso_iff_bijective (α.app y.1)).1 inferInstance).1
    ((NatTrans.naturality_apply α f.1 x.2).trans f.2)⟩, rfl⟩⟩
  essSurj := ⟨fun y ↦ ⟨⟨y.1, (inv α).app y.1 y.2⟩, ⟨eqToIso (Sigma.ext rfl (heq_of_eq
    congr(($(IsIso.inv_hom_id α)).app y.1 y.2)))⟩⟩⟩

omit [LocallySmall.{0} C] in
/-- Isomorphic points have isomorphic images. -/
theorem nonempty_map_iso {D : Type*} [Category* D] [LocallySmall.{0} D]
    {J : GrothendieckTopology C} {Φ Ψ : Point.{0} J} (e : Φ ≅ Ψ) (F : C ⥤ D)
    (K : GrothendieckTopology D) [F.IsCocontinuous J K] : Nonempty (Φ.map F K ≅ Ψ.map F K) := by
  have : IsIso e.hom.hom := ⟨e.inv.hom, congr(($e.inv_hom_id).hom), congr(($e.hom_inv_id).hom)⟩
  obtain ⟨i⟩ := nonempty_fiber_iso (CategoryOfElements.map e.hom.hom)
    (p' := CategoryOfElements.π Φ.fiber ⋙ F) (Iso.refl _)
  exact nonempty_iso_of_fiber_iso i.symm

end WebsterWilliamson.GrothendieckTopology.Point

namespace WebsterWilliamson.QuotientStack.GeometricPoint

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsSeparable k F] (σ : F ≃ₐ[k] F)

/-- The conjugate of a geometric point under an automorphism of the field. -/
def conj : GeometricPoint S F ⥤ GeometricPoint S F where
  obj P := ⟨(LisseEtale.conj σ.symm).obj P.scheme, σ.toAlgHom.comp P.value, AlgHom.ext fun c ↦
    (congrArg σ (DFunLike.congr_fun P.value_comp_structureMap (σ.symm c))).trans
      (σ.apply_symm_apply c)⟩
  map f := ⟨(LisseEtale.conj σ.symm).map f.1, f.2.1, congrArg σ.toAlgHom.comp f.2.2⟩

instance : (conj (S := S) σ).Faithful where
  map_injective h := Subtype.ext ((LisseEtale.conj σ.symm).map_injective (congrArg Subtype.val h))

instance : (conj (S := S) σ).Full where
  map_surjective {P Q} f := by
    obtain ⟨g, hg⟩ := (LisseEtale.conj σ.symm).map_surjective f.1
    have hg' : g.algHom = f.1.algHom := congrArg LisseEtale.Hom.algHom hg
    refine ⟨⟨g, ?_, AlgHom.ext fun a ↦ σ.injective ?_⟩, Subtype.ext hg⟩
    · rw [LisseEtale.IsEtale, hg']
      exact f.2.1
    · rw [hg']
      exact DFunLike.congr_fun f.2.2 a

instance : (conj (S := S) σ).EssSurj where
  mem_essImage P := by
    let p := (LisseEtale.conj σ.symm).obj ((LisseEtale.conj σ).obj P.scheme)
    have h : p.structureMap = P.scheme.structureMap :=
      AlgHom.ext fun c ↦ congrArg P.scheme.structureMap (σ.apply_symm_apply c)
    have h₁ : (1 : S.Group P.scheme.ring) • P.scheme.point =
        mapPoint (AlgHom.id k _) P.scheme.point := (one_smul _ _).trans (mapPoint_id _).symm
    have h₂ : mapGroup (AlgHom.id k P.scheme.ring) (1 : S.Group P.scheme.ring) * 1 = 1 :=
      (mul_one _).trans (map_one _)
    let e : p ≅ P.scheme :=
      { hom := .mk (p := p) (AlgHom.id k _) h.symm 1 h₁
        inv := .mk (q := p) (AlgHom.id k _) h 1 h₁
        hom_inv_id := LisseEtale.Hom.ext rfl h₂
        inv_hom_id := LisseEtale.Hom.ext rfl h₂ }
    exact ⟨(conj σ.symm).obj P, ⟨isoMk e (AlgHom.ext fun a ↦ σ.apply_symm_apply (P.value a))⟩⟩

instance : (conj (S := S) σ).IsEquivalence where

omit σ in
/-- Isomorphic geometric points have isomorphic stalks. -/
theorem nonempty_toPoint_iso [IsAlgClosure k F] {P Q : GeometricPoint S F} (e : P ≅ Q) :
    Nonempty (P.toPoint ≅ Q.toPoint) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨i⟩ := GrothendieckTopology.Point.nonempty_fiber_iso (Over.map e.hom)
    (p' := Over.forget Q ⋙ forget) (p := Over.forget P ⋙ forget)
    (isoWhiskerRight (Over.mapForget e.hom) forget)
  exact GrothendieckTopology.Point.nonempty_iso_of_fiber_iso i

end

variable [Fintype k] [IsAlgClosure k F]

/-- The image of a geometric point under the Frobenius map is its conjugate. -/
theorem nonempty_frobeniusPoint_iso (P : GeometricPoint S F) : Nonempty (frobeniusPoint P.toPoint ≅
    ((conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F)).obj P).toPoint) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k F
  let p : Over P ⥤ LisseEtale S F := Over.forget P ⋙ forget
  let t : Over P ⥤ P.toPoint.fiber.Elements := GrothendieckTopology.Point.ofIsCofiltered.functor p
  have : t.Initial :=
    inferInstanceAs (GrothendieckTopology.Point.ofIsCofiltered.functor.{0} p).Initial
  obtain ⟨i⟩ := GrothendieckTopology.Point.nonempty_fiber_iso t
    (p' := CategoryOfElements.π P.toPoint.fiber ⋙ LisseEtale.conj σ.symm)
    (p := p ⋙ LisseEtale.conj σ.symm) (Iso.refl _)
  obtain ⟨i'⟩ := GrothendieckTopology.Point.nonempty_fiber_iso (Over.post (X := P) (conj σ))
    (p' := Over.forget ((conj σ).obj P) ⋙ forget) (p := p ⋙ LisseEtale.conj σ.symm) (Iso.refl _)
  exact GrothendieckTopology.Point.nonempty_iso_of_fiber_iso (i.symm ≪≫ i')

end WebsterWilliamson.QuotientStack.GeometricPoint
