import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TrivialRepresentation
import Canon.Lemmas.MainEquivalence.Isogeny.AdjointRetraction
import Canon.Lemmas.MainEquivalence.Isogeny.DeterminantLines
import Canon.Lemmas.SatakeTheory.Tori.BundleCoordinates

/-!
# The determinant line goes along maps of groups that keep the Lie algebra

Let the Lie algebra of the second group be, as a representation of the first, that of the first, or
the sum of it and of a trivial representation.  Then the inverse image of the determinant line of
the second group is the determinant line of the first.

## Main results

* `MainEquivalence.isDetLine_of_iso`: lines isomorphic to the determinant line.
* `MainEquivalence.LieRetraction.isDetLine_pullback`: inverse images of the determinant line.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory.BunPicard SatakeTheory.MainEquivalence SatakeTheory.Tori

namespace MainEquivalence

open LeviTwist

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}

/-- A line isomorphic to the determinant line is the determinant line. -/
theorem isDetLine_of_iso {L L' : StackLine (bunStack X (hopfGroup k H₁))} (i : StackLine.Iso L L')
    (h : IsDetLine L') : IsDetLine L := by
  obtain ⟨τ, hτ, hs, hm⟩ := h
  exact ⟨fun a => (τ a).comp (i.app a).toLinearMap.toAddMonoidHom,
    fun a => (hτ a).comp (i.app a).bijective,
    fun a r x => (congrArg (τ a) (map_smul (i.app a) r x)).trans (hs a r _),
    fun f x => (congrArg (τ _) (i.naturality f x)).trans (hm f _)⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- The inverse image of the determinant line is the determinant line if the normalised determinants
of the two Lie algebras agree. -/
theorem isDetLine_pullback_of_iso
    (e : Bun.normalisedDet ((adjointComodule k H₂).restrict φ.toCoalgHom)
      (Scheme.Modules.structureModule X.left) ≅ Bun.detAdjoint H₁ X)
    {L : StackLine (bunStack X (hopfGroup k H₂))} (hL : IsDetLine L) :
    IsDetLine (L.pullback (bunHopfMap X φ)) := by
  have d₁ := Bun.isLineBundle_detAdjoint H₁ X
  have d₂ := Bun.isLineBundle_detAdjoint H₂ X
  obtain ⟨i⟩ := nonempty_iso_sectionsLine hL d₂
  obtain ⟨a⟩ := nonempty_pullbackAlong_detAdjoint (X := X) φ
  have h : IsDetLine (sectionsLine d₁) := ⟨fun _ => AddMonoidHom.id _, fun _ =>
    Function.bijective_id, fun _ _ _ => rfl, fun _ _ => rfl⟩
  exact isDetLine_of_iso ((i.pullback _).trans ((sectionsPullbackIso φ d₂).trans
    (sectionsIso _ _ (a ≪≫ e)))) h

namespace LieRetraction

omit [IsAlgClosed k] in
/-- The Lie algebras of the two groups and the fixed part form a short exact sequence. -/
theorem shortExact (p : LieRetraction φ) : (ShortComplex.mk (lieIncl φ) p.fixedPart
    (FDComod.hom_ext p.fixedMap_comp_lieMap)).ShortExact :=
  FDComod.shortExact_of_range_eq_ker _ _ _
    (fun ξ η h => (p.map_lieMap ξ).symm.trans ((congrArg p.map h).trans (p.map_lieMap η)))
    (fun v => ⟨v.1, Subtype.ext ((p.coe_fixedMap v.1).trans (by rw [v.2, map_zero, sub_zero]))⟩)
    (Submodule.ext fun v => ⟨fun ⟨ξ, h⟩ => h ▸ LinearMap.congr_fun p.fixedMap_comp_lieMap ξ,
      fun h => ⟨p.map v, (sub_eq_zero.1 (congrArg Subtype.val h)).symm⟩⟩)

/-- **The determinant line goes along maps of groups with a constant complement.** -/
theorem isDetLine_pullback (p : LieRetraction φ) {L : StackLine (bunStack X (hopfGroup k H₂))}
    (hL : IsDetLine L) : IsDetLine (L.pullback (bunHopfMap X φ)) := by
  have hO : (Scheme.Modules.structureModule X.left).IsVectorBundle :=
    Scheme.Modules.isVectorBundle_of_frames fun _ =>
      ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule (X := X.left) ⊤⟩
  obtain ⟨i⟩ := FurtherNotions.nonempty_normalisedDet_iso_tensor (C := X) hO _ p.shortExact
  have h₁ := Bun.isLineBundle_normalisedDet (C := X) (adjointComodule k H₁) hO
  have h₂ := Bun.isLineBundle_normalisedDet (C := X)
    ((adjointComodule k H₂).restrict φ.toCoalgHom) hO
  let t : FDComod.{u, u} k H₁ := FDComod.trivialRep H₁ (LinearMap.ker p.map)
  obtain ⟨e⟩ := (StackModule.IsLineBundle.class_eq_iff h₂ h₁).1 <|
    (h₂.class_eq_mul h₁ (Bun.isLineBundle_normalisedDet t hO) i).trans (by
      rw [Bun.class_normalisedDet_of_trivial t (fun _ => rfl) hO, mul_one])
  exact isDetLine_pullback_of_iso e hL

end LieRetraction

end MainEquivalence

end
