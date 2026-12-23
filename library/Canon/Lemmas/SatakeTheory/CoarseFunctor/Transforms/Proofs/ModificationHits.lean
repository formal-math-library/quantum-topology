import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.LocalHit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothHits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.UpperBound

/-!
# Covectors of a crystal that is given by modifications over an open set

Let a crystal on a product with a proper scheme be given by modifications over an open part, and let
the compatible points of a covector lie over an open set where the crystal of the types has a
shifted structure sheaf as a retract.  If all modifications of some type have characteristic
covectors with the same pullback, then the covector is hit over this set.

## Main results

* `SatakeTheory.Transforms.LocalModification.exists_isHit`: the statement.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open scoped AlgebraicGeometry
open AlgebraicGeometry (Spec LocallyOfFiniteType IsProper Smooth IsSeparated QuasiCompact
  morphismRestrict_ι_assoc)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Γ : Over (Spec (.of k))} [IsProper Γ.hom] {E B Z : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory}
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {N : Crystals B} {P : Crystals E}
  {ν : A →ₐ[k] End N} {π : A →ₐ[k] End P} {U : Γ.left.Opens}
  {K : Crystals (schemePoints (openPart U))}

/-- **Covectors of crystals given by modifications** over an open set. -/
theorem LocalModification.exists_isHit (M : LocalModification s t ν π U K) (hE : IsProduct s t)
    (hB : B.HasFibreProducts) (hB' : HasCharts B) (hZ : Z.HasFibreProducts) (O : Γ.left.Opens)
    [Smooth (O.ι ≫ Γ.hom)] (d : ℤ)
    (hK : Nonempty (Retract ((𝟙_ (Crystals _))⟦d⟧) ((openPull (U.ι ⁻¹ᵁ O)).obj K))) {x : Z.obj}
    (hx : IsField (Z.p.obj x)) (hx' : Crystals.HasChartAt x) {χ : A →ₐ[k] Z.p.obj x}
    {ξ : Covector x} (hO : ∀ w, IsCompatiblePoint M.base M.kind M.result ν χ ξ w →
      support (t.obj (M.inclusion.obj (M.forget.obj w))) ⊆ O) {e : M.part.obj}
    (m : x ⟶ s.obj (M.inclusion.obj e)) (he : IsField (M.part.p.obj e))
    (hw : ∀ (w : M.points.obj) (n : e ⟶ M.forget.obj w), IsField (M.points.p.obj w) →
      ∃ (v : M.points.obj) (f : w ⟶ v), IsEqualPoint M.base M.result ν χ ξ
        (m ≫ (M.inclusion.comp s).map (n ≫ M.forget.map f))) :
    ∃ e' : E.obj, support (t.obj e') ⊆ O ∧ IsHit s π χ ξ e' := by
  have := LocallyOfFiniteType.isLocallyNoetherian Γ.hom
  have : IsSeparated (openPart U).hom := inferInstanceAs (IsSeparated (U.ι ≫ Γ.hom))
  have : QuasiCompact (openPart U).hom := inferInstanceAs (QuasiCompact (U.ι ≫ Γ.hom))
  have : LocallyOfFiniteType (openPart U).hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ Γ.hom))
  have : Smooth ((U.ι ⁻¹ᵁ O).ι ≫ (openPart U).hom) := by
    change Smooth ((U.ι ⁻¹ᵁ O).ι ≫ U.ι ≫ Γ.hom)
    rw [← morphismRestrict_ι_assoc]
    infer_instance
  -- the type lies in the open set, since some modification is compatible
  have heO : support (t.obj (M.inclusion.obj e)) ⊆ O := by
    obtain ⟨z, hz, _, ⟨l⟩⟩ := id hx'
    obtain ⟨y, _, ⟨l'⟩⟩ := exists_finiteType_point (isField_map M.type he)
    obtain ⟨-, -, -, -, -, -, -, -, -, v, -, n, hv, -⟩ :=
      M.isModified.exists_isAdapted M.isProduct hB hB' hz he (l ≫ m) l'
    obtain ⟨v', f, h₁, hc, _, η, ξ', hξ, hη, h₂⟩ := hw v n hv
    have h₃ := hO v' ⟨_, h₁, hc, ‹_›, η, ⟨ξ', hξ, fun _ _ _ _ _ _ => by rw [hη]⟩, h₂⟩
    have h₄ : IsField (M.points.p.obj v') := (algebraIso M.result v').symm.toMulEquiv.isField h₁
    exact (support_subset (t.map (M.inclusion.map (n ≫ M.forget.map f)))
      (isField_map t (isField_map M.inclusion he))
        (isField_map t (isField_map M.inclusion (isField_map M.forget h₄)))).trans h₃
  obtain ⟨e', f, h⟩ := M.isModified.exists_isHit M.isProduct hB hB' hZ (U.ι ⁻¹ᵁ O) d hK hx hx' m he
    (fun u hu => heO ((M.support_inclusion e).ge ⟨u, hu, rfl⟩)) hw
  refine ⟨M.inclusion.obj e', (support_subset_of_hom (t.map (M.inclusion.map f))).trans heO, ?_⟩
  obtain ⟨m', he', _, ξ', hξ, h'⟩ := id h
  have : Smooth (openPartι U).left := inferInstanceAs (Smooth U.ι)
  have : IsSeparated (openPartι U).left := inferInstanceAs (IsSeparated U.ι)
  exact (isHit_pull_iff (hE.isCartesian M.isProduct rfl M.inclusion_comp).isFormallySmooth
    (M.isProduct.hasFibreProducts hZ (hasFibreProducts_schemePoints _))
      (hE.hasFibreProducts hZ (hasFibreProducts_schemePoints Γ)) he' h'.hasChartAt).1 h

end SatakeTheory.Transforms

end
