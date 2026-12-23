import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.MainEquivalence.AffineQuotient.CosetAction
import Canon.Lemmas.MainEquivalence.AffineQuotient.InvertibleMatrices

/-!
# Invertible matrices modulo a group that acts from two sides

Let `G` be a closed subgroup of `GL_n` that is linearly reductive.  Pairs in `G × G` act on
invertible matrices from two sides.  The first factor acts freely, with quotient `GL_n / G` by
`x ↦ x⁻¹`, so the quotient stack of this action is that of the second factor on `GL_n / G`.

## Main definitions

* `MainEquivalence.inverseCoset π x`: the coset of the inverse of an invertible matrix.
* `MainEquivalence.toCosetQuotient`: the map of quotient prestacks.

## Main results

* `MainEquivalence.faithful_toCosetQuotient`, `MainEquivalence.full_toCosetQuotient`: it is fully
  faithful.
* `MainEquivalence.exists_covering_toCosetQuotient`: it is surjective, étale locally.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry FDComod HopfAlgebra HopfAlgebra.GeneralLinearQuotient
  Module.GeneralLinearBasis SatakeTheory.DerivedFoundations TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] {n : ℕ} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {v : Fin n → Fin n → H} (hv : FDComod.IsComatrix (k := k) v) {π : CoordRing k n →ₐc[k] H}

/-- The action of pairs on invertible matrices from two sides. -/
abbrev twoSidedCoaction : AffineCoaction k (H ⊗[k] H) (InvertibleFunctions k n) :=
  generalLinearCoaction (hv.map (i := includeLeftBialgHom k H H))
    (hv.map (i := includeRightBialgHom k H H))

variable (π) in
/-- The coset of the inverse of an invertible matrix. -/
def inverseCoset {T : CommAlgCat.{u} k} (x : InvertibleFunctions k n →ₐ[k] T) :
    rightInvariants π →ₐ[k] T :=
  (algHom (matrixPoint x)⁻¹).comp (rightInvariants π).val

theorem comp_inverseCoset {T T' : CommAlgCat.{u} k} (f : T →ₐ[k] T')
    (x : InvertibleFunctions k n →ₐ[k] T) :
    f.comp (inverseCoset π x) = inverseCoset π (f.comp x) := by
  have h := (map_inv (HopfAlgebra.pointsMap k (CoordRing k n) f) (matrixPoint x)).symm
  have h' : HopfAlgebra.pointsMap k (CoordRing k n) f (matrixPoint x) = matrixPoint (f.comp x) :=
    Units.ext rfl
  rw [h'] at h
  exact (congrArg (fun p => (algHom p).comp (rightInvariants π).val) h).symm

variable (hπ : ∀ i j, π (entry k n i j) = v i j) (hs : Function.Surjective π) {μ : H →ₗ[k] k}
  (hμ : RightComodule.IsNormalizedIntegral μ)

include hπ hs hμ

/-- The first factor does not change the coset and the second one translates it. -/
theorem inverseCoset_translate {T : CommAlgCat.{u} k} (g : Points k (H ⊗[k] H) T)
    (x : InvertibleFunctions k n →ₐ[k] T) :
    inverseCoset π (SatakeTheory.DerivedFoundations.translate (twoSidedCoaction hv).coact
      (algHom g) x) = SatakeTheory.DerivedFoundations.translate
        (pullbackCoaction (invariantCoaction π) π).coact
          (algHom (pointsPrecomp (includeRightBialgHom k H H) T g)) (inverseCoset π x) := by
  rw [inverseCoset, inverseCoset, translate_pullback_invariantCoaction, eq_comm,
    comp_val_eq_iff hs hμ]
  refine ⟨(pointsPrecomp (includeLeftBialgHom k H H) T g)⁻¹, ?_⟩
  rw [matrixPoint_translate hv hπ, map_inv, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

theorem act_inverseCoset {a b : (affineAction (twoSidedCoaction hv)).QuotientPoint} (f : a ⟶ b) :
    (affineAction (pullbackCoaction (invariantCoaction π) π)).act b.base
      (pointsPrecomp (includeRightBialgHom k H H) b.base f.elem)
      ((affineAction (pullbackCoaction (invariantCoaction π) π)).space.map f.base
        (CommAlgCat.ofHom (inverseCoset π a.point.hom))) =
          CommAlgCat.ofHom (inverseCoset π b.point.hom) := by
  refine CommAlgCat.hom_ext (Eq.trans ?_ (congrArg (inverseCoset π)
    (congrArg CommAlgCat.Hom.hom f.act_map)))
  refine Eq.trans ?_ (inverseCoset_translate hv hπ hs hμ f.elem
    (f.base.hom.comp a.point.hom)).symm
  exact congrArg (SatakeTheory.DerivedFoundations.translate
    (pullbackCoaction (invariantCoaction π) π).coact _) (comp_inverseCoset f.base.hom a.point.hom)

/-- Invertible matrices with the same coset, up to the second factor, are in one orbit. -/
theorem exists_translate_eq {T : CommAlgCat.{u} k} {g : Points k H T}
    {x y : InvertibleFunctions k n →ₐ[k] T}
    (h : SatakeTheory.DerivedFoundations.translate (pullbackCoaction (invariantCoaction π) π).coact
      (algHom g) (inverseCoset π x) = inverseCoset π y) :
    ∃ q : Points k (H ⊗[k] H) T, pointsPrecomp (includeRightBialgHom k H H) T q = g ∧
      SatakeTheory.DerivedFoundations.translate (twoSidedCoaction hv).coact (algHom q) x = y := by
  rw [inverseCoset, translate_pullback_invariantCoaction, inverseCoset, comp_val_eq_iff hs hμ] at h
  obtain ⟨s, hs'⟩ := h
  obtain ⟨q, hq⟩ := (LanglandsTheory.bijective_pointsPair_tensor H T).2 (s⁻¹, g)
  obtain ⟨hq₁, hq₂⟩ := Prod.ext_iff.1 hq
  refine ⟨q, hq₂, bijective_matrixPoint.1 ?_⟩
  dsimp only at hq₁ hq₂
  rw [matrixPoint_translate hv hπ, hq₁, hq₂, ← inv_inj, ← hs']
  simp [mul_assoc]

/-- The quotient by the first factor, on quotient prestacks. -/
def toCosetQuotient :
    (ClassicalPrestack.quotient (affineAction (twoSidedCoaction hv))).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.quotient
        (affineAction (pullbackCoaction (invariantCoaction π) π))).toBasedCategory where
  obj a := ⟨a.base, CommAlgCat.ofHom (inverseCoset π a.point.hom)⟩
  map {_ b} f := ⟨f.base, pointsPrecomp (includeRightBialgHom k H H) b.base f.elem,
    act_inverseCoset hv hπ hs hμ f⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl
    (map_one (pointsPrecomp (includeRightBialgHom k H H) a.base))
  map_comp {_ _ c} _ g := ActedFunctor.QuotientPoint.Hom.ext rfl
    (map_mul (pointsPrecomp (includeRightBialgHom k H H) c.base) g.elem _)
  w := rfl

theorem faithful_toCosetQuotient : (toCosetQuotient hv hπ hs hμ).toFunctor.Faithful where
  map_injective {a b} f f' h := by
    have h₁ : f.base = f'.base := (congrArg ActedFunctor.QuotientPoint.Hom.base h :)
    have h₂ : pointsPrecomp (includeRightBialgHom k H H) b.base f.elem =
        pointsPrecomp (includeRightBialgHom k H H) b.base f'.elem :=
      (congrArg ActedFunctor.QuotientPoint.Hom.elem h :)
    refine ActedFunctor.QuotientPoint.Hom.ext h₁
      ((LanglandsTheory.bijective_pointsPair_tensor H b.base).1 (Prod.ext ?_ h₂))
    have e := (matrixPoint_translate hv hπ f.elem (f.base.hom.comp a.point.hom)).symm.trans
      ((congrArg (fun x : CommAlgCat.of k (InvertibleFunctions k n) ⟶ b.base => matrixPoint x.hom)
        (f.act_map.trans f'.act_map.symm)).trans
          (matrixPoint_translate hv hπ f'.elem (f'.base.hom.comp a.point.hom)))
    rw [h₁, h₂, mul_left_inj, mul_left_inj] at e
    exact pointsPrecomp_injective π hs b.base e

theorem full_toCosetQuotient : (toCosetQuotient hv hπ hs hμ).toFunctor.Full where
  map_surjective {a b} f := by
    obtain ⟨q, hq, h⟩ := exists_translate_eq hv hπ hs hμ (g := f.elem)
      (x := f.base.hom.comp a.point.hom) (y := b.point.hom)
      ((congrArg (SatakeTheory.DerivedFoundations.translate
        (pullbackCoaction (invariantCoaction π) π).coact _)
          (comp_inverseCoset f.base.hom a.point.hom).symm).trans
            (congrArg CommAlgCat.Hom.hom f.act_map))
    exact ⟨⟨f.base, q, CommAlgCat.hom_ext h⟩, ActedFunctor.QuotientPoint.Hom.ext rfl hq⟩

/-- Points of the quotient come from invertible matrices, étale locally. -/
theorem exists_covering_toCosetQuotient [Infinite k] [Algebra.Smooth k H]
    (y : (ClassicalPrestack.quotient
      (affineAction (pullbackCoaction (invariantCoaction π) π))).obj) :
    ∃ (x : (ClassicalPrestack.quotient (affineAction (twoSidedCoaction hv))).obj)
      (m : y ⟶ (toCosetQuotient hv hπ hs hμ).obj x),
        ((ClassicalPrestack.quotient _).p.map m).hom.toRingHom.Etale ∧
          ((ClassicalPrestack.quotient _).p.map m).hom.toRingHom.FaithfullyFlat := by
  obtain ⟨T, y⟩ := y
  obtain ⟨T', f, p, hf, hf', hp⟩ := (isTorsor_rightInvariants hs hμ).exists_etale_point y.hom
  obtain ⟨x, hx⟩ := bijective_matrixPoint.2 (Points.ofAlgHom k (CoordRing k n) p)⁻¹
  refine ⟨⟨T', CommAlgCat.ofHom x⟩, ⟨f, 1, ?_⟩, hf, hf'⟩
  rw [map_one]
  refine CommAlgCat.hom_ext (AlgHom.ext fun r => (hp r).symm.trans ?_)
  change p r.1 = algHom (matrixPoint x)⁻¹ r.1
  rw [hx, inv_inv, algHom_ofAlgHom]

end MainEquivalence

end
