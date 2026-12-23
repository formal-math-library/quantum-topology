import Canon.Lemmas.MainEquivalence.Isogeny.Positions
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FibreSimples
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OffLifts

/-!
# The values of a Satake functor at irreducible representations, along a map of groups

Let `G₁ → G₂` be an isogeny of reductive groups or the inclusion of a factor of a product.
Restriction of representations along its dual, a Satake functor of `G₂` and pullback of crystals
take an irreducible representation of highest weight `μ` to the simple perverse crystal of the orbit
of `μ`.

## Main results

* `MainEquivalence.mem_orbitClosurePoints_iff_comp`: closures of orbits and their images.
* `MainEquivalence.sendsIrreducibleToSimple_restriction`: the values are simple.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsTheory HopfAlgebra
open SatakeTheory.MainEquivalence (isogenyHom)
open LanglandsTheory.Kashiwara (zeroCrystals)

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {Λ₁ Λ₂ : Type u}
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁}
  {f : Λ₂ →+ Λ₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, u + 1} φ)

omit [ConnectedSpace (PrimeSpectrum H₁)] in
/-- Points of the affine Grassmannian at a point of the curve that do not lift along an isogeny do
not lift as points of the Grassmannian of the curve. -/
theorem pointsOff_grassmannianFibreMap_subset (hH₂ : IsReductive k H₂)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) : pointsOff (grassmannianFibreMap hφ hH₂ x) ⊆
      (grassmannianGerbeAt.inclusion x).obj ⁻¹' pointsOff (grassmannianMap hφ 0 hH₂) :=
  fun a ha b hb => ⟨fun g => (ha ⟨b, (RootedGrassmannianPoint.IsAt.of_hom g a.property :)⟩ hb).false
    (ObjectProperty.homMk g)⟩

section Positions

variable {x : testScheme (CommAlgCat.of k k) ⟶ X} (h : KeepsPositions P₁ P₂ φ f)
  (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) {a : (grassmannianGerbeAt (H := H₁) x).obj}
  {b : (grassmannianGerbeAt (H := H₂) x).obj}
  (hb : Nonempty ((grassmannianGerbeAt (H := H₂) x).p.obj b ≅ CommAlgCat.of k k))
  (hab : Nonempty ((grassmannianFibreMap hφ hH₂ x).obj a ≅ b))

include h hH₁ hb hab

/-- A rational point of the affine Grassmannian and its image have positions that match. -/
theorem exists_mem_orbitPoints_and :
    ∃ l, a ∈ pointsOver x (orbitPoints P₁.toBorelTorus x l) ∧
      b ∈ pointsOver x (orbitPoints P₂.toBorelTorus x (l.comp f)) := by
  obtain ⟨i⟩ := hab
  obtain ⟨l, hl, -⟩ := existsUnique_mem_orbitPoints P₁.toBorelTorus hH₁ a
    (hb.map ((grassmannianGerbeAt (H := H₂) x).p.mapIso i ≪≫ ·))
  obtain ⟨hd, hp⟩ := mem_pointsOver_orbitPoints.1
    ((mem_orbitPoints_grassmannianFibreMap_iff hφ x h hH₁ hH₂ a l).2 hl)
  exact ⟨l, hl, mem_pointsOver_orbitPoints.2 ⟨hd, hasPosition_of_hom _ _ i.hom.hom.hom hb hp⟩⟩

/-- Rational points of an orbit and their images. -/
theorem mem_orbitPoints_iff_comp {l : Λ₁ →+ ℤ} :
    a ∈ pointsOver x (orbitPoints P₁.toBorelTorus x l) ↔
      b ∈ pointsOver x (orbitPoints P₂.toBorelTorus x (l.comp f)) := by
  obtain ⟨m, ha, hb⟩ := exists_mem_orbitPoints_and hφ h hH₁ hH₂ hb hab
  exact ⟨fun h' => eq_of_mem_orbitPoints _ hH₁ ha h' ▸ hb, fun h' =>
    h.injective_comp (eq_of_mem_orbitPoints _ hH₂ hb h') ▸ ha⟩

/-- **Rational points of the closure of an orbit** and their images. -/
theorem mem_orbitClosurePoints_iff_comp {l : Λ₁ →+ ℤ} (hl : P₁.IsDominant l) :
    a ∈ pointsOver x (orbitClosurePoints P₁.toBorelTorus x l) ↔
      b ∈ pointsOver x (orbitClosurePoints P₂.toBorelTorus x (l.comp f)) := by
  obtain ⟨m, ha, hb⟩ := exists_mem_orbitPoints_and hφ h hH₁ hH₂ hb hab
  rw [mem_orbitClosurePoints_iff _ hH₁ hl ha,
    mem_orbitClosurePoints_iff _ hH₂ (h.isDominant_comp_iff.2 hl) hb, h.dominanceLE_comp_iff]

end Positions

variable {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁] [ConnectedSpace (PrimeSpectrum Hd₁)]
  [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {φd : Hd₁ →ₐc[k] Hd₂} {BG₁ BG₂ : Prestack k}
  {η₁ : classifyingPoints k Hd₁ ⟶ BG₁.obj} {η₂ : classifyingPoints k Hd₂ ⟶ BG₂.obj} {r : BG₂ ⟶ BG₁}
  {S : representationFamily X BG₂ ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}

/-- **Irreducible representations go to the simple perverse crystals of their orbits.** -/
theorem sendsIrreducibleToSimple_restriction (h : KeepsPositions P₁ P₂ φ f)
    (hi : IsIntegralHom (isogenyHom φ).left)
    (hd : KeepsHighestWeights Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (hHd₁ : IsReductive k Hd₁)
    (hHd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂) (hη₁ : IsClassifyingStack k Hd₁ η₁)
    (hη₂ : IsClassifyingStack k Hd₂ η₂) (hr : IsInducedClassifyingMap φd η₂ η₁ r)
    (hS : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η₂ S) :
    SendsIrreducibleToSimple P₁.toBorelTorus Pd₁.toBorelTorus η₁
      fun F => ((representationRestriction X r ≫ S ≫ isogenyPullback hφ X) ≫
        (automorphicFamily k H₁ X).ι).app _ F := by
  intro V μ F hV hμ hF hM x
  let G := (representationRestriction X r).app _ F
  let M := (S ≫ (automorphicFamily k H₂ X).ι).app _ G
  have hT : IsHalfTwisted M := (vertex_mem_fullSubcomplex_iff _).1 (S.app _ G).2
  obtain ⟨hV', hμ'⟩ := hd hV hμ
  have hM₂ : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)) := hM
  obtain ⟨hl, hs, hc, hn, -⟩ : IsSimpleOfWeightAt P₂.toBorelTorus M hM₂ x (μ.toAddMonoidHom.comp f) :=
    hS.2.2.2.1 _ _ G hV' hμ' (isGivenByRepresentation_restriction hη₁ hr hF) hM₂ x
  have hl' := h.isDominant_comp_iff.1 hl
  have hz : fibreRestriction M hM₂ x ∈ zeroCrystals _ (pointsOff (grassmannianFibreMap hφ hH₂ x)) :=
    fun b hb => SatakeTheory.mem_zeroCrystals_hoPullback (grassmannianGerbeAt.inclusion x)
      (M := SSet.hoObj (grassmannianRestriction M hM₂))
      (mem_zeroCrystals_pointsOff hφ h hi hd hH₁ hH₂ hHd₁ hHd₂ hdual₂ hη₁ hη₂ hr hS hF hM₂) b
      (pointsOff_grassmannianFibreMap_subset hφ hH₂ x hb)
  have hff := bijective_grassmannianFibreMap_map hφ x hi hH₁ hH₂
  have hg := liftsGenerically_grassmannianFibreMap hφ hH₁ hH₂ x
  have hs' := isSimplePerverse_fibreRestriction_localHeckePullback P₁.toBorelTorus hφ hi hH₁ hH₂ hT
    hM₂ x hz hs
  have e := fibreRestriction_eq_pullback x
    (grassmannianRestriction_localHeckePullback hφ hH₂ 0 M hM₂)
  change IsSimpleOfWeightAt P₁.toBorelTorus ((localHeckePullback hφ X).app _ M) hM₂ x _
  rw [pointsOver_sdiff] at hn
  refine ⟨hl', hs', ?_, ?_, (vertex_mem_fullSubcomplex_iff _).1
    ((representationRestriction X r ≫ S ≫ isogenyPullback hφ X).app _ F).2⟩ <;> rw [e]
  · exact (isSupportedIn_pullback_iff hff hg hz fun a b hb hab =>
      mem_orbitClosurePoints_iff_comp hφ h hH₁ hH₂ hb hab hl').2 hc
  · rw [pointsOver_sdiff]
    exact fun hs' => hn ((isSupportedIn_pullback_iff hff hg hz fun a b hb hab =>
      and_congr (mem_orbitClosurePoints_iff_comp hφ h hH₁ hH₂ hb hab hl')
        (not_congr (mem_orbitPoints_iff_comp hφ h hH₁ hH₂ hb hab))).1 hs')

end MainEquivalence

end
