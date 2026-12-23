import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.MapGerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.StalkPairings
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MemberStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.OpenSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Extension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Strata

/-!
# The constant sheaf on a closed substack

Let `U` be an open substack. The restriction of the constant sheaf to the complement of `U` vanishes
outside this complement, and it is constant over it.

## Main results

* `WebsterWilliamson.exists_vanishesOutside`: the sheaves that are zero on `U`.
* `WebsterWilliamson.isConstantOver_locallyConstantSheaf`
* `WebsterWilliamson.isConstantOver_cokernel`
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]

variable (F R) in
/-- The complement of an open part in a scheme is closed, and the sheaves that are zero on the open
part vanish outside it. -/
theorem exists_vanishesOutside (U : OpenPart S) (p : LisseEtale S F) :
    ∃ D : Set (PrimeSpectrum p.ring), IsClosed D ∧
      (∀ {P : GeometricPoint S F} (f : P.scheme ⟶ p),
        spectrumMap f P.prime ∈ D ↔ P.point ∉ U.1 F) ∧
      ∀ W : Charts.WeilSheaf S F R, IsZero ((Charts.restriction F R U).obj W) →
        VanishesOutside D W := by
  obtain ⟨I, hI⟩ := U.2 _ p.point
  refine ⟨_, PrimeSpectrum.isClosed_zeroLocus I, fun {P} f ↦ ?_, fun W hW n q x hx ↦
    ModuleCat.subsingleton_of_isZero (isZero_sections hW ?_)⟩
  · rw [← mapPoint_mem_iff f, hI]
    refine (Ideal.map_eq_bot_iff_le_ker (P.value.comp f.algHom)).symm.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact h ▸ bot_ne_top
    · exact (Ideal.eq_bot_or_top _).resolve_right h
  · refine ((U.1 _).smul_mem_iff' x.translation).1 ?_
    rw [x.translation_smul]
    refine (hI _ _).2 ?_
    by_contra h
    obtain ⟨M, hM, h⟩ := Ideal.exists_le_maximal _ h
    exact hx ⟨M, hM.isPrime⟩ (Ideal.map_le_iff_le_comap.1 h)

variable {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) (Z : Set (SemiInvariant S))

/-- The locally constant functions on the zeros of `Z` are constant over these zeros. -/
theorem isConstantOver_locallyConstantSheaf [∀ i, Finite (M.obj i)] (p : LisseEtale S F) (i : ℕ) :
    IsConstantOver ((p.toChart 0).locus Z) (levelSheaf (locallyConstantSheaf F M θ Z) i) :=
      fun P f _ hf ↦ by
  let K := levelSheaf (locallyConstantSheaf F M θ Z) i
  let c (P' : GeometricPoint S F) : M.obj (op i) ⟶ P'.toPoint.sheafFiber.obj K :=
    (constantGerms θ Z P').app (op i)
  have key {P' : GeometricPoint S F} (g : P'.scheme ⟶ p)
      (hg : Weil.spectrumMap g P'.prime ∈ (p.toChart 0).locus Z) : IsIso (c P') := by
    have := isIso_constantGerms (θ := θ) ((spectrumMap_mem_locus g).1 hg)
    exact inferInstanceAs (IsIso ((constantGerms θ Z P').app (op i)))
  have := key f hf
  let σ : M.obj (op i) ⟶ (sectionsAt P.scheme).obj K := ModuleCat.ofHom (LocallyConstant.constₗ R)
  refine ⟨.of_surjective _ ((ConcreteCategory.isIso_iff_bijective (c P)).1 this).2, P, 𝟙 P,
    inv (c P) ≫ σ, (Category.assoc ..).trans (IsIso.inv_hom_id (c P)), fun P' g hg ↦ ?_⟩
  have := key (g ≫ 𝟙 _ ≫ f) hg
  have h : σ ≫ (valueTrans g).app K = c P' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    have h₁ : K.obj.map g.op (σ v) =
        (.const _ v : LocallyConstant ((P'.scheme.toChart i).locus Z) (M.obj (op i))) :=
      LocallyConstant.ext fun T ↦ (congr($(valueMap_chartMap (θ := θ) g (le_refl i)) _)).trans
        congr($(M.map_id _) _)
    exact congrArg (germ K (𝟙 P')) h₁
  rw [Category.assoc, h]
  infer_instance

variable [IsNoetherianRing R] {U : OpenPart S}

/-- The restriction of a sheaf to the complement of an open part is constant over the subsets of
this complement over which the sheaf is constant. -/
theorem isConstantOver_cokernel {p : LisseEtale S F} {D : Set (PrimeSpectrum p.ring)}
    (hD : ∀ {P : GeometricPoint S F} (f : P.scheme ⟶ p),
      spectrumMap f P.prime ∈ D → P.point ∉ U.1 F)
    {Y : Charts.WeilSheaf S F R} {i : ℕ} (hY : IsConstantOver D (levelSheaf Y i)) :
    IsConstantOver D (levelSheaf ((cokernel (Charts.extensionByZeroAdjunction F R U).counit).obj Y)
      i) := by
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F U R)
  let V := (toSystem S F R).obj Y
  have h : IsConstantOver D ((member (op i)).obj ((cokernel adj.counit).obj V)) :=
    IsConstantOver.of_isIso (K := (member (op i)).obj V) hY
      ((member (op i)).map ((cokernel.π adj.counit).app V)) fun P f hf ↦
        isIso_memberStalk_cokernel_π (hD f hf) V (op i)
  exact ObjectProperty.prop_of_iso (IsConstantOver _) ((member (op i)).mapIso
    ((cokernelCounitSquare (restrictionIso F R U) (Charts.extensionByZeroAdjunction F R U)
      adj).symm.app Y)) h

end WebsterWilliamson
