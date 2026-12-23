import Canon.StatementNotions.WebsterWilliamson.LisseEtale
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.SmoothSpace

/-!
# Schemes over a quotient stack with a smooth space

The schemes that are smooth over the quotient stack of a smooth space are smooth.

## Main results

* `WeightDuality.smooth_specMap_structureMap`
-/

open AlgebraicGeometry CategoryTheory Opposite WebsterWilliamson QuotientStack

namespace WeightDuality

variable {k : Type} [Field k] {S : QuotientStack k}

/-- An algebra is formally smooth, if it has a point that is smooth over the quotient stack and
comes from a formally smooth algebra. -/
theorem formallySmooth_of_isSmooth {A B : Type} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [Algebra.FormallySmooth k B] {u : S.Points B} {f : B →ₐ[k] A}
    (h : IsSmooth (mapPoint f u)) : Algebra.FormallySmooth k A := by
  refine Algebra.FormallySmooth.iff_comp_surjective.2 fun T _ _ I hI g ↦ ?_
  obtain ⟨t, ht⟩ := Algebra.FormallySmooth.comp_surjective k B I hI (g.comp f)
  obtain ⟨g', -, hg, -⟩ := h T I hI (mapPoint t u) g 1 (by
    rw [one_smul, ← mapPoint_comp, ← mapPoint_comp, ht])
  exact ⟨g', hg⟩

variable [Fact S.HasSmoothSpace]

/-- Every point of the space comes from a formally smooth algebra near every prime ideal. -/
theorem exists_mapPoint_eq {A : Type} [CommRing A] [Algebra k A] (x : S.Points A)
    (P : PrimeSpectrum A) : ∃ r ∉ P.asIdeal, ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B)
      (_ : Algebra.FormallySmooth k B) (u : S.Points B) (f : B →ₐ[k] Localization.Away r),
        mapPoint f u = mapPoint (IsScalarTower.toAlgHom k A (Localization.Away r)) x := by
  obtain ⟨X, hX, ⟨α⟩⟩ := Fact.out (p := S.HasSmoothSpace)
  let φ : (algSpec (.of k)).obj (op (.of k A)) ⟶ X := α.hom.app (.of k A) x
  let ψ : Spec (.of A) ⟶ X.left := φ.left
  obtain ⟨_, ⟨U, hU, rfl⟩, hP, -⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (ψ P)) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have hψ : IsOpen {Q : PrimeSpectrum A | ψ Q ∈ U} := (ψ ⁻¹ᵁ U).2
  obtain ⟨_, ⟨r, rfl⟩, hr, hr'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := P) hP hψ
  let t : Spec Γ(X.left, U) ⟶ Spec (.of k) := hU.fromSpec ≫ X.hom
  let χ : CommRingCat.of k ⟶ Γ(X.left, U) := Spec.preimage t
  have hχ : Spec.map χ = t := Spec.map_preimage t
  let : Algebra k Γ(X.left, U) := χ.hom.toAlgebra
  have : Algebra.FormallySmooth k Γ(X.left, U) := by
    have : Smooth (Spec.map χ) := hχ ▸ inferInstanceAs (Smooth (hU.fromSpec ≫ X.hom))
    exact ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 this).formallySmooth
  let i : CommRingCat.of A ⟶ .of (Localization.Away r) :=
    CommRingCat.ofHom (algebraMap A (Localization.Away r))
  have hi : Set.range (Spec.map i ≫ ψ) ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨Q, rfl⟩
    exact hr' ((PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).le ⟨Q, rfl⟩)
  let b : Spec (.of (Localization.Away r)) ⟶ Spec Γ(X.left, U) :=
    IsOpenImmersion.lift hU.fromSpec (Spec.map i ≫ ψ) hi
  have hb : b ≫ hU.fromSpec = Spec.map i ≫ ψ := IsOpenImmersion.lift_fac _ _ _
  let T := algSpec (.of k)
  have : T.Full := algSpec.instFull
  let a := IsScalarTower.toAlgHom k A (Localization.Away r)
  let j : T.obj (op (.of k Γ(X.left, U))) ⟶ X := Over.homMk hU.fromSpec hχ.symm
  let b' : T.obj (op (.of k (Localization.Away r))) ⟶ T.obj (op (.of k Γ(X.left, U))) :=
    Over.homMk b ((congrArg (b ≫ ·) hχ).trans ((Category.assoc ..).symm.trans
      ((congrArg (· ≫ X.hom) hb).trans (Over.w (T.map (CommAlgCat.ofHom a).op ≫ φ)))))
  have hj : b' ≫ j = T.map (CommAlgCat.ofHom a).op ≫ φ := Over.OverMorphism.ext hb
  have hα {B C : CommAlgCat k} (f : B ⟶ C) (y : T.obj (op B) ⟶ X) :
      S.space.map f (α.inv.app B y) = α.inv.app C (T.map f.op ≫ y) :=
    congr($(α.inv.naturality f) y).symm
  refine ⟨r, hr, Γ(X.left, U), inferInstance, inferInstance, inferInstance, α.inv.app _ j,
    (T.preimage b').unop.hom, ?_⟩
  have h₁ : T.map (T.preimage b') ≫ j = T.map (CommAlgCat.ofHom a).op ≫ φ := by
    rw [T.map_preimage, hj]
  exact (hα (T.preimage b').unop j).trans ((congrArg (α.inv.app _) h₁).trans
    ((hα (CommAlgCat.ofHom a) φ).symm.trans (congrArg (S.space.map (CommAlgCat.ofHom a))
      congr($(α.hom_inv_id_app (.of k A)) x))))

variable {F : Type} [Field F] [Algebra k F] [Algebra.IsSeparable k F]

/-- A scheme that is smooth over the quotient stack of a smooth space is smooth. -/
theorem smooth_specMap_structureMap (p : LisseEtale S F) :
    Smooth (Spec.map (CommRingCat.ofHom p.structureMap.toRingHom)) := by
  let : Algebra F p.ring := p.structureMap.toRingHom.toAlgebra
  have : IsScalarTower k F p.ring := .of_algebraMap_eq fun c ↦ (p.structureMap.commutes c).symm
  have : Algebra.FormallyEtale k F := .of_isSeparable k F
  have : Algebra.FiniteType F p.ring := p.finiteType
  refine (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.Smooth.ofLocalizationSpanTarget _
    {r | ((algebraMap p.ring (Localization.Away r)).comp (algebraMap F p.ring)).Smooth} ?_
      fun r ↦ r.2)
  by_contra h
  obtain ⟨M, hM, h⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨r, hr, B, _, _, _, u, f, hu⟩ := exists_mapPoint_eq p.point ⟨M, hM.isPrime⟩
  refine hr (h (Ideal.subset_span ?_))
  have : Algebra.FormallySmooth k (Localization.Away r) :=
    formallySmooth_of_isSmooth (u := u) (f := f) (hu ▸ p.isSmooth.mapPoint _
      (RingHom.formallyEtale_algebraMap.2 (.of_isLocalization (.powers r))))
  have : Algebra.FormallySmooth F (Localization.Away r) :=
    Algebra.FormallySmooth.iff_restrictScalars.1 this
  have : Algebra.FiniteType F (Localization.Away r) := .trans (S := p.ring) ‹_› inferInstance
  rw [Set.mem_ofPred, ← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
  exact ⟨inferInstance, .of_finiteType.1 inferInstance⟩

end WeightDuality
