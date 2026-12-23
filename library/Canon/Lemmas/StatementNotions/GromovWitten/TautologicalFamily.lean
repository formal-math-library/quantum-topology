import Canon.Lemmas.GopakumarVafa.TautologicalCohomology
import Canon.Lemmas.StatementNotions.GromovWitten.CurveFamily
import Canon.Lemmas.StatementNotions.GromovWitten.TautologicalBaseChange

/-!
# The tautological line on a family of maps to the line

For a flat proper family of connected reduced curves with maps of degree `d > 0` to the line, over
an algebra of finite type, the pull back of `O(-1)` has no section and its first cohomology is
locally free of rank `g + d - 1`.

## Main results

* `GromovWitten.cohomology_pullbackTautologicalLine_family`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open Scheme.Modules (cohomologyModule)

namespace GromovWitten

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- A maximal ideal of an algebra of finite type over an algebraically closed field is the kernel
of a point, and the quotient map is the point followed by an isomorphism. -/
theorem exists_algHom_of_isMaximal (m : Ideal A) [m.IsMaximal] : ∃ (σ : A →ₐ[k] k)
    (e : k ≃+* A ⧸ m), ∀ a, e (σ a) = Ideal.Quotient.mk m a := by
  let := Ideal.Quotient.field m
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let e : k ≃ₐ[k] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral)
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), e.toRingEquiv,
    fun a ↦ e.apply_symm_apply _⟩

variable {C : Scheme.{0}} (π : C ⟶ Spec (CommRingCat.of A)) (φ : C ⟶ (projectiveLine k).left)

/-- The fibre of a family over a point of the base. -/
abbrev familyFibre (σ : A →ₐ[k] k) : Scheme.{0} :=
  pullback π (Spec.map (CommRingCat.ofHom (σ : A →+* k)))

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- The map of a fibre to the line is over the point. -/
theorem fibre_map_comp_hom
    (hφ : φ ≫ (projectiveLine k).hom = π ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (σ : A →ₐ[k] k) :
    (pullback.fst π (Spec.map (CommRingCat.ofHom (σ : A →+* k))) ≫ φ) ≫ (projectiveLine k).hom =
      pullback.snd π (Spec.map (CommRingCat.ofHom (σ : A →+* k))) := by
  rw [Category.assoc, hφ, pullback.condition_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show (σ : A →+* k).comp (algebraMap k A) = RingHom.id k from σ.comp_algebraMap]
  exact (congrArg _ (Spec.map_id _)).trans (Category.comp_id _)

/-- The fibres of a family of maps to the line carry no section of the tautological line. -/
theorem hasCurveFibresWithoutSections [IsProper π]
    (hφ : φ ≫ (projectiveLine k).hom = π ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))
    {η : (projectiveLine k).left} (hη : IsGenericPoint η Set.univ)
    (hred : ∀ σ : A →ₐ[k] k, IsReduced (familyFibre π σ))
    (hconn : ∀ σ : A →ₐ[k] k, ConnectedSpace (familyFibre π σ))
    (hdim : ∀ σ : A →ₐ[k] k, topologicalKrullDim (familyFibre π σ) ≤ 1)
    (hpos : ∀ σ : A →ₐ[k] k, 0 < (pullback.fst π
      (Spec.map (CommRingCat.ofHom (σ : A →+* k))) ≫ φ).finrank η) :
    Scheme.Modules.HasCurveFibresWithoutSections π (pullbackTautologicalLine φ) := fun m hm ↦ by
  obtain ⟨σ, e, he⟩ := exists_algHom_of_isMaximal (k := k) m
  have := hred σ
  have := hconn σ
  let g := pullback.fst π (Spec.map (CommRingCat.ofHom (σ : A →+* k)))
  have : IsProper ((g ≫ φ) ≫ (projectiveLine k).hom) := by
    rw [fibre_map_comp_hom π φ hφ σ]
    infer_instance
  let ε : Spec (CommRingCat.of k) ≅ Spec (CommRingCat.of (A ⧸ m)) :=
    Scheme.Spec.mapIso (e.symm.toCommRingCatIso).op
  refine ⟨familyFibre π σ, g, pullback.snd _ _ ≫ ε.hom, ?_, hdim σ, fun s ↦ ?_⟩
  · refine (IsPullback.of_hasPullback π (Spec.map (CommRingCat.ofHom (σ : A →+* k)))).of_iso
      (Iso.refl _) (Iso.refl _) ε (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [g]
    · simp
    · simp
    · rw [Iso.refl_hom, Category.comp_id]
      refine (congrArg Spec.map ?_).trans (Spec.map_comp _ _)
      ext a
      exact (e.symm_apply_eq.2 (he a).symm).symm
  · obtain ⟨i⟩ := nonempty_pullback_tautologicalLine_iso g φ
    have h := eq_zero_of_section_pullbackTautologicalLine (g ≫ φ) (hdim σ) hη (hpos σ)
      (i.hom.app ⊤ s)
    have : IsIso (i.hom.app ⊤) := Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤
    exact (ConcreteCategory.bijective_of_isIso (i.hom.app ⊤)).1 (h.trans (map_zero _).symm)

omit [IsAlgClosed k] in
/-- The first cohomology of isomorphic modules has the same dimension, over either name of the
structure morphism. -/
theorem finrank_cohomology_congr {X : Scheme.{0}} {f f' : X ⟶ Spec (CommRingCat.of k)}
    (hf : f = f') {M N : X.Modules} (e : M ≅ N) [HasDerivedCategory.{1} X.Modules]
    [HasDerivedCategory.{1} (ModuleCat.{0} k)] :
    Module.finrank k (cohomologyModule f M 1) = Module.finrank k (cohomologyModule f' N 1) := by
  subst hf
  exact ((Scheme.Modules.cohomologyFunctor f 1).mapIso e).toLinearEquiv.finrank_eq

/-- **The obstruction sheaf of a family of covers of the zero section**: for a flat proper family
of connected reduced curves of genus `g` with maps of degree `d > 0` to the line, the pull back of
`O(-1)` has no section and its first cohomology is locally free of rank `g + d - 1`. -/
theorem cohomology_pullbackTautologicalLine_family [IsProper π] [Flat π]
    (hφ : φ ≫ (projectiveLine k).hom = π ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))
    {η : (projectiveLine k).left} (hη : IsGenericPoint η Set.univ) {g d : ℕ} (hpos : 0 < d)
    (hred : ∀ σ : A →ₐ[k] k, IsReduced (familyFibre π σ))
    (hconn : ∀ σ : A →ₐ[k] k, ConnectedSpace (familyFibre π σ))
    (hdim : ∀ σ : A →ₐ[k] k, topologicalKrullDim (familyFibre π σ) ≤ 1)
    (hd : ∀ σ : A →ₐ[k] k, (pullback.fst π
      (Spec.map (CommRingCat.ofHom (σ : A →+* k))) ≫ φ).finrank η = d)
    [HasDerivedCategory.{1} (ModuleCat.{0} k)]
    (hg : ∀ σ : A →ₐ[k] k, ∃ _ : HasDerivedCategory.{1} (familyFibre π σ).Modules,
      Module.finrank k (cohomologyModule (pullback.snd π (Spec.map (CommRingCat.ofHom
        (σ : A →+* k)))) (SheafOfModules.unit (familyFibre π σ).ringCatSheaf) 1) = g)
    [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} A)] :
    (∀ z : Γ(pullbackTautologicalLine φ, ⊤), z = 0) ∧
      Module.Finite A (cohomologyModule π (pullbackTautologicalLine φ) 1) ∧
      Module.Projective A (cohomologyModule π (pullbackTautologicalLine φ) 1) ∧
      ∀ p : PrimeSpectrum A,
        Module.rankAtStalk (cohomologyModule π (pullbackTautologicalLine φ) 1) p = g + d - 1 := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (CommRingCat.of A) := this
  have hM := isInvertible_pullbackTautologicalLine φ
  have h := hasCurveFibresWithoutSections π φ hφ hη hred hconn hdim fun σ ↦ hpos.trans_eq (hd σ).symm
  obtain ⟨hfin, hproj⟩ := h.finite_projective hM
  refine ⟨h.eq_zero hM, hfin, hproj, fun p ↦ ?_⟩
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  obtain ⟨σ, e, he⟩ := exists_algHom_of_isMaximal (k := k) m
  have := hred σ
  have := hconn σ
  obtain ⟨_, hgσ⟩ := hg σ
  let q := pullback.fst π (Spec.map (CommRingCat.ofHom (σ : A →+* k)))
  have hq := fibre_map_comp_hom π φ hφ σ
  have : IsProper ((q ≫ φ) ≫ (projectiveLine k).hom) := by
    rw [hq]
    infer_instance
  obtain ⟨i⟩ := nonempty_pullback_tautologicalLine_iso q φ
  have hker : PrimeSpectrum.comap (σ : A →+* k) ⊥ = ⟨m, hm.isPrime⟩ := by
    ext a
    exact (e.map_eq_zero_iff (x := σ a)).symm.trans
      ((Iff.of_eq (congrArg (· = 0) (he a))).trans Ideal.Quotient.eq_zero_iff_mem)
  refine (Module.rankAtStalk_eq_of_le_of_finite_of_flat _ (q := ⟨m, hm.isPrime⟩) hpm).trans ?_
  rw [← hker]
  refine (h.rankAtStalk_eq hM (σ : A →+* k) (IsPullback.of_hasPullback _ _)).trans ?_
  refine (finrank_cohomology_congr hq.symm i).trans ?_
  exact (cohomology_pullbackTautologicalLine (q ≫ φ) (hdim σ) hη (hd σ) hpos
    ((finrank_cohomology_congr hq (Iso.refl _)).trans hgσ)).2.2

end GromovWitten

end
