import Canon.NumberTheory.ArithmeticDuality.ArtinVerdier.Image
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Topology.Sheaves.SheafCondition.Sites

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace Pretriangulated

namespace CochainComplex

variable {K L : CochainComplex AddCommGrpCat.{w} ℤ} (φ : K ⟶ L)

/-- `H^r(C(φ)[-1]) → H^r(K) → H^r(L)` is exact, from the distinguished triangle
`C(φ)[-1] → K → L → C(φ)` in the homotopy category. -/
theorem mappingCocone_range_homologyMap_fst (r : ℤ) :
    (HomologicalComplex.homologyMap (mappingCocone.fst φ) r).hom.range =
      (HomologicalComplex.homologyMap φ r).hom.ker := by
  let Q := HomotopyCategory.quotient AddCommGrpCat.{w} (ComplexShape.up ℤ)
  have hT : Q.mapTriangle.obj (mappingCocone.triangle φ) ∈ distTriang _ := by
    rw [Pretriangulated.rotate_distinguished_triangle]
    exact Pretriangulated.isomorphic_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished φ) _
      ((Q.mapTriangleRotateIso).app _ ≪≫ Q.mapTriangle.mapIso (mappingCocone.rotateTriangleIso φ))
  have hzero : HomologicalComplex.homologyMap (mappingCocone.fst φ) r ≫
      HomologicalComplex.homologyMap φ r = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, (HomotopyCategory.homotopyOfEq
      (mappingCocone.fst φ ≫ φ) 0 (by
        rw [Functor.map_comp, Functor.map_zero]
        exact comp_distTriang_mor_zero₁₂ _ hT)).homologyMap_eq,
      HomologicalComplex.homologyMap_zero]
  let e := HomotopyCategory.homologyFunctorFactors AddCommGrpCat.{w} (ComplexShape.up ℤ) r
  have hE := (HomotopyCategory.homologyFunctor AddCommGrpCat.{w} (ComplexShape.up ℤ)
    r).map_distinguished_exact _ hT
  have hE' : (ShortComplex.mk _ _ hzero).Exact :=
    (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (e.app (mappingCocone φ)) (e.app K)
      (e.app L) (e.hom.naturality (mappingCocone.fst φ)).symm (e.hom.naturality φ).symm)).1 hE
  exact ShortComplex.ab_exact_iff_range_eq_ker.1 hE'

/-- If the target of `φ` vanishes, `H^r(C(φ)[-1]) → H^r(K)` is an isomorphism. -/
theorem mappingCocone_isIso_homologyMap_fst (hL : ∀ n, IsZero (L.X n)) (r : ℤ) :
    IsIso (HomologicalComplex.homologyMap (mappingCocone.fst φ) r) := by
  have (p : ℤ) : IsIso ((mappingCocone.fst φ).f p) := by
    refine ⟨⟨(mappingCocone.inl φ).v p p (add_zero p), ?_, mappingCocone.inl_v_fst_f φ p⟩⟩
    have h := mappingCocone.id_X φ p (p + -1) rfl
    rwa [(hL _).eq_of_tgt ((mappingCocone.snd φ).v p (p + -1) rfl) 0, zero_comp,
      add_zero] at h
  have := HomologicalComplex.Hom.isIso_of_components (mappingCocone.fst φ)
  exact (HomologicalComplex.homologyFunctor _ _ r).map_isIso (mappingCocone.fst φ)

end CochainComplex

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] {F : Sheaf J AddCommGrpCat.{w}} (R : InjectiveResolution F)

/-- For `U = X` (no places removed, `Γ(Z'', I^•) = 0`): `H^r_c(U, F) → H^r(U, F)` is an
isomorphism.
Catalogue: nt-def-intersection-cohomology-middle-perversity. -/
theorem compactSupportToCohomology_isIso_of_isZero {T Z : C} (i : Z ⟶ T)
    (hZ : ∀ n, IsZero ((sectionsComplex R Z).X n)) (r : ℤ) :
    IsIso (compactSupportToCohomology R i r) :=
  CochainComplex.mappingCocone_isIso_homologyMap_fst _ hZ r

/-- The exact sequence (2.3a): `D^r(U, F) = Ker(H^r(U, F) → H^r(Z'', F))`.
Catalogue: nt-def-intersection-cohomology-middle-perversity. -/
theorem parabolicCohomology_eq_ker {T Z : C} (i : Z ⟶ T) (r : ℤ) :
    parabolicCohomology R i r =
      (HomologicalComplex.homologyMap (restrictionMap R i) r).hom.ker :=
  CochainComplex.mappingCocone_range_homologyMap_fst _ r

/-- The case `U = X` (`Γ(Z'', I^•) = 0`): `D^r(U, F) = H^r(U, F)`.
Catalogue: nt-def-intersection-cohomology-middle-perversity. -/
theorem parabolicCohomology_eq_top_of_isZero {T Z : C} (i : Z ⟶ T)
    (hZ : ∀ n, IsZero ((sectionsComplex R Z).X n)) (r : ℤ) :
    parabolicCohomology R i r = ⊤ := by
  have := compactSupportToCohomology_isIso_of_isZero R i hZ r
  refine eq_top_iff.2 fun x _ => ⟨(inv (compactSupportToCohomology R i r)).hom x, ?_⟩
  show (inv (compactSupportToCohomology R i r) ≫ compactSupportToCohomology R i r).hom x = x
  rw [IsIso.inv_hom_id]
  rfl

/-- Degenerate boundary `Z'' = U` (`i = 𝟙`): `D^r(U, F) = 0`.
Catalogue: nt-def-intersection-cohomology-middle-perversity. -/
theorem parabolicCohomology_id (T : C) (r : ℤ) : parabolicCohomology R (𝟙 T) r = ⊥ := by
  have h1 : restrictionMap R (𝟙 T) = 𝟙 _ := by
    ext n : 1
    simp [restrictionMap]
  rw [parabolicCohomology_eq_ker, h1, HomologicalComplex.homologyMap_id]
  exact eq_bot_iff.2 fun x hx => by simpa using hx

/-- Degenerate boundary `Z'' = U` (`i = 𝟙`): the natural map `H^r_c(U, F) → H^r(U, F)` is zero.
Catalogue: nt-def-intersection-cohomology-middle-perversity. -/
theorem compactSupportToCohomology_id (T : C) (r : ℤ) :
    compactSupportToCohomology R (𝟙 T) r = 0 := by
  ext x
  have hx : (compactSupportToCohomology R (𝟙 T) r).hom x ∈ parabolicCohomology R (𝟙 T) r :=
    ⟨x, rfl⟩
  rw [parabolicCohomology_id] at hx
  simpa using hx

/-- Degenerate boundary `Z'' = U`: the completed `D^r(U, F)` is `0`.
Catalogue: nt-con-the-image-group-d-r-u-f-of-the-localization-map. -/
theorem completedParabolicCohomology_id (T : C) (r : ℤ) :
    completedParabolicCohomology R (𝟙 T) r = ⊥ := by
  unfold completedParabolicCohomology
  rw [parabolicCohomology_id, AddSubgroup.map_bot]
  refine eq_bot_iff.2 (AddSubgroup.topologicalClosure_minimal _ le_rfl ?_)
  rw [AddSubgroup.coe_bot]
  exact isClosed_singleton

/-- The case `U = X` (`Γ(Z'', I^•) = 0`): the completed `D^r(U, F)` is all of `H^r(U, F)^∧` (the
image of `H^r(U, F)` is dense).
Catalogue: nt-con-the-image-group-d-r-u-f-of-the-localization-map. -/
theorem completedParabolicCohomology_eq_top_of_isZero {T Z : C} (i : Z ⟶ T)
    (hZ : ∀ n, IsZero ((sectionsComplex R Z).X n)) (r : ℤ) :
    completedParabolicCohomology R i r = ⊤ := by
  unfold completedParabolicCohomology
  rw [parabolicCohomology_eq_top_of_isZero R i hZ r, ← AddMonoidHom.range_eq_map]
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ closure (Set.range (ProfiniteAddGrp.ProfiniteCompletion.etaFn
      (AddGrpCat.of ((sectionsComplex R T).homology r)))) := by
    rw [(ProfiniteAddGrp.ProfiniteCompletion.denseRange _).closure_range]
    trivial
  exact hx

section Arch

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {ι : Type} [Finite ι] {G : ι → Type} [∀ v, Group (G v)]
  (P : ∀ v, Rep.CompleteResolution ℤ (G v)) (M : ∀ v, Rep ℤ (G v))
  (Y : ι → CochainComplex AddCommGrpCat.{w} ℤ) (q : ∀ v, (P v).tateCochainComplex (M v) ⟶ Y v)
  [∀ v, QuasiIso (q v)]

/-- The exact sequence (2.3a) with the real primes:
`D^r(U, F) = Ker(H^r(U, F) → H^r(Z'', F) ⊕ ⊕_{v : ι} Ĥ^r(K_v, F_v))`.
Catalogue: nt-def-intersection-cohomology-middle-perversity. -/
theorem parabolicCohomologyArch_eq_ker {T Z : C} (i : Z ⟶ T) (w : sectionsComplex R T ⟶ ⨁ Y)
    (r : ℤ) :
    parabolicCohomologyArch R i P M Y q w r =
      (HomologicalComplex.homologyMap (biprod.lift (restrictionMap R i) w) r).hom.ker :=
  CochainComplex.mappingCocone_range_homologyMap_fst _ r

/-- No real prime (`ι` empty): `D^r(U, F)` with the real primes is the single-boundary `D^r`.
Catalogue: nt-def-intersection-cohomology-middle-perversity. -/
theorem parabolicCohomologyArch_eq_parabolicCohomology [IsEmpty ι] {T Z : C} (i : Z ⟶ T)
    (w : sectionsComplex R T ⟶ ⨁ Y) (r : ℤ) :
    parabolicCohomologyArch R i P M Y q w r = parabolicCohomology R i r := by
  have := Fintype.ofFinite ι
  have hw : w = 0 := by
    rw [← Category.comp_id w, ← biproduct.total, Finset.univ_eq_empty, Finset.sum_empty,
      comp_zero]
  rw [parabolicCohomologyArch_eq_ker, parabolicCohomology_eq_ker, hw, biprod.lift_eq, zero_comp,
    add_zero, HomologicalComplex.homologyMap_comp]
  ext x
  simp only [AddMonoidHom.mem_ker, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have h' := congrArg (HomologicalComplex.homologyMap (biprod.fst : sectionsComplex R Z ⊞ ⨁ Y ⟶
    _) r).hom h
  rwa [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp,
    ← HomologicalComplex.homologyMap_comp, biprod.inl_fst, HomologicalComplex.homologyMap_id,
    map_zero] at h'

/-- Degenerate boundary `Z'' = U` (`i = 𝟙`), with the real primes: `D^r(U, F) = 0`.
Catalogue: nt-def-intersection-cohomology-middle-perversity. -/
theorem parabolicCohomologyArch_id (T : C) (w : sectionsComplex R T ⟶ ⨁ Y) (r : ℤ) :
    parabolicCohomologyArch R (𝟙 T) P M Y q w r = ⊥ := by
  have h1 : restrictionMap R (𝟙 T) = 𝟙 _ := by
    ext n : 1
    simp [restrictionMap]
  rw [parabolicCohomologyArch_eq_ker]
  refine eq_bot_iff.2 fun x hx => ?_
  rw [AddMonoidHom.mem_ker] at hx
  have h' := congrArg (HomologicalComplex.homologyMap (biprod.fst : sectionsComplex R T ⊞ ⨁ Y ⟶
    _) r).hom hx
  rwa [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp,
    ← HomologicalComplex.homologyMap_comp, biprod.lift_fst, h1, HomologicalComplex.homologyMap_id,
    map_zero] at h'

/-- Degenerate boundary `Z'' = U` (`i = 𝟙`), with the real primes: the completed `D^r(U, F)` is
`0`.
Catalogue: nt-con-the-image-group-d-r-u-f-of-the-localization-map. -/
theorem completedParabolicCohomologyArch_id (T : C) (w : sectionsComplex R T ⟶ ⨁ Y) (r : ℤ) :
    completedParabolicCohomologyArch R (𝟙 T) P M Y q w r = ⊥ := by
  unfold completedParabolicCohomologyArch
  rw [parabolicCohomologyArch_id, AddSubgroup.map_bot]
  refine eq_bot_iff.2 (AddSubgroup.topologicalClosure_minimal _ le_rfl ?_)
  rw [AddSubgroup.coe_bot]
  exact isClosed_singleton

/-- No real prime (`ι` empty) and nothing removed (`Γ(Z'', I^•) = 0`): the completed
`D^r(U, F)` with the real primes is all of `H^r(U, F)^∧`.
Catalogue: nt-con-the-image-group-d-r-u-f-of-the-localization-map. -/
theorem completedParabolicCohomologyArch_eq_top_of_isZero [IsEmpty ι] {T Z : C} (i : Z ⟶ T)
    (w : sectionsComplex R T ⟶ ⨁ Y) (hZ : ∀ n, IsZero ((sectionsComplex R Z).X n)) (r : ℤ) :
    completedParabolicCohomologyArch R i P M Y q w r = ⊤ := by
  unfold completedParabolicCohomologyArch
  rw [parabolicCohomologyArch_eq_parabolicCohomology,
    parabolicCohomology_eq_top_of_isZero R i hZ r, ← AddMonoidHom.range_eq_map]
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ closure (Set.range (ProfiniteAddGrp.ProfiniteCompletion.etaFn
      (AddGrpCat.of ((sectionsComplex R T).homology r)))) := by
    rw [(ProfiniteAddGrp.ProfiniteCompletion.denseRange _).closure_range]
    trivial
  exact hx

end Arch

end CategoryTheory.Sheaf

namespace TopCat.Sheaf

variable {Y : TopCat.{u}} [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{w}]
  {F : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{w}}
  (R : InjectiveResolution F)

/-- On a compact space every class has compact support, `H^r_par(Y, F) = H^r(Y, F)`.
Catalogue: nt-def-intersection-cohomology-middle-perversity. -/
theorem parabolicCohomology_eq_top_of_compactSpace [CompactSpace Y] (r : ℤ) :
    parabolicCohomology R r = ⊤ := by
  have hZ : ∀ n, IsZero ((CategoryTheory.Sheaf.sectionsComplex R
      (⊤ : Closeds Y).compl).X n) := fun n =>
    (TopCat.Sheaf.isTerminalOfEqEmpty (R.cochainComplex.X n)
      (eq_bot_iff.2 fun x hx => (hx (Set.mem_univ x)).elim)).isZero
  rw [eq_top_iff, ← CategoryTheory.Sheaf.parabolicCohomology_eq_top_of_isZero R
    (homOfLE le_top : (⊤ : Closeds Y).compl ⟶ ⊤) hZ r]
  exact le_iSup₂ (f := fun (K : Closeds Y) (_ : IsCompact (K : Set Y)) =>
    CategoryTheory.Sheaf.parabolicCohomology R (homOfLE le_top : K.compl ⟶ ⊤) r) ⊤
    isCompact_univ

/-- Non-instance: if no class of `H^r(Y, F)` dies on the complement of a compact set, then
`H^r_par(Y, F) = 0` (a parabolic class vanishes off some compact set).
Catalogue: nt-def-intersection-cohomology-middle-perversity. -/
theorem parabolicCohomology_eq_bot_of_injective (r : ℤ)
    (h : ∀ K : Closeds Y, IsCompact (K : Set Y) → Function.Injective
      (HomologicalComplex.homologyMap (CategoryTheory.Sheaf.restrictionMap R
        (homOfLE le_top : K.compl ⟶ ⊤)) r).hom) :
    parabolicCohomology R r = ⊥ := by
  refine eq_bot_iff.2 (iSup₂_le fun K hK => ?_)
  rw [CategoryTheory.Sheaf.parabolicCohomology_eq_ker]
  exact ((AddMonoidHom.ker_eq_bot_iff _).2 (h K hK)).le

end TopCat.Sheaf
