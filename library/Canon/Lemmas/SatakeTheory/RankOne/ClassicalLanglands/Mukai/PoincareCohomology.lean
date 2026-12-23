import Canon.Lemmas.ClassicalLanglands.Mukai.PointSupportLocal
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.PoincareModel
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The cohomology of the Poincaré bundle

Let `(B, P)` be a family of bundles in `Pic⁰` of an abelian variety `A` of dimension `g` whose
pullback is trivial along the constant map to the origin only. Over an algebra `R` of finite type
mapped to `B`, the cohomology of the bundle on `A × Spec R` vanishes if no rational point goes
to the origin; if the map is a monomorphism, the origin has a preimage `m` and the local ring
there is regular of dimension `g`, it is concentrated in degree `g` and there equal to `R / m`.
This is the vanishing theorem of Mumford and Mukai for the Poincaré bundle.

## Main results

* `AlgebraicGeometry.exactAt_cechModuleComplex_of_forall_ne_one`: away from the origin.
* `AlgebraicGeometry.exactAt_and_homology_cechModuleComplex_poincare`: at the origin.
* `AlgebraicGeometry.ringKrullDim_le_of_trivial_point`: the bound on the dimension.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace Opposite
  Limits

noncomputable section

namespace SatakeTheory.RankOne.HomologicalComplex

variable {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{u} R) ℤ}

/-- In the last non-zero degree the cohomology is the quotient by the coboundaries. -/
theorem nonempty_homology_iso_quotient {i j l : ℤ} (hij : i + 1 = j) (hjl : j + 1 = l)
    [Subsingleton (K.X l)] :
    Nonempty (K.homology j ≅ ModuleCat.of R (K.X j ⧸ LinearMap.range (K.d i j).hom)) := by
  let S := K.sc' i j l
  have htop : LinearMap.ker S.g.hom = ⊤ := eq_top_iff.2 fun x _ ↦
    LinearMap.mem_ker.2 (Subsingleton.elim (α := K.X l) _ _)
  let e : LinearMap.ker S.g.hom ≃ₗ[R] K.X j := LinearEquiv.ofTop _ htop
  have hmap : (LinearMap.range S.moduleCatToCycles).map e.toLinearMap =
      LinearMap.range (K.d i j).hom := by
    rw [← LinearMap.range_comp]
    rfl
  exact ⟨(ShortComplex.homologyMapIso (K.isoSc' i j l (by simp; omega) (by simp; omega))) ≪≫
    S.moduleCatHomologyIso ≪≫
      (Submodule.Quotient.equiv _ _ e hmap).toModuleIso⟩

end SatakeTheory.RankOne.HomologicalComplex

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] {B : Over (Spec (CommRingCat.of k))} [GrpObj B]
  {P : RigidifiedLineBundle η[A] B} (hpic : HasPicZeroFibres P.bundle.1)
  (htriv : ∀ (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ B),
    Nonempty ((P.pullback f).bundle.1 ≅ SheafOfModules.unit (A ⊗ T).left.ringCatSheaf) → f = 1)
  {R : CommRingCat.{u}} {φ : CommRingCat.of k ⟶ R} (hφ : φ.hom.FiniteType)
  (b : Over.mk (Spec.map φ) ⟶ B) {g : ℕ} (hg : topologicalKrullDim A.left = g)
  {κ : Type} [LinearOrder κ] [Fintype κ] {U : κ → (A ⊗ Over.mk (Spec.map φ)).left.Opens}
  (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))

omit [IsAlgClosed k] in
include hpic htriv in
/-- The bundle of a point that does not go to the origin has no cohomology. -/
lemma forall_openCohomology_pointBundle_eq_zero_of_ne_one {y : 𝟙_ _ ⟶ B} (hy : y ≠ 1) (i : ℕ)
    (α : openCohomology (⊤ : A.left.Opens) (pointBundle P y) i) : α = 0 :=
  have := IsAbelianVariety.isIntegral A
  forall_openCohomology_pointBundle_eq_zero hpic
    (fun h ↦ hy (htriv _ y ((nonempty_pointBundle_iso_unit_iff y).1 h))) i α

include hpic htriv hφ hU haff in
/-- A model of the Čech complex is exact modulo every maximal ideal whose point does not go to
the origin. -/
lemma mem_range_sup_smul_of_forall_point_ne_one {K : CochainComplex (ModuleCat.{u} R) ℤ}
    (q : K ⟶ cechModuleComplex (snd A (Over.mk (Spec.map φ))).left U (P.pullback b).bundle.1)
    [QuasiIso q] [K.IsStrictlyLE g] [K.IsStrictlyGE 0] (hK : ∀ i, Module.Flat R (K.X i))
    (m : Ideal R) [m.IsMaximal]
    (hm : ∀ (ψ : R ⟶ CommRingCat.of k) (hψ : φ ≫ ψ = 𝟙 _), RingHom.ker ψ.hom = m →
      retractionPoint ψ hψ ≫ b ≠ 1)
    {i j l : ℤ} (hij : i + 1 = j) (hjl : j + 1 = l) (z : K.X j)
    (hz : K.d j l z ∈ m • (⊤ : Submodule R (K.X l))) :
    z ∈ LinearMap.range (K.d i j).hom ⊔ m • (⊤ : Submodule R (K.X j)) := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_retraction_of_isMaximal hφ m
  exact mem_range_sup_smul_of_forall_openCohomology_eq_zero P b hU haff q g hK hψ
    (forall_openCohomology_pointBundle_eq_zero_of_ne_one hpic htriv (hm ψ hψ rfl)) hij hjl z hz

omit [IsAlgClosed k] in
/-- Under a monomorphism only one maximal ideal has its point over the origin. -/
lemma retractionPoint_comp_ne_one [Mono b] {ψ : R ⟶ CommRingCat.of k} {hψ : φ ≫ ψ = 𝟙 _}
    (hb : retractionPoint ψ hψ ≫ b = 1) (m : Ideal R) (hne : m ≠ RingHom.ker ψ.hom)
    (ψ' : R ⟶ CommRingCat.of k) (hψ' : φ ≫ ψ' = 𝟙 _) (hm : RingHom.ker ψ'.hom = m) :
    retractionPoint ψ' hψ' ≫ b ≠ 1 := fun h ↦ hne (by
  rw [← hm, Spec.map_injective (congrArg Over.Hom.left ((cancel_mono b).1 (h.trans hb.symm)))])

include hpic htriv hφ hg hU haff in
/-- If no rational point goes to the origin, the family has no cohomology. -/
theorem exactAt_cechModuleComplex_of_forall_ne_one
    (hne : ∀ y : 𝟙_ _ ⟶ Over.mk (Spec.map φ), y ≫ b ≠ 1) (i : ℤ) :
    (cechModuleComplex (snd A (Over.mk (Spec.map φ))).left U
      (P.pullback b).bundle.1).ExactAt i := by
  obtain ⟨K, q, _, hKg, hK, _⟩ := exists_perfect_model_of_abelianVariety P b hφ hg hU haff
  have hflat (i : ℤ) : Module.Flat R (K.X i) := by have := (hK i).2; infer_instance
  have := fun i ↦ (hK i).1
  have := fun i ↦ (hK i).2
  rw [← exactAt_iff_of_quasiIsoAt q i,
    K.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro z hz
  refine CochainFamily.exact_of_exact_mod (fun i j ↦ (K.d i j).hom)
    (fun i j l _ _ x ↦ ConcreteCategory.congr_hom (K.d_comp_d i j l) x) (g := g)
    (fun i hi ↦ ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyLE g i hi))
    (fun m hm _ _ _ hij hjl z hz ↦ mem_range_sup_smul_of_forall_point_ne_one hpic htriv (g := g)
      hφ b hU haff q hflat m (fun _ _ _ ↦ hne _) hij hjl z hz)
    (sub_add_cancel i 1) rfl hz

include hpic htriv hφ hg hU haff in
/-- **The cohomology of the Poincaré bundle**: near the origin it is the skyscraper at the origin
in degree `g`. -/
theorem exactAt_and_homology_cechModuleComplex_poincare [Mono b]
    (h₁ : Nonempty (pointBundle P (1 : 𝟙_ _ ⟶ B) ≅ SheafOfModules.unit A.left.ringCatSheaf))
    {ψ : R ⟶ CommRingCat.of k} (hψ : φ ≫ ψ = 𝟙 _) (hb : retractionPoint ψ hψ ≫ b = 1)
    [(RingHom.ker ψ.hom).IsMaximal]
    [IsRegularLocalRing (Localization.AtPrime (RingHom.ker ψ.hom))]
    (hdim : ringKrullDim (Localization.AtPrime (RingHom.ker ψ.hom)) = g) :
    (∀ i : ℤ, i ≠ g → (cechModuleComplex (snd A (Over.mk (Spec.map φ))).left U
      (P.pullback b).bundle.1).ExactAt i) ∧
    Nonempty ((cechModuleComplex (snd A (Over.mk (Spec.map φ))).left U
      (P.pullback b).bundle.1).homology g ≅ ModuleCat.of R (R ⧸ RingHom.ker ψ.hom)) := by
  let : Algebra k R := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hφ
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨K, q, _, _, hK, _⟩ := exists_perfect_model_of_abelianVariety P b hφ hg hU haff
  have hflat (i : ℤ) : Module.Flat R (K.X i) := by have := (hK i).2; infer_instance
  have := fun i ↦ (hK i).1
  have := fun i ↦ (hK i).2
  obtain ⟨x₀, hx₀, hdx₀, hline⟩ :=
    exists_generator_of_trivial_point P b hU haff q g hflat hψ (hb ▸ h₁)
  have hpos : ∀ i, (g : ℤ) < i → Subsingleton (K.X i) := fun i hi ↦
    ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyLE g i hi)
  obtain ⟨hlow, htop⟩ := CochainFamily.exact_and_top_of_isolatedPoint (fun i j ↦ (K.d i j).hom)
    (fun i j l _ _ x ↦ ConcreteCategory.congr_hom (K.d_comp_d i j l) x) (g := g)
    (fun i hi ↦ ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyGE 0 i hi)) hpos
    (RingHom.ker ψ.hom) (fun m hm hne _ _ _ hij hjl z hz ↦
      mem_range_sup_smul_of_forall_point_ne_one hpic htriv (g := g) hφ b hU haff q hflat
        m
        (retractionPoint_comp_ne_one b hb m hne) hij hjl z hz)
    hx₀ hdx₀ hline
    (fun J x hx hdx r hr ↦ exists_notMem_mul_mem_of_cocycle_mod P b hU haff q g hflat hψ hb htriv
      h₁ J hx hdx hr) hdim
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [← exactAt_iff_of_quasiIsoAt q i,
      K.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro z hz
    rcases lt_or_gt_of_ne hi with h | h
    · exact hlow (i - 1) i (i + 1) (sub_add_cancel i 1) rfl h z hz
    · have := hpos i h
      exact ⟨0, Subsingleton.elim (α := K.X i) _ _⟩
  · have := hpos ((g : ℤ) + 1) (lt_add_one _)
    obtain ⟨e⟩ := HomologicalComplex.nonempty_homology_iso_quotient (K := K)
      (sub_add_cancel (g : ℤ) 1) rfl
    obtain ⟨e'⟩ := htop _ _ (sub_add_cancel (g : ℤ) 1) rfl
    exact ⟨(asIso (HomologicalComplex.homologyMap q g)).symm ≪≫ e ≪≫ e'.toModuleIso⟩

include hpic htriv hφ hg in
/-- The dimension of the base at a point over the origin is at most the dimension of `A`. -/
theorem ringKrullDim_le_of_trivial_point [Mono b]
    (h₁ : Nonempty (pointBundle P (1 : 𝟙_ _ ⟶ B) ≅ SheafOfModules.unit A.left.ringCatSheaf))
    {ψ : R ⟶ CommRingCat.of k} (hψ : φ ≫ ψ = 𝟙 _) (hb : retractionPoint ψ hψ ≫ b = 1)
    [(RingHom.ker ψ.hom).IsMaximal]
    [IsRegularLocalRing (Localization.AtPrime (RingHom.ker ψ.hom))] :
    ringKrullDim (Localization.AtPrime (RingHom.ker ψ.hom)) ≤ g := by
  let : Algebra k R := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hφ
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  let f : (A ⊗ Over.mk (Spec.map φ)).left ⟶ Spec R := (snd A (Over.mk (Spec.map φ))).left
  have : IsProper f := inferInstanceAs (IsProper (pullback.snd A.hom (Spec.map φ)))
  have := isSeparated_of_spec f
  have : CompactSpace (A ⊗ Over.mk (Spec.map φ)).left :=
    QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨n, U, haff, hU⟩ := (A ⊗ Over.mk (Spec.map φ)).left.exists_finite_affine_cover
  obtain ⟨K, q, _, _, hK, _⟩ := exists_perfect_model_of_abelianVariety P b hφ hg hU haff
  have hflat (i : ℤ) : Module.Flat R (K.X i) := by have := (hK i).2; infer_instance
  have := fun i ↦ (hK i).1
  have := fun i ↦ (hK i).2
  obtain ⟨x₀, hx₀, hdx₀, -⟩ :=
    exists_generator_of_trivial_point P b hU haff q g hflat hψ (hb ▸ h₁)
  exact CochainFamily.ringKrullDim_le_of_isolatedPoint (fun i j ↦ (K.d i j).hom)
    (fun i j l _ _ x ↦ ConcreteCategory.congr_hom (K.d_comp_d i j l) x)
    (fun i hi ↦ ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyGE 0 i hi))
    (fun i hi ↦ ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyLE g i hi))
    (RingHom.ker ψ.hom) (fun m hm hne _ _ _ hij hjl z hz ↦
      mem_range_sup_smul_of_forall_point_ne_one hpic htriv (g := g) hφ b hU haff q hflat
        m
        (retractionPoint_comp_ne_one b hb m hne) hij hjl z hz)
    hx₀ hdx₀

end SatakeTheory.RankOne.AlgebraicGeometry
