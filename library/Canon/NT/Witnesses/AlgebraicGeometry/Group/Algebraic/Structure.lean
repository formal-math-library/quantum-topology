import Canon.AlgebraicGeometry.Group.Algebraic.Structure
import Canon.AlgebraicGeometry.Group.Algebraic.Structure.Sanity
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.RingTheory.FiniteType

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite AlgebraicGeometry
open scoped MonObj

namespace NT.Witnesses.AlgebraicGeometry.Group.Algebraic.Structure

/-- The base ring `ℚ`. -/
abbrev ratRing : CommRingCat.{0} := .of ℚ

/-- The Hopf algebra `ℚ[ℤ] = ℚ[t, t⁻¹]` of `𝔾_m`. -/
abbrev gmHopf : CommHopfAlgCat ℚ := .of ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))

/-- The Hopf algebra `ℚ[ℤ/2] = ℚ[t]/(t² - 1)` of `μ₂`. -/
abbrev muTwoHopf : CommHopfAlgCat ℚ := .of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))

/-- The multiplicative group `𝔾_m = Spec ℚ[t, t⁻¹]` over `Spec ℚ`. -/
abbrev gm : Grp (Over (Spec ratRing)) := (hopfSpec ratRing).obj (op gmHopf)

/-- The group `μ₂ = Spec ℚ[t]/(t² - 1)` of square roots of unity over `Spec ℚ`. -/
abbrev muTwo : Grp (Over (Spec ratRing)) := (hopfSpec ratRing).obj (op muTwoHopf)

/-- Reduction `ℤ → ℤ/2`, multiplicatively. -/
def reduceModTwo : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))

/-- The surjection `ℚ[ℤ] → ℚ[ℤ/2]`, `t ↦ t`, as an algebra map. -/
def restrictAlg : MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ]
    MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
  MonoidAlgebra.mapDomainBialgHom ℚ reduceModTwo

/-- The restriction `ℚ[ℤ] → ℚ[ℤ/2]` is surjective. -/
theorem restrictAlg_surjective : Function.Surjective restrictAlg.toRingHom := by
  have hr : Function.Surjective reduceModTwo := fun z => by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
    exact ⟨Multiplicative.ofAdd n, hn⟩
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨x', rfl⟩ := hb
    exact ⟨x + x', map_add _ _ _⟩
  | single n r =>
    obtain ⟨m, rfl⟩ := hr n
    exact ⟨MonoidAlgebra.single m r, by simp [restrictAlg]⟩

/-- The inclusion `μ₂ ⟶ 𝔾_m`: `Spec` of the Hopf algebra map `ℚ[ℤ] → ℚ[ℤ/2]`. -/
def muTwoIncl : muTwo ⟶ gm :=
  (hopfSpec ratRing).map (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℚ reduceModTwo)).op

instance : IsClosedImmersion muTwoIncl.hom.hom.left := by
  unfold muTwoIncl
  exact IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom restrictAlg.toRingHom)
    restrictAlg_surjective

instance : ConnectedSpace gm.X.left :=
  inferInstanceAs (ConnectedSpace (Spec (.of (MonoidAlgebra ℚ (Multiplicative ℤ)))))

instance : IsCommMonObj gm.X :=
  inferInstanceAs
    (IsCommMonObj ((Spec (.of (MonoidAlgebra ℚ (Multiplicative ℤ)))).asOver (Spec ratRing)))

/-- The unit section of a group scheme with separated structure map is a closed immersion. -/
theorem isClosedImmersion_unit (G : Over (Spec ratRing)) [GrpObj G] [IsSeparated G.hom] :
    IsClosedImmersion η[G].left := by
  have : IsClosedImmersion (η[G].left ≫ G.hom) := by
    rw [Over.w]
    show IsClosedImmersion (𝟙 _)
    infer_instance
  exact IsClosedImmersion.of_comp _ G.hom

instance : IsSeparated gm.X.hom := by
  show IsSeparated (Spec.map _)
  infer_instance

instance : IsSeparated muTwo.X.hom := by
  show IsSeparated (Spec.map _)
  infer_instance

instance : IsClosedImmersion η[gm.X].left := isClosedImmersion_unit gm.X

instance : IsClosedImmersion η[muTwo.X].left := isClosedImmersion_unit muTwo.X

/-- The group `ℤ/2`, multiplicatively. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- `μ₂ ⟶ Spec ℚ` is flat. -/
theorem flat_muTwo : Flat muTwo.X.hom := by
  show Flat (Spec.map (CommRingCat.ofHom (algebraMap ℚ (MonoidAlgebra ℚ C2))))
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  refine RingHom.flat_algebraMap_iff.mpr ?_
  infer_instance

/-- `μ₂ ⟶ Spec ℚ` is locally of finite presentation. -/
theorem lofp_muTwo : LocallyOfFinitePresentation muTwo.X.hom := by
  show LocallyOfFinitePresentation
    (Spec.map (CommRingCat.ofHom (algebraMap ℚ (MonoidAlgebra ℚ C2))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  refine RingHom.finitePresentation_algebraMap.mpr ?_
  refine Algebra.FinitePresentation.of_finiteType.mp ?_
  infer_instance

/-- The counit `ℚ[ℤ/2] → ℚ`. -/
abbrev counitMuTwo : MonoidAlgebra ℚ C2 →ₐ[ℚ] ℚ := Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ C2)

/-- The counit sends `r·g` to `r`. -/
theorem counitMuTwo_single (g : C2) (r : ℚ) : counitMuTwo (MonoidAlgebra.single g r) = r := by
  simp [counitMuTwo, Bialgebra.counitAlgHom, MonoidAlgebra.counit_single]

/-- The generator `t` of `ℚ[ℤ/2]`. -/
abbrev genT : MonoidAlgebra ℚ C2 := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- `t² = 1`. -/
theorem genT_mul_genT : genT * genT = 1 := by
  rw [MonoidAlgebra.single_mul_single, mul_one,
    show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by decide]
  exact MonoidAlgebra.one_def.symm

/-- `ℤ/2 = {1, t}`. -/
theorem c2_cases : ∀ g : C2, g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide

/-- The idempotent `e = (1 - t)/2` cutting out the identity point of `μ₂`. -/
abbrev idemE : MonoidAlgebra ℚ C2 := algebraMap ℚ _ (1 / 2) * (1 - genT)

/-- `(1/2)·2 = 1` in `ℚ[ℤ/2]`. -/
theorem half_mul_two : algebraMap ℚ (MonoidAlgebra ℚ C2) (1 / 2) * 2 = 1 := by
  rw [← map_ofNat (algebraMap ℚ (MonoidAlgebra ℚ C2)) 2, ← map_mul,
    show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one]

/-- `e = (1 - t)/2` is idempotent. -/
theorem isIdempotentElem_idemE : IsIdempotentElem idemE := by
  unfold IsIdempotentElem idemE
  linear_combination (algebraMap ℚ (MonoidAlgebra ℚ C2) (1 / 2)) ^ 2 * genT_mul_genT +
    (1 - genT) * algebraMap ℚ (MonoidAlgebra ℚ C2) (1 / 2) * half_mul_two

/-- `ℚ[ℤ/2]` acts on `(1 + t)/2 = 1 - e` through the counit. -/
theorem mul_one_sub_idemE (x : MonoidAlgebra ℚ C2) :
    x * (1 - idemE) = algebraMap ℚ _ (counitMuTwo x) * (1 - idemE) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, ha, hb, map_add, map_add, add_mul]
  | single g r =>
    rw [counitMuTwo_single, show MonoidAlgebra.single g r =
      algebraMap ℚ (MonoidAlgebra ℚ C2) r * MonoidAlgebra.single g 1 by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MonoidAlgebra.smul_single,
          smul_eq_mul, mul_one], mul_assoc]
    congr 1
    rcases c2_cases g with rfl | rfl
    · rw [← MonoidAlgebra.one_def, one_mul]
    · linear_combination (algebraMap ℚ (MonoidAlgebra ℚ C2) (1 / 2)) * genT_mul_genT -
        (genT - 1) * half_mul_two

/-- The counit kills `e`. -/
theorem counitMuTwo_idemE : counitMuTwo idemE = 0 := by
  rw [map_mul, map_sub, map_one, counitMuTwo_single, sub_self, mul_zero]

/-- The augmentation ideal of `ℚ[ℤ/2]` is generated by the idempotent `e`. -/
theorem ker_counitMuTwo :
    RingHom.ker counitMuTwo.toRingHom = Ideal.span {idemE} := by
  apply le_antisymm
  · intro x hx
    have hx : counitMuTwo x = 0 := hx
    refine Ideal.mem_span_singleton'.mpr ⟨x, ?_⟩
    have h := mul_one_sub_idemE x
    rw [hx, map_zero, zero_mul, mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact counitMuTwo_idemE

/-- The identity point of `μ₂` is open: `Spec ℚ[ℤ/2]/(e)` is the open `D(1 - e)`. -/
instance : IsOpenImmersion η[muTwo.X].left := by
  show IsOpenImmersion (Spec.map (CommRingCat.ofHom counitMuTwo.toRingHom))
  exact (isOpenImmersion_SpecMap_iff_of_surjective _
    (fun r => ⟨algebraMap ℚ _ r, counitMuTwo.commutes r⟩)).mpr
    ⟨idemE, isIdempotentElem_idemE, ker_counitMuTwo⟩

/-- The unit section of `μ₂` has image the identity point. -/
theorem range_unit_muTwo :
    Set.range η[muTwo.X].left = {GroupScheme.identityPoint muTwo.X} := by
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    have : Subsingleton (𝟙_ (Over (Spec ratRing))).left :=
      inferInstanceAs (Subsingleton (Spec ratRing))
    exact congrArg η[muTwo.X].left (Subsingleton.elim y _)
  · rintro rfl
    exact ⟨_, rfl⟩

/-- `μ₂⁰` is the identity point, which is open and closed in `μ₂`. -/
theorem identityComponent_muTwo :
    GroupScheme.identityComponent muTwo.X = Set.range η[muTwo.X].left := by
  have hc : IsClopen (Set.range η[muTwo.X].left) :=
    ⟨η[muTwo.X].left.isClosedEmbedding.isClosed_range,
      η[muTwo.X].left.isOpenEmbedding.isOpen_range⟩
  refine subset_antisymm (hc.connectedComponent_subset ?_) ?_
  · rw [range_unit_muTwo]; rfl
  · rw [range_unit_muTwo, Set.singleton_subset_iff]
    exact mem_connectedComponent

/-- `μ₂ = Spec ℚ[t]/(t² - 1)` as a closed subgroup scheme of `𝔾_m = Spec ℚ[t, t⁻¹]` over `ℚ`.
Catalogue: nt-def-composition-series. -/
def muTwoSubgroup : GroupScheme.ClosedSubgroup gm.X where
  X := muTwo.X
  incl := muTwoIncl.hom.hom
  isClosedImmersion := inferInstance

/-- The trivial subgroup `1 = Spec ℚ ⟶ 𝔾_m` (the unit section) as a closed subgroup scheme. -/
def trivialSubgroup : GroupScheme.ClosedSubgroup gm.X where
  X := 𝟙_ (Over (Spec ratRing))
  incl := η[gm.X]
  isClosedImmersion := inferInstance

/-- The trivial subgroup has trivial `T`-points. -/
theorem trivialSubgroup_points (T : Over (Spec ratRing)) : trivialSubgroup.points T = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨x, hx⟩ => Subgroup.mem_bot.mpr <| hx.symm.trans <| by
    change x ≫ η[gm.X] = 1
    rw [Hom.one_def, toUnit_unique x (toUnit T)]
    rfl

/-- Every closed subgroup of the commutative `𝔾_m` is normal in any larger one. -/
theorem normalIn_of_le {H H' : GroupScheme.ClosedSubgroup gm.X} (h : H ≤ H') : H.NormalIn H' :=
  ⟨h, fun _ => Subgroup.normal_of_isMulCommutative _⟩

/-- The composition series `1 ◁ μ₂ ◁ 𝔾_m` of `𝔾_m` over `ℚ`, of length `2`.
Catalogue: nt-def-composition-series. -/
def compositionSeries_gm : GroupScheme.CompositionSeries gm.X where
  toRelSeries :=
    ((RelSeries.singleton _ trivialSubgroup).snoc muTwoSubgroup
      (normalIn_of_le fun T => by
        show trivialSubgroup.points T ≤ _
        rw [trivialSubgroup_points]; exact bot_le)).snoc
      (GroupScheme.ClosedSubgroup.whole gm.X)
      (normalIn_of_le fun T => by rw [GroupScheme.ClosedSubgroup.whole_points]; exact le_top)
  head_points T := by rw [RelSeries.head_snoc, RelSeries.head_snoc]; exact trivialSubgroup_points T
  last_points T := by rw [RelSeries.last_snoc]; exact GroupScheme.ClosedSubgroup.whole_points _ T

/-- The series `1 ◁ μ₂ ◁ 𝔾_m` has length `2`. -/
theorem compositionSeries_gm_length : compositionSeries_gm.length = 2 := rfl

end NT.Witnesses.AlgebraicGeometry.Group.Algebraic.Structure
