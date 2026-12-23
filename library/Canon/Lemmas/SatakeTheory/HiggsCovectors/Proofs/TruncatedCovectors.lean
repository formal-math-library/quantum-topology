import Canon.Lemmas.CategoryTheory.Triangulated.HomologicalTruncations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.CovectorExistence
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.NilpotentCrystals

/-!
# Covectors of truncations

A ring that acts on a half-twisted crystal acts on its truncations.  The covectors of a truncation
are those of the cohomology of the crystal in the degrees of the truncation.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsCovectorInDegree`: covectors of the cohomology in one degree.
* `SatakeTheory.MainEquivalence.exists_action_truncLT`,
  `SatakeTheory.MainEquivalence.exists_action_truncGE`: covectors of truncations.
* `SatakeTheory.MainEquivalence.IsCovectorOf.exists_action_degree`: each covector is one of the
  cohomology in some degree.
* `SatakeTheory.MainEquivalence.IsNilpotentCrystal.truncation`: truncations of nilpotent crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits ClassicalLanglands LanglandsStatement Triangulated
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace CategoryTheory.Triangulated.TStructure

variable {k C D A : Type*} [Field k] [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* D] [Preadditive D]
  [CategoryTheory.Linear k D] [Semiring A] [Algebra k A]

/-- An algebra that acts on the value of an object under a full embedding acts on those of the
truncations of the object. -/
theorem exists_action_truncation (t : TStructure C) (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    {M : C} (α : A →ₐ[k] End (F.obj M)) (n : ℤ) :
    (∃ β : A →ₐ[k] End (F.obj ((t.truncLT n).obj M)), ∀ a,
      β a ≫ F.map ((t.truncLTι n).app M) = F.map ((t.truncLTι n).app M) ≫ α a) ∧
    ∃ β : A →ₐ[k] End (F.obj ((t.truncGE n).obj M)), ∀ a,
      α a ≫ F.map ((t.truncGEπ n).app M) = F.map ((t.truncGEπ n).app M) ≫ β a := by
  let _ := linearOfFaithful k F
  have : F.Linear k := linear_linearOfFaithful k F
  have : (t.truncLT n).Linear k := ⟨fun f r => t.to_truncLT_obj_ext (by simp [Linear.smul_comp])⟩
  let e := AlgEquiv.ofBijective (F.mapEndAlgHom (k := k) M) ⟨F.map_injective, F.map_surjective⟩
  let γ : A →ₐ[k] End M := e.symm.toAlgHom.comp α
  have hγ (a) : F.map (γ a) = α a := e.apply_symm_apply _
  refine ⟨⟨(F.mapEndAlgHom _).comp (((t.truncLT n).mapEndAlgHom M).comp γ), fun a => ?_⟩,
    (F.mapEndAlgHom _).comp (((t.truncGE n).mapEndAlgHom M).comp γ), fun a => ?_⟩
  · rw [← hγ]
    exact (F.map_comp _ _).symm.trans ((congrArg F.map ((t.truncLTι n).naturality (γ a))).trans
      (F.map_comp _ _))
  · rw [← hγ]
    exact (F.map_comp _ _).symm.trans ((congrArg F.map ((t.truncGEπ n).naturality (γ a))).trans
      (F.map_comp _ _))

end CategoryTheory.Triangulated.TStructure

open scoped TensorProduct ModuleCat in
attribute [local instance] TensorProduct.Algebra.module in
/-- A module with a covector is not zero. -/
theorem DerivedGeometry.CoordinateSystem.IsCharacteristic.nontrivial {k R K E : Type u} [Field k]
    [CharZero k] [CommRing R] [Algebra k R] [CommRing K] [Algebra k K] [CommRing E] [IsDomain E]
    {n : ℕ} {c : CoordinateSystem k R (Fin n)} {M : ModuleCat.{u} (differentialOperators k R)}
    {α : K →ₐ[k] End M} {q : K ⊗[k] R →+* E} {η : Fin n → E} (h : c.IsCharacteristic α q η) :
    Nontrivial M := by
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  let Φ := c.differentialFrame.withCoefficients c.differentialFrame_coeff_algebraMap K
  by_contra h'
  exact ((Φ.characteristicPrimes_eq_empty_iff.2 (not_nontrivial_iff_subsingleton.1 h')).le h).elim

namespace SatakeTheory.MainEquivalence

section Degrees

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Y : ClassicalPrestack k} {F G : StableHomotopy (isStableCategory_qcoh Y.deRham)}
  {K : Type u} [CommRing K] [Algebra k K] {x : Y.obj} {ξ : Covector x} {i : ℤ}

/-- A covector of the cohomology modules of a crystal in one degree. -/
def IsCovectorInDegree (α : K →ₐ[k] End F) (i : ℤ) {x : Y.obj} (ξ : Covector x) : Prop :=
  ∃ hx : IsField (Y.p.obj x), letI := hx.toField
    IsAlgClosed (Y.p.obj x) ∧ ∃ (χ : K →ₐ[k] Y.p.obj x) (w : Y.obj)
      (_ : Y.HasInfinitesimalLifting w) (n : ℕ) (c : CoordinateSystem k (Y.p.obj w) (Fin n))
      (g : w ⟶ x) (_ : Algebra.Smooth k (Y.p.obj w)), c.IsCharacteristic (chartAction α c i)
        (Algebra.TensorProduct.productMap χ (Y.p.map g).hom).toRingHom (ξ.coordinates c g)

/-- The covectors of a crystal are those of its cohomology modules. -/
theorem isCovectorOf_iff_exists_degree {α : K →ₐ[k] End F} :
    IsCovectorOf α ξ ↔ ∃ i, IsCovectorInDegree α i ξ :=
  ⟨fun ⟨hx, h, χ, w, hw, n, c, g, hs, i, hc⟩ => ⟨i, hx, h, χ, w, hw, n, c, g, hs, hc⟩,
    fun ⟨i, hx, h, χ, w, hw, n, c, g, hs, hc⟩ => ⟨hx, h, χ, w, hw, n, c, g, hs, i, hc⟩⟩

/-- There are no covectors in degrees without cohomology. -/
theorem not_isCovectorInDegree {α : K →ₐ[k] End F}
    (h : ∀ (w : Y.obj) [Algebra.Smooth k (Y.p.obj w)], Y.HasInfinitesimalLifting w →
      IsZero ((chartCohomology w i).obj F)) : ¬ IsCovectorInDegree α i ξ := by
  rintro ⟨hx, -, χ, w, hw, n, c, g, _, hc⟩
  let _ := hx.toField
  exact not_subsingleton_iff_nontrivial.2 hc.nontrivial
    (ModuleCat.isZero_iff_subsingleton.1 (h w hw))

/-- Maps of crystals that are isomorphisms on the cohomology in one degree. -/
theorem isCovectorInDegree_iff_of_isIso [IsNoetherianRing K] {α : K →ₐ[k] End F}
    {β : K →ₐ[k] End G} (f : F ⟶ G) (hf : ∀ a, α a ≫ f = f ≫ β a)
    (h : ∀ (w : Y.obj) [Algebra.Smooth k (Y.p.obj w)], Y.HasInfinitesimalLifting w →
      IsIso ((chartCohomology w i).map f)) :
    IsCovectorInDegree α i ξ ↔ IsCovectorInDegree β i ξ := by
  refine exists_congr fun hx => and_congr_right fun _ => exists_congr fun χ => exists_congr fun w =>
    exists_congr fun hw => exists_congr fun n => exists_congr fun c => exists_congr fun g =>
      exists_congr fun _ => ?_
  let _ := hx.toField
  have := h w hw
  exact c.isCharacteristic_congr (α := chartAction α c i) (β := chartAction β c i)
    (asIso ((chartCohomology w i).map f)) fun a => ((chartCohomology w i).map_comp _ _).symm.trans
      ((congrArg _ (hf a)).trans ((chartCohomology w i).map_comp _ _))

end Degrees

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  {t : TStructure (HoHalfTwisted L)} (ht : IsChartTStructure t) {M : HoHalfTwisted L}

section Actions

variable {K : Type u} [CommRing K] [Algebra k K] [IsNoetherianRing K]

include ht

/-- **The covectors of the truncations** of a crystal, in each degree. -/
theorem exists_action_degree_iff (α : K →ₐ[k] End ((onGerbe L).obj M)) (n : ℤ) :
    (∃ β : K →ₐ[k] End ((onGerbe L).obj ((t.truncLT n).obj M)),
      ∀ ⦃z : (squareRootGerbe L).obj⦄ (ξ : Covector z) (i : ℤ),
        IsCovectorInDegree β i ξ ↔ i < n ∧ IsCovectorInDegree α i ξ) ∧
    ∃ β : K →ₐ[k] End ((onGerbe L).obj ((t.truncGE n).obj M)),
      ∀ ⦃z : (squareRootGerbe L).obj⦄ (ξ : Covector z) (i : ℤ),
        IsCovectorInDegree β i ξ ↔ n ≤ i ∧ IsCovectorInDegree α i ξ := by
  have hA := isStableCategory_halfTwisted L
  have hB := isStableCategory_qcoh (squareRootGerbe L).deRham
  have := hA.quasicategory
  have := hB.quasicategory
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hA) (hD := hB)
    (preservesSmallColimits_halfTwisted_ι L)
  obtain ⟨_, _⟩ : (onGerbe L).Full ∧ (onGerbe L).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨⟨β, hβ⟩, γ, hγ⟩ := t.exists_action_truncation (onGerbe L) α n
  refine ⟨⟨β, fun z ξ i => ?_⟩, γ, fun z ξ i => ?_⟩
  all_goals obtain hi | hi := lt_or_ge i n
  · rw [and_iff_right hi]
    exact isCovectorInDegree_iff_of_isIso _ hβ fun w _ hw =>
      t.isIso_map_truncLTι (onGerbe L ⋙ chartCohomology w i) M
        fun N hN => (ht n N).2.1 hN.ge w hw i hi
  · exact iff_of_false (not_isCovectorInDegree fun w _ hw => (ht (n - 1) _).1.1
      (t.isLE_truncLT_obj M n (n - 1)).le w hw i ((sub_one_lt n).trans_le hi)) (hi.not_gt ·.1)
  · exact iff_of_false (not_isCovectorInDegree fun w _ hw => (ht n _).2.1
      (t.isGE_truncGE_obj M n n).ge w hw i hi) (hi.not_ge ·.1)
  · rw [and_iff_right hi]
    exact (isCovectorInDegree_iff_of_isIso _ hγ fun w _ hw =>
      t.isIso_map_truncGEπ (onGerbe L ⋙ chartCohomology w i) M
        fun N hN => (ht (n - 1) N).1.1 hN.le w hw i ((sub_one_lt n).trans_le hi)).symm

variable (α : K →ₐ[k] End ((onGerbe L).obj M))

/-- Covectors of the lower truncations. -/
theorem exists_action_truncLT (n : ℤ) :
    ∃ β : K →ₐ[k] End ((onGerbe L).obj ((t.truncLT n).obj M)),
      ∀ ⦃z : (squareRootGerbe L).obj⦄ (ξ : Covector z), IsCovectorOf β ξ → IsCovectorOf α ξ := by
  simp only [isCovectorOf_iff_exists_degree]
  exact (exists_action_degree_iff ht α n).1.imp fun β h z ξ => Exists.imp fun i hi =>
    ((h ξ i).1 hi).2

/-- Covectors of the upper truncations. -/
theorem exists_action_truncGE (n : ℤ) :
    ∃ β : K →ₐ[k] End ((onGerbe L).obj ((t.truncGE n).obj M)),
      ∀ ⦃z : (squareRootGerbe L).obj⦄ (ξ : Covector z), IsCovectorOf β ξ → IsCovectorOf α ξ := by
  simp only [isCovectorOf_iff_exists_degree]
  exact (exists_action_degree_iff ht α n).2.imp fun β h z ξ => Exists.imp fun i hi =>
    ((h ξ i).1 hi).2

variable {α}

/-- **A covector belongs to the cohomology in some degree.** -/
theorem IsCovectorOf.exists_action_degree {z : (squareRootGerbe L).obj} {ξ : Covector z}
    (hξ : IsCovectorOf α ξ) :
    ∃ (n : ℤ) (β : K →ₐ[k] End ((onGerbe L).obj ((t.truncGE n).obj ((t.truncLT (n + 1)).obj M)))),
      IsCovectorOf β ξ ∧
        ∀ ⦃z : (squareRootGerbe L).obj⦄ (ζ : Covector z), IsCovectorOf β ζ → IsCovectorOf α ζ := by
  simp only [isCovectorOf_iff_exists_degree] at hξ ⊢
  obtain ⟨n, hξ⟩ := hξ
  obtain ⟨β, hβ⟩ := (exists_action_degree_iff ht α (n + 1)).1
  obtain ⟨γ, hγ⟩ := (exists_action_degree_iff ht β n).2
  exact ⟨n, γ, ⟨n, (hγ ξ n).2 ⟨le_rfl, (hβ ξ n).2 ⟨lt_add_one n, hξ⟩⟩⟩, fun z ζ =>
    Exists.imp fun i hi => ((hβ ζ i).1 ((hγ ζ i).1 hi).2).2⟩

end Actions

include ht in
/-- **Truncations of nilpotent crystals are nilpotent.** -/
theorem IsNilpotentCrystal.truncation [IsAlgClosed k] [Algebra.FiniteType k H]
    (hM : IsNilpotentCrystal M) (n : ℤ) :
    IsNilpotentCrystal ((t.truncLT n).obj M) ∧ IsNilpotentCrystal ((t.truncGE n).obj M) := by
  obtain ⟨K, _, _, _, α, hα⟩ := hM
  obtain ⟨β, hβ⟩ := exists_action_truncLT ht α n
  obtain ⟨γ, hγ⟩ := exists_action_truncGE ht α n
  exact ⟨⟨K, _, ‹_›, _, β, fun _ ξ h => hα ξ (hβ ξ h)⟩, K, _, ‹_›, _, γ, fun _ ξ h => hα ξ (hγ ξ h)⟩

end SatakeTheory.MainEquivalence

end
