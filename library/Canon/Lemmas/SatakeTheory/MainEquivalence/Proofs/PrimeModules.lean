import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ChartValues
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Bridge.Proofs.DerivedGeometry.ModuleUnitGenerated
import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint
import Canon.Lemmas.CategoryTheory.Triangulated.HeartGeneration
import Canon.Lemmas.DerivedGeometry.BaseChange.TransportAdjoints
import Canon.Lemmas.DerivedGeometry.DGModule.HeartFunctor
import Canon.Lemmas.DerivedGeometry.DGModule.TruncationCone
import Canon.Lemmas.DerivedGeometry.DGModule.UnitHomology
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldEdges

/-!
# Fields generate the modules over a bounded dg algebra

Let `R` be a semifree algebra over a field of characteristic zero with homology in finitely many
degrees and noetherian homology in degree zero.  A localising subcategory of the homotopy category
of dg modules over `R` that contains an object over each prime ideal of this homology is everything.
The restriction to `R` of a field is an object over the kernel.

## Main results

* `SatakeTheory.forall_of_isResidueObject`: generation.
* `SatakeTheory.isResidueObject_of_adjunction`: fields as modules over `R`.
-/

universe u

open CategoryTheory Opposite Simplicial Limits Pretriangulated SSet InfinityCat InfinityFoundations
  DerivedGeometry
open CategoryTheory.Triangulated (IsResidueObject CompactThick.factorsFiniteSums)
open CategoryTheory.Triangulated.CompactLocalizing (finitelySupported
  finitelySupported_of_factorsFiniteSums)

noncomputable section

namespace SatakeTheory

open DGModule CommDGAlgCat LanglandsTheory

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- The algebra in the homotopy category of its modules. -/
abbrev hoUnitModule (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    hoFunctor.obj (moduleCategory R) :=
  hoObj (moduleObject R (SemifreeModule.unit R.1.obj))

variable {R F : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  [Preadditive (hoFunctor.obj (moduleCategory R))]
  (σ : SuspensionIso (moduleCategory R)
    (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))

include σ

/-- Maps from the shifts of the algebra are homology. -/
theorem forall_hom_shift_eq_zero_iff (M : SemifreeModule R.1.obj) (n : ℤ) :
    (∀ f : (hoUnitModule R)⟦n⟧ ⟶ (hoObj (moduleObject R M) : hoFunctor.obj (moduleCategory R)),
      f = 0) ↔ M.toDGModule.HomologyVanishes n := by
  obtain ⟨i⟩ := nonempty_shift_int_iso σ (SemifreeModule.unit R.1.obj) n
  refine Iff.trans ⟨fun h f => ?_, fun h f => ?_⟩ (forall_hom_shift_unit_eq_zero_iff R n M)
  · exact (cancel_epi i.hom).1 ((h _).trans comp_zero.symm)
  · exact (cancel_epi i.inv).1 ((h _).trans comp_zero.symm)

/-- A dg module with homology in degree zero alone comes from this homology. -/
theorem essImage_heartFunctor (X : hoFunctor.obj (moduleCategory R))
    (hX : ∀ n : ℤ, n ≠ 0 → ∀ f : (hoUnitModule R)⟦n⟧ ⟶ X, f = 0) : (heartFunctor R).essImage X := by
  obtain ⟨M, rfl⟩ := exists_hoObj_eq X
  have hM : ∀ n : ℤ, n ≠ 0 → M.toDGModule.HomologyVanishes n := fun n hn =>
    (forall_hom_shift_eq_zero_iff σ M n).1 (hX n hn)
  let V := ModuleCat.of (zeroHomology R.1) (M.toDGModule.homology 0)
  let N := heartModule R V
  have hN : ∀ n : ℤ, n ≠ 0 → N.toDGModule.HomologyVanishes n := fun n hn =>
    homologyVanishes_heartModule R V hn
  have hbij (K L : SemifreeModule R.1.obj) (hK : ∀ n : ℤ, n ≠ 0 → K.toDGModule.HomologyVanishes n)
      (hL : ∀ n : ℤ, n ≠ 0 → L.toDGModule.HomologyVanishes n) :
      Function.Bijective (homologyZeroMap (M := K.toDGModule) (N := L.toDGModule)) :=
    SemifreeModule.homologyZeroMap_bijective R.2.deg_eq_bot (fun m hm => hK m hm.ne)
      fun m hm => hL m hm.ne'
  obtain ⟨f, hf⟩ := (hbij N M hN hM).2 (heartModuleEquiv R V).toLinearMap
  obtain ⟨g, hg⟩ := (hbij M N hM hN).2 (heartModuleEquiv R V).symm.toLinearMap
  refine ⟨V, ⟨⟨hoClass f, hoClass g, ?_, ?_⟩⟩⟩
  · refine (hoClass_homComp g f).symm.trans (Eq.trans (congrArg hoClass ?_) hoClass_homId)
    refine (hbij N N hN hN).1 ?_
    rw [homologyZeroMap_homComp, homologyZeroMap_homId, hf, hg]
    ext x
    simp
  · refine (hoClass_homComp f g).symm.trans (Eq.trans (congrArg hoClass ?_) hoClass_homId)
    refine (hbij M M hM hM).1 ?_
    rw [homologyZeroMap_homComp, homologyZeroMap_homId, hf, hg]
    ext x
    simp

variable [HasZeroObject (hoFunctor.obj (moduleCategory R))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
  [Pretriangulated (hoFunctor.obj (moduleCategory R))]

section Generation

variable (hdist : ∀ T : Triangle (hoFunctor.obj (moduleCategory R)),
    T ∈ distTriang _ ↔ IsCofiberTriangle σ T)

include hdist

/-- The triangle of a cone. -/
theorem exists_triangle_cone {M N : SemifreeModule R.1.obj} (f : M.toDGModule ⟶ N.toDGModule) :
    ∃ T ∈ distTriang (hoFunctor.obj (moduleCategory R)),
      Nonempty (T.obj₁ ≅ hoObj (moduleObject R N)) ∧
      Nonempty (T.obj₂ ≅ hoObj (moduleObject R (SemifreeModule.cone f))) ∧
      Nonempty (T.obj₃ ≅ (hoObj (moduleObject R M))⟦(1 : ℤ)⟧) := by
  have := quasicategory_moduleCategory R
  obtain ⟨q, e, hq⟩ := M.exists_isCellQuotient_cone f
  obtain ⟨z, h₀₁, hpo, h₀₀, h₁₀, h₁₁⟩ := exists_nullPushout_quotient hq
  obtain ⟨D, hD, hz⟩ :=
    exists_cofibreDiagram_of_square (isStableCategory_moduleCategory R) z h₀₁ hpo
  obtain ⟨i⟩ := nonempty_shift_one_iso σ M
  have hv (a b : Fin 2) :
      D.app _ (cofiberShapeVertex a.castSucc b) = z.app _ (unitSquareVertex a b) := by
    rw [← hz]
    exact congrArg (D.app _) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; fin_cases a <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  exact ⟨_, (hdist _).2 ⟨D, hD, ⟨Iso.refl _⟩⟩, ⟨eqToIso (congrArg hoObj ((hv 0 0).trans h₀₀))⟩,
    ⟨eqToIso (congrArg hoObj ((hv 1 0).trans h₁₀))⟩,
    ⟨eqToIso (congrArg hoObj ((hv 1 1).trans h₁₁)) ≪≫ i.symm⟩⟩

/-- Truncation of dg modules. -/
theorem exists_truncation_triangle (X : hoFunctor.obj (moduleCategory R)) (n : ℤ) :
    ∃ T ∈ distTriang (hoFunctor.obj (moduleCategory R)), Nonempty (T.obj₂ ≅ X) ∧
      (∀ m < n, ∀ a : (hoUnitModule R)⟦m⟧ ⟶ T.obj₁, a = 0) ∧
      ∀ m, n ≤ m → ∀ a : (hoUnitModule R)⟦m⟧ ⟶ T.obj₃, a = 0 := by
  obtain ⟨M, rfl⟩ := exists_hoObj_eq X
  obtain ⟨P, f, hP, hf, -⟩ := SemifreeModule.exists_truncation_cone R.2.deg_eq_bot M n
  obtain ⟨T, hT, i₁, ⟨i₂⟩, ⟨i₃⟩⟩ := exists_triangle_cone σ hdist f
  let i : T.invRotate.obj₁ ≅ hoObj (moduleObject R P) :=
    (shiftFunctor _ (-1 : ℤ)).mapIso i₃ ≪≫ (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).app _
  exact ⟨_, inv_rot_of_distTriang _ hT, i₁, fun m hm a => (cancel_mono i.hom).1
    (((forall_hom_shift_eq_zero_iff σ _ m).2 (hP m hm) _).trans zero_comp.symm),
    fun m hm a => (cancel_mono i₂.hom).1
      (((forall_hom_shift_eq_zero_iff σ _ m).2 (hf m hm) _).trans zero_comp.symm)⟩

variable [CategoryTheory.IsTriangulated (hoFunctor.obj (moduleCategory R))]
  [IsNoetherianRing (zeroHomology R.1)] (Q : ObjectProperty (hoFunctor.obj (moduleCategory R)))
  [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
  [∀ J : Type u, Q.IsClosedUnderColimitsOfShape (Discrete J)]

/-- **Modules over all primes generate** the modules over a bounded algebra. -/
theorem forall_of_isResidueObject (N : ℕ)
    (hN : ∀ n : ℤ, N ≤ n → (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n)
    (hκ : ∀ (p : Ideal (zeroHomology R.1)) [p.IsPrime],
      ∃ X, Q X ∧ IsResidueObject (fun a => scalarEnd a (hoUnitModule R)) p X)
    (X : hoFunctor.obj (moduleCategory R)) : Q X := by
  have hneg : ∀ n : ℤ, n < 0 → (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n :=
    fun n hn => (SemifreeModule.homologyVanishes_unit_iff n).2 fun a ha _ =>
      ⟨0, zero_mem _, (map_zero _).trans ((Submodule.mem_bot k).1
        (R.2.deg_eq_bot n hn ▸ ha)).symm⟩
  have := quasicategory_moduleCategory R
  have : HasCoproducts.{u} (hoFunctor.obj (moduleCategory R)) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} fun K hK p =>
      moduleCategory_exists_isColimitCocone R K hK p
  have hgen := fun (Y : hoFunctor.obj (moduleCategory R)) =>
    isZero_of_forall_shift_unit_hom_eq_zero (Y := Y) σ
  have hvan := forall_hom_shift_eq_zero_iff σ (SemifreeModule.unit R.1.obj)
  have hess := essImage_heartFunctor σ
  have htr := exists_truncation_triangle σ hdist
  have hdeg := fun (n : ℤ) (hn : n ≠ 0) (V : ModuleCat.{u} (zeroHomology R.1)) =>
    (forall_hom_shift_eq_zero_iff σ (heartModule R V) n).2 (homologyVanishes_heartModule R V hn)
  have h0 := fun (n : ℤ) hn => (hvan n).2 (hneg n hn)
  have h1 := fun (n : ℤ) hn => (hvan n).2 (hN n hn)
  have hiso := nonempty_shift_int_iso σ (SemifreeModule.unit R.1.obj)
  have hc (n : ℤ) :
      finitelySupported.{u} (hoFunctor.obj (moduleCategory R)) ((hoUnitModule R)⟦n⟧) := by
    obtain ⟨i⟩ := hiso n
    exact finitelySupported_of_factorsFiniteSums
      ((CompactThick.factorsFiniteSums.{u} _).prop_of_iso i.symm (factorsFiniteSums_shift_unit R n))
  have hs (n : ℤ) (Y : hoFunctor.obj (moduleCategory R)) :
      Small.{u} ((hoUnitModule R)⟦n⟧ ⟶ Y) := by
    obtain ⟨i⟩ := hiso n
    obtain ⟨M, rfl⟩ := exists_hoObj_eq Y
    exact small_of_injective (β := M.toDGModule.homology n)
      (f := fun f => hoUnitHomologyEquiv (R := R) n M (i.inv ≫ f)) fun f g h =>
        (cancel_epi i.inv).1 ((hoUnitHomologyEquiv (R := R) n M).injective h)
  clear hvan hneg hN hiso
  unfold hoUnitModule at hκ hess htr h0 h1 hc hs hdeg
  rw [← SemifreeModule.unit_shift_zero] at hκ hgen hess htr hdeg h0 h1 hc hs
  exact CategoryTheory.Triangulated.forall_of_prime_objects hc hgen (heartElements R)
    heartElements_comp_map hdeg hess (fun a => scalarEnd a _)
    (fun a V x => heartElements_scalarEnd_comp V a x) Q hκ htr N h0 h1 X

end Generation

/-- **A field as module over an algebra** lies over the kernel. -/
theorem isResidueObject_of_adjunction {φ : R.1 ⟶ F.1} (hF : IsFieldAlgebra F)
    {T : hoFunctor.obj (moduleCategory F) ⥤ hoFunctor.obj (moduleCategory R)}
    (adj : (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor ⊣ T)
    {p : Ideal (zeroHomology R.1)} (hp : ∀ a, zeroHomologyMap φ a = 0 ↔ a ∈ p) :
    IsResidueObject (fun a => scalarEnd a (hoUnitModule R)) p (T.obj (hoUnitModule F)) := by
  let := hoPreadditive (isStableCategory_moduleCategory F)
  have := Prestack.hasBinaryBiproducts_hoModule F
  let U := hoUnitModule R
  let W := hoUnitModule F
  let B := (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  -- multiplication by a class passes to the other side
  have hs (a : zeroHomology R.1) (f : U ⟶ T.obj W) :
      (adj.homEquiv U W).symm (scalarEnd a U ≫ f) =
        scalarEnd (zeroHomologyMap φ a) (B.obj U) ≫ (adj.homEquiv U W).symm f := by
    rw [adj.homEquiv_naturality_left_symm]
    exact congrArg (· ≫ _) (map_baseChange_scalarEnd φ a U)
  have h0 : scalarEnd (0 : zeroHomology R.1) U = 0 :=
    congrArg (fun z : CatCenter _ => z.app U) (map_zero (scalarCenter R))
  have hU (n : ℤ) : B.obj (hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) =
      hoObj (moduleObject F ((SemifreeModule.unit F.1.obj).shift n)) :=
    congrArg hoObj ((moduleCategoryBaseChange_moduleObject φ _).trans
      (congrArg (moduleObject F) (SemifreeModule.baseChange_shift_unit φ.hom n)))
  refine ⟨fun n hn f => ?_, ?_, fun a ha f => ?_, fun a ha => ?_⟩
  · obtain ⟨i⟩ := nonempty_shift_int_iso σ (SemifreeModule.unit R.1.obj) n
    have hv : (SemifreeModule.unit F.1.obj).toDGModule.HomologyVanishes n :=
      (SemifreeModule.homologyVanishes_unit_iff n).2 fun a ha hda => by
        have := hF.2 n hn
        exact (toHomologyModule_eq_zero_iff (A := F.1) ⟨a, ha, hda⟩).1 (Subsingleton.elim _ _)
    refine (cancel_epi i.inv).1 ((adj.homEquiv _ W).symm.injective ?_)
    refine (cancel_epi (eqToHom (hU n).symm)).1 ?_
    exact ((forall_hom_shift_unit_eq_zero_iff F n _).2 hv _).trans
      ((forall_hom_shift_unit_eq_zero_iff F n _).2 hv _).symm
  · by_contra! h
    let _ := hF.1.toField
    have e : B.obj U = W := by
      have := hU 0
      rwa [SemifreeModule.unit_shift_zero, SemifreeModule.unit_shift_zero] at this
    have h1 : scalarEnd (1 : zeroHomology F.1) W = scalarEnd 0 W :=
      (cancel_epi (eqToHom e)).1 ((adj.homEquiv U W).injective ((h _).trans (h _).symm))
    exact one_ne_zero (bijective_scalarEnd_unitObject.1 h1)
  · refine (adj.homEquiv U W).symm.injective ?_
    rw [hs, (hp a).2 ha, ← zero_comp (X := U) (f := f), ← h0, hs, map_zero]
  · obtain ⟨b, hb⟩ := hF.1.mul_inv_cancel fun h => ha ((hp a).1 h)
    have hm (c d : zeroHomology F.1) (hcd : c * d = 1) :
        scalarEnd c (B.obj U) ≫ scalarEnd d (B.obj U) = 𝟙 _ := by
      refine (congrArg (fun z : CatCenter _ => z.app (B.obj U))
        (map_mul (scalarCenter F) d c)).symm.trans ?_
      rw [mul_comm, hcd, map_one]
      rfl
    have : IsIso (scalarEnd (zeroHomologyMap φ a) (B.obj U)) :=
      ⟨scalarEnd b _, hm _ _ hb, hm _ _ ((mul_comm _ _).trans hb)⟩
    refine (Function.Bijective.of_comp_iff' (adj.homEquiv U W).symm.bijective _).1 ?_
    have h : (adj.homEquiv U W).symm ∘ (fun f => scalarEnd a U ≫ f) =
        (fun g => scalarEnd (zeroHomologyMap φ a) (B.obj U) ≫ g) ∘ (adj.homEquiv U W).symm :=
      funext fun f => hs a f
    exact h ▸ Function.Bijective.comp ⟨fun f g hfg => (cancel_epi _).1 hfg, fun g =>
      ⟨inv (scalarEnd (zeroHomologyMap φ a) (B.obj U)) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩
      (adj.homEquiv U W).symm.bijective

end SatakeTheory
