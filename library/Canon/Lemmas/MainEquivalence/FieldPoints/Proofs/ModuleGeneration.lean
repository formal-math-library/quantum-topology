import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint
import Canon.Lemmas.DerivedGeometry.DGModule.TruncationCone
import Canon.Lemmas.DerivedGeometry.DGModule.UnitHomology
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.MainEquivalence.FieldPoints.Hearts
import Canon.Lemmas.MainEquivalence.FieldPoints.ModuleHeart
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ModuleTorsionGenerators

/-!
# Generation of dg modules by objects over all primes

Let `R` be a semifree dg algebra with bounded homology and noetherian `H₀(R)`.  A localizing
subcategory of its dg modules is everything if for each prime ideal it contains a nonzero module in
degree zero, killed by the prime ideal, on which the other elements of `H₀(R)` are invertible.

## Main results

* `SatakeTheory.MainEquivalence.exists_truncation_triangle`: truncation of dg modules.
* `SatakeTheory.MainEquivalence.forall_of_prime_modules`: the criterion.
-/

universe u

open CategoryTheory Opposite Simplicial Limits Pretriangulated SSet InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DGModule SatakeTheory.RankOne.DerivedGeometry

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [HasShift (hoFunctor.obj (moduleCategory R)) ℤ] [Preadditive (hoFunctor.obj (moduleCategory R))]
  (φ : SuspensionIso (moduleCategory R)
    (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))

include φ

/-- Maps from the shifts of the algebra are homology. -/
theorem forall_hom_shift_eq_zero_iff (M : SemifreeModule R.1.obj) (n : ℤ) :
    (∀ f : (hoObj (moduleObject R (SemifreeModule.unit R.1.obj)))⟦n⟧ ⟶
      (hoObj (moduleObject R M) : hoFunctor.obj (moduleCategory R)), f = 0) ↔
        M.toDGModule.HomologyVanishes n := by
  obtain ⟨i⟩ := nonempty_shift_int_iso φ (SemifreeModule.unit R.1.obj) n
  refine Iff.trans ⟨fun h f => ?_, fun h f => ?_⟩ (forall_hom_shift_unit_eq_zero_iff R n M)
  · exact (cancel_epi i.hom).1 ((h _).trans comp_zero.symm)
  · exact (cancel_epi i.inv).1 ((h _).trans comp_zero.symm)

/-- Every module with homology in degree zero alone comes from a module over it. -/
theorem essImage_heartFunctor (X : hoFunctor.obj (moduleCategory R))
    (hX : ∀ n : ℤ, n ≠ 0 → ∀ f : (hoObj (moduleObject R (SemifreeModule.unit R.1.obj)))⟦n⟧ ⟶ X,
      f = 0) : (heartFunctor R).essImage X := by
  obtain ⟨M, rfl⟩ := exists_hoObj_eq X
  have hM : ∀ n : ℤ, n ≠ 0 → M.toDGModule.HomologyVanishes n := fun n hn =>
    (forall_hom_shift_eq_zero_iff φ M n).1 (hX n hn)
  let V := ModuleCat.of (CommDGAlgCat.zeroHomology R.1) (M.toDGModule.homology 0)
  let N := heartModule R V
  have hN : ∀ n : ℤ, n ≠ 0 → N.toDGModule.HomologyVanishes n := fun n hn =>
    homologyVanishes_heartModule R V hn
  have hbij : ∀ (K L : SemifreeModule R.1.obj), (∀ n : ℤ, n ≠ 0 → K.toDGModule.HomologyVanishes n) →
      (∀ n : ℤ, n ≠ 0 → L.toDGModule.HomologyVanishes n) →
      Function.Bijective (homologyZeroMap (M := K.toDGModule) (N := L.toDGModule)) :=
    fun K L hK hL => SemifreeModule.homologyZeroMap_bijective R.2.deg_eq_bot
      (fun m hm => hK m hm.ne) fun m hm => hL m hm.ne'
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
  (hdist : ∀ T : Triangle (hoFunctor.obj (moduleCategory R)),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

include hdist

/-- **The triangle of a cone.** -/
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
  obtain ⟨i⟩ := nonempty_shift_one_iso φ M
  have hv : ∀ (a : Fin 2) (b : Fin 2),
      D.app _ (cofiberShapeVertex a.castSucc b) = z.app _ (unitSquareVertex a b) := fun a b => by
    rw [← hz]
    exact congrArg (D.app _) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; fin_cases a <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  exact ⟨_, (hdist _).2 ⟨D, hD, ⟨Iso.refl _⟩⟩, ⟨eqToIso (congrArg hoObj ((hv 0 0).trans h₀₀))⟩,
    ⟨eqToIso (congrArg hoObj ((hv 1 0).trans h₁₀))⟩,
    ⟨eqToIso (congrArg hoObj ((hv 1 1).trans h₁₁)) ≪≫ i.symm⟩⟩

/-- **Truncation.** -/
theorem exists_truncation_triangle (X : hoFunctor.obj (moduleCategory R)) (n : ℤ) :
    ∃ T ∈ distTriang (hoFunctor.obj (moduleCategory R)), Nonempty (T.obj₂ ≅ X) ∧
      (∀ m < n, ∀ a : (hoObj (moduleObject R (SemifreeModule.unit R.1.obj)))⟦m⟧ ⟶ T.obj₁, a = 0) ∧
      ∀ m, n ≤ m →
        ∀ a : (hoObj (moduleObject R (SemifreeModule.unit R.1.obj)))⟦m⟧ ⟶ T.obj₃, a = 0 := by
  obtain ⟨M, rfl⟩ := exists_hoObj_eq X
  obtain ⟨P, f, hP, hf, -⟩ := SemifreeModule.exists_truncation_cone R.2.deg_eq_bot M n
  obtain ⟨T, hT, i₁, ⟨i₂⟩, ⟨i₃⟩⟩ := exists_triangle_cone φ hdist f
  let i : T.invRotate.obj₁ ≅ hoObj (moduleObject R P) :=
    (shiftFunctor _ (-1 : ℤ)).mapIso i₃ ≪≫ (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).app _
  exact ⟨_, inv_rot_of_distTriang _ hT, i₁, fun m hm a => (cancel_mono i.hom).1
    (((forall_hom_shift_eq_zero_iff φ _ m).2 (hP m hm) _).trans zero_comp.symm),
    fun m hm a => (cancel_mono i₂.hom).1
      (((forall_hom_shift_eq_zero_iff φ _ m).2 (hf m hm) _).trans zero_comp.symm)⟩

variable [CategoryTheory.IsTriangulated (hoFunctor.obj (moduleCategory R))]
  [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]
  (Q : ObjectProperty (hoFunctor.obj (moduleCategory R))) [Q.IsTriangulated]
  [Q.IsClosedUnderIsomorphisms] [∀ J : Type u, Q.IsClosedUnderColimitsOfShape (Discrete J)]

/-- **Modules over all primes generate** the modules over a bounded algebra. -/
theorem forall_of_prime_modules (N : ℕ)
    (hN : ∀ n : ℤ, N ≤ n → (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n)
    (hκ : ∀ (p : Ideal (CommDGAlgCat.zeroHomology R.1)) [p.IsPrime],
      ∃ X : hoFunctor.obj (moduleCategory R), Q X ∧
        (∀ n : ℤ, n ≠ 0 → ∀ f : (hoObj (moduleObject R (SemifreeModule.unit R.1.obj)))⟦n⟧ ⟶ X,
          f = 0) ∧
        (∃ f : hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) ⟶ X, f ≠ 0) ∧
        (∀ a ∈ p, ∀ f : hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) ⟶ X,
          scalarEnd a _ ≫ f = 0) ∧
        ∀ a ∉ p, Function.Bijective
          fun f : hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) ⟶ X => scalarEnd a _ ≫ f)
    (X : hoFunctor.obj (moduleCategory R)) : Q X := by
  have hneg : ∀ n : ℤ, n < 0 → (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n :=
    fun n hn => (SemifreeModule.homologyVanishes_unit_iff n).2 fun a ha _ =>
      ⟨0, zero_mem _, (map_zero _).trans ((Submodule.mem_bot k).1
        (R.2.deg_eq_bot n hn ▸ ha)).symm⟩
  have := quasicategory_moduleCategory R
  have hco : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  have : HasCoproducts.{u} (hoFunctor.obj (moduleCategory R)) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} hco
  have hgen := fun (Y : hoFunctor.obj (moduleCategory R)) =>
    isZero_of_forall_shift_unit_hom_eq_zero (Y := Y) φ
  have hvan := forall_hom_shift_eq_zero_iff φ (SemifreeModule.unit R.1.obj)
  have hess := essImage_heartFunctor φ
  have htr := exists_truncation_triangle φ hdist
  have hdeg := fun (n : ℤ) (hn : n ≠ 0) (V : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)) =>
    (forall_hom_shift_eq_zero_iff φ (heartModule R V) n).2 (homologyVanishes_heartModule R V hn)
  have h0 := fun (n : ℤ) hn => (hvan n).2 (hneg n hn)
  have h1 := fun (n : ℤ) hn => (hvan n).2 (hN n hn)
  have hiso := nonempty_shift_int_iso φ (SemifreeModule.unit R.1.obj)
  have hc : ∀ n : ℤ, CategoryTheory.Triangulated.CompactLocalizing.finitelySupported.{u}
      (hoFunctor.obj (moduleCategory R))
      ((hoObj (moduleObject R (SemifreeModule.unit R.1.obj)))⟦n⟧) :=
    fun n => by
      obtain ⟨i⟩ := hiso n
      exact CategoryTheory.Triangulated.CompactLocalizing.finitelySupported_of_factorsFiniteSums
        ((CategoryTheory.Triangulated.CompactThick.factorsFiniteSums.{u} _).prop_of_iso i.symm
          (factorsFiniteSums_shift_unit R n))
  have hs : ∀ (n : ℤ) (Y : hoFunctor.obj (moduleCategory R)),
      Small.{u} ((hoObj (moduleObject R (SemifreeModule.unit R.1.obj)))⟦n⟧ ⟶ Y) := fun n Y => by
    obtain ⟨i⟩ := hiso n
    obtain ⟨M, rfl⟩ := exists_hoObj_eq Y
    exact small_of_injective (β := M.toDGModule.homology n)
      (f := fun f => hoUnitHomologyEquiv (R := R) n M (i.inv ≫ f)) fun f g h =>
        (cancel_epi i.inv).1 ((hoUnitHomologyEquiv (R := R) n M).injective h)
  clear hvan hneg hN hiso
  rw [← SemifreeModule.unit_shift_zero] at hκ hgen hess htr hdeg h0 h1 hc hs
  exact forall_of_prime_objects hc hgen (heartElements R)
    heartElements_comp_map hdeg hess (fun a => scalarEnd a _)
    (fun a V x => heartElements_scalarEnd_comp V a x) Q hκ htr N h0 h1 X

end SatakeTheory.MainEquivalence
