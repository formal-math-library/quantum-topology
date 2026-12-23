import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ActionGrading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ClassTransport
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupRestriction
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.Levels
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.SchubertClasses

/-!
# Classes act independently on objects of different classes of cocharacters

Cocharacters of different classes modulo the coroots have disjoint orbit closures, so at a high
level their Schubert varieties are disjoint closed unions of cells, onto whose families of classes
those of the level restrict. So for finitely many objects `IC_μ` of different classes and a class
for each there is one class that acts on each object as the chosen one.

## Main results

* `SatakeTheory.eq_of_mem_closure_arcOrbit`: disjointness.
* `SatakeTheory.Paired.IsActionOf.app_eq_of_restriction_eq`
* `SatakeTheory.exists_mem_grassmannianCohomology_app_eq`: one class for finitely many.
* `SatakeTheory.exists_split`: on the vectors of a family of representations.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CategoryTheory.FibreFunctor

open ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake
  HopfAlgebra

open scoped DirectSum

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}

section Classes

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

include hG

/-- **Dominant cocharacters of different classes modulo the coroots have no translation in both
orbit closures.** -/
theorem eq_of_mem_closure_arcOrbit {ι : Sort*} (μ : ι → X →+ ℤ) (hμ : ∀ i, P.IsDominant (μ i))
    (hclass : ∀ i j, μ i - μ j ∈ AddSubgroup.closure P.positiveCoroots → i = j) {i j : ι}
    {l : X →+ ℤ} (hi : P.grassmannianPoint l ∈ closure (P.arcOrbit (μ i)))
    (hj : P.grassmannianPoint l ∈ closure (P.arcOrbit (μ j))) : i = j := by
  refine hclass i j ?_
  rw [← sub_sub_sub_cancel_right (μ i) (μ j) l]
  exact sub_mem
    (AddSubgroup.le_closure_toAddSubmonoid _
      (P.dominanceLE_of_grassmannianPoint_mem hG (hμ i) hi))
    (AddSubgroup.le_closure_toAddSubmonoid _
      (P.dominanceLE_of_grassmannianPoint_mem hG (hμ j) hj))

end Classes

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n)) {a : ℕ} {x y : Paired.LevelClasses ρ a}
  {η θ : ρ.cohomology P γ ⟶ ρ.cohomology P γ}

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
include hγ in
/-- **On an object zero off a closed subset of a level the action depends only on the restriction
of the class to that subset.** -/
theorem Paired.IsActionOf.app_eq_of_restriction_eq (hη : Paired.IsActionOf ρ γ P x η)
    (hθ : Paired.IsActionOf ρ γ P y θ) {n : ℕ} {Z' : Set (ρ.latticeAmbient n k).left}
    (hZ' : IsClosed Z')
    (i : extendByZero (R := differentialOperatorSheaf (ρ.latticeAmbient n k))
      (isClosed_grassmannianPart ρ n).isLocallyClosed ⟶ extendByZero hZ'.isLocallyClosed)
    (hxy : ∀ m c,
      (x n m).1 (IntExt.precomp (k := k) (i.app (structureModuleOfDim (ρ.latticeAmbient n k) m))
        (structureModuleOfDim (ρ.latticeAmbient n k) m) _ c) =
      (y n m).1 (IntExt.precomp (k := k) (i.app (structureModuleOfDim (ρ.latticeAmbient n k) m))
        (structureModuleOfDim (ρ.latticeAmbient n k) m) _ c))
    (A : ρ.SatakeCategory P) (hn : StableSystem.start A.obj ≤ n)
    (hsat : ρ.IsSatakeModule P n (StableSystem.obj A.obj n))
    [IsIso (i.app (StableSystem.obj A.obj n))] : η.app A = θ.app A := by
  have hM := livesOnPart_of_isSatakeModule hsat
  have key : (η.app A).hom ∘ₗ cohomologyLevel γ A hn = (θ.app A).hom ∘ₗ cohomologyLevel γ A hn :=
    DirectSum.linearMap_ext k fun e => LinearMap.ext fun v => by
      obtain ⟨u, hu, h₁⟩ := hη A n hn hsat e v
      obtain ⟨u', hu', h₂⟩ := hθ A n hn hsat e v
      rw [levelClass_eq_comp] at h₁ h₂
      have hu'' : Paired.IsCupProduct (x n) v u' :=
        hu'.trans (closedCup_eq_of_restriction_eq (M := StableSystem.obj A.obj n) hZ' i (x n) (y n)
          hxy v).symm
      rw [(existsUnique_isCupProduct hM.1 hM.2 (x n) v).unique hu hu''] at h₁
      exact h₁.trans h₂.symm
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨w, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A hn).2 z
  exact LinearMap.congr_fun key w

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

set_option maxHeartbeats 1000000 in
-- the classes of the levels are compared by unfolding
include hγ hG in
/-- **One class acts on finitely many `IC_μ` of different classes as chosen classes do**, when
pushing extensions to higher levels is injective. -/
theorem exists_mem_grassmannianCohomology_app_eq (hinj : ∀ n, CupTransfer.IsPushInjective γ a n)
    {ι : Type*} [Finite ι] (μ : ι → X →+ ℤ) (hμ : ∀ i, P.IsDominant (μ i))
    (hclass : ∀ i j, μ i - μ j ∈ AddSubgroup.closure P.positiveCoroots → i = j)
    (A : ι → ρ.SatakeCategory P) (hA : ∀ i, ρ.IsIntersectionCohomologySystem P (μ i) (A i))
    (y : ι → Paired.LevelClasses ρ a) :
    ∃ z ∈ Paired.grassmannianCohomology ρ γ a, ∀ i η η',
      Paired.IsActionOf ρ γ P z η → Paired.IsActionOf ρ γ P (y i) η' → η.app (A i) =
          η'.app (A i) := by
  cases nonempty_fintype ι
  choose L hL using fun i => exists_forall_isSatakeModule_obj (A i)
  choose M hM using hA
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, L i ≤ N ∧ M i ≤ N :=
    ⟨Finset.univ.sup L + Finset.univ.sup M, fun i =>
      ⟨le_add_right (Finset.le_sup (Finset.mem_univ i)),
        le_add_left (Finset.le_sup (Finset.mem_univ i))⟩⟩
  have hne : ∀ i, (ρ.schubertPoints P N (μ i)).Nonempty := fun i =>
    (ρ.schubertPoints_nonempty_iff P).2 (hM i N (hN i).2).1
  have hsub : ∀ i, closure (ρ.schubertPoints P N (μ i)) ⊆ grassmannianPart ρ N := fun i =>
    schubertVariety_subset_grassmannianPart ρ P N (μ i)
  choose r hr using fun i => exists_natural_closedRestriction
    (R := differentialOperatorSheaf (ρ.latticeAmbient N k)) (isClosed_grassmannianPart ρ N)
    (isClosed_closure (s := ρ.schubertPoints P N (μ i))) (hsub i)
  have hiso : ∀ i, IsIso ((r i).app (StableSystem.obj (A i).obj N)) := fun i => by
    refine isIso_app_of_isCanonical (hsub i) (fun x hx => ?_) (hr i _)
    refine Semipurity.isZero_stalkAb_of_isZeroOn (hM i N (hN i).2).2.isZeroOn ?_
    show x ∈ (closure (ρ.schubertCell P N (μ i)))ᶜ
    rw [ρ.closure_schubertCell hG P (hμ i)]
    exact hx
  obtain ⟨c, hc⟩ := exists_classes_restr_schubertVarieties hG P ρ μ hμ hne
    (fun i j l => eq_of_mem_closure_arcOrbit hG μ hμ hclass) r (fun i m => hr i _)
    (fun i m => ((SupportDual.equivariantMap (k := k)
      (structureModuleOfDim (ρ.latticeAmbient N k) m) (r i) m ((a : ℤ) - m)).app
        (structureModuleOfDim (ρ.latticeAmbient N k) m)).hom (y i N m))
  obtain ⟨z, hz, hzN⟩ := CupTransfer.exists_mem_grassmannianCohomology_eq hγ N
    (fun n _ => hinj n) c
  refine ⟨z, hz, fun i η η' hη hη' => ?_⟩
  have := hiso i
  refine hη.app_eq_of_restriction_eq hγ hη' (isClosed_closure) (r i) (fun m b => ?_) (A i)
    (hL i N (hN i).1).1 (hL i N (hN i).1).2
  rw [hzN]
  exact hc i m b

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P} {β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule}

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
include hγ hG in
/-- **On vectors of finitely many representations whose objects are `IC_μ` of different classes,
the values of classes are taken by one class.** -/
theorem exists_split (hinj : ∀ n, CupTransfer.IsPushInjective γ a n) {Idx : Type v}
    (Q : Finset Idx) (V : Idx → FDComod k Hd) (v : ∀ q, V q) (μ : Idx → X →+ ℤ)
    (hμ : ∀ q, P.IsDominant (μ q))
    (hclass : ∀ q q', μ q - μ q' ∈ AddSubgroup.closure P.positiveCoroots → q = q')
    (hIC : ∀ q, ρ.IsIntersectionCohomologySystem P (μ q) (S.obj (V q)))
    (y : Idx → Paired.LevelClasses ρ a) :
    ∃ z ∈ Paired.grassmannianCohomology ρ γ a, ∀ q ∈ Q, ∀ η η',
      Paired.IsActionOf ρ γ P z η → Paired.IsActionOf ρ γ P (y q) η' →
        conjEnd _ β η (V q) (v q) = conjEnd _ β η' (V q) (v q) := by
  obtain ⟨A, hA⟩ : ∃ A : Q → ρ.SatakeCategory P, ∀ q : Q, S.obj (V q) = A q := ⟨_, fun _ => rfl⟩
  obtain ⟨z, hz, h⟩ := exists_mem_grassmannianCohomology_app_eq hγ hG hinj
    (fun q : Q => μ q) (fun q => hμ q) (fun q q' e => Subtype.ext (hclass _ _ e)) A
    (fun q => hA q ▸ hIC q) (fun q => y q)
  refine ⟨z, hz, fun q hq η η' hη hη' => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q' : Q, q'.1 = q := ⟨⟨q, hq⟩, rfl⟩
  exact conjEnd_apply_congr β ((hA q).symm ▸ h q η η' hη hη') (v q)

end SatakePackage.SatakeTheory

end
