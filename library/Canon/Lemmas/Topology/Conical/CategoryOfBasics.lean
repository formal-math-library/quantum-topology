/-
Examples of basics and of categories of basics.
-/
import Canon.Topology.Stratified.Entrance
import Canon.Lemmas.Topology.Conical.NerveEdge
import Canon.Lemmas.Topology.Conical.GlobalChart

/-!
# Examples of categories of basics

The point, the line and the line stratified at a point are basics; all basics, and those with one
stratum, form categories of basics.
-/

namespace EntranceSanity

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Topology
open OpenPartialHomeomorph Topology.ConicalLevel
open scoped NNReal

/-- The line. -/
def line : BscInfty :=
  ⟨Conical.euclidean 1,
    let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_euclidean 1; ⟨φ, hφ, h⟩⟩

/-- The point. -/
def point : BscInfty :=
  ⟨Conical.euclidean 0,
    let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_euclidean 0; ⟨φ, hφ, h⟩⟩

/-- The line stratified at a point. -/
def stratifiedLine : BscInfty :=
  ⟨Conical.coneFiniteSet Bool,
    let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_coneFiniteSet Bool; ⟨φ, hφ, h⟩⟩

/-- The line stratified at a point has two strata. -/
theorem not_subsingleton_stratifiedLine :
    ¬ (Set.range (Conical.coneFiniteSet Bool).toStratifiedSpace.strat).Subsingleton := fun h => by
  have h' := h ⟨(OpenCone.apex : OpenCone Bool), rfl⟩ ⟨OpenCone.mk 1 true, rfl⟩
  change WithUpper.toUpper _ = (if (1 : ℝ≥0) = 0 then _ else _) at h'
  rw [if_neg one_ne_zero] at h'
  simp at h'

/-- A Euclidean space has one stratum. -/
theorem subsingleton_euclidean (n : ℕ) :
    (Set.range (Conical.euclidean n).toStratifiedSpace.strat).Subsingleton := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rfl

/-- All basics form a category of basics. -/
def allBasics : CategoryOfBasics where
  carrier := bscNerve
  toBsc := 𝟙 _
  isRightFibration _ _ _ σ₀ τ h := ⟨τ, by simpa using h.symm, Category.comp_id _⟩

/-- The smooth basics, those with one stratum, form a category of basics. -/
def smoothBasics : CategoryOfBasics where
  carrier := (InfinityCat.fullSubcomplex bscNerve
    {v | (Set.range (bscNerve.space v).toStratifiedSpace.strat).Subsingleton} : bscNerve.Subcomplex)
  toBsc := SSet.Subcomplex.ι _
  isRightFibration n i hi σ₀ τ h := by
    let A : bscNerve.Subcomplex := InfinityCat.fullSubcomplex bscNerve
      {v | (Set.range (bscNerve.space v).toStratifiedSpace.strat).Subsingleton}
    have hlast : SSet.yonedaEquiv τ ∈ A.obj (op ⦋n + 1⦌) := by
      intro v
      let w : ⦋0⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.const _ _ (Fin.last (n + 1))
      obtain ⟨f, hf⟩ := bscNerve.nonempty_hom (SSet.yonedaEquiv τ) (v := v) (w := w)
        (Fin.le_last _)
      refine subsingleton_range_strat_of_isBasic ((bscNerve.map v.op (SSet.yonedaEquiv τ)).obj ⟨⟨0⟩⟩).2 hf ?_
      have hw : SSet.stdSimplex.objEquiv.symm w ∈ (SSet.horn (n + 1) i).obj (op ⦋0⦌) := by
        rw [SSet.mem_horn_iff_notMem_range]
        refine ⟨0, hi.ne, ?_⟩
        rintro ⟨a, ha⟩
        exact (Fin.last_pos (n := n)).ne' ha
      have hmem := (σ₀.app (op ⦋0⦌) ⟨_, hw⟩).2 (𝟙 _)
      rw [show bscNerve.map w.op (SSet.yonedaEquiv τ) = (σ₀.app (op ⦋0⦌) ⟨_, hw⟩).1 from ?_]
      · simpa using hmem
      rw [SSet.yonedaEquiv_naturality w τ]
      have h' := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) ⟨_, hw⟩
      exact (h'.trans rfl).symm
    refine ⟨SSet.Subcomplex.lift τ ?_, ?_, SSet.Subcomplex.lift_ι _ _⟩
    · rintro m _ ⟨x, rfl⟩
      intro v
      have := hlast (v ≫ SSet.stdSimplex.objEquiv x)
      rwa [show bscNerve.map v.op (τ.app m x) =
        bscNerve.map (v ≫ SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv τ) from ?_]
      rw [← NatTrans.naturality_apply, SSet.yonedaEquiv_naturality]
      rfl
    · rw [← cancel_mono (SSet.Subcomplex.ι A), Category.assoc]
      exact (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans h.symm

end

end EntranceSanity
