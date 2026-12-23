/-
Disks form a symmetric monoidal `∞`-category under disjoint union.
-/
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.PiLift
import Canon.Lemmas.StratifiedFactorization.DiskUnion

/-!
# `Disk(B)` under disjoint union is symmetric monoidal

The disjoint unions of disks give coCartesian lifts inside `Disk(B)`, the members of a family of
disks are disks, and so the inclusion of disks is a symmetric monoidal functor.

## Main results

* `BManifold.isSymmetricMonoidal_diskProj`
* `BManifold.isSymMonFunctor_diskι`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SimplicialCategory SSet Topology InfinityCat
open Topology.SnglrFam (mem_of_isOverPt)

noncomputable section

namespace BManifold

/-- A cylinder has its vertices in a set if its two ends do. -/
theorem range_le_fullSubcomplex_of_ends {K X : SSet.{1}} {P : Set (X _⦋0⦌)}
    (h : K ⊗ Δ[1] ⟶ X) (h₀ : ∀ x, (ι₀ ≫ h).app _ x ∈ P) (h₁ : ∀ x, (ι₁ ≫ h).app _ x ∈ P) :
    Subcomplex.range h ≤ InfinityCat.fullSubcomplex X P :=
  range_le_fullSubcomplex h fun y => by
    obtain ⟨x, t⟩ := y
    obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    match b with
    | 0 => exact h₀ x
    | 1 => exact h₁ x

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop)
  [IsManifoldProperty P] [Quasicategory snglrNerve] [∀ X Y : SnglrFam, KanComplex (sHom X Y)]

/-- Maps of index sets lift coCartesianly to families of disks. -/
theorem isCoCartesianFibration_diskProj : IsCoCartesianFibration (Disk.proj B P) := by
  refine ⟨⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι (diskFamilies B P)).mem
    (innerFibration_mfldTensor_proj B P).mem⟩, fun x f hf => ?_⟩
  obtain ⟨e, he₁, he₂, hce, he₀⟩ := exists_coCartesian_lift_diskFamilies B P x.1 f hf
    ((vertex_mem_fullSubcomplex_iff _).1 x.2)
  exact ⟨⟨e, mem_fullSubcomplex_of_edge (Edge.mk' e)
    (he₁ ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2) he₀⟩, Subtype.ext he₁, he₂,
    isCoCartesianEdge_fullSubcomplex_ι_comp _ (diskFamilies B P) _ hce⟩

/-- An edge that is coCartesian among families of disks is coCartesian among all families. -/
theorem isCoCartesianEdge_of_disk {e : (Disk B P : SSet.{1}) _⦋1⦌}
    (he : IsCoCartesianEdge (Disk.proj B P) e) : IsCoCartesianEdge (mfldTensor.proj B P) e.1 := by
  let π := mfldTensor.proj B P
  have := innerFibration_mfldTensor_proj B P
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have hp := isCoCartesianFibration_diskProj B P
  have := hp.1
  obtain ⟨e₀, hsrc, he₀, hce, htgt⟩ := exists_coCartesian_lift_diskFamilies B P
    ((mfldTensor B P).δ 1 e.1) (π.app _ e.1) (δ_naturality_apply π 1 _).symm
    ((vertex_mem_fullSubcomplex_iff _).1 ((Disk B P : SSet.{1}).δ 1 e).2)
  have hx : (mfldTensor B P).δ 1 e₀ ∈ diskFamilies B P :=
    hsrc ▸ (vertex_mem_fullSubcomplex_iff _).1 ((Disk B P : SSet.{1}).δ 1 e).2
  let e' : (Disk B P : SSet.{1}) _⦋1⦌ := ⟨e₀, mem_fullSubcomplex_of_edge (Edge.mk' e₀) hx htgt⟩
  obtain ⟨σ, h₂, h₁, hσ⟩ := (isCoCartesianEdge_fullSubcomplex_ι_comp π (diskFamilies B P) e'
      hce).exists_two_simplex e (Subtype.ext hsrc.symm) (NFin.σ 1 (π.app _ e₀))
    (δ_comp_σ_succ_apply (i := 1) _) ((δ_comp_σ_self_apply (i := 1) _).trans he₀)
  have hr : IsCoCartesianEdge (Disk.proj B P) ((Disk B P : SSet.{1}).δ 0 σ) :=
    Straightening.isCoCartesianEdge_second hp σ
      (h₂.symm ▸ isCoCartesianEdge_fullSubcomplex_ι_comp π (diskFamilies B P) e' hce) (h₁.symm ▸ he)
  obtain ⟨I⟩ := hr.invStruct_of_degenerate (s := NFin.δ 0 (π.app _ e₀))
    ((SSet.δ_naturality_apply (Disk.proj B P) 0 σ).trans ((congrArg (NFin.δ 0) hσ).trans
      (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _)))
  rw [show e.1 = (mfldTensor B P).δ 1 σ.1 from (congrArg Subtype.val h₁).symm]
  refine IsCoCartesianEdge.long_of_triangle (innerFibration_mfldTensor_proj B P) σ.1
    (by rw [show (mfldTensor B P).δ 2 σ.1 = e₀ from congrArg Subtype.val h₂]; exact hce) ?_
  exact isCoCartesianEdge_of_invStruct π ⟨(I.map (Disk B P).ι).ofEq rfl⟩

/-- A family of disks is determined by its members, which are disks. -/
theorem segal_diskProj (m : ℕ) :
    ∃ F : Fin m → ((fibre (Disk.proj B P) (NFin.pt m) : SSet.{1}) ⟶
        fibre (Disk.proj B P) (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor (Disk.proj B P) (NFin.rho m i) (F i)) ∧
        IsEquivalence (Limits.Pi.lift F) := by
  let f := forgetOn B P
  have : InnerFibration f := (forgetOn_isRightFibration B P).innerFibration
  let j : ∀ k : ℕ, (fibre (Disk.proj B P) (NFin.pt k) : SSet.{1}) ⟶
      (fibre (familyProj f) (NFin.pt k) : SSet.{1}) := fun k =>
    fibreMap (q := familyProj f) (Disk B P).ι rfl (NFin.pt k)
  have hD : ∀ {k : ℕ} {d : SimplexCategoryᵒᵖ}
      (x : (fibre (Disk.proj B P) (NFin.pt k) : SSet.{1}).obj d),
      ((j k).app d x).1 ∈ (Disk B P).obj d := fun x => x.1.2
  have hmem : ∀ (i : Fin m) {d : SimplexCategoryᵒᵖ}
      (x : (fibre (Disk.proj B P) (NFin.pt m) : SSet.{1}).obj d),
      ((familyMember f m i).app d ((j m).app d x)).1 ∈ (Disk B P).obj d :=
    fun i _ x => (mem_disk_iff_familyMember _).1 (hD x) i
  let F₀ : ∀ i : Fin m, (fibre (Disk.proj B P) (NFin.pt m) : SSet.{1}) ⟶ (Disk B P : SSet.{1}) :=
    fun i => Subcomplex.lift (j m ≫ familyMember f m i ≫ (fibre _ _).ι) (by
      rintro d _ ⟨x, rfl⟩
      exact hmem i x)
  let F : Fin m → ((fibre (Disk.proj B P) (NFin.pt m) : SSet.{1}) ⟶
      fibre (Disk.proj B P) (NFin.pt 1)) := fun i =>
    Subcomplex.lift (F₀ i) (by
      rintro d _ ⟨x, rfl⟩
      exact ((familyMember f m i).app d ((j m).app d x)).2)
  refine ⟨F, fun i => ?_, ?_⟩
  · let h₀ := j m ▷ Δ[1] ≫ familyTransformation f m i
    have h₀₀ : ι₀ ≫ h₀ = j m ≫ (fibre (familyProj f) (NFin.pt m)).ι :=
      (ι₀_comp_assoc (j m) (familyTransformation f m i)).symm.trans
        (congrArg (j m ≫ ·) (ι₀_comp_familyTransformation f m i))
    have h₀₁ : ι₁ ≫ h₀ = j m ≫ familyMember f m i ≫ (fibre _ _).ι :=
      (ι₁_comp_assoc (j m) (familyTransformation f m i)).symm.trans
        (congrArg (j m ≫ ·) (ι₁_comp_familyTransformation f m i))
    have hrange : Subcomplex.range h₀ ≤ Disk B P := range_le_fullSubcomplex_of_ends h₀
      (fun x => by rw [h₀₀]; exact (vertex_mem_fullSubcomplex_iff _).1 (hD x))
      fun x => by rw [h₀₁]; exact (vertex_mem_fullSubcomplex_iff _).1 (hmem i x)
    refine ⟨Subcomplex.lift h₀ hrange, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
    · refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ mfldTensor.proj B P) (Subcomplex.lift_ι h₀ hrange))).trans ?_
      refine (Category.assoc (j m ▷ Δ[1]) (familyTransformation f m i) _).trans ?_
      refine (congrArg (j m ▷ Δ[1] ≫ ·) (familyTransformation_comp_proj f m i)).trans ?_
      rw [whiskerRight_snd_assoc]
    · refine isCoCartesianEdge_fullSubcomplex_ι_comp (mfldTensor.proj B P) (diskFamilies B P) _ ?_
      have hc := isCoCartesianEdge_familyTransformation f m i ((j m).app _ x)
      have he : lift (SSet.const x) (𝟙 Δ[1]) ≫ h₀ =
          lift (SSet.const ((j m).app _ x)) (𝟙 Δ[1]) ≫ familyTransformation f m i :=
        (lift_whiskerRight_assoc (SSet.const x) (𝟙 Δ[1]) (j m) (familyTransformation f m i)).trans
          (congrArg (fun c => lift c (𝟙 Δ[1]) ≫ familyTransformation f m i)
            (SSet.const_comp x (j m)))
      refine Set.mem_of_eq_of_mem (s := {e | IsCoCartesianEdge (mfldTensor.proj B P) e}) ?_ hc
      refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
      exact (Category.assoc _ _ _).trans
        ((congrArg (lift (SSet.const x) (𝟙 Δ[1]) ≫ ·) (Subcomplex.lift_ι h₀ hrange)).trans he)
    · refine (cancel_mono (Disk B P).ι).1 ((Category.assoc _ _ _).trans
        ((congrArg (ι₀ ≫ ·) (Subcomplex.lift_ι h₀ hrange)).trans (h₀₀.trans ?_)))
      rfl
    · refine (cancel_mono (Disk B P).ι).1 ((Category.assoc _ _ _).trans
        ((congrArg (ι₁ ≫ ·) (Subcomplex.lift_ι h₀ hrange)).trans (h₀₁.trans ?_)))
      rfl
  · have := (isCoCartesianFibration_diskProj B P).1
    have : ∀ k, Quasicategory (fibre (Disk.proj B P) (NFin.pt k) : SSet.{1}) :=
      fun _ => quasicategory_fibre _ _
    have : IsIso (Limits.Pi.lift F) := by
      refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) fun d z => ?_
      · exact Subtype.ext (Subtype.ext (eq_of_memberAt_eq
          (isOverPt_base f ((j m).app d x).2) (isOverPt_base f ((j m).app d y).2)
          fun i => congrArg (fun w => w.1.1) (h i)))
      · obtain ⟨w, hw, hwz⟩ := exists_memberAt_eq (fun i => (z i).1.1)
          fun i => isOverPt_base f (z i).2
        let w' : (fibre (mfldTensor.proj B P) (NFin.pt m) : SSet.{1}).obj d :=
          ⟨w, mem_of_isOverPt hw⟩
        have hwD : w ∈ (Disk B P).obj d := (mem_disk_iff_familyMember w').2 fun i =>
          Set.mem_of_eq_of_mem (hwz i) (z i).1.2
        exact ⟨⟨⟨w, hwD⟩, w'.2⟩, fun i => Subtype.ext (Subtype.ext (hwz i))⟩
    exact isEquivalence_of_isIso _

/-- Disks under disjoint union are a symmetric monoidal `∞`-category. -/
theorem isSymmetricMonoidal_diskProj : IsSymmetricMonoidal (Disk.proj B P) :=
  ⟨isCoCartesianFibration_diskProj B P, segal_diskProj B P⟩

/-- The inclusion of disks is a symmetric monoidal functor. -/
theorem isSymMonFunctor_diskι :
    IsSymMonFunctor (Disk.proj B P) (mfldTensor.proj B P) (Disk B P).ι :=
  ⟨rfl, fun _ he => isCoCartesianEdge_of_disk B P he⟩

end BManifold
