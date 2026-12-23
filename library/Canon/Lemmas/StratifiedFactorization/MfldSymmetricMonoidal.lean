/-
Manifolds with a structure form a symmetric monoidal `∞`-category under disjoint union.
-/
import Canon.Lemmas.InfinityCat.RightFibrationSpheres
import Canon.Lemmas.StratifiedFactorization.ExhaustiveEdge
import Canon.Lemmas.StratifiedFactorization.MarkedFilling
import Canon.Lemmas.StratifiedFactorization.MemberCoCartesian
import Canon.Lemmas.Topology.Conical.FamilySegal

/-!
# `Mfld(B)` under disjoint union is symmetric monoidal

When singular manifolds form an `∞`-category and the spaces of embeddings of families are Kan
complexes, the families of manifolds with structures are an inner fibration over pointed finite
sets, the disjoint unions with the inclusions are coCartesian lifts, and a family is determined by
its members.

## Main results

* `BManifold.exists_exhaustive_lift`
* `BManifold.innerFibration_mfldTensor_proj`
* `BManifold.isSymmetricMonoidal_mfldTensor`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Topology InfinityCat
  Topology.SnglrFam

noncomputable section

namespace BManifold

/-- The inclusions in the disjoint unions meet every point. -/
theorem isExhaustive_pushHom (X : SnglrFam) {l : ℕ} (α : Fin X.card → Option (Fin l)) :
    IsExhaustive (pushHom X α) := fun q => by
  obtain ⟨j, i, x⟩ := q
  exact ⟨⟨i.1, x⟩, i.2, rfl⟩

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  [IsManifoldProperty P] [Quasicategory snglrNerve]

/-- Maps of index sets lift to exhaustive edges of families of manifolds with structures. -/
theorem exists_exhaustive_lift (x : (mfldTensor B P) _⦋0⦌) (f : NFin.{1} _⦋1⦌)
    (hf : NFin.δ 1 f = (mfldTensor.proj B P).app _ x) :
    ∃ e : (mfldTensor B P) _⦋1⦌, (mfldTensor B P).δ 1 e = x ∧ (mfldTensor.proj B P).app _ e = f ∧
      IsExhaustive (edgeHom e.base) := by
  obtain ⟨X, hX⟩ : ∃ X : SnglrFam, (toFamilies B P).app _ x = famVertex X := ⟨_, eq_ofNerve_mk₀ _⟩
  have hf' : NFin.δ 1 f = NFin.pt X.card :=
    hf.trans ((congrArg (snglrTensorNerve.proj.app _) hX).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  let e : snglrTensorNerve _⦋1⦌ :=
    (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ (pushHom X α))
  have he : IsExhaustive (edgeHom e) := isExhaustive_pushHom X α
  have h01 : (nerve SnglrFam).δ (1 : Fin 2) (ComposableArrows.mk₁ (pushHom X α)) =
      ComposableArrows.mk₀ X := ComposableArrows.ext₀ rfl
  have he₁ : snglrTensorNerve.δ 1 e = (toFamilies B P).app _ x :=
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 1 _).symm.trans
      (congrArg _ h01)).trans hX.symm
  obtain ⟨e', h₁, h₂⟩ := exists_lift_of_isExhaustiveEdge x e
    (isExhaustiveEdge_of_isExhaustive he) he₁
  refine ⟨e', h₁, ?_, (show e'.base = e from h₂) ▸ he⟩
  exact (congrArg (snglrTensorNerve.proj.app _) h₂).trans
    (CoherentNerve.toNerveApp_ofNerve_mk₁ _ (pushHom X α))

variable (B P) [∀ X Y : SnglrFam, KanComplex (sHom X Y)]

/-- Families of manifolds with structures are an inner fibration over pointed finite sets. -/
theorem innerFibration_mfldTensor_proj : InnerFibration (mfldTensor.proj B P) := by
  have : Quasicategory snglrTensorNerve :=
    inferInstanceAs (Quasicategory (SimplicialNerve SnglrFam))
  have h : InnerFibration snglrTensorNerve.proj :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
  have := (forgetOn_isRightFibration B P).innerFibration
  exact ⟨innerFibrations.comp_mem _ _ (innerFibration_toBase (forgetOn B P)).mem h.mem⟩

/-- Maps of index sets lift coCartesianly to families of manifolds with structures. -/
theorem isCoCartesianFibration_mfldTensor : IsCoCartesianFibration (mfldTensor.proj B P) := by
  refine ⟨innerFibration_mfldTensor_proj B P, fun x f hf => ?_⟩
  obtain ⟨e, h₁, h₂, he⟩ := exists_exhaustive_lift x f hf
  exact ⟨e, h₁, h₂, isCoCartesianEdge_of_isExhaustive e he⟩

/-- Manifolds with a structure under disjoint union are a symmetric monoidal `∞`-category. -/
theorem isSymmetricMonoidal_mfldTensor : IsSymmetricMonoidal (mfldTensor.proj B P) :=
  have := (forgetOn_isRightFibration B P).innerFibration
  have : InnerFibration (familyProj (forgetOn B P)) := innerFibration_mfldTensor_proj B P
  ⟨isCoCartesianFibration_mfldTensor B P, fun m =>
    segal_familyProj (forgetOn B P) m (isCoCartesianEdge_familyTransformation (forgetOn B P) m)⟩

end BManifold
