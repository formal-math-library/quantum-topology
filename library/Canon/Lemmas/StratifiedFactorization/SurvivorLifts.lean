/-
Lifting morphisms of families of singular manifolds into families of manifolds with structures.
-/
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.StratifiedFactorization.MarkedFilling
import Canon.Lemmas.StratifiedFactorization.NestedFamilies
import Canon.Lemmas.StratifiedFactorization.TensorLift

/-!
# Lifts of morphisms into a family

A structure on a manifold restricts along embeddings, and so does a map to a manifold.  So a
morphism of families of singular manifolds into the family of a given object lifts, when it sends
every member: a member that is left out would need a structure of its own.  In higher degrees the
members that live up to the vertex before the last have to live up to the last.

## Main definitions and results

* `BManifold.LiftsSurvivors`: the horns at the last vertex that have fillers.
* `BManifold.liftsSurvivors_toFamilies`, `BManifold.liftsSurvivors_over`: the families of
  `B`-manifolds, and the operad over a `B`-manifold.
* `BManifold.LiftsSurvivors.exists_edge`, `BManifold.LiftsSurvivors.exists_two_simplex`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Topology.SnglrFam

noncomputable section

namespace BManifold

/-- Horns at the last vertex have fillers over the simplices of families in which the members that
live up to the vertex before the last live up to the last. -/
def LiftsSurvivors {K : SSet.{1}} (q : K ⟶ snglrTensorNerve) : Prop :=
  ∀ (n : ℕ) (t : snglrTensorNerve _⦋n + 1⦌),
    (∀ j, indexMap t (a := ⟨0⟩) (b := ⟨(Fin.last n).castSucc⟩) (Fin.zero_le _) j ≠ none →
      indexMap t (a := ⟨0⟩) (b := ⟨Fin.last _⟩) (Fin.zero_le _) j ≠ none) →
    ∀ σ₀ : (Λ[n + 1, Fin.last _] : SSet.{1}) ⟶ K,
      σ₀ ≫ q = Λ[n + 1, Fin.last _].ι ≫ SSet.yonedaEquiv.symm t →
      ∃ σ : Δ[n + 1] ⟶ K, Λ[n + 1, Fin.last _].ι ≫ σ = σ₀ ∧ σ ≫ q = SSet.yonedaEquiv.symm t

/-- Families of objects that lie over singular manifolds by a right fibration lift survivors. -/
theorem liftsSurvivors_toBase {E : SSet.{1}} {f : E ⟶ snglrNerve} (hf : IsRightFibration f) :
    LiftsSurvivors (alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member f) :=
  fun n t ht σ₀ h => by
    obtain ⟨σ, hσ, hσ'⟩ := exists_hornFiller Fin.last_pos (hf n _ Fin.last_pos) t
      (Fin.castSucc_lt_last _).ne ht σ₀ h
    exact ⟨σ, hσ', hσ⟩

variable {B : CategoryOfBasics} [Quasicategory snglrNerve]

/-- The families of `B`-manifolds lift survivors. -/
theorem liftsSurvivors_toFamilies : LiftsSurvivors (toFamilies B ⊤) :=
  liftsSurvivors_toBase (forgetOn_isRightFibration B ⊤)

variable (X : BManifold B)

/-- Objects over `X` lie over singular manifolds by a right fibration. -/
theorem isRightFibration_slice : IsRightFibration (sliceToOn X ≫ forgetOn B ⊤) := by
  have := (forget_isRightFibration B).innerFibration
  have : Quasicategory (mfld B) := quasicategory_of_innerFibration (forget B)
  intro n i hi σ₀ τ h
  obtain ⟨σ, hσ, hσ'⟩ := forgetOn_isRightFibration B ⊤ n i hi (σ₀ ≫ sliceToOn X) τ
    ((Category.assoc _ _ _).trans h)
  have hs : ∀ z : (mfld B) _⦋0⦌, IsRightFibration (altSliceOver.forget (SSet.const z : Δ[0] ⟶ _)) :=
    fun z => yonedaEquiv_symm_zero z ▸
      (LiftsHomotopiesFromOne.altSliceOver_forget z).isRightFibration
  obtain ⟨ρ, hρ, hρ'⟩ := hs X n i hi σ₀ (σ ≫ Subcomplex.ι _) (by
    rw [reassoc_of% hσ]
    rfl)
  have hρσ : ρ ≫ sliceToOn X = σ := (cancel_mono (Subcomplex.ι _)).1 hρ'
  exact ⟨ρ, hρ, by rw [← Category.assoc, hρσ, hσ']⟩

/-- The operad over `X` lifts survivors. -/
theorem liftsSurvivors_over : LiftsSurvivors (MfldOver.toMfld X ≫ toFamilies B ⊤) :=
  fun n t ht σ₀ h => by
    let i := mfldOverIso X
    have hi : i.hom ≫ alongMembers.toBase _ _ _ = MfldOver.toMfld X ≫ toFamilies B ⊤ := rfl
    obtain ⟨σ, hσ, hσ'⟩ := liftsSurvivors_toBase (isRightFibration_slice X) n t ht (σ₀ ≫ i.hom)
      ((Category.assoc _ _ _).trans h)
    refine ⟨σ ≫ i.inv, ?_, ?_⟩
    · rw [reassoc_of% hσ, i.hom_inv_id, Category.comp_id]
    · rw [← hi, Category.assoc, i.inv_hom_id_assoc, hσ']

omit [Quasicategory snglrNerve]

variable {K : SSet.{1}} {q : K ⟶ snglrTensorNerve}

/-- A morphism into the family of an object that sends every member lifts to an edge. -/
theorem LiftsSurvivors.exists_edge (hq : LiftsSurvivors q) (y : K _⦋0⦌) (t : snglrTensorNerve _⦋1⦌)
    (ht : ∀ j, indexMap t (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) j ≠ none)
    (h : snglrTensorNerve.δ 0 t = q.app _ y) :
    ∃ e : K _⦋1⦌, K.δ 0 e = y ∧ q.app _ e = t := by
  have hc (z : (Δ[1] : SSet.{1}) _⦋0⦌) (hz : z = SSet.stdSimplex.obj₀Equiv.symm 1) :
      (SSet.yonedaEquiv.symm t).app _ z = snglrTensorNerve.δ 0 t := by
    subst hz
    refine congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => snglrTensorNerve.map θ.op t) ?_
    ext i
    fin_cases i
    rfl
  obtain ⟨σ, hσ, hσ'⟩ := hq 0 t (fun j _ => ht j) (SSet.const y) (by
    change _ = (Λ[1, 1] : (Δ[1] : SSet.{1}).Subcomplex).ι ≫ _
    rw [horn_one_one_ι, SSet.const_comp, SSet.const_comp, hc _ rfl, h])
  refine ⟨SSet.yonedaEquiv σ, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 2) 0 (by decide), Category.assoc]
    refine (congrArg (fun φ => SSet.yonedaEquiv (_ ≫ φ)) hσ).trans ?_
    rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, hσ', Equiv.apply_symm_apply]

/-- Two edges into one object lie in a triangle over each triangle of families in which the members
that live up to the second vertex live up to the third. -/
theorem LiftsSurvivors.exists_two_simplex (hq : LiftsSurvivors q) (e h : K _⦋1⦌)
    (hs : K.δ 0 h = K.δ 0 e) (t : snglrTensorNerve _⦋2⦌)
    (ht : ∀ j, indexMap t (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) j ≠ none →
      indexMap t (a := ⟨0⟩) (b := ⟨2⟩) (Fin.zero_le _) j ≠ none)
    (h₀ : snglrTensorNerve.δ 0 t = q.app _ e) (h₁ : snglrTensorNerve.δ 1 t = q.app _ h) :
    ∃ σ : K _⦋2⦌, K.δ 0 σ = e ∧ K.δ 1 σ = h ∧ q.app _ σ = t := by
  have w : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm h =
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hs]
  have hd₁ := horn₂₂.isPushout.inl_desc _ _ w
  have hd₀ := horn₂₂.isPushout.inr_desc _ _ w
  obtain ⟨σ, hσ, hσ'⟩ := hq 1 t ht (horn₂₂.isPushout.desc _ _ w) (by
    apply horn₂₂.isPushout.hom_ext
    · rw [reassoc_of% hd₁, SSet.yonedaEquiv_symm_comp, ← h₁]
      exact (stdSimplex.δ_comp_yonedaEquiv_symm t 1).symm.trans
        (horn.ι_ι_assoc (2 : Fin 3) 1 (by decide) _).symm
    · rw [reassoc_of% hd₀, SSet.yonedaEquiv_symm_comp, ← h₀]
      exact (stdSimplex.δ_comp_yonedaEquiv_symm t 0).symm.trans
        (horn.ι_ι_assoc (2 : Fin 3) 0 (by decide) _).symm)
  refine ⟨SSet.yonedaEquiv σ, ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (2 : Fin 3) 0 (by decide), Category.assoc]
    refine (congrArg (fun φ => SSet.yonedaEquiv (_ ≫ φ)) hσ).trans ?_
    rw [hd₀, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (2 : Fin 3) 1 (by decide), Category.assoc]
    refine (congrArg (fun φ => SSet.yonedaEquiv (_ ≫ φ)) hσ).trans ?_
    rw [hd₁, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, hσ', Equiv.apply_symm_apply]

end BManifold
