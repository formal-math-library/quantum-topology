import Canon.Other.Proofs.Category.GradedModule
import Canon.Other.Proofs.Category.GradedProjective
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The graded module of a graded projective

An idempotent matrix of homogeneous entries cuts out a graded module: the row vectors that it
fixes, graded through the shifts of their entries.
-/

noncomputable section

open Matrix

namespace Canon.GradedProjective

universe u v

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜] (X : GradedProjective 𝒜)

lemma single_vecMul_mem [DecidableEq X.index] {n : ℤ} (i : X.index) {a : A}
    (ha : a ∈ 𝒜 (n - X.deg i)) :
    Pi.single i a ᵥ* X.idem ∈ X.rowModule.restrictScalars k ⊓ X.rowPiece n := by
  refine ⟨?_, fun j _ => ?_⟩
  · show (Pi.single i a ᵥ* X.idem) ᵥ* X.idem = Pi.single i a ᵥ* X.idem
    rw [vecMul_vecMul, X.idem_mul_idem]
  · have h := SetLike.GradedMul.mul_mem ha (X.idem_mem i j)
    rw [sub_add_sub_cancel] at h
    simpa [vecMul, dotProduct, Pi.single_apply] using h

lemma iSup_rowModule_inf_rowPiece (h : ⨆ n, 𝒜 n = ⊤) :
    ⨆ n, X.rowModule.restrictScalars k ⊓ X.rowPiece n = X.rowModule.restrictScalars k := by
  classical
  refine le_antisymm (iSup_le fun _ => inf_le_left) fun v hv => ?_
  have key (i : X.index) (a : A) :
      a • X.idem i ∈ ⨆ n, X.rowModule.restrictScalars k ⊓ X.rowPiece n := by
    rw [show a • X.idem i = Pi.single i a ᵥ* X.idem from (Matrix.single_vecMul X.idem i a).symm]
    have ha : a ∈ ⨆ n, 𝒜 n := by simp [h]
    refine Submodule.iSup_induction _ (motive := fun a => Pi.single i a ᵥ* X.idem ∈ _) ha
      (fun m b hb => Submodule.mem_iSup_of_mem (m + X.deg i)
        (X.single_vecMul_mem i (by rwa [add_sub_cancel_right]))) ?_ fun b c hb hc => ?_
    · simp
    · rw [Pi.single_add, add_vecMul]
      exact add_mem hb hc
  rw [← show v ᵥ* X.idem = v from hv, vecMul_eq_sum]
  exact sum_mem fun i _ => key i (v i)

/-- The graded module of a graded projective: the row vectors fixed by its idempotent, an entry of
index `i` raising degrees by `deg i`.


-/
def toGradedModule (h : DirectSum.IsInternal 𝒜) : GradedLeftModule.{u} 𝒜 where
  carrier := X.rowModule
  piece n := (X.rowPiece n).comap (X.rowModule.subtype.restrictScalars k)
  isInternal := by
    have hind := h.submodule_iSupIndep
    have htop := h.submodule_iSup_eq_top
    classical
    have key {M : Type u} [AddCommGroup M] [Module k M] (F : ℤ → Submodule k M)
        (hi : iSupIndep F) (ht : iSup F = ⊤) : DirectSum.IsInternal F :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
    convert key _ ?_ ?_ using 1
    · refine iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun x hn hne => ?_
      refine Subtype.ext (funext fun i => ?_)
      have hle : (⨆ (j) (_ : j ≠ n), (X.rowPiece j).comap (X.rowModule.subtype.restrictScalars k))
          ≤ (⨆ (j) (_ : j ≠ n - X.deg i), 𝒜 j).comap
            ((LinearMap.proj i).comp (X.rowModule.subtype.restrictScalars k)) :=
        iSup₂_le fun j hj y hy => Submodule.mem_iSup_of_mem (j - X.deg i)
          (Submodule.mem_iSup_of_mem (sub_left_injective.ne hj) (hy i trivial))
      exact (Submodule.disjoint_def.1 (hind (n - X.deg i)))
        _ (hn i trivial) (hle hne)
    · have hr : LinearMap.range (X.rowModule.subtype.restrictScalars k) =
          X.rowModule.restrictScalars k :=
        (LinearMap.range_restrictScalars _).trans (congrArg _ X.rowModule.range_subtype)
      refine Submodule.map_injective_of_injective
        (f := X.rowModule.subtype.restrictScalars k) Subtype.val_injective ?_
      rw [Submodule.map_iSup, Submodule.map_top]
      simp only [Submodule.map_comap_eq, hr]
      exact X.iSup_rowModule_inf_rowPiece htop
  smul_mem {i j a x} ha hx l _ := by
    have h' := SetLike.GradedMul.mul_mem ha (hx l trivial)
    rwa [← add_sub_assoc] at h'

/-- For finite algebras the modules of graded projectives are finite. -/
lemma finiteDimensional_toGradedModule (h : DirectSum.IsInternal 𝒜) [IsNoetherianRing k]
    [Module.Finite k A] : GradedLeftModule.finiteDimensional 𝒜 (X.toGradedModule h) :=
  Module.Finite.of_fg (IsNoetherian.noetherian (X.rowModule.restrictScalars k))

end Canon.GradedProjective
