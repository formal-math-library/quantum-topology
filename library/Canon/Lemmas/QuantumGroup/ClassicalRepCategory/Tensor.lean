/-
The representations of a connected reductive group form a rigid tensor category in `Pr_c`.
-/
import Canon.CategoryTheory.Monoidal.Module.Rigid
import Canon.Lemmas.PrTensor.CommAlgebra
import Canon.Lemmas.QuantumGroup.ClassicalRepCategory.Compact
import Canon.Lemmas.QuantumGroup.ClassicalRepCategory.Dual

/-!
# `Rep(G)` as a rigid tensor category

* `preservesColimits_tensorLeft`, `preservesColimits_tensorRight`: tensor products preserve
  colimits.
* `lfpCat G k`: the category `Rep(G)` as an object of `Pr_c`, the compactly generated presentable
  `k`-linear categories.
* `isTensorCategory_lfpCat`, `isRigid_lfpCat`: it is a rigid tensor category in `Pr_c`.

These are, with `exists_abelian` of the file `Abelian`, the hypotheses on the coefficients of
`GluingPattern.nonempty_iso_internalEnd_algebra`.
-/

universe u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace QuantumGroup.ClassicalRep

variable {I : Type u} [Fintype I] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] [CharZero k]

/-- An endofunctor of `Rep(G)` preserves colimits if it does so on the underlying vector spaces. -/
theorem preservesColimits_of_forget {F : ClassicalRep G k ⥤ ClassicalRep G k}
    {T : ModuleCat.{u} k ⥤ ModuleCat.{u} k} [PreservesColimitsOfSize.{u, u} T]
    (e : forget ⋙ T ≅ F ⋙ forget) : PreservesColimitsOfSize.{u, u} F := by
  have := preservesColimits_forget G k
  have : PreservesColimitsOfSize.{u, u} (F ⋙ forget) := preservesColimits_of_natIso e
  exact ⟨fun {_ _} => ⟨fun {K} => ⟨fun {s} hs => ⟨isColimitOfForget _
    (isColimitOfPreserves (F ⋙ forget) hs)⟩⟩⟩⟩

variable (X : ClassicalRep G k)

/-- Tensoring with an object on the left preserves colimits. -/
theorem preservesColimits_tensorLeft : PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
  have := PrTensorLemmas.preservesColimits_tensorLeft_moduleCat_commRing (forget.obj X)
  preservesColimits_of_forget (T := tensorLeft (forget.obj X))
    (NatIso.ofComponents fun _ => Iso.refl _)

/-- Tensoring with an object on the right preserves colimits. -/
theorem preservesColimits_tensorRight : PreservesColimitsOfSize.{u, u} (tensorRight X) :=
  have := PrTensorLemmas.preservesColimits_tensorRight_moduleCat_commRing (forget.obj X)
  preservesColimits_of_forget (T := tensorRight (forget.obj X))
    (NatIso.ofComponents fun _ => Iso.refl _)

variable (G k) in
/-- The category `Rep(G)`, as a compactly generated presentable category over `k`. -/
@[reducible] def lfpCat : LFPCat.{u, u, u + 1} k :=
  @LFPCat.mk _ _ ⟨ClassicalRep G k⟩ (isLocallyFinitelyPresentable G k)

variable (G k) in
/-- **`Rep(G)` is a tensor category in `Pr_c`.** -/
theorem isTensorCategory_lfpCat :
    @LFPCat.IsTensorCategory k _ (lfpCat G k) inferInstance where
  isBilinearCocontinuous_tensor :=
    ⟨fun X => ⟨(inferInstance : (tensorLeft (X : ClassicalRep G k)).Additive),
        (inferInstance : (tensorLeft (X : ClassicalRep G k)).Linear k),
        preservesColimits_tensorLeft X⟩,
      fun Y => ⟨(inferInstance : (tensorRight (Y : ClassicalRep G k)).Additive),
        (inferInstance : (tensorRight (Y : ClassicalRep G k)).Linear k),
        preservesColimits_tensorRight Y⟩⟩
  isFinitelyPresentable_tensorUnit := (isFinitelyPresentable_iff_finite _).2
    (inferInstanceAs (Module.Finite k k))
  isFinitelyPresentable_tensorObj {X Y} hX hY := by
    have := (isFinitelyPresentable_iff_finite (X : ClassicalRep G k)).1 hX
    have := (isFinitelyPresentable_iff_finite (Y : ClassicalRep G k)).1 hY
    exact (isFinitelyPresentable_iff_finite ((X : ClassicalRep G k) ⊗ (Y : ClassicalRep G k))).2
      (Module.Finite.tensorProduct k X.V Y.V)

variable (G k) in
/-- **`Rep(G)` is a rigid tensor category**: the compact objects have duals on both sides. -/
theorem isRigid_lfpCat :
    @LFPCat.IsRigid k _ (lfpCat G k) inferInstance (isTensorCategory_lfpCat G k) :=
  fun X hX => by
    have := (isFinitelyPresentable_iff_finite (X : ClassicalRep G k)).1 hX
    exact ⟨⟨X.dual, ⟨X.exactPairing⟩⟩, X.dual, ⟨X.exactPairing'⟩⟩

end QuantumGroup.ClassicalRep

end
