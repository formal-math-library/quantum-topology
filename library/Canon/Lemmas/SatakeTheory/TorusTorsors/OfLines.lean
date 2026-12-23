/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.TorsorOfLine
import Canon.Lemmas.SatakeTheory.TorusTorsors.Unique

/-!
# Torsors of a split torus with given lines

Line bundles, one for each member of a basis of the characters of a split torus, are the lines of
one torsor of the torus: it is glued from their changes of generators.

## Main results

* `AlgebraicGeometry.SplitTorus.exists_torsor_of_lines`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (exists_generatorTransition)
open scoped MonObj

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Finite ℤ M]
  {Y : Over (Spec (CommRingCat.of k))} {I : Type*} [Finite I] (b : Module.Basis I ℤ M)

include b

/-- **Line bundles for a basis of characters** are the lines of a torsor of the torus. -/
theorem exists_torsor_of_lines {N : I → Y.left.Modules} (hN : ∀ i, (N i).IsInvertible) :
    ∃ F : SchemeTorsor (scheme k M) Y,
      ∀ i, Nonempty (F.associatedBundle (FDComod.character k (b i)) ≅ N i) := by
  classical
  have := Fintype.ofFinite I
  let S : Y.left.Opens → Prop := fun V ↦ ∀ i, ∃ e : Γ(N i, V), (N i).IsGenerator e
  have hS : ∀ V' V, V' ≤ V → S V → S V' := fun V' V h hV i ↦
    let ⟨_, he⟩ := hV i
    ⟨_, he.res h⟩
  have hcov : ∀ x : Y.left, ∃ V, x ∈ V ∧ S V := fun x ↦ by
    choose V hV e he using fun i ↦ (hN i).exists_isGenerator x
    refine ⟨Finset.univ.inf V, ?_, fun i ↦ ⟨_, (he i).res (Finset.inf_le (Finset.mem_univ i))⟩⟩
    rw [← SetLike.mem_coe, Opens.coe_finset_inf]
    simpa using hV
  let e (i) {V} (hV : S V) : Γ(N i, V) := (hV i).choose
  have he (i) {V} (hV : S V) : (N i).IsGenerator (e i hV) := (hV i).choose_spec
  choose A hA hA₂ using fun i ↦
    exists_generatorTransition hS (fun {V} ↦ @e i V) (fun {V} ↦ @he i V)
  choose c hc using fun {V' V : Y.left.Opens} (h : V' ≤ V) (hV : S V) ↦
    exists_charFun_eq b (U := V') (r := fun i ↦ A i h hV) fun i ↦ Units.isUnit _
  have hincl {V' V : Y.left.Opens} (h : V' ≤ V) : openIncl h = openRes h :=
    openι_cancel (by rw [openIncl_ι, openRes_openι])
  obtain ⟨P, π, inst, hP, hflat, hsurj, hlfp, σ, hσ, hσc⟩ := exists_torsor_of_cocycle S hS hcov c
    fun h' h hV ↦ eq_of_charFun_eq b fun i ↦ by
      rw [map_mul, MonoidHom.mul_apply, hincl, charFun_openRes, hc, hc, hc, hA₂ i h' h hV]
  let F : SchemeTorsor (scheme k M) Y :=
    { tot := P
      proj := π
      action := GrpObj.RightAction.ofPoints RightActObj.act RightActObj.act_one RightActObj.act_mul
      act_proj := hP.w
      isPullback := hP
      flat := hflat
      surjective := hsurj
      locallyOfFinitePresentation := hlfp }
  refine ⟨F, fun i ↦ ?_⟩
  obtain ⟨φ, -⟩ := exists_iso_of_trivializingSections
    (U := fun V : {V : Y.left.Opens // S V} ↦ V.1)
    (e := fun V ↦ sectionFrame F (hσ V.2) (b i)) (f := fun V ↦ e i V.2)
    (fun x ↦ ⟨⟨_, (hcov x).choose_spec.2⟩, (hcov x).choose_spec.1⟩)
    (fun V ↦ isTrivializingSection_sectionFrame F (hσ V.2) (b i)) (fun V ↦ he i V.2)
    fun V W ↦ by
      obtain ⟨τ, hτ, -⟩ := F.existsUnique_translation
        (openRes (inf_le_left : V.1 ⊓ W.1 ≤ V.1) ≫ σ V.2)
        (openRes (inf_le_right : V.1 ⊓ W.1 ≤ W.1) ≫ σ W.2)
        (by rw [Category.assoc, Category.assoc, hσ, hσ, openRes_openι, openRes_openι])
      refine ⟨_, sectionRes_sectionFrame F (hσ V.2) (hσ W.2) hτ (b i), ?_⟩
      have h₁ := hσc (inf_le_left : V.1 ⊓ W.1 ≤ V.1) V.2
      have h₂ := hσc (inf_le_right : V.1 ⊓ W.1 ≤ W.1) W.2
      rw [hincl] at h₁ h₂
      have hτc : c (inf_le_left : V.1 ⊓ W.1 ≤ V.1) V.2 = τ * c inf_le_right W.2 :=
        (F.existsUnique_translation _ _ (by
          rw [Category.assoc, hσ, openRes_openι, hσ (hS _ _ inf_le_left V.2)])).unique h₁ <| by
            rw [F.action.act_mul]
            refine Eq.trans ?_ h₂
            exact congrArg (fun z ↦ lift z _ ≫ F.act) hτ
      have h₃ := congrArg (fun z ↦ charFun _ z (Multiplicative.ofAdd (b i))) hτc
      simp only [map_mul, MonoidHom.mul_apply, hc] at h₃
      refine (A i (inf_le_right : V.1 ⊓ W.1 ≤ W.1) W.2).isUnit.smul_left_cancel.1 ?_
      have h₄ := (hA i (inf_le_left : V.1 ⊓ W.1 ≤ V.1) V.2).symm.trans (hA i inf_le_right W.2)
      rw [h₃, mul_comm, mul_smul] at h₄
      exact h₄.symm
  exact ⟨φ⟩

end AlgebraicGeometry.SplitTorus
