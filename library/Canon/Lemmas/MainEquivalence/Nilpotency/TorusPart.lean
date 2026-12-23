import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootSpanned
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootTangent
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.MaximalTorus
import Canon.Lemmas.MainEquivalence.Nilpotency.TraceForm

/-!
# Semisimple parts and the torus of a big cell

The torus of a big cell of a reductive group is its own centraliser in the Lie algebra, so the
semisimple part of every element of the Lie algebra is conjugate into it.

## Main results

* `HopfAlgebra.CellDatum.mem_range_torusLieHom`: the centraliser of the torus.
* `HopfAlgebra.IsReductive.exists_tangentAdjoint_eq_add_commute`: a tangent vector over the ground
  field is conjugate to a sum of a diagonal matrix and a nilpotent one that commutes with it.
-/

noncomputable section

open Module Matrix

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]

/-- The linear form of a tangent vector of a torus. -/
theorem coe_torusTangent (T : H →ₐc[k] AddMonoidAlgebra k X) (c : X →+ k) :
    (torusTangent T c : H →ₗ[k] k) = PointDerivation.toForm k H (torusLie T c) := by
  refine LinearMap.ext fun f ↦ ?_
  have h := congrArg (fun g ↦ (Points.toAlgHom g f).snd) (tangentPoint_torusTangent T c)
  simp only [toAlgHom_tangentPoint, snd_tangentAlgHom] at h
  rw [h, toForm_torusLie]
  simp only [torusPoint, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply]
  change _ = characterForm c ((T : H →ₐ[k] AddMonoidAlgebra k X) f)
  induction (T : H →ₐ[k] AddMonoidAlgebra k X) f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, TrivSqZeroExt.snd_add, hp, hq]
  | single x r => simp [characterForm_single]

/-- The linear form of the tangent vector of a root. -/
theorem IsRootHom.coe_rootTangent {T : H →ₐc[k] AddMonoidAlgebra k X} {α : X}
    {u : H →ₐ[k] Polynomial k} (hu : IsRootHom (T : H →ₐ[k] AddMonoidAlgebra k X) α u) (f : H) :
    (hu.rootTangent k : H →ₗ[k] k) f = (u f).coeff 1 := by
  have h := congrArg (fun g ↦ (Points.toAlgHom g f).snd) (hu.tangentPoint_rootTangent (R := k))
  simp only [toAlgHom_tangentPoint, snd_tangentAlgHom] at h
  rw [h]
  simp only [rootPoint, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply]
  induction u f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, TrivSqZeroExt.snd_add, Polynomial.coeff_add, hp, hq]
  | monomial n r =>
    rcases n with - | - | n <;>
      simp [Polynomial.coeff_monomial, Polynomial.aeval_monomial, pow_succ,
        TrivSqZeroExt.algebraMap_eq_inl']

/-- The adjoint action is conjugation, for elements of the Lie algebra. -/
theorem WeightRep.map_toForm_lieAdjointRepresentation {n : ℕ} {T : H →ₐc[k] AddMonoidAlgebra k X}
    (V : WeightRep T n) (g : WithConv (H →ₐ[k] k)) (ξ : PointDerivation k H) :
    (Matrix.of V.c).map (PointDerivation.toForm k H (lieAdjointRepresentation k H g ξ)) =
      V.mat (toUnits g) * (Matrix.of V.c).map (PointDerivation.toForm k H ξ) *
        V.mat (toUnits g)⁻¹ := by
  have h (a b : WithConv (H →ₗ[k] k)) : (Matrix.of V.c).map (a * b).ofConv =
      (Matrix.of V.c).map a.ofConv * (Matrix.of V.c).map b.ofConv := by
    ext i j
    simp [LinearMap.convMul_apply, Matrix.mul_apply, V.isComatrix.1]
  have h1 := PointDerivation.toConv_toForm_adjoint g.ofConv ξ
  rw [lieAdjointRepresentation_apply]
  exact (congrArg (fun a ↦ (Matrix.of V.c).map a.ofConv) h1).trans (by rw [h, h])

variable [CharZero k] [Module.Finite ℤ X] {ι Y : Type*} [Finite ι] [AddCommGroup Y]
  {D : CellDatum k H ι X Y}

/-- **The torus of a big cell is its own centraliser** in the Lie algebra. -/
theorem CellDatum.mem_range_torusLieHom {ξ : PointDerivation k H}
    (hξ : ∀ l : X →+ k, ⁅torusLie D.torus l, ξ⁆ = 0) :
    ξ ∈ LinearMap.range (torusLieHom D.torus) := by
  have := Fintype.ofFinite ι
  have : IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have : IsTorsionFree ℤ X := inferInstance
  obtain ⟨⟨c, a⟩, h⟩ := (bigCellTangent_bijective (R := k) D.isRootHom D.lneg_nodup D.lpos_nodup
    D.mem_lneg_iff D.cell).2 ⟨PointDerivation.toForm k H ξ, PointDerivation.toForm_mul ξ⟩
  rw [bigCellTangent_apply] at h
  let e (i : ι) : PointDerivation k H := PointDerivation.mk ((D.isRootHom i).rootTangent k).1
    ((D.isRootHom i).rootTangent k).2
  have he (i) (l : X →+ k) : ⁅torusLie D.torus l, e i⁆ = l (D.P.root i) • e i :=
    (D.isRootHom i).lie_torusLie (fun f ↦ (D.isRootHom i).coe_rootTangent f) l
  have h' : ξ - torusLie D.torus c = ∑ i, a i • e i := by
    rw [sub_eq_iff_eq_add']
    refine PointDerivation.ext fun f ↦
      (LinearMap.congr_fun (congrArg Subtype.val h) f).symm.trans ?_
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, coe_torusTangent, map_add,
      map_sum, map_smul]
    rfl
  let W : Submodule k (PointDerivation k H) :=
    ⨅ l : X →+ k, LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) (torusLie D.torus l))
  have hW {η : PointDerivation k H} : η ∈ W ↔ ∀ l : X →+ k, ⁅torusLie D.torus l, η⁆ = 0 := by
    simp [W]
  have h0 := mem_of_sum_mem (s := Finset.univ) D.P.root.injective.injOn
    (v := fun i ↦ a i • e i) (fun i _ l ↦ by rw [lie_smul, he, smul_comm]) (W := W)
    (fun l η hη ↦ hW.2 fun m ↦ by rw [hW.1 hη, lie_zero]) (by
      rw [← h', hW]
      exact fun l ↦ by rw [lie_sub, hξ, lie_torusLie_torusLie, sub_zero])
  refine ⟨c, ?_⟩
  rw [torusLieHom_apply, eq_comm, ← sub_eq_zero, h']
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) (D.P.ne_zero i)
  have h1 := hW.1 (h0 i (Finset.mem_univ i)) l
  rw [lie_smul, he, smul_comm, map_zero] at *
  exact (smul_eq_zero.1 h1).resolve_left hl

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **The semisimple part of an element of the Lie algebra is conjugate into the torus.** -/
theorem IsReductive.exists_adjoint_semisimplePart_eq (hG : IsReductive k H)
    (hD : Function.Surjective D.torus) (x : PointDerivation k H) :
    ∃ (g : WithConv (H →ₐ[k] k)) (l : X →+ k),
      lieAdjointRepresentation k H g x.semisimplePart = torusLie D.torus l := by
  have : IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have : IsTorsionFree ℤ X := inferInstance
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have hs : (M.lieAction x.semisimplePart).IsSemisimple :=
    Module.End.isSemisimple_of_top_le_iSup_eigenspace <|
      (Module.End.iSup_maxGenEigenspace_eq_top (M.lieAction x)).ge.trans (iSup_mono fun a v hv ↦
        Module.End.mem_eigenspace_iff.2 (FDComod.lieAction_semisimplePart_apply M x hv))
  have ht : PointDerivation.IsToral (Submodule.span k {x.semisimplePart}) := by
    refine ⟨fun ξ hξ η hη ↦ ?_, fun ξ hξ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hξ
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hη
      simp
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hξ
      refine semisimplePart_eq_of_isSemisimple hM ?_
      rw [map_smul]
      exact Module.End.IsSemisimple_smul a hs
  obtain ⟨X', _, _, _, φ, hφ, hmax, hle⟩ := ht.exists_minimal_isTorus_ker
  obtain ⟨ι', _, R', -, _, ⟨F'⟩⟩ := hG.exists_rootDecomposition hφ fun ξ hξ ↦
    hG.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax hξ
  obtain ⟨ι₀, _, R, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition hD fun ξ ↦ D.mem_range_torusLieHom
  obtain ⟨g, hg⟩ := F'.isRootSpanned.exists_map_eq (ρ := lieAdjointRepresentation k H)
    hasExponentials_adjointRepresentation (fun g ↦ PointDerivation.adjoint_bracket g.ofConv)
    F.isRootSpanned
  obtain ⟨l, hl⟩ := (range_torusLieHom D.torus).ge
    (hg _ (hle (Submodule.mem_span_singleton_self _)))
  exact ⟨g, l, hl.symm⟩

/-- A tangent vector over the ground field is conjugate to the sum of one of the torus and a
nilpotent matrix that commutes with it. -/
theorem IsReductive.exists_tangentAdjoint_eq_add_commute (hG : IsReductive k H)
    (hD : Function.Surjective D.torus) {n : ℕ} (V : WeightRep D.torus n) (v : tangentSpace k H k) :
    ∃ (g : Points k H k) (s : X →+ k) (N : Matrix (Fin n) (Fin n) k),
      V.tangentMat (tangentAdjoint g v) = diagonal (fun i ↦ s (V.χ i)) + N ∧ IsNilpotent N ∧
        Commute (diagonal fun i ↦ s (V.χ i)) N := by
  obtain ⟨M, b, hM⟩ := FDComod.exists_coeff_eq V.isComatrix
  let x := PointDerivation.mk v.1 v.2
  obtain ⟨g, l, hl⟩ := hG.exists_adjoint_semisimplePart_eq hD x
  have hmat (ξ : PointDerivation k H) : (Matrix.of V.c).map (PointDerivation.toForm k H ξ) =
      LinearMap.toMatrixAlgEquiv b (M.lieAction ξ) := by
    rw [← hM]
    exact (FDComod.toMatrix_act M b (PointDerivation.toForm k H ξ)).symm
  have hc : Commute (M.lieAction x.semisimplePart) (M.lieAction x) :=
    Module.End.ext_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top (M.lieAction x))
      fun a w hw ↦ by
        simp only [Module.End.mul_apply, FDComod.lieAction_semisimplePart_apply M x hw, map_smul,
          FDComod.lieAction_semisimplePart_apply M x
            (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (M.lieAction x)) a hw)]
  have hnil : IsNilpotent (M.lieAction x - M.lieAction x.semisimplePart) := by
    rw [FDComod.lieAction, RightComodule.lieAction_semisimplePart]
    exact Module.End.isNilpotent_sub_semisimplePart_of_finite _ _
  let U : (Matrix (Fin n) (Fin n) k)ˣ :=
    ⟨V.mat (toUnits g), V.mat (toUnits g)⁻¹, V.mat_mul_inv _, V.mat_inv_mul _⟩
  let c : Matrix (Fin n) (Fin n) k ≃+* Matrix (Fin n) (Fin n) k :=
    MulSemiringAction.toRingEquiv _ _ (ConjAct.toConjAct U)
  have hA : V.tangentMat v = LinearMap.toMatrixAlgEquiv b (M.lieAction x) := hmat x
  have hS : diagonal (fun i ↦ l (V.χ i)) =
      c (LinearMap.toMatrixAlgEquiv b (M.lieAction x.semisimplePart)) := by
    rw [← hmat]
    refine .trans ?_ (V.map_toForm_lieAdjointRepresentation g x.semisimplePart)
    ext i j
    rw [hl, Matrix.map_apply, toForm_torusLie, Matrix.of_apply, V.torus_c]
    split_ifs with h <;> simp [h, characterForm_single]
  refine ⟨toUnits g, l, c (LinearMap.toMatrixAlgEquiv b (M.lieAction x -
    M.lieAction x.semisimplePart)), ?_, (hnil.map _).map _, ?_⟩
  · rw [V.tangentMat_tangentAdjoint, hS, map_sub, map_sub, add_sub_cancel, ← hA]
    rfl
  · rw [hS]
    exact ((hc.sub_right (Commute.refl _)).map _).map _

end HopfAlgebra
