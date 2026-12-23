/-
A maximal torus that two commuting points fix.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.TraceForm
import Mathlib.Algebra.Lie.CartanExists

/-!
# A maximal torus that two commuting semisimple points fix

Let `G` be a connected reductive group over `ℂ` with commuting points `s` and `t` whose adjoint
actions are semisimple, and let `L` be the Lie algebra of the tangent vectors that they fix.  A
Cartan subalgebra of `L` consists of semisimple elements, since the trace form of a faithful
representation is non-degenerate on `L`.  So it is the Lie algebra of a torus, and `s` and `t`
commute with this torus.

## Main results

* `StatementNotions.CommutingPairs.commute_semisimplePart`: what commutes with a tangent vector
  commutes with its semisimple part.
* `StatementNotions.CommutingPairs.commute_map_toralTorusMap`: what commutes with a toral subspace
  commutes with its torus.
* `StatementNotions.CommutingPairs.exists_isFixedTorus`: the maximal torus.
-/

noncomputable section

open AffineGroup Coalgebra LieModule TensorProduct WithConv
open HopfAlgebra hiding Points

namespace StatementNotions.CommutingPairs

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

section General

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {H : Type*} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {w : WithConv (H →ₗ[k] k)}

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- Linear forms commute if their translations do. -/
theorem commute_of_formTranslate {v : WithConv (H →ₗ[k] k)}
    (h : ∀ f, formTranslate k H w (formTranslate k H v f) =
      formTranslate k H v (formTranslate k H w f)) : Commute w v := by
  refine WithConv.ofConv_injective (LinearMap.ext fun f ↦ ?_)
  rw [← counit_formTranslate (w * v), ← counit_formTranslate (v * w), map_mul, map_mul]
  exact congrArg counit (h f)

/-- What commutes with a tangent vector commutes with its semisimple part. -/
theorem commute_semisimplePart {ξ : PointDerivation k H}
    (h : Commute w (toConv (PointDerivation.toForm k H ξ))) :
    Commute w (toConv (PointDerivation.toForm k H ξ.semisimplePart)) :=
  commute_of_formTranslate fun f ↦ by
    rw [PointDerivation.formTranslate_semisimplePart]
    exact Module.End.semisimplePart_intertwine _ _ (formTranslate k H w)
      (LinearMap.congr_fun (h.map (formTranslate k H))) f

/-- What commutes with a toral subspace commutes with its torus. -/
theorem commute_map_toralTorusMap {T : Submodule k (PointDerivation k H)}
    (hT : PointDerivation.IsToral T)
    (h : ∀ ξ ∈ T, Commute w (toConv (PointDerivation.toForm k H ξ)))
    (x : PointDerivation k (AddMonoidAlgebra k (toralCharacters hT))) :
    Commute w (toConv (PointDerivation.toForm k H (PointDerivation.map (toralTorusMap hT) x))) := by
  -- the torus multiplies the functions of a weight by a scalar
  have h1 : ∀ χ, ∃ c : k, ∀ f ∈ functionWeightSpace T χ, formTranslate k H
      (toConv (PointDerivation.toForm k H (PointDerivation.map (toralTorusMap hT) x))) f =
        c • f := fun χ ↦ by
    obtain ⟨c, hc⟩ : ∃ c : k, ∀ f ∈ functionWeightSpace T χ,
        PointDerivation.toForm k H (PointDerivation.map (toralTorusMap hT) x) f =
          c * counit f := by
      by_cases hχ : χ ∈ toralCharacters hT
      · refine ⟨PointDerivation.toForm k _ x (AddMonoidAlgebra.single ⟨χ, hχ⟩ 1), fun f hf ↦ ?_⟩
        have h2 := toralTorusMap_of_mem hT ⟨χ, hχ⟩ hf
        refine (congrArg (PointDerivation.toForm k _ x) h2).trans ?_
        rw [mul_comm, ← smul_eq_mul, ← map_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      · refine ⟨0, fun f hf ↦ ?_⟩
        rw [zero_mul]
        exact (congrArg (PointDerivation.toForm k _ x) (toralTorusMap_of_counit_eq_zero hT hf
          (counit_eq_zero_of_notMem hχ hf))).trans (map_zero _)
    refine ⟨c, fun f hf ↦ ?_⟩
    obtain ⟨y, hy⟩ := comul_mem_functionWeightSpace hf
    have h2 : TensorProduct.rid k H ((PointDerivation.toForm k H
        (PointDerivation.map (toralTorusMap hT) x)).lTensor H (comul f)) =
          c • TensorProduct.rid k H ((counit (R := k)).lTensor H (comul f)) := by
      rw [← hy]
      clear hy
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb, smul_add]
      | tmul a b => simp [hc b b.2, mul_smul]
    rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at h2
    exact h2
  refine commute_of_formTranslate (LinearMap.congr_fun (ext_functionWeightSpace hT
    (a := formTranslate k H w ∘ₗ formTranslate k H _)
    (b := formTranslate k H _ ∘ₗ formTranslate k H w) fun χ f hf ↦ ?_))
  obtain ⟨c, hc⟩ := h1 χ
  have h2 : formTranslate k H w f ∈ functionWeightSpace T χ :=
    mem_functionWeightSpace.2 fun ξ ↦
      (LinearMap.congr_fun ((h ξ ξ.2).map (formTranslate k H)) f).symm.trans
        ((congrArg (formTranslate k H w) (mem_functionWeightSpace.1 hf ξ)).trans (map_smul _ _ _))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hc f hf, hc _ h2, map_smul]

end General

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {s t : Points ℂ H ℂ}

/-- A point fixes a tangent vector if they commute as linear forms. -/
theorem adjoint_eq_iff {ξ : PointDerivation ℂ H} : PointDerivation.adjoint s.hom ξ = ξ ↔
    Commute (toConv s.hom.toLinearMap) (toConv (PointDerivation.toForm ℂ H ξ)) := by
  have h1 : toConv (pointInv s.hom).toLinearMap * toConv s.hom.toLinearMap = 1 :=
    (AlgHom.toLinearMap_convMul _ _).symm.trans ((congrArg (fun g : WithConv (H →ₐ[ℂ] ℂ) ↦
      toConv g.ofConv.toLinearMap) (inv_mul_cancel s)).trans AlgHom.toLinearMap_convOne)
  have h2 : toConv s.hom.toLinearMap * toConv (pointInv s.hom).toLinearMap = 1 :=
    (AlgHom.toLinearMap_convMul _ _).symm.trans ((congrArg (fun g : WithConv (H →ₐ[ℂ] ℂ) ↦
      toConv g.ofConv.toLinearMap) (mul_inv_cancel s)).trans AlgHom.toLinearMap_convOne)
  have h3 := PointDerivation.toConv_toForm_adjoint s.hom ξ
  refine ⟨fun h ↦ ?_, fun h ↦ PointDerivation.ext fun f ↦ ?_⟩
  · rw [h] at h3
    have h4 := congrArg (· * toConv s.hom.toLinearMap) h3
    simp only [mul_assoc, h1, mul_one] at h4
    exact h4.symm
  · rw [h.eq, mul_assoc, h2, mul_one] at h3
    exact LinearMap.congr_fun (congrArg ofConv h3) f

variable [Algebra.FiniteType ℂ H]

/-- The semisimple part of a fixed vector is fixed. -/
theorem semisimplePart_mem_fixedLie {ξ : PointDerivation ℂ H} (hξ : ξ ∈ fixedLie s t) :
    ξ.semisimplePart ∈ fixedLie s t :=
  ⟨adjoint_eq_iff.2 (commute_semisimplePart (adjoint_eq_iff.1 hξ.1)),
    adjoint_eq_iff.2 (commute_semisimplePart (adjoint_eq_iff.1 hξ.2))⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive ℂ H) (hst : Commute s t)
  (hs : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) s.hom))
  (ht : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) t.hom))

include hH hst hs ht

/-- **A maximal torus that two commuting semisimple points fix exists.** -/
theorem exists_isFixedTorus : ∃ (X : Type) (_ : AddCommGroup X) (_ : Module.Free ℤ X)
    (_ : Module.Finite ℤ X) (φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X), IsFixedTorus s t φ := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := ℂ) (H := H)
  have : FiniteDimensional ℂ (PointDerivation ℂ H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ (fixedLie s t)
  set C := LieSubalgebra.engel ℂ x
  -- the semisimple part of an element commutes with the Cartan subalgebra
  have h1 : ∀ ξ ∈ C, ∀ η ∈ C, ⁅ξ.1.semisimplePart, η.1⁆ = 0 := fun ξ hξ η hη ↦ by
    obtain ⟨n, hn⟩ := (LieAlgebra.isNilpotent_iff_forall (R := ℂ) (L := C)).1 hx.nilpotent ⟨ξ, hξ⟩
    have h2 : (⟨η, hη⟩ : C) ∈ (LieAlgebra.ad ℂ C ⟨ξ, hξ⟩).maxGenEigenspace 0 :=
      (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, by rw [zero_smul, sub_zero, hn]; rfl⟩
    have h3 := FDComod.lieAction_semisimplePart_apply (adjointComodule ℂ H) ξ.1 (a := 0)
      (Module.End.intertwine_mem_maxGenEigenspace
        (L := (fixedLie s t).toSubmodule.subtype ∘ₗ C.toSubmodule.subtype)
        (fun v ↦ (lieAction_adjointComodule _ _).symm) h2)
    exact (lieAction_adjointComodule _ _).symm.trans (h3.trans (zero_smul ℂ _))
  have h2 : ∀ ξ ∈ C, ξ.1.semisimplePart = ξ.1 := fun ξ hξ ↦ by
    have h3 : (⟨_, semisimplePart_mem_fixedLie ξ.2⟩ : fixedLie s t) ∈ C := by
      rw [← hx.self_normalizing, LieSubalgebra.mem_normalizer_iff]
      intro η hη
      rw [show ⁅(⟨_, semisimplePart_mem_fixedLie ξ.2⟩ : fixedLie s t), η⁆ = 0 from
        Subtype.ext (h1 ξ hξ η hη)]
      exact C.zero_mem
    set ν := ξ - ⟨_, semisimplePart_mem_fixedLie ξ.2⟩
    have hν : ν ∈ C := C.sub_mem hξ h3
    have h4 : IsNilpotent (M.lieAction ν.1) := by
      rw [show ν.1 = ξ.1 - ξ.1.semisimplePart from rfl, map_sub, FDComod.lieAction,
        RightComodule.lieAction_semisimplePart]
      exact Module.End.isNilpotent_sub_semisimplePart_of_finite _ _
    suffices h : ν.1 = 0 from (sub_eq_zero.1 h).symm
    refine eq_zero_of_forall_traceForm hH hst hs ht hM ν.2 fun ζ hζ ↦ ?_
    obtain ⟨a, ha, b, hb, hab⟩ := (LieSubmodule.mem_sup _ _ (⟨ζ, hζ⟩ : fixedLie s t)).1
      ((isCompl_genWeightSpace_zero_posFittingComp ℂ C (fixedLie s t)).sup_eq_top.ge
        (LieSubmodule.mem_top _))
    change traceForm ℂ (fixedLie s t) M ν ⟨ζ, hζ⟩ = 0
    have h5 : ∀ η ∈ C, traceForm ℂ (fixedLie s t) M ν η = 0 := fun η hη ↦ by
      change traceForm ℂ C M ⟨ν, hν⟩ ⟨η, hη⟩ = 0
      rw [traceForm_eq_sum_finrank_nsmul_mul]
      refine Finset.sum_eq_zero fun χ _ ↦ ?_
      rw [χ.apply_eq_zero_of_isNilpotent ⟨ν, hν⟩ h4, zero_mul, smul_zero]
    have h6 : ∀ η, η ∈ genWeightSpace (fixedLie s t) (0 : C → ℂ) ↔ η ∈ C := fun η ↦ by
      rw [show genWeightSpace (fixedLie s t) (0 : C → ℂ) = C.toLieSubmodule from
        LieAlgebra.rootSpace_zero_eq ℂ (fixedLie s t) C]
      rfl
    rw [← hab, map_add, h5 a ((h6 a).1 ha), zero_add]
    exact eq_zero_of_mem_genWeightSpace_mem_posFitting ℂ C (fixedLie s t)
      (fun x ↦ traceForm_apply_lie_apply' ℂ (fixedLie s t) M x) ((h6 ν).2 hν) hb
  have hT : PointDerivation.IsToral (C.toSubmodule.map (fixedLie s t).toSubmodule.subtype) :=
    ⟨by rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩
        exact (congrArg (⁅·, η.1⁆) (h2 ξ hξ)).symm.trans (h1 ξ hξ η hη),
      by rintro _ ⟨ξ, hξ, rfl⟩
         exact h2 ξ hξ⟩
  obtain ⟨hfree, hfin⟩ := free_finite_toralCharacters hT
  refine ⟨toralCharacters hT, inferInstance, hfree, hfin, toralTorusMap hT,
    toralTorusMap_surjective hT, fun x ↦ ⟨adjoint_eq_iff.2 (commute_map_toralTorusMap hT ?_ x),
      adjoint_eq_iff.2 (commute_map_toralTorusMap hT ?_ x)⟩, fun ξ hξ h ↦ ?_⟩
  · rintro _ ⟨ξ, -, rfl⟩
    exact adjoint_eq_iff.1 ξ.2.1
  · rintro _ ⟨ξ, -, rfl⟩
    exact adjoint_eq_iff.1 ξ.2.2
  · have h3 : (⟨ξ, hξ⟩ : fixedLie s t) ∈ C := by
      rw [← hx.self_normalizing, LieSubalgebra.mem_normalizer_iff']
      intro η hη
      obtain ⟨x, hx⟩ := hT.le_range_map ⟨η, hη, rfl⟩
      rw [show ⁅η, (⟨ξ, hξ⟩ : fixedLie s t)⁆ = 0 from
        Subtype.ext ((congrArg (⁅·, ξ⁆) hx).symm.trans (h x))]
      exact C.zero_mem
    exact hT.le_range_map ⟨_, h3, rfl⟩

end StatementNotions.CommutingPairs

end
