import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive
import Canon.Lemmas.MilnorJoin.ClosedEmbedding
import Canon.Lemmas.StableHomotopy.StabInjective
import Canon.Lemmas.StableHomotopy.StabilisationColimit
import Canon.Lemmas.StableHomotopy.ThomClosedMap
import Canon.Lemmas.SymmetryType.JoinRetraction

/-!
# The stages of the stabilisations are closed embeddings

The stabilisation maps of the spectra `Σᵐ MTH_m` and of the middle spectra of the spans of the
splittings are closed embeddings of T1 spaces, so the homotopy groups of their colimits are the
colimits of those of the stages.

## Main statements

* `SymmetryType.Stabilization.isClosedEmbedding_suspensionMap_app`
* `SymmetryType.Stabilization.ReflectionLift.isClosedEmbedding_splitMap_app`
-/

noncomputable section

open CategoryTheory Matrix StiefelThom Topology

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The stabiliser of the auxiliary direction is compact. -/
theorem compactSpace_lowerGroup (k : ℕ) : CompactSpace (T.lowerGroup k) := by
  refine isCompact_iff_compactSpace.mp (IsClosed.isCompact ?_)
  have hc := T.continuous_extendedHom k
  refine IsClosed.inter (isClosed_eq (continuous_fst.comp hc) continuous_const) ?_
  show IsClosed {x : T.extendedGroup k |
    SupportedBelow (m + k) ((T.extendedHom k x).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ)}
  have hA : Continuous fun x : T.extendedGroup k =>
      ((T.extendedHom k x).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) :=
    continuous_subtype_val.comp hc.snd
  simp only [SupportedBelow, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply j).comp ((continuous_apply i).comp hA)) continuous_const

/-- The stabilisation maps of the spectra `Σᵐ MTH_m` are closed embeddings on every space. -/
theorem isClosedEmbedding_suspensionMap_app (k q : ℕ) :
    IsClosedEmbedding (SequentialSpectrum.Hom.app (T.suspensionMap k) q) := by
  have hi : Function.Injective (T.incl k) := T.incl_injective k
  have hf : IsClosedEmbedding (MilnorJoin.mapFun (T.incl k)) :=
    MilnorJoin.isClosedEmbedding_mapFun ((T.continuous_incl k).isClosedEmbedding hi)
  refine Space.isClosedEmbedding_stab (ρ := T.ρ k) (ρ' := T.ρ (k + 1)) (φ := T.incl k)
    (fun γ => congrArg Subtype.val (T.ρ_incl k γ)) (fun γ p => MilnorJoin.mapFun_smul _ γ p) hf
    (T.continuous_ρ (k + 1)) continuous_smul
    (Space.stab_injective_of_apply_zero _ _ hf.injective fun g hg => ?_)
  obtain ⟨A, hA⟩ := orthogonalGroup.mem_range_succEmbedding_iff.2 hg
  obtain ⟨y, ⟨hy, -⟩, -⟩ := T.existsUnique_incl_eq k g A hA.symm
  exact ⟨y, hy⟩

/-- The spaces of the spectra `Σᵐ MTH_m` are T1. -/
theorem t1Space_madsenTillmannSuspension_space (k q : ℕ) :
    T1Space ((T.madsenTillmannSuspension k).space q) :=
  have : T2Space (MilnorJoin.Point (T.group k)) := MilnorJoin.t2Space_point
  Space.t1Space (Γ := T.group k) (P := MilnorJoin (T.group k)) (T.continuous_ρ k) continuous_smul

namespace ReflectionLift

variable {T} (L : T.ReflectionLift)

/-- The spaces of the spectra of the splittings are T1. -/
theorem t1Space_splitSpectrum_space (k q : ℕ) : T1Space ((L.splitSpectrum k).space q) := by
  have := T.compactSpace_lowerGroup k
  have : T2Space (MilnorJoin.Point (T.lowerGroup k × ℤˣ)) := MilnorJoin.t2Space_point
  have : T2Space (ReflectionJoin (sign (L.splittingRep k))
      (ContinuousMonoidHom.id (T.lowerGroup k × ℤˣ)).toMonoidHom) :=
    inferInstanceAs (T2Space (MilnorJoin.Point (T.lowerGroup k × ℤˣ) × ℤˣ))
  exact Space.t1Space (continuous_snd.comp (L.splittingRep k).continuous_toFun)
    ((continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (((continuous_fst.comp (L.splittingRep k).continuous_toFun).comp continuous_fst).mul
        (continuous_snd.comp continuous_snd)))

/-- The stabilisation maps of the spectra of the splittings are closed embeddings. -/
theorem isClosedEmbedding_splitMap_app (k q : ℕ) :
    IsClosedEmbedding (SequentialSpectrum.Hom.app (L.splitMap k).hom q) := by
  have := T.compactSpace_lowerGroup k
  have := T.compactSpace_lowerGroup (k + 1)
  have hinj : Function.Injective (T.splitIncl k) := fun a b h => Prod.ext
    (Subtype.ext (T.extendedIncl_injective k
      (congrArg (fun x : T.lowerGroup (k + 1) × ℤˣ => x.1.1) h)))
    (congrArg Prod.snd h :)
  have hι := MilnorJoin.isClosedEmbedding_mapFun (φ := (T.splitIncl k).toMonoidHom)
    ((T.splitIncl k).continuous_toFun.isClosedEmbedding hinj)
  have hf : IsClosedEmbedding (ReflectionJoin.map (sign (L.splittingRep k))
      (ContinuousMonoidHom.id _).toMonoidHom (sign (L.splittingRep (k + 1)))
      (ContinuousMonoidHom.id _).toMonoidHom (T.splitIncl k).toMonoidHom) :=
    hι.prodMap IsClosedEmbedding.id
  refine Space.isClosedEmbedding_stab (ρ := rotation (L.splittingRep k))
    (ρ' := rotation (L.splittingRep (k + 1))) (φ := (T.splitIncl k).toMonoidHom)
    (L.rotation_splittingRep_splitIncl k)
    (ReflectionJoin.map_smul (φ₁ := (ContinuousMonoidHom.id _).toMonoidHom)
      (φ₂ := (ContinuousMonoidHom.id _).toMonoidHom) (ι' := (T.splitIncl k).toMonoidHom)
      (fun _ => rfl) (L.sign_splittingRep_splitIncl k)) hf
    (continuous_snd.comp (L.splittingRep (k + 1)).continuous_toFun)
    ((continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (((continuous_fst.comp (L.splittingRep (k + 1)).continuous_toFun).comp continuous_fst).mul
        (continuous_snd.comp continuous_snd)))
    (Space.stab_injective_of_apply_zero _ _ hf.injective fun γ' h => ?_)
  have h0 : ((T.extendedHom (k + 1) γ'.1.1).2 :
      Matrix (Fin (m + 1 + k + 1)) (Fin (m + 1 + k + 1)) ℝ) 0 0 = 1 := by
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (L.rotation_splittingRep_apply (k + 1) γ' 0 0).symm
    rw [if_neg (by simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod]; omega), mul_one]
  obtain ⟨x, hx⟩ := T.mem_range_extendedIncl k γ'.1.1 h0
  have h1 := γ'.1.2
  have hx' : x ∈ T.lowerGroup k := by
    rw [← hx] at h1
    refine ⟨h1.1, fun i j hij => ?_⟩
    have h2 := h1.2 i.succ j.succ (hij.imp (fun h => by simp only [Fin.val_succ]; omega)
      fun h => by simp only [Fin.val_succ]; omega)
    simpa [Matrix.one_apply] using h2
  exact ⟨(⟨x, hx'⟩, γ'.2), Prod.ext (Subtype.ext hx) rfl⟩

end ReflectionLift

end SymmetryType.Stabilization
