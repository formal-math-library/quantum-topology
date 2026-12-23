import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Radical
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.SolvableLie
import Canon.Lemmas.SatakeTheory.Parabolic.Standard

/-!
# The unipotent radical of a parabolic subgroup

Let `G` be a connected reductive group in characteristic zero with a maximal torus `T`, and let `P`
be the attractor of a cocharacter `l` of `T`.  The points of `P` with limit `1` form the unipotent
radical of `P`: they raise the level `μ ↦ l μ` of the weights of every representation, so they are
unipotent.  Conversely the Lie algebra of a normal subgroup of `P` with unipotent points contains no
vector of the torus, and with a root vector of level zero it would contain the coroot.

## Main results

* `SatakeTheory.Parabolic.isUnipotentPoint_of_unipotentIdeal`: the points with limit `1` are
  unipotent.
* `SatakeTheory.Parabolic.isLeast_unipotentIdeal`: they form the unipotent radical.
-/

noncomputable section

universe u v

open HopfAlgebra IsOppositeBorelPair PositiveGradedBialgebra RootPairing WithConv

namespace SatakeTheory.Parabolic

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

section Subgroup

variable {I J : Ideal H}

omit [CharZero k] [Algebra.FiniteType k H] in
/-- The points that normalise a smooth subgroup keep its Lie algebra. -/
theorem adjoint_mem_idealLie_of_normal [I.IsHopfIdeal k] [Algebra.Smooth k (H ⧸ I)]
    (hnormal : ∀ g h : (WithConv (H →ₐ[k] k))ˣ, (∀ a ∈ J, g.val.ofConv a = 0) →
      (∀ a ∈ I, h.val.ofConv a = 0) → ∀ a ∈ I, (g * h * g⁻¹).val.ofConv a = 0)
    {g : H →ₐ[k] k} (hg : ∀ a ∈ J, g a = 0) {ξ : PointDerivation k H} (hξ : ξ ∈ idealLie k I) :
    PointDerivation.adjoint g ξ ∈ idealLie k I := by
  intro a ha
  rw [PointDerivation.adjoint_apply]
  let u : WithConv (H →ₐ[k] k) → (WithConv (H →ₐ[k] k))ˣ := fun x =>
    ⟨x, x⁻¹, mul_inv_cancel x, inv_mul_cancel x⟩
  have key : ∀ h : H →ₐ[k] k, (∀ b ∈ I, h b = 0) → h (pointConjugation g a) = 0 := fun h hh => by
    rw [pointConjugation, AlgHom.comp_apply, apply_leftShift]
    exact (apply_rightShift (pointInv g) (toConv g * toConv h).ofConv a).trans
      (hnormal (u (toConv g)) (u (toConv h)) hg hh a ha)
  exact hξ _ (Ideal.Quotient.eq_zero_iff_mem.1
    (HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := k) fun p =>
      key (p.comp (Ideal.Quotient.mkₐ k I)) fun b hb =>
        (congrArg p (Ideal.Quotient.eq_zero_iff_mem.2 hb)).trans (map_zero p)))

/-- The Lie algebra of a smooth connected subgroup with unipotent points acts nilpotently on every
representation. -/
theorem isNilpotent_lieAction_of_isUnipotentPoint (hI : IsSmoothConnected k I)
    (hu : ∀ h : H →ₐ[k] k, (∀ a ∈ I, h a = 0) → IsUnipotentPoint k h) {η : PointDerivation k H}
    (hη : ∀ a ∈ I, PointDerivation.toForm k H η a = 0) (M : FDComod k H) :
    IsNilpotent (M.lieAction η) := by
  have := hI.1
  have := hI.2.1
  have : Algebra.FiniteType k (H ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)
  have : IsReduced (H ⧸ I) := HopfPoint.isReduced_of_formallySmooth (K := k)
  have : Subsingleton (H ⧸ (⊤ : Ideal H)) := Ideal.Quotient.subsingleton_iff.2 rfl
  obtain ⟨n, W, hW0, hWn, -, -, hW⟩ :=
    M.toRightComodule.exists_invariantFiltration (I := I) (J := ⊤) hu
      (fun a ha => hI.1.counit_eq_zero ha)
      (fun g h hg hh a ha => by
        change (toConv (g * h).ofConv.toLinearMap).ofConv a = 0
        rw [AlgHom.toLinearMap_convMul]
        exact convMul_apply_eq_zero_of_mem (J := I) hg hh ha)
      fun g h hg _ => absurd (hg 1 Submodule.mem_top) (by simp)
  have key : ∀ j i, ∀ v ∈ W (i + j), ((M.lieAction η) ^ j) v ∈ W i := by
    intro j
    induction j with
    | zero => intro i v hv; simpa using hv
    | succ j ih =>
      intro i v hv
      rw [pow_succ, Module.End.mul_apply]
      refine ih i _ ?_
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      intro l hl
      have h := hη _ (hW (i + j) v hv l ((Submodule.mem_dualAnnihilator l).1 hl))
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one,
        smul_zero, sub_zero] at h
      rw [FDComod.lieAction_apply, FDComod.apply_act]
      exact h
  exact ⟨n, LinearMap.ext fun v => by
    simpa [hW0] using key n 0 v (by rw [zero_add, hWn]; exact Submodule.mem_top)⟩

end Subgroup

variable [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]

section Decomposition

variable (l : X →+ ℤ) {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} [Finite ι] {Y : Type u}
  [AddCommGroup Y] {R : RootDatum ι X Y} (F : RootDecomposition φ R)

include F

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The points of an attractor with limit `1` are unipotent. -/
theorem isUnipotentPoint_of_unipotentIdeal {g : H →ₐ[k] k}
    (hg : ∀ a ∈ unipotentIdeal (innerAction φ) l, g a = 0) : IsUnipotentPoint k g := by
  refine isUnipotentPoint_of_forall_isNilpotent g fun M =>
    FDComod.isNilpotent_of_forall_weightLevel φ l M fun n v hv => ?_
  rw [eq_generatedIdeal_idealLie (k := k) (unipotentIdeal (innerAction φ) l),
    toSubmodule_idealLie_unipotent F] at hg
  have h := FDComod.act_sub_smul_mem_of_generatedIdeal (W' := FDComod.weightLevel φ l M (n + 1))
    (FDComod.weightLevel_antitone φ l M (by omega)) (fun ξ hξ w hw => ?_) g.toLinearMap hg hv
  · rw [AlgHom.toLinearMap_apply, map_one, one_smul] at h
    exact h
  · induction hξ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      refine FDComod.lieAction_mem_weightLevel φ l M (α := R.root i) (fun μ => ?_)
        (fun m => F.lie_torus m i) hw
      rw [map_add]
      exact Int.add_le_add_left hi _
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ hx

/-- The Lie algebra of a normal subgroup of an attractor with unipotent points has no root vectors
of level zero and no vectors of the torus. -/
theorem idealLie_le_of_normal {I : Ideal H} (hle : attractorIdeal (innerAction φ) l ≤ I)
    (hI : IsSmoothConnected k I)
    (hnormal : ∀ g h : (WithConv (H →ₐ[k] k))ˣ,
      (∀ a ∈ attractorIdeal (innerAction φ) l, g.val.ofConv a = 0) →
        (∀ a ∈ I, h.val.ofConv a = 0) → ∀ a ∈ I, (g * h * g⁻¹).val.ofConv a = 0)
    (hu : ∀ h : H →ₐ[k] k, (∀ a ∈ I, h a = 0) → IsUnipotentPoint k h) {ξ : PointDerivation k H}
    (hξ : ∀ a ∈ I, PointDerivation.toForm k H ξ a = 0) :
    ξ ∈ F.rootSpan {i | 0 < l (R.root i)} := by
  classical
  have := Fintype.ofFinite ι
  have := hI.1
  have := hI.2.1
  have hP := toSubmodule_idealLie_attractor F l
  have hsm : IsSmoothConnected k (attractorIdeal (innerAction φ) l) := by
    rw [attractorIdeal_eq_generatedIdeal]
    exact isSmoothConnected_generatedIdeal _
  have hlie : ∀ η ∈ F.torusRootSpan {i | 0 ≤ l (R.root i)}, ∀ ζ ∈ idealLie k I,
      ⁅η, ζ⁆ ∈ idealLie k I := fun η hη ζ hζ => by
    rw [← lieAction_adjointComodule]
    refine lieAction_mem_of_forall_point hsm (adjointComodule k H)
      (W := (idealLie k I).toSubmodule) (fun g hg w hw => ?_) (hP.ge hη) hζ
    exact Set.mem_of_eq_of_mem (convAction_adjointComodule_point g.val.ofConv w)
      (adjoint_mem_idealLie_of_normal hnormal (fun a ha => apply_eq_zero_of_mem_pointsOn hg ha) hw)
  have htorus : ∀ m, torusLie φ m ∈ idealLie k I → torusLie φ m = 0 := fun m hm =>
    torusLie_eq_zero_of_isNilpotent 0 (u := 0) (fun N n v _ => by simp) fun N => by
      rw [add_zero]
      exact isNilpotent_lieAction_of_isUnipotentPoint hI hu hm N
  obtain ⟨m, c, rfl⟩ := F.exists_eq_add_sum ξ
  obtain ⟨hm, hc⟩ := F.component_mem (W := (idealLie k I).toSubmodule)
    (fun m ζ hζ => hlie _ (F.torusLie_mem _ m) ζ hζ) hξ
  rw [htorus m hm, zero_add]
  refine sum_mem fun i _ => ?_
  by_cases hci : c i = 0
  · simp [hci]
  have hi := (Submodule.smul_mem_iff _ hci).1 (hc i)
  have hi0 : 0 ≤ l (R.root i) := F.rootVec_mem_torusRootSpan_iff.1
    (hP.le fun a ha => hi a (hle ha))
  refine Submodule.smul_mem _ _ (F.rootVec_mem_rootSpan (hi0.lt_of_ne' fun h0 => ?_))
  refine F.torusLie_corootMap_ne_zero i (htorus _ ?_)
  rw [← F.lie_neg i, ← lie_skew]
  refine neg_mem (hlie _ (Submodule.mem_sup_right (F.rootVec_mem_rootSpan ?_)) _ hi)
  simp only [Set.mem_ofPred_eq]
  rw [root_reflectionPerm, reflection_apply_self, map_neg, h0, neg_zero]

end Decomposition

/-- **The unipotent radical of a parabolic subgroup**: the points of the attractor of a cocharacter
in a connected reductive group with limit `1` form the largest smooth connected normal subgroup with
unipotent points. -/
theorem isLeast_unipotentIdeal [Module.Finite ℤ X] (hH : IsReductive k H) (P : BorelTorus k H X)
    (l : X →+ ℤ) :
    IsLeast {I : Ideal H | attractorIdeal (innerAction P.torus) l ≤ I ∧ IsSmoothConnected k I ∧
      (∀ (R : Type u) [CommRing R] [Algebra k R] (g h : (WithConv (H →ₐ[k] R))ˣ),
        (∀ a ∈ attractorIdeal (innerAction P.torus) l, g.val.ofConv a = 0) →
          (∀ a ∈ I, h.val.ofConv a = 0) → ∀ a ∈ I, (g * h * g⁻¹).val.ofConv a = 0) ∧
      ∀ h : H →ₐ[k] k, (∀ a ∈ I, h a = 0) → IsUnipotentPoint k h}
      (unipotentIdeal (innerAction P.torus) l) := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  have hU := eq_generatedIdeal_idealLie (k := k) (unipotentIdeal (innerAction P.torus) l)
  refine ⟨⟨attractorIdeal_le_unipotentIdeal _ l, ?_, fun R _ _ g h hg hh =>
    conj_unipotentIdeal _ l hg hh, fun h hh => isUnipotentPoint_of_unipotentIdeal l F hh⟩, ?_⟩
  · rw [hU]
    exact isSmoothConnected_generatedIdeal _
  · rintro I ⟨hle, hI, hnormal, hu⟩
    rw [hU, toSubmodule_idealLie_unipotent F]
    exact RootDecomposition.generatedIdeal_le_of_idealLie_le hI fun ξ hξ =>
      idealLie_le_of_normal l F hle hI (hnormal k) hu hξ

end SatakeTheory.Parabolic
