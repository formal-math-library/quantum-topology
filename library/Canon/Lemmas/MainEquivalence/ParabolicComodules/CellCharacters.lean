import Canon.Lemmas.ClassicalLanglands.Representation.Classification
import Canon.Lemmas.MainEquivalence.NilpotentCone.NilpotentCocharacter
import Canon.Lemmas.MainEquivalence.Parabolic.DualLevi
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellFunctions
import Canon.Lemmas.MainEquivalence.ParabolicComodules.StableLines

/-!
# The characters of cell functions

Let `l` be a dominant one-parameter group of a reductive group and `μ` a dominant weight that is
zero exactly on the positive coroots whose roots `l` kills.  The line of the highest weight in the
irreducible representation of highest weight `μ` has the attractor of `l` as its stabiliser, so `μ`
is the character of a function that cuts out the open cell.  Such weights exist.

## Main results

* `MainEquivalence.exists_isDominantWeight_of_isDominant`: the weights.
* `MainEquivalence.exists_groupLike_of_isStableLine`: the attractor keeps the line.
* `MainEquivalence.pointHom_eq_zero_of_isStableLine`: only the attractor keeps it.
* `MainEquivalence.exists_isCellFunction_of_isDominantWeight`: the functions.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra RootPairing SatakeTheory.Parabolic SatakeTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace MainEquivalence

section RootVectors

variable {k H X : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y]
  {R : RootDatum ι X Y} (D : RootDecomposition φ R)

omit [Module.Free ℤ X] in
/-- A root vector kills a vector of weight `μ` that the opposite root vector kills exactly when `μ`
is zero on the coroot. -/
theorem lieAction_rootVec_neg_eq_zero_iff {V : FDComod k H} {μ : X} {v : V}
    (hv : v ∈ FDComod.weightSpace φ V μ) (hv0 : v ≠ 0) {i : ι}
    (hi : V.lieAction (D.rootVec i) v = 0) :
    V.lieAction (D.rootVec (R.reflectionPerm i i)) v = 0 ↔ R.coroot' i μ = 0 := by
  have h : ⁅torusLie φ (corootMap k R i), v⁆ = (R.coroot' i μ : k) • v :=
    V.lieAction_torusLie_of_mem hv (corootMap k R i)
  have P : (D.isSl2Triple i).HasPrimitiveVectorWith v ((R.coroot' i μ : ℤ) : k) := ⟨hv0, h, hi⟩
  constructor
  · intro h0
    have h1 : ⁅⁅D.rootVec i, D.rootVec (R.reflectionPerm i i)⁆, v⁆ = 0 := by
      rw [lie_lie]
      change V.lieAction _ (V.lieAction _ v) - V.lieAction _ (V.lieAction _ v) = 0
      rw [h0, hi, map_zero, map_zero, sub_zero]
    rw [(D.isSl2Triple i).lie_e_f, h, smul_eq_zero, or_iff_left hv0] at h1
    exact_mod_cast h1
  · intro h0
    have h1 := P.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by rw [h0]; simp)
    rwa [zero_add, pow_one] at h1

variable {D} in
/-- A root vector kills the weight vectors that it multiplies by a number. -/
theorem lieAction_rootVec_eq_zero_of_mem {V : FDComod k H} {μ : X} {v : V}
    (hv : v ∈ FDComod.weightSpace φ V μ) {i : ι} (h : V.lieAction (D.rootVec i) v ∈ k ∙ v) :
    V.lieAction (D.rootVec i) v = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  exact Submodule.disjoint_def.1 ((FDComod.iSupIndep_weightSpace φ V).pairwiseDisjoint
    (by simpa using R.ne_zero i)) _ (lieAction_rootVec_mem D hv i) (hc ▸ Submodule.smul_mem _ c hv)

end RootVectors

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

section Line

variable {B : BorelTorus k H X} {μ : X} {V : FDComod k H} {v₀ : V}
  (hv : v₀ ∈ FDComod.weightSpace B.torus V μ) (hB : FDComod.IsStableLine B.borel (k ∙ v₀))

include hB in
omit [CharZero k] [Algebra.FiniteType k H] in
/-- A vector on a stable line is not zero. -/
theorem ne_zero_of_isStableLine : v₀ ≠ 0 := by
  rintro rfl
  have h := hB.1
  rw [Submodule.span_zero_singleton, finrank_bot] at h
  exact zero_ne_one h

include hv hB in
/-- The root vectors that kill the vector of a highest weight. -/
theorem lieAction_rootVec_eq_zero_iff {ι Y : Type u} [Finite ι] [AddCommGroup Y]
    {R : RootDatum ι X Y} (D : RootDecomposition B.torus R) {b : R.Base}
    (hb : B.borel = D.borelIdeal b) (i : ι) :
    V.lieAction (D.rootVec i) v₀ = 0 ↔ b.IsPos i ∨ R.coroot' i μ = 0 := by
  have key (i : ι) (hi : b.IsPos i) : V.lieAction (D.rootVec i) v₀ = 0 :=
    lieAction_rootVec_eq_zero_of_mem hv (FDComod.coact_mem_range_mkQ_iff.1
      (hB.2 _ (Submodule.mem_span_singleton_self v₀)) _
      (hb ▸ (D.mem_borelSubalgebra_iff_forall_borelIdeal b).1
        ((D.rootVec_mem_borelSubalgebra_iff b).2 hi)))
  by_cases hi : b.IsPos i
  · exact iff_of_true (key i hi) (.inl hi)
  · let := R.indexNeg
    have h := lieAction_rootVec_neg_eq_zero_iff D hv (ne_zero_of_isStableLine hB)
      (key _ ((Base.IsPos.neg_iff_not b i).2 hi))
    have h1 : R.reflectionPerm (-i) (-i) = i := neg_neg i
    have h2 : R.coroot' (-i) μ = - R.coroot' i μ := by simp [RootPairing.coroot']
    rw [h1, h2, neg_eq_zero] at h
    exact h.trans (or_iff_right hi).symm

end Line

variable [ConnectedSpace (PrimeSpectrum H)] {l : X →+ ℤ} (hH : IsReductive k H)
  (B : BorelTorus k H X) (hl : B.IsDominant l)

include hH hl

/-- A dominant weight that is zero on the coroots of the Levi subgroup of `l` only. -/
theorem exists_isDominantWeight_of_isDominant : ∃ μ : X, B.IsDominantWeight μ ∧ 0 ≤ l μ ∧
      (l μ = 0 → ∀ α ∈ B.roots, l α = 0) ∧
      ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c μ = 0) := by
  obtain ⟨ι, _, R, hev, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨b, -, hb, hpos, -⟩ := D.exists_triangularFrame_borelLie
  have := Fintype.ofFinite ι
  let μ : X := ∑ i, l (R.root i) • R.root i
  have hμ (i : ι) : 2 * R.coroot i μ = l (R.root i) * ∑ j, R.coroot i (R.root j) ^ 2 := by
    rw [← two_mul_sum_apply_coroot hev l i, map_sum]
    simp only [map_zsmul, smul_eq_mul]
  have hsq (i : ι) : 0 < ∑ j, R.coroot i (R.root j) ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
      rw [show R.coroot i (R.root i) = 2 from (hev _ _).symm.trans (R.root_coroot_two i)]
      norm_num⟩
  have hc (i : ι) {c : X →+ ℤ} (hc : B.IsCoroot (R.root i) c) : c μ = R.coroot i μ :=
    (DFunLike.congr_fun (hc.unique B (hb.isCoroot i)) μ).trans (hev _ _)
  have hlμ : l μ = ∑ i, l (R.root i) ^ 2 := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, smul_eq_mul, sq]
  refine ⟨μ, ?_, hlμ ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _, fun h α hα => ?_,
    fun α hα c hα' => ?_⟩
  · rintro c ⟨α, hα, hα'⟩
    obtain ⟨i, -, rfl⟩ := hpos ▸ hα
    have h := mul_nonneg (hl _ hα) (hsq i).le
    rw [← hμ i] at h
    rw [hc i hα']
    omega
  · obtain ⟨i, rfl⟩ := hb.range_root.symm ▸ hα
    exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ => sq_nonneg _).1 (hlμ.symm.trans h) i (Finset.mem_univ i))
  · obtain ⟨i, -, rfl⟩ := hpos ▸ hα
    rw [hc i hα']
    have h := hμ i
    constructor <;> intro h0
    · rw [h0, zero_mul] at h
      omega
    · rw [h0, mul_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_right (hsq i).ne'

variable {μ : X} {V : FDComod k H} {v₀ : V} (hv : v₀ ∈ FDComod.weightSpace B.torus V μ)
  (hB : FDComod.IsStableLine B.borel (k ∙ v₀))

include hv hB

/-- The parabolic subgroup keeps the line of the highest weight. -/
theorem exists_groupLike_of_isStableLine
    (hμ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → l α = 0 → c μ = 0) :
    ∃ g : GroupLike k (ParabolicFunctions B.torus l),
      (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor V
        (V.coact v₀) = v₀ ⊗ₜ[k] (g : ParabolicFunctions B.torus l) := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨b, hb, hR⟩ := D.exists_hasBasedRootDatum
  have hkill (i : ι) (hi : 0 ≤ l (R.root i)) : V.lieAction (D.rootVec i) v₀ = 0 := by
    refine (lieAction_rootVec_eq_zero_iff hv hB D hb i).2 (or_iff_not_imp_left.2 fun h => ?_)
    let := R.indexNeg
    have hi' : R.root (-i) ∈ B.positiveRoots :=
      D.positiveRoots_eq hb ▸ Set.mem_image_of_mem _ ((Base.IsPos.neg_iff_not b i).2 h)
    have h1 := hl _ hi'
    have h2 : R.coroot' (-i) μ = 0 := hμ _ hi' _ (hR.isCoroot _) (by simp at h1 ⊢; omega)
    simpa [RootPairing.coroot'] using h2
  have hLie (ξ) (hξ : ∀ a ∈ attractorIdeal (innerAction B.torus) l,
      PointDerivation.toForm k H ξ a = 0) : V.lieAction ξ v₀ ∈ k ∙ v₀ := by
    have h : D.torusRootSpan {i | 0 ≤ l (R.root i)} ≤
        (k ∙ v₀).comap ((V.lieAction : PointDerivation k H →ₗ[k] Module.End k V).flip v₀) := by
      refine sup_le ?_ (Submodule.span_le.2 ?_)
      · rintro _ ⟨m, rfl⟩
        change V.lieAction (torusLie B.torus m) v₀ ∈ k ∙ v₀
        rw [V.lieAction_torusLie_of_mem hv]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₀)
      · rintro _ ⟨i, hi, rfl⟩
        change V.lieAction (D.rootVec i) v₀ ∈ k ∙ v₀
        rw [hkill i hi]
        exact zero_mem _
    exact h ((toSubmodule_idealLie_attractor D l).le hξ)
  exact exists_groupLike_of_act_mem (ne_zero_of_isStableLine hB) fun ψ hψ =>
    FDComod.act_mem_of_forall_lieAction_of_ideal (fun ξ hξ v hv => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [map_smul]
      exact Submodule.smul_mem _ c (hLie ξ hξ)) hψ (Submodule.mem_span_singleton_self v₀)

/-- The stabiliser of the line of the highest weight. -/
theorem pointHom_eq_zero_of_isStableLine
    (hμ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c μ = 0))
    {R : Type u} [CommRing R] [Algebra k R] (p : Points k H R) (c : R)
    (hp : pointAutHom p V (1 ⊗ₜ[k] v₀) = c • (1 ⊗ₜ[k] v₀ : R ⊗[k] V)) :
    ∀ a ∈ attractorIdeal (innerAction B.torus) l, pointHom p a = 0 := by
  obtain ⟨g, hg⟩ := exists_groupLike_of_isStableLine hH B hl hv hB fun α hα c hc => (hμ α hα c hc).1
  obtain ⟨J, _, hJ, hJ'⟩ := exists_isHopfIdeal_stabiliser (ne_zero_of_isStableLine hB)
  have hT : ∀ a ∈ J, B.torus a = 0 :=
    hJ' (Points.ofAlgHom k H (B.torus : H →ₐ[k] AddMonoidAlgebra k X)) _
      (pointAutHom_ofAlgHom_eq_smul (FDComod.mem_weightSpace.1 hv))
  have hP : J ≤ attractorIdeal (innerAction B.torus) l := fun a ha => by
    have h := hJ' (Points.ofAlgHom k H (Ideal.Quotient.mkₐ k
      (attractorIdeal (innerAction B.torus) l))) _ (pointAutHom_ofAlgHom_eq_smul hg) a ha
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  refine fun a ha => hJ' p c hp a (attractorIdeal_le_of_idealLie_le l (isStable_innerAction hT) hP
    (fun ξ hξ => ?_) ha)
  obtain ⟨ι, _, S, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨b, hb, hS⟩ := D.exists_hasBasedRootDatum
  have ht (m : X →+ k) : torusLie B.torus m ∈ idealLie k J := fun a ha => by
    rw [toForm_torusLie, hT a ha, map_zero]
  have h := D.eq_torusRootSpan (W := (idealLie k J).toSubmodule)
    (fun m _ h => (idealLie k J).lie_mem (ht m) h) ht
  refine (toSubmodule_idealLie_attractor D l).ge (D.torusRootSpan_mono (fun i hi => ?_) (h.le hξ))
  have h0 := (lieAction_rootVec_eq_zero_iff hv hB D hb i).1
    (lieAction_rootVec_eq_zero_of_mem hv (FDComod.forall_act_mem_iff_coeffMap_mem.2
      (fun η hη => hJ η (hη v₀ (Submodule.mem_span_singleton_self v₀))) _ hi))
  have hpos (i : ι) (hi : b.IsPos i) : S.root i ∈ B.positiveRoots :=
    D.positiveRoots_eq hb ▸ Set.mem_image_of_mem _ hi
  by_cases hi : b.IsPos i
  · exact hl _ (hpos i hi)
  · let := S.indexNeg
    have hi' := hpos _ ((Base.IsPos.neg_iff_not b i).2 hi)
    have h1 : l (S.root (-i)) = 0 := (hμ _ hi' _ (hS.isCoroot _)).2 (by
      simpa [RootPairing.coroot'] using h0.resolve_left hi)
    simp at h1
    exact h1.ge

omit hv hB

/-- Every such weight is the character of a cell function. -/
theorem exists_isCellFunction_of_isDominantWeight (hμ : B.IsDominantWeight μ)
    (hlμ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c μ = 0)) :
    ∃ (d : H) (g : GroupLike k (ParabolicFunctions B.torus l)), IsCellFunction B.torus l d g ∧
      B.torus d = AddMonoidAlgebra.single μ 1 ∧
      parabolicCocharacter B.torus l g = AddMonoidAlgebra.single (l μ) 1 := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨V, _, L, hL, hLμ⟩ := BorelTorus.exists_simple_isHighestWeight D hμ
  obtain ⟨⟨v₀, hv₀⟩, -, hspan⟩ := finrank_eq_one_iff'.1 hL.1
  obtain rfl : L = k ∙ v₀ := le_antisymm
    (fun x hx => Submodule.mem_span_singleton.2 ((hspan ⟨x, hx⟩).imp fun _ => congrArg Subtype.val))
    ((Submodule.span_singleton_le_iff_mem _ _).2 hv₀)
  replace hv₀ := hLμ hv₀
  have h0 := ne_zero_of_isStableLine hL
  obtain ⟨g, hg⟩ := exists_groupLike_of_isStableLine hH B hl hv₀ hL
    fun α hα c hc => (hlμ α hα c hc).1
  obtain ⟨d, hd⟩ := exists_isCellFunction hH B hl h0 hg
    (pointHom_eq_zero_of_isStableLine hH B hl hv₀ hL hlμ)
  have hT : B.torus d = AddMonoidAlgebra.single μ 1 := by
    let ψ := quotientHom B.torus fun a ha => apply_eq_zero_of_mem_fixedIdeal B.torus l
      (attractorIdeal_le_fixedIdeal (innerAction B.torus) l ha)
    have h : B.torus.toCoalgHom.toLinearMap = ψ.toCoalgHom.toLinearMap ∘ₗ
      (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap := rfl
    have h1 := FDComod.mem_weightSpace.1 hv₀
    rw [h, LinearMap.lTensor_comp_apply, hg, LinearMap.lTensor_tmul] at h1
    obtain ⟨c, hc⟩ := Module.Projective.exists_dual_eq_one k h0
    have h2 := congrArg (fun t => TensorProduct.lid k _ (c.rTensor (AddMonoidAlgebra k X) t)) h1
    simp only [LinearMap.rTensor_tmul, hc, TensorProduct.lid_tmul, one_smul] at h2
    exact (congrArg ψ hd.mk_eq).trans h2
  refine ⟨d, g, hd, hT, ?_⟩
  rw [← hd.mk_eq]
  change AddMonoidAlgebra.mapDomainBialgHom k l (B.torus d) = _
  rw [hT]
  exact AddMonoidAlgebra.mapDomain_single

end MainEquivalence
