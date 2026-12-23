import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.AlgebraicGroup.GeneralLinearSmooth
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive

/-!
# Irreducible representations and reductive groups

An affine algebraic group with a faithful irreducible representation is reductive: by Kolchin's
theorem a normal subgroup with unipotent points fixes a vector other than zero, and the fixed
vectors are a subrepresentation.  So the general linear group is reductive over every field.

## Main results

* `HopfAlgebra.isReductive_of_irreducible`: the theorem.
* `HopfAlgebra.isReductive_coordRing`, `HopfAlgebra.connectedSpace_coordRing`: the general linear
  group.
-/

universe u

open TensorProduct WithConv

noncomputable section

namespace HopfAlgebra

section

variable {K B : Type u} [Field K] [CommRing B] [HopfAlgebra K B] {n : ℕ} {c : Fin n → Fin n → B}

/-- The matrix of a point. -/
def entryHom (hc : FDComod.IsComatrix (k := K) c) :
    WithConv (B →ₐ[K] K) →* Matrix (Fin n) (Fin n) K where
  toFun g := Matrix.of fun i j => g.ofConv (c i j)
  map_one' := by
    ext i j
    simp [AlgHom.convOne_apply, hc.2, Matrix.one_apply]
  map_mul' g h := by
    ext i j
    simp [AlgHom.convMul_apply, hc.1, Matrix.mul_apply]

/-- Unipotent points have unipotent matrices. -/
theorem isNilpotent_entryHom_sub_one (hc : FDComod.IsComatrix (k := K) c)
    {g : WithConv (B →ₐ[K] K)} (hg : IsUnipotentPoint K g.ofConv) :
    IsNilpotent (entryHom hc g - 1) := by
  have h (N : ℕ) (i j : Fin n) : (((rightTranslation K g.ofConv).toLinearMap - 1) ^ N) (c i j) =
      ∑ l, ((entryHom hc g - 1) ^ N) l j • c i l := by
    induction N generalizing j with
    | zero => simp [Matrix.one_apply]
    | succ N ih =>
      have h₁ : rightTranslation K g.ofConv (c i j) = ∑ l, entryHom hc g l j • c i l := by
        simp [rightTranslation, hc.1, entryHom]
      rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
        AlgHom.toLinearMap_apply, h₁, map_sub, map_sum, ih]
      simp only [map_smul, ih, pow_succ, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        mul_sub, Finset.sum_sub_distrib, sub_smul, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      simp [mul_comm]
  choose N hN using fun p : Fin n × Fin n => hg (c p.1 p.2)
  refine ⟨Finset.univ.sup N, ?_⟩
  ext i j
  have h₁ := congrArg (Coalgebra.counit (R := K)) (h (Finset.univ.sup N) i j)
  have h₂ : N (i, j) ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ (i, j))
  rw [← Nat.sub_add_cancel h₂, pow_add, Module.End.mul_apply, hN (i, j),
    Nat.sub_add_cancel h₂] at h₁
  simpa [hc.2, eq_comm] using h₁

variable [IsAlgClosed K] [Algebra.FiniteType K B] (hc : FDComod.IsComatrix (k := K) c)
  (hinj : ∀ f g : B →ₐ[K] K, (∀ i j, f (c i j) = g (c i j)) → f = g)
  (hirr : ∀ W : Submodule K (Fin n → K), W ≠ ⊥ →
    (∀ g : WithConv (B →ₐ[K] K), ∀ w ∈ W, (entryHom hc g).mulVec w ∈ W) → W = ⊤)

include hinj hirr in
/-- A normal subgroup with unipotent points is trivial, if the group has a faithful irreducible
representation. -/
theorem ker_counit_le_of_irreducible {J : Ideal B} (hJ : IsSmoothConnectedNormal K J)
    (hu : ∀ h : B →ₐ[K] K, (∀ b ∈ J, h b = 0) → IsUnipotentPoint K h) :
    RingHom.ker (Bialgebra.counitAlgHom K B) ≤ J := by
  have := hJ.smooth
  let S : Submonoid (WithConv (B →ₐ[K] K)) :=
    { carrier := {g | ∀ b ∈ J, g.ofConv b = 0}
      one_mem' := fun b hb => hJ.isHopfIdeal.counit_eq_zero hb
      mul_mem' := fun {g h} hg hh b hb => SatakeCategory.mul_apply_eq_zero hJ.isHopfIdeal hg hh hb }
  let W : Submodule K (Fin n → K) :=
    { carrier := {v | ∀ s ∈ S, (entryHom hc s).mulVec v = v}
      add_mem' := fun hv hw s hs => by rw [Matrix.mulVec_add, hv s hs, hw s hs]
      zero_mem' := fun s _ => Matrix.mulVec_zero _
      smul_mem' := fun a v hv s hs => by rw [Matrix.mulVec_smul, hv s hs] }
  have hW : W = ⊤ := by
    rcases subsingleton_or_nontrivial (Fin n → K) with _ | _
    · exact Subsingleton.elim _ _
    obtain ⟨v, -, hv, hv'⟩ := Module.End.exists_ne_zero_forall_eq_self_of_isNilpotent
      (S.map ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] _).toMonoidHom.comp
        (entryHom hc))) (by
          rintro _ ⟨s, hs, rfl⟩
          have h := (isNilpotent_entryHom_sub_one hc (hu _ hs)).map
            (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] _)
          rwa [map_sub, map_one] at h) ⊤ top_ne_bot fun _ _ _ _ => trivial
    refine hirr W (fun h => hv ?_) fun g w hw s hs => ?_
    · exact (Submodule.mem_bot K).1 (h ▸ fun s hs => hv' _ ⟨s, hs, rfl⟩ : v ∈ (⊥ : Submodule K _))
    · have h := hw _ (hJ.normal K (toUnits g)⁻¹ (toUnits s) hs)
      have h' := congrArg (entryHom hc g).mulVec h
      rw [Matrix.mulVec_mulVec, ← map_mul] at h'
      rw [Matrix.mulVec_mulVec, ← map_mul]
      simpa [mul_assoc] using h'
  refine HopfPoint.ker_counit_le_of_forall_eq_counit hJ.isHopfIdeal fun x hx =>
    hinj _ _ fun i j => ?_
  have h := congrFun ((hW.ge trivial : Pi.single j 1 ∈ W) (toConv x) hx) i
  rw [Matrix.mulVec_single_one] at h
  exact h.trans ((Pi.single_apply _ _ _).trans (hc.2 i j).symm)

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {n : ℕ}
  {c : Fin n → Fin n → H}

/-- **A group with a faithful irreducible representation is reductive.** -/
theorem isReductive_of_irreducible (hc : FDComod.IsComatrix (k := k) c)
    (hinj : ∀ f g : H →ₐ[k] AlgebraicClosure k, (∀ i j, f (c i j) = g (c i j)) → f = g)
    (hirr : ∀ W : Submodule (AlgebraicClosure k) (Fin n → AlgebraicClosure k), W ≠ ⊥ →
      (∀ g : H →ₐ[k] AlgebraicClosure k, ∀ w ∈ W,
        (Matrix.of fun i j => g (c i j)).mulVec w ∈ W) → W = ⊤) : IsReductive k H := by
  let K := AlgebraicClosure k
  let c' : Fin n → Fin n → K ⊗[k] H := fun i j => 1 ⊗ₜ c i j
  have hc' : FDComod.IsComatrix (k := K) c' := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · simp only [c']
      rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, hc.1]
      simp [tmul_sum]
    · refine (HopfPoint.counit_one_tmul (k := k) _).trans ?_
      rw [hc.2, apply_ite (algebraMap k K), map_one, map_zero]
  refine ⟨‹_›, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact
      { isHopfIdeal := HopfPoint.isHopfIdeal_ker_counit K _
        smooth := HopfPoint.smooth_quotient_ker_counit K _
        connected := HopfPoint.connectedSpace_quotient_ker_counit K _
        normal := fun R _ _ g h hh => by
          rw [(HopfPoint.forall_mem_ker_counit_iff h).1 hh, mul_one, mul_inv_cancel]
          exact (HopfPoint.forall_mem_ker_counit_iff 1).2 rfl }
  · intro h hh b
    refine ⟨1, ?_⟩
    rw [HopfPoint.eq_counitAlgHom_of_forall_mem_ker hh, pow_one]
    exact sub_eq_zero.2 (DFunLike.congr_fun HopfPoint.translate_counit b)
  rintro J ⟨hJ, hu⟩
  have : Algebra.FiniteType K (K ⊗[k] H) := Algebra.FiniteType.baseChange _
  refine ker_counit_le_of_irreducible hc' (fun f g h => HopfPoint.baseChange_algHom_ext fun a =>
    DFunLike.congr_fun (hinj ((f.restrictScalars k).comp Algebra.TensorProduct.includeRight)
      ((g.restrictScalars k).comp Algebra.TensorProduct.includeRight) h) a)
    (fun W hW h => hirr W hW fun g w hw => ?_) hJ hu
  have h' := h (toConv (HopfPoint.baseChangePoint k K g)) w hw
  have e : entryHom hc' (toConv (HopfPoint.baseChangePoint k K g)) =
      Matrix.of fun i j => g (c i j) := by
    ext i j
    exact HopfPoint.baseChangePoint_one_tmul _ _ _ _
  rwa [e] at h'

variable (k n)

omit [Algebra.Smooth k H] in
/-- The general linear group is connected. -/
theorem connectedSpace_coordRing :
    ConnectedSpace (PrimeSpectrum (Module.GeneralLinearBasis.CoordRing k n)) := by
  obtain ⟨e⟩ := Module.GeneralLinearBasis.exists_algEquiv_away_det k n
  have h : (Matrix.of fun i j => MvPolynomial.X (i, j) :
      Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k)).det ≠ 0 :=
    Matrix.det_mvPolynomialX_ne_zero (Fin n) k
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h)
  have : IsDomain (Module.GeneralLinearBasis.CoordRing k n) := e.toMulEquiv.isDomain
  infer_instance

/-- **The general linear group is reductive.** -/
theorem isReductive_coordRing : IsReductive k (Module.GeneralLinearBasis.CoordRing k n) := by
  have : Algebra.Smooth k (Module.GeneralLinearBasis.CoordRing k n) :=
    have := (Module.GeneralLinearBasis.isStandardSmoothOfRelativeDimension k n).isStandardSmooth
    inferInstance
  refine isReductive_of_irreducible (c := GeneralLinearQuotient.entry k n)
    ⟨comul_entry, counit_entry⟩ (fun f g h => GeneralLinearQuotient.algHom_ext h) fun W hW h => ?_
  obtain ⟨v, hv, hv'⟩ := W.ne_bot_iff.1 hW
  refine eq_top_iff.2 fun w _ => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · exact W.zero_mem
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.toSpanNonzeroSingleton _ _ v hv').symm.trans
      (LinearEquiv.toSpanNonzeroSingleton (AlgebraicClosure k) _ w hw))
  let U : (Matrix (Fin n) (Fin n) (AlgebraicClosure k))ˣ := Units.map
    (LinearMap.toMatrixAlgEquiv' : _ ≃ₐ[AlgebraicClosure k] _).toMonoidHom
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have h₁ : (Matrix.of fun i j => (Module.GeneralLinearBasis.points k n _).symm U
      (GeneralLinearQuotient.entry k n i j)) = U.1 :=
    Matrix.ext fun i j => Module.GeneralLinearBasis.points_symm_apply _ U false i j
  have h₂ : U.1.mulVec v = w := by
    refine (LinearMap.toMatrix'_mulVec _ v).trans ?_
    refine (he ⟨v, Submodule.mem_span_singleton_self v⟩).symm.trans ?_
    exact (congrArg (fun a : AlgebraicClosure k => a • w)
      (LinearEquiv.coord_self _ _ v hv')).trans (one_smul _ w)
  exact h₂ ▸ h₁ ▸ h ((Module.GeneralLinearBasis.points k n _).symm U) v hv

end HopfAlgebra
