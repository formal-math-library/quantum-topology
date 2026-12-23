import Canon.Lemmas.SU2Rep.LocusOrientation
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.SignDet

/-!
# Orientation signs and intersection signs in the irreducible locus

An orientation of the irreducible locus has a sign at each class, read against the standard
orientation of its model space. For two maps between loci that send crossed homomorphisms to
crossed homomorphisms the sign of an intersection is a product of these signs and of the signs
of three determinants of derivatives of trace functions.

## Main definitions and results

* `SU2Rep.locusSign`
* `SU2Rep.HasTangentCharts.locusSign_eq_sign`
* `SU2Rep.intersectionSign_eq_sign`
-/

open Matrix Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace SU2Rep

/-- The standard orientation of the model space. -/
def modelOrientation (n : ℕ) :
    _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
  (Manifold.Orientation.euclidean n).toFun 0

/-- The standard orientation is that of the standard basis. -/
theorem modelOrientation_eq (n : ℕ) : modelOrientation n =
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation := by
  rw [Basis.orientation_reindex]
  rfl

variable {Γ : Type*} [Group Γ] {n : ℕ} [HasTraceCharts Γ n]

open scoped Classical in
/-- The sign of an orientation of the locus at a class, against the standard orientation. -/
def locusSign (o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)) (ξ : irreducibleLocus Γ) :
    SignType :=
  if (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) from o.toFun ξ) = modelOrientation n then 1
  else -1

/-- The sign is not zero. -/
theorem locusSign_mul_self (o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ))
    (ξ : irreducibleLocus Γ) : locusSign o ξ * locusSign o ξ = 1 := by
  unfold locusSign
  split_ifs <;> rfl

/-- The opposite orientation has the opposite sign. -/
theorem locusSign_neg (o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ))
    (ξ : irreducibleLocus Γ) : locusSign (-o) ξ = -locusSign o ξ := by
  classical
  exact Manifold.ite_neg_eq_orientation (modelOrientation n) _

/-- Where trace functions are positive coordinates, the sign is that of the determinant, in the
preferred chart, of a frame along which they increase. -/
theorem HasTangentCharts.locusSign_eq_sign (hΓ : HasTangentCharts Γ n)
    {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    {γ : Fin n → Γ}
    (hγ : o.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord γ) ⟨RepSpace.mk ρ, hρ⟩)
    {f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ j, f j ∈ cocycles ρ)
    (hpos : 0 < traceTangentDet ρ γ f) :
    locusSign o ⟨RepSpace.mk ρ, hρ⟩ =
      SignType.sign (traceTangentDet ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) f) := by
  classical
  have h := (Manifold.carriesOrientation_iff_sign_det (modelOrientation n)
    (o.toFun ⟨RepSpace.mk ρ, hρ⟩) (modelOrientation n)
    (HasTangentCharts.traceJacobian γ ⟨RepSpace.mk ρ, hρ⟩)).1 hγ
  rw [if_pos rfl] at h
  change 1 = locusSign o ⟨RepSpace.mk ρ, hρ⟩ *
    SignType.sign (HasTangentCharts.traceJacobian γ ⟨RepSpace.mk ρ, hρ⟩).det at h
  have h2 : (1 : SignType) = SignType.sign (traceTangentDet ρ γ f) := (sign_pos hpos).symm
  rw [hΓ.traceTangentDet_eq_det_mfderiv_mul hρ γ hf, sign_mul] at h2
  revert h h2
  generalize locusSign o ⟨RepSpace.mk ρ, hρ⟩ = a
  generalize SignType.sign (HasTangentCharts.traceJacobian γ ⟨RepSpace.mk ρ, hρ⟩).det = b
  generalize SignType.sign
    (traceTangentDet ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) f) = c
  revert a b c
  decide

/-- The sum of two model spaces as one model space. -/
def modelAppend {nA nB n : ℕ} (hn : nA + nB = n) :
    (EuclideanSpace ℝ (Fin nA) × EuclideanSpace ℝ (Fin nB)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((WithLp.linearEquiv 2 ℝ (Fin nA → ℝ)).prodCongr (WithLp.linearEquiv 2 ℝ (Fin nB → ℝ))).trans
    ((LinearEquiv.sumArrowLequivProdArrow (Fin nA) (Fin nB) ℝ ℝ).symm.trans
      ((LinearEquiv.funCongrLeft ℝ ℝ (finSumFinEquiv.trans (finCongr hn))).symm.trans
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm))

/-- The coordinates in the sum of two model spaces. -/
theorem modelAppend_apply {nA nB n : ℕ} (hn : nA + nB = n) (u : EuclideanSpace ℝ (Fin nA))
    (v : EuclideanSpace ℝ (Fin nB)) (s : Fin nA ⊕ Fin nB) :
    modelAppend hn (u, v) (finSumFinEquiv.trans (finCongr hn) s) =
      Sum.elim (fun i => u i) (fun i => v i) s := by
  simp [modelAppend, LinearEquiv.funCongrLeft, LinearMap.funLeft]
  rcases s with i | i <;> simp

/-- The first coordinates in the sum of two model spaces. -/
theorem modelAppend_castAdd {nA nB n : ℕ} (hn : nA + nB = n) (u : EuclideanSpace ℝ (Fin nA))
    (v : EuclideanSpace ℝ (Fin nB)) (i : Fin nA) :
    modelAppend hn (u, v) (Fin.cast hn (Fin.castAdd nB i)) = u i := by
  simpa using modelAppend_apply hn u v (Sum.inl i)

/-- The last coordinates in the sum of two model spaces. -/
theorem modelAppend_natAdd {nA nB n : ℕ} (hn : nA + nB = n) (u : EuclideanSpace ℝ (Fin nA))
    (v : EuclideanSpace ℝ (Fin nB)) (i : Fin nB) :
    modelAppend hn (u, v) (Fin.cast hn (Fin.natAdd nA i)) = v i := by
  simpa using modelAppend_apply hn u v (Sum.inr i)

/-- The product of the standard orientations is the standard orientation. -/
theorem congr_modelAppend_prod {nA nB n : ℕ} (hn : nA + nB = n) :
    _root_.Orientation.congr (modelAppend hn)
      (_root_.Orientation.prod (modelOrientation nA) (modelOrientation nB)) =
        modelOrientation n := by
  rw [modelOrientation_eq, modelOrientation_eq, modelOrientation_eq,
    _root_.Orientation.prod_basis_orientation, _root_.Orientation.congr_basis_orientation]
  congr 1
  apply Basis.eq_of_apply_eq
  intro k
  refine PiLp.ext fun p => ?_
  obtain ⟨s, rfl⟩ := (finSumFinEquiv.trans (finCongr hn)).surjective p
  simp only [Basis.reindex_apply, Basis.map_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  obtain ⟨t, ht⟩ : ∃ t, (finSumFinEquiv.trans (finCongr hn)) t =
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm).symm k :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  have hk : ((_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin nA))
      (EuclideanSpace ℝ (Fin nB))).symm
      ((finCongr (modelAppend hn).finrank_eq).symm k)) =
      t.map (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := nA)).symm)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := nB)).symm) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    have := congrArg Fin.val ht
    rcases t with i | i <;>
      simp [_root_.Orientation.finSumFinrankEquiv] at this ⊢ <;> omega
  rw [hk, ← ht]
  rcases t with i | i <;> rcases s with j | j <;>
    simp [modelAppend_castAdd, modelAppend_natAdd, Fin.ext_iff] <;> omega

variable {ΓA ΓB : Type*} [Group ΓA] [Group ΓB] {nA nB : ℕ} [HasTraceCharts ΓA nA]
  [HasTraceCharts ΓB nB]

/-- The sign of an intersection in the locus, from frames of crossed homomorphisms and the
crossed homomorphisms to which the differentials send their members. -/
theorem intersectionSign_eq_sign (hn : nA + nB = n)
    (oA : Manifold.Orientation (𝓡 nA) (irreducibleLocus ΓA))
    (oB : Manifold.Orientation (𝓡 nB) (irreducibleLocus ΓB))
    (oN : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ))
    {f : irreducibleLocus ΓA → irreducibleLocus Γ} {g : irreducibleLocus ΓB → irreducibleLocus Γ}
    {ρA : ΓA →* specialUnitaryGroup (Fin 2) ℂ} (hρA : RepSpace.mk ρA ∈ irreducibleLocus ΓA)
    {ρB : ΓB →* specialUnitaryGroup (Fin 2) ℂ} (hρB : RepSpace.mk ρB ∈ irreducibleLocus ΓB)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    (hfa : f ⟨RepSpace.mk ρA, hρA⟩ = ⟨RepSpace.mk ρ, hρ⟩)
    (hgb : g ⟨RepSpace.mk ρB, hρB⟩ = ⟨RepSpace.mk ρ, hρ⟩)
    {fA : Fin nA → ΓA → Matrix (Fin 2) (Fin 2) ℂ} {fB : Fin nB → ΓB → Matrix (Fin 2) (Fin 2) ℂ}
    {GA : Fin nA → Γ → Matrix (Fin 2) (Fin 2) ℂ} {GB : Fin nB → Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hdf : ∀ j, mfderiv (𝓡 nA) (𝓡 n) f ⟨RepSpace.mk ρA, hρA⟩ (tangentOfCocycle hρA (fA j)) =
      tangentOfCocycle (n := n) hρ (GA j))
    (hdg : ∀ j, mfderiv (𝓡 nB) (𝓡 n) g ⟨RepSpace.mk ρB, hρB⟩ (tangentOfCocycle hρB (fB j)) =
      tangentOfCocycle (n := n) hρ (GB j))
    (hA : traceTangentDet ρA (chartWords (n := nA) ⟨RepSpace.mk ρA, hρA⟩) fA ≠ 0)
    (hB : traceTangentDet ρB (chartWords (n := nB) ⟨RepSpace.mk ρB, hρB⟩) fB ≠ 0) :
    Manifold.intersectionSign oA oB oN f g ⟨RepSpace.mk ρA, hρA⟩ ⟨RepSpace.mk ρB, hρB⟩ =
      (((locusSign oA ⟨RepSpace.mk ρA, hρA⟩ *
          SignType.sign (traceTangentDet ρA (chartWords (n := nA) ⟨RepSpace.mk ρA, hρA⟩) fA)) *
        (locusSign oB ⟨RepSpace.mk ρB, hρB⟩ *
          SignType.sign (traceTangentDet ρB (chartWords (n := nB) ⟨RepSpace.mk ρB, hρB⟩) fB)) *
        (locusSign oN ⟨RepSpace.mk ρ, hρ⟩ *
          SignType.sign (traceTangentDet ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩)
            ((Sum.elim GA GB) ∘ (finSumFinEquiv.trans (finCongr hn)).symm)))) : SignType) := by
  classical
  set a : irreducibleLocus ΓA := ⟨RepSpace.mk ρA, hρA⟩
  set b : irreducibleLocus ΓB := ⟨RepSpace.mk ρB, hρB⟩
  set K := modelAppend hn
  set L := Manifold.sumDeriv (𝓡 nA) (𝓡 nB) (𝓡 n) f g a b
  set M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := L ∘ₗ K.symm.toLinearMap
  set e := finSumFinEquiv.trans (finCongr hn)
  set wA := chartWords (n := nA) a
  set wB := chartWords (n := nB) b
  set w := chartWords (n := n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ)
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j => Sum.elim
    (fun i => K (traceTangent ρA wA (fA i), 0)) (fun i => K (0, traceTangent ρB wB (fB i)))
    (e.symm j)
  have hMv : ∀ j, M (v j) = traceTangent ρ w ((Sum.elim GA GB ∘ e.symm) j) := by
    intro j
    obtain ⟨s, rfl⟩ := e.surjective j
    rcases s with i | i
    · simp only [v, M, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      refine (Manifold.sumDeriv_apply f g a b _ _).trans ?_
      rw [show (mfderiv (𝓡 nB) (𝓡 n) g b) (0 : EuclideanSpace ℝ (Fin nB)) = 0 from map_zero _]
      exact (add_zero _).trans (hdf i)
    · simp only [v, M, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      refine (Manifold.sumDeriv_apply f g a b _ _).trans ?_
      rw [show (mfderiv (𝓡 nA) (𝓡 n) f a) (0 : EuclideanSpace ℝ (Fin nA)) = 0 from map_zero _]
      exact (zero_add _).trans (hdg i)
  have hdet : traceTangentDet ρ w (Sum.elim GA GB ∘ e.symm) =
      LinearMap.det M * (traceTangentDet ρA wA fA * traceTangentDet ρB wB fB) := by
    have hv : (Matrix.of fun i j => v j i).submatrix e e =
        fromBlocks (Matrix.of fun i j => traceTangent ρA wA (fA j) i) 0 0
          (Matrix.of fun i j => traceTangent ρB wB (fB j) i) := by
      ext (i | i) (j | j) <;> simp [v, e, K, modelAppend_castAdd, modelAppend_natAdd]
    unfold traceTangentDet
    rw [← det_fromBlocks_zero₁₂, ← hv, det_submatrix_equiv_self, ← det_of_apply_linearMap]
    simp only [hMv]
  have hrhs : (locusSign oA a * SignType.sign (traceTangentDet ρA wA fA)) *
        (locusSign oB b * SignType.sign (traceTangentDet ρB wB fB)) *
        (locusSign oN ⟨RepSpace.mk ρ, hρ⟩ *
          SignType.sign (traceTangentDet ρ w (Sum.elim GA GB ∘ e.symm))) =
      locusSign oA a * locusSign oB b * locusSign oN ⟨RepSpace.mk ρ, hρ⟩ *
        SignType.sign (LinearMap.det M) := by
    have hsq : ∀ x : ℝ, x ≠ 0 → SignType.sign x * SignType.sign x = 1 := fun x hx => by
      rcases lt_or_gt_of_ne hx with h | h
      · rw [sign_neg h]; rfl
      · rw [sign_pos h]; rfl
    rw [hdet, sign_mul, sign_mul]
    have key : ∀ x y z p q d : SignType, p * p = 1 → q * q = 1 →
        x * p * (y * q) * (z * (d * (p * q))) = x * y * z * d := by decide
    exact key _ _ _ _ _ _ (hsq _ hA) (hsq _ hB)
  rw [hrhs]
  by_cases hbij : Function.Bijective L
  · have hMbij : Function.Bijective M := hbij.comp K.symm.bijective
    have hM0 : LinearMap.det M ≠ 0 := by
      intro h0
      exact (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0) (LinearMap.ker_eq_bot.2 hMbij.1)
    unfold Manifold.intersectionSign
    rw [dif_pos ⟨hfa.trans hgb.symm, hbij⟩]
    set pA : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin nA))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin nA)))) := oA.toFun a with hpA
    set pB : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin nB))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin nB)))) := oB.toFun b with hpB
    set pN : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := oN.toFun ⟨RepSpace.mk ρ, hρ⟩ with hpN
    set u := _root_.Orientation.congr K (_root_.Orientation.prod pA pB) with hu
    have hcarry : _root_.Orientation.congr (LinearEquiv.ofBijective _ hbij)
        (_root_.Orientation.prod pA pB) = pN ↔
        Manifold.CarriesOrientation u pN (LinearMap.toContinuousLinearMap M) := by
      have htr : LinearEquiv.ofBijective _ hbij = K.trans (LinearEquiv.ofBijective M hMbij) := by
        apply LinearEquiv.toLinearMap_injective
        exact LinearMap.ext fun p => by simp [M, L]
      rw [htr, _root_.Orientation.congr_trans_apply]
      constructor
      · exact fun h => ⟨LinearEquiv.ofBijective M hMbij, fun _ => rfl, h⟩
      · rintro ⟨A, hA', h⟩
        have : A = LinearEquiv.ofBijective M hMbij := LinearEquiv.ext fun p => hA' p
        rw [this] at h
        exact h
    have husign : (if u = modelOrientation n then (1 : SignType) else -1) =
        locusSign oA a * locusSign oB b := by
      have hKA : _root_.Orientation.congr K
          (_root_.Orientation.prod (modelOrientation nA) (modelOrientation nB)) =
          modelOrientation n := congr_modelAppend_prod hn
      have hne : ∀ {m : ℕ}, -modelOrientation m ≠ modelOrientation m :=
        fun {m} h => Module.Ray.ne_neg_self _ h.symm
      unfold locusSign
      rcases _root_.Orientation.eq_or_eq_neg pA (modelOrientation nA) (Fintype.card_fin _) with
        hx | hx <;>
      rcases _root_.Orientation.eq_or_eq_neg pB (modelOrientation nB) (Fintype.card_fin _) with
        hy | hy <;>
      · simp only [← hpA, ← hpB, hu, hx, hy, _root_.Orientation.prod_neg_left,
          _root_.Orientation.prod_neg_right, _root_.Orientation.congr_neg,
          _root_.Orientation.neg_neg_eq, hKA, hne, if_true, if_false]
        rfl
    have hiff := Manifold.carriesOrientation_iff_sign_det (modelOrientation n) u pN
      (LinearMap.toContinuousLinearMap M)
    have hM' : ((LinearMap.toContinuousLinearMap M : EuclideanSpace ℝ (Fin n) →L[ℝ] _) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = M := rfl
    rw [husign, hM'] at hiff
    have hN' : (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) from oN.toFun (f a)) = pN := by
      rw [hfa]
    have hsN : (if pN = modelOrientation n then (1 : SignType) else -1) =
        locusSign oN ⟨RepSpace.mk ρ, hρ⟩ := rfl
    rw [hsN] at hiff
    change (if _root_.Orientation.congr (LinearEquiv.ofBijective _ hbij)
      (_root_.Orientation.prod pA pB) = (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) from oN.toFun (f a)) then (1 : ℤ) else -1) = _
    rw [hN']
    have hsd : SignType.sign (LinearMap.det M) ≠ 0 := sign_ne_zero.2 hM0
    have h1 := locusSign_mul_self oA a
    have h2 := locusSign_mul_self oB b
    have h3 := locusSign_mul_self oN ⟨RepSpace.mk ρ, hρ⟩
    have key : ∀ x y z d : SignType, x * x = 1 → y * y = 1 → z * z = 1 → d ≠ 0 →
        (z = x * y * d → x * y * z * d = 1) ∧ (z ≠ x * y * d → x * y * z * d = -1) := by decide
    split_ifs with h
    · rw [(key _ _ _ _ h1 h2 h3 hsd).1 (hiff.1 (hcarry.1 h))]
      rfl
    · rw [(key _ _ _ _ h1 h2 h3 hsd).2 fun h' => h (hcarry.2 (hiff.2 h'))]
      rfl
  · rw [Manifold.intersectionSign_of_not_bijective hbij]
    have h0 : LinearMap.det M = 0 := by
      by_contra h0
      refine hbij ?_
      have hu : IsUnit M := (LinearMap.isUnit_iff_isUnit_det _).2 (Ne.isUnit h0)
      have := ((Module.End.isUnit_iff _).1 hu).comp K.bijective
      simpa [M, Function.comp_def] using this
    rw [h0, sign_zero, mul_zero]
    rfl

end SU2Rep

end
