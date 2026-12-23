/-
Positive linear coordinates on the tangent spaces of an oriented three-manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Positive coordinates

Positive coordinates on an open set `W` of an oriented three-manifold are linear maps of the
tangent spaces onto `ℝ³`, continuous on the tangent bundle over `W`, whose inverses send the
standard basis to positive bases.  The differential of a smooth map to `ℝ³` gives such
coordinates where it is positive; the sign is locally constant where it is bijective.

## Main definitions

* `Manifold.IsPositiveCoordAt`: a linear map of a tangent space is positive.
* `Manifold.IsPositiveCoordinates`: positive coordinates on a set.

## Main results

* `Manifold.IsPositiveCoordinates.continuousOn_read`: reading in coordinates is continuous.
* `Manifold.continuousOn_mfderiv_snd`: differentials are continuous on the tangent bundle.
* `Manifold.eventually_isPositiveCoordAt_iff`: the sign is locally constant.
-/

open Module Set Filter Bundle
open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (hE : finrank ℝ E = 3) (o : Orientation I M)

/-- The linear map `T` of the tangent space at `q` to `ℝ³` is bijective and its inverse sends
the standard basis to a positive one. -/
def IsPositiveCoordAt (q : M) (T : TangentSpace I q →L[ℝ] Fin 3 → ℝ) : Prop :=
  ∃ P : (Fin 3 → ℝ) ≃L[ℝ] E,
    (((Pi.basisFun ℝ (Fin 3)).reindex (finCongr hE.symm)).map P.toLinearEquiv :
      Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I q)).orientation = o.toFun q ∧ ∀ v, T (P v) = v

/-- The maps `L q` are positive coordinates on the open set `W`. -/
def IsPositiveCoordinates (W : Set M) (L : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ) : Prop :=
  IsOpen W ∧ ContinuousOn (fun p : TangentBundle I M => L p.1 p.2) (TotalSpace.proj ⁻¹' W) ∧
    ∀ q ∈ W, IsPositiveCoordAt hE o q (L q)

variable {hE o}

/-- A positive map is invertible. -/
theorem IsPositiveCoordAt.isInvertible {q : M} {T : TangentSpace I q →L[ℝ] Fin 3 → ℝ}
    (h : IsPositiveCoordAt hE o q T) : T.IsInvertible := by
  obtain ⟨P, -, hP⟩ := h
  refine ⟨P.symm, ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ : ∃ w, P w = v := ⟨P.symm v, P.apply_symm_apply v⟩
  exact (P.symm_apply_apply w).trans (hP w).symm

/-- Positive coordinates stay so on an open subset. -/
theorem IsPositiveCoordinates.mono {W W' : Set M}
    {L : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ} (h : IsPositiveCoordinates hE o W L)
    (hW' : IsOpen W') (hsub : W' ⊆ W) : IsPositiveCoordinates hE o W' L :=
  ⟨hW', h.2.1.mono (preimage_mono hsub), fun q hq => h.2.2 q (hsub hq)⟩

section Read

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- A fibrewise linear map continuous on the bundle over `W` sends continuous fields to
continuous functions. -/
theorem continuousOn_apply_field {W : Set M} {A : ∀ q : M, TangentSpace I q →L[ℝ] F}
    (hA : ContinuousOn (fun p : TangentBundle I M => A p.1 p.2) (TotalSpace.proj ⁻¹' W))
    {v : ∀ q : M, TangentSpace I q} {s : Set M} (hs : s ⊆ W)
    (hv : ContinuousOn (fun q => (⟨q, v q⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun q => A q (v q)) s :=
  hA.comp hv fun _ hq => hs hq

/-- Read in the trivialisation at `x₀`, a fibrewise linear map continuous on the bundle is a
continuous family of linear maps. -/
theorem continuousOn_comp_symmL {W : Set M} {A : ∀ q : M, TangentSpace I q →L[ℝ] F}
    (hA : ContinuousOn (fun p : TangentBundle I M => A p.1 p.2) (TotalSpace.proj ⁻¹' W))
    (x₀ : M) :
    ContinuousOn (fun q => (A q).comp ((trivializationAt E (TangentSpace I) x₀).symmL ℝ q))
      (W ∩ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  set e := trivializationAt E (TangentSpace I) x₀
  refine continuousOn_clm_apply.2 fun v => ?_
  refine (hA.comp (e.continuousOn_symm.comp (f := fun q => (q, v)) (by fun_prop)
    fun q hq => ⟨hq.2, mem_univ _⟩) fun q hq => hq.1).congr fun q hq => ?_
  show A q (e.symmL ℝ q v) = _
  rw [Trivialization.symmL_apply (R := ℝ) e hq.2]
  rfl

/-- **Reading in coordinates.**  A fibrewise linear map, continuous on the bundle, becomes a
continuous family of linear maps on `ℝ³` when read in positive coordinates. -/
theorem IsPositiveCoordinates.continuousOn_read {W : Set M}
    {L : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ} (h : IsPositiveCoordinates hE o W L)
    {A : ∀ q : M, TangentSpace I q →L[ℝ] F}
    (hA : ContinuousOn (fun p : TangentBundle I M => A p.1 p.2) (TotalSpace.proj ⁻¹' W)) :
    ContinuousOn (fun q => (A q).comp (L q).inverse) W := by
  intro x₀ hx₀
  set e := trivializationAt E (TangentSpace I) x₀
  have hb : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hS : IsOpen (W ∩ e.baseSet) := h.1.inter e.open_baseSet
  have hT : ContinuousOn (fun q => ((L q).comp (e.symmL ℝ q) : E →L[ℝ] Fin 3 → ℝ))
      (W ∩ e.baseSet) := continuousOn_comp_symmL h.2.1 x₀
  have hAT := continuousOn_comp_symmL hA x₀
  have hinvert : ∀ q ∈ W ∩ e.baseSet,
      ((L q).comp (e.symmL ℝ q) : E →L[ℝ] Fin 3 → ℝ).IsInvertible := fun q hq =>
    (h.2.2 q hq.1).isInvertible.comp
      ⟨(e.continuousLinearEquivAt ℝ q hq.2).symm, by
        ext v; simp [Trivialization.symmL_apply (R := ℝ) e hq.2]⟩
  have key : ContinuousOn (fun q => (((A q).comp (e.symmL ℝ q) : E →L[ℝ] F)).comp
      ((L q).comp (e.symmL ℝ q) : E →L[ℝ] Fin 3 → ℝ).inverse) (W ∩ e.baseSet) := by
    refine hAT.clm_comp fun q hq => ?_
    let t : M → E →L[ℝ] Fin 3 → ℝ := fun q => (L q).comp (e.symmL ℝ q)
    obtain ⟨φ, hφ⟩ : (t q).IsInvertible := hinvert q hq
    have hc : ContinuousAt (ContinuousLinearMap.inverse : (E →L[ℝ] Fin 3 → ℝ) → _) (t q) :=
      hφ ▸ (contDiffAt_map_inverse (n := 0) φ).continuousAt
    exact hc.comp_continuousWithinAt (show ContinuousWithinAt t _ q from hT q hq)
  refine (((key x₀ ⟨hx₀, hb⟩).continuousAt (hS.mem_nhds ⟨hx₀, hb⟩)).congr ?_).continuousWithinAt
  filter_upwards [hS.mem_nhds ⟨hx₀, hb⟩] with q hq
  obtain ⟨φ, hφ⟩ := (h.2.2 q hq.1).isInvertible
  refine ContinuousLinearMap.ext fun v => ?_
  show A q (e.symmL ℝ q (((L q).comp (e.symmL ℝ q)).inverse v)) = A q ((L q).inverse v)
  congr 1
  obtain ⟨w, hw⟩ : ∃ w, ((L q).comp (e.symmL ℝ q)) w = v := by
    obtain ⟨χ, hχ⟩ := hinvert q hq
    exact ⟨χ.symm v, by rw [← hχ]; simp⟩
  rw [← hw, (hinvert q hq).inverse_apply_eq.2 rfl, ← hφ]
  simp

end Read

/-- The differential of a map that is smooth on an open set is continuous on the bundle there. -/
theorem continuousOn_mfderiv_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {W : Set M} (hW : IsOpen W) (hf : ContMDiffOn I 𝓘(ℝ, F) 1 f W) :
    ContinuousOn (fun p : TangentBundle I M => (mfderiv I 𝓘(ℝ, F) f p.1 p.2 : F))
      (TotalSpace.proj ⁻¹' W) := by
  have h := hf.continuousOn_tangentMapWithin le_rfl hW.uniqueMDiffOn
  refine ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.snd.comp_continuousOn h).congr
    fun p hp => ?_
  show _ = (tangentMapWithin I 𝓘(ℝ, F) f W p).2
  rw [tangentMapWithin, mfderivWithin_of_isOpen hW hp]

section Sign

variable [FiniteDimensional ℝ E]

/-- The standard basis carried by `P`, as a basis of the tangent space at `q`. -/
def coordFrameAt (hE : finrank ℝ E = 3) (q : M) (P : (Fin 3 → ℝ) ≃L[ℝ] E) :
    Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I q) :=
  ((Pi.basisFun ℝ (Fin 3)).reindex (finCongr hE.symm)).map P.toLinearEquiv

omit [IsManifold I 1 M] [FiniteDimensional ℝ E] in
/-- Two frames have the same orientation exactly when the map between them has positive
determinant. -/
theorem coordFrameAt_orientation_eq_iff (q : M) (P P' : (Fin 3 → ℝ) ≃L[ℝ] E) :
    (coordFrameAt (I := I) hE q P).orientation = (coordFrameAt (I := I) hE q P').orientation ↔
      0 < ((P'.symm : E →L[ℝ] Fin 3 → ℝ).comp (P : (Fin 3 → ℝ) →L[ℝ] E)).det := by
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos]
  let b₀ := (Pi.basisFun ℝ (Fin 3)).reindex (finCongr hE.symm)
  let T : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    ((P'.symm : E →L[ℝ] Fin 3 → ℝ).comp (P : (Fin 3 → ℝ) →L[ℝ] E)).toLinearMap
  have h : (coordFrameAt (I := I) hE q P').det (coordFrameAt (I := I) hE q P) =
      LinearMap.det T := by
    refine (congrArg (fun d : AlternatingMap ℝ (TangentSpace I q) ℝ (Fin (finrank ℝ E)) =>
      d (coordFrameAt (I := I) hE q P)) (Module.Basis.det_map' b₀ P'.toLinearEquiv)).trans ?_
    rw [← mul_one (LinearMap.det T), ← b₀.det_self, ← Module.Basis.det_comp]
    refine congrArg b₀.det (funext fun i => ?_)
    simp [coordFrameAt, T, b₀]
    erw [Module.Basis.map_apply]
    simp
    rfl
  rw [h]

omit [FiniteDimensional ℝ E] in
/-- Two positive maps differ by a linear map of positive determinant. -/
theorem IsPositiveCoordAt.det_comp_inverse_pos {q : M} {T T' : TangentSpace I q →L[ℝ] Fin 3 → ℝ}
    (h : IsPositiveCoordAt hE o q T) (h' : IsPositiveCoordAt hE o q T') :
    0 < (T'.comp T.inverse).det := by
  have hi := h.isInvertible
  obtain ⟨P, hP, hTP⟩ := h
  obtain ⟨P', hP', hTP'⟩ := h'
  refine ((coordFrameAt_orientation_eq_iff (hE := hE) q P P').1 (hP.trans hP'.symm)).trans_eq ?_
  refine congrArg ContinuousLinearMap.det (ContinuousLinearMap.ext fun v => ?_)
  show P'.symm (P v) = T' (T.inverse v)
  rw [hi.inverse_apply_eq.2 (hTP v).symm, ← hTP' (P'.symm (P v)), P'.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
/-- A map which differs from a positive one by positive determinant is positive. -/
theorem IsPositiveCoordAt.of_det_pos {q : M} {T T' : TangentSpace I q →L[ℝ] Fin 3 → ℝ}
    (h : IsPositiveCoordAt hE o q T) (hd : 0 < (T'.comp T.inverse).det) :
    IsPositiveCoordAt hE o q T' := by
  have hi := h.isInvertible
  obtain ⟨P, hP, hTP⟩ := h
  let B := (T'.comp T.inverse).toContinuousLinearEquivOfDetNeZero hd.ne'
  let P' : (Fin 3 → ℝ) ≃L[ℝ] E := B.symm.trans P
  refine ⟨P', Eq.trans ((coordFrameAt_orientation_eq_iff (hE := hE) q P P').2 ?_).symm hP,
    fun v => ?_⟩
  · refine hd.trans_eq (congrArg ContinuousLinearMap.det (ContinuousLinearMap.ext fun v => ?_))
    show _ = B (P.symm (P v))
    rw [P.symm_apply_apply]
    rfl
  · show T' (P (B.symm v)) = v
    conv_rhs => rw [← B.apply_symm_apply v]
    show _ = T' (T.inverse (B.symm v))
    rw [hi.inverse_apply_eq.2 (hTP (B.symm v)).symm]

omit [FiniteDimensional ℝ E] in
/-- An invertible map is positive or its negative is. -/
theorem isPositiveCoordAt_or_neg {q : M} {T : TangentSpace I q →L[ℝ] Fin 3 → ℝ}
    (hT : T.IsInvertible) : IsPositiveCoordAt hE o q T ∨ IsPositiveCoordAt hE o q (-T) := by
  obtain ⟨φ, hφ⟩ := hT
  let P : (Fin 3 → ℝ) ≃L[ℝ] E := φ.symm
  let P' : (Fin 3 → ℝ) ≃L[ℝ] E := (ContinuousLinearEquiv.neg ℝ).trans P
  have hne : (coordFrameAt (I := I) hE q P').orientation ≠
      (coordFrameAt (I := I) hE q P).orientation :=
    fun h => by
      have := (coordFrameAt_orientation_eq_iff (hE := hE) q P' P).1 h
      have e : (P.symm : E →L[ℝ] Fin 3 → ℝ).comp (P' : (Fin 3 → ℝ) →L[ℝ] E) =
          -ContinuousLinearMap.id ℝ (Fin 3 → ℝ) :=
        ContinuousLinearMap.ext fun v => by simp [P']
      rw [e] at this
      have d : LinearMap.det (-LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) = -1 := by
        rw [← neg_one_smul ℝ LinearMap.id, LinearMap.det_smul, LinearMap.det_id,
          Module.finrank_fin_fun]
        norm_num
      exact absurd (this.trans_eq d) (by norm_num)
  rcases Module.Basis.orientation_eq_or_eq_neg (coordFrameAt (I := I) hE q P) (o.toFun q) with h | h
  · exact Or.inl ⟨P, h.symm, fun v => by rw [← hφ]; exact φ.apply_symm_apply v⟩
  · refine Or.inr ⟨P', ?_, fun v => ?_⟩
    · rcases Module.Basis.orientation_eq_or_eq_neg (coordFrameAt (I := I) hE q P)
        (coordFrameAt (I := I) hE q P').orientation with h' | h'
      · exact absurd h' hne
      · exact h'.trans h.symm
    · rw [← hφ]
      show -(φ (φ.symm (-v))) = v
      rw [φ.apply_symm_apply, neg_neg]

/-- For coordinates continuous on the bundle, positivity is locally constant. -/
theorem eventually_isPositiveCoordAt_iff {W : Set M} (hW : IsOpen W)
    {L : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ}
    (hL : ContinuousOn (fun p : TangentBundle I M => L p.1 p.2) (TotalSpace.proj ⁻¹' W))
    {x₀ : M} (hx₀ : x₀ ∈ W) (hinv : (L x₀).IsInvertible) :
    ∀ᶠ q in 𝓝 x₀, (L q).IsInvertible ∧
      (IsPositiveCoordAt hE o q (L q) ↔ IsPositiveCoordAt hE o x₀ (L x₀)) := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hb : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hS : W ∩ e.baseSet ∈ 𝓝 x₀ := (hW.inter e.open_baseSet).mem_nhds ⟨hx₀, hb⟩
  -- the maps read at `x₀`
  let t : M → TangentSpace I x₀ →L[ℝ] Fin 3 → ℝ := fun q =>
    ((L q).comp (e.symmL ℝ q) : E →L[ℝ] Fin 3 → ℝ)
  have ht : ContinuousAt (fun q => ((L q).comp (e.symmL ℝ q) : E →L[ℝ] Fin 3 → ℝ)) x₀ :=
    (continuousOn_comp_symmL hL x₀).continuousAt hS
  have ht₀ : t x₀ = L x₀ := ContinuousLinearMap.ext fun v => by
    show L x₀ (e.symmL ℝ x₀ v) = L x₀ v
    have h1 : e.continuousLinearMapAt ℝ x₀ v = v := by
      rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hb]
      exact tangentCoordChange_self (mem_extChartAt_source x₀)
    conv_lhs => rw [← h1]
    rw [Trivialization.symmL_continuousLinearMapAt e hb]
  have hdet : ∀ᶠ q in 𝓝 x₀, 0 < ((t q).comp (L x₀).inverse).det := by
    have hc : ContinuousAt (fun q => ((t q).comp (L x₀).inverse).det) x₀ :=
      ContinuousLinearMap.continuous_det.continuousAt.comp (ht.clm_comp continuousAt_const)
    refine hc.eventually (lt_mem_nhds ?_)
    show 0 < ((t x₀).comp (L x₀).inverse).det
    rw [ht₀]
    obtain ⟨φ, hφ⟩ := hinv
    rw [show (L x₀).comp (L x₀).inverse = ContinuousLinearMap.id ℝ _ from
      ContinuousLinearMap.ext fun v => by simp [← hφ]]
    simp [ContinuousLinearMap.det]
  have hneg : ∀ {q : M} {T : TangentSpace I q →L[ℝ] Fin 3 → ℝ},
      IsPositiveCoordAt hE o q T → ¬ IsPositiveCoordAt hE o q (-T) := by
    intro q T h h'
    have := h.det_comp_inverse_pos h'
    obtain ⟨φ, hφ⟩ := h.isInvertible
    rw [show (-T).comp T.inverse = -ContinuousLinearMap.id ℝ (Fin 3 → ℝ) from
      ContinuousLinearMap.ext fun v => by simp [← hφ]] at this
    have d : LinearMap.det (-LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) = -1 := by
      rw [← neg_one_smul ℝ LinearMap.id, LinearMap.det_smul, LinearMap.det_id,
        Module.finrank_fin_fun]
      norm_num
    exact absurd (this.trans_eq d) (by norm_num)
  filter_upwards [hdet, hS, o.locally_const x₀] with q hq hqS ⟨A, hA, hAo⟩
  have hAe : ∀ v, A v = e.continuousLinearMapAt ℝ q v := fun v => by
    rw [hA, Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hqS.2]
    rfl
  have htA : ∀ v, t q (A v) = L q v := fun v => by
    rw [hAe]
    show L q (e.symmL ℝ q _) = _
    rw [Trivialization.symmL_continuousLinearMapAt e hqS.2]
  have htinv : (t q).IsInvertible := by
    obtain ⟨φ, hφ⟩ := hinv
    let B := ((t q).comp (L x₀).inverse).toContinuousLinearEquivOfDetNeZero hq.ne'
    refine ⟨φ.trans B, ContinuousLinearMap.ext fun v => ?_⟩
    show t q ((L x₀).inverse (φ v)) = t q v
    rw [← hφ]
    simp
  have hLq : (L q).IsInvertible := by
    obtain ⟨χ, hχ⟩ := htinv
    refine ⟨(e.continuousLinearEquivAt ℝ q hqS.2).trans χ, ContinuousLinearMap.ext fun v => ?_⟩
    rw [← htA v, hAe, ← hχ]
    show χ (e.continuousLinearEquivAt ℝ q hqS.2 v) = _
    rw [Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ) e hqS.2]
    rfl
  have hback : ∀ (T : TangentSpace I x₀ →L[ℝ] Fin 3 → ℝ)
      (T' : TangentSpace I q →L[ℝ] Fin 3 → ℝ),
      (∀ v, T (A v) = T' v) → IsPositiveCoordAt hE o x₀ T → IsPositiveCoordAt hE o q T' := by
    rintro T T' hTT' ⟨P, hP, hTP⟩
    let C := e.continuousLinearEquivAt ℝ q hqS.2
    have hC : ∀ v, A v = C v := fun v => (hAe v).trans
      (congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ) e hqS.2) v).symm
    refine ⟨P.trans C.symm, ?_, fun v => ?_⟩
    · apply (Orientation.map (Fin (finrank ℝ E)) A).injective
      rw [hAo, ← hP, ← Module.Basis.orientation_map]
      refine congrArg _ (Module.Basis.eq_of_apply_eq fun i => ?_)
      refine (hC _).trans ?_
      exact C.apply_symm_apply _
    · exact (hTT' _).symm.trans ((congrArg T (hC _)).trans
        ((congrArg T (C.apply_symm_apply (P v))).trans (hTP v)))
  refine ⟨hLq, fun h => ?_, fun h => hback (t q) (L q) htA (h.of_det_pos hq)⟩
  rcases isPositiveCoordAt_or_neg (hE := hE) (o := o) hinv with h0 | h0
  · exact h0
  · refine absurd (hback (-t q) (-L q) (fun v => by simp [htA]) (h0.of_det_pos ?_)) (hneg h)
    refine hq.trans_eq (congrArg ContinuousLinearMap.det (ContinuousLinearMap.ext fun v => ?_))
    obtain ⟨φ, hφ⟩ := hinv
    have e1 : (-L x₀).inverse v = -((L x₀).inverse v) := by
      refine (h0.isInvertible.inverse_apply_eq).2 ?_
      simp [← hφ]
    show t q ((L x₀).inverse v) = -(t q ((-L x₀).inverse v))
    rw [e1, map_neg, neg_neg]

end Sign

end Manifold
