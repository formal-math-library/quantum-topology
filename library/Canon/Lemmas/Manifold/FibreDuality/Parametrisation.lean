/-
The fibre of a map to the circle as an oriented manifold.
-/
import Canon.Lemmas.Manifold.Integral.Fubini
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.Orientation.NormalCoordinates
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Period

/-!
# Fibres of maps to the circle

The fibre over the regular value `1` of a smooth map `θ` from a closed oriented manifold to the
circle is a closed manifold.  It is oriented by the rule of `Canon.Lemmas.Manifold.FibreDuality`:
a vector along which `θ` turns anticlockwise, put before an oriented basis of the fibre, gives the
orientation of the manifold.

## Main results

* `Manifold.frameSign_comp_perm`: the sign of a permuted basis.
* `Manifold.exists_orientedFibre`: the fibre.
-/

open Module Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The sign of a permuted basis is that of the basis times that of the permutation. -/
theorem frameSign_comp_perm {V α : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [Fintype α] [DecidableEq α] (o : _root_.Orientation ℝ V α) (b : Basis α ℝ V)
    (σ : Equiv.Perm α) : frameSign o (b ∘ σ) = Equiv.Perm.sign σ * frameSign o b := by
  have h1 : ⇑(b.equiv b σ).toLinearMap ∘ ⇑b = ⇑b ∘ ⇑σ := funext fun i => b.equiv_apply i b σ
  have h2 : LinearMap.det (b.equiv b σ).toLinearMap = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
    have h := alternatingMap_apply_comp_basis b b.det (b.equiv b σ).toLinearMap
    rw [h1, b.det.map_perm, b.det_self, smul_eq_mul, mul_one] at h
    rw [← h]
    simp [Units.smul_def]
  rw [← h1, frameSign_comp_basis o b _ (by rw [h2]; exact_mod_cast (Equiv.Perm.sign σ).ne_zero), h2]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The sign of linearly dependent vectors is `-1`. -/
theorem frameSign_of_not_linearIndependent {V α : Type*} [AddCommGroup V] [Module ℝ V] [Fintype α]
    [DecidableEq α] (o : _root_.Orientation ℝ V α) {v : α → V} (h : ¬ LinearIndependent ℝ v) :
    frameSign o v = -1 := by
  refine if_neg ?_
  rintro ⟨b, rfl, -⟩
  exact h b.linearIndependent

/-- The vector `1` has any given sign for an orientation of the line. -/
theorem exists_frameSign_one_eq (s : ℤˣ) :
    ∃ w : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)), frameSign w (fun _ => 1) = s := by
  let e : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  have he : (fun _ => (1 : ℝ)) = ⇑e := funext fun i => by simp [e]
  rw [he]
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨e.orientation, by simp [frameSign_basis_of_eq]⟩
  · exact ⟨-e.orientation, by simp [frameSign_neg_orientation_basis]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Linear

variable [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {k : ℕ}

/-- A normal vector that gives the orientation when it is put behind a basis of the hyperplane, with
the sign of the permutation that moves it to the front, gives it when it is put in front. -/
theorem frameSign_cons_of_carriesOrientation (hE : finrank ℝ E = k + 1) (hk : finrank ℝ E' = k)
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {R : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))}
    {w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))}
    (h₁ : frameSign w₁ (fun _ => 1) = Equiv.Perm.sign (finRotate (k + 1)))
    {L : E' →L[ℝ] E} {u : E}
    (h : CarriesOrientation (E := E' × ℝ) (_root_.Orientation.prod R w₁) w (normalExtension L u))
    (v : Fin k → E') :
    frameSign w (fun i => (Fin.cons u fun l => L (v l) : Fin (k + 1) → E) (Fin.cast hE i)) =
      frameSign R fun i => v (Fin.cast hk i) := by
  let S : Fin (k + 1) → E := Fin.cons u fun l => L (v l)
  by_cases hv : LinearIndependent ℝ v
  · let b : Basis (Fin (finrank ℝ E')) ℝ E' :=
      (basisOfLinearIndependentOfCardEqFinrank' v hv (by simp [hk])).reindex (finCongr hk.symm)
    have hb : ∀ i, b i = v (Fin.cast hk i) := fun i => by simp [b]
    let e : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
      (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
    have he : ⇑e = fun _ => (1 : ℝ) := funext fun i => by simp [e]
    let B := (b.prod e).reindex (_root_.Orientation.finSumFinrankEquiv ℝ E' ℝ)
    obtain ⟨A, hA, hAw⟩ := h
    let c := (B.map A).reindex (finCongr A.finrank_eq)
    have hc : frameSign w c = frameSign R b * Equiv.Perm.sign (finRotate (k + 1)) := by
      rw [← hAw, ← h₁, ← he, ← frameSign_prod, ← frameSign_map A,
        ← frameSign_comp_cast A.finrank_eq]
      refine congrArg _ (funext fun i => ?_)
      simp only [c, Basis.reindex_apply, Basis.map_apply]
      rfl
    have hcS : ∀ i, c (Fin.cast hE.symm i) =
        (Fin.snoc (fun l => L (v l)) u : Fin (k + 1) → E) i := by
      refine Fin.lastCases ?_ fun l => ?_
      · have hi : (finCongr A.finrank_eq).symm (Fin.cast hE.symm (Fin.last k)) =
            _root_.Orientation.finSumFinrankEquiv ℝ E' ℝ (Sum.inr ⟨0, by simp⟩) := by
          apply Fin.ext
          simp [_root_.Orientation.finSumFinrankEquiv, hk]
        simp only [c, B, Basis.reindex_apply, Basis.map_apply, hi, Equiv.symm_apply_apply]
        rw [hA, Basis.prod_apply]
        simp [he]
      · have hi : (finCongr A.finrank_eq).symm (Fin.cast hE.symm l.castSucc) =
            _root_.Orientation.finSumFinrankEquiv ℝ E' ℝ (Sum.inl (Fin.cast hk.symm l)) := by
          apply Fin.ext
          simp [_root_.Orientation.finSumFinrankEquiv]
        simp only [c, B, Basis.reindex_apply, Basis.map_apply, hi, Equiv.symm_apply_apply]
        rw [hA, Basis.prod_apply]
        simp [hb]
    let σ : Equiv.Perm (Fin (finrank ℝ E)) :=
      ((finCongr hE).trans (finRotate (k + 1))).trans (finCongr hE).symm
    have hσ : Equiv.Perm.sign σ = Equiv.Perm.sign (finRotate (k + 1)) :=
      Equiv.Perm.sign_trans_trans_symm _ _
    let d := c.reindex σ
    have hd : ⇑d ∘ ⇑σ = c := funext fun i => by simp [d]
    have hdS : ⇑d = fun i => S (Fin.cast hE i) := funext fun i => by
      have h3 := hcS (Fin.cast hE (σ.symm i))
      rw [Fin.snoc_eq_cons_rotate] at h3
      refine (c.reindex_apply σ i).trans (h3.trans (congrArg S ?_))
      exact Fin.cast_injective hE.symm (σ.apply_symm_apply i)
    have h2 := frameSign_comp_perm w d σ
    rw [hd, hc, hσ, hdS, mul_comm] at h2
    rw [show (fun i => v (Fin.cast hk i)) = b from funext fun i => (hb i).symm]
    exact (mul_left_cancel₀ (by exact_mod_cast (Equiv.Perm.sign _).ne_zero) h2).symm
  · rw [frameSign_of_not_linearIndependent, frameSign_of_not_linearIndependent]
    · exact fun h2 => hv (h2.comp (Fin.cast hk.symm) (Fin.cast_injective _))
    · exact fun h2 => hv (LinearIndependent.of_comp L.toLinearMap
        (h2.comp (fun l : Fin k => Fin.cast hE.symm l.succ)
          ((Fin.cast_injective _).comp (Fin.succ_injective k))))

end Linear

universe u

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M] {θ : M → ℂ} {k : ℕ}

/-- On the fibre over `1` the angular form is the differential of the imaginary part. -/
theorem angularForm_apply_of_eq_one (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) {x : M} (hx : θ x = 1)
    (v : TangentSpace I x) :
    angularForm I θ x (fun _ => v) = (2 * Real.pi)⁻¹ * mvfderiv I (fun y => (θ y).im) x v := by
  let D : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) θ x
  have h : mvfderiv I (Complex.imCLM ∘ θ) x v = (D v).im := by
    refine (mvfderiv_comp_apply x Complex.imCLM.differentiableAt.mdifferentiableAt
      ((hθ x).mdifferentiableAt (by simp)) v).trans ?_
    refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L (D v))
      (mfderiv_eq_fderiv (f := Complex.imCLM))).trans ?_
    rw [ContinuousLinearMap.fderiv]
    rfl
  change (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ x) * D v).im = _
  rw [hx, map_one, one_mul, ← h]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [CompactSpace M]

/-- **The fibre of a map to the circle** from a closed oriented manifold, over the regular value
`1`, is a closed oriented manifold. -/
theorem exists_orientedFibre (o : Orientation I M) (hE : finrank ℝ E = k + 1)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ x, ‖θ x‖ = 1)
    (hr : ∀ x, θ x = 1 → angularForm I θ x ≠ 0) :
    ∃ (F : Type u) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) F)
      (_ : IsManifold (𝓡 k) ∞ F) (_ : T2Space F) (_ : CompactSpace F) (oF : Orientation (𝓡 k) F)
      (ι : F → M), ContMDiff (𝓡 k) I ∞ ι ∧ Injective ι ∧
      (∀ p, Injective (mfderiv (𝓡 k) I ι p)) ∧ range ι = {x | θ x = 1} ∧
      ∀ (p : F) (u : TangentSpace I (ι p)) (v : Fin k → TangentSpace (𝓡 k) p),
        0 < angularForm I θ (ι p) (fun _ => u) →
          frameSign (o.toFun (ι p)) (fun i => (Fin.cons u fun l => mfderiv (𝓡 k) I ι p (v l) :
            Fin (k + 1) → TangentSpace I (ι p)) (Fin.cast hE i)) =
              frameSign (oF.toFun p) fun i => v (Fin.cast finrank_euclideanSpace_fin i) := by
  let U : TopologicalSpace.Opens M :=
    ⟨{x | 0 < (θ x).re}, isOpen_lt continuous_const (Complex.continuous_re.comp hθ.continuous)⟩
  have hval : ContMDiff I I ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  let G : M → ℝ := fun x => (θ x).im
  have hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ G := Complex.imCLM.contMDiff.comp hθ
  have hU : ∀ x : U, G x = 0 → θ x = 1 := fun x hx => by
    have h2 := Complex.sq_norm (θ x)
    have h3 : 0 < (θ x).re := x.2
    have h4 : (θ x).im = 0 := hx
    rw [h1, Complex.normSq_apply, h4] at h2
    exact Complex.ext (by rw [Complex.one_re]; nlinarith) h4
  have hreg : ∀ x, θ x = 1 → mvfderiv I G x ≠ 0 := fun x hx h0 => hr x hx <| by
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h2 := angularForm_apply_of_eq_one hθ hx (v 0)
    rw [show mvfderiv I (fun y => (θ y).im) x = 0 from h0, zero_apply, mul_zero] at h2
    rw [show v = fun _ => v 0 from funext fun i => by rw [Subsingleton.elim i 0], h2]
    rfl
  have h : IsRegularZeroSet I k fun _ : Fin 1 => G ∘ (Subtype.val : U → M) := by
    refine ⟨fun _ => hG.comp hval,
      fun x _ => (BoundarylessManifold.isInteriorPoint : I.IsInteriorPoint (x : M)), hE,
      fun x hx w => ?_⟩
    let L : E →ₗ[ℝ] ℝ := (mvfderiv I G (x : M)).toLinearMap
    have hL : L ≠ 0 := fun h0 => hreg x (hU x (hx 0)) (ContinuousLinearMap.coe_injective h0)
    obtain ⟨v, hv⟩ := LinearMap.surjective hL (w 0)
    refine ⟨v, fun l => ?_⟩
    rw [Subsingleton.elim l 0, ← hv, mfderiv_comp x (hG.mdifferentiableAt (by simp))
      (hval.mdifferentiableAt (by simp)), mfderiv_opens_subtype_val]
    rfl
  let _ := h.chartedSpace
  have := h.isManifold
  let ι : zeroSet (fun _ : Fin 1 => G ∘ (Subtype.val : U → M)) → M := fun p => p.1.1
  have hι : ContMDiff (𝓡 k) I ∞ ι := hval.comp h.contMDiff_val
  have hd : ∀ p, Injective (mfderiv (𝓡 k) I ι p) := fun p => by
    rw [show ι = Subtype.val ∘ Subtype.val from rfl, mfderiv_comp p
      (hval.mdifferentiableAt (by simp)) (h.contMDiff_val.mdifferentiableAt (by simp)),
      mfderiv_opens_subtype_val]
    exact h.injective_mfderiv_val p
  have hrange : range ι = {x | θ x = 1} := by
    refine Subset.antisymm (range_subset_iff.2 fun p => hU _ (p.2 0)) fun x hx => ?_
    have hx' : θ x = 1 := hx
    exact ⟨⟨⟨x, by simp [U, hx']⟩, fun _ => by simp [G, hx']⟩, rfl⟩
  have hemb : IsClosedEmbedding ι := ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,
    hrange ▸ isClosed_eq hθ.continuous continuous_const⟩
  have := hemb.t2Space
  have := hemb.compactSpace
  obtain ⟨w₁, hw₁⟩ := exists_frameSign_one_eq (Equiv.Perm.sign (finRotate (k + 1)))
  obtain ⟨R, hR⟩ := o.exists_coorientation (ι := ι) (F := G) w₁ (hι.of_le (by simp))
    (hG.of_le (by simp)) (fun p => p.2 0) hd (fun p => hreg _ (hU _ (p.2 0)))
    (by rw [finrank_euclideanSpace_fin, hE])
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, R, ι, hι,
    hemb.injective, hd, hrange, fun p u v hu => ?_⟩
  rw [angularForm_apply_of_eq_one hθ (hU _ (p.2 0))] at hu
  exact frameSign_cons_of_carriesOrientation (E := E) (E' := EuclideanSpace ℝ (Fin k)) hE
    finrank_euclideanSpace_fin hw₁ (hR p u (pos_of_mul_pos_right hu (by positivity))) v

end Manifold
