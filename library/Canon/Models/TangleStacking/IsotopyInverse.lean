import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Homeomorph.Lemmas

open Set

noncomputable section

namespace TangleStacking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two-sided smooth inverses of the time slices of `φ`, the hypothesis of an isotopy. -/
def SliceInverses (φ : ℝ × E → E) : Prop :=
  ∀ t : ℝ, ∃ ψ : E → E, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ p, ψ (φ (t, p)) = p) ∧
    ∀ p, φ (t, ψ p) = p

/-- The differential of a time slice `p ↦ φ (t, p)` of a smooth map is the differential of `φ`
restricted to the space direction. -/
theorem hasFDerivAt_slice {φ : ℝ × E → E} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (t : ℝ) (p : E) :
    HasFDerivAt (fun q => φ (t, q))
      ((fderiv ℝ φ (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ E)) p := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  exact (hd (t, p)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right t p)

/-- The space differential of a time slice of an isotopy is invertible at every point: it is
given as a continuous linear equivalence. -/
theorem exists_equiv_fderiv_slice {φ : ℝ × E → E} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hinv : SliceInverses φ) (t : ℝ) (p : E) :
    ∃ A : E ≃L[ℝ] E, (A : E →L[ℝ] E) =
      (fderiv ℝ φ (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  obtain ⟨ψ, hψ, h1, h2⟩ := hinv t
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  set D : E → E →L[ℝ] E := fun q => (fderiv ℝ φ (t, q)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hD : ∀ q, HasFDerivAt (fun q => φ (t, q)) (D q) q := hasFDerivAt_slice hφ t
  have hl : (fderiv ℝ ψ (φ (t, p))).comp (D p) = ContinuousLinearMap.id ℝ E := by
    have h := (hψd (φ (t, p))).hasFDerivAt.comp p (hD p)
    have e : (ψ ∘ fun q => φ (t, q)) = id := funext h1
    rw [e] at h
    exact h.unique (hasFDerivAt_id p)
  have hr : (D p).comp (fderiv ℝ ψ (φ (t, p))) = ContinuousLinearMap.id ℝ E := by
    have h := (hD (ψ (φ (t, p)))).comp (φ (t, p)) (hψd (φ (t, p))).hasFDerivAt
    have e : ((fun q => φ (t, q)) ∘ ψ) = id := funext h2
    rw [e, h1] at h
    exact h.unique (hasFDerivAt_id _)
  refine ⟨ContinuousLinearEquiv.equivOfInverse (D p) (fderiv ℝ ψ (φ (t, p)))
    (fun v => by simpa using congrArg (fun L => L v) hl)
    (fun v => by simpa using congrArg (fun L => L v) hr), rfl⟩

/-- The map `(t, p) ↦ (t, φ (t, p))` of an isotopy. -/
def totalMap (φ : ℝ × E → E) (q : ℝ × E) : ℝ × E := (q.1, φ q)

/-- The differential of the total map of an isotopy is invertible at every point: it is given as
a continuous linear equivalence whose underlying map is `(τ, v) ↦ (τ, Dφ (τ, v))`. -/
theorem exists_equiv_fderiv_totalMap {φ : ℝ × E → E}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hinv : SliceInverses φ) (q : ℝ × E) :
    ∃ M : (ℝ × E) ≃L[ℝ] (ℝ × E),
      (M : ℝ × E →L[ℝ] ℝ × E) = (ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ φ q) := by
  obtain ⟨A, hA⟩ := exists_equiv_fderiv_slice hφ hinv q.1 q.2
  set L := fderiv ℝ φ q
  have hA' : ∀ v, A v = L (0, v) := fun v => by
    have := congrArg (fun F : E →L[ℝ] E => F v) hA
    simpa [L] using this
  let N : ℝ × E →L[ℝ] ℝ × E := (ContinuousLinearMap.fst ℝ ℝ E).prod
    ((A.symm : E →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ ℝ E -
      L.comp ((ContinuousLinearMap.inl ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ ℝ E))))
  refine ⟨ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ ℝ E).prod L) N
    (fun w => ?_) (fun w => ?_), rfl⟩
  · obtain ⟨τ, v⟩ := w
    have e : L (τ, v) - L (τ, 0) = L (0, v) := by
      rw [← map_sub]
      simp
    simp only [N, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.inl_apply,
      ContinuousLinearEquiv.coe_coe, e, ← hA', ContinuousLinearEquiv.symm_apply_apply]
  · obtain ⟨τ, w⟩ := w
    have e : ∀ u, L (τ, u) = L (τ, 0) + L (0, u) := fun u => by
      rw [← map_add]
      simp
    simp only [N, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.inl_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [e, ← hA', ContinuousLinearEquiv.apply_symm_apply]
    simp

variable [CompleteSpace E]

/-- The total map of an isotopy is a homeomorphism of `ℝ × E` with smooth inverse. -/
theorem exists_homeomorph_totalMap {φ : ℝ × E → E}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hinv : SliceInverses φ) :
    ∃ H : (ℝ × E) ≃ₜ (ℝ × E), (∀ q, H q = totalMap φ q) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H.symm : ℝ × E → ℝ × E) := by
  have hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (totalMap φ) := contDiff_fst.prodMk hφ
  choose M hM using exists_equiv_fderiv_totalMap hφ hinv
  have hstrict : ∀ q, HasStrictFDerivAt (totalMap φ) (M q : ℝ × E →L[ℝ] ℝ × E) q := by
    intro q
    rw [hM]
    exact (hasStrictFDerivAt_fst).prodMk (hφ.contDiffAt.hasStrictFDerivAt (by simp))
  have hopen : IsOpenMap (totalMap φ) := isOpenMap_of_hasStrictFDerivAt_equiv hstrict
  have hinj : Function.Injective (totalMap φ) := by
    rintro ⟨t, p⟩ ⟨t', p'⟩ h
    simp only [totalMap, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨ψ, -, h1, -⟩ := hinv t
    rw [← h1 p, h, h1 p']
  have hsurj : Function.Surjective (totalMap φ) := by
    rintro ⟨t, x⟩
    obtain ⟨ψ, -, -, h2⟩ := hinv t
    exact ⟨(t, ψ x), by simp [totalMap, h2]⟩
  let H : (ℝ × E) ≃ₜ (ℝ × E) :=
    (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hΦ.continuous hopen
  refine ⟨H, fun q => rfl, H.contDiff_symm (f₀' := M) (fun a => (hstrict a).hasFDerivAt) hΦ⟩

/-- The inverses of the time slices of an isotopy form one map `χ`, smooth in time and space
together: `χ (t, φ (t, p)) = p` and `φ (t, χ (t, x)) = x`. -/
theorem exists_smooth_joint_inverse {φ : ℝ × E → E}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hinv : SliceInverses φ) :
    ∃ χ : ℝ × E → E, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
      (∀ t p, χ (t, φ (t, p)) = p) ∧ ∀ t x, φ (t, χ (t, x)) = x := by
  obtain ⟨H, hH, hs⟩ := exists_homeomorph_totalMap hφ hinv
  have hfst : ∀ t x, (H.symm (t, x)).1 = t := fun t x => by
    have := congrArg Prod.fst (H.apply_symm_apply (t, x))
    simpa [hH, totalMap] using this
  refine ⟨fun q => (H.symm q).2, contDiff_snd.comp hs, fun t p => ?_, fun t x => ?_⟩
  · have : H.symm (t, φ (t, p)) = (t, p) := by
      rw [H.symm_apply_eq, hH]
      rfl
    simp [this]
  · have h := congrArg Prod.snd (H.apply_symm_apply (t, x))
    rw [hH] at h
    simp only [totalMap] at h
    have e : H.symm (t, x) = (t, (H.symm (t, x)).2) := Prod.ext (hfst t x) rfl
    rw [e] at h
    exact h

end TangleStacking
