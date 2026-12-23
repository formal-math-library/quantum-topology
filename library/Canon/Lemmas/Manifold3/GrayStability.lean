/-
Gray stability for contact structures on closed three-manifolds.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.GrayStability.Theorem
import Canon.Manifold3.Contact

/-!
# Gray stability on three-manifolds

Isotopic contact structures are carried to each other by an isotopy of the manifold; in
particular overtwistedness is invariant under isotopy of the structure.

## Main results

* `Manifold3.exists_isotopy_pullback_eq_smul`: Gray's theorem.
* `Manifold3.isOvertwisted_iff_of_isContactIsotopic`: invariance of overtwistedness.
-/

open Function Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Where `α ∧ dα` does not vanish, `α` does not vanish and `dα` is non-degenerate on its
kernel. -/
theorem nondegenerate_of_isContactForm (h : IsContactForm o α) (x : M) :
    (∃ v, α x ![v] ≠ 0) ∧ ∀ u, α x ![u] = 0 →
      (∀ v, α x ![v] = 0 → Manifold.extDeriv (𝓡 3) α x ![u, v] = 0) → u = 0 := by
  let a : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := α x
  let D : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  let W : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) x
  have hW : ∀ u v w, W ![u, v, w] = a ![u] * D ![v, w] - a ![v] * D ![u, w] + a ![w] * D ![u, v] :=
    fun u v w => (Manifold.wedgeOne_apply_two _ α (Manifold.extDeriv (𝓡 3) α) x u v w).trans rfl
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
  let oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := o.toFun x
  let b₀ := oE.someBasis (Fintype.card_fin _)
  let b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    b₀.reindex (finCongr finrank_euclideanSpace_fin)
  have hpos : W ![b 0, b 1, b 2] ≠ 0 := by
    refine (lt_of_lt_of_eq (h.2 x b₀ (oE.someBasis_orientation _)) (congrArg W ?_)).ne'
    funext i
    fin_cases i <;> simp [b] <;> rfl
  refine ⟨?_, fun (u : EuclideanSpace ℝ (Fin 3)) hu hker => ?_⟩
  · by_contra! h0
    have h0' : ∀ v : EuclideanSpace ℝ (Fin 3), a ![v] = 0 := h0
    refine hpos ((hW _ _ _).trans ?_)
    rw [h0', h0', h0']
    ring
  · have ha : ∀ v w : EuclideanSpace ℝ (Fin 3), ∀ s t : ℝ,
        a ![s • v + t • w] = s * a ![v] + t * a ![w] := fun v w s t => by
      have e := fun z => (GrayTrick.toLinear_apply a z).symm
      rw [e, e, e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hD : ∀ v w : EuclideanSpace ℝ (Fin 3), ∀ s t : ℝ,
        D ![u, s • v + t • w] = s * D ![u, v] + t * D ![u, w] := fun v w s t => by
      let L := D.toAlternatingMap.toMultilinearMap.toLinearMap ![u, 0] 1
      have e : ∀ z, D ![u, z] = L z := fun z =>
        congrArg D (funext fun k => by fin_cases k <;> rfl)
      rw [e, e, e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hz : ∀ v w, W ![u, v, w] = 0 := fun v w => by
      have h1 : D ![u, a ![w] • v + (-(a ![v])) • w] = 0 :=
        hker _ ((ha v w _ _).trans (by ring))
      rw [hD] at h1
      rw [hW, show a ![u] = 0 from hu]
      linarith
    have hcoef : ∀ k, b.repr u k * W (fun i => b i) = 0 := by
      intro k
      let L := W.toAlternatingMap.toMultilinearMap.toLinearMap (fun i => b i) k
      have hL : ∀ v, L v = W (Function.update (fun i => b i) k v) := fun v => rfl
      have h1 : L u = b.repr u k * W (fun i => b i) := by
        conv_lhs => rw [← b.sum_repr u]
        rw [map_sum, Finset.sum_eq_single k]
        · rw [map_smul, hL, update_eq_self, smul_eq_mul]
        · intro l _ hlk
          rw [map_smul, hL, W.map_eq_zero_of_eq _ (i := k) (j := l) (by
            rw [update_self, update_of_ne hlk]) hlk.symm, smul_zero]
        · simp
      rw [← h1, hL]
      rcases eq_or_ne k 0 with rfl | hk
      · refine Eq.trans (congrArg W ?_) (hz (b 1) (b 2))
        funext i
        fin_cases i <;> simp
      · have h2 := W.toAlternatingMap.map_swap (Function.update (fun i => b i) k u) hk
        refine neg_eq_zero.1 (h2.symm.trans ?_)
        refine Eq.trans (congrArg W ?_) (hz ((Function.update (fun i => b i) k u ∘ Equiv.swap k 0) 1)
          ((Function.update (fun i => b i) k u ∘ Equiv.swap k 0) 2))
        funext i
        fin_cases i <;> simp
    refine b.repr.map_eq_zero_iff.1 (Finsupp.ext fun k => ?_)
    refine (mul_eq_zero.1 (hcoef k)).resolve_right fun h0 => hpos ?_
    exact (congrArg W (funext fun i => by fin_cases i <;> rfl)).trans h0

/-- **Gray's theorem.**  An isotopy of contact structures is followed by an isotopy `ψ` of the
closed manifold: `(ψ 1)^* α'` is a positive smooth multiple of `α`. -/
theorem exists_isotopy_pullback_eq_smul (h : IsContactIsotopic o α α') :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧
        Manifold.pullback (𝓡 3) (𝓡 3) (ψ 1) α' = fun x => f x • α x := by
  obtain ⟨hc, ht, A, hA, hcont, h0, h1⟩ := h
  have hG : GrayTrick.IsGrayFamily (E := EuclideanSpace ℝ (Fin 3)) A :=
    { contDiffOn := hA
      exists_ne_zero := fun t x => (nondegenerate_of_isContactForm (hcont t) x).1
      eq_zero := fun t x => (nondegenerate_of_isContactForm (hcont t) x).2 }
  rw [← h0, ← h1]
  exact GrayTrick.exists_isotopy_pullback_eq_smul hG

omit [IsManifold (𝓡 3) ∞ M] in
/-- A diffeomorphism that pulls `α'` back to a nowhere vanishing multiple of `α` carries
overtwisted discs to overtwisted discs. -/
theorem isOvertwisted_of_pullback_eq_smul (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) {f : M → ℝ}
    (hf : ∀ x, f x ≠ 0) (hφ : Manifold.pullback (𝓡 3) (𝓡 3) φ α' = fun x => f x • α x)
    (h : IsOvertwisted α) : IsOvertwisted α' := by
  obtain ⟨F, hF, hinj, himm, hbd⟩ := h
  have hD : ∀ z, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (φ ∘ F) z =
      (mfderiv (𝓡 3) (𝓡 3) φ (F z)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F z) := fun z =>
    mfderiv_comp z (φ.contMDiff.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
  let e := fun y => φ.mfderivToContinuousLinearEquiv (by simp) y
  refine ⟨φ ∘ F, φ.contMDiff.comp hF, φ.injective.comp_injOn hinj, fun z hz => ?_, fun z hz v => ?_⟩
  · rw [hD]
    exact (e (F z)).injective.comp (himm z hz)
  · obtain ⟨w, rfl⟩ := (e (F z)).surjective v
    have hval : α' (φ (F z)) (fun _ => e (F z) w) = f (F z) * α (F z) (fun _ => w) :=
      congrArg (fun η => η (fun _ => w)) (congrFun hφ (F z))
    show α' (φ (F z)) (fun _ => e (F z) w) = 0 ↔ ∃ a : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (φ ∘ F) z a = e (F z) w
    rw [hval, mul_eq_zero, or_iff_right (hf _), hbd z hz w, hD]
    exact exists_congr fun a => ⟨fun ha => congrArg (e (F z)) ha, fun ha => (e (F z)).injective ha⟩

/-- Isotopic contact structures are both overtwisted or both not. -/
theorem isOvertwisted_iff_of_isContactIsotopic (h : IsContactIsotopic o α α') :
    IsOvertwisted α ↔ IsOvertwisted α' := by
  obtain ⟨ψ, -, f, -, hf, hpull⟩ := exists_isotopy_pullback_eq_smul h
  refine ⟨isOvertwisted_of_pullback_eq_smul (ψ 1) (fun x => (hf x).ne') hpull, ?_⟩
  refine isOvertwisted_of_pullback_eq_smul (ψ 1).symm (f := fun y => (f ((ψ 1).symm y))⁻¹)
    (fun y => inv_ne_zero (hf _).ne') (funext fun y => ?_)
  ext w
  obtain ⟨x, rfl⟩ := (ψ 1).surjective y
  let e := (ψ 1).mfderivToContinuousLinearEquiv (by simp) x
  have h1 : Manifold.pullback (𝓡 3) (𝓡 3) (ψ 1) α' x (fun i => e.symm (w i)) =
      f x * α x (fun i => e.symm (w i)) :=
    congrArg (fun η => η (fun i => e.symm (w i))) (congrFun hpull x)
  have h2 : α' (ψ 1 x) w = f x * α x (fun i => e.symm (w i)) :=
    (congrArg (α' (ψ 1 x)) (funext fun i => (e.apply_symm_apply (w i)).symm)).trans h1
  have hx : (ψ 1).symm (ψ 1 x) = x := (ψ 1).symm_apply_apply x
  show α ((ψ 1).symm (ψ 1 x)) (fun i => mfderiv (𝓡 3) (𝓡 3) (ψ 1).symm (ψ 1 x) (w i)) =
    (f ((ψ 1).symm (ψ 1 x)))⁻¹ * α' (ψ 1 x) w
  rw [h2, hx, ← mul_assoc, inv_mul_cancel₀ (hf x).ne', one_mul]
  refine congrArg (α x) (funext fun i => e.injective ?_)
  rw [e.apply_symm_apply]
  refine ((mfderiv_comp_apply_of_eq (hg := (ψ 1).contMDiff.mdifferentiableAt (x := x) (by simp))
    (hf := (ψ 1).symm.contMDiff.mdifferentiableAt (x := ψ 1 x) (by simp)) (hy := hx)
    (v := w i)).symm.trans ?_)
  have hid : ((ψ 1) ∘ (ψ 1).symm : M → M) = id := funext fun y => (ψ 1).apply_symm_apply y
  rw [hid, mfderiv_id]
  rfl

end Manifold3
