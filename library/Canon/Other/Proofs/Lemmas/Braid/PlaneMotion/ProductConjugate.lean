import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.ChangeCoordinates
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy

/-!
# Tracks after a change of each coordinate of the plane

Increasing diffeomorphisms of the two coordinates of the plane, with the height kept, are the end
of an ambient isotopy. They carry a knot in lines, and its inserted tracks, to knots of one type.

## Main results

* `Canon.PlaneMotion.MeetsInLines.exists_productConjugate`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A knot followed by a diffeomorphism of space of positive Jacobian determinant at the origin
is a knot of the same type. -/
theorem Knot.exists_type_eq_comp {Φ Ψ : V → V} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hl : LeftInverse Ψ Φ) (hr : RightInverse Ψ Φ) (hdet : 0 < (fderiv ℝ Φ 0).det) (K : Knot) :
    ∃ K' : Knot, K'.curve = Φ ∘ K.curve ∧ K'.type = K.type :=
  let ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eq_of_det_pos hΦ hΨ hl hr hdet
  ⟨K.move ψ, funext fun _ => hψ _, (Knot.type_eq_of_ambientIsotopy ψ .id fun _ => rfl).symm⟩

namespace PlaneMotion

variable {g₀ g₁ k₀ k₁ : ℝ → ℝ}

/-- Increasing diffeomorphisms of the three coordinates are the end of an ambient isotopy. -/
theorem exists_productIsotopy {g k : Fin 3 → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hk : ∀ i, ContDiff ℝ ∞ (k i)) (hl : ∀ i, LeftInverse (k i) (g i))
    (hr : ∀ i, RightInverse (k i) (g i)) (hd : ∀ i x, 0 < deriv (g i) x) :
    ∃ ψ : AmbientIsotopy, ∀ y, ψ.toFun 1 y = !₂[g 0 (y 0), g 1 (y 1), g 2 (y 2)] := by
  have hp := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := (∞ : WithTop ℕ∞))
  have hsm : ∀ {a : Fin 3 → ℝ → ℝ}, (∀ i, ContDiff ℝ ∞ (a i)) →
      ContDiff ℝ ∞ fun y : V => (!₂[a 0 (y 0), a 1 (y 1), a 2 (y 2)] : V) := fun {a} ha =>
    contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp
      exacts [(ha 0).comp (hp 0), (ha 1).comp (hp 1), (ha 2).comp (hp 2)]
  refine AmbientIsotopy.exists_eq_of_det_pos (hsm hg) (hsm hk)
    (fun y => by ext i; fin_cases i <;> simp [hl _ _])
    (fun y => by ext i; fin_cases i <;> simp [hr _ _]) ?_
  set Φ : V → V := fun y => !₂[g 0 (y 0), g 1 (y 1), g 2 (y 2)]
  have hcoord : ∀ (i : Fin 3) (v : V), fderiv ℝ Φ 0 v i = deriv (g i) 0 * v i := fun i v => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (0 : V)
      ((hsm hg).differentiable (by simp) 0).hasFDerivAt)
    have h2 : HasFDerivAt (fun y : V => g i (y i))
        ((deriv (g i) 0) • EuclideanSpace.proj (𝕜 := ℝ) i) 0 := by
      have hf : HasDerivAt (g i) (deriv (g i) 0) ((0 : V) i) := by
        simpa using ((hg i).differentiable (by simp) 0).hasDerivAt
      exact hf.comp_hasFDerivAt 0 (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have := congrArg (fun L : V →L[ℝ] ℝ => L v) (h1.unique (h2.congr_of_eventuallyEq
      (.of_forall fun y => by fin_cases i <;> simp)))
    simpa using this
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, hcoord]
  exact mul_pos (mul_pos (hd 0 0) (hd 1 0)) (hd 2 0)

/-- Increasing diffeomorphisms of the coordinates of the plane carry a knot in lines and its
inserted tracks to knots of one type. -/
theorem MeetsInLines.exists_productConjugate {K : Knot} {C S : Set ℂ} (h : MeetsInLines K C S)
    (hg₀ : ContDiff ℝ ∞ g₀) (hg₁ : ContDiff ℝ ∞ g₁)
    (hk₀ : ContDiff ℝ ∞ k₀) (hk₁ : ContDiff ℝ ∞ k₁) (hl₀ : LeftInverse k₀ g₀)
    (hl₁ : LeftInverse k₁ g₁) (hr₀ : RightInverse k₀ g₀) (hr₁ : RightInverse k₁ g₁)
    (hd₀ : ∀ x, 0 < deriv g₀ x) (hd₁ : ∀ x, 0 < deriv g₁ x) :
    ∃ (K' : Knot) (h' : MeetsInLines K' ((fun w : ℂ => (⟨g₀ w.re, g₁ w.im⟩ : ℂ)) '' C)
        ((fun w : ℂ => (⟨g₀ w.re, g₁ w.im⟩ : ℂ)) '' S)),
      K'.curve = (fun y : V => !₂[g₀ (y 0), g₁ (y 1), y 2]) ∘ K.curve ∧ K'.type = K.type ∧
      ∀ γ (hγ : IsTracks C S γ),
        ∃ hγ' : IsTracks ((fun w : ℂ => (⟨g₀ w.re, g₁ w.im⟩ : ℂ)) '' C)
            ((fun w : ℂ => (⟨g₀ w.re, g₁ w.im⟩ : ℂ)) '' S)
            (fun q z => ⟨g₀ (γ ⟨k₀ q.re, k₁ q.im⟩ z).re, g₁ (γ ⟨k₀ q.re, k₁ q.im⟩ z).im⟩),
          (h'.insert hγ').type = (h.insert hγ).type ∧ (h'.insert hγ').curve =
            (fun y : V => !₂[g₀ (y 0), g₁ (y 1), y 2]) ∘ (h.insert hγ).curve := by
  obtain ⟨ψ, hψ⟩ := exists_productIsotopy (g := ![g₀, g₁, id]) (k := ![k₀, k₁, id])
    (Fin.forall_fin_succ.2 ⟨hg₀, Fin.forall_fin_two.2 ⟨hg₁, contDiff_id⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hk₀, Fin.forall_fin_two.2 ⟨hk₁, contDiff_id⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hl₀, Fin.forall_fin_two.2 ⟨hl₁, fun _ => rfl⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hr₀, Fin.forall_fin_two.2 ⟨hr₁, fun _ => rfl⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hd₀, Fin.forall_fin_two.2 ⟨hd₁, fun x => by simp⟩⟩)
  have hcont : ∀ {a b : ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContDiff ℝ ∞ fun w : ℂ => (⟨a w.re, b w.im⟩ : ℂ) := fun {a b} ha hb => by
    have e : (fun w : ℂ => (⟨a w.re, b w.im⟩ : ℂ)) =
        fun w => (a w.re : ℂ) + (b w.im : ℂ) * Complex.I :=
      funext fun w => Complex.mk_eq_add_mul_I _ _
    rw [e]
    exact (Complex.ofRealCLM.contDiff.comp (ha.comp Complex.reCLM.contDiff)).add
      ((Complex.ofRealCLM.contDiff.comp (hb.comp Complex.imCLM.contDiff)).mul contDiff_const)
  let e : ℂ ≃ₜ ℂ :=
    { toFun := fun w => ⟨g₀ w.re, g₁ w.im⟩
      invFun := fun w => ⟨k₀ w.re, k₁ w.im⟩
      left_inv := fun w => by simp [hl₀ _, hl₁ _]
      right_inv := fun w => by simp [hr₀ _, hr₁ _]
      continuous_toFun := (hcont hg₀ hg₁).continuous
      continuous_invFun := (hcont hk₀ hk₁).continuous }
  obtain ⟨K', h', ht, hcur, hins⟩ := h.exists_image e ψ fun y => by
    rw [hψ]
    ext i
    fin_cases i <;> simp [point, shadow, e]
  refine ⟨K', h', funext fun t => ?_, ht, fun γ hγ => ?_⟩
  · rw [hcur, comp_apply]
    ext i
    fin_cases i <;> simp [point, shadow, e]
  have hγ' : IsTracks (e '' C) (e '' S) fun q z => e (γ (e.symm q) z) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro _ ⟨q, hq, rfl⟩ <;> simp only [e.symm_apply_apply]
    · exact (hcont hg₀ hg₁).comp (hγ.contDiff q hq)
    · exact fun z hz => congrArg e (hγ.ends q hq z hz)
    · exact fun z => mem_image_of_mem _ (hγ.mem q hq z)
    · rintro _ ⟨q', hq', rfl⟩ z he
      simp only [e.symm_apply_apply] at he
      exact congrArg e (hγ.injective q hq q' hq' z (e.injective he))
  refine ⟨hγ', (hins γ hγ hγ').1, (hins γ hγ hγ').2.trans (funext fun t => ?_)⟩
  simp [hψ]

end PlaneMotion

end Canon
