/-
The axioms of a quasi-Hamiltonian space for the opposite sign of the generating fields.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Braiding
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm

/-!
# The opposite sign of the generating fields

The axioms of a quasi-Hamiltonian space, `dσ = -Φ^*χ`, the moment map condition and the
description of the kernel, are read here with the velocities of `exp (-t ξ) • x` in place of those
of `exp (t ξ) • x`.  Invariance of `σ` then forces `Φ^*χ = 0`: on `G × M` the pull-back of `σ` along
the action differs from `σ` by a form whose derivative is known, so `g (Φ x) g⁻¹` and `Φ x` pull `χ`
back to the same form; hence `Ad (Φ x)` fixes the brackets of the values of `θ ∘ dΦ`, and the
derivative of this condition shows that `χ` vanishes on them.  So the spaces for the opposite sign
are, with the form `-σ`, the quasi-Hamiltonian spaces on which `Φ^*χ` vanishes.

## Main results

* `StatementNotions.QuasiHamiltonian.pullback_cartanThreeForm_eq_zero`: the Cartan form vanishes.
* `StatementNotions.QuasiHamiltonian.isQuasiHamiltonian_neg`,
  `StatementNotions.QuasiHamiltonian.axioms_neg_of_isQuasiHamiltonian`: the two directions.
-/

open Set Function Manifold LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

universe u v v₁ w w₁

noncomputable section

namespace StatementNotions.QuasiHamiltonian

open LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {m : OrthogonalStructure I G}
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [MulAction G M]
  {F₁ K₁ : Type w₁} {M₁ : Type v₁} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [TopologicalSpace K₁] {J₁ : ModelWithCorners ℝ F₁ K₁} [TopologicalSpace M₁]
  [ChartedSpace K₁ M₁]
  [ContMDiffSMul I J ∞ G M]
  {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G} {s : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The two-form on two derivatives of a family of translates, for a moment map condition with a
factor. -/
theorem toBilin_mfderiv_smul (hΦ : ContMDiff J I ∞ Φ)
    (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) σ = σ)
    (hmom : ∀ (x : M) (ξ : E) (w : TangentSpace J x),
      (σ x).toBilin (infinitesimalAt (G := G) I J x ξ) w = s *
        (2⁻¹ * m.bilin ξ (momentDeriv I J Φ x w + adjointEquiv I (Φ x) (momentDeriv I J Φ x w))))
    {g : M₁ → G} {f : M₁ → M} {x : M₁} (hg : MDifferentiableAt J₁ I g x)
    (hf : MDifferentiableAt J₁ J f x) (u w : TangentSpace J₁ x) :
    (σ (g x • f x)).toBilin (mfderiv J₁ J (fun z => g z • f z) x u)
        (mfderiv J₁ J (fun z => g z • f z) x w) =
      (σ (f x)).toBilin (mfderiv J₁ J f x u) (mfderiv J₁ J f x w) + s * (2⁻¹ *
        (m.bilin (momentDeriv I J₁ g x u)
            ((adjointEquiv I (Φ (f x))).symm (momentDeriv I J₁ g x w)) -
          m.bilin (momentDeriv I J₁ g x u) (adjointEquiv I (Φ (f x)) (momentDeriv I J₁ g x w)) +
          m.bilin (momentDeriv I J₁ g x u) (momentDeriv I J₁ (Φ ∘ f) x w +
            adjointEquiv I (Φ (f x)) (momentDeriv I J₁ (Φ ∘ f) x w)) -
          m.bilin (momentDeriv I J₁ g x w) (momentDeriv I J₁ (Φ ∘ f) x u +
            adjointEquiv I (Φ (f x)) (momentDeriv I J₁ (Φ ∘ f) x u)))) := by
  have hΦd := hΦ.mdifferentiable (by simp)
  let k := g x
  let A := adjointEquiv I k
  let Q := adjointEquiv I (Φ (f x))
  let z := k • f x
  let L : TangentSpace J₁ x → TangentSpace J z := fun t =>
    mfderiv J J (fun y : M => k • y) (f x) (mfderiv J₁ J f x t)
  let V : E → TangentSpace J z := fun ξ => infinitesimalAt (G := G) I J z ξ
  have hP : ∀ e, adjointEquiv I (Φ z) (A e) = A (Q e) := fun e => by
    show adjointRep I (Φ z) (adjointRep I k e) = adjointRep I k (adjointRep I (Φ (f x)) e)
    rw [show Φ z = k * Φ (f x) * k⁻¹ from heq k (f x)]
    exact (adjointRep_mul (k * Φ (f x) * k⁻¹) k e).symm.trans
      ((congrArg (fun q : G => adjointRep I q e) (inv_mul_cancel_right _ _)).trans
        (adjointRep_mul k (Φ (f x)) e))
  have hP' : ∀ e, (adjointEquiv I (Φ z)).symm (A e) = A (Q.symm e) := fun e => by
    rw [LinearEquiv.symm_apply_eq, hP, Q.apply_symm_apply]
  have hAB : ∀ e e', m.bilin (A e) (A e') = m.bilin e e' := m.bilin_adjointEquiv k
  have haV : ∀ ξ, momentDeriv I J Φ z (V (A ξ)) = A (Q.symm ξ - ξ) := fun ξ => by
    rw [map_sub, ← hP']
    exact momentDeriv_infinitesimalAt (hΦd z) (fun q => heq q z) _
  have haL : ∀ t, momentDeriv I J Φ z (L t) = A (momentDeriv I J₁ (Φ ∘ f) x t) := fun t => by
    refine (momentDeriv_comp (hΦd _) (mdifferentiableAt_const_smul I k (f x)) _).symm.trans ?_
    rw [show (Φ ∘ fun y : M => k • y) = fun y => k * Φ y * k⁻¹ from
      funext (heq k), momentDeriv_conj (hΦd _), momentDeriv_comp (hΦd _) hf]
  have hdF : ∀ t, mfderiv J₁ J (fun q => g q • f q) x t =
      V (A (momentDeriv I J₁ g x t)) + L t := fun t => mfderiv_smul_family hg hf t
  have hLL : ∀ t t', (σ z).toBilin (L t) (L t') =
      (σ (f x)).toBilin (mfderiv J₁ J f x t) (mfderiv J₁ J f x t') := fun t t' => by
    conv_rhs => rw [← hinv k]
    exact (pullback_toBilin _ _ _ _ _).symm
  have hVL : ∀ ξ t, (σ z).toBilin (V (A ξ)) (L t) = s * (2⁻¹ * m.bilin ξ
      (momentDeriv I J₁ (Φ ∘ f) x t + Q (momentDeriv I J₁ (Φ ∘ f) x t))) := fun ξ t => by
    rw [hmom z, haL, hP, ← map_add, hAB]
  have hskew : ∀ a b, (σ z).toBilin a b = -(σ z).toBilin b a := fun a b =>
    ((ContinuousAlternatingMap.isAlt_toBilin (σ z)).neg b a).symm
  show (σ z).toBilin _ _ = _
  rw [hdF, hdF, LinearMap.map_add₂, map_add, map_add, hLL, hVL, hskew (L u) (V _), hVL,
    hmom z, haV, hP, ← map_add, hAB, map_sub, Q.apply_symm_apply]
  simp only [map_add, map_sub]
  ring

omit [ContMDiffSMul I J ∞ G M] [MulAction G M] [FiniteDimensional ℝ E] in
/-- The pull-back of a two-form on two vectors. -/
theorem pullback_pair (f : M₁ → M) (x : M₁) (u w : TangentSpace J₁ x) :
    Manifold.pullback J₁ J f σ x ![u, w] =
      σ (f x) ![mfderiv J₁ J f x u, mfderiv J₁ J f x w] := by
  rw [pullback_apply]
  exact congrArg (σ (f x)) (funext fun i => by fin_cases i <;> rfl)

/-- The form on `G × M` by which the pull-back of `σ` along the action differs from `σ`. -/
theorem pullback_smul_eq [IsManifold J ∞ M] (hΦ : ContMDiff J I ∞ Φ)
    (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) σ = σ)
    (hmom : ∀ (x : M) (ξ : E) (w : TangentSpace J x),
      (σ x).toBilin (infinitesimalAt (G := G) I J x ξ) w = s *
        (2⁻¹ * m.bilin ξ (momentDeriv I J Φ x w + adjointEquiv I (Φ x) (momentDeriv I J Φ x w)))) :
    Manifold.pullback (I.prod J) J (fun p : G × M => p.1 • p.2) σ =
      Manifold.pullback (I.prod J) J Prod.snd σ + (s * 2⁻¹) •
        (wedgeOne (I.prod J) m.formCLM
            (Manifold.pullback (I.prod J) I (fun p : G × M => p.1) (leftMaurerCartan I))
            (Manifold.pullback (I.prod J) I (fun p : G × M => Φ p.2) (rightMaurerCartan I)) +
          wedgeOne (I.prod J) m.formCLM
            (Manifold.pullback (I.prod J) I (fun p : G × M => p.1 * Φ p.2) (leftMaurerCartan I))
            (Manifold.pullback (I.prod J) I (fun p : G × M => p.1⁻¹) (rightMaurerCartan I))) := by
  have hΦd := hΦ.mdifferentiable (by simp)
  refine eq_of_toBilin_eq fun p u w => ?_
  have h1 : MDifferentiableAt (I.prod J) I (fun p : G × M => p.1) p := mdifferentiableAt_fst
  have h2 : MDifferentiableAt (I.prod J) I (fun p : G × M => Φ p.2) p :=
    (hΦd p.2).comp p mdifferentiableAt_snd
  have hc : ∀ a b, m.bilin ((adjointEquiv I (Φ p.2)).symm a) b =
      m.bilin a (adjointEquiv I (Φ p.2) b) := fun a b => by
    rw [← m.bilin_adjointEquiv (Φ p.2), LinearEquiv.apply_symm_apply]
  have hA : ∀ (t : TangentSpace (I.prod J) p) , adjointEquiv I (p.1)⁻¹
      (adjointEquiv I p.1 (momentDeriv I (I.prod J) (fun p : G × M => p.1) p t)) =
      momentDeriv I (I.prod J) (fun p : G × M => p.1) p t := fun t =>
    (adjointEquiv I p.1).symm_apply_apply _
  refine (pullback_pair (J := J) (J₁ := I.prod J) (fun p : G × M => p.1 • p.2) p u w).trans ?_
  refine (toBilin_mfderiv_smul hΦ heq hinv hmom h1 mdifferentiableAt_snd u w).trans ?_
  simp only [ContinuousAlternatingMap.toBilin_apply, Pi.add_apply, Pi.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    wedgeOne_apply_one, pullback_leftMaurerCartan_eq_momentDeriv,
    pullback_rightMaurerCartan_eq_adjointEquiv, momentDeriv_mul h1 h2, momentDeriv_inv h1,
    OrthogonalStructure.formCLM_apply]
  rw [pullback_pair]
  simp only [show Φ ∘ Prod.snd = fun p : G × M => Φ p.2 from rfl]
  have hc' : ∀ a b, m.bilin a ((adjointEquiv I (Φ p.2)).symm b) =
      m.bilin b (adjointEquiv I (Φ p.2) a) := fun a b => by rw [m.bilin_comm, hc]
  have hB : ∀ t t', m.bilin (momentDeriv I (I.prod J) (fun p : G × M => Φ p.2) p t)
      (momentDeriv I (I.prod J) (fun p : G × M => p.1) p t') =
      m.bilin (momentDeriv I (I.prod J) (fun p : G × M => p.1) p t')
        (momentDeriv I (I.prod J) (fun p : G × M => Φ p.2) p t) := fun t t' => m.bilin_comm _ _
  simp only [map_neg, hA, map_add, LinearMap.add_apply, hc, hc', hB]
  ring

/-- **The Cartan form for the opposite sign.** If `dσ = -Φ^*χ` and the moment map condition holds
with the factor `-1`, then on `G × M` the maps `(g, x) ↦ g (Φ x) g⁻¹` and `(g, x) ↦ Φ x` pull the
Cartan three-form back to the same form. -/
theorem pullback_conj_cartanThreeForm [IsManifold J ∞ M] [I.Boundaryless]
    (hσ : IsSmoothForm J σ) (hΦ : ContMDiff J I ∞ Φ)
    (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) σ = σ)
    (hd : Manifold.extDeriv J σ = -Manifold.pullback J I Φ m.cartanThreeForm)
    (hmom : ∀ (x : M) (ξ : E) (w : TangentSpace J x),
      (σ x).toBilin (infinitesimalAt (G := G) I J x ξ) w = (-1) *
        (2⁻¹ * m.bilin ξ (momentDeriv I J Φ x w + adjointEquiv I (Φ x) (momentDeriv I J Φ x w)))) :
    Manifold.pullback (I.prod J) I (fun p : G × M => p.1 * Φ p.2 * p.1⁻¹) m.cartanThreeForm =
      Manifold.pullback (I.prod J) I (fun p : G × M => Φ p.2) m.cartanThreeForm := by
  have hact : ContMDiff (I.prod J) J ∞ (fun p : G × M => p.1 • p.2) :=
    (contMDiff_fst (I := I) (J := J)).smul (I := I) contMDiff_snd
  have h1 : ContMDiff (I.prod J) I ∞ (fun p : G × M => p.1) := contMDiff_fst
  have h2 : ContMDiff (I.prod J) I ∞ (fun p : G × M => Φ p.2) := hΦ.comp contMDiff_snd
  have h12 : ContMDiff (I.prod J) I ∞ (fun p : G × M => p.1 * Φ p.2) := h1.mul h2
  have hi : ContMDiff (I.prod J) I ∞ (fun p : G × M => p.1⁻¹) := h1.inv
  have hW := isSmoothForm_wedgeOne_pullback m h1 h2
  have hW' := isSmoothForm_wedgeOne_pullback m h12 hi
  have key := congrArg (Manifold.extDeriv (I.prod J)) (pullback_smul_eq hΦ heq hinv hmom)
  rw [Manifold.extDeriv_pullback hσ hact, hd, extDeriv_add (hσ.pullback contMDiff_snd)
    ((hW.add hW').const_smul _), Manifold.extDeriv_pullback hσ contMDiff_snd, hd,
    Manifold.extDeriv_smul, extDeriv_add hW hW', extDeriv_wedgeOne_pullback m h1 h2,
    extDeriv_wedgeOne_pullback m h12 hi,
    pullback_cartanThreeForm_inv m (h1.mdifferentiable (by simp))] at key
  have hneg : ∀ (f : G × M → M), Manifold.pullback (I.prod J) J f
      (-Manifold.pullback J I Φ m.cartanThreeForm) =
        -Manifold.pullback (I.prod J) J f (Manifold.pullback J I Φ m.cartanThreeForm) :=
    fun f => rfl
  rw [hneg, hneg, ← pullback_comp_form (hΦ.mdifferentiable (by simp))
    (hact.mdifferentiable (by simp)), ← pullback_comp_form (hΦ.mdifferentiable (by simp))
    mdifferentiable_snd, show (Φ ∘ fun p : G × M => p.1 • p.2) =
      fun p => p.1 * Φ p.2 * p.1⁻¹ from funext fun p => heq p.1 p.2,
    show Φ ∘ Prod.snd = fun p : G × M => Φ p.2 from rfl] at key
  generalize Manifold.pullback (I.prod J) I (fun p : G × M => p.1 * Φ p.2 * p.1⁻¹)
    m.cartanThreeForm = X, Manifold.pullback (I.prod J) I (fun p : G × M => Φ p.2)
    m.cartanThreeForm = Y at key ⊢
  have h3 : (2 : ℝ) • X = (2 : ℝ) • Y := by
    linear_combination (norm := module) (-1 : ℝ) • key
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h3

/-- For the opposite sign, `Ad (Φ x)` fixes the brackets of the values of `θ ∘ dΦ` at `x`. -/
theorem adjointEquiv_lieBracket [IsManifold J ∞ M] [I.Boundaryless]
    (hσ : IsSmoothForm J σ) (hΦ : ContMDiff J I ∞ Φ)
    (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) σ = σ)
    (hd : Manifold.extDeriv J σ = -Manifold.pullback J I Φ m.cartanThreeForm)
    (hmom : ∀ (x : M) (ξ : E) (w : TangentSpace J x),
      (σ x).toBilin (infinitesimalAt (G := G) I J x ξ) w = (-1) *
        (2⁻¹ * m.bilin ξ (momentDeriv I J Φ x w + adjointEquiv I (Φ x) (momentDeriv I J Φ x w))))
    (x : M) (u v : TangentSpace J x) :
    adjointEquiv I (Φ x) (lieBracketCLM I G (momentDeriv I J Φ x u) (momentDeriv I J Φ x v)) =
      lieBracketCLM I G (momentDeriv I J Φ x u) (momentDeriv I J Φ x v) := by
  have hΦd := hΦ.mdifferentiable (by simp)
  let p : G × M := (1, x)
  have h1 : MDifferentiableAt (I.prod J) I (fun p : G × M => p.1) p := mdifferentiableAt_fst
  have h2 : MDifferentiableAt (I.prod J) I (fun p : G × M => Φ p.2) p :=
    (hΦd p.2).comp p mdifferentiableAt_snd
  have h12 : MDifferentiableAt (I.prod J) I (fun p : G × M => p.1 * Φ p.2) p :=
    ((contMDiff_mul I ∞).mdifferentiableAt (by simp)).comp p (h1.prodMk h2)
  have hi : MDifferentiableAt (I.prod J) I (fun p : G × M => p.1⁻¹) p :=
    ((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)).comp p h1
  have e1 : ∀ t : TangentSpace (I.prod J) p,
      momentDeriv I (I.prod J) (fun p : G × M => p.1) p t = (t : E × F).1 := fun t => by
    rw [momentDeriv_eq_mfderiv h1, show (fun y : G × M => (p.1)⁻¹ * y.1) = Prod.fst from
      funext fun y => by simp [p], mfderiv_fst]
    rfl
  have e2 : ∀ t : TangentSpace (I.prod J) p, momentDeriv I (I.prod J) (fun p : G × M => Φ p.2) p t =
      momentDeriv I J Φ x (t : E × F).2 := fun t => by
    refine (momentDeriv_comp (f := (Prod.snd : G × M → M)) (hΦd x) mdifferentiableAt_snd t).trans ?_
    rw [mfderiv_snd]
    rfl
  have e3 : ∀ t : TangentSpace (I.prod J) p,
      momentDeriv I (I.prod J) (fun p : G × M => p.1 * Φ p.2 * p.1⁻¹) p t =
      (adjointEquiv I (Φ x)).symm (t : E × F).1 - (t : E × F).1 +
        momentDeriv I J Φ x (t : E × F).2 := fun t => by
    have hone : ∀ z : E, adjointEquiv I (1 : G) z = z := fun z => adjointRep_one (I := I) (G := G) z
    have hone' : ∀ z : E, (adjointEquiv I (1 : G)⁻¹).symm z = z := fun z => by
      rw [LinearEquiv.symm_apply_eq, inv_one, hone]
    rw [momentDeriv_mul h12 hi, momentDeriv_mul h1 h2, momentDeriv_inv h1, e1, e2]
    refine (congrArg₂ (fun a b : E => a + -b) (hone' _) (hone _)).trans ?_
    rw [sub_add_eq_add_sub, sub_eq_add_neg]
  have key : ∀ ξ : E, m.bilin ((adjointEquiv I (Φ x)).symm ξ - ξ)
      (lieBracketCLM I G (momentDeriv I J Φ x u) (momentDeriv I J Φ x v)) = 0 := fun ξ => by
    let t₁ : TangentSpace (I.prod J) p := ((ξ, 0) : E × F)
    let t₂ : TangentSpace (I.prod J) p := ((0, u) : E × F)
    let t₃ : TangentSpace (I.prod J) p := ((0, v) : E × F)
    have h := congrArg (fun η => η p ![t₁, t₂, t₃])
      (pullback_conj_cartanThreeForm hσ hΦ heq hinv hd hmom)
    simp only [pullback_cartanThreeForm_apply, pullback_leftMaurerCartan_eq_momentDeriv, e2, e3]
      at h
    replace h : 1 / 2 * m.bilin ((adjointEquiv I (Φ x)).symm ξ - ξ + momentDeriv I J Φ x 0)
        (lieBracketCLM I G ((adjointEquiv I (Φ x)).symm 0 - 0 + momentDeriv I J Φ x u)
          ((adjointEquiv I (Φ x)).symm 0 - 0 + momentDeriv I J Φ x v)) =
        1 / 2 * m.bilin (momentDeriv I J Φ x 0)
          (lieBracketCLM I G (momentDeriv I J Φ x u) (momentDeriv I J Φ x v)) := h
    rw [map_zero, map_zero, sub_zero, zero_add, zero_add, add_zero, map_zero,
      LinearMap.zero_apply, mul_zero] at h
    linarith
  generalize lieBracketCLM I G (momentDeriv I J Φ x u) (momentDeriv I J Φ x v) = S at key ⊢
  rw [← sub_eq_zero]
  refine m.nondegenerate.1 _ fun (ξ : E) => ?_
  have h := key ξ
  rw [map_sub, LinearMap.sub_apply, ← m.bilin_adjointEquiv (Φ x), LinearEquiv.apply_symm_apply,
    m.bilin_comm, m.bilin_comm ξ] at h
  show m.bilin (adjointEquiv I (Φ x) S - S) ξ = 0
  rwa [map_sub, LinearMap.sub_apply]

omit [MulAction G M] [ContMDiffSMul I J ∞ G M] in
/-- If `Ad (Φ x)` fixes the brackets of the values of `θ ∘ dΦ` at every point `x`, then a value that
it fixes itself commutes with them. -/
theorem lieBracket_lieBracket_eq_zero [IsManifold J ∞ M] [I.Boundaryless] [J.Boundaryless]
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hΦ : ContMDiff J I ∞ Φ)
    (hfix : ∀ (x : M) (u v : TangentSpace J x), adjointEquiv I (Φ x)
        (lieBracketCLM I G (momentDeriv I J Φ x u) (momentDeriv I J Φ x v)) =
      lieBracketCLM I G (momentDeriv I J Φ x u) (momentDeriv I J Φ x v))
    (x : M) (u v w : TangentSpace J x)
    (hu : adjointEquiv I (Φ x) (momentDeriv I J Φ x u) = momentDeriv I J Φ x u) :
    lieBracketCLM I G (momentDeriv I J Φ x u)
      (lieBracketCLM I G (momentDeriv I J Φ x v) (momentDeriv I J Φ x w)) = 0 := by
  have hΦd := hΦ.mdifferentiable (by simp)
  let y : F → G := Φ ∘ (extChartAt J x).symm
  let z₀ : F := extChartAt J x x
  have hyx : y z₀ = Φ x := congrArg Φ (extChartAt_to_inv x)
  have hy : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, F) I ∞ y z :=
    eventually_contMDiffAt_comp_symm (Filter.Eventually.of_forall fun q => hΦ q)
  have hL : ∀ t : F, logDeriv I y z₀ t = momentDeriv I J Φ x t := fun t =>
    (logDeriv_extChartAt_self (hΦd x) t).trans (pullback_leftMaurerCartan_eq_momentDeriv Φ x t)
  let u' : F := u
  let v' : F := v
  let w' : F := w
  let S : F → E := fun z => lieBracketCLM I G (logDeriv I y z v') (logDeriv I y z w')
  have hS : ∀ᶠ z in 𝓝 z₀, chartAd I (y z)⁻¹ (S z) = S z := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x), hy]
      with z hz hyz
    have hψ : MDifferentiableAt 𝓘(ℝ, F) J (extChartAt J x).symm z :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hz)).mdifferentiableAt (by simp)
    have hLz : ∀ t : F, logDeriv I y z t = momentDeriv I J Φ ((extChartAt J x).symm z)
        (mfderiv 𝓘(ℝ, F) J (extChartAt J x).symm z t) := fun t =>
      (mfderiv_inv_mul_comp I (hyz.mdifferentiableAt (by simp)) t).symm.trans
        (momentDeriv_comp (hΦd _) hψ t)
    have h : adjointEquiv I (y z) (S z) = S z := by
      show adjointEquiv I (y z) (lieBracketCLM I G (logDeriv I y z v') (logDeriv I y z w')) =
        lieBracketCLM I G (logDeriv I y z v') (logDeriv I y z w')
      rw [hLz, hLz]
      exact hfix _ _ _
    rw [chartAd_eq_adjointRep]
    exact (LinearEquiv.symm_apply_eq _).2 h.symm
  have hLd : DifferentiableAt ℝ (logDeriv I y) z₀ :=
    (contDiffAt_logDeriv I hy.self_of_nhds).differentiableAt (by simp)
  have hSd : DifferentiableAt ℝ S z₀ :=
    ((lieBracketCLM I G).differentiableAt.comp z₀
      (hLd.clm_apply (differentiableAt_const v'))).clm_apply
      (hLd.clm_apply (differentiableAt_const w'))
  have hAd : DifferentiableAt ℝ (fun z => chartAd I (y z)⁻¹) z₀ :=
    (contDiffAt_chartAd I hy.self_of_nhds.inv).differentiableAt (by simp)
  have h1 := DFunLike.congr_fun
    ((Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hS).symm.trans
      (hAd.hasFDerivAt.clm_apply hSd.hasFDerivAt).fderiv) u'
  have h2 := fderiv_chartAd_inv I hy u' (S z₀)
  rw [hS.self_of_nhds] at h2
  replace h1 : fderiv ℝ S z₀ u' = chartAd I (y z₀)⁻¹ (fderiv ℝ S z₀ u') +
    fderiv ℝ (fun z => chartAd I (y z)⁻¹) z₀ u' (S z₀) := h1
  have hS₀ : S z₀ = lieBracketCLM I G (momentDeriv I J Φ x v) (momentDeriv I J Φ x w) :=
    congrArg₂ (fun a b => lieBracketCLM I G a b) (hL v') (hL w')
  rw [h2, hL, hS₀, hyx, chartAd_eq_adjointRep] at h1
  have hQS := hfix x v w
  generalize lieBracketCLM I G (momentDeriv I J Φ x v) (momentDeriv I J Φ x w) = S₀ at h1 hQS ⊢
  generalize fderiv ℝ S z₀ u' = D at h1
  have hT : lieBracketCLM I G (momentDeriv I J Φ x u) S₀ = (adjointEquiv I (Φ x)).symm D - D := by
    rw [lieBracketCLM_eq_neg_structureForm]
    refine neg_eq_iff_eq_neg.2 ?_
    rw [neg_sub]
    exact eq_sub_of_add_eq' h1.symm
  have hQT : adjointEquiv I (Φ x) (lieBracketCLM I G (momentDeriv I J Φ x u) S₀) =
      lieBracketCLM I G (momentDeriv I J Φ x u) S₀ := by
    have h := lieBracketCLM_chartAd (I := I) (Φ x) (momentDeriv I J Φ x u) S₀
    rw [chartAd_eq_adjointRep] at h
    exact h.symm.trans (congrArg₂ (fun a b => lieBracketCLM I G a b) hu hQS)
  refine m.bilin_eq_zero hm _ ?_
  conv_lhs =>
    rw [hT, map_sub, ← m.bilin_adjointEquiv (Φ x), ← hT, hQT, LinearEquiv.apply_symm_apply]
  exact sub_self _

/-- An isometry of a definite form splits the space into its fixed vectors and the differences. -/
theorem exists_fixed_add_sub {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {A : V ≃ₗ[ℝ] V} (hp : ∀ x, B x x = 0 → x = 0)
    (hA : ∀ x y, B (A x) (A y) = B x y) (y : V) :
    ∃ k ξ, A k = k ∧ k + (A.symm ξ - ξ) = y := by
  set L : V →ₗ[ℝ] V := A.symm.toLinearMap - LinearMap.id with hL
  have mem : ∀ z, z ∈ LinearMap.ker L ↔ A z = z := fun z =>
    LinearMap.mem_ker.trans (sub_eq_zero.trans
      ((LinearEquiv.symm_apply_eq A).trans eq_comm))
  have disj : Disjoint (LinearMap.range L) (LinearMap.ker L) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨z, rfl⟩ hz
    have h : B (L z) (A.symm z) = B (L z) z := by
      rw [← hA, (mem _).1 hz, LinearEquiv.apply_symm_apply]
    exact hp _ ((map_sub (B (L z)) (A.symm z) z).trans (sub_eq_zero.2 h))
  have sup : LinearMap.range L ⊔ LinearMap.ker L = ⊤ :=
    Submodule.eq_top_of_disjoint _ _ (LinearMap.finrank_range_add_finrank_ker L).ge disj
  obtain ⟨_, ⟨ξ, rfl⟩, k, hk, hsum⟩ := Submodule.mem_sup.1 (sup ▸ Submodule.mem_top (x := y))
  exact ⟨k, ξ, (mem k).1 hk, (add_comm _ _).trans hsum⟩

/-- **The Cartan form vanishes for the opposite sign.** If `dσ = -Φ^*χ` and the moment map condition
holds with the factor `-1`, then `Φ^*χ = 0`. -/
theorem pullback_cartanThreeForm_eq_zero [IsManifold J ∞ M] [I.Boundaryless] [J.Boundaryless]
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hσ : IsSmoothForm J σ) (hΦ : ContMDiff J I ∞ Φ)
    (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) σ = σ)
    (hd : Manifold.extDeriv J σ = -Manifold.pullback J I Φ m.cartanThreeForm)
    (hmom : ∀ (x : M) (ξ : E) (w : TangentSpace J x),
      (σ x).toBilin (infinitesimalAt (G := G) I J x ξ) w = (-1) *
        (2⁻¹ * m.bilin ξ (momentDeriv I J Φ x w + adjointEquiv I (Φ x) (momentDeriv I J Φ x w)))) :
    Manifold.pullback J I Φ m.cartanThreeForm = 0 := by
  have hfix := adjointEquiv_lieBracket hσ hΦ heq hinv hd hmom
  have hcyc : ∀ p q r : E, m.bilin p (lieBracketCLM I G q r) = m.bilin q (lieBracketCLM I G r p) :=
    fun p q r => by
      have e := cubicForm_cyclic I m.formCLM (formCLM_chartAd m) (formCLM_comm m) r p q
      simp only [cubicForm, OrthogonalStructure.formCLM_apply] at e
      simp only [lieBracketCLM_eq_neg_structureForm, map_neg, neg_inj]
      rw [m.bilin_comm p, m.bilin_comm q, e]
  funext x
  refine ContinuousAlternatingMap.ext fun t => ?_
  rw [show t = ![t 0, t 1, t 2] by funext i; fin_cases i <;> rfl, pullback_cartanThreeForm_apply]
  simp only [pullback_leftMaurerCartan_eq_momentDeriv, OrthogonalStructure.formCLM_apply]
  set a := momentDeriv I J Φ x with ha
  obtain ⟨k, ξ, hk, hkξ⟩ := exists_fixed_add_sub (m.bilin_eq_zero hm)
    (m.bilin_adjointEquiv (Φ x)) (a (t 1))
  have hak : a (t 1 - infinitesimalAt (G := G) I J x ξ) = k := by
    rw [map_sub, ha, momentDeriv_infinitesimalAt ((hΦ x).mdifferentiableAt (by simp))
      (fun g => heq g x), ← ha, ← hkξ, add_sub_cancel_right]
  have hkk : lieBracketCLM I G k (lieBracketCLM I G k (a (t 2))) = 0 := by
    have h := lieBracket_lieBracket_eq_zero hm hΦ hfix x
      (t 1 - infinitesimalAt (G := G) I J x ξ) (t 1 - infinitesimalAt (G := G) I J x ξ) (t 2)
    rw [← ha, hak] at h
    exact h hk
  have hk0 : lieBracketCLM I G k (a (t 2)) = 0 := by
    refine m.bilin_eq_zero hm _ ?_
    rw [hcyc, hcyc, lieBracketCLM_swap, hkk, neg_zero, map_zero]
  have hS : m.bilin ((adjointEquiv I (Φ x)).symm ξ - ξ)
      (lieBracketCLM I G (a (t 2)) (a (t 0))) = 0 := by
    rw [map_sub, LinearMap.sub_apply, ← m.bilin_adjointEquiv (Φ x), LinearEquiv.apply_symm_apply,
      hfix, sub_self]
  rw [← hkξ, map_add, add_apply, hk0, zero_add, hcyc, hS, mul_zero]
  rfl

/-- **The opposite sign is covered.** If `(M, σ, Φ)` satisfies the axioms of a quasi-Hamiltonian
space with the velocities of `exp (-t ξ) • x` as generating fields, then `(M, -σ, Φ)` is a
quasi-Hamiltonian space. -/
theorem isQuasiHamiltonian_neg [IsManifold J ∞ M] [I.Boundaryless] [J.Boundaryless]
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hσ : IsSmoothForm J σ) (hΦ : ContMDiff J I ∞ Φ)
    (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) σ = σ)
    (hd : Manifold.extDeriv J σ = -Manifold.pullback J I Φ m.cartanThreeForm)
    (hmom : ∀ (ξ : GroupLieAlgebra I G) (x : M) (v : TangentSpace J x),
      σ x ![-generatingVectorField I J ξ x, v] = 1 / 2 * m.form
        (show E from Manifold.pullback J I Φ (leftMaurerCartan I + rightMaurerCartan I) x ![v]) ξ)
    (hker : ∀ (x : M) (v : TangentSpace J x), (∀ w, σ x ![v, w] = 0) ↔
      ∃ ξ, adjointRep I (Φ x) ξ = -ξ ∧ -generatingVectorField I J ξ x = v) :
    IsQuasiHamiltonian J m (-σ) Φ := by
  have hneg : ∀ (x : M) (u v : TangentSpace J x), σ x ![-u, v] = -σ x ![u, v] := fun x u v =>
    LinearMap.map_neg₂ (σ x).toBilin u v
  have hχ : Manifold.pullback J I Φ m.cartanThreeForm = 0 := by
    refine pullback_cartanThreeForm_eq_zero hm hσ hΦ heq hinv hd fun x ξ w => ?_
    have h := hmom ξ x w
    rw [hneg] at h
    rw [← one_div, m.bilin_comm, ← pullback_leftMaurerCartan_add_right, neg_one_mul]
    exact neg_eq_iff_eq_neg.1 h
  refine ⟨‹_›, hσ.neg, hΦ, heq, fun g => ?_, ?_, fun ξ x v => ?_, fun x v => ?_⟩
  · exact congrArg Neg.neg (hinv g)
  · rw [← neg_one_smul ℝ σ, Manifold.extDeriv_smul, hd, hχ, neg_zero, smul_zero]
  · exact (hneg x _ v).symm.trans (hmom ξ x v)
  · refine (forall_congr' fun w => neg_eq_zero).trans ((hker x v).trans ⟨?_, ?_⟩)
    · rintro ⟨ξ, hξ, hv⟩
      refine ⟨-ξ, by rw [map_neg, hξ], (map_neg _ ξ).trans hv⟩
    · rintro ⟨ξ, hξ, hv⟩
      refine ⟨-ξ, by rw [map_neg, hξ], ?_⟩
      rw [← hv]
      exact (congrArg Neg.neg (map_neg _ ξ)).trans (neg_neg _)

omit [ContMDiffSMul I J ∞ G M] in
/-- The converse: with the negated form, a quasi-Hamiltonian space on which `Φ^*χ` vanishes
satisfies the axioms for the velocities of `exp (-t ξ) • x`. -/
theorem axioms_neg_of_isQuasiHamiltonian [IsManifold J ∞ M] (h : IsQuasiHamiltonian J m σ Φ)
    (h0 : Manifold.pullback J I Φ m.cartanThreeForm = 0) :
    Manifold.extDeriv J (-σ) = -Manifold.pullback J I Φ m.cartanThreeForm ∧
    (∀ (ξ : GroupLieAlgebra I G) (x : M) (v : TangentSpace J x),
      (-σ) x ![-generatingVectorField I J ξ x, v] = 1 / 2 * m.form
        (show E from Manifold.pullback J I Φ (leftMaurerCartan I + rightMaurerCartan I) x ![v]) ξ) ∧
    ∀ (x : M) (v : TangentSpace J x), (∀ w, (-σ) x ![v, w] = 0) ↔
      ∃ ξ, adjointRep I (Φ x) ξ = -ξ ∧ -generatingVectorField I J ξ x = v := by
  refine ⟨?_, fun ξ x v => ?_, fun x v => ?_⟩
  · rw [← neg_one_smul ℝ σ, Manifold.extDeriv_smul, h.extDeriv_eq, h0, neg_zero, smul_zero]
  · refine Eq.trans ?_ (h.apply_generatingVectorField ξ x v)
    exact (congrArg Neg.neg (LinearMap.map_neg₂ (σ x).toBilin _ v)).trans (neg_neg _)
  · refine (forall_congr' fun w => neg_eq_zero).trans ((h.kernel_eq x v).trans ⟨?_, ?_⟩)
    · rintro ⟨ξ, hξ, hv⟩
      refine ⟨-ξ, by rw [map_neg, hξ], ?_⟩
      rw [← hv]
      exact (congrArg Neg.neg (map_neg _ ξ)).trans (neg_neg _)
    · rintro ⟨ξ, hξ, hv⟩
      refine ⟨-ξ, by rw [map_neg, hξ], (map_neg _ ξ).trans hv⟩

end StatementNotions.QuasiHamiltonian

end
