/-
Derivatives of the right hand side as smooth functions of the derivatives of the unknown.
-/
import Canon.Lemmas.Parabolic.Torus.Quasilinear.Coercive
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Jet expressions

`Parabolic.jetValue σ U x` lists the derivatives `∂^l U_j x` selected by `σ`.

* `Parabolic.exists_pdl_comp_jetValue`: a derivative of a smooth function of the time, the point
  and finitely many derivatives of `U` is again such a function.
* `Parabolic.QuasilinearSystem.exists_pdl_rhs_eq`: so is every derivative of the right hand side of an
  admissible system. This gives the continuity and the smoothness of solutions.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Parabolic

variable {d m L : ℕ}

/-- The values at `x` of the derivatives of the tuple selected by `σ`. -/
def jetValue {κ : Type*} (σ : κ → Fin m × List (Fin d)) (U : Fin m → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : κ → ℝ :=
  fun b => pdl (σ b).2 (U (σ b).1) x

/-- The selected derivatives of a smooth tuple are smooth. -/
theorem contDiff_jetValue {κ : Type*} [Fintype κ] (σ : κ → Fin m × List (Fin d))
    {U : Fin m → (Fin d → ℝ) → ℝ} (hU : ∀ j, ContDiff ℝ ∞ (U j)) :
    ContDiff ℝ ∞ (jetValue σ U) :=
  contDiff_pi.2 fun b => contDiff_pdl (hU _) (σ b).2

/-- One derivative of a smooth function of derivatives of the unknown is a smooth function of
derivatives of one order more. -/
theorem exists_pd_comp_jetValue {κ : Type} [Fintype κ] (σ : κ → Fin m × List (Fin d))
    {G : ℝ × (Fin d → ℝ) × (κ → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (i : Fin d) :
    ∃ G' : ℝ × (Fin d → ℝ) × (κ ⊕ κ → ℝ) → ℝ, ContDiff ℝ ∞ G' ∧
      ∀ t (U : Fin m → (Fin d → ℝ) → ℝ), (∀ j, ContDiff ℝ ∞ (U j)) → ∀ x,
        pd i (fun y => G (t, y, jetValue σ U y)) x =
          G' (t, x, jetValue (Sum.elim σ fun b => ((σ b).1, i :: (σ b).2)) U x) := by
  refine ⟨fun z => fderiv ℝ G (z.1, z.2.1, fun b => z.2.2 (Sum.inl b))
    (0, Pi.single i 1, fun b => z.2.2 (Sum.inr b)), ?_, fun t U hU x => ?_⟩
  · exact ((hG.fderiv_right (m := ∞) (by simp)).comp (contDiff_fst.prodMk
      (contDiff_snd.fst.prodMk (contDiff_pi.2 fun b => by fun_prop)))).clm_apply
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_pi.2 fun b => by fun_prop)))
  · have hJ : HasFDerivAt (jetValue σ U) (fderiv ℝ (jetValue σ U) x) x :=
      ((contDiff_jetValue σ hU).differentiable (by simp) x).hasFDerivAt
    have h2 := ((hG.differentiable (by simp) _).hasFDerivAt).comp x
      ((hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk hJ))
    have hv : ∀ b, fderiv ℝ (jetValue σ U) x (Pi.single i 1) b =
        pd i (pdl (σ b).2 (U (σ b).1)) x := fun b => by
      unfold jetValue
      rw [pd, fderiv_pi (φ := fun c y => pdl (σ c).2 (U (σ c).1) y)
        fun c => (contDiff_pdl (hU _) (σ c).2).differentiable (by simp) x]
      rfl
    change fderiv ℝ _ x (Pi.single i 1) = _
    rw [show (fun y => G (t, y, jetValue σ U y)) = G ∘ fun y => (t, id y, jetValue σ U y) from rfl,
      h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, _root_.zero_apply]
    refine congrArg₂ (fun p q => fderiv ℝ G p q) rfl ?_
    exact Prod.ext rfl (Prod.ext rfl (funext hv))

/-- Every derivative of a smooth function of derivatives of the unknown is such a function. -/
theorem exists_pdl_comp_jetValue (l : List (Fin d)) :
    ∀ {κ : Type} [Fintype κ] (σ : κ → Fin m × List (Fin d)) (N : ℕ),
      (∀ b, (σ b).2.length ≤ N) → ∀ (G : ℝ × (Fin d → ℝ) × (κ → ℝ) → ℝ), ContDiff ℝ ∞ G →
      ∃ (κ' : Type) (_ : Fintype κ') (σ' : κ' → Fin m × List (Fin d))
        (G' : ℝ × (Fin d → ℝ) × (κ' → ℝ) → ℝ), (∀ b, (σ' b).2.length ≤ N + l.length) ∧
        ContDiff ℝ ∞ G' ∧
        ∀ t (U : Fin m → (Fin d → ℝ) → ℝ), (∀ j, ContDiff ℝ ∞ (U j)) → ∀ x,
          pdl l (fun y => G (t, y, jetValue σ U y)) x = G' (t, x, jetValue σ' U x) := by
  induction l using List.reverseRecOn with
  | nil => exact fun {κ} _ σ N hN G hG => ⟨κ, inferInstance, σ, G, hN, hG, fun _ _ _ _ => rfl⟩
  | append_singleton l i ih =>
    intro κ _ σ N hN G hG
    obtain ⟨G₁, hG₁, e₁⟩ := exists_pd_comp_jetValue σ hG i
    obtain ⟨κ', hκ', σ', G', hN', hG', e'⟩ := ih
      (Sum.elim σ fun b => ((σ b).1, i :: (σ b).2)) (N + 1) (by
        rintro (b | b)
        · exact (hN b).trans (Nat.le_succ N)
        · simpa using hN b) G₁ hG₁
    refine ⟨κ', hκ', σ', G', fun b => by have := hN' b; simp; omega, hG', fun t U hU x => ?_⟩
    rw [pdl_append, pdl_cons, pdl_nil,
      show pd i (fun y => G (t, y, jetValue σ U y)) = _ from funext (e₁ t U hU)]
    exact e' t U hU x

/-- The second derivative along fields in partial derivatives. -/
theorem alongFields_eq_sum {X Y : (Fin d → ℝ) → Fin d → ℝ} (hY : ContDiff ℝ ∞ Y)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (x : Fin d → ℝ) :
    alongFields X Y f x = ∑ p, ∑ q, X x p *
      (pd p (fun y => Y y q) x * pd q f x + Y x q * pd p (pd q f) x) := by
  have hYq : ∀ q, ContDiff ℝ ∞ fun y => Y y q := fun q => contDiff_pi.1 hY q
  have e : alongField Y f = ∑ q, (fun y => Y y q) * pd q f := by
    funext y
    simp [alongField_eq_sum]
  simp only [alongFields, alongField_eq_sum X, e, Finset.sum_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pd_sum Finset.univ (f := fun q => (fun y => Y y q) * pd q f)
    (fun q _ => (hYq q).mul (contDiff_pd hf q)) p, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pd_mul (hYq q) (contDiff_pd hf q)]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

namespace QuasilinearSystem

variable {S : QuasilinearSystem d m L}

/-- The right hand side is a smooth function of the derivatives up to order two. -/
theorem exists_rhs_eq (hS : S.IsAdmissible) (i : Fin m) :
    ∃ (κ : Type) (_ : Fintype κ) (σ : κ → Fin m × List (Fin d))
      (G : ℝ × (Fin d → ℝ) × (κ → ℝ) → ℝ), (∀ b, (σ b).2.length ≤ 2) ∧ ContDiff ℝ ∞ G ∧
      ∀ t (U : Fin m → (Fin d → ℝ) → ℝ), (∀ j, ContDiff ℝ ∞ (U j)) → ∀ x,
        S.rhs t U i x = G (t, x, jetValue σ U x) := by
  let κ := Fin m ⊕ (Fin m × Fin d) ⊕ (Fin d × Fin d)
  let σ : κ → Fin m × List (Fin d) := Sum.elim (fun j => (j, []))
    (Sum.elim (fun q => (q.1, [q.2])) (fun q => (i, [q.1, q.2])))
  let uj : ℝ × (Fin d → ℝ) × (κ → ℝ) → Fin m → ℝ := fun z j => z.2.2 (Sum.inl j)
  let d₁ : ℝ × (Fin d → ℝ) × (κ → ℝ) → Fin m → Fin d → ℝ :=
    fun z j q => z.2.2 (Sum.inr (Sum.inl (j, q)))
  let d₂ : ℝ × (Fin d → ℝ) × (κ → ℝ) → Fin d → Fin d → ℝ :=
    fun z p q => z.2.2 (Sum.inr (Sum.inr (p, q)))
  refine ⟨κ, inferInstance, σ, fun z => (∑ a, ∑ b, S.A z.1 z.2.1 (uj z) a b *
      ∑ p, ∑ q, S.X a z.2.1 p * (pd p (fun y => S.X b y q) z.2.1 * d₁ z i q +
        S.X b z.2.1 q * d₂ z p q)) +
    S.f z.1 z.2.1 (uj z) (fun a j => ∑ q, S.X a z.2.1 q * d₁ z j q) i,
    by rintro (b | b | b) <;> simp [σ], ?_, fun t U hU x => ?_⟩
  · have huj : ContDiff ℝ ∞ uj := contDiff_pi.2 fun j => by fun_prop
    have hd₁ : ∀ j q, ContDiff ℝ ∞ fun z => d₁ z j q := fun j q => by fun_prop
    have hd₂ : ∀ p q, ContDiff ℝ ∞ fun z => d₂ z p q := fun p q => by fun_prop
    have hy : ContDiff ℝ ∞ fun z : ℝ × (Fin d → ℝ) × (κ → ℝ) => z.2.1 := by fun_prop
    have hX : ∀ a p, ContDiff ℝ ∞ fun z : ℝ × (Fin d → ℝ) × (κ → ℝ) => S.X a z.2.1 p :=
      fun a p => (contDiff_pi.1 (hS.contDiff_X a) p).comp hy
    have hdX : ∀ b p q, ContDiff ℝ ∞
        fun z : ℝ × (Fin d → ℝ) × (κ → ℝ) => pd p (fun y => S.X b y q) z.2.1 :=
      fun b p q => (contDiff_pd (contDiff_pi.1 (hS.contDiff_X b) q) p).comp hy
    refine ContDiff.add (ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.mul
      ((hS.contDiff_A a b).comp (contDiff_fst.prodMk (hy.prodMk huj)))
      (ContDiff.sum fun p _ => ContDiff.sum fun q _ => (hX a p).mul
        (((hdX b p q).mul (hd₁ i q)).add ((hX b q).mul (hd₂ p q))))) ?_
    have hq : ContDiff ℝ ∞ fun (z : ℝ × (Fin d → ℝ) × (κ → ℝ)) a j =>
        ∑ q, S.X a z.2.1 q * d₁ z j q :=
      contDiff_pi.2 fun a => contDiff_pi.2 fun j => ContDiff.sum fun q _ => (hX a q).mul (hd₁ j q)
    exact (hS.contDiff_f i).comp (contDiff_fst.prodMk (hy.prodMk (huj.prodMk hq)))
  · simp only [rhs, alongFields_eq_sum (hS.contDiff_X _) (hU i), alongField_eq_sum,
      Finset.sum_apply, Pi.mul_apply]
    rfl

/-- Every derivative of the right hand side is a smooth function of finitely many derivatives of
the unknown. -/
theorem exists_pdl_rhs_eq (hS : S.IsAdmissible) (i : Fin m) (l : List (Fin d)) :
    ∃ (κ : Type) (_ : Fintype κ) (σ : κ → Fin m × List (Fin d))
      (G : ℝ × (Fin d → ℝ) × (κ → ℝ) → ℝ), (∀ b, (σ b).2.length ≤ 2 + l.length) ∧
      ContDiff ℝ ∞ G ∧
      ∀ t (U : Fin m → (Fin d → ℝ) → ℝ), (∀ j, ContDiff ℝ ∞ (U j)) → ∀ x,
        pdl l (S.rhs t U i) x = G (t, x, jetValue σ U x) := by
  obtain ⟨κ, _, σ, G, hN, hG, e⟩ := exists_rhs_eq hS i
  obtain ⟨κ', hκ', σ', G', hN', hG', e'⟩ := exists_pdl_comp_jetValue l σ 2 hN G hG
  exact ⟨κ', hκ', σ', G', hN', hG', fun t U hU x => by
    rw [show S.rhs t U i = _ from funext (e t U hU)]; exact e' t U hU x⟩

end QuasilinearSystem

end Parabolic
