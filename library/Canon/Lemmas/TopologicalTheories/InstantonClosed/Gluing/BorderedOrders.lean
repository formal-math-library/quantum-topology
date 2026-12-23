/-
Bordered equations in an order stay uniquely solvable, with one bound, under small corrections of
their pairs in order zero.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BorderedDense
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderedStability
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Stability of bordered equations in an order

The functions of a bordered equation in an order need not make sense in order zero.  There they
are replaced by bounded functions which agree with them on the solutions of the border, and that
equation is solvable for all data if the ends have end operators.  Where the pairs in order zero
are identified by small corrections and solutions gain the order with one constant, the equation
with the first functions stays uniquely solvable with one bound.

## Main results

* `FarTopology.InstantonClosed.exists_auxiliarySolutionOperator`: the equation in order zero.
* `FarTopology.InstantonClosed.exists_orderSolutionOperators`: stability in the order.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {ι S H P Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [CompleteSpace P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [CompleteSpace Y] {i : S →ₗ[ℝ] H} {l : Filter ι}
  {A₀ A₀' : ℝ → S →ₗ[ℝ] H} {B₀ B₀' : ℝ →ᵇ (H →L[ℝ] H)} {J : H →L[ℝ] H}
  {Jp : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
  {Ψ₀ : P →L[ℝ] (ℝ →ᵇ H)} {Q₀ : (ℝ →ᵇ H) →L[ℝ] Y} {M : P →L[ℝ] Y}
  {S₀ : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P}

/-- **The equation in order zero.**  A bordered equation which is uniquely solvable in an order is
so in order zero with bounded functions which agree with its own on its solutions for the data of
the border alone. -/
theorem exists_auxiliarySolutionOperator (hJp : ∀ f t, Jp f t = J (f t)) (hJd : DenseRange J)
    (hJi : Function.Injective J)
    (hord : ∀ f v : ℝ →ᵇ H, IsWeakPath i A₀' B₀' f v ↔ IsWeakPath i A₀ B₀ (Jp f) (Jp v))
    (hgain : ∀ f v : ℝ →ᵇ H, IsWeakPath i A₀ B₀ (Jp f) v → ∃ v' : ℝ →ᵇ H, Jp v' = v)
    {Ap Am : S →ₗ[ℝ] H} {Bp Bm : H →L[ℝ] H} {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} {c : ℝ}
    (hp : IsEndOperator i Ap Bp Gp) (hm : IsEndOperator i Am Bm Gm)
    (hAp : ∀ t, c ≤ t → A₀ t = Ap) (hAm : ∀ t, t ≤ -c → A₀ t = Am)
    (hwin : ∀ t₀ ∈ Icc (-c) c, ∃ η > 0, ∃ (A' : ℝ → S →ₗ[ℝ] H) (B' : ℝ →ᵇ (H →L[ℝ] H))
      (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)), IsPathOperator i A' B' G ∧
        ∀ t, |t - t₀| < η → A₀ t = A' t)
    (hBp : ∀ η > 0, ∃ a, ∀ t, a ≤ t → ‖B₀ t - Bp‖ ≤ η)
    (hBm : ∀ η > 0, ∃ a, ∀ t, t ≤ -a → ‖B₀ t - Bm‖ ≤ η)
    (hA : ∀ φ, Continuous fun t => A₀ t φ)
    (h₀ : IsSolutionOperator i A₀' B₀' Ψ₀ Q₀ M S₀) :
    ∃ (Qa : (ℝ →ᵇ H) →L[ℝ] Y) (Ma : P →L[ℝ] Y) (R : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P),
      IsSolutionOperator i A₀ B₀ (Jp ∘L Ψ₀) Qa Ma R ∧
        ∀ z, Qa (Jp (S₀ (0, z)).1) + Ma (S₀ (0, z)).2 = z := by
  have hJpi : ∀ u v : ℝ →ᵇ H, Jp u = Jp v → u = v := fun u v h =>
    BoundedContinuousFunction.ext fun t => hJi (by rw [← hJp, ← hJp, h])
  set Kj : (ℝ →ᵇ H) × P →L[ℝ] (ℝ →ᵇ H) × P := Jp.prodMap (ContinuousLinearMap.id ℝ P)
  set K : Y →L[ℝ] (ℝ →ᵇ H) × P := Kj ∘L S₀ ∘L ContinuousLinearMap.inr ℝ (ℝ →ᵇ H) Y
  have hKi : Function.Injective K.toLinearMap := (injective_iff_map_eq_zero _).2 fun z hz => by
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (show (Jp (S₀ (0, z)).1, (S₀ (0, z)).2) = 0 from hz)
    have h := (h₀.apply (0, z)).2
    rw [hJpi _ 0 (h1.trans (map_zero Jp).symm), h2] at h
    simpa using h.symm
  obtain ⟨pr, hpr⟩ := Submodule.ClosedComplemented.of_finiteDimensional
    (LinearMap.range K.toLinearMap)
  set Λ : (ℝ →ᵇ H) × P →L[ℝ] Y :=
    (LinearEquiv.ofInjective K.toLinearMap hKi).symm.toLinearMap.toContinuousLinearMap ∘L pr
  have hΛ : ∀ z, Λ (K z) = z := fun z => by
    show (LinearEquiv.ofInjective K.toLinearMap hKi).symm (pr (K z)) = z
    rw [show pr (K z) = ⟨K z, LinearMap.mem_range_self K.toLinearMap z⟩ from hpr ⟨K z, _⟩]
    exact (LinearEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
  have hnorm : ∀ z, Λ.comp (ContinuousLinearMap.inl ℝ _ _) (Jp (S₀ (0, z)).1) +
      Λ.comp (ContinuousLinearMap.inr ℝ _ _) (S₀ (0, z)).2 = z := fun z => by
    refine Eq.trans ?_ (hΛ z)
    simp [K, Kj, ← map_add, Prod.map]
  refine ⟨Λ.comp (ContinuousLinearMap.inl ℝ _ _), Λ.comp (ContinuousLinearMap.inr ℝ _ _), ?_⟩
  suffices h : ∀ w : (ℝ →ᵇ H) × Y, ∃! x : (ℝ →ᵇ H) × P,
      IsWeakPath i A₀ B₀ ⇑(w.1 - (Jp ∘L Ψ₀) x.2) x.1 ∧
        Λ.comp (ContinuousLinearMap.inl ℝ _ _) x.1 +
          Λ.comp (ContinuousLinearMap.inr ℝ _ _) x.2 = w.2 by
    obtain ⟨R, hR⟩ := exists_isSolutionOperator hA h
    exact ⟨R, hR, hnorm⟩
  intro w
  refine existsUnique_of_exists_of_unique (exists_solution_of_dense_path hp hm hAp hAm hwin hBp hBm
    hA hJd ?_ w) fun x y hx hy => ?_
  · rintro φ _ f y ⟨c', rfl⟩ hφ hsupp hf
    obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hφ.continuous
    obtain ⟨f', hf'⟩ : ∃ f' : ℝ →ᵇ H, ∀ t, f' t = φ t • c' :=
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => φ t • c')
        (hφ.continuous.smul continuous_const) (C * ‖c'‖) (fun t => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg c')), fun t => rfl⟩
    have hJf : Jp f' = f := BoundedContinuousFunction.ext fun t => by
      rw [hJp, hf', hf, map_smul]
    set z := y - Λ (Kj (S₀ (f', 0)))
    obtain ⟨hw, -⟩ := h₀.apply (f', z)
    refine ⟨(Jp (S₀ (f', z)).1, (S₀ (f', z)).2), ?_, ?_⟩
    · have h := (hord _ _).1 hw
      rwa [map_sub, hJf] at h
    · have hsplit : S₀ (f', z) = S₀ (f', 0) + S₀ (0, z) := by rw [← map_add]; simp
      refine Eq.trans ?_ (show Λ (Kj (S₀ (f', 0))) + Λ (K z) = y by rw [hΛ]; simp [z])
      rw [← map_add Λ (Kj _), show K z = Kj (S₀ (0, z)) from rfl, ← map_add Kj, ← hsplit]
      simp [Kj, ← map_add, Prod.map]
  · have hdw : IsWeakPath i A₀ B₀ (Jp (-Ψ₀ (x.2 - y.2))) ⇑(x.1 - y.1) := by
      convert hx.1.sub hy.1 using 1 <;> funext t
      · simp [map_sub]
      · simp
    obtain ⟨v', hv'⟩ := hgain _ _ hdw
    have hd := (hord (-Ψ₀ (x.2 - y.2)) v').2 (by rwa [hv'])
    have hxy : (v', x.2 - y.2) = S₀ (0, Q₀ v' + M (x.2 - y.2)) :=
      (h₀ _ _).1 ⟨by simpa using hd, rfl⟩
    have h := hnorm (Q₀ v' + M (x.2 - y.2))
    rw [← hxy, hv'] at h
    simp only [map_sub] at h
    rw [sub_add_sub_comm, hx.2, hy.2, sub_self] at h
    simp only [← map_sub] at h
    rw [← h, Prod.mk_zero_zero, map_zero, Prod.mk_eq_zero] at hxy
    exact Prod.ext (sub_eq_zero.1 (by rw [← hv', hxy.1, map_zero])) (sub_eq_zero.1 hxy.2)

/-- **Stability in an order.**  Let the pairs in order zero be identified by small corrections,
solutions gain the order with one constant, and the term, the vectors and the functions tend to
those of a uniquely solvable bordered equation, whose solutions for the data of the border alone
stay solutions up to small data.  Then the bordered equations are uniquely solvable in the order,
with one bound. -/
theorem exists_orderSolutionOperators {A A' : ι → ℝ → S →ₗ[ℝ] H}
    {B B' : ι → ℝ →ᵇ (H →L[ℝ] H)} {Ψ : ι → P →L[ℝ] (ℝ →ᵇ H)} {Q : ι → (ℝ →ᵇ H) →L[ℝ] Y}
    {Qa : (ℝ →ᵇ H) →L[ℝ] Y} {Ma : P →L[ℝ] Y} {Ra : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P}
    (hJi : Function.Injective Jp) (h₀ : IsSolutionOperator i A₀' B₀' Ψ₀ Q₀ M S₀)
    (ha : IsSolutionOperator i A₀ B₀ (Jp ∘L Ψ₀) Qa Ma Ra)
    (hnorm : ∀ z, Qa (Jp (S₀ (0, z)).1) + Ma (S₀ (0, z)).2 = z)
    (hB : Tendsto B l (𝓝 B₀)) (hΨ : Tendsto Ψ l (𝓝 Ψ₀)) (hQ : Tendsto Q l (𝓝 Q₀))
    (hcorr : ∀ δ > 0, ∀ᶠ x in l, ∃ N : ((ℝ →ᵇ H) × (ℝ →ᵇ H)) →L[ℝ] ((ℝ →ᵇ H) × (ℝ →ᵇ H)),
      ‖N‖ < δ ∧ (∀ p ∈ weakGraph i A₀ B₀, p + N p ∈ weakGraph i (A x) B₀) ∧
        ∀ p ∈ weakGraph i (A x) B₀, p - N p ∈ weakGraph i A₀ B₀)
    (hA' : ∀ᶠ x in l, ∀ φ, Continuous fun t => A' x t φ)
    (hord : ∀ᶠ x in l, ∀ f v : ℝ →ᵇ H,
      IsWeakPath i (A' x) (B' x) f v ↔ IsWeakPath i (A x) (B x) (Jp f) (Jp v))
    {C : ℝ} (hC : 0 ≤ C) (hgain : ∀ᶠ x in l, ∀ f v : ℝ →ᵇ H,
      IsWeakPath i (A x) (B x) (Jp f) v → ∃ v', Jp v' = v ∧ ‖v'‖ ≤ C * (‖f‖ + ‖v‖))
    (hmove : ∀ z, ∃ g : ι → ℝ →ᵇ H, Tendsto g l (𝓝 (-Ψ₀ (S₀ (0, z)).2)) ∧
      ∀ᶠ x in l, IsWeakPath i (A' x) (B' x) (g x) (S₀ (0, z)).1) :
    ∃ c, 0 ≤ c ∧ ∀ᶠ x in l, ∃ R, ‖R‖ ≤ c ∧
      IsSolutionOperator i (A' x) (B' x) (Ψ x) (Q x) M R := by
  have hΨJ : Tendsto (fun x => Jp ∘L Ψ x) l (𝓝 (Jp ∘L Ψ₀)) :=
    ((ContinuousLinearMap.compL ℝ P (ℝ →ᵇ H) (ℝ →ᵇ H) Jp).continuous.tendsto Ψ₀).comp hΨ
  obtain ⟨c, hc, hlow⟩ := ha.eventually_of_correction hB hΨJ hcorr
  have hΨn : ∀ δ > 0, ∀ᶠ x in l, ‖Ψ x - Ψ₀‖ ≤ δ := fun δ hδ =>
    ((tendsto_iff_norm_sub_tendsto_zero (E := P →L[ℝ] ℝ →ᵇ H)).1 hΨ).eventually
      (eventually_le_nhds hδ)
  have hQn : ∀ δ > 0, ∀ᶠ x in l, ‖Q x - Q₀‖ ≤ δ := fun δ hδ =>
    ((tendsto_iff_norm_sub_tendsto_zero (E := (ℝ →ᵇ H) →L[ℝ] Y)).1 hQ).eventually
      (eventually_le_nhds hδ)
  set k := C * (1 + (‖Ψ₀‖ + 1) * (c * (‖Jp‖ + 1)) + c * (‖Jp‖ + 1)) + c * (‖Jp‖ + 1)
  have hk : 0 ≤ k := by positivity
  -- the equations with the bounded functions in the order
  have haux : ∀ᶠ x in l, ∃ T, ‖T‖ ≤ k ∧
      IsSolutionOperator i (A' x) (B' x) (Ψ x) (Qa ∘L Jp) Ma T := by
    filter_upwards [hlow, hgain, hord, hA', hΨn 1 one_pos] with x ⟨R, hR, hsol⟩ hgx hox hcx hΨx
    have hJw : ∀ w : (ℝ →ᵇ H) × Y, ‖(Jp w.1, w.2)‖ ≤ (‖Jp‖ + 1) * ‖w‖ := fun w =>
      max_le ((Jp.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
          (norm_fst_le w) (norm_nonneg _) (by positivity)))
        ((norm_snd_le w).trans (le_mul_of_one_le_left (norm_nonneg w)
          (le_add_of_nonneg_left (norm_nonneg Jp))))
    have hex : ∀ w : (ℝ →ᵇ H) × Y, ∃ y : (ℝ →ᵇ H) × P, ‖y‖ ≤ k * ‖w‖ ∧
        IsWeakPath i (A' x) (B' x) ⇑(w.1 - Ψ x y.2) y.1 ∧ (Qa ∘L Jp) y.1 + Ma y.2 = w.2 := by
      intro w
      obtain ⟨hv, hy⟩ := hsol.apply (Jp w.1, w.2)
      set r := R (Jp w.1, w.2)
      have hr : ‖r‖ ≤ c * (‖Jp‖ + 1) * ‖w‖ := by
        rw [mul_assoc]
        exact (R.le_opNorm _).trans (mul_le_mul hR (hJw w) (norm_nonneg _) hc)
      have hv' : IsWeakPath i (A x) (B x) (Jp (w.1 - Ψ x r.2)) r.1 := by
        rw [map_sub]
        exact hv
      obtain ⟨v', hJv, hb⟩ := hgx _ _ hv'
      refine ⟨(v', r.2), max_le ?_ (((norm_snd_le r).trans hr).trans ?_),
        (hox _ _).2 (by rw [hJv]; exact hv'), by simpa [hJv] using hy⟩
      · have hΨle : ‖Ψ x‖ ≤ ‖Ψ₀‖ + 1 := by linarith [norm_le_norm_add_norm_sub' (Ψ x) Ψ₀]
        refine hb.trans ((mul_le_mul_of_nonneg_left (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (norm_fst_le w) (((Ψ x).le_opNorm _).trans (mul_le_mul hΨle
            ((norm_snd_le r).trans hr) (norm_nonneg _) (by positivity)))))
          ((norm_fst_le r).trans hr)) hC).trans ?_)
        simp only [k]
        linarith [mul_nonneg (mul_nonneg hc (show 0 ≤ ‖Jp‖ + 1 by positivity)) (norm_nonneg w)]
      · simp only [k]
        linarith [mul_nonneg (mul_nonneg hC (show 0 ≤ 1 + (‖Ψ₀‖ + 1) * (c * (‖Jp‖ + 1)) +
          c * (‖Jp‖ + 1) by positivity)) (norm_nonneg w)]
    have huniq : ∀ (w : (ℝ →ᵇ H) × Y) (y : (ℝ →ᵇ H) × P),
        IsWeakPath i (A' x) (B' x) ⇑(w.1 - Ψ x y.2) y.1 → (Qa ∘L Jp) y.1 + Ma y.2 = w.2 →
        (Jp y.1, y.2) = R (Jp w.1, w.2) := fun w y h1 h2 => (hsol _ _).1 ⟨by
      have h := (hox _ _).1 h1
      rw [map_sub] at h
      exact h, h2⟩
    obtain ⟨T, hT⟩ := exists_isSolutionOperator hcx fun w => existsUnique_of_exists_of_unique
      ((hex w).imp fun y hy => hy.2) fun y y' hy hy' => by
        have h := (huniq w y hy.1 hy.2).trans (huniq w y' hy'.1 hy'.2).symm
        exact Prod.ext (hJi (Prod.mk.inj h).1) (Prod.mk.inj h).2
    refine ⟨T, ContinuousLinearMap.opNorm_le_bound _ hk fun w => ?_, hT⟩
    obtain ⟨y, hy, hy'⟩ := hex w
    rwa [← (hT w y).1 hy']
  -- the functions on the solutions of the border tend to the coordinates
  set q := ‖Q₀‖ + 1 + ‖M‖
  set b := Module.finBasis ℝ Y
  obtain ⟨C₁, hC₁, hop⟩ := b.exists_opNorm_le (F := Y)
  have hclose : ∀ᶠ x in l, ∀ T, ‖T‖ ≤ k →
      IsSolutionOperator i (A' x) (B' x) (Ψ x) (Qa ∘L Jp) Ma T →
      ∀ j, ‖Q x (T (0, b j)).1 + M (T (0, b j)).2 - b j‖ ≤ 1 / (2 * C₁) := by
    suffices h : ∀ j, ∀ᶠ x in l, ∀ T, ‖T‖ ≤ k →
        IsSolutionOperator i (A' x) (B' x) (Ψ x) (Qa ∘L Jp) Ma T →
        ‖Q x (T (0, b j)).1 + M (T (0, b j)).2 - b j‖ ≤ 1 / (2 * C₁) from
      (eventually_all.2 h).mono fun x hx T hT hs j => hx j T hT hs
    intro j
    obtain ⟨g, hg, hgw⟩ := hmove (b j)
    set x₀ := S₀ (0, b j)
    obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = 1 / (2 * C₁) / ((q + ‖x₀‖) * (k + 1) + 1) := ⟨_, rfl⟩
    have hζ : 0 < ζ := by rw [hζdef]; positivity
    have hζq : ζ * ((q + ‖x₀‖) * (k + 1) + 1) = 1 / (2 * C₁) := by
      rw [hζdef, div_mul_cancel₀]
      positivity
    have hdata : Tendsto (fun x => g x + Ψ x x₀.2) l (𝓝 0) := by
      have h := hg.add
        (((ContinuousLinearMap.apply ℝ (ℝ →ᵇ H) x₀.2).continuous.tendsto Ψ₀).comp hΨ)
      rw [show -Ψ₀ x₀.2 + ContinuousLinearMap.apply ℝ (ℝ →ᵇ H) x₀.2 Ψ₀ = 0 by simp] at h
      exact h
    filter_upwards [hgw, hQn 1 one_pos, hQn ζ hζ,
      (tendsto_zero_iff_norm_tendsto_zero.1 hdata).eventually
      (eventually_le_nhds hζ)] with x hx hQ1 hQζ hd T hT hs
    have hsolx : x₀ = T (g x + Ψ x x₀.2, b j) :=
      (hs _ _).1 ⟨by simpa using hx, hnorm (b j)⟩
    have hdiff : ‖x₀ - T (0, b j)‖ ≤ k * ζ := by
      rw [hsolx, ← map_sub, Prod.mk_sub_mk, sub_zero, sub_self]
      exact (T.le_opNorm _).trans (mul_le_mul hT (max_le hd (by simpa using hζ.le))
        (norm_nonneg _) hk)
    have hval := (h₀.apply (0, b j)).2
    have he : Q x (T (0, b j)).1 + M (T (0, b j)).2 - b j =
        (Q x - Q₀) x₀.1 - (Q x (x₀ - T (0, b j)).1 + M (x₀ - T (0, b j)).2) := by
      generalize T (0, b j) = y
      rw [← show Q₀ x₀.1 + M x₀.2 = b j from hval]
      simp [map_sub]
      abel
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add (((Q x - Q₀).le_opNorm _).trans
      (mul_le_mul hQζ (norm_fst_le x₀) (norm_nonneg _) hζ.le)) ((norm_add_le _ _).trans
        (add_le_add (((Q x).le_opNorm _).trans (mul_le_mul
          (show ‖Q x‖ ≤ ‖Q₀‖ + 1 by linarith [norm_le_norm_add_norm_sub' (Q x) Q₀])
          ((norm_fst_le _).trans hdiff) (norm_nonneg _) (by positivity)))
          ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hdiff)
            (norm_nonneg M)))))).trans ?_)
    rw [← hζq]
    simp only [q]
    linarith [mul_nonneg hζ.le (norm_nonneg x₀), mul_nonneg hζ.le hk,
      mul_nonneg (mul_nonneg hζ.le hk) (norm_nonneg x₀), mul_nonneg hζ.le (norm_nonneg Q₀),
      mul_nonneg hζ.le (norm_nonneg M)]
  refine ⟨k * (1 + 2 * (1 + q * k)), by positivity, ?_⟩
  filter_upwards [haux, hclose, hQn 1 one_pos] with x ⟨T, hT, hs⟩ hxc hQ1
  set Qc : (ℝ →ᵇ H) × P →L[ℝ] Y := (Q x).coprod M
  have hQc : ∀ z, ‖Qc z‖ ≤ q * ‖z‖ := fun z => by
    refine (norm_add_le _ _).trans ((add_le_add (((Q x).le_opNorm _).trans (mul_le_mul
      (show ‖Q x‖ ≤ ‖Q₀‖ + 1 by linarith [norm_le_norm_add_norm_sub' (Q x) Q₀]) (norm_fst_le z)
      (norm_nonneg _) (by positivity))) ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (norm_snd_le z) (norm_nonneg M)))).trans_eq ?_)
    simp only [q]
    ring
  set G : Y →L[ℝ] Y := Qc ∘L T ∘L ContinuousLinearMap.inr ℝ (ℝ →ᵇ H) Y
  have hG : ‖1 - G‖ ≤ 1 / 2 := by
    refine (hop (M := 1 / (2 * C₁)) (by positivity) fun j => ?_).trans_eq (by field_simp)
    rw [sub_apply, one_apply_eq_self, norm_sub_rev]
    exact hxc T hT hs j
  set U := Units.oneSub (1 - G) (hG.trans_lt one_half_lt_one)
  have hU : (U : Y →L[ℝ] Y) = G := by simp [U]
  have hGU : ∀ y, G ((↑U⁻¹ : Y →L[ℝ] Y) y) = y := fun y => by
    rw [← hU, ← mul_apply_eq_comp, U.mul_inv, one_apply_eq_self]
  have hinv : ∀ y, ‖(↑U⁻¹ : Y →L[ℝ] Y) y‖ ≤ 2 * ‖y‖ := fun y => by
    set z := (↑U⁻¹ : Y →L[ℝ] Y) y
    have h : ‖z - G z‖ ≤ 1 / 2 * ‖z‖ := by
      have := (1 - G).le_of_opNorm_le hG z
      rwa [sub_apply, one_apply_eq_self] at this
    rw [show G z = y from hGU y] at h
    linarith [norm_le_norm_add_norm_sub' z y, norm_sub_rev z y]
  set Z : (ℝ →ᵇ H) × Y →L[ℝ] Y := (↑U⁻¹ : Y →L[ℝ] Y) ∘L (ContinuousLinearMap.snd ℝ _ _ -
    Qc ∘L T ∘L (ContinuousLinearMap.fst ℝ _ _).prod 0)
  refine ⟨T ∘L (ContinuousLinearMap.fst ℝ _ _).prod Z,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_, fun w y => ?_⟩
  · have hZ : ‖Z w‖ ≤ 2 * (1 + q * k) * ‖w‖ := by
      refine (hinv _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ((add_le_add (norm_snd_le w)
        ((hQc _).trans (mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans (mul_le_mul hT
          (show ‖(w.1, (0 : Y))‖ ≤ ‖w‖ from max_le (norm_fst_le w) (norm_zero.trans_le
            (norm_nonneg w))) (norm_nonneg _) hk)) (by positivity)))).trans_eq ?_))
        two_pos.le
      ring
    refine (T.le_opNorm _).trans ((mul_le_mul hT
      (show ‖(w.1, Z w)‖ ≤ (1 + 2 * (1 + q * k)) * ‖w‖ from max_le ?_ (hZ.trans ?_))
      (norm_nonneg _) hk).trans_eq (by ring))
    · exact (norm_fst_le w).trans (le_mul_of_one_le_left (norm_nonneg w)
        (le_add_of_nonneg_right (by positivity)))
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg w)
  · have hsplit : ∀ f z, Qc (T (f, z)) = Qc (T (f, 0)) + G z := fun f z => by
      rw [show G z = Qc (T (0, z)) from rfl, ← map_add, ← map_add, Prod.mk_add_mk, add_zero,
        zero_add]
    rw [ContinuousLinearMap.comp_apply]
    show _ ↔ y = T (w.1, Z w)
    refine ⟨fun ⟨hy1, hy2⟩ => ?_, fun hy => ?_⟩
    · have hy : y = T (w.1, (Qa ∘L Jp) y.1 + Ma y.2) := (hs _ _).1 ⟨hy1, rfl⟩
      refine hy.trans (congrArg T (Prod.ext rfl ?_))
      set z := (Qa ∘L Jp) y.1 + Ma y.2
      have h : Qc (T (w.1, 0)) + G z = w.2 := by
        rw [← hsplit, ← hy]
        exact hy2
      show z = (↑U⁻¹ : Y →L[ℝ] Y) (w.2 - Qc (T (w.1, 0)))
      rw [← h, add_sub_cancel_left, ← hU, ← mul_apply_eq_comp, U.inv_mul, one_apply_eq_self]
    · refine ⟨?_, ?_⟩
      · rw [hy]
        exact (hs.apply (w.1, Z w)).1
      · show Qc y = w.2
        rw [hy, hsplit, show G (Z w) = w.2 - Qc (T (w.1, 0)) from hGU _, add_sub_cancel]

end FarTopology.InstantonClosed

end
