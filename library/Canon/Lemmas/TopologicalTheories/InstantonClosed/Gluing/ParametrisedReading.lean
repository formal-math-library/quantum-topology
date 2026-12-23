/-
Readings of the one-dimensional moduli space of a contraction, and the parameter along its curves.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionModuli
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndsSeparate
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterOrientation

/-!
# Readings along curves of parametrised solutions

At a point of the moduli space of a contraction the vectors of the kernel of sign one are a ray.
A combination of the parameter and the product with a form orthogonal to the orbit that is
positive on this ray reads the point.  Along curves whose tangents have sign one these readings
increase, and where the contraction does not move the parameter moves along the curves with the
sign of the increasing parameter, as the line of the kernel is that of the parameter there.

* `FarTopology.InstantonClosed.IsPositiveParameterTangent`: the vectors of sign one at a point.
* `FarTopology.InstantonClosed.exists_parameterReading`: the readings.
* `FarTopology.InstantonClosed.exists_parameter_deriv`: the parameter along the curves.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Where frames and gradients stand still the vector of the parameter vanishes. -/
theorem parameterColumn_eq_zero_of_eventually {F : ℝ → ℝ → OrientedFrame o}
    {G : ℝ → ℝ → Form M → Form M} {r : ℝ} (h : ∀ᶠ s in 𝓝 r, F s = F r ∧ G s = G r)
    (A : ℝ → Form M) : parameterColumn e F G r A = 0 := by
  funext t
  simp only [parameterColumn, deriv_pathField_eq_zero_of_eventually h]
  exact neg_zero

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → ℝ → OrientedFrame o} {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}

variable (H K T c F d a z) in
/-- The pair `(τ, k)` is in the kernel at the solution `p` with its parameter, with sign one along
it for the framings of the ends. -/
def IsPositiveParameterTangent (p : ℝ × C(ℝ × M, Fin 3 → ℍ[ℝ])) (τ : ℝ) (k : PairPath M) : Prop :=
  k ∈ sections e ∧
    parametrisedLinearization e F (contractionGradient H K T c) p.1 (pathForm p.2) τ k = 0 ∧
    ∃ g ∈ gaugeGroup M,
      IsPathSolution e (F p.1) (contractionGradient H K T c p.1) (d.rep a)
          (gaugeTransform e g (d.rep z)) (pathForm p.2) ∧
        IsParameterSign e
          (fun t => pathOperatorAt e (F p.1) (contractionGradient H K T c p.1) t (pathForm p.2 t))
          (parameterColumn e F (contractionGradient H K T c) p.1 (pathForm p.2))
          (d.framing a) ((d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹)) τ k 1

/-- A vector of sign one lies in the kernel of the bordered map. -/
theorem IsPositiveParameterTangent.pathOperator_add {p : ℝ × C(ℝ × M, Fin 3 → ℍ[ℝ])} {τ : ℝ}
    {k : PairPath M} (h : IsPositiveParameterTangent H K T c F d a z p τ k) :
    k ∈ orientationSubmodule e ∧
      pathOperator
          (fun t => pathOperatorAt e (F p.1) (contractionGradient H K T c p.1) t (pathForm p.2 t))
          (fun _ => 0) k +
        τ • parameterColumn e F (contractionGradient H K T c) p.1 (pathForm p.2) = 0 := by
  refine ⟨sectionsSubmodule_le_orientationSubmodule ?_, ?_⟩
  · rw [← SetLike.mem_coe, coe_sectionsSubmodule]
    exact h.1
  · rw [pathOperator_pathOperatorAt_zero]
    refine Eq.trans (funext fun t => ?_) h.2.1
    simp [parametrisedLinearization, parameterColumn, sub_eq_add_neg]

variable (H K T c F d a z) in
/-- The paths of operators at the solutions from `a` to `z` are switchable between the framings of
the ends. -/
abbrev HasSwitchableSolutions : Prop :=
  ∀ (r : ℝ) (B : ℝ → Form M), ∀ g ∈ gaugeGroup M,
    IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e g (d.rep z)) B →
      IsSwitchable e (fun t => pathOperatorAt e (F r) (contractionGradient H K T c r) t (B t))
        (d.framing a) ((d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹))

/-- Two transported framings of the late end of one solution are equal. -/
theorem transport_eq_of_isPathSolution {r : ℝ} {B : ℝ → Form M} {g h : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M)
    (hs : IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
      (gaugeTransform e g (d.rep z)) B)
    (hs' : IsPathSolution e (F r) (contractionGradient H K T c r) (d.rep a)
      (gaugeTransform e h (d.rep z)) B) :
    (d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹) =
      (d.framing z).transport (gaugeConj h) (gaugeConj h⁻¹) :=
  transport_gaugeConj_eq (isIrreducible_rep d z) hg hh
    (eq_of_isExpSmall_sub (c := 0) hs.2.2.2.2 (by simpa using hs'.2.2.2.2)) _

/-- **The vectors of sign one at a point of the moduli space are one ray.** -/
theorem IsPositiveParameterTangent.exists_pos_eq_smul [CompactSpace M]
    (hsw : HasSwitchableSolutions H K T c F d a z)
    {x : parametrisedModuli H K T c F d a z} {τ τ' : ℝ} {k k' : PairPath M}
    (h : IsPositiveParameterTangent H K T c F d a z x.1 τ k)
    (h' : IsPositiveParameterTangent H K T c F d a z x.1 τ' k') :
    ∃ s : ℝ, 0 < s ∧ τ' = s * τ ∧ k' = s • k := by
  obtain ⟨hk, hker⟩ := h.pathOperator_add
  obtain ⟨hks, hz, g, hg, hsol, hs⟩ := h
  obtain ⟨hks', hz', g', hg', hsol', hs'⟩ := h'
  rw [← transport_eq_of_isPathSolution hg hg' hsol hsol'] at hs'
  refine hs.exists_pos_eq_smul hs' (hsw _ _ g hg hsol) hk hker ?_
  obtain ⟨-, B, -, -, -, ⟨τ₀, v, hv, -, -, hline⟩, hB⟩ := x.2
  have hBx : pathForm x.1.2 = B := funext fun t => funext fun i => funext fun y => hB t y i
  rw [hBx] at hz hz' hs
  obtain ⟨s, hs₀, hs₁⟩ := hline τ k hks hz
  obtain ⟨s', hs₀', hs₁'⟩ := hline τ' k' hks' hz'
  have hne : s ≠ 0 := fun h0 => by
    obtain ⟨Q, m, hfr, hpos, -⟩ := hs
    rw [hs₀, hs₁, h0, zero_smul, zero_mul, mul_zero, add_zero] at hpos
    exact absurd (congrFun (hfr.2.Q_zero (Submodule.zero_mem _)) (1 : Fin 2)) hpos.ne'
  refine ⟨s' / s, ?_, ?_⟩
  · rw [hs₀, hs₀']
    field_simp
  · rw [hs₁, hs₁', smul_smul, div_mul_cancel₀ _ hne]

/-- **The readings of the moduli space of a contraction**, from curves whose tangents have sign
one and, at each point, a combination of the parameter and a product with a form orthogonal to the
orbit that is positive on the vectors of sign one. -/
theorem exists_parameterReading
    (G : parametrisedModuli H K T c F d a z → ℝ → parametrisedModuli H K T c F d a z)
    (hform : ∀ x : parametrisedModuli H K T c F d a z, ∃ (b t : ℝ) (h : Form M), IsConnection h ∧
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (fun i y => covDeriv (F x.1.1 t) (pathForm x.1.2 t) ψ i y) h = 0) ∧
      ∀ τ k, IsPositiveParameterTangent H K T c F d a z x.1 τ k → 0 < b * τ + l2Inner e (k t).2 h)
    (hcurve : ∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∃ τ k,
      IsPositiveParameterTangent H K T c F d a z (G x r).1 τ k ∧
      HasDerivAt (fun s => (G x s).1.1) τ r ∧
      ∀ (t : ℝ) (h : Form M), IsConnection h → (∀ ψ : M → ℍ[ℝ],
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner e (fun i y =>
          covDeriv (F (G x r).1.1 t) (pathForm (G x r).1.2 t) ψ i y) h = 0) →
      HasDerivAt (fun s => l2Inner e (pathForm (G x s).1.2 t) h) (l2Inner e (k t).2 h) r) :
    ∃ g : parametrisedModuli H K T c F d a z → parametrisedModuli H K T c F d a z → ℝ,
      (∀ x, g x x = 0) ∧
      ∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∃ q > 0, HasDerivAt (fun u => g (G x r) (G x u)) q r := by
  choose b t h hh horth hpos using hform
  refine ⟨fun x y => b x * (y.1.1 - x.1.1) +
      (l2Inner e (pathForm y.1.2 (t x)) (h x) - l2Inner e (pathForm x.1.2 (t x)) (h x)),
    fun x => by simp, fun x => (hcurve x).mono fun r ⟨τ, k, hk, hτ, hkd⟩ => ?_⟩
  exact ⟨_, hpos (G x r) τ k hk, ((hτ.sub_const _).const_mul _).add
    ((hkd (t (G x r)) _ (hh _) (horth _)).sub_const _)⟩

/-- **Where the contraction does not move, the parameter moves along the curves with the sign of
the increasing parameter.** -/
theorem exists_parameter_deriv [CompactSpace M]
    (hsw : HasSwitchableSolutions H K T c F d a z)
    {G : ℝ → parametrisedModuli H K T c F d a z} {x : parametrisedModuli H K T c F d a z}
    (h0 : G 0 = x) {τ : ℝ} {k : PairPath M}
    (hk : IsPositiveParameterTangent H K T c F d a z x.1 τ k)
    (hτ : HasDerivAt (fun s => (G s).1.1) τ 0)
    (hflat : ∀ᶠ s in 𝓝 x.1.1, F s = F x.1.1 ∧
      contractionGradient H K T c s = contractionGradient H K T c x.1.1)
    {h : M → ℍ[ℝ]} (hh : h ∈ gaugeGroup M) {B : ℝ → Form M}
    (hsol : IsPathSolution e (F x.1.1) (contractionGradient H K T c x.1.1) (d.rep a)
      (gaugeTransform e h (d.rep z)) B)
    (hB : ∀ t y i, x.1.2 (t, y) i = B t i y) {σ : ℤ}
    (hσ : IsParameterSign e
      (fun t => pathOperatorAt e (F x.1.1) (contractionGradient H K T c x.1.1) t (B t))
      (parameterColumn e F (contractionGradient H K T c) x.1.1 B)
      (d.framing a) ((d.framing z).transport (gaugeConj h) (gaugeConj h⁻¹)) 1 0 σ) :
    ∃ q, HasDerivAt (fun u => (G u).1.1) q 0 ∧ (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0) := by
  subst h0
  have hBx : pathForm (G 0).1.2 = B := funext fun t => funext fun i => funext fun y => hB t y i
  obtain ⟨hk', hker⟩ := hk.pathOperator_add
  obtain ⟨hks, hkl, g, hg, hsol', hs⟩ := hk
  rw [hBx] at hsol' hs hker hkl
  rw [transport_eq_of_isPathSolution hg hh hsol' hsol] at hs
  have hcol := (parameterColumn_eq_zero_of_eventually hflat B :
    parameterColumn e F (contractionGradient H K T c) (G 0).1.1 B = 0)
  have hsw' := hsw _ _ h hh hsol
  obtain ⟨-, B', -, -, -, ⟨τ₀, v, hv, -, -, hline⟩, hB'⟩ := (G 0).2
  obtain rfl : B' = B :=
    funext fun t => funext fun i => funext fun y => (hB' t y i).symm.trans (hB t y i)
  have h10 : parametrisedLinearization e F (contractionGradient H K T c) (G 0).1.1 B' 1 0 = 0 :=
    (parametrisedLinearization_of_eventually hflat B' 1 0).trans (pathLinearization_zero _ _ _)
  obtain ⟨s, hs1, hs0⟩ := hline 1 0 (by rw [← coe_sectionsSubmodule]; exact zero_mem _) h10
  obtain ⟨s', hτ', hk₀⟩ := hline τ k hks hkl
  have hv0 : v = 0 := (smul_eq_zero.1 hs0.symm).resolve_left
    (left_ne_zero_of_mul (hs1 ▸ one_ne_zero))
  rw [hv0, smul_zero] at hk₀
  subst hk₀
  have hne : τ ≠ 0 := fun h0 => by
    obtain ⟨Q, m, hfr, hpos, -⟩ := hs
    rw [h0, mul_zero, add_zero] at hpos
    exact absurd (congrFun (hfr.2.Q_zero (Submodule.zero_mem _)) (1 : Fin 2)) hpos.ne'
  have key := hs.eq_sign_mul (r := τ⁻¹)
    (by rw [inv_mul_cancel₀ hne, smul_zero]; exact hσ) hsw' hk' hker
  refine ⟨τ, hτ, ?_⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact Or.inr ⟨by rw [key, sign_neg (inv_lt_zero.2 hneg)]; rfl, hneg⟩
  · exact Or.inl ⟨by rw [key, sign_pos (inv_pos.2 hpos)]; rfl, hpos⟩

end FarTopology.InstantonClosed

end
