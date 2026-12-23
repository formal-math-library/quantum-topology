import Canon.Lemmas.ComplementaryLemmas.SchwartzBruhat.Laws
import Canon.Lemmas.ComplementaryLemmas.Weil.Gaussian
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

namespace ComplementaryLemmas.Sanity

open scoped SchwartzMap

/-- Over a real vector space `V` the space `S(V)` is Mathlib's space of Schwartz functions. -/
theorem coe_schwartzBruhat_eq_range (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    (schwartzBruhat V : Set (V → ℂ)) = Set.range fun φ : 𝓢(V, ℂ) => (φ : V → ℂ) :=
  Set.ext fun _ => mem_schwartzBruhat_iff_exists_schwartzMap

/-- Over the `p`-adic numbers `S(ℚ_p)` consists of the locally constant functions with compact
support. -/
theorem mem_schwartzBruhat_padic (p : ℕ) [Fact p.Prime] (f : ℚ_[p] → ℂ) :
    f ∈ schwartzBruhat ℚ_[p] ↔ IsLocallyConstant f ∧ HasCompactSupport f := by
  rw [schwartzBruhat_eq_smoothCompactSupportVec]
  rfl

/-- The Gaussian `exp(-|x|²)` lies in `S(ℂ)`; it is not locally constant. -/
theorem gaussian_mem_schwartzBruhat :
    (fun x : ℂ => Complex.exp (-‖x‖ ^ 2)) ∈ schwartzBruhat ℂ :=
  mem_schwartzBruhat_iff_exists_schwartzMap.2 ⟨Weil.gaussian ℂ (b := 1) (by simp),
    funext fun x => by rw [Weil.gaussian_apply, neg_one_mul]⟩

/-- The constant function `1` lies neither in `S(ℝ)` nor in `S(ℚ_p)`. -/
theorem one_notMem_schwartzBruhat (p : ℕ) [Fact p.Prime] :
    (1 : ℝ → ℂ) ∉ schwartzBruhat ℝ ∧ (1 : ℚ_[p] → ℂ) ∉ schwartzBruhat ℚ_[p] := by
  constructor
  · rw [mem_schwartzBruhat_iff_exists_schwartzMap]
    rintro ⟨φ, hφ⟩
    have h := φ.tendsto_cocompact
    rw [hφ] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · rw [mem_schwartzBruhat_padic]
    rintro ⟨-, h⟩
    have : IsCompact (Set.univ : Set ℚ_[p]) := by
      simpa [HasCompactSupport, tsupport, Function.support_one] using h
    exact noncompact_univ _ this

/-- Over `ℂ` and over the `p`-adic numbers the functions in `S(K)` separate the points of `K`. -/
theorem separatesPoints_schwartzBruhat (p : ℕ) [Fact p.Prime] :
    (schwartzBruhat ℂ : Set (ℂ → ℂ)).SeparatesPoints ∧
      (schwartzBruhat ℚ_[p] : Set (ℚ_[p] → ℂ)).SeparatesPoints := by
  constructor <;> intro x y h
  · obtain ⟨f, hf, hx, hy⟩ := exists_mem_schwartzBruhat_of_real h
    exact ⟨f, hf, by rw [hx, hy]; exact one_ne_zero⟩
  · obtain ⟨f, hf, hx, hy⟩ := exists_mem_schwartzBruhat_of_totallyDisconnected h
    exact ⟨f, hf, by rw [hx, hy]; exact one_ne_zero⟩

/-- For every group `G` the space `S(G)` contains the translates and products of its functions. -/
theorem comp_add_mul_mem_schwartzBruhat {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {f g : G → ℂ} (hf : f ∈ schwartzBruhat G) (hg : g ∈ schwartzBruhat G)
    (b : G) : (fun x => f (x + b) * g x) ∈ schwartzBruhat G :=
  mul_mem_schwartzBruhat (comp_add_mem_schwartzBruhat hf b) hg

/-- The product of the Gaussian on `ℂ` and the indicator function of `ℤ_p` lies in `S(ℂ × ℚ_p)`,
although `ℂ × ℚ_p` is neither a real vector space nor totally disconnected. -/
theorem gaussian_mul_indicator_mem_schwartzBruhat (p : ℕ) [Fact p.Prime] :
    (fun x : ℂ × ℚ_[p] => Complex.exp (-‖x.1‖ ^ 2) *
      (Metric.closedBall (0 : ℚ_[p]) 1).indicator 1 x.2) ∈ schwartzBruhat (ℂ × ℚ_[p]) :=
  mul_mem_schwartzBruhat_prod gaussian_mem_schwartzBruhat ((mem_schwartzBruhat_padic p _).2
    ⟨LocallyConstant.coe_charFn ℂ (IsUltrametricDist.isClopen_closedBall (0 : ℚ_[p]) one_ne_zero) ▸
      LocallyConstant.isLocallyConstant _,
    .intro (isCompact_closedBall 0 1) fun _ hx => Set.indicator_of_notMem hx _⟩)

end ComplementaryLemmas.Sanity
