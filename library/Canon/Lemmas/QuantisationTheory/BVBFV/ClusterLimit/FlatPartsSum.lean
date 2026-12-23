/-
Sums and multiples of factors with flat parts.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatParts

/-!
# Combining flat parts

Sums and multiples of factors with flat parts have flat parts, and flat parts only depend on the
factor at small radii near the stratum.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.HasFlatParts.add`, `HasFlatParts.smul`,
  `HasFlatParts.congr`, `IsFlatLimit.congr`
-/

open Set Filter Function BVBFV
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V Q : Type*} [Fintype V] {l : Coord (n + 2) →L[ℝ] ℝ}
  {e : Coord (n + 2)} {cls : V → Q} {z : (V → Coord (n + 2)) × E} {J K : Type}
  {H : J → (V → Coord (n + 2)) × E →L[ℝ] ℝ}
  {D : K → (V → Coord (n + 2)) × E →L[ℝ] Coord (n + 2)} {S : Set ((V → Coord (n + 2)) × E)}
  {A : (V → Coord (n + 2)) × E → V → Coord (n + 2) →L[ℝ] Coord N}
  {M : (V → Coord (n + 2)) × E → V → (V → Coord (n + 2)) × E →L[ℝ] NormalMotions n N}
  {Sh : (V → Coord (n + 2)) × E → V →
    Coord (n + 2) →L[ℝ] ((V → Coord (n + 2)) × E) →L[ℝ] Coord (n + 2)}
  {ends : V × V}
  {η η' : ℝ → (V → Coord (n + 2)) × E → (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin q]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Flat parts add.** -/
theorem HasFlatParts.add (h : HasFlatParts l e cls z H D S A M Sh ends η)
    (h' : HasFlatParts l e cls z H D S A M Sh ends η') :
    HasFlatParts l e cls z H D S A M Sh ends (η + η') := by
  obtain ⟨m, hm, part, hfam, hlim, hkind⟩ := h
  obtain ⟨m', -, part', hfam', hlim', hkind'⟩ := h'
  refine ⟨m + m', Nat.add_pos_left hm _, Fin.append part part', fun p => ?_, ?_,
    fun x hx hx0 p => ?_⟩
  · induction p using Fin.addCases with
    | left p => simpa using hfam p
    | right p => simpa using hfam' p
  · have h : ∑ p, Fin.append part part' p = ∑ p, part p + ∑ p, part' p := by
      simp [Fin.sum_univ_add]
    exact h ▸ hlim.add hlim'
  · induction p using Fin.addCases with
    | left p => simpa using hkind x hx hx0 p
    | right p => simpa using hkind' x hx hx0 p

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Multiples of flat parts.** -/
theorem HasFlatParts.smul (h : HasFlatParts l e cls z H D S A M Sh ends η) (a : ℝ) :
    HasFlatParts l e cls z H D S A M Sh ends (a • η) := by
  obtain ⟨m, hm, part, hfam, hlim, hkind⟩ := h
  refine ⟨m, hm, fun p => a • part p,
    fun p => ⟨fun C => ?_, fun c hc w hw σ hσ => ?_, fun u => ?_⟩,
    fun C => ?_, fun x hx hx0 p => ?_⟩
  · obtain ⟨B, hB, hb⟩ := (hfam p).bound C
    refine ⟨|a| * B, mul_nonneg (abs_nonneg a) hB, fun w hw hw1 σ hσ u hu => ?_⟩
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hb w hw hw1 σ hσ u hu) (abs_nonneg a)
  · refine ContinuousAlternatingMap.ext fun u => ?_
    exact congrArg (a * ·) (DFunLike.congr_fun ((hfam p).homogeneous c hc w hw σ hσ) u)
  · exact ((hfam p).measurable u).const_mul a
  · obtain ⟨r₀, hr₀, κ, hκ, hb⟩ := hlim C
    refine ⟨r₀, hr₀, fun r => |a| * κ r, by simpa using hκ.const_mul |a|,
      fun w hw hw1 σ hσ u hu r hr => ?_⟩
    rw [← Finset.smul_sum]
    simpa [← mul_sub, abs_mul] using
      mul_le_mul_of_nonneg_left (hb w hw hw1 σ hσ u hu r hr) (abs_nonneg a)
  · rcases hkind x hx hx0 p with hb | ⟨hc, F, hodd, hround, hk, hpair⟩
    · exact Or.inl fun y hy u => congrArg (a * ·) (hb y hy u)
    refine Or.inr ⟨hc, a • F, fun b hb hb1 P => ContinuousAlternatingMap.ext fun v => ?_,
      fun hn a₀ a₁ h0 h1 g0 g1 g2 => ?_, hk, fun y hy u => congrArg (a * ·) (hpair y hy u)⟩
    · exact (congrArg (a * ·) (DFunLike.congr_fun (hodd b hb hb1 P) v)).trans (mul_neg a _)
    · obtain ⟨c, τ, τ', hτ, hF⟩ := hround hn a₀ a₁ h0 h1 g0 g1 g2
      refine ⟨a * c, τ, τ', hτ, fun P β i j hi hj => ?_⟩
      exact (congrArg (a * ·) (hF P β i j hi hj)).trans (by ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Flat limits see the family only at small radii near the stratum.** -/
theorem IsFlatLimit.congr {f : ℝ → (V → Coord (n + 2)) × E →
      (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin q]→L[ℝ] ℝ}
    (h : IsFlatLimit (stratumRel l e cls z) H D S η f) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (heq : ∀ w, w - stratumRel l e cls z w ∈ S → ‖stratumRel l e cls z w‖ ≤ 1 →
      ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) r₁,
        η' (r * σ) (radiusScale (stratumRel l e cls z) r w) =
          η (r * σ) (radiusScale (stratumRel l e cls z) r w)) :
    IsFlatLimit (stratumRel l e cls z) H D S η' f := fun C => by
  obtain ⟨r₀, hr₀, κ, hκ, hb⟩ := h C
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, κ, hκ, fun w hw hw1 σ hσ u hu r hr => ?_⟩
  rw [heq w hw hw1 σ hσ r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩]
  exact hb w hw hw1 σ hσ u hu r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Flat parts see the factor only at small radii near the stratum.** -/
theorem HasFlatParts.congr (h : HasFlatParts l e cls z H D S A M Sh ends η) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (heq : ∀ w, w - stratumRel l e cls z w ∈ S → ‖stratumRel l e cls z w‖ ≤ 1 →
      ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) r₁,
        η' (r * σ) (radiusScale (stratumRel l e cls z) r w) =
          η (r * σ) (radiusScale (stratumRel l e cls z) r w)) :
    HasFlatParts l e cls z H D S A M Sh ends η' := by
  obtain ⟨m, hm, part, hfam, hlim, hkind⟩ := h
  exact ⟨m, hm, part, hfam, hlim.congr hr₁ heq, hkind⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
