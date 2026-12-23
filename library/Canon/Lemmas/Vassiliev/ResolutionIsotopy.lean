/-
The links of a positive resolution of a singular link are determined up to isotopy.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Vassiliev.Perturbation
import Canon.Lemmas.Vassiliev.SignedResolution
import Canon.Vassiliev.Symbol

/-!
# Uniqueness of the resolutions of a singular link

A double point of a singular link in `ℝ³` can be replaced by a positive or by a negative crossing,
and the resulting links are determined up to isotopy.

## Main results

* `Knot.MarkedSingularLink.IsPositiveResolution.isotopicB`: two positive complete resolutions of a
  singular link consist of isotopic links.
* `Knot.MarkedSingularLink.IsUnsignedResolution.exists_isotopicB`: two complete resolutions of a
  singular link consist of isotopic links after the names of the two resolutions have been exchanged
  at some of the double points.

Near its centre an unfolding is determined up to deformation: the affine combinations of two
positive unfoldings of one singular link are again positive unfoldings close to the centre, by the
perturbation lemma.
-/

open scoped Manifold ContDiff Topology
open Filter

namespace Knot.MarkedSingularLink

variable {n k : ℕ}
  {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k}
  {F F' : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
  {T T' : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Two links that are members of one unfolding at parameters in the same orthant are isotopic. -/
theorem IsUnfolding.isotopicB (hF : K.IsUnfolding F)
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {u v : Fin k → ℝ} (huv : ∀ j, 0 < u j * v j) (hL : ∀ i t, L i t = F u i t)
    (hL' : ∀ i t, L' i t = F v i t) : L.IsotopicB L' := by
  refine Link.isotopic_of_curveFamily L L' (fun s => F ((1 - s) • u + s • v)) (fun i => ?_)
    (fun s _ i => hF.periodic _ i) (fun s _ i t => hF.isCurveUnfolding.2.2.1 _ i t)
    (fun s hs i j a b h => hF.injective (fun l h0 => ?_) i j a b h) (fun i t => ?_) fun i t => ?_
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 - p.1) • u + p.1 • v, p.2) := by fun_prop
    exact (hF.isCurveUnfolding.1 i).comp h1
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    have h1 := huv l
    have h2 : (1 - s) * (u l * u l) + s * (u l * v l) = 0 := by
      linear_combination u l * h0
    have h3 : 0 < u l * u l := by
      refine mul_self_pos.2 fun h => ?_
      rw [h, zero_mul] at h1
      exact lt_irrefl _ h1
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h
      linarith
    · have h4 := mul_pos h h1
      have h5 := mul_nonneg (sub_nonneg.2 hs.2) h3.le
      linarith
  · simp [hL]
  · simp [hL']

/-- **Two positive unfoldings of one singular link are deformations of each other near the centre**:
for all small `u` without a vanishing coordinate the links `F u` and `F' u` are isotopic. -/
theorem IsUnfolding.eventually_isotopicB (hF : K.IsUnfolding F) (hF' : K.IsUnfolding F')
    (hpos : ∀ j, 0 < Vassiliev.wallTriple F K.branch j 0)
    (hpos' : ∀ j, 0 < Vassiliev.wallTriple F' K.branch j 0) :
    ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ hu : ∀ j, u j ≠ 0, (hF.link u hu).IsotopicB (hF'.link u hu) := by
  obtain ⟨hs, h0, -⟩ := hF.isCurveUnfolding
  obtain ⟨hs', h0', -⟩ := hF'.isCurveUnfolding
  set Y : ℝ → (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun l u i t => (1 - l) • F u i t + l • F' u i t with hY
  have hYs : ∀ i, ContDiff ℝ ∞ fun w : ℝ × (Fin k → ℝ) × ℝ => Y w.1 w.2.1 i w.2.2 := fun i =>
    ((contDiff_const.sub contDiff_fst).smul ((hs i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hs' i).comp contDiff_snd))
  have hYp : ∀ l u i t, Y l u i (t + 2 * Real.pi) = Y l u i t := fun l u i t => by
    simp only [hY, hF.periodic u i t, hF'.periodic u i t]
  have hY0 : ∀ l i, Y l 0 i = K i := fun l i => by
    funext t
    simp only [hY, h0, h0']
    module
  have hF0 : F 0 = K.toFun := funext fun i => funext (h0 i)
  have hF0' : F' 0 = K.toFun := funext fun i => funext (h0' i)
  have hcoin : ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ p q : Fin n × ℝ, Y l 0 p.1 p.2 = Y l 0 q.1 q.2 →
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨
        ∃ j b, (p.1 = (K.branch j b).1 ∧ ∃ m : ℤ, p.2 - (K.branch j b).2 = m * (2 * Real.pi)) ∧
          q.1 = (K.branch j !b).1 ∧ ∃ m : ℤ, q.2 - (K.branch j !b).2 = m * (2 * Real.pi) :=
    fun l _ p q h => (K.eq_iff p q).1 (by rwa [hY0, hY0] at h)
  have hgap : ∀ (l : ℝ) (j : Fin k) (b : Bool),
      deriv (fun x => Y l (Function.update 0 j x) (K.branch j b).1 (K.branch j b).2) 0 =
        (1 - l) • deriv (fun x => F (Function.update 0 j x) (K.branch j b).1 (K.branch j b).2) 0 +
          l • deriv (fun x => F' (Function.update 0 j x) (K.branch j b).1 (K.branch j b).2) 0 := by
    intro l j b
    have hd : ∀ {G : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)},
        (∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2) → DifferentiableAt ℝ
          (fun x => G (Function.update 0 j x) (K.branch j b).1 (K.branch j b).2) 0 := fun hG =>
      ((hG _).comp ((contDiff_update ∞ 0 j).prodMk contDiff_const)).differentiable (by simp) 0
    exact (((hd hs).hasDerivAt.const_smul (1 - l)).add ((hd hs').hasDerivAt.const_smul l)).deriv
  have hind : ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ j, LinearIndependent ℝ
      ![deriv (Y l 0 (K.branch j true).1) (K.branch j true).2,
        deriv (Y l 0 (K.branch j false).1) (K.branch j false).2,
        deriv (fun x => Y l (Function.update 0 j x) (K.branch j true).1 (K.branch j true).2) 0 -
          deriv (fun x => Y l (Function.update 0 j x) (K.branch j false).1
            (K.branch j false).2) 0] := by
    intro l hl j
    refine Vassiliev.linearIndependent_of_tripleProduct_ne_zero (ne_of_gt ?_)
    have h1 := hpos j
    have h2 := hpos' j
    unfold Vassiliev.wallTriple at h1 h2
    rw [hF0] at h1
    rw [hF0'] at h2
    rw [hgap, hgap, add_sub_add_comm, ← smul_sub, ← smul_sub, Vassiliev.tripleProduct_add_right,
      Vassiliev.tripleProduct_smul_right, Vassiliev.tripleProduct_smul_right, hY0, hY0]
    rcases eq_or_lt_of_le hl.1 with h | h
    · subst h
      simpa using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hl.2) h1.le) (mul_pos h h2)
  have e1 := Vassiliev.Perturbation.eventually_deriv_ne_zero (T := Set.Icc (0 : ℝ) 1)
    (fun i => (hYs i).of_le (by simp)) hYp isCompact_Icc
    fun l _ i t => by rw [hY0]; exact K.deriv_ne_zero i t
  have e2 := Vassiliev.Perturbation.eventually_eq_iff (T := Set.Icc (0 : ℝ) 1) (br := K.branch)
    (fun i => (hYs i).of_le (by simp)) hYp isCompact_Icc
    (fun l _ i t => by rw [hY0]; exact K.deriv_ne_zero i t) hcoin
    (Eventually.of_forall fun u l _ j hj => by
      have a := (hF.eq_iff u (K.branch j true) (K.branch j false)).2
        (Or.inr ⟨j, true, hj, SameParam.refl _, SameParam.refl _⟩)
      have a' := (hF'.eq_iff u (K.branch j true) (K.branch j false)).2
        (Or.inr ⟨j, true, hj, SameParam.refl _, SameParam.refl _⟩)
      simp only [hY, a, a']) hind
  filter_upwards [e1, e2] with u h1 h2 hu
  refine Link.isotopic_of_curveFamily _ _ (fun l => Y l u) (fun i => ?_)
    (fun l _ i t => hYp l u i t) (fun l hl i t => h1 l hl i t) (fun l hl i j s t h => ?_)
    (fun i t => by simp [hY]) fun i t => by simp [hY]
  · exact (hYs i).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  · rcases (h2 l hl (i, s) (j, t)).1 h with h3 | ⟨m, -, hm, -⟩
    · exact h3
    · exact absurd hm (hu m)

/-- **Positive resolutions are unique up to isotopy.**  Two positive complete resolutions of a
singular link in `ℝ³` consist of isotopic links: the link obtained by replacing the `j`-th double
point by a positive crossing if `ε j` is true and by a negative one if `ε j` is false is
determined up to isotopy. -/
theorem IsPositiveResolution.isotopicB (hT : K.IsPositiveResolution T)
    (hT' : K.IsPositiveResolution T') (ε : Fin k → Bool) : (T ε).IsotopicB (T' ε) := by
  obtain ⟨F, hF, hpos, hTF⟩ := hT
  obtain ⟨F', hF', hpos', hTF'⟩ := hT'
  have hev := hF.eventually_isotopicB hF'
    (fun j => by rw [wallTriple_eq_velocity]; exact hpos 0 j rfl)
    fun j => by rw [wallTriple_eq_velocity]; exact hpos' 0 j rfl
  set c : Fin k → ℝ := fun j => if ε j then 1 else -1
  have hc : ∀ j, c j ≠ 0 := IsUnfolding.corner_ne_zero ε
  have hlim : Tendsto (fun η : ℝ => η • c) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun η : ℝ => η • c) (𝓝 0) (𝓝 ((0 : ℝ) • c)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨η, hη, hη0⟩ := ((hlim.eventually hev).and self_mem_nhdsWithin).exists
  have hη0' : (0 : ℝ) < η := hη0
  have hu : ∀ j, (η • c) j ≠ 0 := fun j => mul_ne_zero hη0'.ne' (hc j)
  have hsame : ∀ j, 0 < c j * (η • c) j := fun j => by
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_pos hη0' (mul_self_pos.2 (hc j))
  exact ((hF.isotopicB hsame (hTF ε) (hF.link_apply _ hu)).trans (hη hu)).trans
    (hF'.isotopicB hsame (hTF' ε) (hF'.link_apply _ hu)).symm

/-- **Complete resolutions are unique up to isotopy and the names of the two resolutions.**  For two
complete resolutions of a singular link in `ℝ³` there is a set of double points, marked by `σ`,
such that the links of the one are isotopic to the links of the other with the names `true` and
`false` exchanged at the marked double points. -/
theorem IsUnsignedResolution.exists_isotopicB (hT : K.IsUnsignedResolution T)
    (hT' : K.IsUnsignedResolution T') :
    ∃ σ : Fin k → Bool, ∀ ε, (T ε).IsotopicB (T' fun j => xor (σ j) (ε j)) := by
  obtain ⟨σ, F, hF, hpos, hc⟩ := hT.exists_xor_pos
  obtain ⟨σ', F', hF', hpos', hc'⟩ := hT'.exists_xor_pos
  have h1 : K.IsPositiveResolution fun ε => T fun j => xor (σ j) (ε j) := ⟨F, hF, hpos, hc⟩
  have h2 : K.IsPositiveResolution fun ε => T' fun j => xor (σ' j) (ε j) :=
    ⟨F', hF', hpos', hc'⟩
  refine ⟨fun j => xor (σ' j) (σ j), fun ε => ?_⟩
  have e : (fun j => xor (σ j) (xor (σ j) (ε j))) = ε := funext fun j => by
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have h : (T fun j => xor (σ j) (xor (σ j) (ε j))).IsotopicB
      (T' fun j => xor (σ' j) (xor (σ j) (ε j))) := h1.isotopicB h2 fun j => xor (σ j) (ε j)
  rw [e] at h
  simpa only [Bool.xor_assoc] using h

end Knot.MarkedSingularLink
