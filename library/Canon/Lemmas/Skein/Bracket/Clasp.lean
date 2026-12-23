/-
The Kauffman bracket of a framed link of graphs over plane annuli with a clasp round some of
them.
-/
import Canon.Lemmas.Skein.Bracket.LiftedBands
import Canon.Lemmas.Diagram.ClaspIsotopy
import Canon.Lemmas.Diagram.ClaspStrandsLink
import Canon.Lemmas.Diagram.ClaspCodeThree

/-!
# The bracket of a clasp

A *clasp* round `k` strands is an unknotted circle through which `k` parallel strands of other
components pass, each once.  If the other components lie over pairwise disjoint embedded plane
annuli and the clasp lies in a vertical plane, the framed link is, up to isotopy, a trivial link
with the framing of the plane, `k` of whose components are linked once with one more unknotted
component.  For `k ≤ 3` its Kauffman bracket is
`(-A ^ 2 - A ^ (-2)) ^ (n + 1 - k) * (-A ^ 4 - A ^ (-4)) ^ k`, where `n` is the number of the
other components.

## Main results

* `Skein.FramedLink.bracket_eq_of_isClaspLink`: the bracket of a framed link with vanishing
  framing integral whose cores are isotopic to a link in clasp position.
* `Skein.FramedLink.bracket_eq_of_clasp`: the bracket of graphs over plane annuli together with
  a clasp in a vertical plane.
-/

open scoped Manifold ContDiff

open Set Real Diagram Diagram.ClaspPosition LinkPoly LinkPoly.KauffmanDescent
  Skein.KauffmanSphere GaussLinking

noncomputable section

namespace Skein

variable {R : Type*} [CommRing R]

/-- **The bracket of a link in clasp position.**  If a framed link `K` of `ℝ³` is swept out by
bands with vanishing framing integral, and the link of the cores of the bands is isotopic to a
link in clasp position with `k ≤ 3` strands, the Kauffman bracket of `K` is
`(-A ^ 2 - A ^ (-2)) ^ (m + 1) * (-A ^ 4 - A ^ (-4)) ^ k`, where `m` is the number of the
components other than the clasp and the strands. -/
theorem FramedLink.bracket_eq_of_isClaspLink (A : Rˣ) {K : FramedLink 𝓘(ℝ, E3) E3} {N : ℕ}
    {b : Fin N → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) (hK : (K : Set E3) = bandSet b)
    (hfr : framingIntegral b = 0) {L' : Knot.Link 𝓘(ℝ, E3) E3 N}
    (hiso : (coreLink b hb).IsotopicB L') {k : ℕ} {cl : Fin N} {st : Fin (2 * k) → Fin N}
    {a c : Fin (2 * k) → ℝ} (hcl : IsClaspLink L' k cl st a c) (hk : k ≤ 3) :
    K.bracket A = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
        (Nat.card {i : Fin N // i ≠ cl ∧ ∀ j, st j ≠ i} + 1) *
      (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) ^ k := by
  obtain ⟨D, hD, hDc⟩ := hcl.exists_isClasp
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- no strands: no crossings
    have hfree : ∀ i t, D i t ∉ D.crossings := by
      intro i t ht
      rcases hDc.sameParam_of_mem_crossings ht with ⟨j, -⟩ | ⟨j, -⟩ <;>
        exact absurd j.2 (by simp)
    have hm : Nat.card {i : Fin N // i ≠ cl ∧ ∀ j, st j ≠ i} + 1 =
        Nat.card {i : Fin N // ∀ t, D i t ∉ D.crossings} := by
      have h1 : Nat.card {i : Fin N // ∀ t, D i t ∉ D.crossings} = N := by
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i => hfree i), Nat.card_eq_fintype_card,
          Fintype.card_fin]
      have h2 : Nat.card {i : Fin N // i ≠ cl ∧ ∀ j, st j ≠ i} = N - 1 := by
        have e : ∀ i : Fin N, (i ≠ cl ∧ ∀ j, st j ≠ i) ↔ i ≠ cl := fun i =>
          ⟨fun h => h.1, fun h => ⟨h, fun j => absurd j.2 (by simp)⟩⟩
        rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have hN : 0 < N := Fin.pos cl
      rw [h1, h2]
      omega
    rw [FramedLink.bracket_eq_bracketAt_of_isotopic A hb hK hfr hiso hD
      ⟨_, _, hDc.isMarking hm⟩ (PD.selfWrithe_clasp 0 _), PD.bracketAt_clasp_zero, pow_zero,
      mul_one]
  · obtain ⟨o, hP⟩ := hDc.presents hk0
    rw [FramedLink.bracket_eq_bracketAt_of_isotopic A hb hK hfr hiso hD hP
      (PD.selfWrithe_clasp k _)]
    obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · rw [PD.bracketAt_clasp_one, pow_one]
    · rw [PD.bracketAt_clasp_two]
    · rw [PD.bracketAt_clasp_three]

/-- The number of the indices of `Fin (n + 1)` other than the last one and the images of an
injective map `Fin k → Fin n`. -/
theorem card_ne_last_and_forall_ne {n k : ℕ} {st : Fin k → Fin n} (hst : Function.Injective st)
    (p : Fin (n + 1) → Prop) (hlast : ¬ p (Fin.last n))
    (hcast : ∀ i, p (Fin.castSucc i) ↔ ∀ j, st j ≠ i) : Nat.card {i // p i} = n - k := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h : Finset.univ.filter p = ((Finset.univ.image st)ᶜ).map Fin.castSuccEmb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_compl,
      Finset.mem_image, not_exists, Fin.coe_castSuccEmb]
    constructor
    · intro hi
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 fun h => hlast (h ▸ hi)
      exact ⟨i', (hcast i').1 hi, rfl⟩
    · rintro ⟨i', hi', rfl⟩
      exact (hcast i').2 hi'
  rw [h, Finset.card_map, Finset.card_compl, Fintype.card_fin,
    Finset.card_image_of_injective _ hst, Finset.card_univ, Fintype.card_fin]

variable {n k : ℕ} {β : Fin n → ℝ × ℝ → E2} {h : Fin n → ℝ × ℝ → ℝ}

/-- **The bracket of a clasp.**  Let a framed link `K` of `ℝ³` be swept out by `n + 1` bands:
the graphs of smooth heights `h i` over pairwise disjoint embedded plane annuli `β i`, and one
more band, the clasp, which lies in a vertical plane `y = y₀` and whose core is the curve
`θ ↦ (ξ (ρ cos θ), y₀, μ (ρ cos θ) ρ sin θ)`, where `ξ' > 0` and `μ > 0` on `[-ρ, ρ]`: the image
of a round circle under the map `(X, w) ↦ (ξ X, μ X * w)`.  Suppose that in a box
`[ξ (-ρ), ξ ρ] × [y₀ - η, y₀ + η]` of the plane the cores of the annuli consist of `k ≤ 3`
strands, graphs `x = f j y` of functions with bounded increments
(`Diagram.ClaspPosition.IsStrandPosition`), and that the cores of the graphs pass through the
plane `y = y₀` over the segment `(ξ (-ρ), ξ ρ)` inside the clasp.  Then the Kauffman bracket of
`K` is `(-A ^ 2 - A ^ (-2)) ^ (n + 1 - k) * (-A ^ 4 - A ^ (-4)) ^ k`. -/
theorem FramedLink.bracket_eq_of_clasp (A : Rˣ) {K : FramedLink 𝓘(ℝ, E3) E3}
    {b : Fin (n + 1) → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (hK : (K : Set E3) = bandSet b) (hβ : IsBandFamily 𝓘(ℝ, E2) β)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hper : ∀ i s t, h i (s + 1, t) = h i (s, t))
    (hlift : ∀ i p, b (Fin.castSucc i) p = heightBand (β i) (h i) p)
    {ξ μ : ℝ → ℝ} {I : Set ℝ} {ρ y₀ η M : ℝ} (hρ : 0 < ρ) (hI : IsOpen I)
    (hIρ : Icc (-ρ) ρ ⊆ I) (hξ : ContDiffOn ℝ ∞ ξ I) (hμ : ContDiffOn ℝ ∞ μ I)
    (hξ' : ∀ X ∈ Icc (-ρ) ρ, 0 < deriv ξ X) (hμ0 : ∀ X ∈ Icc (-ρ) ρ, 0 < μ X)
    (hplane : ∀ p, b (Fin.last n) p 1 = y₀)
    (hcore : ∀ s, b (Fin.last n) (s, 0) =
      !₂[ξ (ρ * cos (2 * π * s)), y₀, μ (ρ * cos (2 * π * s)) * (ρ * sin (2 * π * s))])
    (hinside : ∀ i s, β i (s, 0) 1 = y₀ → ∀ X ∈ Ioo (-ρ) ρ, β i (s, 0) 0 = ξ X →
      |h i (s, 0)| < μ X * √(ρ ^ 2 - X ^ 2))
    (hη : 0 < η) (hM : 0 ≤ M) {st : Fin k → Fin n} {f : Fin k → ℝ → ℝ} {ε : Fin k → ℝ}
    (hst : IsStrandPosition (fun i s => β i (s, 0) 0) (fun i s => β i (s, 0) 1) (ξ (-ρ)) (ξ ρ)
      y₀ η k st f M ε) (hk : k ≤ 3) :
    K.bracket A = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (n + 1 - k) *
      (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) ^ k := by
  have hpi : (2 * π) ≠ 0 := two_pi_pos.ne'
  obtain ⟨hβ1, hβ2, hβ3, hβ4⟩ := isBandFamily_iff_fderiv.1 hβ
  -- the framing
  have hfr : framingIntegral b = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    induction j using Fin.lastCases with
    | last => exact gaussLinking_edgeCurve_of_apply_one_eq _ hplane
    | cast i =>
      refine gaussLinking_edgeCurve_of_heightBand _ (β₀ := β i) (h₀ := h i) ?_ (hh i) (hper i)
        (hlift i)
      exact isBandFamily_iff_fderiv.2 ⟨fun _ => hβ1 i, fun _ => hβ2 i, fun _ => hβ3 i,
        fun _ _ s t s' t' ht ht' he => ⟨Subsingleton.elim _ _, (hβ4 i i s t s' t' ht ht' he).2⟩⟩
  -- the link of the cores
  set L := coreLink b hb with hL
  have hL0 : ∀ i θ, L (Fin.castSucc i) θ 0 = β i (θ / (2 * π), 0) 0 := fun i θ => by
    rw [hL, coreLink_apply, hlift]; rfl
  have hL1 : ∀ i θ, L (Fin.castSucc i) θ 1 = β i (θ / (2 * π), 0) 1 := fun i θ => by
    rw [hL, coreLink_apply, hlift]; rfl
  have hL2 : ∀ i θ, L (Fin.castSucc i) θ 2 = h i (θ / (2 * π), 0) := fun i θ => by
    rw [hL, coreLink_apply, hlift]; rfl
  have hLl : ∀ θ, L (Fin.last n) θ = !₂[ξ (ρ * cos θ), y₀, μ (ρ * cos θ) * (ρ * sin θ)] := by
    intro θ
    rw [hL, coreLink_apply, hcore, mul_div_cancel₀ _ hpi]
  -- the plane link under the graphs
  set Q := (Knot.FramedLink.ofBands β hβ).toLink with hQ
  have hQa : ∀ i θ, Q i θ = β i (θ / (2 * π), 0) := fun i θ => rfl
  have himm : ∀ i t, deriv (fun s => L (Fin.castSucc i) s 0) t ≠ 0 ∨
      deriv (fun s => L (Fin.castSucc i) s 1) t ≠ 0 := by
    intro i t
    have hd := Knot.hasDerivAt_euclidean_iff.1
      ((Q.contDiff i).differentiable (by simp) t).hasDerivAt
    have e0 : (fun s => L (Fin.castSucc i) s 0) = fun s => Q i s 0 := funext fun s => hL0 i s
    have e1 : (fun s => L (Fin.castSucc i) s 1) = fun s => Q i s 1 := funext fun s => hL1 i s
    rw [e0, e1, (hd 0).deriv, (hd 1).deriv]
    by_contra hcon
    push Not at hcon
    apply Q.deriv_ne_zero i t
    ext l
    fin_cases l
    · exact hcon.1
    · exact hcon.2
  have hinj : ∀ i j s t, L (Fin.castSucc i) s 0 = L (Fin.castSucc j) t 0 →
      L (Fin.castSucc i) s 1 = L (Fin.castSucc j) t 1 →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro i j s t e0 e1
    rw [hL0, hL0] at e0
    rw [hL1, hL1] at e1
    refine Q.injective ?_
    rw [hQa, hQa]
    ext l
    fin_cases l
    · exact e0
    · exact e1
  -- the segment under the clasp
  have hmono : StrictMonoOn ξ (Icc (-ρ) ρ) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hξ.continuousOn.mono hIρ)
      fun X hX => hξ' X (interior_subset hX)
  have hlt : ξ (-ρ) < ξ ρ :=
    hmono (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  have hy₀ : y₀ ∈ Icc (y₀ - η) (y₀ + η) := ⟨by linarith, by linarith⟩
  have hend : ∀ i s, L (Fin.castSucc i) s 1 = y₀ →
      L (Fin.castSucc i) s 0 ≠ ξ (-ρ) ∧ L (Fin.castSucc i) s 0 ≠ ξ ρ := by
    intro i s hy
    rw [hL1] at hy
    rw [hL0]
    constructor
    · intro hx
      obtain ⟨j, -, hj⟩ := hst.eq_of_mem i (s / (2 * π)) (by rw [hx]; exact ⟨le_rfl, hlt.le⟩)
        (by rw [hy]; exact hy₀)
      have := (hst.lt j y₀ hy₀).1
      rw [hx, hy] at hj
      linarith
    · intro hx
      obtain ⟨j, -, hj⟩ := hst.eq_of_mem i (s / (2 * π)) (by rw [hx]; exact ⟨hlt.le, le_rfl⟩)
        (by rw [hy]; exact hy₀)
      have := (hst.lt j y₀ hy₀).2
      rw [hx, hy] at hj
      linarith
  have hins : ∀ i s, L (Fin.castSucc i) s 1 = y₀ → ∀ X ∈ Ioo (-ρ) ρ,
      L (Fin.castSucc i) s 0 = ξ X → |L (Fin.castSucc i) s 2| < μ X * √(ρ ^ 2 - X ^ 2) := by
    intro i s hy X hX hx
    rw [hL1] at hy
    rw [hL0] at hx
    rw [hL2]
    exact hinside i _ hy X hX hx
  -- the constants of the tilted circle
  set r : ℝ := (ξ ρ - ξ (-ρ)) / 2 with hr
  set xc : ℝ := (ξ ρ + ξ (-ρ)) / 2 with hxc
  have hr0 : 0 < r := by rw [hr]; linarith
  have e1 : xc - r = ξ (-ρ) := by rw [hxc, hr]; ring
  have e2 : xc + r = ξ ρ := by rw [hxc, hr]; ring
  obtain ⟨m₀, hm₀, hmargin₀⟩ := hst.exists_margin hη.le
  set m : ℝ := min m₀ r with hm
  have hm0 : 0 < m := lt_min hm₀ hr0
  have hmr : m ≤ r := min_le_right _ _
  have hQ0 : 0 < m * (2 * r - m) := mul_pos hm0 (by linarith)
  set τ : ℝ := √(m * (2 * r - m)) with hτ
  have hτ0 : 0 < τ := Real.sqrt_pos.2 hQ0
  have hτ2 : τ ^ 2 = m * (2 * r - m) := Real.sq_sqrt hQ0.le
  have hMr : 0 ≤ M * r := mul_nonneg hM hr0.le
  set κ : ℝ := min (η / (2 * r)) (τ / (2 * (M * r + 1))) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκr : κ * r < η := by
    have h1 : κ ≤ η / (2 * r) := min_le_left _ _
    calc κ * r ≤ η / (2 * r) * r := mul_le_mul_of_nonneg_right h1 hr0.le
      _ = η / 2 := by field_simp
      _ < η := by linarith
  have hκM : (κ * M * r) ^ 2 < m * (2 * r - m) := by
    have h1 : κ ≤ τ / (2 * (M * r + 1)) := min_le_right _ _
    have h2 : κ * M * r < τ := by
      calc κ * M * r = κ * (M * r) := by ring
        _ ≤ τ / (2 * (M * r + 1)) * (M * r) := mul_le_mul_of_nonneg_right h1 hMr
        _ < τ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    have h3 : 0 ≤ κ * M * r := by positivity
    rw [← hτ2]
    exact pow_lt_pow_left₀ h2 h3 two_ne_zero
  -- the isotopy
  obtain ⟨L₂, hiso, hL₂c, hL₂l⟩ := exists_isotopic_tiltedCircle L κ hρ hI hIρ hξ hμ hξ' hμ0
    himm hinj hLl hend hins
  have hL₂0 : ∀ i θ, L₂ (Fin.castSucc i) θ 0 = β i ((2 * π)⁻¹ * θ, 0) 0 := fun i θ => by
    rw [hL₂c, ← div_eq_inv_mul, ← hL0]; rfl
  have hL₂1 : ∀ i θ, L₂ (Fin.castSucc i) θ 1 = β i ((2 * π)⁻¹ * θ, 0) 1 := fun i θ => by
    rw [hL₂c, ← div_eq_inv_mul, ← hL1]; rfl
  have hst₂ : IsStrandPosition (fun i θ => L₂ (Fin.castSucc i) θ 0)
      (fun i θ => L₂ (Fin.castSucc i) θ 1) (xc - r) (xc + r) y₀ η k st f M ε := by
    rw [e1, e2, funext fun i => funext fun θ => hL₂0 i θ,
      funext fun i => funext fun θ => hL₂1 i θ]
    exact hst.comp_mul (inv_pos.2 two_pi_pos)
  obtain ⟨st₂, a, c, hcl, hrange⟩ := exists_isClaspLink L₂ hr0 hκ0 hM hm0 hκr hκM
    (fun i θ => by rw [hL₂c]; rfl) hL₂l hst₂
    (fun j y hy => by
      rw [e1, e2]
      obtain ⟨h1, h2⟩ := hmargin₀ j y hy
      have : m ≤ m₀ := min_le_left _ _
      exact ⟨by linarith, by linarith⟩)
  -- the bracket
  have hkn : k ≤ n := by
    simpa using Fintype.card_le_of_injective st hst.injective
  have hcard : Nat.card {i : Fin (n + 1) // i ≠ Fin.last n ∧ ∀ j, st₂ j ≠ i} = n - k := by
    refine card_ne_last_and_forall_ne hst.injective _ (fun h => h.1 rfl) fun i => ?_
    constructor
    · rintro ⟨-, h2⟩ j hj
      obtain ⟨j', hj'⟩ := (hrange i).2 ⟨j, hj⟩
      exact h2 j' hj'
    · intro h2
      refine ⟨(Fin.castSucc_lt_last i).ne, fun j' hj' => ?_⟩
      obtain ⟨j, hj⟩ := (hrange i).1 ⟨j', hj'⟩
      exact h2 j hj
  rw [FramedLink.bracket_eq_of_isClaspLink A hb hK hfr hiso hcl hk, hcard,
    show n - k + 1 = n + 1 - k by omega]

end Skein
