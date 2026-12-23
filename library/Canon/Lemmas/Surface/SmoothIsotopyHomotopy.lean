/-
Smoothly isotopic curve systems are freely homotopic curve by curve.
-/
import Canon.Lemmas.Surface.LoopHomotopic
import Canon.Lemmas.Surface.NormalCurve.CutPoints
import Canon.Lemmas.Surface.NormalCurve.Reparam
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Isotopic curve systems are freely homotopic curve by curve

A *simple loop* of a space is a continuous map of the line of period `1` which is injective up
to the period.  A simple loop whose image lies in the image of a second simple loop is a
reparametrisation of it: the first is the second composed with a continuous map of the line
which commutes with the translation by `1`, up to a sign.  So the two images agree and the
two loops are freely homotopic, the second one being run forwards or backwards.

An isotopy of a surface which carries the union of a curve system onto the union of a second
one carries every curve of the first onto a curve of the second; this matches the curves of the
two systems bijectively, and every curve is freely homotopic to its partner, run forwards or
backwards: the isotopy moves the curve to its image, which is a second parametrisation of the
partner.  Up to the numbering and the directions of the curves this is the converse of
`Surface.IsCurveSystem.smoothIsotopic_of_homotopic`.

## Main results

* `Surface.exists_lift_of_range_subset_range`: a simple loop inside a simple loop is the
  second loop composed with a continuous map `g` of the line with `g (t + 1) = g t + ε`,
  `ε = ±1`.
* `Surface.range_eq_of_range_subset_range`: a simple loop inside a simple loop has the same
  image.
* `Surface.LoopHomotopic.of_range_subset_range`: a simple loop inside a simple loop is freely
  homotopic to it, run forwards or backwards.
* `Surface.IsCurveSystem.exists_equiv_loopHomotopic_comp`: a map which is continuous and
  injective on the union of a curve system and carries it onto the union of a second one matches
  their curves.
* `Surface.IsCurveSystem.exists_equiv_loopHomotopic_of_smoothIsotopic`: the curves of two
  curve systems with smoothly isotopic unions correspond bijectively, each curve being freely
  homotopic to its partner, run forwards or backwards.
-/

open scoped Manifold ContDiff
open Set Topology

namespace Surface

/-! ### A simple loop inside a simple loop -/

/-- A continuous map `g` of the line which moves by the integer `d` over every period and takes
values which differ by an integer only at parameters which differ by an integer has
`d = 1` or `d = -1`. -/
private theorem eq_one_or_eq_neg_one_of_lift {g : ℝ → ℝ} (hg : Continuous g)
    (hinj : ∀ (t t' : ℝ) (m : ℤ), g t = g t' + m → ∃ k : ℤ, t' = t + k) {d : ℤ}
    (hd : ∀ t, g (t + 1) = g t + d) : d = 1 ∨ d = -1 := by
  have h1 : g 1 = g 0 + d := by simpa using hd 0
  -- a parameter strictly between `0` and `1` is not an integer
  have hno : ∀ s : ℝ, 0 < s → s < 1 → ∀ k : ℤ, (0 : ℝ) ≠ s + k := by
    intro s hs0 hs1 k hk
    have h2 : (-1 : ℝ) < k := by linarith
    have h3 : (k : ℝ) < 0 := by linarith
    have h2' : (-1 : ℤ) < k := by exact_mod_cast h2
    have h3' : k < 0 := by exact_mod_cast h3
    omega
  by_contra hne
  push Not at hne
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · -- `d ≤ -2`: the value `g 0 - 1` is taken inside the period
    have hd2 : (d : ℝ) ≤ -2 := by exact_mod_cast (show d ≤ -2 by omega)
    have hmem : g 0 + ((-1 : ℤ) : ℝ) ∈ Ioo (g 1) (g 0) := by
      rw [h1]
      constructor <;> push_cast <;> linarith
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Ioo' zero_le_one hg.continuousOn hmem
    obtain ⟨k, hk⟩ := hinj s 0 (-1) hgs
    exact hno s hs.1 hs.2 k hk
  · -- `d = 0`: two parameters half a period apart have the same value
    have h1' : g 1 = g 0 := by simpa using h1
    have hc : Continuous fun t => g (t + 1 / 2) - g t := by fun_prop
    have hmem : (0 : ℝ) ∈ uIcc (g (0 + 1 / 2) - g 0) (g (1 / 2 + 1 / 2) - g (1 / 2)) := by
      have e1 : (1 / 2 + 1 / 2 : ℝ) = 1 := by norm_num
      rw [e1, h1', zero_add, mem_uIcc]
      rcases le_total (g (1 / 2)) (g 0) with h | h
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (f := fun t => g (t + 1 / 2) - g t)
      hc.continuousOn hmem
    obtain ⟨k, hk⟩ := hinj (t + 1 / 2) t 0 (by simp only [Int.cast_zero, add_zero]; linarith)
    have h2 : (2 * k : ℝ) = -1 := by linarith
    have h3 : (2 * k : ℤ) = -1 := by exact_mod_cast h2
    omega
  · -- `2 ≤ d`: the value `g 0 + 1` is taken inside the period
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have hmem : g 0 + ((1 : ℤ) : ℝ) ∈ Ioo (g 0) (g 1) := by
      rw [h1]
      constructor <;> push_cast <;> linarith
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Ioo zero_le_one hg.continuousOn hmem
    obtain ⟨k, hk⟩ := hinj s 0 1 hgs
    exact hno s hs.1 hs.2 k hk

variable {B : Type*} [TopologicalSpace B] [T2Space B] {α β : ℝ → B}

/-- **A simple loop inside a simple loop.**  Let `α` and `β` be continuous maps of the line into
a Hausdorff space, of period `1` and injective up to the period.  If the image of `α` lies in
the image of `β`, then `α` is `β` composed with a continuous map `g` of the line which moves by
`ε = 1` or by `ε = -1` over every period: `α` runs once round `β`, forwards or backwards. -/
theorem exists_lift_of_range_subset_range (hα : Continuous α) (hαp : Function.Periodic α 1)
    (hαi : ∀ t t', α t = α t' → ∃ k : ℤ, t' = t + k) (hβ : Continuous β)
    (hβp : Function.Periodic β 1) (hβi : ∀ t t', β t = β t' → ∃ k : ℤ, t' = t + k)
    (h : range α ⊆ range β) :
    ∃ (g : ℝ → ℝ) (ε : ℝ), Continuous g ∧ (ε = 1 ∨ ε = -1) ∧ (∀ t, g (t + 1) = g t + ε) ∧
      ∀ t, β (g t) = α t := by
  -- the loop `β` as a closed embedding of the circle
  let cb : AddCircle (1 : ℝ) → B := hβp.lift
  have hcb : ∀ t : ℝ, cb (t : AddCircle (1 : ℝ)) = β t := fun t => hβp.lift_coe t
  have hcbc : Continuous cb :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.2
      (hβ.congr fun t => (hcb t).symm)
  have hcbi : Function.Injective cb := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with | _ a => ?_
    induction y using QuotientAddGroup.induction_on with | _ b => ?_
    obtain ⟨k, hk⟩ := hβi a b (by simpa [hcb] using hxy)
    have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
    change (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ))
    rw [hk, AddCircle.coe_add, hk0, add_zero]
  have hemb : IsClosedEmbedding cb := hcbc.isClosedEmbedding hcbi
  -- the loop `α` read on this circle, and its lift to the line
  have hrange : ∀ t, ∃ z, cb z = α t := fun t => by
    obtain ⟨s, hs⟩ := h (mem_range_self t)
    exact ⟨(s : AddCircle (1 : ℝ)), (hcb s).trans hs⟩
  choose ψ hψ using hrange
  have hψc : Continuous ψ := hemb.isEmbedding.continuous_iff.2 (hα.congr fun s => (hψ s).symm)
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  obtain ⟨s₀, hs₀⟩ := h (mem_range_self 0)
  obtain ⟨G, ⟨-, hG⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨ψ, hψc⟩ 0 s₀
    (hcbi ((hcb s₀).trans (hs₀.trans (hψ 0).symm)))
  have hGα : ∀ t, β (G t) = α t := fun t => by
    rw [← hcb, ← hψ t]
    exact congrArg cb (congrFun hG t)
  -- over a period the lift moves by an integer, the same for all parameters
  have hstep : ∀ t, ∃ k : ℤ, G (t + 1) = G t + k := fun t =>
    hβi _ _ ((hGα t).trans ((hαp t).symm.trans (hGα (t + 1)).symm))
  choose k hk using hstep
  have hkc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have e : (fun t => G (t + 1) - G t) = (Int.cast : ℤ → ℝ) ∘ k := by
      ext t
      simp [hk t]
    rw [← e]
    fun_prop
  have hd : ∀ t, G (t + 1) = G t + (k 0 : ℤ) := fun t => by
    rw [hk t, PreconnectedSpace.constant inferInstance hkc (x := t) (y := 0)]
  have hinj : ∀ (t t' : ℝ) (m : ℤ), G t = G t' + m → ∃ k : ℤ, t' = t + k := by
    intro t t' m hm
    refine hαi t t' ?_
    rw [← hGα t, ← hGα t', hm]
    simpa using hβp.int_mul m (G t')
  refine ⟨G, (k 0 : ℤ), G.continuous, ?_, hd, hGα⟩
  rcases eq_one_or_eq_neg_one_of_lift G.continuous hinj hd with h1 | h1
  · exact Or.inl (by rw [h1]; norm_num)
  · exact Or.inr (by rw [h1]; norm_num)

/-- A simple loop whose image lies in the image of a second simple loop has the same image. -/
theorem range_eq_of_range_subset_range (hα : Continuous α) (hαp : Function.Periodic α 1)
    (hαi : ∀ t t', α t = α t' → ∃ k : ℤ, t' = t + k) (hβ : Continuous β)
    (hβp : Function.Periodic β 1) (hβi : ∀ t t', β t = β t' → ∃ k : ℤ, t' = t + k)
    (h : range α ⊆ range β) : range α = range β := by
  obtain ⟨g, ε, hg, hε, hstep, hgα⟩ := exists_lift_of_range_subset_range hα hαp hαi hβ hβp hβi h
  refine h.antisymm ?_
  rintro _ ⟨x, rfl⟩
  have h1 : g 1 = g 0 + ε := by simpa using hstep 0
  -- a translate of `x` by an integer lies between `g 0` and `g 1`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x + k ∈ uIcc (g 0) (g 1) := by
    rcases hε with rfl | rfl
    · refine ⟨⌈g 0 - x⌉, ?_⟩
      rw [h1, mem_uIcc]
      exact Or.inl ⟨by linarith [Int.le_ceil (g 0 - x)],
        by linarith [Int.ceil_lt_add_one (g 0 - x)]⟩
    · refine ⟨⌊g 0 - x⌋, ?_⟩
      rw [h1, mem_uIcc]
      exact Or.inr ⟨by linarith [Int.sub_one_lt_floor (g 0 - x)],
        by linarith [Int.floor_le (g 0 - x)]⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := 1) hg.continuousOn hk
  refine ⟨t, ?_⟩
  rw [← hgα t, ht]
  simpa using hβp.int_mul k x

/-- **A simple loop inside a simple loop is freely homotopic to it**, run forwards or backwards:
the straight homotopy from the reparametrisation to the identity. -/
theorem LoopHomotopic.of_range_subset_range (hα : Continuous α) (hαp : Function.Periodic α 1)
    (hαi : ∀ t t', α t = α t' → ∃ k : ℤ, t' = t + k) (hβ : Continuous β)
    (hβp : Function.Periodic β 1) (hβi : ∀ t t', β t = β t' → ∃ k : ℤ, t' = t + k)
    (h : range α ⊆ range β) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic α fun s => β (ε * s) := by
  obtain ⟨g, ε, hg, hε, hstep, hgα⟩ := exists_lift_of_range_subset_range hα hαp hαi hβ hβp hβi h
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hper : Function.Periodic (fun s => β (ε * s)) 1 := by
    intro s
    rcases hε with rfl | rfl
    · simpa using hβp s
    · have e : (-1 : ℝ) * (s + 1) = -1 * s - 1 := by ring
      simp only [e]
      exact hβp.sub_eq _
  have key := LoopHomotopic.comp_reparam (γ' := fun s => β (ε * s)) (hβ.comp (by fun_prop)) hper
    (φ := fun s => ε * g s) (by fun_prop) fun s => by rw [hstep, mul_add, hεε]
  have e : (fun s => β (ε * (ε * g s))) = α := by
    ext s
    rw [← mul_assoc, hεε, one_mul, hgα]
  rw [e] at key
  exact ⟨ε, hε, key⟩

/-! ### Curve systems with isotopic unions -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **A map which carries a curve system onto a curve system matches their curves.**  If a
map `φ` is continuous and injective on the union of the curves of a curve system `γ` and
carries it onto the union of the curves of a curve system `γ'`, then the curves of the two systems
correspond bijectively, the image `φ ∘ γ i` of every curve being freely homotopic to its
partner, run forwards or backwards: it is a second parametrisation of the partner. -/
theorem IsCurveSystem.exists_equiv_loopHomotopic_comp {n n' : ℕ} {γ : Fin n → ℝ → S}
    {γ' : Fin n' → ℝ → S} (hγ : IsCurveSystem γ) (hγ' : IsCurveSystem γ') {φ : S → S}
    (hφ : ContinuousOn φ (⋃ i, range (γ i))) (hφi : InjOn φ (⋃ i, range (γ i)))
    (h : φ '' (⋃ i, range (γ i)) = ⋃ j, range (γ' j)) :
    ∃ (σ : Fin n ≃ Fin n') (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i, LoopHomotopic (φ ∘ γ i) fun s => γ' (σ i) (ε i * s) := by
  have hU : ∀ i t, γ i t ∈ ⋃ i, range (γ i) := fun i t => mem_iUnion.2 ⟨i, mem_range_self t⟩
  have hc : ∀ i, Continuous (φ ∘ γ i) := fun i =>
    hφ.comp_continuous (hγ.contMDiff i).continuous (hU i)
  have hp : ∀ i, Function.Periodic (φ ∘ γ i) 1 := fun i t => congrArg φ (hγ.periodic i t)
  have hi : ∀ i t t', (φ ∘ γ i) t = (φ ∘ γ i) t' → ∃ k : ℤ, t' = t + k := fun i t t' hh =>
    (hγ.eq_imp i i t t' (hφi (hU i t) (hU i t') hh)).2
  have hc' : ∀ j, Continuous (γ' j) := fun j => (hγ'.contMDiff j).continuous
  have hi' : ∀ j t t', γ' j t = γ' j t' → ∃ k : ℤ, t' = t + k := fun j t t' hh =>
    (hγ'.eq_imp j j t t' hh).2
  have hcl : ∀ j, IsClosed (range (γ' j)) := fun j =>
    ((hγ'.periodic j).compact_of_continuous one_ne_zero (hc' j)).isClosed
  have hmem : ∀ i t, φ (γ i t) ∈ ⋃ j, range (γ' j) := fun i t =>
    h ▸ mem_image_of_mem φ (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  -- the image of a curve is connected, so it lies in one curve of the second system
  have hsub : ∀ i, ∃ j, range (φ ∘ γ i) ⊆ range (γ' j) := by
    intro i
    obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 (hmem i 0)
    refine ⟨j₀, ?_⟩
    have hconn : IsPreconnected (range (φ ∘ γ i)) := isPreconnected_range (hc i)
    have hcl' : IsClosed (⋃ j : {j // j ≠ j₀}, range (γ' j)) :=
      isClosed_iUnion_of_finite fun j => hcl j
    have hcov : range (φ ∘ γ i) ⊆ range (γ' j₀) ∪ ⋃ j : {j // j ≠ j₀}, range (γ' j) := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hmem i t)
      by_cases hjj : j = j₀
      · exact Or.inl (hjj ▸ hj)
      · exact Or.inr (mem_iUnion.2 ⟨⟨j, hjj⟩, hj⟩)
    by_contra hnot
    obtain ⟨x, hx, hxn⟩ := not_subset.1 hnot
    have hx' : x ∈ ⋃ j : {j // j ≠ j₀}, range (γ' j) := (hcov hx).resolve_left hxn
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hconn _ _ (hcl j₀) hcl' hcov
      ⟨_, mem_range_self 0, hj₀⟩ ⟨x, hx, hx'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    obtain ⟨t, rfl⟩ := hj
    obtain ⟨t', ht'⟩ := hy
    exact j.2 (hγ'.eq_imp _ _ _ _ ht').1.symm
  choose σ hσ using hsub
  have hσeq : ∀ i, range (φ ∘ γ i) = range (γ' (σ i)) := fun i =>
    range_eq_of_range_subset_range (hc i) (hp i) (hi i) (hc' _) (hγ'.periodic _) (hi' _) (hσ i)
  have hσi : Function.Injective σ := by
    intro i i' hii
    have h1 : (φ ∘ γ i) 0 ∈ range (φ ∘ γ i') := by
      rw [hσeq i', ← hii, ← hσeq i]
      exact mem_range_self 0
    obtain ⟨t, ht⟩ := h1
    exact (hγ.eq_imp i' i t 0 (hφi (hU i' t) (hU i 0) ht)).1.symm
  have hσs : Function.Surjective σ := by
    intro j
    have h1 : γ' j 0 ∈ φ '' ⋃ i, range (γ i) := h ▸ mem_iUnion.2 ⟨j, mem_range_self 0⟩
    obtain ⟨_, hx, hxj⟩ := h1
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨t', ht'⟩ := hσ i (mem_range_self t)
    exact ⟨i, (hγ'.eq_imp (σ i) j t' 0 (ht'.trans hxj)).1⟩
  choose ε hε hH using fun i =>
    LoopHomotopic.of_range_subset_range (hc i) (hp i) (hi i) (hc' _) (hγ'.periodic _) (hi' _)
      (hσ i)
  exact ⟨Equiv.ofBijective σ ⟨hσi, hσs⟩, ε, hε, hH⟩

/-- **The curves of isotopic curve systems correspond.**  If the unions of the curves of two
curve systems of a surface are smoothly isotopic, then the curves of the two systems correspond
bijectively, each curve of the first system being freely homotopic to its partner in the
second, run forwards or backwards: the isotopy moves the curve to its image under the time-one
map, which is a second parametrisation of the partner. -/
theorem IsCurveSystem.exists_equiv_loopHomotopic_of_smoothIsotopic {n n' : ℕ}
    {γ : Fin n → ℝ → S} {γ' : Fin n' → ℝ → S} (hγ : IsCurveSystem γ) (hγ' : IsCurveSystem γ')
    (h : SmoothIsotopic (⋃ i, range (γ i)) (⋃ j, range (γ' j))) :
    ∃ (σ : Fin n ≃ Fin n') (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i, LoopHomotopic (γ i) fun s => γ' (σ i) (ε i * s) := by
  obtain ⟨Φ, hΦ1, hΦ0, hΦ⟩ := h
  have hφc : Continuous fun p : S => (Φ (1, p)).2 :=
    continuous_snd.comp (Φ.continuous.comp (by fun_prop))
  have hφi : Function.Injective fun p : S => (Φ (1, p)).2 := by
    intro p q hpq
    have e : Φ (1, p) = Φ (1, q) := Prod.ext ((hΦ1 (1, p)).trans (hΦ1 (1, q)).symm) hpq
    simpa using Φ.injective e
  obtain ⟨σ, ε, hε, hH⟩ := hγ.exists_equiv_loopHomotopic_comp hγ' hφc.continuousOn hφi.injOn hΦ
  refine ⟨σ, ε, hε, fun i => LoopHomotopic.trans ?_ (hH i)⟩
  -- the isotopy moves the curve to its image under the time-one map
  refine ⟨fun p => (Φ (p.1, γ i p.2)).2, ?_, fun t => ?_, fun t => rfl, fun u t => ?_⟩
  · exact continuous_snd.comp (Φ.continuous.comp
      (continuous_fst.prodMk ((hγ.contMDiff i).continuous.comp continuous_snd)))
  · simp [hΦ0]
  · simp only [hγ.periodic i t]

end Surface
