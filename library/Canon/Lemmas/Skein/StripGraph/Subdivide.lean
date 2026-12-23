/-
Banded graphs with subdivided loops.
-/
import Canon.Lemmas.Skein.StripGraph.CellArcs
import Canon.Lemmas.Skein.StripGraph.StateClass

/-!
# Loops subdivided by a vertex

A loop of a banded graph may be cut by a new vertex, whose disc is the middle of the strip of the
loop; the two outer parts of the strip become two edges, both coloured like the loop.  At the new
vertex, of valence two, a framed state joins the strands straight across, since only one
noncrossing matching pairs two groups.  So a framed state of the subdivided graph with the
diagram of the loop on its first half and the identity on its second half is a state of the
graph itself.

## Main results

* `Skein.StripGraph.exists_subdivision`: the subdivided graph.
* `Skein.StripGraph.admissible_of_subdivision`: its colouring is admissible and even.
* `Skein.StripGraph.isState_of_subdivision`: its framed states are states of the graph.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Skein

/-- The centres of the strands do not change when their numbering is carried over to an equal
number of strands. -/
theorem cableCentre_cast {m n : ℕ} (h : m = n) (k : Fin m) :
    cableCentre n (Fin.cast h k) = cableCentre m k := by
  subst h
  rfl

namespace StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE g : ℕ}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A part of a strip, stretched along the edge, is again a smooth immersed strip. -/
theorem strip_part_smooth (G : StripGraph F nV nE) (e : Fin nE) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 0 < c) (hac : a + c ≤ 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q : ℝ × ℝ => G.strip e (a + c * q.1, q.2))
        (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q : ℝ × ℝ => G.strip e (a + c * q.1, q.2))
          (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  set R := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let ℓ : ℝ × ℝ → ℝ × ℝ := fun q => (a + c * q.1, q.2)
  have hm : MapsTo ℓ R R := fun q hq =>
    ⟨⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩, hq.2⟩
  let Λ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hℓ : ∀ q, HasFDerivAt ℓ Λ q := fun q =>
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).const_mul c).const_add a).prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hℓs : ContDiff ℝ ∞ ℓ :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  refine ⟨(G.contMDiffOn_strip e).comp hℓs.contMDiff.contMDiffOn hm, fun q hq => ?_⟩
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) R q := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) q hq)
  have hg := ((G.contMDiffOn_strip e (ℓ q) (hm hq)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt
  have h1 := hg.comp q (hℓ q).hasMFDerivAt.hasMFDerivWithinAt hm
  rw [show (fun q : ℝ × ℝ => G.strip e (a + c * q.1, q.2)) = G.strip e ∘ ℓ from rfl,
    h1.mfderivWithin huniq]
  intro v w h
  have h2 : Λ v = Λ w := G.mfderivWithin_strip_injective e _ (hm hq) h
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨w₁, w₂⟩ := w
  simp [Λ, hc.ne'] at h2
  exact Prod.ext h2.1 h2.2

omit [IsManifold (𝓡 2) ∞ F] in
/-- The middle of a strip is a closed disc. -/
theorem nonempty_homeomorph_strip_middle (G : StripGraph F nV nE) (e : Fin nE) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Nonempty (G.strip e '' (Icc a b ×ˢ Icc (-1) 1) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  set S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-1) 1
  have hS : S ⊆ Icc 0 1 ×ˢ Icc (-1) 1 := prod_mono (Icc_subset_Icc ha hb) subset_rfl
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let f : S → G.strip e '' S := fun q => ⟨G.strip e q, mem_image_of_mem _ q.2⟩
  have hf : Continuous f :=
    (((G.contMDiffOn_strip e).continuousOn.mono hS).comp_continuous continuous_subtype_val
      fun q => q.2).subtype_mk _
  have hbij : Function.Bijective f := by
    refine ⟨fun q q' h => Subtype.ext (G.strip_injective e e _ (hS q.2) _ (hS q'.2)
      (congrArg Subtype.val h)).2, ?_⟩
    rintro ⟨_, q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, rfl⟩
  obtain ⟨h, -⟩ := exists_homeomorph_rectangle_closedBall hab (show (-1 : ℝ) < 1 by norm_num)
  let ι : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hι : ι '' closedBall 0 1 = closedBall 0 1 := by
    show Complex.orthonormalBasisOneI.repr '' closedBall 0 1 = _
    rw [LinearIsometryEquiv.image_closedBall, map_zero]
  exact ⟨((hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)).symm.trans h).trans
    ((ι.image _).trans (Homeomorph.setCongr hι))⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- **Subdivided loops.**  The loops of a banded graph may be cut by new vertices, whose discs
are the middles of their strips. -/
theorem exists_subdivision (G : StripGraph F nV nE) {loop : Fin g → Fin nE}
    (hinj : Function.Injective loop) (hloop : ∀ i, G.ends (loop i) true = G.ends (loop i) false)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 2) :
    ∃ G₂ : StripGraph F (nV + g) (nE + g),
      (∀ v, G₂.disc (Fin.castAdd g v) = G.disc v) ∧
      (∀ i, G₂.disc (Fin.natAdd nV i) = G.strip (loop i) '' (Icc τ (1 - τ) ×ˢ Icc (-1) 1)) ∧
      (∀ e, e ∉ range loop → (∀ b, G₂.ends (Fin.castAdd g e) b = Fin.castAdd g (G.ends e b)) ∧
        G₂.strip (Fin.castAdd g e) = G.strip e) ∧
      ∀ i, (G₂.ends (Fin.castAdd g (loop i)) false = Fin.castAdd g (G.ends (loop i) false) ∧
        G₂.ends (Fin.castAdd g (loop i)) true = Fin.natAdd nV i ∧
        G₂.strip (Fin.castAdd g (loop i)) = fun q => G.strip (loop i) (τ * q.1, q.2)) ∧
        G₂.ends (Fin.natAdd nE i) false = Fin.natAdd nV i ∧
        G₂.ends (Fin.natAdd nE i) true = Fin.castAdd g (G.ends (loop i) false) ∧
        G₂.strip (Fin.natAdd nE i) = fun q => G.strip (loop i) (1 - τ + τ * q.1, q.2) := by
  classical
  have hchoose : ∀ i (h : ∃ j, loop j = loop i), h.choose = i := fun i h => hinj h.choose_spec
  let base : Fin (nE + g) → Fin nE := Fin.addCases (fun e => e) loop
  let off : Fin (nE + g) → ℝ := Fin.addCases (fun _ => 0) fun _ => 1 - τ
  let len : Fin (nE + g) → ℝ :=
    Fin.addCases (fun e => if ∃ i, loop i = e then τ else 1) fun _ => τ
  let ends : Fin (nE + g) → Bool → Fin (nV + g) := Fin.addCases
    (fun e b => if h : b = true ∧ ∃ i, loop i = e then Fin.natAdd nV h.2.choose
      else Fin.castAdd g (G.ends e b))
    fun i b => if b then Fin.castAdd g (G.ends (loop i) false) else Fin.natAdd nV i
  have hoff : ∀ e, 0 ≤ off e ∧ 0 < len e ∧ off e + len e ≤ 1 := by
    intro e
    induction e using Fin.addCases with
    | left e =>
      simp only [off, len, Fin.addCases_left]
      split_ifs <;> refine ⟨le_rfl, ?_, ?_⟩ <;> linarith
    | right i =>
      simp only [off, len, Fin.addCases_right]
      exact ⟨by linarith, hτ, by linarith⟩
  let strip : Fin (nE + g) → ℝ × ℝ → F := fun e q =>
    G.strip (base e) (off e + len e * q.1, q.2)
  have hmem : ∀ e, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (off e + len e * q.1, q.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun e q hq =>
    ⟨⟨by nlinarith [hoff e, hq.1.1], by nlinarith [hoff e, hq.1.2]⟩, hq.2⟩
  let disc : Fin (nV + g) → Set F :=
    Fin.addCases G.disc fun i => G.strip (loop i) '' (Icc τ (1 - τ) ×ˢ Icc (-1) 1)
  have hsI : Icc τ (1 - τ) ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (Icc_subset_Icc hτ.le (by linarith)) subset_rfl
  -- an old disc meets only the outer ends of the strips
  have hold : ∀ e v, strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ disc (Fin.castAdd g v) =
      {x | ∃ b, ends e b = Fin.castAdd g v ∧
        ∃ s ∈ Icc (-1 : ℝ) 1, strip e (if b then 1 else 0, s) = x} := by
    intro e v
    simp only [disc, Fin.addCases_left]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨q, hq, rfl⟩, hx⟩
      obtain ⟨b, hb, hbt⟩ := G.exists_end_of_strip_mem_disc (hmem e q hq) hx
      simp only at hbt
      obtain ⟨h0, hlen, h1⟩ := hoff e
      have hq1 : q.1 = (if b then 1 else 0 : ℝ) ∧ ends e b = Fin.castAdd g v := by
        revert hbt hb h0 hlen h1
        induction e using Fin.addCases with
        | left e =>
          simp only [base, off, len, ends, Fin.addCases_left]
          intro hb hbt h0 hlen h1
          by_cases he : ∃ i, loop i = e
          · rw [if_pos he] at hbt
            have hbf : b = false := by
              cases b with
              | false => rfl
              | true => exfalso; simp at hbt; nlinarith [hq.1.2]
            subst hbf
            refine ⟨?_, by simp [hb]⟩
            simpa [hτ.ne'] using hbt
          · rw [if_neg he] at hbt
            exact ⟨by simpa using hbt, by simp [he, hb]⟩
        | right i =>
          simp only [base, off, len, ends, Fin.addCases_right]
          intro hb hbt h0 hlen h1
          have hbt' : b = true := by
            cases b with
            | true => rfl
            | false => exfalso; simp at hbt; nlinarith [hq.1.1]
          subst hbt'
          refine ⟨?_, by rw [if_pos rfl, ← hloop i, hb]⟩
          simp at hbt ⊢
          nlinarith
      exact ⟨b, hq1.2, q.2, hq.2, by rw [← hq1.1]⟩
    · rintro _ ⟨b, hb, s, hs, rfl⟩
      refine ⟨mem_image_of_mem _ ⟨by cases b <;> simp, hs⟩, ?_⟩
      revert hb
      induction e using Fin.addCases with
      | left e =>
        simp only [strip, base, off, len, ends, Fin.addCases_left]
        intro hb
        by_cases he : b = true ∧ ∃ i, loop i = e
        · rw [dif_pos he] at hb
          exact absurd (congrArg Fin.val hb) (by simp; omega)
        · rw [dif_neg he, Fin.castAdd_inj] at hb
          subst hb
          convert G.strip_end_mem_disc e b hs using 3
          cases b
          · simp
          · simp [show ¬∃ i, loop i = e from fun h => he ⟨rfl, h⟩]
      | right i =>
        simp only [strip, base, off, len, ends, Fin.addCases_right]
        intro hb
        cases b
        · exact absurd (congrArg Fin.val hb) (by simp; omega)
        · rw [if_pos rfl, Fin.castAdd_inj] at hb
          subst hb
          rw [← hloop i]
          convert G.strip_end_mem_disc (loop i) true hs using 3
          simp
  -- a new disc meets the inner ends of the two halves of its loop
  have hnew : ∀ e i, strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ disc (Fin.natAdd nV i) =
      {x | ∃ b, ends e b = Fin.natAdd nV i ∧
        ∃ s ∈ Icc (-1 : ℝ) 1, strip e (if b then 1 else 0, s) = x} := by
    intro e i
    simp only [disc, Fin.addCases_right]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨q, hq, rfl⟩, q', hq', he⟩
      obtain ⟨hb, hqq⟩ := G.strip_injective _ _ q' (hsI hq') _ (hmem e q hq) he
      have h1 : q'.1 = off e + len e * q.1 := congrArg Prod.fst hqq
      have hrange : ∃ b : Bool, q.1 = (if b then 1 else 0 : ℝ) ∧ ends e b = Fin.natAdd nV i := by
        revert hb h1
        induction e using Fin.addCases with
        | left e =>
          simp only [base, off, len, ends, Fin.addCases_left]
          intro hb h1
          subst hb
          have he' : ∃ j, loop j = loop i := ⟨i, rfl⟩
          rw [if_pos he'] at h1
          refine ⟨true, by simp; nlinarith [hq'.1.1, hq.1.2], ?_⟩
          rw [dif_pos ⟨rfl, he'⟩, hchoose]
        | right j =>
          simp only [base, off, len, ends, Fin.addCases_right]
          intro hb h1
          obtain rfl := hinj hb
          exact ⟨false, by simp; nlinarith [hq'.1.2, hq.1.1], by simp⟩
      obtain ⟨b, hqb, hbe⟩ := hrange
      exact ⟨b, hbe, q.2, hq.2, by rw [← hqb]⟩
    · rintro _ ⟨b, hb, s, hs, rfl⟩
      refine ⟨mem_image_of_mem _ ⟨by cases b <;> simp, hs⟩, ?_⟩
      revert hb
      induction e using Fin.addCases with
      | left e =>
        simp only [strip, base, off, len, ends, Fin.addCases_left]
        intro hb
        by_cases he : b = true ∧ ∃ j, loop j = e
        · rw [dif_pos he, Fin.natAdd_inj] at hb
          obtain ⟨rfl, h⟩ := he
          subst hb
          exact ⟨(τ, s), ⟨⟨le_rfl, by linarith⟩, hs⟩,
            by rw [if_pos h, h.choose_spec]; simp⟩
        · rw [dif_neg he] at hb
          exact absurd (congrArg Fin.val hb) (by simp; omega)
      | right j =>
        simp only [strip, base, off, len, ends, Fin.addCases_right]
        intro hb
        cases b
        · rw [if_neg (by simp), Fin.natAdd_inj] at hb
          subst hb
          exact ⟨(1 - τ, s), ⟨⟨by linarith, le_rfl⟩, hs⟩, by simp⟩
        · exact absurd (congrArg Fin.val hb) (by simp; omega)
  refine ⟨{
    ends := ends
    disc := disc
    strip := strip
    valence_le := fun v => ?_
    disc_homeomorph := fun v => ?_
    disjoint_disc := fun v w hvw => ?_
    contMDiffOn_strip := fun e =>
      (G.strip_part_smooth (base e) (hoff e).1 (hoff e).2.1 (hoff e).2.2).1
    mfderivWithin_strip_injective := fun e =>
      (G.strip_part_smooth (base e) (hoff e).1 (hoff e).2.1 (hoff e).2.2).2
    strip_injective := fun e e' q hq q' hq' h => ?_
    strip_inter_disc := fun e v => ?_ }, ?_, ?_, ?_, ?_⟩
  · induction v using Fin.addCases with
    | left v =>
      refine le_trans (Finset.card_le_card_of_injOn (t := G.halfEdges v)
        (fun h => (base h.1, h.2)) ?_ ?_) (G.valence_le v)
      · rintro ⟨e, b⟩ hh
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hh
        simp only [halfEdges, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
        revert hh
        induction e using Fin.addCases with
        | left e =>
          simp only [ends, base, Fin.addCases_left]
          intro hh
          split_ifs at hh with he
          · exact absurd (congrArg Fin.val hh) (by simp; omega)
          · exact Fin.castAdd_injective _ _ hh
        | right i =>
          simp only [ends, base, Fin.addCases_right]
          intro hh
          cases b
          · exact absurd (congrArg Fin.val hh) (by simp; omega)
          · rw [hloop]; simpa using hh
      · rintro ⟨e, b⟩ hh ⟨e', b'⟩ hh' heq
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hh hh'
        simp only [Prod.mk.injEq] at heq
        obtain ⟨heq, rfl⟩ := heq
        revert hh hh' heq
        induction e using Fin.addCases with
        | left e =>
          induction e' using Fin.addCases with
          | left e' =>
            simp only [base, Fin.addCases_left]
            intro _ he _
            rw [he]
          | right i =>
            simp only [ends, base, Fin.addCases_left, Fin.addCases_right]
            intro hh he hh'
            subst he
            cases b
            · exact absurd (congrArg Fin.val hh') (by simp; omega)
            · rw [dif_pos ⟨rfl, i, rfl⟩] at hh
              exact absurd (congrArg Fin.val hh) (by simp; omega)
        | right i =>
          induction e' using Fin.addCases with
          | left e' =>
            simp only [ends, base, Fin.addCases_left, Fin.addCases_right]
            intro hh he hh'
            subst he
            cases b
            · exact absurd (congrArg Fin.val hh) (by simp; omega)
            · rw [dif_pos ⟨rfl, i, rfl⟩] at hh'
              exact absurd (congrArg Fin.val hh') (by simp; omega)
          | right j =>
            simp only [base, Fin.addCases_right]
            intro _ he _
            rw [hinj he]
    | right i =>
      refine le_trans (Finset.card_le_card (t := {(Fin.castAdd g (loop i), true),
        (Fin.natAdd nE i, false)}) ?_) (Finset.card_le_two.trans (by norm_num))
      rintro ⟨e, b⟩ hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      revert hh
      induction e using Fin.addCases with
      | left e =>
        simp only [ends, Fin.addCases_left]
        intro hh
        split_ifs at hh with he
        · rw [Fin.natAdd_inj] at hh
          exact Or.inl ⟨by rw [← hh, he.2.choose_spec], he.1⟩
        · exact absurd (congrArg Fin.val hh) (by simp; omega)
      | right j =>
        simp only [ends, Fin.addCases_right]
        intro hh
        cases b
        · exact Or.inr ⟨congrArg _ (by simpa [Fin.natAdd_inj] using hh), rfl⟩
        · exact absurd (congrArg Fin.val hh) (by simp; omega)
  · induction v using Fin.addCases with
    | left v =>
      rw [show disc (Fin.castAdd g v) = G.disc v from Fin.addCases_left v]
      exact G.disc_homeomorph v
    | right i =>
      rw [show disc (Fin.natAdd nV i) = G.strip (loop i) '' (Icc τ (1 - τ) ×ˢ Icc (-1) 1) from
        Fin.addCases_right i]
      refine G.nonempty_homeomorph_strip_middle _ hτ.le ?_ ?_ <;> linarith
  · have hmix : ∀ v i, Disjoint (G.disc v)
        (G.strip (loop i) '' (Icc τ (1 - τ) ×ˢ Icc (-1) 1)) := fun v i => by
      rw [Set.disjoint_right]
      rintro _ ⟨q, hq, rfl⟩ hqv
      obtain ⟨b, -, hb⟩ := G.exists_end_of_strip_mem_disc (hsI hq) hqv
      cases b <;> simp at hb <;> linarith [hq.1.1, hq.1.2]
    revert hvw
    induction v using Fin.addCases with
    | left v =>
      induction w using Fin.addCases with
      | left w => simpa [disc] using G.disjoint_disc v w
      | right j => intro _; simpa [disc] using hmix v j
    | right i =>
      induction w using Fin.addCases with
      | left w => intro _; simpa [disc] using (hmix w i).symm
      | right j =>
        intro hij
        simp only [disc, Fin.addCases_right]
        rw [Set.disjoint_left]
        rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
        exact hij (congrArg _ (hinj (G.strip_injective _ _ q' (hsI hq') q (hsI hq) he).1).symm)
  · obtain ⟨hbase, hqq⟩ := G.strip_injective _ _ _ (hmem e q hq) _ (hmem e' q' hq') h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hqq
    simp only at h1 h2
    have he : e = e' := by
      revert hbase h1
      induction e using Fin.addCases with
      | left a =>
        induction e' using Fin.addCases with
        | left a' =>
          simp only [base, Fin.addCases_left]
          intro hb _
          rw [hb]
        | right j =>
          simp only [base, off, len, Fin.addCases_left, Fin.addCases_right]
          intro hb h1
          rw [if_pos ⟨j, hb.symm⟩] at h1
          nlinarith [hq.1.2, hq'.1.1]
      | right i =>
        induction e' using Fin.addCases with
        | left a' =>
          simp only [base, off, len, Fin.addCases_left, Fin.addCases_right]
          intro hb h1
          rw [if_pos ⟨i, hb⟩] at h1
          nlinarith [hq.1.1, hq'.1.2]
        | right j =>
          simp only [base, Fin.addCases_right]
          intro hb _
          rw [hinj hb]
    subst he
    exact ⟨rfl, Prod.ext (mul_left_cancel₀ (hoff e).2.1.ne' (by linarith)) h2⟩
  · induction v using Fin.addCases with
    | left v => exact hold e v
    | right i => exact hnew e i
  · intro v; simp [disc]
  · intro i; simp [disc]
  · intro e he
    have he' : ¬∃ i, loop i = e := he
    refine ⟨fun b => by simp [ends, he'], funext fun q => ?_⟩
    simp [strip, base, off, len, he']
  · intro i
    have he' : ∃ j, loop j = loop i := ⟨i, rfl⟩
    refine ⟨⟨by simp [ends], ?_, funext fun q => ?_⟩, by simp [ends], by simp [ends],
      funext fun q => ?_⟩
    · simp only [ends, Fin.addCases_left]
      rw [dif_pos ⟨trivial, he'⟩, hchoose]
    · simp [strip, base, off, len]
    · simp [strip, base, off, len]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The half-edges of a subdivided graph at an old vertex correspond to those of the graph. -/
theorem exists_halfEdges_map_of_subdivision {G : StripGraph F nV nE}
    {G₂ : StripGraph F (nV + g) (nE + g)} {loop : Fin g → Fin nE} {τ : ℝ}
    (hloop : ∀ i, G.ends (loop i) true = G.ends (loop i) false)
    (h₀ : ∀ e, e ∉ range loop → (∀ b, G₂.ends (Fin.castAdd g e) b = Fin.castAdd g (G.ends e b)) ∧
      G₂.strip (Fin.castAdd g e) = G.strip e)
    (h₁ : ∀ i, (G₂.ends (Fin.castAdd g (loop i)) false = Fin.castAdd g (G.ends (loop i) false) ∧
      G₂.ends (Fin.castAdd g (loop i)) true = Fin.natAdd nV i ∧
      G₂.strip (Fin.castAdd g (loop i)) = fun q => G.strip (loop i) (τ * q.1, q.2)) ∧
      G₂.ends (Fin.natAdd nE i) false = Fin.natAdd nV i ∧
      G₂.ends (Fin.natAdd nE i) true = Fin.castAdd g (G.ends (loop i) false) ∧
      G₂.strip (Fin.natAdd nE i) = fun q => G.strip (loop i) (1 - τ + τ * q.1, q.2))
    {colour : Fin nE → ℕ} {colour₂ : Fin (nE + g) → ℕ}
    (hl : ∀ e, colour₂ (Fin.castAdd g e) = colour e)
    (hr : ∀ i, colour₂ (Fin.natAdd nE i) = colour (loop i)) :
    ∃ Ψ : Fin nE × Bool → Fin (nE + g) × Bool, Function.Injective Ψ ∧
      (∀ h, (Ψ h).2 = h.2 ∧ colour₂ (Ψ h).1 = colour h.1) ∧
      (∀ h s, G₂.strip (Ψ h).1 (if h.2 then 1 else 0, s) =
        G.strip h.1 (if h.2 then 1 else 0, s)) ∧
      (∀ v, G₂.halfEdges (Fin.castAdd g v) = (G.halfEdges v).image Ψ) ∧
      ∀ i, G₂.halfEdges (Fin.natAdd nV i) =
        {(Fin.castAdd g (loop i), true), (Fin.natAdd nE i, false)} := by
  classical
  have hinj : Function.Injective loop := fun i j hij => by
    have hq : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by simp
    have hs : G₂.strip (Fin.natAdd nE i) (0, 0) = G₂.strip (Fin.natAdd nE j) (0, 0) := by
      rw [(h₁ i).2.2.2, (h₁ j).2.2.2, hij]
    exact Fin.natAdd_injective _ _ (G₂.strip_injective _ _ _ hq _ hq hs).1
  let Ψ : Fin nE × Bool → Fin (nE + g) × Bool := fun h =>
    if hh : h.2 = true ∧ ∃ i, loop i = h.1 then (Fin.natAdd nE hh.2.choose, true)
    else (Fin.castAdd g h.1, h.2)
  have hΨt : ∀ i, Ψ (loop i, true) = (Fin.natAdd nE i, true) := fun i => by
    have hex : ∃ j, loop j = loop i := ⟨i, rfl⟩
    simp only [Ψ]
    rw [dif_pos ⟨trivial, hex⟩, hinj hex.choose_spec]
  have hsnd : ∀ h, (Ψ h).2 = h.2 := fun h => by
    simp only [Ψ]
    split_ifs with hh
    · exact hh.1.symm
    · rfl
  have hends : ∀ h, G₂.ends (Ψ h).1 (Ψ h).2 = Fin.castAdd g (G.ends h.1 h.2) := by
    rintro ⟨e, b⟩
    by_cases he : e ∈ range loop
    · obtain ⟨i, rfl⟩ := he
      cases b with
      | false =>
        rw [show Ψ (loop i, false) = (Fin.castAdd g (loop i), false) from dif_neg (by simp)]
        exact (h₁ i).1.1
      | true => rw [hΨt, (h₁ i).2.2.1, hloop]
    · rw [show Ψ (e, b) = (Fin.castAdd g e, b) from dif_neg fun hh => he hh.2]
      exact (h₀ e he).1 b
  refine ⟨Ψ, ?_, fun h => ⟨hsnd h, ?_⟩, fun h s => ?_, fun v => ?_, fun i => ?_⟩
  · rintro ⟨e, b⟩ ⟨e', b'⟩ h
    obtain rfl : b = b' := (hsnd (e, b)).symm.trans ((congrArg Prod.snd h).trans (hsnd (e', b')))
    simp only [Ψ] at h
    split_ifs at h with h1 h2 h2
    · rw [Prod.mk.injEq, Fin.natAdd_inj] at h
      exact Prod.ext (h1.2.choose_spec.symm.trans ((congrArg loop h.1).trans h2.2.choose_spec))
        rfl
    · exact absurd (congrArg (fun p => (p.1 : ℕ)) h) (by simp; omega)
    · exact absurd (congrArg (fun p => (p.1 : ℕ)) h) (by simp; omega)
    · rw [Fin.castAdd_injective _ _ (Prod.mk.inj h).1]
  · simp only [Ψ]
    split_ifs with hh
    · rw [hr, hh.2.choose_spec]
    · exact hl _
  · obtain ⟨e, b⟩ := h
    by_cases he : e ∈ range loop
    · obtain ⟨i, rfl⟩ := he
      cases b with
      | false =>
        rw [show Ψ (loop i, false) = (Fin.castAdd g (loop i), false) from dif_neg (by simp),
          (h₁ i).1.2.2]
        simp
      | true =>
        rw [hΨt, (h₁ i).2.2.2]
        simp
    · rw [show Ψ (e, b) = (Fin.castAdd g e, b) from dif_neg fun hh => he hh.2, (h₀ e he).2]
  · ext ⟨e₂, b⟩
    simp only [halfEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hh
      revert hh
      induction e₂ using Fin.addCases with
      | left e =>
        intro hh
        by_cases he : b = true ∧ ∃ i, loop i = e
        · obtain ⟨rfl, i, rfl⟩ := he
          rw [(h₁ i).1.2.1] at hh
          exact absurd (congrArg Fin.val hh) (by simp; omega)
        · have hΨ : Ψ (e, b) = (Fin.castAdd g e, b) := dif_neg he
          refine ⟨(e, b), Fin.castAdd_injective _ g ?_, hΨ⟩
          rw [← hends, hΨ]
          exact hh
      | right i =>
        intro hh
        cases b with
        | false =>
          rw [(h₁ i).2.1] at hh
          exact absurd (congrArg Fin.val hh) (by simp; omega)
        | true =>
          rw [(h₁ i).2.2.1, ← hloop] at hh
          exact ⟨(loop i, true), Fin.castAdd_injective _ g hh, hΨt i⟩
    · rintro ⟨h, hh, heq⟩
      have h1 := hends h
      rw [heq, hh] at h1
      exact h1
  · ext ⟨e₂, b⟩
    simp only [halfEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hh
      revert hh
      induction e₂ using Fin.addCases with
      | left e =>
        intro hh
        by_cases he : e ∈ range loop
        · obtain ⟨j, rfl⟩ := he
          cases b with
          | false =>
            rw [(h₁ j).1.1] at hh
            exact absurd (congrArg Fin.val hh) (by simp; omega)
          | true =>
            rw [(h₁ j).1.2.1, Fin.natAdd_inj] at hh
            exact Or.inl ⟨by rw [hh], rfl⟩
        · rw [(h₀ e he).1 b] at hh
          exact absurd (congrArg Fin.val hh) (by simp; omega)
      | right j =>
        intro hh
        cases b with
        | false =>
          rw [(h₁ j).2.1, Fin.natAdd_inj] at hh
          exact Or.inr ⟨by rw [hh], rfl⟩
        | true =>
          rw [(h₁ j).2.2.1] at hh
          exact absurd (congrArg Fin.val hh) (by simp; omega)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (h₁ i).1.2.1
      · exact (h₁ i).2.1

/-- In a cell, the component of a framed state through two marked points is an arc between
them. -/
theorem isArc_component_of_isState {G : StripGraph F nV nE}
    {colour : Fin nE → ℕ} {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
    (hC : G.IsState colour D C) {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (k : Fin nV ⊕ Fin nE) (x : F) {a b : F}
    (hab : a ≠ b)
    (hcomp : connectedComponentIn
        (C ∩ k.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) x ∩
          k.elim (G.vertexPoints colour) (fun e => range (G.diagramPoint colour e)) = {a, b}) :
    Jordan.IsArc (connectedComponentIn
      (C ∩ k.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) x) a b := by
  obtain ⟨n, γ, hγ, hγp, hγi, hγC⟩ := exists_loops_of_framedLink hL
  refine isArc_component_of_cells hγ hγp hγi hγC ?_ finite_marked
    (subset_iUnion_cells_of_isState hC) (marked_subset_of_isState hC)
    (inter_cells_subset_of_isState hC) (fun k p hp => exists_other_cell k hp)
    (exists_pair_of_isState hC) hab hcomp
  rintro (u | e)
  · obtain ⟨ψ, h1, -, h3, -⟩ := G.exists_disc_param u
    show IsClosed (G.disc u)
    rw [← h3]
    exact ((isCompact_closedBall _ _).image_of_continuousOn h1).isClosed
  · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (G.contMDiffOn_strip e).continuousOn).isClosed

section States

variable {G : StripGraph F nV nE} {G₂ : StripGraph F (nV + g) (nE + g)} {loop : Fin g → Fin nE}
  {τ : ℝ} (hloop : ∀ i, G.ends (loop i) true = G.ends (loop i) false)
  (hd₀ : ∀ v, G₂.disc (Fin.castAdd g v) = G.disc v)
  (hd₁ : ∀ i, G₂.disc (Fin.natAdd nV i) = G.strip (loop i) '' (Icc τ (1 - τ) ×ˢ Icc (-1) 1))
  (h₀ : ∀ e, e ∉ range loop → (∀ b, G₂.ends (Fin.castAdd g e) b = Fin.castAdd g (G.ends e b)) ∧
    G₂.strip (Fin.castAdd g e) = G.strip e)
  (h₁ : ∀ i, (G₂.ends (Fin.castAdd g (loop i)) false = Fin.castAdd g (G.ends (loop i) false) ∧
    G₂.ends (Fin.castAdd g (loop i)) true = Fin.natAdd nV i ∧
    G₂.strip (Fin.castAdd g (loop i)) = fun q => G.strip (loop i) (τ * q.1, q.2)) ∧
    G₂.ends (Fin.natAdd nE i) false = Fin.natAdd nV i ∧
    G₂.ends (Fin.natAdd nE i) true = Fin.castAdd g (G.ends (loop i) false) ∧
    G₂.strip (Fin.natAdd nE i) = fun q => G.strip (loop i) (1 - τ + τ * q.1, q.2))
  {colour : Fin nE → ℕ} {colour₂ : Fin (nE + g) → ℕ}
  (hl : ∀ e, colour₂ (Fin.castAdd g e) = colour e)
  (hr : ∀ i, colour₂ (Fin.natAdd nE i) = colour (loop i))

include hloop h₀ h₁ hl hr

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The colouring of a subdivided graph is admissible and even. -/
theorem admissible_of_subdivision
    (hadm : ∀ v, ∀ h ∈ G.halfEdges v, 2 * colour h.1 ≤ ∑ h2 ∈ G.halfEdges v, colour h2.1)
    (heven : ∀ v, Even (∑ h ∈ G.halfEdges v, colour h.1)) :
    (∀ v, ∀ h ∈ G₂.halfEdges v, 2 * colour₂ h.1 ≤ ∑ h2 ∈ G₂.halfEdges v, colour₂ h2.1) ∧
      ∀ v, Even (∑ h ∈ G₂.halfEdges v, colour₂ h.1) := by
  classical
  obtain ⟨Ψ, hΨi, hΨc, -, hΨv, hΨn⟩ :=
    exists_halfEdges_map_of_subdivision hloop h₀ h₁ hl hr
  have hsum : ∀ v, ∑ h ∈ G₂.halfEdges (Fin.castAdd g v), colour₂ h.1 =
      ∑ h ∈ G.halfEdges v, colour h.1 := fun v => by
    rw [hΨv, Finset.sum_image hΨi.injOn]
    exact Finset.sum_congr rfl fun h _ => (hΨc h).2
  have hsum' : ∀ i, ∑ h ∈ G₂.halfEdges (Fin.natAdd nV i), colour₂ h.1 =
      colour (loop i) + colour (loop i) := fun i => by
    rw [hΨn, Finset.sum_pair (by simp), hl, hr]
  refine ⟨fun v => ?_, fun v => ?_⟩
  · induction v using Fin.addCases with
    | left v =>
      intro h hh
      rw [hsum]
      rw [hΨv, Finset.mem_image] at hh
      obtain ⟨h', hh', rfl⟩ := hh
      rw [(hΨc h').2]
      exact hadm v h' hh'
    | right i =>
      intro h hh
      rw [hsum']
      rw [hΨn, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> simp only [hl, hr] <;> omega
  · induction v using Fin.addCases with
    | left v => rw [hsum]; exact heven v
    | right i => rw [hsum']; exact ⟨_, rfl⟩

include hd₀ hd₁

omit hd₀ in
/-- In the disc at the middle of a loop, a framed state joins the strands straight across. -/
theorem component_inter_middle (hτ : 0 < τ) (hτ' : τ < 1 / 2)
    {D₂ : ∀ e, TemperleyLiebB.Diagram (colour₂ e) (colour₂ e)} {C : Set F}
    (hC : G₂.IsState colour₂ D₂ C) {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (i : Fin g) (k₀ : Fin (colour (loop i))) :
    connectedComponentIn (C ∩ G₂.disc (Fin.natAdd nV i))
        (G₂.endPoint colour₂ (Fin.castAdd g (loop i)) true (Fin.cast (hl (loop i)).symm k₀)) ∩
      G₂.vertexPoints colour₂ (Fin.natAdd nV i) =
      {G₂.endPoint colour₂ (Fin.castAdd g (loop i)) true (Fin.cast (hl (loop i)).symm k₀),
        G₂.endPoint colour₂ (Fin.natAdd nE i) false (Fin.cast (hr i).symm k₀)} := by
  classical
  obtain ⟨Ψ, -, -, -, -, hΨn⟩ := exists_halfEdges_map_of_subdivision hloop h₀ h₁ hl hr
  have hI : Icc τ (1 - τ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hτ.le (by linarith)
  have hc : ∀ {n : ℕ} (k : Fin n), cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  obtain ⟨⟨-, -, hsL⟩, -, -, hsR⟩ := h₁ i
  set eL := Fin.castAdd g (loop i)
  set eR := Fin.natAdd nE i
  set w := Fin.natAdd nV i
  let cL : Fin (colour (loop i)) → Fin (colour₂ eL) := Fin.cast (hl (loop i)).symm
  let cR : Fin (colour (loop i)) → Fin (colour₂ eR) := Fin.cast (hr i).symm
  have hcL : Function.Surjective cL := fun k => ⟨Fin.cast (hl (loop i)) k, by simp [cL]⟩
  have hcR : Function.Surjective cR := fun k => ⟨Fin.cast (hr i) k, by simp [cR]⟩
  have hpt : ∀ k, G₂.endPoint colour₂ eL true (cL k) = G.strip (loop i) (τ, cableCentre _ k) ∧
      G₂.endPoint colour₂ eR false (cR k) = G.strip (loop i) (1 - τ, cableCentre _ k) :=
    fun k => by simp [endPoint, hsL, hsR, cL, cR, cableCentre_cast]
  obtain ⟨ψ, hψ, hψi, hψim, hψd⟩ := G₂.exists_disc_param w
  obtain ⟨u, hu, hkinj, hcon, -⟩ := G₂.exists_vertex_key colour₂ hψ hψi hψim hψd
  have hnorm := G₂.norm_endPoint_eq_one colour₂ hψim hψd
  obtain ⟨f, hff, hf1, hf2, hfc⟩ :=
    exists_partner hC hL hψ hψi hψim.superset hnorm hu (fun _ => rfl) hkinj
  have hΨw : G₂.halfEdges w = {(eL, true), (eR, false)} := hΨn i
  have hLw : (eL, true) ∈ G₂.halfEdges w := by simp [hΨw]
  have hRw : (eR, false) ∈ G₂.halfEdges w := by simp [hΨw]
  let iL : Fin (colour (loop i)) → Σ h : G₂.halfEdges w, Fin (colour₂ h.1.1) := fun k =>
    ⟨⟨(eL, true), hLw⟩, cL k⟩
  let iR : Fin (colour (loop i)) → Σ h : G₂.halfEdges w, Fin (colour₂ h.1.1) := fun k =>
    ⟨⟨(eR, false), hRw⟩, cR k⟩
  have hall : ∀ j : Σ h : G₂.halfEdges w, Fin (colour₂ h.1.1),
      ∃ k, j = iL k ∨ j = iR k := by
    rintro ⟨⟨h, hh⟩, k⟩
    have hh' : h = (eL, true) ∨ h = (eR, false) := by simpa [hΨw] using hh
    rcases hh' with rfl | rfl
    · obtain ⟨k', rfl⟩ := hcL k
      exact ⟨k', Or.inl rfl⟩
    · obtain ⟨k', rfl⟩ := hcR k
      exact ⟨k', Or.inr rfl⟩
  have hacross : ∀ k, f (iL k) = iR k ∧ f (iR k) = iL k := by
    let sw : (Σ h : G₂.halfEdges w, Fin (colour₂ h.1.1)) →
        Σ h : G₂.halfEdges w, Fin (colour₂ h.1.1) := fun j =>
      if j.1.1.2 = true then
        iR (hall j).choose else iL (hall j).choose
    have hsw : ∀ k, sw (iL k) = iR k ∧ sw (iR k) = iL k := by
      intro k
      have hL' : (hall (iL k)).choose = k := by
        rcases (hall (iL k)).choose_spec with h | h
        · exact (Fin.ext (congrArg (fun j => (j.2 : ℕ)) h)).symm
        · simp [iL, iR] at h
      have hR' : (hall (iR k)).choose = k := by
        rcases (hall (iR k)).choose_spec with h | h
        · simp [iL, iR] at h
        · exact (Fin.ext (congrArg (fun j => (j.2 : ℕ)) h)).symm
      constructor
      · simp only [sw]
        rw [if_pos (by simp [iL]), hL']
      · simp only [sw]
        rw [if_neg (by simp [iR]), hR']
    have hswsw : ∀ j, sw (sw j) = j := fun j => by
      obtain ⟨k, rfl | rfl⟩ := hall j
      · rw [(hsw k).1, (hsw k).2]
      · rw [(hsw k).2, (hsw k).1]
    have hswg : ∀ j, (sw j).1 ≠ j.1 := fun j => by
      obtain ⟨k, rfl | rfl⟩ := hall j
      · rw [(hsw k).1]; simp [iL, iR]
      · rw [(hsw k).2]; simp [iL, iR]
    -- straight segments show that this matching is unlinked
    have hline : ∀ j, ∃ k, j = iL k ∧ sw j = iR k ∨ j = iR k ∧ sw j = iL k := fun j => by
      obtain ⟨k, rfl | rfl⟩ := hall j
      · exact ⟨k, Or.inl ⟨rfl, (hsw k).1⟩⟩
      · exact ⟨k, Or.inr ⟨rfl, (hsw k).2⟩⟩
    have hsub : ∀ (T : ℝ) (k : Fin (colour (loop i))), T ∈ Icc τ (1 - τ) →
        G.strip (loop i) (T, cableCentre _ k) ∈ ψ '' closedBall 0 1 := fun T k hT => by
      rw [hψim, hd₁]
      exact mem_image_of_mem _ ⟨hT, hc k⟩
    let seg : Fin (colour (loop i)) → Set ℂ := fun k => Function.invFunOn ψ (closedBall 0 1) ''
      ((fun T => G.strip (loop i) (T, cableCentre _ k)) '' Icc τ (1 - τ))
    have hsegp : ∀ k, IsPathConnected (seg k) := fun k => by
      refine (((convex_Icc τ (1 - τ)).isPathConnected
        (nonempty_Icc.2 (by linarith))).image' ?_).image' ?_
      · exact (G.contMDiffOn_strip _).continuousOn.comp (by fun_prop) fun T hT =>
          ⟨hI hT, hc k⟩
      · exact (Jordan.continuousOn_invFunOn (isCompact_closedBall 0 1) hψ hψi).mono
          (image_subset_iff.2 fun T hT => hsub T k hT)
    have hswnc : ∀ a c, c ≠ a → c ≠ sw a → 0 <
        ((u * Function.invFunOn ψ (closedBall 0 1)
            (G₂.endPoint colour₂ c.1.1.1 c.1.1.2 c.2)).arg -
          (u * Function.invFunOn ψ (closedBall 0 1)
            (G₂.endPoint colour₂ a.1.1.1 a.1.1.2 a.2)).arg) *
        ((u * Function.invFunOn ψ (closedBall 0 1)
            (G₂.endPoint colour₂ c.1.1.1 c.1.1.2 c.2)).arg -
          (u * Function.invFunOn ψ (closedBall 0 1)
            (G₂.endPoint colour₂ (sw a).1.1.1 (sw a).1.1.2 (sw a).2)).arg) *
        (((u * Function.invFunOn ψ (closedBall 0 1)
            (G₂.endPoint colour₂ (sw c).1.1.1 (sw c).1.1.2 (sw c).2)).arg -
          (u * Function.invFunOn ψ (closedBall 0 1)
            (G₂.endPoint colour₂ a.1.1.1 a.1.1.2 a.2)).arg) *
        ((u * Function.invFunOn ψ (closedBall 0 1)
            (G₂.endPoint colour₂ (sw c).1.1.1 (sw c).1.1.2 (sw c).2)).arg -
          (u * Function.invFunOn ψ (closedBall 0 1)
            (G₂.endPoint colour₂ (sw a).1.1.1 (sw a).1.1.2 (sw a).2)).arg)) := by
      intro a c hca hcsa
      have hca' : sw c ≠ a := fun he => hcsa (by rw [← he, hswsw])
      have hcsa' : sw c ≠ sw a := fun he => hca (by rw [← hswsw c, he, hswsw])
      refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) (Ne.symm (mul_ne_zero
        (mul_ne_zero (sub_ne_zero.2 (hkinj.ne hca)) (sub_ne_zero.2 (hkinj.ne hcsa)))
        (mul_ne_zero (sub_ne_zero.2 (hkinj.ne hca')) (sub_ne_zero.2 (hkinj.ne hcsa')))))
      obtain ⟨ka, hka⟩ := hline a
      obtain ⟨kc, hkc⟩ := hline c
      have hends : ∀ j k, j = iL k ∧ sw j = iR k ∨ j = iR k ∧ sw j = iL k →
          Function.invFunOn ψ (closedBall 0 1)
              (G₂.endPoint colour₂ j.1.1.1 j.1.1.2 j.2) ∈ seg k ∧
          Function.invFunOn ψ (closedBall 0 1)
              (G₂.endPoint colour₂ (sw j).1.1.1 (sw j).1.1.2 (sw j).2) ∈ seg k := by
        intro j k hj
        have hl' : Function.invFunOn ψ (closedBall 0 1)
            (G₂.endPoint colour₂ (iL k).1.1.1 (iL k).1.1.2 (iL k).2) ∈ seg k :=
          ⟨_, ⟨τ, ⟨le_rfl, by linarith⟩, rfl⟩, congrArg _ (hpt k).1.symm⟩
        have hr' : Function.invFunOn ψ (closedBall 0 1)
            (G₂.endPoint colour₂ (iR k).1.1.1 (iR k).1.1.2 (iR k).2) ∈ seg k :=
          ⟨_, ⟨1 - τ, ⟨by linarith, le_rfl⟩, rfl⟩, congrArg _ (hpt k).2.symm⟩
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1]
        · exact ⟨hl', hr'⟩
        · exact ⟨hr', hl'⟩
      have hn : ∀ j : Σ h : G₂.halfEdges w, Fin (colour₂ h.1.1),
          ‖Function.invFunOn ψ (closedBall 0 1)
            (G₂.endPoint colour₂ j.1.1.1 j.1.1.2 j.2)‖ = 1 := fun j =>
        hnorm j.1.1 j.1.2 j.2
      have hball : ∀ k, seg k ⊆ closedBall 0 1 := fun k => by
        rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
        exact Function.invFunOn_mem (hsub T k hT)
      obtain ⟨z, ⟨y, ⟨T, hT, rfl⟩, rfl⟩, y', ⟨T', hT', rfl⟩, hz⟩ :=
        inter_nonempty_of_linked hu (hn a) (hn (sw a)) (hn c) (hn (sw c)) hneg (hsegp ka)
          (hsegp kc) (hball ka) (hball kc) (hends a ka hka).1 (hends a ka hka).2
          (hends c kc hkc).1 (hends c kc hkc).2
      have h1 := congrArg ψ hz
      rw [Function.invFunOn_eq (hsub T' kc hT'), Function.invFunOn_eq (hsub T ka hT)] at h1
      have h2 := (Prod.ext_iff.1 (G.strip_injective _ _ _ ⟨hI hT', hc kc⟩ _
        ⟨hI hT, hc ka⟩ h1).2).2
      obtain rfl := (strictMono_cableCentre _).injective h2
      rcases hka with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hkc with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · exact hca (h5.trans h3.symm)
      · exact hcsa (h5.trans h4.symm)
      · exact hcsa (h5.trans h4.symm)
      · exact hca (h5.trans h3.symm)
    have h := noncrossing_matching_unique (grp := Sigma.fst) hkinj hcon exists_fst_eq_of_four
      hff hf1 hfc hswsw hswg hswnc
    intro k
    rw [h]
    exact hsw k
  have h := hf2 (iL k₀)
  rw [(hacross k₀).1] at h
  exact h

/-- **States of subdivided graphs.**  A framed state of the subdivided graph with the diagram of
the loop on the first half and the identity on the second is a state of the graph. -/
theorem isState_of_subdivision (hτ : 0 < τ) (hτ' : τ < 1 / 2)
    {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)}
    {D₂ : ∀ e, TemperleyLiebB.Diagram (colour₂ e) (colour₂ e)}
    (hDl : ∀ e x, (D₂ (Fin.castAdd g e)).1
        (Sum.map (Fin.cast (hl e).symm) (Fin.cast (hl e).symm) x) =
      Sum.map (Fin.cast (hl e).symm) (Fin.cast (hl e).symm) ((D e).1 x))
    (hDr : ∀ i x, (D₂ (Fin.natAdd nE i)).1 x = Sum.swap x) {C : Set F}
    (hC : G₂.IsState colour₂ D₂ C) {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) : G.IsState colour D C := by
  classical
  obtain ⟨Ψ, -, hΨc, hΨs, hΨv, hΨn⟩ :=
    exists_halfEdges_map_of_subdivision hloop h₀ h₁ hl hr
  have hI : Icc τ (1 - τ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hτ.le (by linarith)
  have hc : ∀ {n : ℕ} (k : Fin n), cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  have hep : ∀ h k, G₂.endPoint colour₂ (Ψ h).1 (Ψ h).2 (Fin.cast (hΨc h).2.symm k) =
      G.endPoint colour h.1 h.2 k := fun h k => by
    rw [endPoint, endPoint, cableCentre_cast, (hΨc h).1, hΨs h]
  have hsegs : ∀ e₂, G₂.strip e₂ '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆
      ⋃ e, G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    intro e₂
    induction e₂ using Fin.addCases with
    | left e =>
      by_cases he : e ∈ range loop
      · obtain ⟨i, rfl⟩ := he
        rw [(h₁ i).1.2.2]
        rintro _ ⟨q, hq, rfl⟩
        exact mem_iUnion.2 ⟨loop i, (τ * q.1, q.2),
          ⟨⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩, hq.2⟩, rfl⟩
      · rw [(h₀ e he).2]
        exact subset_iUnion (fun e => G.strip e '' _) e
    | right i =>
      rw [(h₁ i).2.2.2]
      rintro _ ⟨q, hq, rfl⟩
      exact mem_iUnion.2 ⟨loop i, (1 - τ + τ * q.1, q.2),
        ⟨⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩, hq.2⟩, rfl⟩
  refine ⟨?_, fun e b => ?_, fun e x hx => ?_, fun v x hx => ?_⟩
  · refine hC.1.trans (union_subset (iUnion_subset fun v => ?_) (iUnion_subset fun e₂ =>
      (hsegs e₂).trans subset_union_right))
    induction v using Fin.addCases with
    | left v => rw [hd₀]; exact (subset_iUnion G.disc v).trans subset_union_left
    | right i =>
      rw [hd₁]
      exact ((image_mono (prod_mono hI subset_rfl)).trans
        (subset_iUnion (fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (loop i))).trans
        subset_union_right
  · have hseg : (fun s => G₂.strip (Ψ (e, b)).1 (if (Ψ (e, b)).2 then 1 else 0, s)) =
        fun s => G.strip e (if b then 1 else 0, s) := funext fun s => by
      rw [(hΨc (e, b)).1]
      exact hΨs (e, b) s
    have h := hC.2.1 (Ψ (e, b)).1 (Ψ (e, b)).2
    rw [hseg] at h
    rw [h]
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨Fin.cast (hΨc (e, b)).2 k, (hep (e, b) _).symm.trans (by simp)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, hep (e, b) k⟩
  · by_cases he : e ∈ range loop
    · obtain ⟨i, rfl⟩ := he
      obtain ⟨⟨-, -, hsL⟩, -, -, hsR⟩ := h₁ i
      set eL := Fin.castAdd g (loop i)
      set eR := Fin.natAdd nE i
      set w := Fin.natAdd nV i
      set K := G.strip (loop i) '' (Icc 0 1 ×ˢ Icc (-1) 1)
      set K₁ := G₂.strip eL '' (Icc 0 1 ×ˢ Icc (-1) 1) with hK₁
      set M := G₂.disc w with hM
      set K₃ := G₂.strip eR '' (Icc 0 1 ×ˢ Icc (-1) 1) with hK₃
      let cL : Fin (colour (loop i)) → Fin (colour₂ eL) := Fin.cast (hl (loop i)).symm
      let cR : Fin (colour (loop i)) → Fin (colour₂ eR) := Fin.cast (hr i).symm
      have hcL : Function.Surjective cL := fun k => ⟨Fin.cast (hl (loop i)) k, by simp [cL]⟩
      have hcR : Function.Surjective cR := fun k => ⟨Fin.cast (hr i) k, by simp [cR]⟩
      -- the points along the loop
      have hpt : ∀ k, G₂.endPoint colour₂ eL false (cL k) = G.endPoint colour (loop i) false k ∧
          G₂.endPoint colour₂ eL true (cL k) = G.strip (loop i) (τ, cableCentre _ k) ∧
          G₂.endPoint colour₂ eR false (cR k) = G.strip (loop i) (1 - τ, cableCentre _ k) ∧
          G₂.endPoint colour₂ eR true (cR k) = G.endPoint colour (loop i) true k := fun k => by
        simp [endPoint, hsL, hsR, cL, cR, cableCentre_cast]
      -- the pieces of the state along the loop
      let J₁ : Fin (colour (loop i)) ⊕ Fin (colour (loop i)) → Set F := fun c =>
        connectedComponentIn (C ∩ K₁) (G₂.diagramPoint colour₂ eL (Sum.map cL cL c))
      let Z : Fin (colour (loop i)) → Set F := fun k =>
        connectedComponentIn (C ∩ M) (G₂.endPoint colour₂ eL true (cL k)) ∪
          connectedComponentIn (C ∩ K₃) (G₂.endPoint colour₂ eR false (cR k))
      have hJ₁p : ∀ c, J₁ c ∩ range (G₂.diagramPoint colour₂ eL) =
          {G₂.diagramPoint colour₂ eL (Sum.map cL cL c),
            G₂.diagramPoint colour₂ eL (Sum.map cL cL ((D (loop i)).1 c))} := fun c => by
        rw [← hDl (loop i) c]
        exact component_inter_eq_pair hC eL _
      have hJ₂p : ∀ k, connectedComponentIn (C ∩ M) (G₂.endPoint colour₂ eL true (cL k)) ∩
          G₂.vertexPoints colour₂ w =
          {G₂.endPoint colour₂ eL true (cL k), G₂.endPoint colour₂ eR false (cR k)} :=
        component_inter_middle hloop hd₁ h₀ h₁ hl hr hτ hτ' hC hL i
      have hJ₃p : ∀ k, connectedComponentIn (C ∩ K₃) (G₂.endPoint colour₂ eR false (cR k)) ∩
          range (G₂.diagramPoint colour₂ eR) =
          {G₂.endPoint colour₂ eR false (cR k), G₂.endPoint colour₂ eR true (cR k)} := fun k => by
        have h := component_inter_eq_pair hC eR (Sum.inl (cR k))
        rw [hDr] at h
        exact h
      have hm₁ : ∀ c, G₂.diagramPoint colour₂ eL (Sum.map cL cL c) ∈ C ∩ K₁ := fun c =>
        marked_subset_of_isState hC (Sum.inr eL) (mem_range_self _)
      have hm₃ : ∀ k, G₂.endPoint colour₂ eR false (cR k) ∈ C ∩ K₃ := fun k =>
        marked_subset_of_isState hC (Sum.inr eR) ⟨Sum.inl (cR k), rfl⟩
      have hrectI : ∀ T ∈ Icc (0 : ℝ) 1, ∀ k : Fin (colour (loop i)),
          (T, cableCentre _ k) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun T hT k => ⟨hT, hc k⟩
      have hK₁K : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, G.strip (loop i) q ∈ K₁ → q.1 ≤ τ := by
        rintro q hq ⟨q', hq', he⟩
        simp only [hsL] at he
        have h := (G.strip_injective _ _ (τ * q'.1, q'.2)
          ⟨⟨by nlinarith [hq'.1.1], by nlinarith [hq'.1.2]⟩, hq'.2⟩ q hq he).2
        rw [← h]
        nlinarith [hq'.1.2]
      have hK₃K : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, G.strip (loop i) q ∈ K₃ →
          1 - τ ≤ q.1 := by
        rintro q hq ⟨q', hq', he⟩
        simp only [hsR] at he
        have h := (G.strip_injective _ _ (1 - τ + τ * q'.1, q'.2)
          ⟨⟨by nlinarith [hq'.1.1], by nlinarith [hq'.1.2]⟩, hq'.2⟩ q hq he).2
        rw [← h]
        nlinarith [hq'.1.1]
      have hMK : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, G.strip (loop i) q ∈ M →
          q.1 ∈ Icc τ (1 - τ) := by
        intro q hq hqM
        rw [hM, hd₁] at hqM
        obtain ⟨q', hq', he⟩ := hqM
        rw [← (G.strip_injective _ _ _ ⟨hI hq'.1, hq'.2⟩ q hq he).2]
        exact hq'.1
      have hKsplit : K = K₁ ∪ M ∪ K₃ := by
        rw [hK₁, hK₃, hM, hd₁, hsL, hsR]
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨T, s⟩, ⟨hT, hs⟩, rfl⟩
          rcases le_or_gt T τ with h1 | h1
          · refine Or.inl (Or.inl ⟨(T / τ, s),
              ⟨⟨div_nonneg hT.1 hτ.le, (div_le_one hτ).2 h1⟩, hs⟩, ?_⟩)
            simp [mul_div_cancel₀ _ hτ.ne']
          rcases le_or_gt T (1 - τ) with h2 | h2
          · exact Or.inl (Or.inr ⟨(T, s), ⟨⟨h1.le, h2⟩, hs⟩, rfl⟩)
          · refine Or.inr ⟨((T - (1 - τ)) / τ, s), ⟨⟨div_nonneg (by linarith) hτ.le,
              (div_le_one hτ).2 (by linarith [hT.2])⟩, hs⟩, ?_⟩
            simp [mul_div_cancel₀ _ hτ.ne']
        · rintro _ ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
          · exact ⟨(τ * q.1, q.2), ⟨⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩, hq.2⟩, rfl⟩
          · exact ⟨q, ⟨hI hq.1, hq.2⟩, rfl⟩
          · exact ⟨(1 - τ + τ * q.1, q.2), ⟨⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩,
              hq.2⟩, rfl⟩
      -- the marked points of a piece
      have hinr : ∀ {c : Fin (colour (loop i)) ⊕ Fin (colour (loop i))} {k},
          G₂.endPoint colour₂ eL true (cL k) ∈ J₁ c →
            Sum.inr k = c ∨ Sum.inr k = (D (loop i)).1 c := by
        intro c k hk
        have h : G₂.diagramPoint colour₂ eL (Sum.map cL cL (Sum.inr k)) ∈
            J₁ c ∩ range (G₂.diagramPoint colour₂ eL) := ⟨hk, mem_range_self _⟩
        rw [hJ₁p] at h
        have hinj' : Function.Injective (Sum.map cL cL) :=
          (Fin.cast_injective _).sumMap (Fin.cast_injective _)
        rcases h with h | h
        · exact Or.inl (hinj' (G₂.diagramPoint_injective colour₂ eL h))
        · exact Or.inr (hinj' (G₂.diagramPoint_injective colour₂ eL h))
      have hZ₁ : ∀ {c k y}, y ∈ J₁ c → y ∈ Z k →
          Sum.inr k = c ∨ Sum.inr k = (D (loop i)).1 c := by
        intro c k y hy₁ hyZ
        have hyC := connectedComponentIn_subset _ _ hy₁
        rcases hyZ with hy | hy
        · have hyM := connectedComponentIn_subset _ _ hy
          have hym : y ∈ G₂.vertexPoints colour₂ w :=
            inter_cells_subset_of_isState hC (Sum.inl w) (Sum.inr eL) (by simp) ⟨hyM, hyC.2⟩
          have h2 : y ∈ ({G₂.endPoint colour₂ eL true (cL k),
              G₂.endPoint colour₂ eR false (cR k)} : Set F) := hJ₂p k ▸ ⟨hy, hym⟩
          rcases h2 with rfl | rfl
          · exact hinr hy₁
          · exfalso
            have h := hyC.2
            rw [(hpt k).2.2.1] at h
            have := hK₁K _ (hrectI _ ⟨by linarith, by linarith⟩ k) h
            simp only at this
            linarith
        · exfalso
          have hy3 := (connectedComponentIn_subset _ _ hy).2
          obtain ⟨q, hq, rfl⟩ : y ∈ K := hKsplit ▸ Or.inl (Or.inl hyC.2)
          linarith [hK₁K q hq hyC.2, hK₃K q hq hy3]
      have hZeq : ∀ {k l y}, y ∈ Z k → y ∈ Z l → k = l := by
        have hinjk : ∀ {T : ℝ} {k l : Fin (colour (loop i))}, T ∈ Icc (0 : ℝ) 1 →
            G.strip (loop i) (T, cableCentre _ k) = G.strip (loop i) (T, cableCentre _ l) →
            k = l := fun hT h => (strictMono_cableCentre _).injective
          (Prod.ext_iff.1 (G.strip_injective _ _ _ (hrectI _ hT _) _ (hrectI _ hT _) h).2).2
        have hR : ∀ {k l : Fin (colour (loop i))},
            G₂.endPoint colour₂ eR false (cR k) = G₂.endPoint colour₂ eR false (cR l) → k = l :=
          fun {k l} h => hinjk (T := 1 - τ) ⟨by linarith, by linarith⟩
            (by rw [← (hpt k).2.2.1, h, (hpt l).2.2.1])
        have hMM : ∀ {k l y}, y ∈ connectedComponentIn (C ∩ M)
            (G₂.endPoint colour₂ eL true (cL k)) →
            y ∈ connectedComponentIn (C ∩ M) (G₂.endPoint colour₂ eL true (cL l)) → k = l := by
          intro k l y hk hl
          have heq := (connectedComponentIn_eq hk).trans (connectedComponentIn_eq hl).symm
          have h2 : G₂.endPoint colour₂ eR false (cR k) ∈
              ({G₂.endPoint colour₂ eL true (cL l), G₂.endPoint colour₂ eR false (cR l)} :
                Set F) := by
            rw [← hJ₂p l, ← heq, hJ₂p k]
            exact mem_insert_of_mem _ rfl
          rcases h2 with h2 | h2
          · exfalso
            rw [(hpt k).2.2.1, (hpt l).2.1] at h2
            have := (Prod.ext_iff.1 (G.strip_injective _ _ _
              (hrectI _ ⟨by linarith, by linarith⟩ k) _
              (hrectI _ ⟨hτ.le, by linarith⟩ l) h2).2).1
            linarith
          · exact hR h2
        have h33 : ∀ {k l y}, y ∈ connectedComponentIn (C ∩ K₃)
            (G₂.endPoint colour₂ eR false (cR k)) →
            y ∈ connectedComponentIn (C ∩ K₃) (G₂.endPoint colour₂ eR false (cR l)) → k = l := by
          intro k l y hk hl
          have heq := (connectedComponentIn_eq hk).trans (connectedComponentIn_eq hl).symm
          have h2 : G₂.endPoint colour₂ eR false (cR k) ∈
              ({G₂.endPoint colour₂ eR false (cR l), G₂.endPoint colour₂ eR true (cR l)} :
                Set F) := by
            rw [← hJ₃p l, ← heq, hJ₃p k]
            exact mem_insert _ _
          rcases h2 with h2 | h2
          · exact hR h2
          · have := ((G₂.endPoint_eq_iff colour₂).1 h2).1
            simp at this
        have hM3 : ∀ {k l y}, y ∈ connectedComponentIn (C ∩ M)
            (G₂.endPoint colour₂ eL true (cL k)) →
            y ∈ connectedComponentIn (C ∩ K₃) (G₂.endPoint colour₂ eR false (cR l)) → k = l := by
          intro k l y hk hl
          have hym : y ∈ G₂.vertexPoints colour₂ w := inter_cells_subset_of_isState hC (Sum.inl w)
            (Sum.inr eR) (by simp)
            ⟨connectedComponentIn_subset _ _ hk, (connectedComponentIn_subset _ _ hl).2⟩
          have h2 : y ∈ ({G₂.endPoint colour₂ eL true (cL k),
              G₂.endPoint colour₂ eR false (cR k)} : Set F) := hJ₂p k ▸ ⟨hk, hym⟩
          have hy3 := (connectedComponentIn_subset _ _ hl).2
          rcases h2 with rfl | rfl
          · exfalso
            rw [(hpt k).2.1] at hy3
            have := hK₃K _ (hrectI _ ⟨hτ.le, by linarith⟩ k) hy3
            simp only at this
            linarith
          · exact h33 (mem_connectedComponentIn (hm₃ k)) hl
        rintro k l y (hk | hk) (hl | hl)
        · exact hMM hk hl
        · exact hM3 hk hl
        · exact (hM3 hl hk).symm
        · exact h33 hk hl
      -- their union over each pair of the diagram
      let Z' : Fin (colour (loop i)) ⊕ Fin (colour (loop i)) → Set F := Sum.elim (fun _ => ∅) Z
      let Y : Fin (colour (loop i)) ⊕ Fin (colour (loop i)) → Set F := fun c =>
        J₁ c ∪ Z' c ∪ Z' ((D (loop i)).1 c)
      have hDD := (D (loop i)).2.1
      have hJ₁D : ∀ c, J₁ ((D (loop i)).1 c) = J₁ c := fun c =>
        (connectedComponentIn_eq ((hJ₁p c).symm ▸ mem_insert_of_mem _ rfl :
          G₂.diagramPoint colour₂ eL (Sum.map cL cL ((D (loop i)).1 c)) ∈
            J₁ c ∩ range (G₂.diagramPoint colour₂ eL)).1).symm
      have hYD : ∀ c, Y ((D (loop i)).1 c) = Y c := fun c => by
        simp only [Y, hJ₁D, hDD, union_assoc]
        rw [union_comm (Z' ((D (loop i)).1 c))]
      have hne₁ : ∀ c, G₂.diagramPoint colour₂ eL (Sum.map cL cL c) ≠
          G₂.diagramPoint colour₂ eL (Sum.map cL cL ((D (loop i)).1 c)) := fun c h =>
        (D (loop i)).2.2.1 c ((((Fin.cast_injective _).sumMap (Fin.cast_injective _)) :
          Function.Injective (Sum.map cL cL)) (G₂.diagramPoint_injective colour₂ eL h)).symm
      have hA₁ : ∀ c, Jordan.IsArc (J₁ c) (G₂.diagramPoint colour₂ eL (Sum.map cL cL c))
          (G₂.diagramPoint colour₂ eL (Sum.map cL cL ((D (loop i)).1 c))) := fun c =>
        isArc_component_of_isState hC hL (Sum.inr eL) _ (hne₁ c) (hJ₁p c)
      have hA₂ : ∀ k, Jordan.IsArc (connectedComponentIn (C ∩ M)
          (G₂.endPoint colour₂ eL true (cL k)))
          (G₂.endPoint colour₂ eL true (cL k)) (G₂.endPoint colour₂ eR false (cR k)) := fun k =>
        isArc_component_of_isState hC hL (Sum.inl w) _
          (fun h => by simpa using ((G₂.endPoint_eq_iff colour₂).1 h).1)
          (hJ₂p k)
      have hA₃ : ∀ k, Jordan.IsArc (connectedComponentIn (C ∩ K₃)
          (G₂.endPoint colour₂ eR false (cR k)))
          (G₂.endPoint colour₂ eR false (cR k)) (G₂.endPoint colour₂ eR true (cR k)) := fun k =>
        isArc_component_of_isState hC hL (Sum.inr eR) _
          (fun h => by simpa using ((G₂.endPoint_eq_iff colour₂).1 h).1)
          (hJ₃p k)
      have hZpre : ∀ k, IsPreconnected (Z k) := fun k =>
        (hA₂ k).isPreconnected.union _ (hA₂ k).right_mem (hA₃ k).left_mem (hA₃ k).isPreconnected
      have hYcl : ∀ c, IsClosed (Y c) := fun c => by
        have h : ∀ c, IsClosed (Z' c) := by
          rintro (k | k)
          · exact isClosed_empty
          · exact (hA₂ k).isCompact.isClosed.union (hA₃ k).isCompact.isClosed
        exact ((hA₁ c).isCompact.isClosed.union (h c)).union (h ((D (loop i)).1 c))
      have hYpre : ∀ c, IsPreconnected (Y c) := by
        intro c
        have h : ∀ S : Set F, IsPreconnected S → ∀ d, G₂.diagramPoint colour₂ eL
            (Sum.map cL cL d) ∈ S → IsPreconnected (S ∪ Z' d) := by
          rintro S hS (k | k) hd
          · simpa [Z'] using hS
          · exact hS.union _ hd (Or.inl (hA₂ k).left_mem) (hZpre k)
        exact h _ (h _ (hA₁ c).isPreconnected c (hA₁ c).left_mem) _ (Or.inl (hA₁ c).right_mem)
      have hmemZ : ∀ {c₀ y}, y ∈ Z' c₀ → ∃ k, c₀ = Sum.inr k ∧ y ∈ Z k := by
        rintro (k | k) y hy
        · exact absurd hy (notMem_empty y)
        · exact ⟨k, rfl, hy⟩
      have hcases : ∀ {c y}, y ∈ Y c → y ∈ J₁ c ∨
          ∃ k, (Sum.inr k = c ∨ Sum.inr k = (D (loop i)).1 c) ∧ y ∈ Z k := by
        rintro c y ((h | h) | h)
        · exact Or.inl h
        · obtain ⟨k, hk, hy⟩ := hmemZ h; exact Or.inr ⟨k, Or.inl hk.symm, hy⟩
        · obtain ⟨k, hk, hy⟩ := hmemZ h; exact Or.inr ⟨k, Or.inr hk.symm, hy⟩
      have hYdisj : ∀ c d, Y c = Y d ∨ Disjoint (Y c) (Y d) := by
        intro c d
        by_cases hcd : d = c ∨ d = (D (loop i)).1 c
        · rcases hcd with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl (hYD c).symm
        refine Or.inr (Set.disjoint_left.2 fun y hyc hyd => hcd ?_)
        have hsame : ∀ {a b : Fin (colour (loop i)) ⊕ Fin (colour (loop i))} {z},
            (z = a ∨ z = (D (loop i)).1 a) → (z = b ∨ z = (D (loop i)).1 b) →
            b = a ∨ b = (D (loop i)).1 a := by
          rintro a b z (rfl | rfl) (h | h)
          · exact Or.inl h.symm
          · exact Or.inr (by rw [h, hDD])
          · exact Or.inr h.symm
          · exact Or.inl (by rw [← hDD b, ← h, hDD])
        rcases hcases hyc with h1 | ⟨k, hk, h1⟩ <;> rcases hcases hyd with h2 | ⟨l, hl', h2⟩
        · have h3 : G₂.diagramPoint colour₂ eL (Sum.map cL cL d) ∈
              J₁ c ∩ range (G₂.diagramPoint colour₂ eL) :=
            ⟨by
              show _ ∈ connectedComponentIn _ _
              rw [(connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm]
              exact mem_connectedComponentIn (hm₁ d), mem_range_self _⟩
          rw [hJ₁p] at h3
          have hinj' : Function.Injective (Sum.map cL cL) :=
            (Fin.cast_injective _).sumMap (Fin.cast_injective _)
          rcases h3 with h3 | h3
          · exact Or.inl (hinj' (G₂.diagramPoint_injective colour₂ eL h3))
          · exact Or.inr (hinj' (G₂.diagramPoint_injective colour₂ eL h3))
        · exact hsame (hZ₁ h1 h2) hl'
        · exact hsame hk (hZ₁ h2 h1)
        · obtain rfl := hZeq h1 h2
          exact hsame hk hl'
      have hcover : C ∩ K = ⋃ c, Y c := by
        refine Subset.antisymm ?_ (iUnion_subset fun c => ?_)
        · rintro y ⟨hyC, hyK⟩
          rw [hKsplit] at hyK
          rcases hyK with (hy | hy) | hy
          · obtain ⟨a, ha⟩ := hC.2.2.1 eL y ⟨hyC, hy⟩
            have h := (ha.symm ▸ mem_insert _ _ : G₂.diagramPoint colour₂ eL a ∈
              connectedComponentIn (C ∩ K₁) y ∩ range (G₂.diagramPoint colour₂ eL)).1
            obtain ⟨c, rfl⟩ : ∃ c, Sum.map cL cL c = a := hcL.sumMap hcL a
            refine mem_iUnion.2 ⟨c, Or.inl (Or.inl ?_)⟩
            show y ∈ connectedComponentIn (C ∩ K₁) _
            rw [← connectedComponentIn_eq h]
            exact mem_connectedComponentIn ⟨hyC, hy⟩
          · obtain ⟨a, b, -, hab⟩ := exists_pair_of_isState hC (Sum.inl w) y ⟨hyC, hy⟩
            have h : a ∈ connectedComponentIn (C ∩ M) y ∩ G₂.vertexPoints colour₂ w :=
              hab.symm ▸ mem_insert a {b}
            obtain ⟨h', hh', k', rfl⟩ := h.2
            rw [hΨn i, Finset.mem_insert, Finset.mem_singleton] at hh'
            rcases hh' with rfl | rfl
            · obtain ⟨k, rfl⟩ := hcL k'
              refine mem_iUnion.2 ⟨Sum.inr k, Or.inl (Or.inr (Or.inl ?_))⟩
              show y ∈ connectedComponentIn (C ∩ M) _
              rw [← connectedComponentIn_eq h.1]
              exact mem_connectedComponentIn ⟨hyC, hy⟩
            · obtain ⟨k, rfl⟩ := hcR k'
              refine mem_iUnion.2 ⟨Sum.inr k, Or.inl (Or.inr (Or.inl ?_))⟩
              show y ∈ connectedComponentIn (C ∩ M) _
              rw [connectedComponentIn_eq (hA₂ k).right_mem, ← connectedComponentIn_eq h.1]
              exact mem_connectedComponentIn ⟨hyC, hy⟩
          · obtain ⟨a, ha⟩ := hC.2.2.1 eR y ⟨hyC, hy⟩
            have h := (ha.symm ▸ mem_insert _ _ : G₂.diagramPoint colour₂ eR a ∈
              connectedComponentIn (C ∩ K₃) y ∩ range (G₂.diagramPoint colour₂ eR)).1
            obtain ⟨c, rfl⟩ : ∃ c, Sum.map cR cR c = a := hcR.sumMap hcR a
            refine mem_iUnion.2 ⟨Sum.inr (c.elim (fun k => k) fun k => k),
              Or.inl (Or.inr (Or.inr ?_))⟩
            show y ∈ connectedComponentIn (C ∩ K₃) _
            rcases c with k | k
            · show y ∈ connectedComponentIn (C ∩ K₃) (G₂.endPoint colour₂ eR false (cR k))
              have h' : G₂.endPoint colour₂ eR false (cR k) ∈
                  connectedComponentIn (C ∩ K₃) y := h
              rw [← connectedComponentIn_eq h']
              exact mem_connectedComponentIn ⟨hyC, hy⟩
            · show y ∈ connectedComponentIn (C ∩ K₃) (G₂.endPoint colour₂ eR false (cR k))
              have h' : G₂.endPoint colour₂ eR true (cR k) ∈
                  connectedComponentIn (C ∩ K₃) y := h
              rw [connectedComponentIn_eq (hA₃ k).right_mem, ← connectedComponentIn_eq h']
              exact mem_connectedComponentIn ⟨hyC, hy⟩
        · have hZsub : ∀ d, Z' d ⊆ C ∩ K := by
            rintro (k | k)
            · exact empty_subset _
            · refine union_subset ((connectedComponentIn_subset _ _).trans fun y hy => ?_)
                ((connectedComponentIn_subset _ _).trans fun y hy => ?_)
              · exact ⟨hy.1, hKsplit ▸ Or.inl (Or.inr hy.2)⟩
              · exact ⟨hy.1, hKsplit ▸ Or.inr hy.2⟩
          exact union_subset (union_subset ((connectedComponentIn_subset _ _).trans fun y hy =>
            ⟨hy.1, hKsplit ▸ Or.inl (Or.inl hy.2)⟩) (hZsub _)) (hZsub _)
      rw [hcover] at hx
      obtain ⟨c, hcx⟩ := mem_iUnion.1 hx
      refine ⟨c, ?_⟩
      rw [hcover, connectedComponentIn_iUnion_eq hYcl hYpre hYdisj hcx]
      have hin : ∀ a, G.diagramPoint colour (loop i) a ∈ Y a := by
        rintro (k | k)
        · refine Or.inl (Or.inl ?_)
          have h := (hA₁ (Sum.inl k)).left_mem
          show G.endPoint colour (loop i) false k ∈ _
          rw [← (hpt k).1]
          exact h
        · refine Or.inl (Or.inr (Or.inr ?_))
          show G.endPoint colour (loop i) true k ∈ _
          rw [← (hpt k).2.2.2]
          exact (hA₃ k).right_mem
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hy, a, rfl⟩
        rcases a with k | k <;> rcases hcases hy with hy | ⟨l, hl', hy⟩
        · have h : G₂.diagramPoint colour₂ eL (Sum.map cL cL (Sum.inl k)) ∈
              J₁ c ∩ range (G₂.diagramPoint colour₂ eL) :=
            ⟨by rw [show G₂.diagramPoint colour₂ eL (Sum.map cL cL (Sum.inl k)) =
              G.diagramPoint colour (loop i) (Sum.inl k) from (hpt k).1]; exact hy,
            mem_range_self _⟩
          rw [hJ₁p] at h
          have hinj' : Function.Injective (Sum.map cL cL) :=
            (Fin.cast_injective _).sumMap (Fin.cast_injective _)
          rcases h with h | h
          · rw [hinj' (G₂.diagramPoint_injective colour₂ eL h)]; exact mem_insert _ _
          · rw [hinj' (G₂.diagramPoint_injective colour₂ eL h)]; exact mem_insert_of_mem _ rfl
        · exfalso
          rcases hy with hy | hy
          · have h := hMK ((0 : ℝ), cableCentre _ k) (hrectI _ ⟨le_rfl, zero_le_one⟩ k)
              (connectedComponentIn_subset _ _ hy).2
            linarith [h.1]
          · have h := hK₃K ((0 : ℝ), cableCentre _ k) (hrectI _ ⟨le_rfl, zero_le_one⟩ k)
              (connectedComponentIn_subset _ _ hy).2
            linarith
        · exfalso
          have h := hK₁K ((1 : ℝ), cableCentre _ k) (hrectI _ ⟨zero_le_one, le_rfl⟩ k)
            (connectedComponentIn_subset _ _ hy).2
          linarith
        · have hk : G.diagramPoint colour (loop i) (Sum.inr k) ∈ Z k := Or.inr (by
            show G.endPoint colour (loop i) true k ∈ _
            rw [← (hpt k).2.2.2]
            exact (hA₃ k).right_mem)
          obtain rfl := hZeq hk hy
          rcases hl' with hl' | hl' <;> simp [hl']
      · rintro _ (rfl | rfl)
        · exact ⟨hin c, mem_range_self _⟩
        · exact ⟨hYD c ▸ hin _, mem_range_self _⟩
    · have hst : G₂.strip (Fin.castAdd g e) = G.strip e := (h₀ e he).2
      let c₂ := Sum.map (Fin.cast (hl e).symm) (Fin.cast (hl e).symm)
      have hdp : ∀ c, G₂.diagramPoint colour₂ (Fin.castAdd g e) (c₂ c) =
          G.diagramPoint colour e c := by
        rintro (k | k) <;> simp [c₂, diagramPoint, endPoint, hst, cableCentre_cast]
      have hsurj : Function.Surjective c₂ :=
        (finCongr (hl e).symm).surjective.sumMap (finCongr (hl e).symm).surjective
      obtain ⟨a, ha⟩ := hC.2.2.1 (Fin.castAdd g e) x (by rw [hst]; exact hx)
      obtain ⟨c, rfl⟩ := hsurj a
      refine ⟨c, ?_⟩
      rw [hst, hDl e c, hdp, hdp] at ha
      rw [← ha]
      congr 1
      rw [← hsurj.range_comp (G₂.diagramPoint colour₂ (Fin.castAdd g e))]
      exact congrArg range (funext fun c => (hdp c).symm)
  · rw [← hd₀] at hx
    obtain ⟨h, hh, h', hh', hne, k, k', hk⟩ := hC.2.2.2 (Fin.castAdd g v) x hx
    rw [hΨv, Finset.mem_image] at hh hh'
    obtain ⟨a, ha, rfl⟩ := hh
    obtain ⟨a', ha', rfl⟩ := hh'
    refine ⟨a, ha, a', ha', fun he => hne (by rw [he]), Fin.cast (hΨc a).2 k,
      Fin.cast (hΨc a').2 k', ?_⟩
    rw [← hep, ← hep]
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    rw [← hk, hd₀]
    congr 1
    ext y
    constructor
    · rintro ⟨b, hb, j, rfl⟩
      exact ⟨Ψ b, by rw [hΨv]; exact Finset.mem_image_of_mem _ hb, _, hep b j⟩
    · rintro ⟨b, hb, j, rfl⟩
      rw [hΨv, Finset.mem_image] at hb
      obtain ⟨b', hb', rfl⟩ := hb
      exact ⟨b', hb', Fin.cast (hΨc b').2 j, by rw [← hep]; simp⟩

end States

end StripGraph

end Skein
