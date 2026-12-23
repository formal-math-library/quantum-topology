/-
Limits of the discs of joining families that become slow.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Chains
import Canon.Lemmas.RefinedNotions.SignedNaturality.SlowJoinings.CommonBounds

/-!
# Limits of the discs of slow families

A family of paths that joins two paths is run through at speeds that tend to zero, with
perturbations that tend to zero.  Discs between two generators with common bounds have a subsequence
that converges to a chain of non-constant discs, each of one path of the family.

## Main results

* `RefinedNotions.SignedNaturality.exists_slow_chain`: the chain.
-/

open Set Filter Metric FloerAnalysis FloerAnalysis.Continuation HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {m : ℕ}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℝ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  (H : IsPerturbation A.toNearlySymmetricData J T Y δ h O) {N : ℕ}
  {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
  (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
  {B : ℝ} {C : ℕ → ℝ} {c : ℕ → ℕ → Fin m → ℝ} (hc : Tendsto c atTop (𝓝 0)) {ε : ℕ → ℝ}
  (hε : Tendsto ε atTop (𝓝 0))
include H Tg hc hε

/-- **Translates of solutions for slow families** have a subsequence that converges to a strip of
one path of the family. -/
theorem exists_subseq_slow_translate {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hv : ∀ n, IsBoundedSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e
      (slowMember J Y h (c n, ε n, 0)) B C (v n)) (τ : ℕ → ℝ) :
    ∃ (χ : ℕ → ℕ) (r : ℝ) (w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d), StrictMono χ ∧
      IsBoundedStrip (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e (J r) B C w ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        Tendsto (fun n => e (v (χ n) (z.1, z.2 + τ (χ n)))) atTop (𝓝 (e (w z))) := by
  obtain ⟨ψ, ε', r, hψ, hε', hlim⟩ := exists_subseq_slowMember H
    (q := fun k => (c k, ε k, ε k * τ k + 0)) hc hε
  obtain rfl : ε' = 0 := hε'.elim id id
  rw [slowMember_zero] at hlim
  obtain ⟨χ, w, hχ, hw, hval, -⟩ := exists_subseq_translate Tg (τ := fun n => τ (ψ n))
    (Fn := fun n => slowMember J Y h (c (ψ n), ε (ψ n), 0)) (F := fun z => J r z.1)
    (fun x z hz y hy => by simpa only [slowMember_translate] using hlim x z hz y hy)
    fun n => hv (ψ n)
  refine ⟨ψ ∘ χ, r, w, hψ.comp hχ, hw.isBoundedStrip, fun z hz => ?_⟩
  refine Metric.tendsto_atTop'.2 fun η hη => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hval |z.2| η hη)
  exact ⟨n₀, fun n hn => hn₀ n hn.le z ⟨hz.1, neg_abs_le _, le_abs_self _⟩⟩

/-- **The chain.** -/
theorem exists_slow_chain (hε1 : ∀ n, ε n ∈ Icc (0 : ℝ) 1) (hB : 0 ≤ B) {x y : D.Generator}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ n, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (u n))
    (hu : ∀ n, IsBoundedSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e
      (slowMember J Y h (c n, ε n, 0)) B C (stripForm (u n))) :
    ∃ (σ : ℕ → ℕ) (l : ℕ) (p : Fin (l + 1) → SymmetricProductSpace D.Surface D.d) (r : Fin l → ℝ)
      (v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (a : ℕ → Fin l → ℝ), StrictMono σ ∧
      (∀ j, p j ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) ∧ p 0 = x.1 ∧
      p (Fin.last l) = y.1 ∧
      (∀ i, (∃ ψ, v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J (r i)) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) ψ) ∧ ∃ z z', v i z ≠ v i z') ∧
      IsChainLimit (fun n z => e (stripForm (u (σ n)) z)) l (e ∘ p)
        (fun i z => e (stripForm (v i) z)) a := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hec := Tg.isClosedEmbedding.continuous
  set C₀ : Set (ℕ → Fin m → ℝ) := insert 0 (range c)
  have hC₀ : IsCompact C₀ := hc.isCompact_insert_range
  let ι := {q : (ℕ → Fin m → ℝ) × ℝ × ℝ // q.1 ∈ C₀ ∧ q.2.1 ∈ Icc (0 : ℝ) 1}
  let F : ι → ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x :=
      fun q => slowMember J Y h q.1
  have hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) F :=
    isStructureFamily_slow (H.isStructureFamily_member fun c : ℕ → Fin m → ℝ => c)
      (fun q : ι => q.1.1) (a := fun q => q.1.2) fun q =>
        abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans q.2.2.1, q.2.2.2⟩
  obtain ⟨σ, l, p, w, a, hσ, hlim, hp, hp0, hpl, hw⟩ := exists_subseq_chain Tg (𝓕 := F)
    (fun i τ => by
      obtain ⟨ψ, j, hψ, hj, hlim⟩ := exists_subseq_slowMember_translate H hC₀
        (q := fun k => (i k).1) (fun k => (i k).2) τ
      exact ⟨ψ, ⟨j, hj⟩, hψ, hlim⟩)
    hfam.sq_apply
    (fun x hx => isTamedCorner_slow (isTamedCorner_member H (fun c : ℕ → Fin m → ℝ => c)
      ⟨x, hx.2, hx.1⟩) (fun q : ι => q.1.1) fun q => q.1.2) hB
    (i := fun n => ⟨(c n, ε n, 0), mem_insert_of_mem _ (mem_range_self n), hε1 n⟩) hu
    (x := fun _ => x.1) (y := fun _ => y.1) (fun _ => ⟨x.2.2, x.2.1⟩) (fun _ => ⟨y.2.2, y.2.1⟩)
    (fun n η hη => by
      obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot (hW n)
        ((hec.tendsto x.1) (ball_mem_nhds (e x.1) hη))
      refine ⟨R, fun z hz => ?_⟩
      simpa using hR (x := (z.1, -z.2)) ⟨hz.1, show R ≤ -z.2 by linarith [mem_Iic.1 hz.2]⟩)
    fun n η hη => by
      obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top (hW n)
        ((hec.tendsto y.1) (ball_mem_nhds (e y.1) hη))
      exact ⟨R, fun z hz => hR (x := z) hz⟩
  have hp' : ∀ j, p j ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper) :=
    fun j => ⟨(hp j).2, (hp j).1⟩
  have hdisc : ∀ i, ∃ (r : ℝ) (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      ((∃ ψ, v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J r) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) ψ) ∧ ∃ z z', v z ≠ v z') ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm v z = w i z := by
    intro i
    obtain ⟨χ, r, w', hχ, hw', hval⟩ := exists_subseq_slow_translate H Tg
      (hc.comp hσ.tendsto_atTop) (hε.comp hσ.tendsto_atTop) (fun n => hu (σ n)) fun n => a n i
    have heq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w' z = w i z := fun z hz => by
      refine Tg.isClosedEmbedding.injective (tendsto_nhds_unique (hval z hz) ?_)
      refine Metric.tendsto_atTop'.2 fun η hη => ?_
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
        (hχ.tendsto_atTop.eventually (hlim.tendsto i |z.2| η hη))
      exact ⟨n₀, fun n hn => hn₀ n hn.le z ⟨hz.1, neg_abs_le _, le_abs_self _⟩⟩
    obtain ⟨z₀, hz₀, hne⟩ := (hw i).2
    obtain ⟨v, hψ, hne, hvw⟩ := exists_disc_of_isBoundedStrip Tg (H.isPath r).1 hw' (hp' i.castSucc)
      (hp' i.succ) ⟨z₀, hz₀, by rwa [heq z₀ hz₀]⟩
      (fun η hη => (hlim.end_bot i η hη).imp fun R hR z hz => by
        rw [heq z ⟨hz.1, mem_univ _⟩]
        exact hR z hz)
      fun η hη => (hlim.end_top i η hη).imp fun R hR z hz => by
        rw [heq z ⟨hz.1, mem_univ _⟩]
        exact hR z hz
    exact ⟨r, v, ⟨hψ, hne⟩, fun z hz => (hvw z hz).trans (heq z hz)⟩
  choose r v hv hvw using hdisc
  exact ⟨σ, l, p, r, v, a, hσ, hp', hp0 0, hpl 0, hv,
    hlim.congr fun i z hz => congrArg e (hvw i z hz)⟩

end RefinedNotions.SignedNaturality
