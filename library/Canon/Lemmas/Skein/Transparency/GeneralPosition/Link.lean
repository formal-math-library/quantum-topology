/-
A moving link in general position with fixed cores.
-/
import Canon.Lemmas.Skein.Transparency.GeneralPosition.Main

/-!
# General position for a moving link

An isotopy of a framed link, whose cores meet none of finitely many fixed cores at the two ends,
is deformed rel ends into an isotopy in which every component crosses the fixed cores
transversally only: the components are perturbed one at a time, each kept off the moving set of
the others.

## Main results

* `Skein.IsBandFamily.comp_fin_one`: one band of a family.
* `Skein.Transparency.isBandFamily_of_forall_single`: bands which are pairwise disjoint.
* `Skein.Transparency.exists_transverse_link_perturbation`: general position of a moving link.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k : ℕ}

/-- One band of a family of bands is a family of bands. -/
theorem IsBandFamily.comp_fin_one {b : Fin k → ℝ × ℝ → M} (hb : IsBandFamily I b) (j : Fin k) :
    IsBandFamily I fun _ : Fin 1 => b j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  refine ⟨fun _ => h1 j, fun _ => h2 j, fun _ => h3 j, fun i i' s t s' t' ht ht' he => ?_,
    fun _ => h5 j⟩
  exact ⟨Subsingleton.elim i i', (h4 j j s t s' t' ht ht' he).2⟩

namespace Transparency

/-- Bands which are pairwise disjoint form a family of bands. -/
theorem isBandFamily_of_forall_single {b : Fin k → ℝ × ℝ → M}
    (h : ∀ j, IsBandFamily I fun _ : Fin 1 => b j)
    (hd : ∀ i j, i ≠ j → ∀ p p' : ℝ × ℝ, |p.2| ≤ 1 → |p'.2| ≤ 1 → b i p ≠ b j p') :
    IsBandFamily I b := by
  refine ⟨fun j => (h j).1 0, fun j => (h j).2.1 0, fun j => (h j).2.2.1 0,
    fun i j s t s' t' ht ht' he => ?_, fun j => (h j).2.2.2.2 0⟩
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨rfl, ((h i).2.2.2.1 0 0 s t s' t' ht ht' he).2⟩
  · exact absurd he (hd i j hij (s, t) (s', t') ht ht')

variable [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E]

/-- **General position of a moving link.**  A smooth family `G u`, `u ∈ [0, 1]`, of families of
bands whose cores meet none of the cores of the fixed bands `b i` at the two ends can be replaced
by one with the same ends in which every moving core hits the fixed cores transversally only. -/
theorem exists_transverse_link_perturbation (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) {b : Fin n → ℝ × ℝ → M}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    (hbper : ∀ i s t, b i (s + 1, t) = b i (s, t)) {G : ℝ → Fin k → ℝ × ℝ → M}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 j p.2)
    (hper : ∀ u j s t, G u j (s + 1, t) = G u j (s, t))
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (G u))
    (h0 : ∀ j i s r, G 0 j (s, 0) ≠ b i (r, 0)) (h1 : ∀ j i s r, G 1 j (s, 0) ≠ b i (r, 0)) :
    ∃ G' : ℝ → Fin k → ℝ × ℝ → M,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G' p.1 j p.2) ∧
      (∀ u j s t, G' u j (s + 1, t) = G' u j (s, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (G' u)) ∧ G' 0 = G 0 ∧ G' 1 = G 1 ∧
      ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i r, G' u j (s, 0) = b i (r, 0) →
        IsTransverseHit I (fun v => G' v j) (b i) (u, s) r := by
  classical
  suffices key : ∀ A : Finset (Fin k), ∃ G' : ℝ → Fin k → ℝ × ℝ → M,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G' p.1 j p.2) ∧
      (∀ u j s t, G' u j (s + 1, t) = G' u j (s, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (G' u)) ∧ G' 0 = G 0 ∧ G' 1 = G 1 ∧
      ∀ j ∈ A, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i r, G' u j (s, 0) = b i (r, 0) →
        IsTransverseHit I (fun v => G' v j) (b i) (u, s) r by
    obtain ⟨G', e1, e2, e3, e4, e5, e6⟩ := key Finset.univ
    exact ⟨G', e1, e2, e3, e4, e5, fun j => e6 j (Finset.mem_univ j)⟩
  intro A
  induction A using Finset.induction with
  | empty => exact ⟨G, hG, hper, hband, rfl, rfl, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert j₀ A hj₀ ih =>
    obtain ⟨G', e1, e2, e3, e4, e5, e6⟩ := ih
    set D : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    set K : Set (ℝ × M) := ⋃ l ∈ ({j₀}ᶜ : Set (Fin k)), (fun z => (z.1, G' z.1 l z.2)) '' D
    have hK : IsClosed K := ((Set.toFinite _).isCompact_biUnion fun l _ =>
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
        (continuous_fst.prodMk (e1 l).continuous)).isClosed
    have hfr : ∀ u j s t, G' u j (s, t) = G' u j (Int.fract s, t) := fun u j s t => by
      have e := apply_add_int_of_periodic (e2 u j) ⌊s⌋ (Int.fract s) t
      rwa [Int.fract_add_floor] at e
    have hKmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l, l ≠ j₀ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
        (u, G' u l p) ∈ K := by
      intro u hu l hl p hp
      refine mem_biUnion (show l ∈ ({j₀}ᶜ : Set (Fin k)) from hl) ⟨(u, Int.fract p.1, p.2),
        ⟨hu, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hp⟩, ?_⟩
      exact Prod.ext rfl (hfr u l p.1 p.2).symm
    have havoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ 1 → (u, G' u j₀ (s, t)) ∉ K := by
      intro u hu s t ht hmem
      obtain ⟨l, hl, ⟨v, q⟩, hz, he⟩ := mem_iUnion₂.1 hmem
      obtain ⟨rfl, he'⟩ := Prod.mk.injEq .. ▸ he
      exact hl ((e3 v hu).2.2.2.1 l j₀ q.1 q.2 s t (abs_le.2 hz.2.2) ht he').1
    obtain ⟨F, f1, f2, f3, f4, f5, f6, f7⟩ := exists_transverse_perturbation hE o hb hbper
      (e1 j₀) (fun u => e2 u j₀) (fun u hu => (e3 u hu).comp_fin_one j₀) hK havoid
      (fun i s r => by show G' 0 j₀ (s, 0) ≠ _; rw [e4]; exact h0 j₀ i s r)
      (fun i s r => by show G' 1 j₀ (s, 0) ≠ _; rw [e5]; exact h1 j₀ i s r)
    refine ⟨fun u => update (G' u) j₀ (F u), fun j => ?_, fun u j s t => ?_, fun u hu => ?_, ?_,
      ?_, ?_⟩
    · rcases eq_or_ne j j₀ with rfl | hj
      · simpa using f1
      · simpa [update_of_ne hj] using e1 j
    · rcases eq_or_ne j j₀ with rfl | hj
      · simpa using f2 u s t
      · simpa [update_of_ne hj] using e2 u j s t
    · refine isBandFamily_of_forall_single (fun j => ?_) fun i j hij p p' hp hp' he => ?_
      · rcases eq_or_ne j j₀ with rfl | hj
        · simpa using f3 u hu
        · simpa [update_of_ne hj] using (e3 u hu).comp_fin_one j
      · rcases eq_or_ne i j₀ with rfl | hi
        · simp only [update_self, update_of_ne hij.symm] at he
          exact f4 u hu p.1 p.2 hp (he ▸ hKmem u hu j hij.symm p' hp')
        · rcases eq_or_ne j j₀ with rfl | hj
          · simp only [update_self, update_of_ne hij] at he
            exact f4 u hu p'.1 p'.2 hp' (he ▸ hKmem u hu i hij p hp)
          · simp only [update_of_ne hi, update_of_ne hj] at he
            exact hij ((e3 u hu).2.2.2.1 i j p.1 p.2 p'.1 p'.2 hp hp' he).1
    · show update (G' 0) j₀ (F 0) = G 0
      rw [f5, update_eq_self, e4]
    · show update (G' 1) j₀ (F 1) = G 1
      rw [f6, update_eq_self, e5]
    · intro j hj u hu s hs i r he
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · simp only [update_self] at he ⊢
        exact f7 u hu s hs i r he
      · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj')
        simp only [update_of_ne hne] at he ⊢
        exact e6 j hj' u hu s hs i r he

end Transparency

end Skein
