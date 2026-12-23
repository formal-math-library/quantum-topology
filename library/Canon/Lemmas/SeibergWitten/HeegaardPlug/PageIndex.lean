/-
Sequences of solutions which pass through a page have index at least two.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.LevelIndex
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscChain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLevel

/-!
# Trajectories through a page

A sequence of solutions between two generators follows a chain of holomorphic discs.  If the spinor
is small on a page outside the plug, a whole page belongs to it, and pages have index two.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_isLevelChain`: if the index is two, there is nothing
  else.
* `SeibergWitten.HeegaardPlug.exists_forall_two_le`: the index is at least two.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set
open SymmetricProductSpace
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
  (hA : ∀ n, IsClosed (A n)) (hAF : ∀ n, (F n).handles ⊆ A n)
  (hAt : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A n, ∃ t : ℝ, (|t - 1| < ε ∨ |t - 2| < ε) ∧
    (F 0).winding x = exp (2 * π / T * (t * I))) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1) (D : ℝ)
  (hμ : ∀ (y x : SymmetricProductSpace S g)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)),
    IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u →
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        ∃ μ, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j))
          y x u μ ∧ (1 ≤ μ ∨ μ = 0 ∧ ∀ w, u w = x))

include hD hF hA hAF hAt hd hd1 hμ

/-- **Trajectories through a page** of index at most two follow this page, and no disc. -/
theorem exists_forall_isLevelChain :
    ∃ R : ℕ → ℝ, ∀ ε, (F 0).IsFine ε →
      ∀ (φ : ℕ → ℕ) (P : PathSequence o) (f : ℕ → ℤ) (q₀ q₁ : SymmetricProductSpace S g × ℕ),
        StrictMono φ → P.direction = d → (∀ n, R (φ n) ≤ P.strength n) →
          IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D P → (∀ n, f n ≤ 2) →
          (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) m s q N u
            (hc : IsLevelChain (P.comp hψ) (F 0) ε (m := m) s q N u) (μ n : Fin m → ℤ),
            q 0 = q₀ → q (Fin.last m) = q₁ →
            (∀ j, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j))
              (fun j => range (b j)) (q j.castSucc).1 (q j.succ).1 (u j) (μ j)) →
            (∀ j, HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
              (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u j, (hc.isLevel j).isWhitneyDisk⟩)
                (n j)) →
            ∀ᶠ i in atTop, ∑ j, (μ j + 2 * ((q j.succ).2 - (q j.castSucc).2 - n j)) ≤ f (ψ i)) →
          q₀.1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) →
          q₁.1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) → q₁.2 < T →
          (∀ n, ∀ᶠ s in atBot, IsNearLabel P (F 0) ε q₀.1 q₀.2 n s) →
          (∀ n, ∀ᶠ s in atTop, IsNearLabel P (F 0) ε q₁.1 q₁.2 n s) →
          (∀ n, ∃ t, ∃ y ∈ (F 0).slab (11 / 4) (13 / 4), ε ≤ ‖(F 0).winding y‖ ∧
            (t, y) ∈ P.smallSet n) →
            ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (s : ℕ → ℝ) (N : ℂ → S → ℕ∞)
              (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)),
              q₁ = (q₀.1, q₀.2 + 1) ∧ (∀ᶠ n in atTop, f (ψ n) = 2) ∧ (∀ w, u w = q₀.1) ∧
                IsLevelChain (P.comp hψ) (F 0) ε (fun n (_ : Fin 1) => s n) ![q₀, q₁]
                  (fun _ => N) fun _ => u := by
  obtain ⟨R, hR⟩ := exists_forall_eq_zero_or_eq_top hD hF hA hAF hAt hd hd1 D
  refine ⟨R, fun ε hfine φ P f q₀ q₁ hφ hPd hPR hP hf hI hq₀ hq₁ hq₁T h₀ h₁ ht => ?_⟩
  have hS (χ : ℕ → ℕ) (hχ : StrictMono χ) (s : ℕ → ℝ) (x k N B E)
      (h1 : IsLevelSequence (fun n => F (φ (χ n))) (fun n => A (φ (χ n))) D ((P.comp hχ).shift s) ε
        x k) (h2 : HasLimit ((P.comp hχ).shift s) (F 0) N B E) (ζ : ℂ) (p : S)
      (h3 : (p, 2 - ζ.re) ∈ (F 0).page.source) (h4 : ζ.re < 0 ∨ 1 < ζ.re) :
      N ζ p = 0 ∨ N ζ p = ⊤ :=
    hR (φ ∘ χ) (hφ.comp hχ) ((P.comp hχ).shift s) ε x k N B E hPd (fun n => hPR (χ n)) h1
      ((hF.hasLimit_iff _).2 h2) ζ p h3 h4
  -- the chain of discs
  obtain ⟨ψ, hψ, m, s, q, N, u, rfl, rfl, hc⟩ := hP.exists_levels hD ((hF.isFine_iff _).2 hfine)
    (fun χ hχ s x k N B E h1 h2 ζ p h3 => hS χ hχ s x k N B E h1 ((hF.hasLimit_iff _).1 h2) ζ p
      (by rwa [← hF.page_eq (φ 0)])) hq₀ hq₁ hq₁T
    (fun n => (h₀ n).mono fun s => (hF.isNearLabel_iff _).2)
    fun n => (h₁ n).mono fun s => (hF.isNearLabel_iff _).2
  have hc' (k : ℕ) : IsLevelChain (P.comp hψ) (F k) ε s q N u := by
    refine ⟨fun j => ?_, hc.isLevel, hc.exists_ne_zero, hc.tendsto_sub, ?_⟩
    · obtain ⟨B, E, h1, h2⟩ := hc.exists_hasLimit j
      exact ⟨B, E, (hF.hasLimit_iff _).2 ((hF.hasLimit_iff _).1 h1), h2⟩
    · obtain ⟨r, hr⟩ := hc.exists_isNearLabel
      exact ⟨r, hr.mono fun n hn j t h1 h2 =>
        (hF.isNearLabel_iff _).2 ((hF.isNearLabel_iff _).1 (hn j t h1 h2))⟩
  -- each disc has index at least one
  choose μ hμ hμ1 using fun j => hμ _ _ (u j) (hc.isLevel j).isWhitneyDisk
    (hc.isLevel j).isHolomorphicDisk
  have hz {a : Fin g → Circle → S} (ha : ∀ j, Disjoint (range (a j)) (c.symm '' closedBall 0 2))
      (j : Fin g) : c.symm 0 ∉ range (a j) := fun h => disjoint_left.1 (ha j) h ⟨0, by simp, rfl⟩
  choose n hn hn1 _ using fun j => (hc.isLevel j).one_le_index (hz hD.disjoint_lower)
    (hz hD.disjoint_upper) (hc.exists_ne_zero j) (hμ1 j)
  let e (j : Fin m) : ℤ := μ j + 2 * ((q j.succ).2 - (q j.castSucc).2 - n j)
  have hi : ∀ᶠ i in atTop, ∑ j, e j ≤ f (ψ i) := hI ψ hψ m s q N u (hc' 0) μ n rfl rfl hμ hn
  -- one of them has a whole page
  obtain ⟨j, hj⟩ := (hc' _).exists_lt_of_mem_smallSet hD (hP.comp hψ)
    ((hF.isFine_iff _).2 hfine) hq₀ hn (Frequently.of_forall fun i => by
      obtain ⟨t, y, hy, hy0, hyt⟩ := ht (ψ i)
      exact ⟨t, y, by simpa only [PlugField.slab, PlugField.slice, hF.winding_eq] using hy,
        by rwa [hF.winding_eq], hyt⟩)
  have h1 : (m : ℤ) - 1 + e j ≤ ∑ j, e j := by
    rw [← Finset.add_sum_erase _ e (Finset.mem_univ j), add_comm]
    refine add_le_add_right (le_trans ?_ (Finset.card_nsmul_le_sum _ e 1 fun j _ => hn1 j)) _
    simp [Finset.card_erase_of_mem, Nat.cast_pred j.pos]
  have h2 : 0 ≤ μ j := by
    obtain h2 | ⟨h2, -⟩ := hμ1 j <;> omega
  have h3 : e j = μ j + 2 * ((q j.succ).2 - (q j.castSucc).2 - n j) := rfl
  have hm := j.pos
  obtain ⟨i, h4⟩ := hi.exists
  have h5 := hf (ψ i)
  obtain rfl : m = 1 := by omega
  obtain rfl : j = 0 := Subsingleton.elim _ _
  obtain h6 | ⟨h6, h7⟩ := hμ1 0
  · omega
  have h8 := eq_zero_of_forall_eq (hc.isLevel 0).isWhitneyDisk h7 (hz hD.disjoint_lower)
    (hz hD.disjoint_upper) (hn 0)
  have h9 := (hc.isLevel 0).isWhitneyDisk.1 ⟨-I, by simp⟩ rfl
  replace h3 : e 0 = μ 0 + 2 * ((q 1).2 - (q 0).2 - n 0) := h3
  replace hj : ((q 0).2 : ℤ) + n 0 < (q 1).2 := hj
  refine ⟨ψ, hψ, fun i => s i 0, N 0, u 0, Prod.ext ((h7 _).symm.trans h9)
    (by omega : (q 1).2 = (q 0).2 + 1), hi.mono fun i hi => (hf _).antisymm (by omega),
      fun w => (h7 w).trans ((h7 _).symm.trans h9), ?_⟩
  have h10 (i : Fin 1) : 0 = i := Subsingleton.elim _ _
  rw [show ![q 0, q (Fin.last 1)] = q from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
    show (fun _ => N 0) = N from funext fun i => congrArg N (h10 i),
    show (fun _ => u 0) = u from funext fun i => congrArg u (h10 i),
    show (fun n _ => s n 0) = s from funext fun n => funext fun i => congrArg (s n) (h10 i)]
  exact hc' 0

/-- **Trajectories through a page** have index at least two, and if it is two, they consist of one
whole page. -/
theorem exists_forall_two_le :
    ∃ R : ℕ → ℝ, ∀ ε, (F 0).IsFine ε →
      ∀ (φ : ℕ → ℕ) (P : PathSequence o) (f : ℕ → ℤ) (q₀ q₁ : SymmetricProductSpace S g × ℕ),
        StrictMono φ → P.direction = d → (∀ n, R (φ n) ≤ P.strength n) →
          IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D P →
          (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) m s q N u
            (hc : IsLevelChain (P.comp hψ) (F 0) ε (m := m) s q N u) (μ n : Fin m → ℤ),
            q 0 = q₀ → q (Fin.last m) = q₁ →
            (∀ j, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j))
              (fun j => range (b j)) (q j.castSucc).1 (q j.succ).1 (u j) (μ j)) →
            (∀ j, HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
              (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u j, (hc.isLevel j).isWhitneyDisk⟩)
                (n j)) →
            ∀ᶠ i in atTop, ∑ j, (μ j + 2 * ((q j.succ).2 - (q j.castSucc).2 - n j)) ≤ f (ψ i)) →
          q₀.1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) →
          q₁.1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) → q₁.2 < T →
          (∀ n, ∀ᶠ s in atBot, IsNearLabel P (F 0) ε q₀.1 q₀.2 n s) →
          (∀ n, ∀ᶠ s in atTop, IsNearLabel P (F 0) ε q₁.1 q₁.2 n s) →
          (∀ n, ∃ t, ∃ y ∈ (F 0).slab (11 / 4) (13 / 4), ε ≤ ‖(F 0).winding y‖ ∧
            (t, y) ∈ P.smallSet n) →
            ∀ᶠ n in atTop, 2 ≤ f n ∧ (f n = 2 → q₁ = (q₀.1, q₀.2 + 1)) := by
  obtain ⟨R, hR⟩ := exists_forall_isLevelChain hD hF hA hAF hAt hd hd1 D hμ
  refine ⟨R, fun ε hfine φ P f q₀ q₁ hφ hPd hPR hP hI hq₀ hq₁ hq₁T h₀ h₁ ht => ?_⟩
  by_contra h
  -- the members at which the claim fails
  obtain ⟨χ, hχ, hχf⟩ := extraction_of_frequently_atTop (not_eventually.1 h)
  obtain ⟨ψ, hψ, -, -, -, h1, h2, -⟩ := hR ε hfine _ (P.comp hχ) (fun n => f (χ n)) q₀ q₁
    (hφ.comp hχ) hPd (fun n => hPR _) (hP.comp hχ) (fun n => by
      by_contra! h1
      exact hχf n ⟨h1.le, fun h2 => absurd h2 h1.ne'⟩)
    (fun ψ hψ => hI _ (hχ.comp hψ)) hq₀ hq₁ hq₁T
    (fun n => (h₀ _).mono fun _ => isNearLabel_comp_iff.2)
    (fun n => (h₁ _).mono fun _ => isNearLabel_comp_iff.2) fun n => ht _
  obtain ⟨n, hn⟩ := h2.exists
  exact hχf _ ⟨hn.ge, fun _ => h1⟩

end SeibergWitten.HeegaardPlug
