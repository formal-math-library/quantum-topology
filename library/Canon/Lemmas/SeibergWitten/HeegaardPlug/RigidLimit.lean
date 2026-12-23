/-
Sequences of solutions of index at most one follow one holomorphic disc.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.LevelIndex
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurvatureFollows
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscChain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowsMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideStrip

/-!
# Trajectories of index at most one

A sequence of solutions between two generators follows a chain of holomorphic discs, and each of
them has index at least one. So if the index of the solutions is at most one, there is at most one
disc.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_followsMeans`
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- A subsequence follows the same chain of discs. -/
theorem IsLevelChain.comp {P : PathSequence o} {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} {ε : ℝ} {m : ℕ} {s : ℕ → Fin m → ℝ}
    {q : Fin (m + 1) → SymmetricProductSpace S g × ℕ} {N : Fin m → ℂ → S → ℕ∞}
    {u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (h : IsLevelChain P F ε s q N u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsLevelChain (P.comp hφ) F ε (fun n => s (φ n)) q N u where
  exists_hasLimit j := by
    obtain ⟨B, E, h1, h2⟩ := h.exists_hasLimit j
    exact ⟨B, E, h1.comp hφ, h2⟩
  isLevel := h.isLevel
  exists_ne_zero := h.exists_ne_zero
  tendsto_sub i j hij := (h.tendsto_sub i j hij).comp hφ.tendsto_atTop
  exists_isNearLabel := by
    obtain ⟨R, hR⟩ := h.exists_isNearLabel
    exact ⟨R, (hφ.tendsto_atTop.eventually hR).mono fun n hn j t h1 h2 =>
      isNearLabel_comp_iff.2 (hn j t h1 h2)⟩

/-- **Trajectories of index at most one** follow one holomorphic disc, of index one, or none. -/
theorem exists_forall_followsMeans (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : ∀ n, IsClosed (A n)) (hAF : ∀ n, (F n).handles ⊆ A n)
    (hAt : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A n, ∃ t : ℝ, (|t - 1| < ε ∨ |t - 2| < ε) ∧
      (F 0).winding x = exp (2 * π / T * (t * I))) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hμ : ∀ (y x : SymmetricProductSpace S g)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)),
      IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u →
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
          ∃ μ, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j))
            y x u μ ∧ (1 ≤ μ ∨ μ = 0 ∧ ∀ w, u w = x))
    {C : (S × ℝ → ℝ) → ℝ} (hC : HasVacuumMeans F d C) :
    ∃ ε₁ > 0, ∀ D, ∃ R : ℕ → ℝ, ∀ ε < ε₁, (F 0).IsFine ε →
      ∀ (φ : ℕ → ℕ) (P : PathSequence o) (f : ℕ → ℤ) (q₀ q₁ : SymmetricProductSpace S g × ℕ),
        StrictMono φ → P.direction = d → (∀ n, R (φ n) ≤ P.strength n) →
          IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D P → (∀ n, f n ≤ 1) →
          (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) m s q N u
            (hc : IsLevelChain (P.comp hψ) (F 0) ε (m := m) s q N u) (μ n : Fin m → ℤ),
            q 0 = q₀ → q (Fin.last m) = q₁ →
            (∀ j, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j))
              (fun j => range (b j)) (q j.castSucc).1 (q j.succ).1 (u j) (μ j)) →
            (∀ j, HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
              (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u j, (hc.isLevel j).isWhitneyDisk⟩)
                (n j)) →
            ∀ᶠ i in atTop, ∑ j, (μ j + 2 * ((q j.succ).2 - (q j.castSucc).2 - n j)) ≤ f (ψ i) ∧
              (m = 0 → f (ψ i) = 0)) →
          q₀.1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) →
          q₁.1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) → q₁.2 < T →
          (∀ n, ∀ᶠ s in atBot, IsNearLabel P (F 0) ε q₀.1 q₀.2 n s) →
          (∀ n, ∀ᶠ s in atTop, IsNearLabel P (F 0) ε q₁.1 q₁.2 n s) →
            ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
              (q₀ = q₁ ∧ (∀ n, f (ψ n) = 0) ∧
                (∀ᶠ n in atTop, ∀ t, IsNearLabel (P.comp hψ) (F 0) ε q₀.1 q₀.2 n t) ∧
                FollowsMeans (fun n => F (φ (ψ n))) (P.comp hψ) C 0
                  fun h _ => ∫ s in (0 : ℝ)..1, ((points q₀.1).map fun p => h (p, 2 - s)).sum) ∨
              (∀ n, f (ψ n) = 1) ∧
                ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (s : ℕ → ℝ)
                  (N : ℂ → S → ℕ∞) (hu : IsWhitneyDisk (torus fun j => range (a j))
                    (torus fun j => range (b j)) q₀.1 q₁.1 u),
                  IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u ∧
                  HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j))
                    (fun j => range (b j)) q₀.1 q₁.1 u 1 ∧
                  HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
                    (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((q₁.2 : ℤ) - q₀.2) ∧
                  IsLevelChain (P.comp hψ) (F 0) ε (fun n (_ : Fin 1) => s n) ![q₀, q₁]
                    (fun _ => N) (fun _ => u) ∧
                  FollowsMeans (fun n => F (φ (ψ n))) (P.comp hψ) C s (discMean u) := by
  obtain ⟨ε₁, hε₁, hC⟩ := exists_forall_tendstoUniformly hD hF hC
  refine ⟨ε₁, hε₁, fun D => ?_⟩
  obtain ⟨R, hR⟩ := exists_forall_eq_zero_or_eq_top hD hF hA hAF hAt hd hd1 D
  refine ⟨R, fun ε hε hfine φ P f q₀ q₁ hφ hPd hPR hP hf hI hq₀ hq₁ hq₁T h₀ h₁ => ?_⟩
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
  replace hc : IsLevelChain (P.comp hψ) (F 0) ε s q N u := by
    refine ⟨fun j => ?_, hc.isLevel, hc.exists_ne_zero, hc.tendsto_sub, ?_⟩
    · obtain ⟨B, E, h1, h2⟩ := hc.exists_hasLimit j
      exact ⟨B, E, (hF.hasLimit_iff _).1 h1, h2⟩
    · obtain ⟨r, hr⟩ := hc.exists_isNearLabel
      exact ⟨r, hr.mono fun n hn j t h1 h2 => (hF.isNearLabel_iff _).1 (hn j t h1 h2)⟩
  -- each disc has index at least one
  choose μ hμ hμ1 using fun j => hμ _ _ (u j) (hc.isLevel j).isWhitneyDisk
    (hc.isLevel j).isHolomorphicDisk
  have hz {a : Fin g → Circle → S} (ha : ∀ j, Disjoint (range (a j)) (c.symm '' closedBall 0 2))
      (j : Fin g) : c.symm 0 ∉ range (a j) := fun h => disjoint_left.1 (ha j) h ⟨0, by simp, rfl⟩
  choose n hn hn1 hn2 using fun j => (hc.isLevel j).one_le_index (hz hD.disjoint_lower)
    (hz hD.disjoint_upper) (hc.exists_ne_zero j) (hμ1 j)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hI ψ hψ m s q N u hc μ n rfl rfl hμ hn)
  have hm : (m : ℤ) ≤ 1 := by
    refine le_trans ?_ ((hK K le_rfl).1.trans (hf (ψ K)))
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hn1 j
  -- the members with this index
  have hχ : StrictMono fun i => i + K := strictMono_id.add_const K
  have hf' (i : ℕ) := hK (i + K) (Nat.le_add_left K i)
  have hfol (h h1 h2 h3) := hC h h1 h2 h3 _ (hφ.comp (hψ.comp hχ)) ε _ D (P.comp (hψ.comp hχ)) hε
    hfine (hP.comp (hψ.comp hχ)) hPd fun _ hχ' s x k N B E =>
      hS _ ((hψ.comp hχ).comp hχ') s x k N B E
  replace hc := hc.comp hχ
  have hPd' : (P.comp (hψ.comp hχ)).direction = d := hPd
  refine ⟨_, hψ.comp hχ, ?_⟩
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · refine .inl ⟨rfl, fun i => (hf' i).2 rfl, ?_, fun h h1 h2 h3 ρ hρ hρs => ?_⟩
    · obtain ⟨r, hr⟩ := hc.exists_isNearLabel
      exact hr.mono fun n hn t => hn 0 t (fun i => i.elim0) fun i => i.elim0
    simp only [hPd', Pi.zero_apply, add_zero]
    exact (hfol h h1 h2 h3 ρ hρ hρs).2 _ q N u hc (fun p => by
      rwa [Subsingleton.elim (α := Fin 1) p (Fin.last 0)]) hq₀
  · have h1 (i : ℕ) : μ 0 + 2 * ((q 1).2 - (q 0).2 - n 0) ≤ f (ψ (i + K)) :=
      (Fin.sum_univ_one _).symm.trans_le (hf' i).1
    obtain ⟨h2, h3, h4⟩ := hn2 0 (((h1 0).trans (hf _)).antisymm (hn1 0))
    refine .inr ⟨fun i => (hf _).antisymm ((hn1 0).trans (h1 i)), u 0, fun i => s (i + K) 0, N 0,
      (hc.isLevel 0).isWhitneyDisk, (hc.isLevel 0).isHolomorphicDisk, h2 ▸ hμ 0, h3 ▸ hn 0, ?_,
      fun h h5 h6 h7 ρ hρ hρs => ?_⟩
    · have h5 (i : Fin 1) : 0 = i := Subsingleton.elim _ _
      rw [show ![q 0, q (Fin.last 1)] = q from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
        show (fun _ => N 0) = N from funext fun i => congrArg N (h5 i),
        show (fun _ => u 0) = u from funext fun i => congrArg u (h5 i),
        show (fun n _ => s (n + K) 0) = fun n => s (n + K) from
          funext fun n => funext fun i => congrArg (s (n + K)) (h5 i)]
      exact hc
    have h8 : ∀ p, ((q p).2 : ℝ) < T := by
      obtain ⟨n, -, hn, -⟩ := (hc.isLevel 0).exists_multiplicity
      exact Fin.forall_fin_two.2
        ⟨(Nat.cast_le.2 ((Nat.le_add_right _ n).trans hn)).trans_lt hq₁T, hq₁T⟩
    simp only [hPd']
    exact (hfol h h5 h6 h7 ρ hρ hρs).1 _ q N u hc h8 h4

end SeibergWitten.HeegaardPlug
