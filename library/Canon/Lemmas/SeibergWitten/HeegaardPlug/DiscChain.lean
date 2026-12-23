/-
The chain of holomorphic discs that a sequence of solutions follows.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LevelChain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelChain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OneLevel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Subsequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueLabel

/-!
# The chain of discs

A sequence of solutions that end at a generator of the Floer complex of a Heegaard diagram has a
subsequence that follows a chain of holomorphic discs.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugSequence.exists_isLevelChain`: one end is known.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.exists_levels`: solutions between two generators.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ} {P : PathSequence o}
  {ε : ℝ}

/-- About the times `r n` the subsequence `φ` follows the curve `N`, which consists of the disc `u`
and whole pages and joins the generators `p` and `q`. -/
private structure IsLevelAt (P : PathSequence o) {thin : Set (S × ℝ)}
    (F : PlugField o ι a b c thin T L) (ε : ℝ) (φ : ℕ → ℕ) (r : ℕ → ℝ) (N : ℂ → S → ℕ∞)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
    (p q : SymmetricProductSpace S g × ℕ) : Prop where
  strictMono : StrictMono φ
  exists_hasLimit : ∃ B E, HasLimit ((P.comp strictMono).shift r) F N B E ∧
    ((∃ ζ w, 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2) ∧ B ζ w ≠ 0) ∨
      (∃ ζ ∉ verticalStrip 0 1, ∃ z, (z, 2 - ζ.re) ∈ pageDomain a b {c.symm 0} (3 / 4) (9 / 4) ∧
        N ζ z ≠ 0) → ∃ k < q.2, IsLevel (c.symm 0) a b N u p.1 q.1 p.2 k)
  isLevel : IsLevel (c.symm 0) a b N u p.1 q.1 p.2 q.2
  exists_ne_zero (h : p.2 = q.2) :
    ∃ ζ ∈ verticalStrip 0 1, ∃ z ≠ c.symm 0, z ∉ points q.1 ∧ N ζ z ≠ 0
  mem_torus : p.1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)
  mem_torus' : q.1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)
  exists_above : ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
    ∀ n, ∀ t ∈ Ioo (r n) (r n + R n), IsNearLabel P F ε q.1 q.2 (φ n) t
  exists_below : ∃ (s : ℝ) (R : ℕ → ℝ), Tendsto R atTop atTop ∧
    ∀ n, ∀ t ∈ Ioo (r n - R n) (r n - s), IsNearLabel P F ε p.1 p.2 (φ n) t

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- The same holds for subsequences. -/
private theorem IsLevelAt.comp {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {φ ψ : ℕ → ℕ}
    {r : ℕ → ℝ} {N : ℂ → S → ℕ∞} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {p q : SymmetricProductSpace S g × ℕ} (h : IsLevelAt P F ε φ r N u p q) (hψ : StrictMono ψ) :
    IsLevelAt P F ε (φ ∘ ψ) (r ∘ ψ) N u p q where
  strictMono := h.strictMono.comp hψ
  exists_hasLimit := by
    obtain ⟨B, E, h1, h2⟩ := h.exists_hasLimit
    exact ⟨B, E, h1.comp hψ, h2⟩
  isLevel := h.isLevel
  exists_ne_zero := h.exists_ne_zero
  mem_torus := h.mem_torus
  mem_torus' := h.mem_torus'
  exists_above := by
    obtain ⟨R, hR, h1⟩ := h.exists_above
    exact ⟨R ∘ ψ, hR.comp hψ.tendsto_atTop, fun n => h1 (ψ n)⟩
  exists_below := by
    obtain ⟨s, R, hR, h1⟩ := h.exists_below
    exact ⟨s, R ∘ ψ, hR.comp hψ.tendsto_atTop, fun n => h1 (ψ n)⟩

/-- **A level** below a long interval near a generator. -/
private theorem IsPlugSequence.exists_isLevelAt (hD : IsPlugDiagram a b c T)
    (h : IsPlugSequence F A D P) (hP : ∀ n, 0 < P.strength n) (hε : (F 0).IsFine ε)
    (hS : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) x k N B E,
      IsLevelSequence (fun n => F (φ n)) (fun n => A (φ n)) D ((P.comp hφ).shift s) ε x k →
        HasLimit ((P.comp hφ).shift s) (F 0) N B E → ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source →
          ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {r R t : ℕ → ℝ} {q : SymmetricProductSpace S g × ℕ}
    (hq : q.1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hqT : q.2 < T)
    (hR : Tendsto R atTop atTop)
    (hn : ∀ n, ∀ s ∈ Ioo (r n) (r n + R n), IsNearLabel P (F 0) ε q.1 q.2 (φ n) s)
    (ht : Tendsto t atTop (𝓝 0)) (hnt : ∀ n, ¬ IsNearLabel P (F 0) ε q.1 q.2 (φ n) (t n + r n)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ N u p, IsLevelAt P (F 0) ε (φ ∘ ψ) (r ∘ ψ) N u p q ∧ p.2 < T ∧
      ∃ s, ¬ Tendsto (fun n => P.energy (φ (ψ n)) (r (ψ n) - s) (r (ψ n) + s) (A (φ (ψ n)))ᶜ)
        atTop (𝓝 0) := by
  have hc {φ : ℕ → ℕ} {hφ : StrictMono φ} {r : ℕ → ℝ} {n m k : ℕ} {x : SymmetricProductSpace S g}
      {s : ℝ} : IsNearLabel ((P.comp hφ).shift r) (F m) ε x k n s ↔
        IsNearLabel P (F 0) ε x k (φ n) (s + r n) := by
    rw [isNearLabel_shift_iff, isNearLabel_comp_iff, h.isThinning.isNearLabel_iff]
  have h1 : IsLevelSequence (fun n => F (φ n)) (fun n => A (φ n)) D ((P.comp hφ).shift r) ε q.1
      q.2 :=
    { (h.comp hφ).shift (fun n => hP (φ n)) r with
      isFine := (h.isThinning.isFine_iff _).2 hε
      mem_torus := hq
      lt := hqT
      exists_isNearLabel := ⟨R, hR, .of_forall fun n s hs => hc.2 (hn n _
        ⟨by linarith [hs.1], by linarith [hs.2]⟩)⟩ }
  obtain ⟨ψ, hψ, N, B, E, u, y, l, hL, hy, hl, hB, S₁, R', hR', h2⟩ := h1.exists_isLevel hD
    fun ψ hψ N B E hL => by
      have hL' := (h.isThinning.hasLimit_iff _).1 hL
      rw [h.isThinning.page_eq]
      exact hS _ (hφ.comp hψ) (r ∘ ψ) _ _ N B E (h1.comp hψ) hL'
  have hL' : HasLimit ((P.comp (hφ.comp hψ)).shift (r ∘ ψ)) (F 0) N B E :=
    (h.isThinning.hasLimit_iff _).1 hL
  obtain ⟨n, hn', hln, -⟩ := hl.exists_multiplicity
  have hlT : (l : ℝ) < T := (Nat.cast_le.2 ((Nat.le_add_right l n).trans hln)).trans_lt hqT
  obtain ⟨h3, s, hs⟩ := (h1.comp hψ).exists_not_tendsto_energy (N := N) (B := B) (E := E) hD
    ((h.isThinning.hasLimit_iff _).2 hL') (by
      rw [h.isThinning.page_eq]
      exact hS _ (hφ.comp hψ) (r ∘ ψ) _ _ N B E (h1.comp hψ) hL') (y := y) (l := l) hR'
    (fun n s hs => (h.isThinning.isNearLabel_iff _).2
      ((h.isThinning.isNearLabel_iff _).1 (h2 n s hs)))
    (ht.comp hψ.tendsto_atTop) fun n hn => hnt (ψ n) ((hc (hφ := hφ.comp hψ) (r := r ∘ ψ)).1 hn)
  refine ⟨ψ, hψ, N, u, (y, l), ⟨hφ.comp hψ, ⟨B, E, hL', hB⟩, hl, fun hlk => ?_, hy, hq,
    ⟨R ∘ ψ, hR.comp hψ.tendsto_atTop, fun n => hn (ψ n)⟩, S₁, R', hR', fun n t ht => ?_⟩, hlT, s,
      ?_⟩
  · by_contra! h4
    exact h3 ⟨hlk, h4⟩
  · have h4 := (hc (hφ := hφ.comp hψ) (r := r ∘ ψ)).1 (h2 n (t - r (ψ n))
      ⟨by linarith [show r (ψ n) - R' n < t from ht.1], by
        linarith [show t < r (ψ n) - S₁ from ht.2]⟩)
    simpa using h4
  · refine fun h4 => hs (h4.congr fun n => ?_)
    rw [sub_eq_neg_add, add_comm _ s]
    exact ((P.comp (hφ.comp hψ)).energy_shift (r ∘ ψ) n (-s) s _).symm

/-- The chain of discs, if each path is near at most one generator at each time. -/
private theorem IsPlugSequence.exists_isLevelChain_of_forall (hD : IsPlugDiagram a b c T)
    (h : IsPlugSequence F A D P) (hP : ∀ n, 0 < P.strength n) (hε : (F 0).IsFine ε)
    (hu : ∀ n, ∀ x ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)),
      ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ (k l : ℕ) (s : ℝ),
        IsNearLabel P (F 0) ε x k n s → IsNearLabel P (F 0) ε y l n s → x = y ∧ k = l)
    (hS : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) x k N B E,
      IsLevelSequence (fun n => F (φ n)) (fun n => A (φ n)) D ((P.comp hφ).shift s) ε x k →
        HasLimit ((P.comp hφ).shift s) (F 0) N B E → ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source →
          ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤) {p : SymmetricProductSpace S g × ℕ}
    (hp : p.1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hk : p.2 < T)
    (h₁ : ∀ n, ∀ᶠ s in atTop, IsNearLabel P (F 0) ε p.1 p.2 n s) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (m : ℕ) (s : ℕ → Fin m → ℝ)
      (q : Fin (m + 1) → SymmetricProductSpace S g × ℕ) (N : Fin m → ℂ → S → ℕ∞)
      (u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)), q (Fin.last m) = p ∧
        (q 0).1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) ∧
          IsLevelChain (P.comp hφ) (F 0) ε s q N u := by
  let Q := {q : SymmetricProductSpace S g × ℕ //
    q.1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) ∧ q.2 < T}
  have hQ : Finite Q :=
    (((finite_generators hD.isCurveFamily_lower hD.isCurveFamily_upper hD.crosses).prod
      ((finite_lt_nat ⌈T⌉₊).subset fun k (hk : (k : ℝ) < T) => Nat.lt_ceil.2 hk)).subset
        fun q hq => hq).to_subtype
  let near (q : Q) (n : ℕ) (s : ℝ) : Prop :=
    ∀ᶠ t in 𝓝 s, IsNearLabel P (F 0) ε q.1.1 q.1.2 n t
  choose e he heD hee using fun n => h.exists_energy_eq (hP n)
  have hlevel (φ : ℕ → ℕ) (r R : ℕ → ℝ) (q : Q) (hφ : StrictMono φ) (hR : Tendsto R atTop atTop)
      (hq : ∀ n, ∀ s ∈ Ioo (r n) (r n + R n), near q (φ n) s) (hq' : ∀ n, ¬ near q (φ n) (r n)) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (w : (ℂ → S → ℕ∞) ×
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) × (SymmetricProductSpace S g × ℕ) ×
          (SymmetricProductSpace S g × ℕ)) (q' : Q),
        IsLevelAt P (F 0) ε (φ ∘ ψ) (r ∘ ψ) w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
        (∃ s, ¬ Tendsto (fun n => e (φ (ψ n)) (r (ψ n) + s) - e (φ (ψ n)) (r (ψ n) - s))
          atTop (𝓝 0)) ∧
        ∃ (s : ℝ) (R' : ℕ → ℝ), Tendsto R' atTop atTop ∧
          ∀ n, ∀ t ∈ Ioo (r (ψ n) - R' n) (r (ψ n) - s), near q' (φ (ψ n)) t := by
    have ht (n : ℕ) : ∃ t : ℝ, |t| < 1 / ((n : ℝ) + 1) ∧
        ¬ IsNearLabel P (F 0) ε q.1.1 q.1.2 (φ n) (t + r n) := by
      by_contra! h1
      refine hq' n ?_
      filter_upwards [ball_mem_nhds (r n) (by positivity : 0 < 1 / ((n : ℝ) + 1))] with t ht
      simpa using h1 (t - r n) ht
    choose t ht ht' using ht
    obtain ⟨ψ, hψ, N, u, p, hp, hpT, s, hs⟩ := h.exists_isLevelAt hD hP hε hS hφ q.2.1 q.2.2 hR
      (fun n s hs => (hq n s hs).self_of_nhds) (squeeze_zero_norm (fun n => (ht n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat) ht'
    obtain ⟨s', R', hR', h1⟩ := hp.exists_below
    simp only [hee] at hs
    refine ⟨ψ, hψ, (N, u, p, q.1), ⟨p, hp.mem_torus, hpT⟩, hp, ⟨s, hs⟩, s', R', hR',
      fun n t ht => ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht using h1 n t ht
  obtain ⟨φ, m, r, w, q, S₀, hφ, hm, hw, hr, hq⟩ :=
    EmbeddedContact.exists_levels_of_forall_exists (Q := Q) (near := near) (e := e) (D := D)
      (p := ⟨p, hp, hk⟩) (W := (ℂ → S → ℕ∞) × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) ×
        (SymmetricProductSpace S g × ℕ) × (SymmetricProductSpace S g × ℕ))
      (lim := fun φ r w => IsLevelAt P (F 0) ε φ r w.1 w.2.1 w.2.2.1 w.2.2.2) he heD
      (fun φ r w hw ψ hψ => hw.comp hψ) (fun q n => isOpen_setOfPred_eventually_nhds) hlevel
      fun n => by
        obtain ⟨s, hs⟩ := eventually_atTop.1 (h₁ n)
        filter_upwards [eventually_gt_atTop s] with t ht
        filter_upwards [lt_mem_nhds ht] with t ht using hs t ht.le
  -- the generators of the levels
  have hfar (C : ℝ) : ∀ᶠ n in atTop, ∀ i j, i < j → C < r n j - r n i :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i < j
      · exact ((hr i j hij).eventually_gt_atTop C).mono fun n hn _ => hn
      · exact .of_forall fun n h => absurd h hij
  have hS₀ := le_abs_self S₀
  have hS₁ := neg_abs_le S₀
  have hup (j : Fin m) : (w j).2.2.2 = (q j.succ).1 := by
    obtain ⟨R, hR, h1⟩ := (hw j).exists_above
    obtain ⟨n, ⟨hn, hnr⟩, hnR⟩ := ((hq.and (hfar (2 * |S₀| + 1))).and
      (hR.eventually_gt_atTop (|S₀| + 1))).exists
    refine Prod.ext_iff.2 (hu (φ n) _ (hw j).mem_torus' _ (q j.succ).2.1 _ _ _
      (h1 n (r n j + |S₀| + 1) ⟨by linarith, by linarith⟩)
      (hn j.succ _ (fun i hi => ?_) fun i hi => ?_).self_of_nhds)
    · obtain rfl | hij := (Fin.castSucc_lt_succ_iff.1 hi).eq_or_lt
      · linarith
      · linarith [hnr i j hij]
    · linarith [hnr j i (Fin.succ_le_castSucc_iff.1 hi)]
  have hlow (j : Fin m) : (w j).2.2.1 = (q j.castSucc).1 := by
    obtain ⟨s, R, hR, h1⟩ := (hw j).exists_below
    have hs := le_abs_self s
    have hs' := abs_nonneg s
    obtain ⟨n, ⟨hn, hnr⟩, hnR⟩ := ((hq.and (hfar (2 * |S₀| + |s| + 1))).and
      (hR.eventually_gt_atTop (|S₀| + |s| + 1))).exists
    refine Prod.ext_iff.2 (hu (φ n) _ (hw j).mem_torus _ (q j.castSucc).2.1 _ _ _
      (h1 n (r n j - |S₀| - |s| - 1) ⟨by linarith, by linarith⟩)
      (hn j.castSucc _ (fun i hi => ?_) fun i hi => ?_).self_of_nhds)
    · linarith [hnr i j (Fin.castSucc_lt_castSucc_iff.1 hi)]
    · obtain rfl | hij := (Fin.castSucc_le_castSucc_iff.1 hi).eq_or_lt
      · linarith
      · linarith [hnr j i hij]
  refine ⟨φ, hφ, m, r, fun j => (q j).1, fun j => (w j).1, fun j => (w j).2.1,
    congrArg Subtype.val hm, (q 0).2.1, ⟨fun j => ?_, fun j => ?_, fun j h => ?_, hr, S₀, ?_⟩⟩
  · rw [← hup, ← hlow]
    exact (hw j).exists_hasLimit
  · rw [← hup, ← hlow]
    exact (hw j).isLevel
  · rw [← hup] at h ⊢
    rw [← hlow] at h
    exact (hw j).exists_ne_zero h
  · filter_upwards [hq] with n hn j t h1 h2
    exact isNearLabel_comp_iff.2 (hn j t h1 h2).self_of_nhds

variable (hD : IsPlugDiagram a b c T) (h : IsPlugSequence F A D P) (hε : (F 0).IsFine ε)
  (hS : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) x k N B E,
    IsLevelSequence (fun n => F (φ n)) (fun n => A (φ n)) D ((P.comp hφ).shift s) ε x k →
      HasLimit ((P.comp hφ).shift s) (F 0) N B E → ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source →
        ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤)
include hD h hε hS

/-- **The chain of discs** that a sequence of solutions follows, if these end at a generator. -/
theorem IsPlugSequence.exists_isLevelChain {p : SymmetricProductSpace S g × ℕ}
    (hp : p.1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hk : p.2 < T)
    (h₁ : ∀ n, ∀ᶠ s in atTop, IsNearLabel P (F 0) ε p.1 p.2 n s) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (m : ℕ) (s : ℕ → Fin m → ℝ)
      (q : Fin (m + 1) → SymmetricProductSpace S g × ℕ) (N : Fin m → ℂ → S → ℕ∞)
      (u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)), q (Fin.last m) = p ∧
        (q 0).1 ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) ∧
          IsLevelChain (P.comp hφ) (F 0) ε s q N u := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((P.tendsto_strength.eventually_gt_atTop 0).and
    (h.eventually_eq_of_isNearLabel hD hε))
  have hχ : StrictMono (· + K) := fun i j hij => Nat.add_lt_add_right hij K
  have hn {n m k : ℕ} {x : SymmetricProductSpace S g} {s : ℝ} :
      IsNearLabel (P.comp hχ) (F m) ε x k n s ↔ IsNearLabel P (F 0) ε x k (n + K) s := by
    rw [isNearLabel_comp_iff, h.isThinning.isNearLabel_iff]
  obtain ⟨φ, hφ, m, s, q, N, u, hm, h0, hc⟩ := (h.comp hχ).exists_isLevelChain_of_forall hD
    (fun n => (hK (n + K) (Nat.le_add_left K n)).1) ((h.isThinning.isFine_iff _).2 hε)
    (fun n x hx y hy k l s hxk hyl => (hK (n + K) (Nat.le_add_left K n)).2 x hx y hy k l s
      (hn.1 hxk) (hn.1 hyl)) (fun φ hφ s x k N B E h1 h2 => by
        rw [h.isThinning.page_eq]
        exact hS _ (hχ.comp hφ) s x k N B E h1 ((h.isThinning.hasLimit_iff _).1 h2)) hp hk
    fun n => (h₁ (n + K)).mono fun s hs => hn.2 hs
  refine ⟨_, hχ.comp hφ, m, s, q, N, u, hm, h0, fun j => ?_, hc.isLevel, hc.exists_ne_zero,
    hc.tendsto_sub, ?_⟩
  · obtain ⟨B, E, h1, h2⟩ := hc.exists_hasLimit j
    exact ⟨B, E, (h.isThinning.hasLimit_iff _).1 h1, h2⟩
  · obtain ⟨R, hR⟩ := hc.exists_isNearLabel
    exact ⟨R, hR.mono fun n hn j t h1 h2 => (h.isThinning.isNearLabel_iff _).1 (hn j t h1 h2)⟩

/-- **The chain of discs** that a sequence of solutions between two generators follows. -/
theorem IsPlugSequence.exists_levels {q₀ q₁ : SymmetricProductSpace S g × ℕ}
    (hq₀ : q₀.1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hq₁ : q₁.1 ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hk : q₁.2 < T)
    (h₀ : ∀ n, ∀ᶠ s in atBot, IsNearLabel P (F 0) ε q₀.1 q₀.2 n s)
    (h₁ : ∀ n, ∀ᶠ s in atTop, IsNearLabel P (F 0) ε q₁.1 q₁.2 n s) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (m : ℕ) (s : ℕ → Fin m → ℝ)
      (q : Fin (m + 1) → SymmetricProductSpace S g × ℕ) (N : Fin m → ℂ → S → ℕ∞)
      (u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)), q 0 = q₀ ∧
        q (Fin.last m) = q₁ ∧ IsLevelChain (P.comp hφ) (F 0) ε s q N u := by
  obtain ⟨φ, hφ, m, s, q, N, u, hm, h0, hc⟩ := h.exists_isLevelChain hD hε hS hq₁ hk h₁
  refine ⟨φ, hφ, m, s, q, N, u, ?_, hm, hc⟩
  obtain ⟨R, hR⟩ := hc.exists_isNearLabel
  obtain ⟨n, hn, hn'⟩ := (hR.and (hφ.tendsto_atTop.eventually
    (h.eventually_eq_of_isNearLabel hD hε))).exists
  obtain ⟨t, ht, ht'⟩ := ((h₀ (φ n)).and
    (eventually_all.2 fun i : Fin m => eventually_lt_atBot (s n i - R))).exists
  exact Prod.ext_iff.2 (hn' _ h0 _ hq₀ _ _ t (isNearLabel_comp_iff.1 (hn 0 t
    (fun i hi => absurd hi (Fin.not_lt_zero _)) fun i _ => by linarith [ht' i])) ht)

end SeibergWitten.HeegaardPlug
