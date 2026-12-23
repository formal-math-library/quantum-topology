/-
The first label of solutions whose last label is known.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LateLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLimit

/-!
# The first label of a sequence of solutions

Solutions that end near a generator follow a chain of holomorphic discs. So they begin near a
generator, too, and its action and its degree are smaller if there is a disc.

## Main results

* `SeibergWitten.HeegaardPlug.action_lt_of_isLevel`: discs raise the action.
* `SeibergWitten.HeegaardPlug.exists_forall_isLevelChain_of_isNearLabel`: the chain of discs.
* `SeibergWitten.HeegaardPlug.exists_forall_frequently_hasLabel`: **the first label**.
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S]
  [ConnectedSpace S] [RiemannSurface S] in
/-- All fields of the sequence have the same actions. -/
theorem IsThinning.action_eq (hF : IsThinning F) (n : ℕ) : (F n).action = (F 0).action := by
  have h1 : (F n).lineLength = (F 0).lineLength := funext fun p => by
    rw [PlugField.lineLength, hF.form_eq n, hF.page_eq n]
    rfl
  exact funext fun x => by rw [PlugField.action, h1, PlugField.action]

omit [CompactSpace S] in
/-- **The action along a level**: it grows, with the number of zeros near the short orbit. -/
theorem action_lt_of_isLevel {z : S} {N : ℂ → S → ℕ∞}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {y x : SymmetricProductSpace S g}
    {l k : ℕ} (h : IsLevel z a b N u y x l k) (hza : ∀ j, z ∉ range (a j))
    (hzb : ∀ j, z ∉ range (b j))
    (hN : l = k → ∃ ζ ∈ HadamardThreeLines.verticalStrip 0 1, ∃ p ≠ z, p ∉ points x ∧ N ζ p ≠ 0)
    {f : SymmetricProductSpace S g → ℝ}
    (hf : ∀ n : ℕ, HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
      (fun j => range (b j)) z (Quot.mk _ ⟨u, h.isWhitneyDisk⟩) n →
        (∀ w, u w = x) ∨ f y < f x + n) : f y + l < f x + k := by
  obtain ⟨n, hn, hlk, -⟩ := h.exists_multiplicity
  obtain hu | hu := hf n hn
  · obtain ⟨m, hm, h1, -⟩ := h.one_le_index hza hzb hN (μ := 0) (.inr ⟨rfl, hu⟩)
    rw [eq_zero_of_forall_eq h.isWhitneyDisk hu hza hzb hm] at h1
    rw [← h.isWhitneyDisk.1 ⟨-I, by simp⟩ rfl, hu, add_lt_add_iff_left, Nat.cast_lt]
    omega
  · have := (Nat.cast_le (α := ℝ)).2 hlk
    push_cast at this
    linarith

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S]
  [ConnectedSpace S] [RiemannSurface S] in
/-- Neighbourhoods of the handles for a subsequence. -/
theorem IsShrinking.comp (h : IsShrinking F A) (hF : IsThinning F) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsShrinking (fun n => F (φ n)) fun n => A (φ n) where
  isClosed n := h.isClosed _
  handles_subset n := h.handles_subset _
  eventually_notMem x hx := by
    rw [hF.visible_eq] at hx
    exact (hφ.tendsto_atTop.prodMap tendsto_id).eventually (h.eventually_notMem x hx)
  eventually_time ε hε := by
    rw [hF.winding_eq]
    exact hφ.tendsto_atTop.eventually (h.eventually_time ε hε)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- The chains of discs are the same for all fields of the sequence. -/
theorem IsThinning.isLevelChain_iff (hF : IsThinning F) (n : ℕ) {P : PathSequence o} {ε : ℝ} {m : ℕ}
    {s : ℕ → Fin m → ℝ} {q : Fin (m + 1) → SymmetricProductSpace S g × ℕ} {N : Fin m → ℂ → S → ℕ∞}
    {u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} :
    IsLevelChain P (F n) ε s q N u ↔ IsLevelChain P (F 0) ε s q N u := by
  have h1 (i j : ℕ) (h : IsLevelChain P (F i) ε s q N u) : IsLevelChain P (F j) ε s q N u := by
    refine ⟨fun k => ?_, h.isLevel, h.exists_ne_zero, h.tendsto_sub, ?_⟩
    · obtain ⟨B, E, h1, h2⟩ := h.exists_hasLimit k
      exact ⟨B, E, (hF.hasLimit_iff j).2 ((hF.hasLimit_iff i).1 h1), h2⟩
    · obtain ⟨r, hr⟩ := h.exists_isNearLabel
      exact ⟨r, hr.mono fun n hn k t h1 h2 =>
        (hF.isNearLabel_iff j).2 ((hF.isNearLabel_iff i).1 (hn k t h1 h2))⟩
  exact ⟨h1 n 0, h1 0 n⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace S] [ConnectedSpace S] in
/-- Read backwards, a trajectory ends near the generator near which it begins. -/
theorem PlugField.IsThin.eventually_isNearLabel {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} (hF : F.IsThin) (hD : IsPlugDiagram a b c T) {ε : ℝ}
    (hε : F.IsFine ε) {y : SymmetricProductSpace S g} {k n : ℕ} {P : PathSequence o}
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hPF : P.field n = F.toExactField) (hP : MonopoleFloer.IsSmoothFamily (P.path n)) {r : ℝ}
    {z : ℝ → MonopoleFloer.Field M} (hz : ∀ t, (P.path n t).2 = (√r)⁻¹ • (z (-t)).2)
    (h : ∀ᶠ t in atBot, z t ∈ F.labelSet P.direction ε r y k) :
    ∀ᶠ s in atTop, IsNearLabel P F ε y k n s := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (tendsto_neg_atTop_atBot.eventually h)
  filter_upwards [eventually_ge_atTop (t₀ + 1)] with s hs
  refine hF.isNearLabel_of_hasLabel hD hε hy hPF hP fun t ht => ?_
  obtain ⟨x, hx, hxl, hxz⟩ := ht₀ t (by linarith [(abs_le.1 ht).1])
  exact ⟨x, hx, hxl, fun w => hz t ▸ (hxz w).le.trans (by norm_num)⟩

/-- **The chain of discs** of solutions that end near a generator: along a subsequence they begin
near its first corner. -/
theorem exists_forall_isLevelChain_of_isNearLabel (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hact : ∀ (y x : SymmetricProductSpace S g) u
      (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u) (n : ℕ),
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) n →
            (∀ w, u w = x) ∨ (F 0).action y < (F 0).action x + n)
    {Q : Set (SymmetricProductSpace S g)}
    (hQ : Q ⊆ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hQd : ∀ y, ∀ x ∈ Q, ∀ u, IsWhitneyDisk (torus fun j => range (a j))
      (torus fun j => range (b j)) y x u → y ∈ Q) :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ D : ℝ, ∃ R : ℕ → ℝ,
      ∀ (φ : ℕ → ℕ) (P : PathSequence o), StrictMono φ → P.direction = d →
        (∀ n, R (φ n) ≤ P.strength n) →
        IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D P →
          ∀ q₁ : SymmetricProductSpace S g × ℕ, q₁.1 ∈ Q → q₁.2 < T →
            (∀ n, ∀ᶠ s in atTop, IsNearLabel P (F 0) ε q₁.1 q₁.2 n s) →
              ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (m : ℕ) (s : ℕ → Fin m → ℝ)
                (q : Fin (m + 1) → SymmetricProductSpace S g × ℕ) (N : Fin m → ℂ → S → ℕ∞)
                (u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)),
                q (Fin.last m) = q₁ ∧ (∀ j, (q j).1 ∈ Q) ∧
                IsLevelChain (P.comp hψ) (F 0) ε s q N u ∧
                (StrictMono fun j => (F 0).action (q j).1 + (q j).2) ∧
                ∀ᶠ n in atTop, ∀ᶠ t in atBot,
                  (F (φ (ψ n))).HasLabel d ε (q 0).1 (q 0).2 (P.path (ψ n) t) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_hasLabel hD hF hA hd hd1
  refine ⟨ε₁, hε₁, fun ε hε hfine D => ?_⟩
  obtain ⟨R₁, hR₁⟩ := h1 D
  obtain ⟨R₂, hR₂⟩ := exists_forall_eq_zero_or_eq_top hD hF hA.isClosed
    (fun n => (hA.handles_subset n).trans interior_subset) hA.eventually_time hd hd1 D
  refine ⟨fun n => max (R₁ n) (R₂ n), fun φ P hφ hPd hPR hP q₁ hq₁ hq₁T h₁ => ?_⟩
  have hz {a : Fin g → Circle → S} (ha : ∀ j, Disjoint (range (a j)) (c.symm '' closedBall 0 2))
      (j : Fin g) : c.symm 0 ∉ range (a j) := fun h => disjoint_left.1 (ha j) h ⟨0, by simp, rfl⟩
  -- the chain of discs
  have hS (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (s : ℕ → ℝ) (x k N B E)
      (h1 : IsLevelSequence (fun n => F (φ (ψ n))) (fun n => A (φ (ψ n))) D
        ((P.comp hψ).shift s) ε x k)
      (h2 : HasLimit ((P.comp hψ).shift s) (F (φ 0)) N B E) (ζ : ℂ) (p : S)
      (h3 : (p, 2 - ζ.re) ∈ (F (φ 0)).page.source) (h4 : ζ.re < 0 ∨ 1 < ζ.re) :
      N ζ p = 0 ∨ N ζ p = ⊤ :=
    hR₂ (φ ∘ ψ) (hφ.comp hψ) ((P.comp hψ).shift s) ε x k N B E hPd
      (fun n => (max_le_iff.1 (hPR (ψ n))).2) h1 ((hF.hasLimit_iff _).2 ((hF.hasLimit_iff _).1 h2))
        ζ p (by rwa [← hF.page_eq (φ 0)]) h4
  obtain ⟨ψ, hψ, m, s, q, N, u, hqm, hq0, hc⟩ := hP.exists_isLevelChain hD
    ((hF.isFine_iff _).2 hfine) hS (hQ hq₁) hq₁T fun n => (h₁ n).mono fun s hs =>
      (hF.isNearLabel_iff _).2 hs
  replace hc := (hF.isLevelChain_iff _).1 hc
  have hmono : Monotone fun j => (q j).2 := Fin.monotone_iff_le_succ.2 fun j => by
    obtain ⟨n, -, h1, -⟩ := (hc.isLevel j).exists_multiplicity
    exact (Nat.le_add_right _ n).trans h1
  have hq0T : (q 0).2 < T := (Nat.cast_le.2 (hqm ▸ hmono (Fin.zero_le (Fin.last m)) :
    (q 0).2 ≤ q₁.2)).trans_lt hq₁T
  obtain ⟨ρ, hρ⟩ := hc.exists_isNearLabel
  refine ⟨ψ, hψ, m, s, q, N, u, hqm, fun j => Fin.reverseInduction (motive := fun j => (q j).1 ∈ Q)
    (hqm ▸ hq₁) (fun i hi => hQd _ _ hi _ (hc.isLevel i).isWhitneyDisk) j, hc,
    Fin.strictMono_iff_lt_succ.2 fun j => action_lt_of_isLevel (hc.isLevel j)
      (hz hD.disjoint_lower) (hz hD.disjoint_upper) (hc.exists_ne_zero j) fun n hn =>
        hact _ _ _ _ n (hc.isLevel j).isHolomorphicDisk hn, ?_⟩
  -- the early slices have the first label
  by_contra h
  have h2 (n : ℕ) (C : ℝ) : ∀ᶠ t in atBot, ∀ i, t + ρ < s n i - C := eventually_all.2 fun i =>
    (eventually_lt_atBot (s n i - C - ρ)).mono fun t ht => by linarith
  have h3 (n : ℕ) : ∃ t, (∀ i, t + ρ < s n i - n) ∧ ((∃ᶠ t in atBot,
      ¬ (F (φ (ψ n))).HasLabel d ε (q 0).1 (q 0).2 (P.path (ψ n) t)) →
        ¬ (F (φ (ψ n))).HasLabel d ε (q 0).1 (q 0).2 (P.path (ψ n) t)) := by
    by_cases h3 : ∃ᶠ t in atBot, ¬ (F (φ (ψ n))).HasLabel d ε (q 0).1 (q 0).2 (P.path (ψ n) t)
    · obtain ⟨t, ht, ht'⟩ := (h3.and_eventually (h2 n n)).exists
      exact ⟨t, ht', fun _ => ht⟩
    · obtain ⟨t, ht⟩ := (h2 n n).exists
      exact ⟨t, ht, fun h => absurd h h3⟩
  choose t ht ht' using h3
  have h4 := hR₁ ε hε hfine _ (P.comp hψ) (hφ.comp hψ) hPd (fun n => (max_le_iff.1 (hPR (ψ n))).1)
    (hP.comp hψ) t (q 0).1 hq0 (q 0).2 hq0T fun C => by
      filter_upwards [hρ, eventually_ge_atTop ⌈C⌉₊] with n hn hC t' ht''
      refine hn 0 t' (fun i hi => absurd hi (Fin.not_lt_zero _)) fun i _ => ?_
      linarith [ht n i, (abs_lt.1 ht'').2, Nat.ceil_le.1 hC]
  obtain ⟨n, h5, h6⟩ := ((not_eventually.1 h).and_eventually h4).exists
  exact ht' n (not_eventually.1 h5) h6

/-- **The first label** of solutions with a known last label: along a subsequence it has a smaller
action and a smaller degree, or it is the same. -/
theorem exists_forall_frequently_hasLabel (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hμ : ∀ (y x : SymmetricProductSpace S g)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)),
      IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u →
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
          ∃ μ, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j))
            y x u μ ∧ (1 ≤ μ ∨ μ = 0 ∧ ∀ w, u w = x))
    (hact : ∀ (y x : SymmetricProductSpace S g) u
      (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u) (n : ℕ),
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) n →
            (∀ w, u w = x) ∨ (F 0).action y < (F 0).action x + n)
    {Q : Set (SymmetricProductSpace S g)}
    (hQ : Q ⊆ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hQd : ∀ y, ∀ x ∈ Q, ∀ u, IsWhitneyDisk (torus fun j => range (a j))
      (torus fun j => range (b j)) y x u → y ∈ Q) :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ K : Set S, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
        ∀ χ : ℕ → ℕ, StrictMono χ → ∀ Ref E e, HasDegrees (fun n => F (χ n)) d K Q Ref E e →
          ∀ D : ℝ, ∃ R : ℕ → ℝ, ∀ (φ : ℕ → ℕ) (P : PathSequence o), StrictMono φ →
            P.direction = d → (∀ n, R (φ n) ≤ P.strength n) →
            IsPlugSequence (fun n => F (χ (φ n))) (fun n => A (χ (φ n))) D P →
              ∀ q₁ : SymmetricProductSpace S g × ℕ, q₁.1 ∈ Q → q₁.2 < T → ∀ e₁ : ℕ → ℤ,
                (∀ n, ∀ᶠ s in atTop, IsNearLabel P (F 0) ε q₁.1 q₁.2 n s ∧
                  E (φ n) (P.strength n) q₁ (P.path n s) = e₁ n) →
                    ∃ q₀ : SymmetricProductSpace S g × ℕ, q₀.1 ∈ Q ∧ ∃ᶠ n in atTop, ∃ e₀,
                      (∀ᶠ s in atBot, (F (χ (φ n))).HasLabel d ε q₀.1 q₀.2 (P.path n s) ∧
                        (F (χ (φ n))).IsClear d K (P.path n s) ∧
                          E (φ n) (P.strength n) q₀ (P.path n s) = e₀) ∧
                      (q₀ = q₁ ∧ e₀ = e₁ n ∨ (F 0).action q₀.1 + q₀.2 <
                        (F 0).action q₁.1 + q₁.2 ∧ e₁ n < e₀) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_isLevelChain_of_isNearLabel hD hF hA hd hd1 hact hQ hQd
  refine ⟨ε₁, hε₁, fun ε hε hfine K hK hK1 hK2 χ hχ Ref E e hE D => ?_⟩
  obtain ⟨R₁, hR₁⟩ := h1 ε hε hfine D
  obtain ⟨R₃, hR₃⟩ := exists_forall_sum_le hD (hF.comp hχ) ((hF.isFine_iff _).2 hfine) hd hd1 hK
    hK1 hK2 hE.eventually_eq hQ hE.eventually_two_le fun y hy x hx => hE.mem_closure y x hy hx
  obtain ⟨R₄, hR₄⟩ := exists_forall_eventually fun _ : Unit => hE.eventually_eq
  refine ⟨fun n => max (R₁ (χ n)) (max (R₃ n) (max (R₄ n) 1)),
    fun φ P hφ hPd hPR hP q₁ hq₁ hq₁T e₁ h₁ => ?_⟩
  have hPR₂ (n : ℕ) := max_le_iff.1 ((le_max_right _ _).trans (hPR n))
  have hfine' (n) := (hF.isFine_iff n).2 hfine
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  have hz {a : Fin g → Circle → S} (ha : ∀ j, Disjoint (range (a j)) (c.symm '' closedBall 0 2))
      (j : Fin g) : c.symm 0 ∉ range (a j) := fun h => disjoint_left.1 (ha j) h ⟨0, by simp, rfl⟩
  obtain ⟨ψ, hψ, m, s, q, N, u, hqm, hqQ, hc, hmono, h2⟩ := hR₁ (χ ∘ φ) P (hχ.comp hφ) hPd
    (fun n => (le_max_left _ _).trans (hPR n)) hP q₁ hq₁ hq₁T fun n => (h₁ n).mono fun s hs => hs.1
  choose μ hμ hμ1 using fun j => hμ _ _ (u j) (hc.isLevel j).isWhitneyDisk
    (hc.isLevel j).isHolomorphicDisk
  choose n hn hn1 _ using fun j => (hc.isLevel j).one_le_index (hz hD.disjoint_lower)
    (hz hD.disjoint_upper) (hc.exists_ne_zero j) (hμ1 j)
  obtain ⟨ρ, hρ⟩ := hc.exists_isNearLabel
  -- their degree is constant
  have h3 : ∀ᶠ n in atTop, ∃ e₀, ∀ᶠ t in atBot, (F (χ (φ (ψ n)))).IsClear d K (P.path (ψ n) t) ∧
      E (φ (ψ n)) (P.strength (ψ n)) (q 0) (P.path (ψ n) t) = e₀ := by
    filter_upwards [hρ, (hP.comp hψ).eventually_isClear_of_isNearLabel (hfine' _) hK1 hK2,
      (hφ.comp hψ).tendsto_atTop.eventually (hR₄ ()),
      (hχ.comp (hφ.comp hψ)).tendsto_atTop.eventually (hF.eventually_isThin hD.lt),
      (hP.comp hψ).eventually_isSmoothFamily] with n h1 h2 h3 h4 h5
    have h6 (t : ℝ) (ht : ∀ i, t + ρ < s n i) : (F (χ (φ (ψ n)))).IsClear d K (P.path (ψ n) t) :=
      hPd ▸ h2 _ _ t (hQ (hqQ 0)) ((hF.isNearLabel_iff _).2
        (h1 0 t (fun i hi => absurd hi (Fin.not_lt_zero _)) fun i _ => ht i))
    obtain ⟨t₀, ht₀⟩ := (eventually_all.2 fun i : Fin m => eventually_lt_atBot (s n i - ρ)).exists
    have h7 (t : ℝ) (ht : t ≤ t₀) := h6 t fun i => by linarith [ht₀ i]
    refine ⟨_, (eventually_le_atBot t₀).mono fun t ht => ⟨h7 t ht,
      (h3 _ (max_le_iff.1 (hPR₂ _).2).1 (q 0) _ _ (h7 t ht) (h7 t₀ le_rfl)).2 ?_⟩⟩
    exact PlugField.phaseClass_eq_one h4 hK0 hd1 hd.continuous hK.isCompact h5.2.continuous
      fun t' ht' => h7 t' (uIcc_of_ge ht ▸ ht').2
  -- the degrees grow
  obtain ⟨n₀, h3⟩ := eventually_atTop.1 h3
  have hi : StrictMono fun i => i + n₀ := strictMono_id.add_const n₀
  choose e₀ he₀ using fun i => h3 (i + n₀) (Nat.le_add_left n₀ i)
  have h4 := hR₃ _ (P.comp (hψ.comp hi)) _ D (hφ.comp (hψ.comp hi)) hPd (fun i => (hPR₂ _).1)
    (hP.comp (hψ.comp hi)) m _ q N u ((hF.isLevelChain_iff _).2 (hc.comp hi)) hqQ (hqm ▸ hq₁T)
    (fun i => e₀ i - e₁ (ψ (i + n₀))) (fun i => (he₀ i).mono fun t ht =>
      (h₁ (ψ (i + n₀))).mono fun t' ht' => by rw [hqm, ← ht.2, ← ht'.2]; rfl) μ n hμ hn
  refine ⟨q 0, hqQ 0, (hψ.comp hi).tendsto_atTop.frequently
    ((h4.and (hi.tendsto_atTop.eventually h2)).mono fun i hi => ?_).frequently⟩
  obtain ⟨⟨h5, h6⟩, h7⟩ := hi
  refine ⟨e₀ i, h7.and (he₀ i), ?_⟩
  obtain rfl | hm := m.eq_zero_or_pos
  · exact .inl ⟨hqm, sub_eq_zero.1 (h6 rfl)⟩
  · refine .inr ⟨hqm ▸ hmono (Fin.pos_iff_ne_zero.2 fun h => hm.ne' (congrArg Fin.val h)), ?_⟩
    have h8 : (m : ℤ) ≤ ∑ j, (μ j + 2 * ((q j.succ).2 - (q j.castSucc).2 - n j)) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hn1 j
    exact sub_pos.1 (lt_of_lt_of_le (by exact_mod_cast hm) (h8.trans h5))

end SeibergWitten.HeegaardPlug
