/-
The step of the descent where the thin parts have multiplicity two.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PassageBack
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightPowers
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.CutWord
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.IndexTwoWaves
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.ThreeStep
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Twin

/-!
# The step where thin waves are in parts of multiplicity two alone

A wave thin in a part of multiplicity two that keeps no unit level takes both of them. As no
passage comes back between gaps in the other part, both waves are straight, and one of them keeps
floors: of a band, of a twin or, beside multiplicity three, three floors. Each lowers the
crossings of the bottom circle.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.hasUnitResidue_iff`
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_step_indexTwo`
-/

open Set Function Topology Complex MarkedSurface
open FreeGroup (of)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelBlocks

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E E' : Set M}

omit [T2Space M] [CompactSpace M] in
/-- A residue is a unit when some winding across the strips of its part turns once. -/
theorem hasUnitResidue_iff (X : LevelBlocks o L A A') (i : Fin 3) :
    HasUnitResidue X.β X.b i ↔ ∃ d, X.α i + X.β i * d = 1 ∨ X.α i + X.β i * d = -1 := by
  have hdet := X.blocks.det i
  constructor
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact ⟨X.α i * t - X.a i, .inl (by linear_combination hdet - X.α i * ht)⟩
    · exact ⟨X.a i - X.α i * t, .inr (by linear_combination -hdet + X.α i * ht)⟩
  · rintro ⟨d, h | h⟩
    · exact .inl ⟨X.a i + d * X.b i, by linear_combination hdet - X.b i * h⟩
    · exact .inr ⟨-X.a i - d * X.b i, by linear_combination -hdet + X.b i * h⟩

omit [T2Space M] [CompactSpace M] in
/-- If some residue is no unit, it is that of the part beside one of multiplicity two. -/
theorem not_unit_of_partner (X : LevelBlocks o L A A') (hX : X.HasUnitBottom)
    (h : ∃ j, ¬HasUnitResidue X.β X.b j) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r)
    (hβq : X.β q = 2) (d : ℤ) : ¬(X.α r + X.β r * d = 1 ∨ X.α r + X.β r * d = -1) := by
  obtain ⟨j, hj⟩ := h
  have hqu : HasUnitResidue X.β X.b q := by
    rw [HasUnitResidue, hβq]
    rcases Int.even_or_odd' (X.b q) with ⟨t, ht | ht⟩
    · exfalso
      have := X.blocks.det q
      rw [hβq, ht, show X.α q * (2 * t) = 2 * (X.α q * t) by ring] at this
      omega
    · omega
  have hj0 : j ≠ 0 := fun h0 => hj (h0 ▸ hX.1 q hqu)
  have hjq : j ≠ q := fun h0 => hj (h0 ▸ hqu)
  obtain rfl : j = r := by fin_cases j <;> fin_cases q <;> fin_cases r <;> simp at *
  exact fun hd => hj ((X.hasUnitResidue_iff _).2 ⟨d, hd⟩)

/-- **The step from two waves, one of them thin in a part of multiplicity two.** -/
theorem exists_step_indexTwo (X : LevelBlocks o L A A') (hX : X.IsReady E E')
    (hpair : IsPair L A A' E E') (hDF : X.IsFramed D F) (Φ : LevelFrame L A A' D F X.α X.β)
    (hleast : ∀ D₂ F₂, X.IsFramed D₂ F₂ → (D ∩ E ∩ L).encard ≤ (D₂ ∩ E ∩ L).encard)
    (htri : ∀ x : L, (x : M) ∈ F → (x : M) ∈ D → (x : M) ∉ E)
    (hfE : (F ∩ E ∩ L).Finite) (htE : Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' F))
    (hess : Φ.HasEssentialPieces E)
    {γ₀ : ℝ → M} {a b a' b' : ℝ} {c c' : ℝ → ℂ} (hγ₀ : Continuous γ₀) (hper : Periodic γ₀ 1)
    (hrange : range γ₀ = E ∩ L) (hinj : ∀ x, InjOn γ₀ (Ico x (x + 1)))
    (hab : b < a + 1) (hab' : b' < a' + 1) (haD : γ₀ a ∈ D) (hbD : γ₀ b ∈ D) (haD' : γ₀ a' ∈ D)
    (hbD' : γ₀ b' ∈ D) (hoff : ∀ t ∈ Ioo a b, γ₀ t ∉ D) (hoff' : ∀ t ∈ Ioo a' b', γ₀ t ∉ D)
    (hc : Φ.IsReturn γ₀ a b c) (hc' : Φ.IsReturn γ₀ a' b' c')
    (hcl : latticeClass (c a) = latticeClass 0)
    (hcl' : latticeClass (c' a') = latticeClass (1 / 2 : ℝ))
    (hv : c b = c a + (X.β 0 + X.α 0 * I) ∨ c b = c a - (X.β 0 + X.α 0 * I))
    (hv' : c' b' = c' a' + (X.β 0 + X.α 0 * I) ∨ c' b' = c' a' - (X.β 0 + X.α 0 * I))
    (hthin : ∃ j, j ≠ 0 ∧ (IsThinIn X.α X.β j c a b ∨ IsThinIn X.α X.β j c' a' b'))
    (htwo : ∀ j, j ≠ 0 → (IsThinIn X.α X.β j c a b ∨ IsThinIn X.α X.β j c' a' b') → X.β j = 2)
    (hlev : ∀ j d, j ≠ 0 → (X.α j + X.β j * d = 1 ∨ X.α j + X.β j * d = -1) →
      ¬IsLevelThrough d j c a b ∧ ¬IsLevelThrough d j c' a' b')
    (hA : ∀ (q r : Fin 3), q ≠ 0 → r ≠ 0 → q ≠ r → X.β q = 2 → 3 ≤ X.β r → 3 ≤ X.β 0 →
      ∀ (e : ℤ) (γ : C(ℝ, L)) (a b a' b' : ℝ) (c c' : ℝ → ℂ), X.α q + 2 * e = -1 →
      Φ.IsWave E γ a b c → Φ.IsWave E γ a' b' c' →
      latticeClass (c a) = latticeClass 0 → latticeClass (c' a') = latticeClass (1 / 2 : ℝ) →
      (c b = c a + (X.β 0 + X.α 0 * I) ∨ c b = c a - (X.β 0 + X.α 0 * I)) →
      (c' b' = c' a' + (X.β 0 + X.α 0 * I) ∨ c' b' = c' a' - (X.β 0 + X.α 0 * I)) →
      (IsThinIn X.α X.β q c a b ∨ IsThinIn X.α X.β q c' a' b') →
      (∀ j d, j ≠ 0 → (X.α j + X.β j * d = 1 ∨ X.α j + X.β j * d = -1) →
        ¬IsLevelThrough d j c a b ∧ ¬IsLevelThrough d j c' a' b') →
      ∀ j u w (z : ℝ → ℂ), stripPart j = r → Φ.IsPassage γ j u w z → z u ∉ spots → z w ∉ spots →
        (z u).re ≠ (z w).re)
    {T₃ : Fin 3 → Fin 3 → ℤ → (ℤ → ℤ) → Prop}
    (hkept : ∀ (q r : Fin 3), q ≠ 0 → r ≠ 0 → q ≠ r → X.β q = 2 → 3 ≤ X.β r →
      ∀ (e : ℤ), X.α q + 2 * e = -1 → ∀ (γ : C(ℝ, L)) (a a₁ b₁ b : ℝ) (c : ℝ → ℂ) (k : ℤ)
        (s : ℤ → ℝ), Φ.IsWave E γ a b c →
        Φ.IsStraightWave γ a a₁ b₁ b c k (X.β 0) (X.α 0) s →
      ∀ (S T : Set (ℝ × ℝ)) (N : ℕ), IsStripRel S → IsStripRel T → (N : ℤ) = X.β 0 →
        IsStripPath S T N (waveHeights c a b (X.β 0) s) → ∀ below n,
        IsWaveFloors c b k (X.β 0) (X.α 0) s below n →
        IsKeptFloors X.α X.β q r e n ∨ (X.β r = 3 ∧ T₃ q r e n) →
      ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
        X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard)
    (hchoice : ∀ {γ γ' : C(ℝ, L)}, Φ.IsTautCircle γ → Φ.IsTautCircle γ' →
      (∀ i, Φ.crossingEnds γ' i = Φ.crossingEnds γ i) →
      (range γ ∩ Subtype.val ⁻¹' F).Finite → (range γ' ∩ Subtype.val ⁻¹' F).Finite →
      ∀ {q r : Fin 3}, q ≠ 0 → r ≠ 0 → q ≠ r →
      ∀ {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle} {R : Fin 3 → M → ℝ},
      (∀ i, i ≠ 0 → Φ.IsPartMap i (W i) (G i) (R i)) → X.β q = 2 →
      IsCoprime (X.α q) (X.β q) → 3 ≤ X.β r → IsCoprime (X.α r) (X.β r) →
      ∀ {e k k' α₀ P : ℤ}, X.α q + 2 * e = -1 → 2 ≤ P → IsCoprime α₀ P → P = X.β 0 →
      α₀ = X.α 0 → stripPart k = q →
      stripPart k' = r → (∀ d, HasLevel (Φ.crossingEnds γ k) d → d = e ∨ d = e + 1) →
      ∀ {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} {s : ℤ → ℝ},
      Φ.IsStraightWave γ a a₁ b₁ b c k P α₀ s → Φ.HasCommutatorWords γ q r W →
      ∀ {a' a₁' b₁' b' : ℝ} {c' : ℝ → ℂ} {s' : ℤ → ℝ},
      Φ.IsStraightWave γ' a' a₁' b₁' b' c' k' P α₀ s' → Φ.HasCommutatorWords γ' q r W →
      ∃ below n, (IsWaveFloors c b k P α₀ s below n ∨ IsWaveFloors c' b' k' P α₀ s' below n) ∧
        (IsKeptFloors X.α X.β q r e n ∨ (X.β r = 3 ∧ T₃ q r e n))) :
    ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
      X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard := by
  classical
  obtain ⟨γ, hγγ₀, hT⟩ :=
    X.exists_tautCircle Φ hDF hpair.1.1 hleast htE htri hess hγ₀ hper hrange hinj haD
  subst hγγ₀
  have hw : Φ.IsWave E γ a b c := ⟨hT, hrange, hper, hinj, hc, hab, haD, hbD, hoff⟩
  have hw' : Φ.IsWave E γ a' b' c' := ⟨hT, hrange, hper, hinj, hc', hab', haD', hbD', hoff'⟩
  -- the part of multiplicity two and the other part
  obtain ⟨q, hq, hqthin⟩ := hthin
  have hβq := htwo q hq hqthin
  obtain ⟨r, hr, hqr⟩ : ∃ r : Fin 3, r ≠ 0 ∧ q ≠ r := by
    by_cases h : q = 1
    exacts [⟨2, by decide, by simp [h]⟩, ⟨1, by decide, h⟩]
  have hβ3 : ∀ j, j ≠ q → 3 ≤ X.β j := fun j hj => by
    have := X.two_le j
    by_contra h
    exact hj (hX.1.2 j q (by omega) hβq)
  have hβr := hβ3 r (Ne.symm hqr)
  have hβ0 := hβ3 0 (Ne.symm hq)
  have hcop := X.blocks.isCoprime
  obtain ⟨e, he⟩ : ∃ e, X.α q + 2 * e = -1 := by
    have h2 : ¬(2 : ℤ) ∣ X.α q := fun h => by
      obtain ⟨u, v, huv⟩ := hcop q
      obtain ⟨t, ht⟩ := h
      rw [hβq, ht] at huv
      have : (2 : ℤ) ∣ 1 := ⟨u * t + v, by linarith⟩
      norm_num at this
    exact ⟨-((X.α q + 1) / 2), by omega⟩
  have hunit : ∀ d, d = e ∨ d = e + 1 → X.α q + X.β q * d = 1 ∨ X.α q + X.β q * d = -1 :=
    fun d hd => by rw [hβq]; omega
  have hbig : ¬IsThinIn X.α X.β r c a b ∧ ¬IsThinIn X.α X.β r c' a' b' :=
    ⟨fun h => by have := htwo r hr (.inl h); omega, fun h => by have := htwo r hr (.inr h); omega⟩
  have hback := hA q r hq hr hqr hβq hβr hβ0 e γ a b a' b' c c' he hw hw' hcl hcl' hv hv' hqthin
    hlev
  have hfin : (range γ ∩ Subtype.val ⁻¹' F).Finite := by
    refine Finite.of_finite_image (hfE.subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨x, ⟨⟨t, rfl⟩, hxF⟩, rfl⟩
    exact ⟨⟨hxF, (hrange.le (mem_range_self t)).1⟩, (γ t).2⟩
  choose! W G R hM using fun i (hi : i ≠ (0 : Fin 3)) => Φ.exists_isPartMap hi
  -- what the reversed circle keeps
  have hclosed : ∀ γ₁ : C(ℝ, L), (γ₁ = γ ∨ γ₁ = reverseCircle γ) →
      Φ.IsTautCircle γ₁ ∧ (range γ₁ ∩ Subtype.val ⁻¹' F).Finite ∧
      (∀ i, Φ.crossingEnds γ₁ i = Φ.crossingEnds γ i) ∧
      Periodic γ₁ 1 ∧ InjOn γ₁ (Ico 0 1) ∧ Subtype.val '' range γ₁ = E ∩ L := by
    have himg : Subtype.val '' range γ = E ∩ L := by
      rw [← range_comp]; exact hrange
    rintro γ₁ (rfl | rfl)
    · exact ⟨hT, hfin, fun _ => rfl, hT.isCrossingCircle.periodic, hT.isCrossingCircle.injOn, himg⟩
    · refine ⟨hT.reverseCircle, by rwa [range_reverseCircle],
        fun i => Φ.crossingEnds_reverseCircle γ i, hT.reverseCircle.isCrossingCircle.periodic,
        hT.reverseCircle.isCrossingCircle.injOn, by rwa [range_reverseCircle]⟩
  have horbit : ∀ γ₁ : C(ℝ, L), (γ₁ = γ ∨ γ₁ = reverseCircle γ) →
      (IsVerticalPair L E' E → Φ.HasCommutatorWords γ₁ q r W) ∧
      (¬IsVerticalPair L E' E → ∀ (N : ℕ) (ν : ℕ → ℝ) (w : ℕ → ℤ), StrictMono ν →
        ν (2 * N) = ν 0 + 1 →
        (∀ p, (if Even p then q else r) ≠ 0 ∧
          Φ.IsPiece (fun x => (γ₁ x : M)) (if Even p then q else r) (ν p) (ν (p + 1)) ∧
          HasWinding (W (if Even p then q else r)) (fun x => (γ₁ x : M)) (ν p) (ν (p + 1)) (w p)) →
        ∃ (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ), IsConj
          (((List.range (2 * N)).map fun p =>
            of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ w p).prod)
          (φ (of 0 ^ A * of 1 ^ B))) := by
    intro γ₁ hγ₁
    obtain ⟨-, -, -, hp₁, hi₁, hr₁⟩ := hclosed γ₁ hγ₁
    refine ⟨fun hver => X.hasCommutatorWords hDF Φ hpair.2.1 hver hpair.2.2.1 hq W
      (fun l hl => (hM l hl).isPartTurn) γ₁ hp₁ hi₁ hr₁, fun hver N ν w _ hν hp => ?_⟩
    exact X.isConj_powers_of_cut hDF Φ hpair.2.1 (hpair.2.2.2.resolve_right hver) hpair.2.2.1 hq W
      (fun l hl => (hM l hl).isPartTurn) γ₁ hp₁ hi₁ hr₁ hν (τ := fun p => if Even p then q else r)
      fun p _ => hp p
  have hP : (1 : ℤ) ≤ X.β 0 := by omega
  -- no stretch comes back anywhere
  have hno : Φ.HasNoTurnBack γ ∧ ∀ k, stripPart k = q → HasLevel (Φ.crossingEnds γ k) e ∧
      HasLevel (Φ.crossingEnds γ k) (e + 1) := by
    suffices key : ∀ {a₀ b₀ : ℝ} {c₀ : ℝ → ℂ}, Φ.IsWave E γ a₀ b₀ c₀ →
        IsThinIn X.α X.β q c₀ a₀ b₀ → ¬IsThinIn X.α X.β r c₀ a₀ b₀ →
        (∀ j d, j ≠ 0 → (X.α j + X.β j * d = 1 ∨ X.α j + X.β j * d = -1) →
          ¬IsLevelThrough d j c₀ a₀ b₀) →
        (c₀ b₀ = c₀ a₀ + (X.β 0 + X.α 0 * I) ∨ c₀ b₀ = c₀ a₀ - (X.β 0 + X.α 0 * I)) →
        Φ.HasNoTurnBack γ ∧ ∀ k, stripPart k = q → HasLevel (Φ.crossingEnds γ k) e ∧
          HasLevel (Φ.crossingEnds γ k) (e + 1) by
      rcases hqthin with h | h
      exacts [key hw h hbig.1 (fun j d hj hd => (hlev j d hj hd).1) hv,
        key hw' h hbig.2 (fun j d hj hd => (hlev j d hj hd).2) hv']
    intro a₀ b₀ c₀ h₀ hthin₀ hbig₀ hlev₀ hv₀
    obtain ⟨γ₁, a₁, b₁, c₁, hγ₁, h₁, hv₁, -, hthin₁, hlev₁⟩ := LevelFrame.exists_rising_wave h₀ hv₀
    obtain ⟨hT₁, hfin₁, hE₁, -⟩ := hclosed γ₁ hγ₁
    obtain ⟨k, -, hk, -⟩ := id h₁.isReturn.mem_start
    have hnl : ∀ d, d = e ∨ d = e + 1 → ¬IsLevelThrough d q c₁ a₁ b₁ := fun d hd h =>
      hlev₀ q d hq (hunit d hd) (hlev₁ d q h)
    have hlevels : ∀ j, stripPart j = q →
        HasLevel (Φ.crossingEnds γ₁ j) e ∧ HasLevel (Φ.crossingEnds γ₁ j) (e + 1) := fun j hj =>
      ⟨by simpa [show 2 * e + 1 - (e + 1) = e by ring] using
          h₁.isReturn.hasLevel_of_not_isLevelThrough hT₁ (hM q hq) hq hβq he h₁.short.le
            ((hthin₁ q).2 hthin₀) (.inr rfl) (hnl _ (.inr rfl)) hj,
        by simpa [show 2 * e + 1 - e = e + 1 by ring] using
          h₁.isReturn.hasLevel_of_not_isLevelThrough hT₁ (hM q hq) hq hβq he h₁.short.le
            ((hthin₁ q).2 hthin₀) (.inl rfl) (hnl _ (.inl rfl)) hj⟩
    have hA₁ : ∀ j u w z, stripPart j = r → Φ.IsPassage γ₁ j u w z → z u ∉ spots → z w ∉ spots →
        (z u).re ≠ (z w).re := by
      rcases hγ₁ with rfl | rfl
      · exact hback
      · intro j u w z hj hp hu hw₂
        have hp' := hp.reverseCircle
        rw [reverseCircle_reverseCircle] at hp'
        simpa using Ne.symm (hback j (-w) (-u) _ hj hp' (by simpa using hw₂) (by simpa using hu))
    obtain ⟨-, hno₁⟩ := hT₁.straight_of_thin hfin₁ hq hr hqr hM hβq (X.two_le r) (hcop r) he hA₁
      (fun j u w z hj hp hu hw₂ hre _ _ _ hpiece hlen hn =>
        hT₁.winding_ne_zero_of_passage_back (hM q hq) hβq (hcop q) hj (d := e + 1)
          (hlevels j hj).2 (by simpa using (hlevels j hj).1) hp hu hw₂ hre hpiece hlen hn)
      (fun N ν w hν hν₂ hp => by
        by_cases hver : IsVerticalPair L E' E
        · obtain ⟨φ, n, hn⟩ := (horbit γ₁ hγ₁).1 hver N ν w hν hν₂ hp
          exact ⟨φ, .inl ⟨n, hn⟩⟩
        · obtain ⟨φ, A₀, B₀, hn⟩ := (horbit γ₁ hγ₁).2 hver N ν w hν hν₂ hp
          exact ⟨φ, .inr ⟨A₀, B₀, hn⟩⟩)
      h₁.isReturn h₁.short.le ((hthin₁ q).2 hthin₀) (hnl _ (.inl rfl)) (hnl _ (.inr rfl))
      (fun h => hbig₀ ((hthin₁ r).1 h)) hP hk hv₁
    refine ⟨?_, fun j hj => by simpa only [hE₁] using hlevels j hj⟩
    rcases hγ₁ with rfl | rfl
    · exact hno₁
    · have := LevelFrame.HasNoTurnBack.reverseCircle
        (show Φ.HasNoTurnBack (reverseCircle γ) from hno₁)
      rwa [reverseCircle_reverseCircle] at this
  -- both waves rise and are straight
  have hup : ∀ {a₀ b₀ : ℝ} {c₀ : ℝ → ℂ} {z : ℂ}, Φ.IsWave E γ a₀ b₀ c₀ →
      (c₀ b₀ = c₀ a₀ + (X.β 0 + X.α 0 * I) ∨ c₀ b₀ = c₀ a₀ - (X.β 0 + X.α 0 * I)) →
      latticeClass (c₀ a₀) = latticeClass z →
      ∃ (γ₁ : C(ℝ, L)) (a₁ l₁ r₁ b₁ : ℝ) (c₁ : ℝ → ℂ) (k : ℤ) (s : ℤ → ℝ),
        (γ₁ = γ ∨ γ₁ = reverseCircle γ) ∧ Φ.IsWave E γ₁ a₁ b₁ c₁ ∧
        latticeClass (c₁ a₁) = latticeClass z ∧ (c₁ a₁).re = (k : ℝ) / 2 ∧
        Φ.IsStraightWave γ₁ a₁ l₁ r₁ b₁ c₁ k (X.β 0) (X.α 0) s := by
    intro a₀ b₀ c₀ z h₀ hv₀ hz
    obtain ⟨γ₁, a₁, b₁, c₁, hγ₁, h₁, hv₁, hcl₁, -⟩ := LevelFrame.exists_rising_wave h₀ hv₀
    have hno₁ : Φ.HasNoTurnBack γ₁ := by
      rcases hγ₁ with rfl | rfl
      exacts [hno.1, hno.1.reverseCircle]
    obtain ⟨k, l₁, r₁, s, hk, hs⟩ := hno₁.exists_isStraightWave h₁ (hclosed γ₁ hγ₁).2.1 hP hv₁
    exact ⟨γ₁, a₁, l₁, r₁, b₁, c₁, k, s, hγ₁, h₁, hcl₁.trans hz, hk, hs⟩
  obtain ⟨γ₁, a₁, l₁, r₁, b₁, c₁, k₁, s₁, hγ₁, h₁, hcl₁, hk₁, hs₁⟩ := hup hw hv hcl
  obtain ⟨γ₂, a₂, l₂, r₂, b₂, c₂, k₂, s₂, hγ₂, h₂, hcl₂, hk₂, hs₂⟩ := hup hw' hv' hcl'
  have hp₁ := (LevelFrame.stripPart_of_class hk₁).1 hcl₁
  have hp₂ := (LevelFrame.stripPart_of_class hk₂).2 hcl₂
  -- the first from the part of multiplicity two
  suffices key : ∀ {γ₁ γ₂ : C(ℝ, L)} {a₁ l₁ r₁ b₁ a₂ l₂ r₂ b₂ : ℝ} {c₁ c₂ : ℝ → ℂ} {k₁ k₂ : ℤ}
      {s₁ s₂ : ℤ → ℝ}, (γ₁ = γ ∨ γ₁ = reverseCircle γ) → (γ₂ = γ ∨ γ₂ = reverseCircle γ) →
      stripPart k₁ = q → stripPart k₂ = r → Φ.IsWave E γ₁ a₁ b₁ c₁ → Φ.IsWave E γ₂ a₂ b₂ c₂ →
      Φ.IsStraightWave γ₁ a₁ l₁ r₁ b₁ c₁ k₁ (X.β 0) (X.α 0) s₁ →
      Φ.IsStraightWave γ₂ a₂ l₂ r₂ b₂ c₂ k₂ (X.β 0) (X.α 0) s₂ →
      ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
        X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard by
    rcases (show q = 1 ∧ r = 2 ∨ q = 2 ∧ r = 1 by
      fin_cases q <;> fin_cases r <;> simp at hq hr hqr ⊢) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [key hγ₁ hγ₂ hp₁ hp₂ h₁ h₂ hs₁ hs₂, key hγ₂ hγ₁ hp₂ hp₁ h₂ h₁ hs₂ hs₁]
  intro γ₁ γ₂ a₁ l₁ r₁ b₁ a₂ l₂ r₂ b₂ c₁ c₂ k₁ k₂ s₁ s₂ hγ₁ hγ₂ hk₁ hk₂ h₁ h₂ hs₁ hs₂
  obtain ⟨hT₁, hfin₁, hE₁, -⟩ := hclosed γ₁ hγ₁
  obtain ⟨hT₂, hfin₂, hE₂, -⟩ := hclosed γ₂ hγ₂
  have hE₁₂ : ∀ i, Φ.crossingEnds γ₂ i = Φ.crossingEnds γ₁ i := fun i => (hE₂ i).trans (hE₁ i).symm
  have hlevels : ∀ d, HasLevel (Φ.crossingEnds γ₁ k₁) d → d = e ∨ d = e + 1 := fun d hd => by
    have hS := Φ.isStripRel_crossingEnds (k := k₁) hT₁.isCrossingCircle hT₁.cross_dividing
    obtain ⟨h0, h1⟩ := hno.2 k₁ hk₁
    rw [← hE₁] at h0 h1
    have := hS.level_sub_le_one hd h0
    have := hS.level_sub_le_one h1 hd
    omega
  have hcop0 : IsCoprime (X.α 0) (X.β 0) := hcop 0
  obtain ⟨below, n, hn, hk⟩ : ∃ below n, (IsWaveFloors c₁ b₁ k₁ (X.β 0) (X.α 0) s₁ below n ∨
      IsWaveFloors c₂ b₂ k₂ (X.β 0) (X.α 0) s₂ below n) ∧
      (IsKeptFloors X.α X.β q r e n ∨ (X.β r = 3 ∧ T₃ q r e n)) := by
    by_cases hver : IsVerticalPair L E' E
    · exact hchoice hT₁ hT₂ hE₁₂ hfin₁ hfin₂ hq hr hqr hM hβq (hcop q) hβr (hcop r) he (by omega)
        hcop0 rfl rfl hk₁ hk₂ hlevels hs₁ ((horbit γ₁ hγ₁).1 hver) hs₂ ((horbit γ₂ hγ₂).1 hver)
    · have hnu := fun d h => X.not_unit_of_partner hX.1 (hX.2.resolve_left hver) hq hr hqr hβq d
        (Int.natAbs_eq_iff.1 h)
      obtain ⟨below, n, hn, hk⟩ := LevelFrame.exists_keptFloors_of_nonunit hT₁ hT₂ hE₁₂ hfin₁ hq hr
        hqr hM hβq (hcop q) (X.two_le r) (hcop r) hnu he (by omega) hcop0 hk₁ hk₂ hlevels hs₁ hs₂
        ((horbit γ₁ hγ₁).2 hver)
      exact ⟨below, n, hn, .inl hk⟩
  have hkk : stripPart k₂ = stripPart (k₁ + 1) := by
    rw [hk₂, stripPart_add hq hr hqr hk₁, if_neg (by decide)]
  have hN : ((X.β 0).toNat : ℤ) = X.β 0 := Int.toNat_of_nonneg (by omega)
  obtain ⟨S, T, hS, hT', -, -, hy, hz⟩ := hs₁.exists_stripPaths hT₁ hs₂ hT₂ hE₁₂ hkk hN
  rcases hn with hn | hn
  exacts [hkept q r hq hr hqr hβq hβr e he γ₁ a₁ l₁ r₁ b₁ c₁ k₁ s₁ h₁ hs₁ S T _ hS hT' hN hy
      below n hn hk,
    hkept q r hq hr hqr hβq hβr e he γ₂ a₂ l₂ r₂ b₂ c₂ k₂ s₂ h₂ hs₂ T S _ hT' hS hN hz
      below n hn hk]

end Manifold3.SeifertIsotopy.LevelBlocks

end
