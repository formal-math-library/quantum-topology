/-
The number of Dehn twists that generate a mapping class group, read modulo two.
-/
import Canon.Lemmas.LinearAlgebra.TransvectionCount
import Canon.Lemmas.Surface.TwistTransvection.Crossing
import Canon.Lemmas.Surface.TwistTransvection.Twist
import Canon.Surface.ClosedOriented
import Canon.Surface.HumphriesSystem

/-!
# Fewer than `2 g + 1` twists do not generate

On a closed surface of genus `g ≥ 2` every Dehn twist acts on the classes of maps to the circle
modulo two by a transvection of the cup form.  The curves of a system in Humphries' pattern give a
spanning set of vectors of transvections, two of them orthogonal with their sum a third.  So no
`2 g` twists generate, once one such system exists.

## Main result

* `Surface.two_mul_add_one_le_of_isHumphriesSystem`: the bound, given one system with twists.
-/

open Set Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- Every Dehn twist acts by a transvection of a form which all homeomorphisms keep. -/
theorem IsDehnTwist.exists_transvection {o : Manifold.Orientation (𝓡 2) S} {c : Set S}
    {φ : Mod o (∅ : Set S)} (h : IsDehnTwist o ∅ c φ)
    {B : LinearMap.BilinForm (ZMod 2) (ModN (Bruschlinsky.H1 S) 2)} (hB : B.IsAlt)
    (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
    (hinv : ∀ (e : S ≃ₜ S) a b,
      B (pullbackModTwo (e : C(S, S)) a) (pullbackModTwo (e : C(S, S)) b) = B a b) :
    ∃ D : ModN (Bruschlinsky.H1 S) 2, ∀ f : diffeoGroup o (∅ : Set S),
      (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ →
      ∀ v, pullbackModTwo ((f : S ≃ₜ S) : C(S, S)) v = v + B v D • D := by
  obtain ⟨e, d, -, -, -, -, -, -, hact⟩ := h.exists_pullbackModTwo_eq
  obtain ⟨f₀, hf₀⟩ := QuotientGroup.mk_surjective φ
  have hiso := LinearMap.BilinForm.eq_transvection_of_isometry hB hnd (degreeModTwo (core e))
    (ModN.mkQ 2 (cls d)) fun v w => by
      rw [← hact f₀ hf₀, ← hact f₀ hf₀]
      exact hinv _ v w
  rcases hiso with he | hD | hBD
  · exact ⟨0, fun f hf v => by simp [hact f hf, he]⟩
  · exact ⟨0, fun f hf v => by simp [hact f hf, hD]⟩
  · exact ⟨_, fun f hf v => by rw [hact f hf, hBD]⟩

/-- A sequence over two elements with `A (m - 1) + A (m + 1) = 0` inside a range of even length
and zero just outside vanishes on the range. -/
theorem eq_zero_of_chain {n : ℕ} {A : ℕ → ZMod 2} (h0 : A 0 = 0) (hn : A (2 * n + 1) = 0)
    (h : ∀ m, 1 ≤ m → m ≤ 2 * n → A (m - 1) + A (m + 1) = 0) :
    ∀ m, m ≤ 2 * n → A m = 0 := by
  have heven : ∀ i, i ≤ n → A (2 * i) = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      have := h (2 * i + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel, ih (by omega), zero_add] at this
      rwa [mul_add_one]
  have hodd : ∀ i, i ≤ n → A (2 * (n - i) + 1) = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => hn
    | succ i ih =>
      intro hi
      have := h (2 * (n - i)) (by omega) (by omega)
      rw [ih (by omega), add_zero] at this
      rwa [show 2 * (n - (i + 1)) + 1 = 2 * (n - i) - 1 by omega]
  intro m hm
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · exact heven i (by omega)
  · simpa [show n - (n - i) = i by omega] using hodd (n - i) (Nat.sub_le _ _)

/-- **Humphries' bound from one system.**  If some system of curves in Humphries' pattern has
Dehn twists, no fewer than `2 g + 1` Dehn twists generate the mapping class group. -/
theorem two_mul_add_one_le_of_isHumphriesSystem (Sg : ClosedOriented S g) (hg : 2 ≤ g)
    {a : ℕ → Set S} (ha : IsHumphriesSystem g a)
    (hatw : ∀ i ∈ humphriesIndices g, ∃ φ, IsDehnTwist Sg.orientation ∅ (a i) φ)
    {k : ℕ} (c : Fin k → Set S) (T : Fin k → Mod Sg.orientation (∅ : Set S))
    (hT : ∀ i, IsDehnTwist Sg.orientation ∅ (c i) (T i))
    (h : Subgroup.closure (Set.range T) = ⊤) : 2 * g + 1 ≤ k := by
  classical
  obtain ⟨B, hB, hnd, hfin, hrank, hinv⟩ := Sg.isOfType.exists_parityForm
  have hmem : ∀ i, i ≤ 2 * g → i ∈ humphriesIndices g := fun i hi => by
    rw [humphriesIndices, if_pos hg]
    exact Finset.mem_range.2 (by omega)
  choose φ hφ using fun i : Fin (2 * g + 1) => hatw i (hmem i (Nat.lt_succ_iff.1 i.2))
  choose e d hrange he hsm hbij hd hdo hact using fun i => (hφ i).exists_pullbackModTwo_eq
  let D : Fin (2 * g + 1) → ModN (H1 S) 2 := fun i => ModN.mkQ 2 (cls (d i))
  let δ : Fin (2 * g + 1) → ModN (H1 S) 2 →ₗ[ZMod 2] ZMod 2 := fun i => degreeModTwo (core (e i))
  have hval : ∀ i j, δ i (D j) = (Circle.degree ((d j).comp (core (e i))) : ZMod 2) :=
    fun _ _ => rfl
  have hinj : ∀ i, Function.Injective (core (e i)) := fun i x y hxy =>
    congrArg Prod.fst ((he i).injective hxy)
  have hone : ∀ i j : Fin (2 * g + 1), humphriesMeets i j → δ i (D j) = 1 := by
    intro i j hij
    have hc := ha.crossOnce i (hmem i (Nat.lt_succ_iff.1 i.2)) j (hmem j (Nat.lt_succ_iff.1 j.2))
      hij
    rw [← hrange i, ← hrange j] at hc
    rw [hval]
    exact (ZMod.intCast_eq_one_iff_odd).2
      (odd_degree_dualMap (he j) (hsm j) (hbij j) (hd j) (hdo j) _ (hinj i) hc)
  have hzero : ∀ i j : Fin (2 * g + 1), i ≠ j → ¬ humphriesMeets i j → δ i (D j) = 0 := by
    intro i j hij hm
    have hc := ha.disjoint i (hmem i (Nat.lt_succ_iff.1 i.2)) j (hmem j (Nat.lt_succ_iff.1 j.2))
      (fun h => hij (Fin.ext h)) hm
    rw [← hrange i, ← hrange j] at hc
    rw [hval, degree_dualMap_eq_zero (hd j) (hdo j) _ hc.symm, Int.cast_zero]
  have hnbr : ∀ i : Fin (2 * g + 1), ∃ j : Fin (2 * g + 1),
      humphriesMeets i j ∧ humphriesMeets j i := by
    intro i
    unfold humphriesMeets
    have hi := i.2
    by_cases h0 : (i : ℕ) = 0
    · exact ⟨⟨4, by omega⟩, by simp [h0], by simp [h0]⟩
    by_cases hl : (i : ℕ) < 2 * g
    · exact ⟨⟨i + 1, by omega⟩, Or.inl ⟨by omega, rfl⟩, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
    · exact ⟨⟨i - 1, by omega⟩, Or.inr (Or.inl ⟨by simp; omega, by simp; omega⟩),
        Or.inl ⟨by simp; omega, by simp; omega⟩⟩
  -- each twist of the system is the transvection at its own class
  have hBD : ∀ i v, B v (D i) = δ i v := by
    intro i v
    obtain ⟨f₀, hf₀⟩ := QuotientGroup.mk_surjective (φ i)
    obtain ⟨j, hij, hji⟩ := hnbr i
    rcases LinearMap.BilinForm.eq_transvection_of_isometry hB hnd (δ i) (D i) (fun v w => by
      rw [← hact i f₀ hf₀, ← hact i f₀ hf₀]
      exact hinv _ v w) with h1 | h1 | h1
    · exact absurd ((hone i j hij).symm.trans (by rw [h1]; rfl)) one_ne_zero
    · exact absurd ((hone j i hji).symm.trans (by rw [h1, map_zero])) one_ne_zero
    · exact h1 v
  -- the pairing of the classes follows the pattern
  have hpair : ∀ i j : Fin (2 * g + 1),
      B (D j) (D i) = if humphriesMeets i j then 1 else 0 := by
    intro i j
    rw [hBD]
    split_ifs with hm
    · exact hone i j hm
    · rcases eq_or_ne i j with rfl | hij
      · rw [← hBD, hB.self_eq_zero]
      · exact hzero i j hij hm
  let b : Fin (2 * g) → ModN (H1 S) 2 := fun n => D n.succ
  have hb : LinearIndependent (ZMod 2) b := by
    rw [Fintype.linearIndependent_iff]
    intro A hA
    let A' : ℕ → ZMod 2 := fun m =>
      if hm : 1 ≤ m ∧ m ≤ 2 * g then A ⟨m - 1, by omega⟩ else 0
    have hchain : ∀ m, 1 ≤ m → m ≤ 2 * g → A' (m - 1) + A' (m + 1) = 0 := by
      intro m h1 h2
      have h3 := congrArg (fun x => B x (D ⟨m, by omega⟩)) hA
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        map_zero, LinearMap.zero_apply, b, hpair, mul_ite, mul_one, mul_zero] at h3
      have hiff : ∀ n : Fin (2 * g), humphriesMeets m (n.succ : Fin (2 * g + 1)) ↔
          (n : ℕ) = m ∨ (n : ℕ) + 2 = m := by
        intro n
        have := n.2
        simp [humphriesMeets]
        omega
      rw [Finset.sum_congr rfl fun n _ => if_congr (hiff n) rfl rfl] at h3
      have hsplit : ∀ n : Fin (2 * g), (if (n : ℕ) = m ∨ (n : ℕ) + 2 = m then A n else 0) =
          (if (n : ℕ) = m then A n else 0) + if (n : ℕ) + 2 = m then A n else 0 := by
        intro n
        split_ifs <;> first | (exfalso; omega) | simp
      rw [Finset.sum_congr rfl fun n _ => hsplit n, Finset.sum_add_distrib] at h3
      rw [← h3, add_comm]
      congr 1
      · by_cases hm : m + 1 ≤ 2 * g
        · rw [Finset.sum_eq_single ⟨m, by omega⟩ (fun n _ hn => if_neg fun he => hn (Fin.ext he))
            (by simp)]
          simp [A', hm]
        · rw [Finset.sum_eq_zero fun n _ => if_neg (by have := n.2; omega)]
          exact dif_neg (by omega)
      · by_cases hm : 2 ≤ m
        · rw [Finset.sum_eq_single ⟨m - 2, by omega⟩
            (fun n _ hn => if_neg fun he => hn (Fin.ext (by simp; omega))) (by simp)]
          simp [A', show m - 2 + 2 = m by omega, show 1 ≤ m - 1 ∧ m - 1 ≤ 2 * g by omega,
            show m - 1 - 1 = m - 2 by omega]
        · rw [Finset.sum_eq_zero fun n _ => if_neg (by omega)]
          exact dif_neg (by omega)
    intro n
    have h4 := eq_zero_of_chain (A := A') (dif_neg (by omega)) (dif_neg (by omega)) hchain
      (n + 1) (by have := n.2; omega)
    simpa [A', show (n : ℕ) + 1 ≤ 2 * g from n.2] using h4
  have hspan : Submodule.span (ZMod 2) (Set.range D) = ⊤ := by
    refine eq_top_iff.2 ?_
    rcases isEmpty_or_nonempty (Fin (2 * g)) with h' | h'
    · exact absurd h' (not_isEmpty_iff.2 ⟨⟨0, by omega⟩⟩)
    rw [← hb.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hrank])]
    exact Submodule.span_mono (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩)
  -- the three classes
  let i1 : Fin (2 * g + 1) := ⟨1, by omega⟩
  let i3 : Fin (2 * g + 1) := ⟨3, by omega⟩
  have hsum : D 0 = D i1 + D i3 := by
    refine sub_eq_zero.1 (hnd _ fun w => ?_)
    have hker : Set.range b ⊆ (LinearMap.ker (B (D 0 - (D i1 + D i3))) : Submodule _ _) := by
      rintro _ ⟨n, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, LinearMap.sub_apply,
        LinearMap.add_apply, b, hpair, i1, i3]
      have := n.2
      by_cases h3 : (n : ℕ) = 3
      · simp [humphriesMeets, h3]
      by_cases h1 : (n : ℕ) = 1
      · simp [humphriesMeets, h1, CharTwo.add_self_eq_zero]
      · simp [humphriesMeets, h1, h3]
    have htop : Submodule.span (ZMod 2) (Set.range b) = ⊤ :=
      have : Nonempty (Fin (2 * g)) := ⟨⟨0, by omega⟩⟩
      hb.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hrank])
    have := Submodule.span_le.2 hker
    rw [htop] at this
    exact this (Submodule.mem_top (x := w))
  have hne : ∀ i, D i ≠ 0 := by
    intro i h0
    obtain ⟨j, -, hji⟩ := hnbr i
    have := hone j i hji
    rw [h0, map_zero] at this
    exact zero_ne_one this
  -- all representatives of all classes keep what the generators keep
  let G : Set (ModN (H1 S) 2 → ModN (H1 S) 2) := {F | ∃ f : diffeoGroup Sg.orientation (∅ : Set S),
    F = pullbackModTwo ((f : S ≃ₜ S) : C(S, S))}
  choose DT hDT using fun i => (hT i).exists_transvection hB hnd hinv
  have hmulp : ∀ (f₁ f₂ : diffeoGroup Sg.orientation (∅ : Set S)) v,
      pullbackModTwo (((f₁ * f₂ : diffeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S) : C(S, S)) v =
        pullbackModTwo ((f₂ : S ≃ₜ S) : C(S, S))
          (pullbackModTwo ((f₁ : S ≃ₜ S) : C(S, S)) v) := by
    intro f₁ f₂ v
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact congrArg (ModN.mkQ 2)
      (pullback_comp ((f₂ : S ≃ₜ S) : C(S, S)) ((f₁ : S ≃ₜ S) : C(S, S)) a)
  have honep : ∀ v, pullbackModTwo (((1 : diffeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S) :
      C(S, S)) v = v := by
    intro v
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact congrArg (ModN.mkQ 2) (pullback_id a)
  have hG : ∀ F ∈ G, ∀ P : ModN (H1 S) 2 → Prop,
      (∀ i v, P v → P (v + B v (DT i) • DT i)) → ∀ v, P v → P (F v) := by
    rintro _ ⟨f, rfl⟩ P hP
    let Q : Mod Sg.orientation (∅ : Set S) → Prop := fun ψ => ∀ f, QuotientGroup.mk f = ψ →
      ∀ v, P v → P (pullbackModTwo (((f : diffeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S) :
        C(S, S)) v)
    suffices h' : ∀ ψ ∈ Subgroup.closure (Set.range T), Q ψ ∧ Q ψ⁻¹ from
      (h' (QuotientGroup.mk f) (by rw [h]; trivial)).1 f rfl
    intro ψ hψ
    induction hψ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨fun f hf v hv => by rw [hDT i f hf]; exact hP i v hv, fun f hf v hv => ?_⟩
      have hf' : QuotientGroup.mk f⁻¹ = T i := by rw [QuotientGroup.mk_inv, hf]; simp
      set w := pullbackModTwo ((f : S ≃ₜ S) : C(S, S)) v
      have h1 : pullbackModTwo (((f⁻¹ : diffeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S) :
          C(S, S)) w = v := by
        rw [← hmulp, mul_inv_cancel, honep]
      rw [hDT i _ hf'] at h1
      have h2 : w = v + B v (DT i) • DT i := by
        have h3 : B v (DT i) = B w (DT i) := by
          rw [← h1, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
            hB.self_eq_zero, smul_zero, add_zero]
        rw [h3, ← h1, add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]
      rw [h2]
      exact hP i v hv
    | one =>
      have h1 : Q 1 := fun f hf v hv => by
        rw [pullbackModTwo_eq_of_mk_eq (g := 1) (hf.trans (QuotientGroup.mk_one _).symm), honep]
        exact hv
      exact ⟨h1, by rwa [inv_one]⟩
    | mul x y _ _ hx hy =>
      have hq : ∀ x y, Q x → Q y → Q (x * y) := by
        intro x y hx hy f hf v hv
        obtain ⟨f₁, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨f₂, rfl⟩ := QuotientGroup.mk_surjective y
        rw [pullbackModTwo_eq_of_mk_eq (g := f₁ * f₂) (hf.trans (QuotientGroup.mk_mul _ _ _).symm),
          hmulp]
        exact hy f₂ rfl _ (hx f₁ rfl v hv)
      exact ⟨hq x y hx.1 hy.1, by rw [mul_inv_rev]; exact hq _ _ hy.2 hx.2⟩
    | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩
  have key := LinearMap.BilinForm.finrank_lt_card_of_transvections hB hnd DT G hG
    (Set.range D) hspan ?_ (mem_range_self i1) (mem_range_self i3) (hsum ▸ mem_range_self 0)
    (hne i1) (hne i3) (hsum ▸ hne 0) (by simp [hpair, humphriesMeets, i1, i3])
  · omega
  · rintro _ ⟨i, rfl⟩
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ i)
    exact ⟨f, funext fun v => by rw [hact i f hf, hBD]⟩

end Surface
