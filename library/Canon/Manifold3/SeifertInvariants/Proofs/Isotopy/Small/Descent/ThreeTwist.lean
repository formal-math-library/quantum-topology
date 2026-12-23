/-
An isotopy of the sides carries the bottom circle to three floors.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.SwitchLetters
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ThreeTwistWord
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.TwistLoops
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.ThreeStep
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.TwistFrame

/-!
# The twist at three floors

Let a part `q` have multiplicity two and the other part `r` multiplicity three, and let the
heights have three floors. Blocks turned by the levels of the floors have units for the gluings
of the bottom and of `r`, so the two ends can be exchanged. The twist of the new blocks exchanges
two short polygons which the switch carries to the circle of the bottom disc and to the polygon
of the heights. So an isotopy of the sides carries the one to the other.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.hasThreeTwist`
-/

open Set Function Filter Topology Complex FundamentalGroup
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] in
open SeifertBlocks in
/-- A closed polygon of heights is a circle of the middle level. -/
private theorem exists_levelCircle {α β a b : Fin 3 → ℤ} (B : SeifertBlocks o α β a b) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε)) {P : ℕ} {Q : ℤ}
    {h : ℤ → ℝ} (hh : ∀ m, h (m + 2 * (P : ℤ)) = h m + Q) (hn : ∀ m, ∀ z : ℤ, h m ≠ z) :
    ∃ c : C(Circle, ↥(B.height ε ⁻¹' {midValue})), ∀ t : ℝ,
      (c (Circle.exp (2 * π * t)) : M) = B.levelChart hg (heightLine P h t) := by
  have hoff := heightLine_notMem_spots (P := (P : ℤ)) hn
  obtain ⟨c, hc⟩ := Surface.exists_circleMap_of_periodic
    (γ := fun t => (⟨B.levelChart hg (heightLine P h t),
      (B.levelChart_mem hε hε' hg (hoff t)).1⟩ : ↥(B.height ε ⁻¹' {midValue})))
    ((continuous_iff_continuousAt.2 fun t => (B.continuousAt_levelChart hε hε' hg (hoff t)).comp
      (continuous_heightLine _ _).continuousAt).subtype_mk _)
    (fun t => Subtype.ext ((B.levelChart_eq_iff hε hε' hg (hoff _) (hoff _)).2
      ⟨P, Q, heightLine_add_one hh t⟩).symm)
  exact ⟨c, fun t => congrArg Subtype.val (hc t)⟩

open SeifertBlocks in
/-- The twist of the blocks exchanges the heights of closed polygons. -/
private theorem exists_twist_polygons {α β a b : Fin 3 → ℤ} (B : SeifertBlocks o α β a b) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε)) {q : Fin 3}
    (hq : q ≠ 0) (hβ : β q = 2) {d : ℤ} (hd : α q + 2 * d = 1) :
    ∃ (g : M ≃ₜ M) (gL : C(↥(B.height ε ⁻¹' {midValue}), ↥(B.height ε ⁻¹' {midValue}))),
      Homeomorph.IsotopicThrough ⊤ g 1 ∧
      g '' (B.height ε ⁻¹' Iic midValue) = B.height ε ⁻¹' Iic midValue ∧
      g '' (B.height ε ⁻¹' Ici midValue) = B.height ε ⁻¹' Ici midValue ∧
      (∀ x, (gL x : M) = g x) ∧
      ∀ (P : ℕ) (Q : ℤ) (h h' : ℤ → ℝ)
        (c c' : C(Circle, ↥(B.height ε ⁻¹' {midValue}))),
        0 < P → (∀ n, h (n + 2 * (P : ℤ)) = h n + Q) →
        (∀ n, ∀ z : ℤ, h n ≠ z) → (∀ n, ∀ z : ℤ, h' n ≠ z) →
        (∀ n, stripPart n = q → ⌊h (n + 1)⌋ = ⌊h n⌋ + (d - 1) ∨ ⌊h (n + 1)⌋ = ⌊h n⌋ + d) →
        (∀ n, ⌊h' n⌋ = if stripPart n = q then ⌊h (n + 1)⌋ - (d - 1) else ⌊h (n - 1)⌋ + d) →
        (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : M) = B.levelChart hg (heightLine P h t)) →
        (∀ t : ℝ, (c' (Circle.exp (2 * π * t)) : M) = B.levelChart hg (heightLine P h' t)) →
        (gL.comp c).Homotopic c' := by
  obtain ⟨αm, am, αn, an, Bm, Bn, g, f, Qm, Qn, φ, hBm, hBn, hm, hn, hiso, hlo, hhi, hf, hQm,
    hQn, hφ, K, hK₁, hK₂⟩ := B.exists_twist hε hε' hg hq hβ hd
  obtain ⟨jm, hjm⟩ := B.exists_levelId Bm hm
  obtain ⟨jn, hjn⟩ := Bn.exists_levelId B hn.symm
  have hgL : ∀ x, ((jn.comp (f.comp jm)) x : M) = g x := fun x => by simp [hjn, hf, hjm]
  exact ⟨g, jn.comp (f.comp jm), hiso, hlo, hhi, hgL, (B.homotopic_twist_loops hε hε' hg hq hBm
    hBn hm hn hf hQm hQn hφ hK₁ hK₂ hgL).1⟩

namespace LevelBlocks

open SeifertBlocks

variable {L A A' D F : Set M}

/-- **The twist at three floors.** If a part has multiplicity two and the other three, an isotopy
of the sides carries the bottom circle to each polygon with three floors. -/
theorem hasThreeTwist (X : LevelBlocks o L A A') (Φ : LevelFrame L A A' D F X.α X.β)
    (hΦ : X.IsModelFrame Φ) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r)
    (hβq : X.β q = 2) (hβr : X.β r = 3) : Φ.HasThreeTwist q r := by
  intro h hh hnz hthree
  have hε := X.isSweep.pos
  obtain ⟨hε8, hg⟩ := X.small
  obtain ⟨P, hP⟩ : ∃ P : ℕ, X.β 0 = P :=
    ⟨_, (Int.toNat_of_nonneg (by linarith [X.two_le 0])).symm⟩
  have hP2 : 2 ≤ P := by have := X.two_le 0; omega
  have hper := heights_add_period (by omega) hh
  rw [hP] at hper hthree
  obtain ⟨σ, m₀, t, hσ, hm₀, htq, htr, hsum, hδ⟩ := hthree.exists_turn hP2 hq hr hqr hper
  obtain ⟨d, hd⟩ : ∃ d, 2 * d = 1 + σ := by
    rcases hσ with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
  -- turned blocks with the ends `0` and `r` exchanged
  set αn : Fin 3 → ℤ := fun i => X.α i - ![t 1 + t 2, -t 1, -t 2] i * X.β i with hαn
  obtain ⟨Bn, hBn, -, hheight⟩ : ∃ Bn : SeifertBlocks o αn X.β
      (fun i => X.a i - ![t 1 + t 2, -t 1, -t 2] i * X.b i) X.b,
      (∀ φ, ∀ z ∈ domain, Bn.pants (φ, z) = X.blocks.pants (φ + Complex.arg (turnMap t z), z)) ∧
      (∀ i, ∃ d c : ℝ, ∀ x w, ‖w‖ ≤ Real.exp (-2) →
        Bn.torus i (x, w) = X.blocks.torus i (turnShift d c (x, w))) ∧
      ∀ ε, Bn.height ε = X.blocks.height ε := X.blocks.exists_resected t
  obtain ⟨B', s, u₀, s', -, hs, hsb, hsc, hsr, hpants, htorus⟩ := Bn.exists_permuted r 0
  have hn0 : αn 0 = σ := by simp [hαn, hP, hsum]; ring
  have hnr : αn r = σ := by
    fin_cases r <;> simp [hαn] at hr hβr htr ⊢ <;> rw [hβr] <;> linarith
  have hnq : αn q = -σ := by
    fin_cases q <;> simp [hαn] at hq hβq htq ⊢ <;> rw [hβq] <;> linarith
  obtain ⟨ks, f, Q', Q, φ, hks, hkslo, hkshi, hf, hQ', hQ, hφ, K, hK₂, hK₁⟩ :=
    Bn.exists_switch_letters B' hr hs hsb hsc hsr (fun φ z hz => by simp [hpants φ z hz])
      (fun j => by
        obtain ⟨d, c, hdc⟩ := htorus j
        exact ⟨d, fun t => by simp [hdc t 0 (by simpa using (Real.exp_pos u₀).le), turnShift]⟩)
      (hn0.symm ▸ hσ) (hnr.symm ▸ hσ) hε hε8 hg hε hε8 hg
  obtain ⟨gT, gTL, hgT, hgTlo, hgThi, hgTL, hcarry⟩ :=
    exists_twist_polygons B' hε hε8 hg hq
      (by simpa [Equiv.swap_apply_of_ne_of_ne hq hqr] using hβq) (d := d)
      (by simp only [comp_apply, Equiv.swap_apply_of_ne_of_ne hq hqr]; rw [hnq]; linarith)
  have e₀ : αn 0 * X.β 0 = σ * P := by rw [hn0, hP]
  have er : αn r * X.β r = 3 * σ := by rw [hnr, hβr]; ring
  rw [er, e₀] at hK₂
  rw [er, e₀] at hK₁
  obtain ⟨h₁, h₂, τ, hh₁, hn₁, hh₂, hn₂, hlev, hfl, hτ, hband, htwin⟩ :=
    exists_sixHeights φ Q.letters.rel hq hr hqr hσ hd hP2 hm₀ hδ hK₂ hK₁
  -- the loops and their words
  obtain ⟨j, hj⟩ := X.blocks.exists_levelId Bn (hheight _)
  obtain ⟨i, hi⟩ := Bn.exists_levelId X.blocks (hheight _).symm
  obtain ⟨cγ, hcγ⟩ := exists_levelCircle X.blocks hε hε8 hg hper hnz
  obtain ⟨c₁, hc₁⟩ := exists_levelCircle B' hε hε8 hg (P := 3) hh₁ hn₁
  obtain ⟨c₂, hc₂⟩ := exists_levelCircle B' hε hε8 hg (P := 3) hh₂ hn₂
  have hturn : ∀ φ, ∀ z ∈ domain,
      B'.pants (φ, z) = B'.pants (φ + Complex.arg (turnMap 0 z), z) := fun φ z _ => by
    simp [turnMap]
  have w₁ := B'.representsLoop_heightLine B' hε hε8 hg hturn hQ' (ContinuousMap.id _)
    (fun _ => rfl) (P := 3) (by norm_num) hn₁ hc₁
  have w₂ := B'.representsLoop_heightLine B' hε hε8 hg hturn hQ' (ContinuousMap.id _)
    (fun _ => rfl) (P := 3) (by norm_num) hn₂ hc₂
  have wγ := X.blocks.representsLoop_heightLine Bn hε hε8 hg hBn hQ j hj (P := P) (by omega) hnz
    (c := j.comp cγ) fun t => by simp [hj, hcγ]
  set w₀ : Circle := Circle.exp (π / 2)
  have hspot : ∀ z : Circle, (0 : ℂ) + ((1 / 8 : ℝ) : ℂ) * (w₀ * z : Circle) ∉ spots := fun z => by
    refine add_notMem_spots ⟨0, 0, by simp, by simp⟩ ?_
      (mul_ne_zero (by norm_num) (Circle.coe_ne_zero _))
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num
  let cs : C(Circle, ↥(X.blocks.height X.ε ⁻¹' {midValue})) :=
    ⟨fun z => ⟨X.blocks.levelChart hg (0 + ((1 / 8 : ℝ) : ℂ) * (w₀ * z : Circle)),
      (X.blocks.levelChart_mem hε hε8 hg (hspot z)).1⟩,
      (continuous_iff_continuousAt.2 fun z =>
        (X.blocks.continuousAt_levelChart hε hε8 hg (hspot z)).comp
          (f := fun z : Circle => (0 : ℂ) + ((1 / 8 : ℝ) : ℂ) * (w₀ * z : Circle))
          (by fun_prop : Continuous _).continuousAt).subtype_mk _⟩
  have wS := X.blocks.representsLoop_spotCircle Bn hε hε8 hg hBn hQ j hj
    (r := 1 / 8) (by norm_num) (by norm_num) (c := j.comp cs) fun t => by
      rw [ContinuousMap.comp_apply, hj]
      refine congrArg (X.blocks.levelChart hg) ?_
      apply Complex.ext <;>
        simp [w₀, Circle.coe_exp, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  obtain ⟨ι, e, he, hι, wι⟩ : ∃ (ι : C(Circle, Circle)) (e : ℝ), (e = 1 ∨ e = -1) ∧
      (∀ u : ℝ, ι (Circle.exp (2 * π * u)) = Circle.exp (2 * π * (e * u))) ∧
      RepresentsLoop ((Q.letters.V * Q.letters.U⁻¹) ^ τ)⁻¹ (j.comp (cs.comp ι)) := by
    rcases hτ with rfl | rfl
    · exact ⟨ContinuousMap.id _, 1, .inl rfl, fun u => by simp, by simpa using wS⟩
    · refine ⟨⟨fun z => z⁻¹, continuous_inv⟩, -1, .inr rfl,
        fun u => by simp [← Circle.exp_neg], ?_⟩
      rw [zpow_neg_one]
      exact wS.inv fun z => rfl
  have hom₁ : (f.comp c₁).Homotopic (j.comp (cs.comp ι)) :=
    (((hφ.representsLoop w₁).iff_isConj).2 (by
      rw [map_inv]; exact isConj_inv_inv hband)).homotopic_of_representsLoop wι
  have hom₂ : (f.comp c₂).Homotopic (j.comp cγ) :=
    (((hφ.representsLoop w₂).iff_isConj).2 (by
      rw [map_inv]; exact isConj_inv_inv htwin)).homotopic_of_representsLoop wγ
  have homT : (gTL.comp c₁).Homotopic c₂ :=
    hcarry 3 σ h₁ h₂ c₁ c₂ (by norm_num) hh₁ hn₁ hn₂ hlev hfl hc₁ hc₂
  -- to the level of the frame
  obtain ⟨k, hk, hkL, hkA, hkA', hchart⟩ := hΦ
  let kL : C(↥(X.blocks.height X.ε ⁻¹' {midValue}), L) :=
    ⟨fun x => ⟨k x, hkL.le (mem_image_of_mem _ x.2)⟩,
      (k.continuous.comp continuous_subtype_val).subtype_mk _⟩
  set g : M ≃ₜ M := k * (ks * (gT * (ks⁻¹ * k⁻¹))) with hgdef
  have hgapp : ∀ x, g (k (ks x)) = k (ks (gT x)) := fun x => by
    show k (ks (gT (ks.symm (k.symm (k (ks x)))))) = _
    simp
  have hsets : ∀ {T T' : Set M}, k '' T = T' → ∀ {W : Set M}, ks '' W = T → gT '' W = W →
      g '' T' = T' := by
    intro T T' hT W hW hgW
    rw [← hT, ← hW, ← image_comp, ← image_comp,
      show (⇑g ∘ ⇑k) ∘ ⇑ks = ⇑k ∘ (⇑ks ∘ ⇑gT) from funext hgapp, image_comp,
      image_comp, hgW]
  have hgA : g '' A = A := hsets (hheight X.ε ▸ hkA) hkslo hgTlo
  have hgA' : g '' A' = A' := hsets (hheight X.ε ▸ hkA') hkshi hgThi
  have hLAA : L = A ∩ A' := by
    have e : k '' (X.blocks.height X.ε ⁻¹' Iic midValue) ∩
        k '' (X.blocks.height X.ε ⁻¹' Ici midValue) = L := by
      rw [← image_inter k.injective, ← preimage_inter, inter_comm (Iic _), Ici_inter_Iic,
        Icc_self, hkL]
    rw [hkA, hkA'] at e
    exact e.symm
  have hgL : g '' L = L := by rw [hLAA, image_inter g.injective, hgA, hgA']
  have hside : IsSideIsotopy L A A' g :=
    ⟨hk.mul_one (hks.mul_one (hgT.mul_one (hks.inv_one.mul_one hk.inv_one))), hgL, hgA, hgA'⟩
  let gL : C(L, L) := ⟨fun x => ⟨g x, hgL.le (mem_image_of_mem _ x.2)⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  set K' : C(↥(B'.height X.ε ⁻¹' {midValue}), L) := kL.comp (i.comp f)
  have hKj : ∀ c : C(Circle, ↥(X.blocks.height X.ε ⁻¹' {midValue})),
      kL.comp (i.comp (j.comp c)) = kL.comp c := fun c =>
    ContinuousMap.ext fun z => Subtype.ext (by simp [kL, hi, hj])
  have hKg : ∀ c : C(Circle, ↥(B'.height X.ε ⁻¹' {midValue})),
      K'.comp (gTL.comp c) = gL.comp (K'.comp c) := fun c =>
    ContinuousMap.ext fun z => Subtype.ext (by simp [K', kL, gL, hi, hf, hgTL, hgapp])
  have chain : (kL.comp cγ).Homotopic (gL.comp (kL.comp (cs.comp ι))) := by
    have e1 : (kL.comp cγ).Homotopic (K'.comp c₂) :=
      hKj cγ ▸ ((ContinuousMap.Homotopic.refl kL).comp
        ((ContinuousMap.Homotopic.refl i).comp hom₂)).symm
    have e2 : (K'.comp c₁).Homotopic (kL.comp (cs.comp ι)) :=
      hKj (cs.comp ι) ▸ (ContinuousMap.Homotopic.refl kL).comp
        ((ContinuousMap.Homotopic.refl i).comp hom₁)
    have e3 : (K'.comp c₂).Homotopic (gL.comp (K'.comp c₁)) :=
      hKg c₁ ▸ ((ContinuousMap.Homotopic.refl K').comp homT).symm
    exact e1.trans (e3.trans ((ContinuousMap.Homotopic.refl gL).comp e2))
  -- the small circle is homotopic to that of the bottom disc
  obtain ⟨θ, δ, hθc, hθp, hθi, hθD, hδ, hθδ⟩ :=
    Φ.exists_bankLoop (r := 1 / 8) (by norm_num) (by norm_num)
  have hδcs : ∀ u : ℝ, δ u = kL (cs (Circle.exp (2 * π * u))) := fun u => Subtype.ext <| by
    show (δ u : M) = k (X.blocks.levelChart hg (0 + ((1 / 8 : ℝ) : ℂ) *
      (w₀ * Circle.exp (2 * π * u) : Circle)))
    rw [hδ, ← hchart _ (hspot _)]
    congr 1
    apply Complex.ext <;>
      simp [w₀, Circle.coe_exp, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  refine ⟨g, fun u => θ (e * u), fun u => kL (cγ (Circle.exp (2 * π * u))),
    fun u => gL (θ (e * u)), hside, hθc.comp (by fun_prop), fun u => ?_, fun u v huv => ?_, ?_,
    fun u => ?_, fun u => rfl, ?_⟩
  · rcases he with rfl | rfl
    · simpa using hθp u
    · show θ (-1 * (u + 1)) = θ (-1 * u)
      rw [← hθp (-1 * (u + 1))]
      ring_nf
  · obtain ⟨m, hm⟩ := hθi _ _ huv
    rcases he with rfl | rfl
    exacts [⟨m, by linarith⟩, ⟨-m, by push_cast; linarith⟩]
  · rw [hθD]
    refine ((Surjective.range_comp (f := fun u : ℝ => e * u) ?_) fun u => (θ u : M)).symm
    exact mul_left_surjective₀ (by rcases he with rfl | rfl <;> norm_num)
  · show k (cγ (Circle.exp (2 * π * u)) : M) = _
    rw [hcγ, hP, hchart _ (heightLine_notMem_spots hnz u)]
  · exact (Surface.LoopHomotopic.of_homotopic chain (γ' := fun u => gL (δ (e * u)))
      (fun u => rfl) fun u => by
        simp only [ContinuousMap.comp_apply, hι, hδcs]).trans
      (((hθδ.comp_mul he).symm).comp gL.continuous)

end LevelBlocks

end Manifold3.SeifertIsotopy

end
