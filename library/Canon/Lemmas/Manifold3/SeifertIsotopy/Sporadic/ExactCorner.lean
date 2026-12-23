/-
An exact corner of a low and a high arc improves the knot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BridgeEndgame
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LevelTransfer
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LoopEndgame
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RunClass
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlabGraphs
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Chain

/-!
# An exact corner

A low arc and a high arc meet at one corner, and their classes compose to a run of `D` different
arcs. Then the feet of the two bridges deform to the simple foot of the run: if it joins two
crossings of the knot the knot gets thinner, and if it returns to its first crossing the knot goes
into the level.

## Main results

* `Manifold3.SeifertIsotopy.exists_gauge_neg`
* `Manifold3.SeifertIsotopy.IsBandPushed.isImprovable_of_exact_corner`
* `Manifold3.SeifertIsotopy.IsBandPushed.isImprovable_of_exact_corner_reversed`
-/

open Set Function Filter Topology Port Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M}
  {α : ℕ} {a : ℝ × ℝ → M} {W W' : Set M} {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)}
  {δ δ' : ℝ} {q q' κ κ' : ℤ} {c c' d d' T ta t₀ t₁ : ℝ} {η : I} {n N : ℕ} [NeZero n] {τ : ℤ}
  {θ θ' : ℤ → ℝ} {u : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}}
  {cc : ZMod n → C(I, {y : M // h y = ta})} {K : Type*} [Group K]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- Improvements of the opposite height are improvements. -/
theorem IsImprovable.of_neg {U : Set ℝ} (hI : IsImprovable (fun x => -h x) γ (-U)) :
    IsImprovable h γ U := by
  obtain ⟨f, hf, ⟨hext, hlt, hnc⟩ | ⟨t, ht, hlev⟩⟩ := hI
  · refine ⟨f, hf, Or.inl ⟨by simpa [Function.comp_def] using hext.neg, ?_,
      fun s => mt (mfderiv_neg_eq_zero_iff _).2 (hnc s)⟩⟩
    rw [← pairWidth_neg (h ∘ f ∘ γ), ← pairWidth_neg (h ∘ γ)]
    exact hlt
  · exact ⟨f, hf, Or.inr ⟨-t, ht, fun y hy => neg_eq_iff_eq_neg.1 (hlev hy)⟩⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- **A gauge seen from the opposite height.** Classes carried over and arcs keep their values. -/
theorem exists_gauge_neg
    (V : ∀ {x y : LevelOff h γ T}, Path.Homotopic.Quotient x y → K)
    (hmul : ∀ {x y z : LevelOff h γ T} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p')
    (hinj : ∀ {x y : LevelOff h γ T} (p p' : Path.Homotopic.Quotient x y), V p = V p' → p = p') :
    ∃ V' : ∀ {x y : LevelOff (fun z => -h z) γ (-T)}, Path.Homotopic.Quotient x y → K,
      (∀ {x y z : LevelOff (fun z => -h z) γ (-T)} (p : Path.Homotopic.Quotient x y)
        (p' : Path.Homotopic.Quotient y z), V' (p.trans p') = V' p * V' p') ∧
      (∀ {x y : LevelOff (fun z => -h z) γ (-T)} (p p' : Path.Homotopic.Quotient x y),
        V' p = V' p' → p = p') ∧
      (∀ {x y : LevelOff h γ T} {x' y' : LevelOff (fun z => -h z) γ (-T)}
        (C : Path.Homotopic.Quotient x y) (hx : x' = (levelOffNeg h γ T).symm x)
        (hy : y' = (levelOffNeg h γ T).symm y),
        V' ((C.map ((levelOffNeg h γ T).symm : C(_, _))).cast hx hy) = V C) ∧
      ∀ {b : ℤ → C(I, Cover)} {sh κ : ℤ} (pb : IsPushed h γ Θ c d T Φ b sh κ η)
        (pb' : IsPushed (fun z => -h z) γ (fun s => Θ (-s)) (-d) (-c) (-T) Φ b sh κ η) (m : ℤ),
        V' (Path.Homotopic.Quotient.mk (pb'.arc m)) =
          V (Path.Homotopic.Quotient.mk (pb.arc m)) := by
  let ν : C(LevelOff (fun x => -h x) γ (-T), LevelOff h γ T) := levelOffNeg h γ T
  refine ⟨fun p => V (p.map ν), fun p p' => ?_, fun p p' hpp => ?_, fun {x y x' y'} C hx hy => ?_,
    fun pb pb' m => ?_⟩
  · induction p using Path.Homotopic.Quotient.ind with | mk p =>
    induction p' using Path.Homotopic.Quotient.ind with | mk p' =>
    simp only [← hmul, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      Path.map_trans]
  · induction p using Path.Homotopic.Quotient.ind with | mk p =>
    induction p' using Path.Homotopic.Quotient.ind with | mk p' =>
    have h1 := hinj _ _ hpp
    simp only [← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.eq] at h1 ⊢
    exact (h1.map ⟨_, (levelOffNeg h γ T).symm.continuous⟩).pathCast rfl rfl
  · induction C using Path.Homotopic.Quotient.ind with | mk p =>
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact gauge_eq_of_apply_eq V p _ fun s => (levelOffNeg h γ T).apply_symm_apply (p s)
  · simp only [← Path.Homotopic.Quotient.mk_map]
    exact gauge_eq_of_apply_eq V _ _ fun s => Subtype.ext (Subtype.ext
      (levelProj_neg h Θ T _))

/-- **An exact corner improves the knot.** -/
theorem IsBandPushed.isImprovable_of_exact_corner (o : Manifold.Orientation (𝓡 3) M)
    (B : IsBandMap γ α a) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (Gp : IsGeneralPosition h γ a)
    (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η) (hS : IsStripSide a W Φ ψ δ q κ)
    (hS' : IsStripSide a W' Φ' ψ' δ' q' κ') (hWW : Disjoint W W')
    (hcompl : W ∪ W' = (a '' strip)ᶜ) (G : IsBandGraph γ a h ta τ θ θ' u P cc) {e : ℤ}
    (he : ∀ i, θ' i + δ = θ (i + e)) (hP : IsArcGraph P cc) (hθ : StrictMono θ)
    (hN : n = α * N) (hta : ta ∈ Icc c' d') (hta₀ : ta ∈ Icc c d)
    (hdom : ∀ x, h (Φ (coverMap x)) = ta → pushDomain h Φ c d η ∈ 𝓝 x)
    (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁)
    (hreg₀ : IsRegularLevel (h ∘ a) t₀) (hreg₁ : IsRegularLevel (h ∘ a) t₁)
    (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    (hknot : ∀ s, h (γ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ) s ≠ 0) {U : Set ℝ} (hTU : T ∈ U)
    (V : ∀ {x y : LevelOff h γ T}, Path.Homotopic.Quotient x y → K)
    (hmul : ∀ {x y z : LevelOff h γ T} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p')
    (hinj : ∀ {x y : LevelOff h γ T} (p p' : Path.Homotopic.Quotient x y), V p = V p' → p = p')
    {i j j' l D : ℤ} {e₀ p₀ q₀ e₁ p₁ q₁ : ℝ} {wl wh : ℝ → ℝ × ℝ}
    (hlow : IsSideArc (h ∘ a) t₀ e₀ p₀ q₀ wl)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ q₁ wh)
    {L : Path.Homotopic.Quotient (hp.push (G.bandCorner hta i)) (hp.push (G.bandCorner hta j))}
    {R : Path.Homotopic.Quotient (hp.push (G.bandCorner hta j')) (hp.push (G.bandCorner hta l))}
    (hL : hp.IsArcClass wl (G.bandCorner hta i) (G.bandCorner hta j) L)
    (hR : hp.IsArcClass wh (G.bandCorner hta j') (G.bandCorner hta l) R)
    (hj : (n : ℤ) ∣ j' - j) (hl : (n : ℤ) ∣ l - (i + D * (τ + e))) (hD : D ≠ 0)
    (hdist : ∀ x : ℕ, 0 < x → x < D.natAbs → ¬(n : ℤ) ∣ x * (τ + e))
    (hV : V L * V R = arcRun (fun m => V (Path.Homotopic.Quotient.mk
      ((hp.isPushed hS G he hta).arc m))) (τ + e) i D) :
    IsImprovable h γ U := by
  have hcopy := (G.coverMap_bandCorner hS hta hj).symm
  set R' := R.cast (hp.push_congr hcopy) rfl
  have hR' : hp.IsArcClass wh (G.bandCorner hta j) (G.bandCorner hta l) R' := hR.congr hcopy rfl
  obtain ⟨r, x, hr, hx, hxoff, hrx⟩ := hp.exists_simpleFoot hS hS' B hWW hcompl G he hP hta hta₀
    hdom V hmul hinj hD hl hdist (L.trans R')
    (by rw [hmul, gauge_cast V R, hV])
  by_cases hloop : (N : ℤ) ∣ l - i
  · have hfoot : hp.foot (G.bandCorner hta i) = hp.foot (G.bandCorner hta l) :=
      (hp.foot_bandCorner_eq_iff G B hθ hta hN i l).2 hloop
    have hmem : ((hp.foot (G.bandCorner hta i) : {y : M // h y = T}) : M) ∈ range γ := by
      refine (hp.flow.levelProj_mem_range_iff hp.level ?_).2 (edge_mem_range B ?_)
      · have := (G.family.arc i).level (-1) (left_mem_Icc.2 (by norm_num))
        simp only [comp_apply] at this
        rw [G.coe_bandCorner, ← G.family.left, this]
        exact hta₀
      · simp [G.coe_bandCorner]
    exact hp.isImprovable_of_arcClass_loop o B hh ht hc hd hT hreg₀ hreg₁ hfin hknot hTU hlow hhigh
      hL hR' r hr hfoot x hx (hrx.mono (singleton_subset_iff.2 hmem))
  obtain ⟨f, hf, hext, hlt, hreg⟩ := hp.exists_pairWidth_lt_of_arcClass o B hh ht hc hd hT hreg₀
    hreg₁ hfin (B.finite_eventValues hh Gp).2 Gp.knot_regular hknot hlow hhigh hL hR' r hr
    (fun h0 => hloop ((hp.foot_bandCorner_eq_iff G B hθ hta hN i l).1 h0)) x hx hxoff hrx
  exact ⟨f, hf, Or.inl ⟨hext, hlt, hreg⟩⟩

/-- **An exact corner with the high arc first improves the knot.** -/
theorem IsBandPushed.isImprovable_of_exact_corner_reversed (o : Manifold.Orientation (𝓡 3) M)
    (B : IsBandMap γ α a) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (Gp : IsGeneralPosition h γ a)
    (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η) (hS : IsStripSide a W Φ ψ δ q κ)
    (hS' : IsStripSide a W' Φ' ψ' δ' q' κ') (hWW : Disjoint W W')
    (hcompl : W ∪ W' = (a '' strip)ᶜ) (G : IsBandGraph γ a h ta τ θ θ' u P cc) {e : ℤ}
    (he : ∀ i, θ' i + δ = θ (i + e)) (hta' : ∀ y, h y = ta → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0)
    (hθ : StrictMono θ)
    (hN : n = α * N) (hta : ta ∈ Icc c' d') (hta₀ : ta ∈ Icc c d)
    (hdom : ∀ x, h (Φ (coverMap x)) = ta → pushDomain h Φ c d η ∈ 𝓝 x)
    (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁)
    (hreg₀ : IsRegularLevel (h ∘ a) t₀) (hreg₁ : IsRegularLevel (h ∘ a) t₁)
    (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    (hknot : ∀ s, h (γ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ) s ≠ 0) {U : Set ℝ} (hTU : T ∈ U)
    (V : ∀ {x y : LevelOff h γ T}, Path.Homotopic.Quotient x y → K)
    (hmul : ∀ {x y z : LevelOff h γ T} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p')
    (hinj : ∀ {x y : LevelOff h γ T} (p p' : Path.Homotopic.Quotient x y), V p = V p' → p = p')
    {i j j' l D : ℤ} {e₀ p₀ q₀ e₁ p₁ q₁ : ℝ} {wl wh : ℝ → ℝ × ℝ}
    (hlow : IsSideArc (h ∘ a) t₀ e₀ p₀ q₀ wl)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ q₁ wh)
    {R : Path.Homotopic.Quotient (hp.push (G.bandCorner hta i)) (hp.push (G.bandCorner hta j))}
    {L : Path.Homotopic.Quotient (hp.push (G.bandCorner hta j')) (hp.push (G.bandCorner hta l))}
    (hR : hp.IsArcClass wh (G.bandCorner hta i) (G.bandCorner hta j) R)
    (hL : hp.IsArcClass wl (G.bandCorner hta j') (G.bandCorner hta l) L)
    (hj : (n : ℤ) ∣ j' - j) (hl : (n : ℤ) ∣ l - (i + D * (τ + e))) (hD : D ≠ 0)
    (hdist : ∀ x : ℕ, 0 < x → x < D.natAbs → ¬(n : ℤ) ∣ x * (τ + e))
    (hV : V R * V L = arcRun (fun m => V (Path.Homotopic.Quotient.mk
      ((hp.isPushed hS G he hta).arc m))) (τ + e) i D) :
    IsImprovable h γ U := by
  obtain ⟨P', cc', G', -, -⟩ := G.exists_neg
  have hreg' : ∀ y, -h y = -ta → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => -h x) y ≠ 0 := fun y hy =>
    mt (mfderiv_neg_eq_zero_iff y).1 (hta' y (neg_injective hy))
  have hta'' : -ta ∈ Icc (-d') (-c') := ⟨neg_le_neg hta.2, neg_le_neg hta.1⟩
  obtain ⟨V', hmul', hinj', hback, harc⟩ := exists_gauge_neg V hmul hinj
  refine IsImprovable.of_neg (hp.neg.isImprovable_of_exact_corner o B hh.neg Gp.neg hS hS' hWW
    hcompl G' he (G'.isArcGraph B hh.neg hreg') hθ hN hta'' ⟨neg_le_neg hta₀.2, neg_le_neg hta₀.1⟩
    (fun x hx => ?_) (neg_lt_neg ht) (neg_le_neg hd) (neg_le_neg hc) (by linarith)
    (by simpa [Function.comp_def] using hreg₁.neg) (by simpa [Function.comp_def] using hreg₀.neg)
    (fun v hv => ?_) (fun s hs => ?_) (U := -U) (by simpa using hTU) V' hmul' hinj'
    (wl := wh) (wh := wl) (by simpa [Function.comp_def] using hhigh)
    (by simpa [Function.comp_def] using hlow) hR.neg hL.neg hj hl hD hdist ?_)
  · refine mem_of_superset (hdom x (neg_injective hx)) fun z hz η' hη' => ?_
    exact ⟨neg_le_neg (hz η' hη').2, neg_le_neg (hz η' hη').1⟩
  · refine (hfin (-v) ⟨le_neg.1 hv.2, neg_le.1 hv.1⟩).subset fun y hy => ⟨hy.1, ?_⟩
    exact neg_eq_iff_eq_neg.1 hy.2
  · rw [show (fun x => -h x) ∘ γ = fun r => -(h ∘ γ) r from rfl, deriv.fun_neg, neg_ne_zero]
    exact hknot s ⟨neg_le_neg_iff.1 hs.2, neg_le_neg_iff.1 hs.1⟩
  · refine (congrArg₂ (· * ·) (hback R _ _) (hback L _ _)).trans (hV.trans ?_)
    exact congrArg (fun A => arcRun A (τ + e) i D)
      (funext fun m => (harc (hp.isPushed hS G he hta) _ m).symm)

end Manifold3.SeifertIsotopy

end
