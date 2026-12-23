/-
Exact lines of a plug whose spinor is small outside the plug follow one whole page.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LateLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageIndex
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThinTrajectories

/-!
# Exact lines that pass a page

Let the field of a plug move in a small set. If the spinor of a solution is small at a point outside
the plug, and the degrees of its ends differ by at most two, then the solution follows a whole page.
Before and after this page it is near the same generator, and there is one point more of the short
orbit on one side.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_passes_page`: the exact lines.
* `SeibergWitten.HeegaardPlug.exists_forall_exists_page`: sequences of paths.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot (IsFlowOn isSmoothField_slice)
open SeibergWitten.LargeField (alphaPart)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {d : M → Fin 3 → ℝ} {J : Type*}
  {q : J → SymmetricProductSpace S g}

/-- **Sequences of paths through a page.** If the spinors are small at the times `t₀ n` at points
outside the plug, and the degrees of the ends differ by at most two, there is one page. Up to a
bounded time, the paths are near their ends before and after `t₀ n`. -/
theorem exists_forall_exists_page (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hμ : ∀ (y x : SymmetricProductSpace S g)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)),
      IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u →
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
          ∃ μ, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j))
            y x u μ ∧ (1 ≤ μ ∨ μ = 0 ∧ ∀ w, u w = x))
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hqd : ∀ (y : SymmetricProductSpace S g) j u, IsWhitneyDisk (torus fun j => range (a j))
      (torus fun j => range (b j)) y (q j) u → y ∈ range q) {ε : ℝ} (hε : (F 0).IsFine ε)
    {K : Set S} (hK : IsClosed K) (hK1 : Disjoint K (c.symm '' closedBall 0 1))
    (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
    {χ : ℕ → ℕ} (hχ : StrictMono χ) {Ref E e}
    (hE : HasDegrees (fun n => F (χ n)) d K (range q) Ref E e) (D : ℝ) :
    ∃ R : ℕ → ℝ, ∀ (φ : ℕ → ℕ) (P : PathSequence o) (x y : J × ℕ) (l m : ℕ → ℤ) (t₀ : ℕ → ℝ),
      StrictMono φ → P.direction = d → (∀ n, R (φ n) ≤ P.strength n) →
        IsPlugSequence (fun n => F (χ (φ n))) (fun n => A (χ (φ n))) D P →
        (∀ n, l n ≤ m n + 2) → y.2 < T →
        (∀ n, ∀ᶠ s in atBot, IsNearLabel P (F 0) ε (q x.1) x.2 n s ∧
          E (φ n) (P.strength n) (q x.1, x.2) (P.path n s) = -m n) →
        (∀ n, ∀ᶠ s in atTop, IsNearLabel P (F 0) ε (q y.1) y.2 n s ∧
          E (φ n) (P.strength n) (q y.1, y.2) (P.path n s) = -l n) →
        (∀ n, ∃ z ∈ (F 0).slab (11 / 4) (13 / 4), ε ≤ ‖(F 0).winding z‖ ∧
          (t₀ n, z) ∈ P.smallSet n) →
        q y.1 = q x.1 ∧ y.2 = x.2 + 1 ∧ ∃ (ψ : ℕ → ℕ) (ρ : ℝ), StrictMono ψ ∧ ∀ᶠ n in atTop,
          l (ψ n) = m (ψ n) + 2 ∧ ∀ t,
            (t < t₀ (ψ n) - ρ → IsNearLabel P (F 0) ε (q x.1) x.2 (ψ n) t) ∧
              (t₀ (ψ n) + ρ < t → IsNearLabel P (F 0) ε (q y.1) y.2 (ψ n) t) := by
  obtain ⟨R, hR⟩ := exists_forall_isLevelChain hD hF hA.isClosed
    (fun n => (hA.handles_subset n).trans interior_subset) hA.eventually_time hd hd1 D hμ
  obtain ⟨R', hR'⟩ := exists_forall_sum_le hD (hF.comp hχ) ((hF.isFine_iff _).2 hε) hd hd1 hK hK1
    hK2 hE.eventually_eq (range_subset_iff.2 hqT) hE.eventually_two_le
      fun y hy x hx => hE.mem_closure y x hy hx
  refine ⟨fun n => max (R (χ n)) (R' n), fun φ P x y l m t₀ hφ hPd hPR hP hlm hy h₀ h₁ ht => ?_⟩
  obtain ⟨ψ, hψ, s, N, u, h2, h3, -, hc⟩ := hR ε hε (χ ∘ φ) P (fun j => l j - m j) (q x.1, x.2)
    (q y.1, y.2) (hχ.comp hφ) hPd (fun j => (le_max_left _ _).trans (hPR j)) hP
    (fun j => by linarith [hlm j]) (fun ψ hψ k s q' N u hc μ n h1 h2 h3 h4 => by
      have h5 (j : Fin (k + 1)) : (q' j).1 ∈ range q := by
        induction j using Fin.reverseInduction with
        | last => exact ⟨y.1, (congrArg Prod.fst h2).symm⟩
        | cast i hi =>
          obtain ⟨j, hj⟩ := hi
          exact hqd _ j (u i) (hj ▸ (hc.isLevel i).isWhitneyDisk)
      refine (hR' (φ ∘ ψ) (P.comp hψ) _ D (hφ.comp hψ) hPd
        (fun i => (le_max_right _ _).trans (hPR _)) (hP.comp hψ) k s q' N u
        ((hF.isLevelChain_iff _).2 hc) h5 (h2 ▸ hy)
        (fun i => l (ψ i) - m (ψ i)) (fun i => ?_) μ n h3 h4).mono fun i hi => hi.1
      filter_upwards [h₀ (ψ i)] with t ht
      filter_upwards [h₁ (ψ i)] with t' ht'
      have h6 : E (φ (ψ i)) (P.strength (ψ i)) (q' 0) (P.path (ψ i) t) = -m (ψ i) := h1 ▸ ht.2
      have h7 : E (φ (ψ i)) (P.strength (ψ i)) (q' (Fin.last k)) (P.path (ψ i) t') = -l (ψ i) :=
        h2 ▸ ht'.2
      change _ = E (φ (ψ i)) (P.strength (ψ i)) (q' 0) (P.path (ψ i) t) -
        E (φ (ψ i)) (P.strength (ψ i)) (q' (Fin.last k)) (P.path (ψ i) t')
      rw [h6, h7]
      ring) (hqT _) (hqT _) hy (fun n => (h₀ n).mono fun _ h => h.1)
    (fun n => (h₁ n).mono fun _ h => h.1) fun n => ⟨_, ht n⟩
  obtain ⟨ρ, hρ⟩ := hc.exists_isNearLabel
  refine ⟨congrArg Prod.fst h2, congrArg Prod.snd h2, ψ, 2 * ρ, hψ, ?_⟩
  filter_upwards [hρ, h3] with n h4 h5
  -- the times near the ends
  have h6 (t : ℝ) (ht : t + ρ < s n) : IsNearLabel P (F 0) ε (q x.1) x.2 (ψ n) t :=
    isNearLabel_comp_iff.1 (h4 0 t (fun i hi => absurd hi (Fin.not_lt_zero _)) fun i _ => ht)
  have h7 (t : ℝ) (ht : s n + ρ < t) : IsNearLabel P (F 0) ε (q y.1) y.2 (ψ n) t :=
    isNearLabel_comp_iff.1 (h4 1 t (fun i _ => ht) fun i hi => absurd hi (by
      rw [Subsingleton.elim i 0]
      exact Fin.not_le.2 Fin.zero_lt_one))
  obtain ⟨z, hz, hz0, hzt⟩ := ht (ψ n)
  have h8 : s n ≤ t₀ (ψ n) + ρ := not_lt.1 fun h =>
    (h6 _ h).slab_notMem hD.lt hε (hqT _) hz hz0 hzt
  have h9 : t₀ (ψ n) ≤ s n + ρ := not_lt.1 fun h =>
    (h7 _ h).slab_notMem hD.lt hε (hqT _) hz hz0 hzt
  exact ⟨by linarith, fun t => ⟨fun ht => h6 t (by linarith), fun ht => h7 t (by linarith)⟩⟩

/-- **Long near a generator** the paths have its label, and the degree of the end. -/
private theorem exists_forall_mem_gradedSet (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ K : Set S, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
      ∀ χ : ℕ → ℕ, StrictMono χ → ∀ Ref E e, HasDegrees (fun n => F (χ n)) d K (range q) Ref E e →
        ∀ D, ∃ R : ℕ → ℝ, ∀ (φ : ℕ → ℕ) (P : PathSequence o), StrictMono φ → P.direction = d →
          (∀ n, R (φ n) ≤ P.strength n) →
          IsPlugSequence (fun n => F (χ (φ n))) (fun n => A (χ (φ n))) D P →
          ∀ (x : J × ℕ) (s : ℕ → ℝ) (m : ℕ → ℤ), x.2 < T →
            (∀ C, ∀ᶠ n in atTop, ∀ t, |t - s n| < C → IsNearLabel P (F 0) ε (q x.1) x.2 n t) →
            (∀ᶠ n in atTop, ∃ t', (∀ t ∈ uIcc t' (s n), IsNearLabel P (F 0) ε (q x.1) x.2 n t) ∧
              E (φ n) (P.strength n) (q x.1, x.2) (P.path n t') = -m n) →
            ∀ᶠ n in atTop, ∀ c₀ z, (F 0).action (q x.1) + x.2 ≤ c₀ →
              P.path n (s n) = (-z.1, (√(P.strength n))⁻¹ • z.2) →
                z ∈ (F (χ (φ n))).gradedSet d ε (P.strength n) c₀ (E (φ n) (P.strength n)) q
                  ⟨x, m n⟩ := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_hasLabel hD hF hA hd hd1
  refine ⟨ε₁, hε₁, fun ε hε hfine K hK hK1 hK2 χ hχ Ref E e hE D => ?_⟩
  obtain ⟨R, hR⟩ := h1 D
  obtain ⟨R', hR'⟩ := exists_forall_eventually fun _ : Unit => hE.eventually_eq
  refine ⟨fun n => max (R (χ n)) (R' n), fun φ P hφ hPd hPR hP x s m hx h2 h3 => ?_⟩
  filter_upwards [hR ε hε hfine (χ ∘ φ) P (hχ.comp hφ) hPd
    (fun n => (le_max_left _ _).trans (hPR n)) hP s _ (hqT x.1) x.2 hx h2, h3,
    hP.eventually_isSmoothFamily, hφ.tendsto_atTop.eventually (hR' ()),
    (hχ.comp hφ).tendsto_atTop.eventually (hF.eventually_isThin hD.lt),
    hP.eventually_isClear_of_isNearLabel ((hF.isFine_iff _).2 hfine) hK1 hK2]
    with n h4 h5 h6 h7 h8 h9 c₀ z hz hzs
  replace h7 := h7 _ ((le_max_right _ _).trans (hPR n))
  replace h8 : (F (χ (φ n))).IsThin := h8
  obtain ⟨t', h10, h11⟩ := h5
  have h12 (t : ℝ) (ht : t ∈ uIcc t' (s n)) : (F (χ (φ n))).IsClear d K (P.path n t) :=
    hPd ▸ h9 _ _ _ (hqT _) ((hF.isNearLabel_iff _).2 (h10 t ht))
  have h13 := h12 _ right_mem_uIcc
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  have h14 : (P.path n (s n)).2 = (√(P.strength n))⁻¹ • z.2 := congrArg Prod.snd hzs
  refine ⟨(congrArg (· + _) (congrFun (hF.action_eq (χ (φ n))) _)).trans_le hz,
    ⟨P.path n (s n), isSmoothField_slice h6 _, h4, fun w => ?_⟩, ?_⟩
  · rw [h14]
    simp
  · have h15 : (F (χ (φ n))).IsClear d K (z.1, (√(P.strength n))⁻¹ • z.2) := by
      rw [← h14]
      exact ⟨h13.continuous, h13.ne_zero⟩
    refine Eq.trans ?_ h11
    refine ((h7 (q x.1, x.2) _ _ h15 h13).2 ?_).trans ((h7 (q x.1, x.2) _ _ h13
      (h12 _ left_mem_uIcc)).2 (PlugField.phaseClass_eq_one h8 hK0 hd1 hd.continuous hK.isCompact
        h6.2.continuous h12))
    rw [← PlugField.phaseClass_self h8 hK0 hd1 hd.continuous h13]
    exact congrArg (ContinuousLog.logClass K) (funext fun p => by
      simp only [PlugField.pagePhase, LargeField.phase, h14])

/-- **Exact lines through a page**: if the spinor is small at the time `t₀` at a point outside the
plug, and the degrees of the ends differ by at most two, the labels differ by one point of the short
orbit, and the line has these labels at all times before and after `t₀`, up to a bounded time. -/
theorem exists_forall_passes_page (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hμ : ∀ (y x : SymmetricProductSpace S g)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)),
      IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u →
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
          ∃ μ, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j))
            y x u μ ∧ (1 ≤ μ ∨ μ = 0 ∧ ∀ w, u w = x)) (hq : Function.Injective q)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hqd : ∀ (y : SymmetricProductSpace S g) j u, IsWhitneyDisk (torus fun j => range (a j))
      (torus fun j => range (b j)) y (q j) u → y ∈ range q) :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ K : Set S, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
      ∀ χ : ℕ → ℕ, StrictMono χ → ∀ Ref E e, HasDegrees (fun n => F (χ n)) d K (range q) Ref E e →
        ∀ c₀ D : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) → ∃ R : ℝ,
          ∀ᶠ n in atTop, ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
            (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ),
            ∀ᶠ r in atTop, ∀ v, (F (χ n)).IsMotion (A (χ n)) f κ v → ∀ z,
              IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z →
              (∀ a b, a ≤ b → ∫ t in a..b, MonopoleFloer.fieldNorm f 0
                (MonopoleFloer.timeDeriv 1 z t) ^ 2 ≤ D * r) → ∀ l m,
              (∀ᶠ t in atBot, z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q l) →
              (∀ᶠ t in atTop, z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q m) →
              l.degree ≤ m.degree + 2 → ∀ t₀, ∀ y ∈ (F 0).slab (11 / 4) (13 / 4),
              ε ≤ ‖(F 0).winding y‖ →
              ‖alphaPart ((F (χ n)).field y) (d y) ((√r)⁻¹ • (z t₀).2 y)‖ ^ 2 < 3 / 4 →
                l.label = (m.label.1, m.label.2 + 1) ∧ l.degree = m.degree + 2 ∧
                  ∀ t, (t < t₀ - R → z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q l) ∧
                    (t₀ + R < t → z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q m) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_mem_gradedSet hD hF hA hd hd1 hqT
  refine ⟨ε₁, hε₁, fun ε hε hfine K hK hK1 hK2 χ hχ Ref E e hE c₀ D hc₀ => ?_⟩
  obtain ⟨R, hR⟩ := h1 ε hε hfine K hK hK1 hK2 χ hχ Ref E e hE D
  obtain ⟨R', hR'⟩ :=
    exists_forall_exists_page hD hF hA hd hd1 hμ hqT hqd hfine hK hK1 hK2 hχ hE D
  obtain ⟨R'', hR''⟩ := exists_forall_eventually fun _ : Unit => hE.eventually_eq
  by_contra h
  -- the lines at which the claim fails for the number `j`, for thinner and thinner handles
  simp only [not_exists, not_eventually, not_forall, exists_prop] at h
  obtain ⟨θ₀, hθ₀, h⟩ := extraction_forall_of_frequently fun j : ℕ => h j
  obtain ⟨φ, P, z, hφ, hPd, hPR, hP, h2⟩ := exists_isPlugSequence_of_frequently (hF.comp hχ)
    (hA.comp hF hχ) hd hd1 D (fun n => max (max (R n) (R' n)) (R'' n))
    (p := fun n r z => ∃ j : ℕ, θ₀ j = n ∧ ∃ l m,
      (∀ᶠ t in atBot, z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q l) ∧
      (∀ᶠ t in atTop, z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q m) ∧ l.degree ≤ m.degree + 2 ∧
      ∃ t₀, ∃ y, y ∈ (F 0).slab (11 / 4) (13 / 4) ∧ ε ≤ ‖(F 0).winding y‖ ∧
        ‖alphaPart ((F (χ n)).field y) (d y) ((√r)⁻¹ • (z t₀).2 y)‖ ^ 2 < 3 / 4 ∧
        ¬ (l.label = (m.label.1, m.label.2 + 1) ∧ l.degree = m.degree + 2 ∧
          ∀ t, (t < t₀ - j → z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q l) ∧
            (t₀ + j < t → z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q m)))
    (hθ₀.tendsto_atTop.frequently (Frequently.of_forall fun j => by
      obtain ⟨f, hf, κ, h⟩ := h j
      refine ⟨f, hf, κ, h.mono fun r h => ?_⟩
      obtain ⟨v, hv, z, hz, hzD, h⟩ := h
      exact ⟨v, hv, z, hz, hzD, j, rfl, h⟩))
  choose hPs h2 hPz using h2
  choose j hj l m hl hm hlm t₀ y hy hy0 hyt hn using h2
  have hj' : StrictMono j := fun i i' h => hθ₀.lt_iff_lt.1 (by rw [hj, hj]; exact hφ h)
  -- the labels belong to infinitely many members of the sequence
  have := ((finite_generators hD.isCurveFamily_lower hD.isCurveFamily_upper hD.crosses).subset
    (range_subset_iff.2 hqT)).to_subtype
  have : Finite J := .of_injective_finite_range hq
  let Λ : Set (J × ℕ) := {x | (F 0).action (q x.1) + x.2 ≤ c₀}
  have hΛ : Λ.Finite := (finite_univ.prod (finite_lt_nat ⌈T⌉₊)).subset fun x hx =>
    ⟨trivial, Nat.lt_ceil.2 (hc₀ _ _ hx)⟩
  obtain ⟨⟨y₁, x₁⟩, ⟨hy₁, hx₁⟩, h3⟩ := ((hΛ.prod hΛ).frequently_exists (l := atTop)
    (p := fun w n => ((l n).label, (m n).label) = w)).1 (Frequently.of_forall fun n => by
      obtain ⟨t, ht⟩ := (hl n).exists
      obtain ⟨t', ht'⟩ := (hm n).exists
      have h4 (x : J × ℕ) := congrArg (· + (x.2 : ℝ)) (congrFun (hF.action_eq (χ (φ n))) (q x.1))
      exact ⟨_, ⟨(h4 _).symm.trans_le ht.1, (h4 _).symm.trans_le ht'.1⟩, rfl⟩)
  obtain ⟨ψ, hψ, h3⟩ := extraction_of_frequently_atTop (h3.and_eventually
    (((hχ.comp hφ).tendsto_atTop.eventually (hF.eventually_isThin hD.lt)).and
      (hφ.tendsto_atTop.eventually (hR'' ()))))
  have hPR₁ (n : ℕ) := max_le_iff.1 (hPR n).1
  have hPR₂ (n : ℕ) := max_le_iff.1 (hPR₁ n).1
  -- the ends
  have hnear {n : ℕ} {s : ℝ} {x : J × ℕ} {k : ℤ} (h : ∀ t, |t - s| ≤ 1 → z (ψ n) (-t) ∈
      (F (χ (φ (ψ n)))).gradedSet d ε (P.strength (ψ n)) c₀ (E (φ (ψ n)) (P.strength (ψ n))) q
        ⟨x, k⟩) : IsNearLabel (P.comp hψ) (F 0) ε (q x.1) x.2 n s ∧
        E (φ (ψ n)) (P.strength (ψ n)) (q x.1, x.2) (P.path (ψ n) s) = -k := by
    subst hPd
    exact ((h3 n).2.1.isNearLabel_of_mem_gradedSet hD ((hF.isFine_iff _).2 hfine) hqT hK hK1 hK2
      (fun q z w hz hw => ((h3 n).2.2 _ (hPR₁ _).2 q z w hz hw).2) (hP.field_eq _) (hPs _) (hPz _)
      h).imp_left fun h => isNearLabel_comp_iff.2 ((hF.isNearLabel_iff _).1 h)
  have hl₁ (n : ℕ) : l (ψ n) = ⟨y₁, (l (ψ n)).degree⟩ :=
    MonopoleFloer.GradedLabel.ext (congrArg Prod.fst (h3 n).1) rfl
  have hm₁ (n : ℕ) : m (ψ n) = ⟨x₁, (m (ψ n)).degree⟩ :=
    MonopoleFloer.GradedLabel.ext (congrArg Prod.snd (h3 n).1) rfl
  have hlate (n : ℕ) : ∀ᶠ s in atTop, IsNearLabel (P.comp hψ) (F 0) ε (q y₁.1) y₁.2 n s ∧
      E (φ (ψ n)) (P.strength (ψ n)) (q y₁.1, y₁.2) (P.path (ψ n) s) = -(l (ψ n)).degree := by
    obtain ⟨t', ht'⟩ := eventually_atBot.1 (hl (ψ n))
    filter_upwards [eventually_ge_atTop (-t' + 1)] with s hs
    exact hnear fun t ht => hl₁ n ▸ ht' (-t) (by linarith [(abs_le.1 ht).1])
  have hearly (n : ℕ) : ∀ᶠ s in atBot, IsNearLabel (P.comp hψ) (F 0) ε (q x₁.1) x₁.2 n s ∧
      E (φ (ψ n)) (P.strength (ψ n)) (q x₁.1, x₁.2) (P.path (ψ n) s) = -(m (ψ n)).degree := by
    obtain ⟨t', ht'⟩ := eventually_atTop.1 (hm (ψ n))
    filter_upwards [eventually_le_atBot (-t' - 1)] with s hs
    exact hnear fun t ht => hm₁ n ▸ ht' (-t) (by linarith [(abs_le.1 ht).2])
  obtain ⟨h4, h5, θ, ρ, hθ, h6⟩ := hR' (φ ∘ ψ) (P.comp hψ) x₁ y₁ (fun n => (l (ψ n)).degree)
    (fun n => (m (ψ n)).degree) (fun n => -t₀ (ψ n)) (hφ.comp hψ) hPd (fun n => (hPR₂ (ψ n)).2)
    (hP.comp hψ) (fun n => hlm _) (hc₀ _ _ hy₁) hearly hlate fun n =>
      ⟨y (ψ n), hy _, hy0 _, by
        change ‖LargeField.alphaPath (P.field (ψ n)).isFrame
          (fun x => (P.field (ψ n)).vector (P.direction x) x) (P.field (ψ n)).field (P.path (ψ n))
            (-t₀ (ψ n)) (y (ψ n))‖ ^ 2 < 3 / 4
        rw [LargeField.alphaPath, P.direction_eq, hP.field_eq, hPd, hPz, neg_neg]
        exact hyt _⟩
  -- the times at which the labels are wrong
  set ξ : ℕ → ℕ := fun i => ψ (θ i)
  have hξ : StrictMono ξ := hψ.comp hθ
  let Z (i : ℕ) (l) : Set (MonopoleFloer.Field M) :=
    (F (χ (φ (ξ i)))).gradedSet d ε (P.strength (ξ i)) c₀ (E (φ (ξ i)) (P.strength (ξ i))) q l
  have h7 : ∀ᶠ i in atTop, ∃ t,
      ¬ ((t < t₀ (ξ i) - j (ξ i) → z (ξ i) t ∈ Z i (l (ξ i))) ∧
        (t₀ (ξ i) + j (ξ i) < t → z (ξ i) t ∈ Z i (m (ξ i)))) := h6.mono fun i hi => by
    have h7 := hn (ξ i)
    rw [not_and, not_and] at h7
    refine not_forall.1 (h7 ?_ hi.1)
    rw [hl₁ (θ i), hm₁ (θ i)]
    exact Prod.ext (hq h4) h5
  obtain ⟨t, ht⟩ := h7.choice
  have hc {i : ℕ} {s : ℝ} {x k} (h : IsNearLabel (P.comp hψ) (F 0) ε x k (θ i) s) :
      IsNearLabel (P.comp hξ) (F 0) ε x k i s :=
    isNearLabel_comp_iff.2 ((isNearLabel_comp_iff (hφ := hψ)).1 h)
  have hjξ : Tendsto (fun i => (j (ξ i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hj'.comp hξ).tendsto_atTop
  have h7 := hR (φ ∘ ξ) (P.comp hξ) (hφ.comp hξ) hPd (fun n => (hPR₂ _).1) (hP.comp hξ) y₁
    (fun i => max (-t i) (-t₀ (ξ i) + j (ξ i))) (fun i => (l (ξ i)).degree) (hc₀ _ _ hy₁)
    (fun C => by
      filter_upwards [h6, hjξ.eventually_gt_atTop (C + ρ)] with i hi hC s hs
      refine hc ((hi.2 s).2 ?_)
      linarith [(abs_lt.1 hs).1, le_max_right (-t i) (-t₀ (ξ i) + j (ξ i))])
    (by
      filter_upwards [h6, hjξ.eventually_gt_atTop ρ] with i hi hC
      obtain ⟨s, hs, hs'⟩ := ((hlate (θ i)).and
        (eventually_ge_atTop (max (-t i) (-t₀ (ξ i) + j (ξ i))))).exists
      refine ⟨s, fun u hu => hc ((hi.2 u).2 ?_), hs.2⟩
      rw [uIcc_of_ge hs'] at hu
      linarith [hu.1, le_max_right (-t i) (-t₀ (ξ i) + j (ξ i))])
  have h8 := hR (φ ∘ ξ) (P.comp hξ) (hφ.comp hξ) hPd (fun n => (hPR₂ _).1) (hP.comp hξ) x₁
    (fun i => min (-t i) (-t₀ (ξ i) - j (ξ i))) (fun i => (m (ξ i)).degree) (hc₀ _ _ hx₁)
    (fun C => by
      filter_upwards [h6, hjξ.eventually_gt_atTop (C + ρ)] with i hi hC s hs
      refine hc ((hi.2 s).1 ?_)
      linarith [(abs_lt.1 hs).2, min_le_right (-t i) (-t₀ (ξ i) - j (ξ i))])
    (by
      filter_upwards [h6, hjξ.eventually_gt_atTop ρ] with i hi hC
      obtain ⟨s, hs, hs'⟩ := ((hearly (θ i)).and
        (eventually_le_atBot (min (-t i) (-t₀ (ξ i) - j (ξ i))))).exists
      refine ⟨s, fun u hu => hc ((hi.2 u).1 ?_), hs.2⟩
      rw [uIcc_of_le hs'] at hu
      linarith [hu.2, min_le_right (-t i) (-t₀ (ξ i) - j (ξ i))])
  obtain ⟨i, hi, h7, h8⟩ := (ht.and (h7.and h8)).exists
  have h9 (s : ℝ) (hs : s = -t i) : (P.comp hξ).path i s =
      (-(z (ξ i) (t i)).1, (√(P.strength (ξ i)))⁻¹ • (z (ξ i) (t i)).2) := by
    rw [hs]
    exact (hPz _ _).trans (by rw [neg_neg])
  refine hi ⟨fun h10 => ?_, fun h10 => ?_⟩
  · rw [hl₁ (θ i)]
    exact h7 c₀ _ hy₁ (h9 _ (max_eq_left (by linarith)))
  · rw [hm₁ (θ i)]
    exact h8 c₀ _ hx₁ (h9 _ (min_eq_left (by linarith)))

end SeibergWitten.HeegaardPlug
