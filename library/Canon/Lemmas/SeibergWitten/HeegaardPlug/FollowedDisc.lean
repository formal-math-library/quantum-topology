/-
Exact lines of a plug whose labels differ by at most one degree follow one holomorphic disc.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Flow
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSlices
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OffSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OfficialPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMeans

/-!
# Exact lines that follow one holomorphic disc

Let the field of a plug move in a small set. The solutions of the Seiberg-Witten equations for large
multiples of this field have labels at early and late times. If these differ by at most one degree,
then the solution follows one holomorphic disc, or it stays near one generator.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_follows`: the exact lines.
* `SeibergWitten.HeegaardPlug.exists_forall_exists_follows`: sequences of paths.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric Set
open SymmetricProductSpace Topology Uniformity
open FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField (IsSameOn)
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

section Means

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- **The curvature over the pages**, read in a frame that is opposite off the set `A`. -/
theorem PlugField.integral_pageField {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    {A : Set M} (hA : IsClosed A) {d : M → Fin 3 → ℝ} (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hfA : ∀ k, ∀ x ∉ A, f k x = -F.frame k x) {h : PageFunction c}
    (hh : ∀ x ∈ A, F.page.target.indicator (h.1 ∘ F.page.symm) x = 0) (z : MonopoleFloer.Field M) :
    ∫ y, F.pageField h y ⬝ᵥ starCurvature hf (fun x => ∑ k, d x k • f k x) z.1 y ∂frameVolume f =
      F.curvature (fun x => F.vector (d x) x) h.1 (oppositeField z) := by
  set f' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x := fun k x => -f k x
  have hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ :=
    FurtherProofs.PropertyP.isLocalFrameOn_neg_fun hf
  set u' : (x : M) → TangentSpace (𝓡 3) x := fun x => ∑ k, d x k • f' k x
  have hdd (x : M) : ∑ k, d x k ^ 2 = 1 := by simpa only [dotProduct, ← sq] using hd1 x
  have hop : AreOpposite f f' (fun x => ∑ k, d x k • f k x) u' 0 0 :=
    ⟨rfl, funext fun x => by simp [u', f'], fun _ => Prod.ext (neg_neg _).symm neg_zero.symm⟩
  have h1 : IsSameOn hf' F.isFrame u' (fun y => F.vector (d y) y) F.field F.field Aᶜ :=
    ⟨hA.isOpen_compl, fun y hy k => by simp [f', hfA k y hy], fun y _ =>
      (direction_sum_smul hf' (hdd y)).trans (direction_sum_smul F.isFrame (hdd y)).symm,
      fun _ _ => rfl⟩
  have hV : frameVolume f' = frameVolume f :=
    FurtherProofs.PropertyP.frameVolume_neg_frame hf
  have h2 (y : M) (hy : y ∉ Aᶜ) : F.pageField h y = 0 := by
    rw [PlugField.pageField, hh y (not_not.1 hy), zero_smul]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Aᶜ)
    fun y hy => by rw [h2 y hy, zero_dotProduct]).symm.trans (Eq.trans ?_
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Aᶜ)
        fun y hy => by rw [hh y (not_not.1 hy), zero_mul]))
  rw [← hV, h1.restrict_eq subset_rfl]
  refine setIntegral_congr_fun hA.isOpen_compl.measurableSet fun y hy => ?_
  change F.pageField h y ⬝ᵥ _ = _ * (_ ⬝ᵥ starCurvature F.isFrame _ (-z.1) y)
  rw [PlugField.pageField, smul_dotProduct, smul_eq_mul,
    ← funext fun k => h1.starCurvature_eq hy (-z.1) k, hop.starCurvature hf hf']

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- **The means** of a path are means of the curvature over the pages, if the set `A n` is small. -/
theorem IsShrinking.eventually_pageMeans_eq (hA : IsShrinking F A) (hF : IsThinning F)
    {d : M → Fin 3 → ℝ} (hd1 : ∀ x, d x ⬝ᵥ d x = 1) {N : Set (S × ℝ)} (hN : IsCompact N)
    (hNc : N ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2) :
    ∀ᶠ n in atTop, ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
      (∀ k, ∀ x ∉ A n, f k x = -(F n).frame k x) → ∀ i : Weight × PageFunction c,
        tsupport i.2.1 ⊆ N → ∀ z : ℝ → MonopoleFloer.Field M,
          (F n).pageMeans hf (fun x => ∑ k, d x k • f k x) z i = ∫ t, i.1.1 t *
            (F n).curvature (fun x => (F n).vector (d x) x) i.2.1 (oppositeField (z t)) := by
  have h1 : N ⊆ (F 0).page.source := fun p hp => (F 0).mk_mem_source
    (fun h0 => (hNc hp).1 ⟨0, by simp, h0.symm⟩) (hNc hp).2
  have h2 : ∀ᶠ p : ℕ × M in atTop ×ˢ 𝓝ˢ ((F 0).page '' N), p.2 ∉ A p.1 :=
    (hN.image_of_continuousOn ((F 0).page.continuousOn.mono h1)).mem_prod_nhdsSet_of_forall
      fun y hy => by
        obtain ⟨p, hp, rfl⟩ := hy
        exact hA.eventually_notMem _ (.inl (.inl ((F 0).page.map_source (h1 hp))))
  refine h2.curry.mono fun n hn f hf hfA i hi z => integral_congr_ae (.of_forall fun t => ?_)
  refine congrArg (i.1.1 t * ·) ((F n).integral_pageField (hA.isClosed n) hd1 hf hfA
    (fun x hx => indicator_apply_eq_zero.2 fun hxt => by_contra fun h3 => ?_) (z t))
  rw [hF.page_eq] at hxt h3
  exact hn.self_of_nhdsSet x ⟨_, hi (subset_tsupport _ h3), (F 0).page.right_inv hxt⟩ hx

/-- The means of the curvature of solutions that follow a function of the time. -/
theorem FollowsMeans.tendstoUniformly_pageMeans {φ : ℕ → ℕ} {P : PathSequence o}
    {C : (S × ℝ → ℝ) → ℝ} {s : ℕ → ℝ} {a : (S × ℝ → ℝ) → ℝ → ℝ}
    (h : FollowsMeans (fun n => F (φ n)) P C s a) (hF : IsThinning F) (hA : IsShrinking F A)
    (hφ : StrictMono φ) (hP : ∀ n, P.field n = (F (φ n)).toExactField)
    {f : ℕ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : ∀ n, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f n) univ)
    (hfA : ∀ n k, ∀ x ∉ A (φ n), f n k x = -(F (φ n)).frame k x)
    {z : ℕ → ℝ → MonopoleFloer.Field M} (hz : ∀ n t, (P.path n t).1 = -(z n (-t)).1) :
    TendstoUniformly (fun n τ => (F (φ n)).pageMeans (hf n)
        (fun x => ∑ k, P.direction x k • f n k x) fun t => z n (t + (-s n + τ)))
      (fun τ => means fun t (h : PageFunction c) => C h.1 - 4 * π * a h.1 (-(t + τ))) atTop := by
  have key (i : Weight × PageFunction c) : TendstoUniformly (fun n τ => (F (φ n)).pageMeans (hf n)
        (fun x => ∑ k, P.direction x k • f n k x) (fun t => z n (t + (-s n + τ))) i)
      (fun τ => means (fun t (h : PageFunction c) => C h.1 - 4 * π * a h.1 (-(t + τ))) i)
        atTop := by
    obtain ⟨ρ, g⟩ := i
    have h1 := (h g.1 g.2.1 g.2.2.1 g.2.2.2 (fun t => ρ.1 (-t)) (ρ.2.1.comp contDiff_neg)
      (ρ.2.2.comp_homeomorph (Homeomorph.neg ℝ))).comp fun τ : ℝ => -τ
    intro u hu
    filter_upwards [h1 u hu, hφ.tendsto_atTop.eventually (hA.eventually_pageMeans_eq hF
      P.direction_self g.2.2.1.isCompact g.2.2.2)] with n h2 hn τ
    refine mem_of_eq_of_mem (Prod.ext ?_ ?_) (h2 τ)
    · refine (integral_neg_eq_self (fun t => ρ.1 t * (C g.1 - 4 * π * a g.1 (-(t + τ))))
        volume).symm.trans (integral_congr_ae (.of_forall fun t => ?_))
      simp only [neg_add, neg_neg]
    · refine (hn (f n) (hf n) (hfA n) (ρ, g) subset_rfl _).trans ((integral_neg_eq_self
        (fun t => ρ.1 t * (F (φ n)).curvature (fun x => (F (φ n)).vector (P.direction x) x) g.1
          (oppositeField (z n (t + (-s n + τ))))) volume).symm.trans
            (integral_congr_ae (.of_forall fun t => ?_)))
      have h4 : (P.path n (t + (-τ + s n))).1 = (oppositeField (z n (-t + (-s n + τ)))).1 := by
        rw [hz]
        exact congrArg (fun t => -(z n t).1) (by ring)
      simp only [PlugField.curvature, h4, hP]
  rw [tendstoUniformly_iff_tendsto, Pi.uniformity, tendsto_iInf]
  exact fun i => tendsto_comap_iff.2 (tendstoUniformly_iff_tendsto.1 (key i))

end Means

section Slices

variable [RiemannSurface S] [T2Space M] [CompactSpace M] {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {ε r c₀ s : ℝ} {J : Type*} {q : J → SymmetricProductSpace S g}
  {E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ} {P : PathSequence o} {n : ℕ}
  {z : ℝ → MonopoleFloer.Field M} {l : GradedLabel fun p : J × ℕ => F.action (q p.1) + p.2}

/-- **Slices with a label**: the path `z`, read backwards, is near its generator, and has the same
degree. -/
theorem PlugField.IsThin.isNearLabel_of_mem_gradedSet (hF : F.IsThin) (hD : IsPlugDiagram a b c T)
    (hε : F.IsFine ε)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {K : Set S}
    (hK : IsClosed K) [CompactSpace S] (hK1 : Disjoint K (c.symm '' closedBall 0 1))
    (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
    (hE : ∀ q z w, F.IsClear P.direction K z → F.IsClear P.direction K w →
      F.phaseClass P.direction K z w = 1 → E q z = E q w)
    (hPF : P.field n = F.toExactField) (hP : IsSmoothFamily (P.path n))
    (hz : ∀ t, P.path n t = (-(z (-t)).1, (√r)⁻¹ • (z (-t)).2))
    (h : ∀ t, |t - s| ≤ 1 → z (-t) ∈ F.gradedSet P.direction ε r c₀ E q l) :
    IsNearLabel P F ε (q l.label.1) l.label.2 n s ∧
      E (q l.label.1, l.label.2) (P.path n s) = -l.degree := by
  refine ⟨hF.isNearLabel_of_hasLabel hD hε (hqT _) hPF hP fun t ht => ?_, ?_⟩
  · obtain ⟨-, ⟨x, h2, h3, h4⟩, -⟩ := h t ht
    exact ⟨x, h2, h3, fun y => by rw [hz]; exact (h4 y).le.trans (by norm_num)⟩
  · obtain ⟨-, ⟨x, h2, h3, h4⟩, h5⟩ := h s (by simp)
    have h6 : IsSmoothField (P.path n s) := isSmoothField_slice hP s
    rw [hz] at h6 ⊢
    have h8 : IsSmoothField ((z (-s)).1, (√r)⁻¹ • (z (-s)).2) := ⟨by simpa using h6.1.neg, h6.2⟩
    have h9 (y : M) : ‖(√r)⁻¹ • (z (-s)).2 y - x.2 y‖ ≤ 1 / 16 := (h4 y).le.trans (by norm_num)
    have hd := P.contMDiff_direction
    have hd1 := P.direction_self
    exact (hE _ _ _ (h3.isClear hd hd1 hε hK1 hK2 (hqT _) h6 h9)
      (h3.isClear hd hd1 hε hK1 hK2 (hqT _) h8 h9) (h3.phaseClass_eq_one hd hd1 hε hK1 hK2 (hqT _)
        hF hK.isCompact h6 h9 h8 h9)).trans h5

end Slices

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [RiemannSurface S]
  [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {d : M → Fin 3 → ℝ} {J : Type*}
  {q : J → SymmetricProductSpace S g}

/-- **Sequences of paths** whose ends differ by at most one degree follow one holomorphic disc, or
they stay near one generator. -/
theorem exists_forall_exists_follows (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hμ : ∀ (y x : SymmetricProductSpace S g)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)),
      IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u →
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
          ∃ μ, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j))
            y x u μ ∧ (1 ≤ μ ∨ μ = 0 ∧ ∀ w, u w = x))
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hqd : ∀ (y : SymmetricProductSpace S g) j u, IsWhitneyDisk (torus fun j => range (a j))
      (torus fun j => range (b j)) y (q j) u → y ∈ range q)
    {C : (S × ℝ → ℝ) → ℝ} (hC : HasVacuumMeans F d C) :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε →
      ∀ K : Set S, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
      ∀ χ : ℕ → ℕ, StrictMono χ → ∀ Ref E e, HasDegrees (fun n => F (χ n)) d K (range q) Ref E e →
        ∀ D, ∃ R : ℕ → ℝ, ∀ (φ : ℕ → ℕ) (P : PathSequence o) (x y : J × ℕ) (l m : ℕ → ℤ),
          StrictMono φ → P.direction = d → (∀ n, R (φ n) ≤ P.strength n) →
          IsPlugSequence (fun n => F (χ (φ n))) (fun n => A (χ (φ n))) D P →
          (∀ n, l n ≤ m n + 1) → y.2 < T →
          (∀ n, ∀ᶠ s in atBot, IsNearLabel P (F 0) ε (q x.1) x.2 n s ∧
            E (φ n) (P.strength n) (q x.1, x.2) (P.path n s) = -m n) →
          (∀ n, ∀ᶠ s in atTop, IsNearLabel P (F 0) ε (q y.1) y.2 n s ∧
            E (φ n) (P.strength n) (q y.1, y.2) (P.path n s) = -l n) →
          ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
            (q x.1 = q y.1 ∧ x.2 = y.2 ∧ (∀ n, l (ψ n) = m (ψ n)) ∧
              (∀ᶠ n in atTop, ∀ t, IsNearLabel (P.comp hψ) (F 0) ε (q x.1) x.2 n t) ∧
              FollowsMeans (fun n => F (χ (φ (ψ n)))) (P.comp hψ) C 0
                (discMean (.const _ (q y.1)))) ∨
            (∀ n, l (ψ n) = m (ψ n) + 1) ∧
              ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (s : ℕ → ℝ)
                (N : ℂ → S → ℕ∞) (hu : IsWhitneyDisk (torus fun j => range (a j))
                  (torus fun j => range (b j)) (q x.1) (q y.1) u),
                IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u ∧
                HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j))
                  (fun j => range (b j)) (q x.1) (q y.1) u 1 ∧
                HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
                  (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((y.2 : ℤ) - x.2) ∧
                IsLevelChain (P.comp hψ) (F 0) ε (fun n (_ : Fin 1) => s n)
                  ![(q x.1, x.2), (q y.1, y.2)] (fun _ => N) (fun _ => u) ∧
                FollowsMeans (fun n => F (χ (φ (ψ n)))) (P.comp hψ) C s (discMean u) := by
  obtain ⟨ε₁, hε₁, hC⟩ := exists_forall_followsMeans hD hF hA.isClosed
    (fun n => (hA.handles_subset n).trans interior_subset) hA.eventually_time hd hd1 hμ hC
  refine ⟨ε₁, hε₁, fun ε hε hfine K hK hK1 hK2 χ hχ Ref E e hE D => ?_⟩
  obtain ⟨R, hR⟩ := hC D
  obtain ⟨R', hR'⟩ := exists_forall_sum_le hD (hF.comp hχ) ((hF.isFine_iff _).2 hfine) hd hd1 hK
    hK1 hK2 hE.eventually_eq (range_subset_iff.2 hqT) hE.eventually_two_le
      fun y hy x hx => hE.mem_closure y x hy hx
  refine ⟨fun n => max (R (χ n)) (R' n), fun φ P x y l m hφ hPd hPR hP hlm hy h₀ h₁ => ?_⟩
  obtain ⟨ψ, hψ, h1⟩ := hR ε hε hfine (χ ∘ φ) P (fun j => l j - m j) (q x.1, x.2) (q y.1, y.2)
    (hχ.comp hφ) hPd (fun j => (le_max_left _ _).trans (hPR j)) hP (fun j => by linarith [hlm j])
    (fun ψ hψ k s q' N u hc μ n h1 h2 h3 h4 => by
      have h5 (j : Fin (k + 1)) : (q' j).1 ∈ range q := by
        induction j using Fin.reverseInduction with
        | last => exact ⟨y.1, (congrArg Prod.fst h2).symm⟩
        | cast i hi =>
          obtain ⟨j, hj⟩ := hi
          exact hqd _ j (u i) (hj ▸ (hc.isLevel i).isWhitneyDisk)
      refine hR' (φ ∘ ψ) (P.comp hψ) _ D (hφ.comp hψ) hPd
        (fun i => (le_max_right _ _).trans (hPR _)) (hP.comp hψ) k s q' N u
        ((hF.isLevelChain_iff _).2 hc) h5 (h2 ▸ hy)
        (fun i => l (ψ i) - m (ψ i)) (fun i => ?_) μ n h3 h4
      filter_upwards [h₀ (ψ i)] with t ht
      filter_upwards [h₁ (ψ i)] with t' ht'
      have h6 : E (φ (ψ i)) (P.strength (ψ i)) (q' 0) (P.path (ψ i) t) = -m (ψ i) := h1 ▸ ht.2
      have h7 : E (φ (ψ i)) (P.strength (ψ i)) (q' (Fin.last k)) (P.path (ψ i) t') = -l (ψ i) :=
        h2 ▸ ht'.2
      change _ = E (φ (ψ i)) (P.strength (ψ i)) (q' 0) (P.path (ψ i) t) -
        E (φ (ψ i)) (P.strength (ψ i)) (q' (Fin.last k)) (P.path (ψ i) t')
      rw [h6, h7]
      ring) (hqT _) (hqT _) hy
    (fun n => (h₀ n).mono fun _ h => h.1) fun n => (h₁ n).mono fun _ h => h.1
  refine ⟨ψ, hψ, ?_⟩
  obtain ⟨h2, h3, h4, h5⟩ | ⟨h2, u, s, N, h3⟩ := h1
  · obtain ⟨h6, h7⟩ := Prod.mk.inj h2
    exact .inl ⟨h6, h7, fun n => by linarith [h3 n], h4,
      h6 ▸ funext₂ (discMean_const (q x.1)) ▸ h5⟩
  · exact .inr ⟨fun n => by linarith [h2 n], u, s, N, h3⟩

/-- Statements about large `n` and large numbers `r` follow from statements about sequences. -/
private theorem eventually_of_sequences {ι X : Type*} {A B : ℕ → ι → ℝ → X → Prop}
    (h : ∀ (φ : ℕ → ℕ) (i : ℕ → ι) (r : ℕ → ℝ) (x : ℕ → X), StrictMono φ →
      Tendsto r atTop atTop → (∀ j, A (φ j) (i j) (r j) (x j)) → ∃ j, B (φ j) (i j) (r j) (x j)) :
    ∀ᶠ n in atTop, ∀ i, ∀ᶠ r in atTop, ∀ x, A n i r x → B n i r x := by
  by_contra h1
  have h2 : ∃ᶠ n : ℕ in atTop, ∃ i r x, (n : ℝ) ≤ r ∧ A n i r x ∧ ¬B n i r x := by
    refine (not_eventually.1 h1).mono fun n hn => ?_
    obtain ⟨i, hi⟩ := not_forall.1 hn
    obtain ⟨r, hr, hrn⟩ :=
      ((not_eventually.1 hi).and_eventually (eventually_ge_atTop (n : ℝ))).exists
    obtain ⟨x, hx⟩ := not_forall.1 hr
    exact ⟨i, r, x, hrn, Classical.not_imp.1 hx⟩
  obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop h2
  choose i r x hr hA hB using h3
  obtain ⟨j, hj⟩ := h φ i r x hφ (tendsto_atTop_mono (fun j =>
    (Nat.cast_le.2 hφ.le_apply).trans (hr j)) tendsto_natCast_atTop_atTop) hA
  exact hB j hj

/-- **Exact lines follow one holomorphic disc**, if their labels differ by at most one degree, or
they stay near one generator. -/
theorem exists_forall_follows (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hμ : ∀ (y x : SymmetricProductSpace S g)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)),
      IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u →
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
          ∃ μ, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j))
            y x u μ ∧ (1 ≤ μ ∨ μ = 0 ∧ ∀ w, u w = x))
    (hq : Function.Injective q)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hqd : ∀ (y : SymmetricProductSpace S g) j u, IsWhitneyDisk (torus fun j => range (a j))
      (torus fun j => range (b j)) y (q j) u → y ∈ range q)
    {C : (S × ℝ → ℝ) → ℝ} (hC : HasVacuumMeans F d C) : ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε →
    ∀ K : Set S, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
    ∀ χ : ℕ → ℕ, StrictMono χ → ∀ Ref E e, HasDegrees (fun n => F (χ n)) d K (range q) Ref E e →
      ∀ c₀ D : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
      ∀ V ∈ 𝓤 (Weight × PageFunction c → ℝ), ∀ᶠ n in atTop,
        ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
          (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ), ∀ᶠ r in atTop,
          ∀ v, (F (χ n)).IsMotion (A (χ n)) f κ v → ∀ z,
            IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z →
            (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D * r) → ∀ l m,
              (∀ᶠ t in atBot, z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q l) →
              (∀ᶠ t in atTop, z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q m) →
              l.degree ≤ m.degree + 1 →
              ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (σ : ℝ),
                (l = m ∧ (∀ w, u w = q l.label.1) ∨ l.degree = m.degree + 1 ∧
                  ∃ hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j))
                    (q m.label.1) (q l.label.1) u,
                    IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u ∧
                    HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j))
                      (fun j => range (b j)) (q m.label.1) (q l.label.1) u 1 ∧
                    HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
                      (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩)
                        ((l.label.2 : ℤ) - m.label.2)) ∧
                ∀ τ, (discMeans (fun h => C h.1) u τ, (F (χ n)).pageMeans hf
                  (fun x => ∑ k, d x k • f k x) fun t => z (t + (σ + τ))) ∈ V := by
  obtain ⟨ε₁, hε₁, hC⟩ := exists_forall_exists_follows hD hF hA hd hd1 hμ hqT hqd hC
  refine ⟨ε₁, hε₁, fun ε hε hfine K hK hK1 hK2 χ hχ Ref E e hE c₀ D hc₀ V hV => ?_⟩
  obtain ⟨R, hR⟩ := hC ε hε hfine K hK hK1 hK2 χ hχ Ref E e hE D
  -- the labels
  have := ((finite_generators hD.isCurveFamily_lower hD.isCurveFamily_upper hD.crosses).subset
    (range_subset_iff.2 hqT)).to_subtype
  have : Finite J := .of_injective_finite_range hq
  let Λ : Set (J × ℕ) := {x | (F 0).action (q x.1) + x.2 ≤ c₀}
  have hΛ : Λ.Finite := (finite_univ.prod (finite_lt_nat ⌈T⌉₊)).subset fun x hx =>
    ⟨trivial, Nat.lt_ceil.2 (hc₀ _ _ hx)⟩
  have key (x) (hx : x ∈ Λ) (y) (hy : y ∈ Λ) :
      ∀ᶠ n in atTop, ∀ f : {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x //
        IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}, ∀ᶠ r in atTop,
          ∀ p : (ℝ → MonopoleFloer.Field M) × ℤ × ℤ,
            ((F (χ n)).IsThin ∧ R n ≤ r ∧
              (∀ q z w, (F (χ n)).IsClear d K z → (F (χ n)).IsClear d K w →
                (F (χ n)).phaseClass d K z w = 1 → E n r q z = E n r q w) ∧
              (∀ k, ∀ x ∉ A (χ n), f.1 k x = -(F (χ n)).frame k x) ∧
              (F (χ n)).IsPathOff (A (χ n)) d D r
                (fun t => (-(p.1 (-t)).1, (√r)⁻¹ • (p.1 (-t)).2)) ∧
              (∀ᶠ t in atBot, p.1 t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q ⟨y, p.2.1⟩) ∧
              (∀ᶠ t in atTop, p.1 t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q ⟨x, p.2.2⟩) ∧
              p.2.1 ≤ p.2.2 + 1) →
            ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (σ : ℝ),
              (y = x ∧ p.2.1 = p.2.2 ∧ (∀ w, u w = q y.1) ∨ p.2.1 = p.2.2 + 1 ∧
                ∃ hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j))
                  (q x.1) (q y.1) u,
                  IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u ∧
                  HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j))
                    (fun j => range (b j)) (q x.1) (q y.1) u 1 ∧
                  HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
                    (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩)
                      ((y.2 : ℤ) - x.2)) ∧
              ∀ τ, (discMeans (fun h => C h.1) u τ, (F (χ n)).pageMeans f.2
                (fun x => ∑ k, d x k • f.1 k x) fun t => p.1 (t + (σ + τ))) ∈ V := by
    refine eventually_of_sequences fun φ f r p hφ hr h => ?_
    obtain ⟨P, rfl, hPr, hPp, hP⟩ := exists_isPlugSequence hF hA (hχ.comp hφ) hd hd1 hr
      (fun j => (h j).2.2.2.2.1.1) (fun j => (h j).2.2.2.2.1.2.1) fun j => (h j).2.2.2.2.1.2.2
    subst hPr
    have hz (j : ℕ) (t : ℝ) : P.path j t =
        (-((p j).1 (-t)).1, (√(P.strength j))⁻¹ • ((p j).1 (-t)).2) := by rw [hPp]
    have hPs (j : ℕ) : IsSmoothFamily (P.path j) := hPp ▸ (h j).2.2.2.2.1.1
    have hlab {j : ℕ} {s : ℝ} {x : J × ℕ} {k : ℤ} (h1 : ∀ t, |t - s| ≤ 1 → (p j).1 (-t) ∈
        (F (χ (φ j))).gradedSet P.direction ε (P.strength j) c₀ (E (φ j) (P.strength j)) q
          ⟨x, k⟩) :=
      ((h j).1.isNearLabel_of_mem_gradedSet hD ((hF.isFine_iff _).2 hfine) hqT hK hK1 hK2
        (h j).2.2.1 (hP.field_eq j) (hPs j) (hz j) h1).imp_left (hF.isNearLabel_iff _).1
    obtain ⟨ψ, hψ, h1⟩ := hR φ P x y (fun j => (p j).2.1) (fun j => (p j).2.2) hφ rfl
      (fun j => (h j).2.1) hP (fun j => (h j).2.2.2.2.2.2.2) (hc₀ _ _ hy) (fun j => by
        obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (h j).2.2.2.2.2.2.1
        filter_upwards [eventually_le_atBot (-t₀ - 1)] with s hs
        exact hlab fun t ht => ht₀ (-t) (by linarith [(abs_le.1 ht).2])) fun j => by
        obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 (h j).2.2.2.2.2.1
        filter_upwards [eventually_ge_atTop (-t₀ + 1)] with s hs
        exact hlab fun t ht => ht₀ (-t) (by linarith [(abs_le.1 ht).1])
    have hfol {s : ℕ → ℝ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
        (h2 : FollowsMeans (fun n => F (χ (φ (ψ n)))) (P.comp hψ) C s (discMean u)) :=
      h2.tendstoUniformly_pageMeans hF hA (hχ.comp (hφ.comp hψ)) (fun n => hP.field_eq _)
        (fun n => (f (ψ n)).2) (fun n => (h (ψ n)).2.2.2.1) (z := fun n => (p (ψ n)).1)
        (fun n t => congrArg Prod.fst (hz (ψ n) t)) V hV
    obtain ⟨h2, h3, h4, -, h5⟩ | ⟨h2, u, s, N, hu, h3, h4, h5, -, h6⟩ := h1
    · obtain ⟨n, hn⟩ := (hfol h5).exists
      exact ⟨ψ n, .const _ (q y.1), _, .inl ⟨(Prod.ext (hq h2) h3).symm, h4 n, fun _ => rfl⟩, hn⟩
    · obtain ⟨n, hn⟩ := (hfol h6).exists
      exact ⟨ψ n, u, _, .inr ⟨h2 n, hu, h3, h4, h5⟩, hn⟩
  filter_upwards [(eventually_all_finite hΛ).2 fun x hx => (eventually_all_finite hΛ).2 (key x hx),
    hχ.tendsto_atTop.eventually (hF.eventually_isThin hD.lt), hE.eventually_eq]
    with n h1 h2 h3 f hf κ
  filter_upwards [(eventually_all_finite hΛ).2 fun x hx => (eventually_all_finite hΛ).2 fun y hy =>
    h1 x hx y hy ⟨f, hf⟩, h3, eventually_ge_atTop (R n), (F (χ n)).eventually_isPathAt
      (hA.isClosed _) ((hA.handles_subset _).trans interior_subset) hd hd1 hf κ D]
    with r h1 h3 hr h4 v hv z hz hzD l m hl hm hlm
  have hl' : l.label ∈ Λ := by
    obtain ⟨t, ht⟩ := hl.exists
    exact (congrArg (· + _) (congrFun (hF.action_eq (χ n)) _)).symm.trans_le ht.1
  have hm' : m.label ∈ Λ := by
    obtain ⟨t, ht⟩ := hm.exists
    exact (congrArg (· + _) (congrFun (hF.action_eq (χ n)) _)).symm.trans_le ht.1
  obtain ⟨u, σ, h5, h6⟩ := h1 _ hm' _ hl' (z, l.degree, m.degree) ⟨h2, hr,
    fun q z w hz hw => (h3 q z w hz hw).2, hv.frame_eq, h4 v hv z hz hzD, hl, hm, hlm⟩
  exact ⟨u, σ, h5.imp_left fun h => ⟨GradedLabel.ext h.1 h.2.1, h.2.2⟩, h6⟩

end SeibergWitten.HeegaardPlug
