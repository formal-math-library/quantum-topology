/-
Degrees near the generators of a plug that fall with the actions.
-/
import Canon.Lemmas.MonopoleFloer.Lines.BoundedDegrees
import Canon.Lemmas.MonopoleFloer.Lines.OnePerturbation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EnergyNearGenerator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FallingDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Labelling
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LoweredActions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentValues

/-!
# Degrees that fall with the actions

Along the trajectories for large perturbations of a plug the actions of the labels fall, and the
degrees of the pairs change by a bounded amount. So the degrees fall with the actions if we add a
large multiple of a rank of the labels to them.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_exists_keepsLabels`
* `SeibergWitten.HeegaardPlug.PlugField.HasLabelDegrees.add`: other degrees, without references.
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Smaller actions have a larger rank. -/
private theorem exists_rank {J : Type*} [Finite J] (A : J → ℝ) (c₀ : ℝ) : ∃ f : ℝ → ℤ,
    ∀ i j, ∀ k l : ℕ, A j + l ≤ c₀ → A i + k < A j + l → f (A j + l) < f (A i + k) := by
  let V : Set ℝ := {v | v ≤ c₀ ∧ ∃ (j : J) (k : ℕ), v = A j + k}
  have hV : V.Finite := by
    refine (finite_iUnion fun j => (finite_le_nat ⌊c₀ - A j⌋₊).image fun k : ℕ => A j + k).subset ?_
    rintro _ ⟨h, j, k, rfl⟩
    exact mem_iUnion.2 ⟨j, k, Nat.le_floor (by linarith), rfl⟩
  refine ⟨fun v => -((V ∩ Iio v).ncard : ℤ), fun i j k l hl h =>
    neg_lt_neg (Int.ofNat_lt.2 (ncard_lt_ncard ?_ (hV.inter_of_left _)))⟩
  exact ⟨fun v hv => ⟨hv.1, hv.2.trans h⟩, fun H =>
    self_notMem_Iio (H ⟨⟨h.le.trans hl, i, k, rfl⟩, h⟩).2⟩

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

omit [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] in
/-- Without references, we can add any number for each label to the degrees. -/
theorem PlugField.HasLabelDegrees.add {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    {Q : DataPath M} {J : Type*} [IsEmpty J] {y : J → SymmetricProductSpace S g}
    {v : J → M → Fin 3 → ℝ} {ε r : ℝ} {K : Set S}
    {E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
    (h : F.HasLabelDegrees Q y v ε r K E) (f : SymmetricProductSpace S g × ℕ → ℤ) :
    F.HasLabelDegrees Q y v ε r K fun q z => E q z + f q := by
  obtain ⟨k, e, h0, h1, h2, h3⟩ := h
  exact ⟨k, e, h0, h1, h2, fun q z w hz hw => ⟨fun δ hδ => isEmptyElim hδ.2.choose, fun γ hγ h =>
    (congrArg (· + f q) ((h3 q z w hz hw).2 γ hγ h)).trans (add_right_comm _ _ _)⟩⟩

/-- **Degrees that fall with the actions** keep the labels: large multiples of a rank of the labels,
added to any degrees near the generators. -/
theorem exists_forall_exists_keepsLabels (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hact : ∀ (y x : SymmetricProductSpace S g) u
      (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u) (n : ℕ),
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) n →
            (∀ w, u w = x) ∨ (F 0).action y < (F 0).action x + n)
    {J : Type*} [Finite J] {q : J → SymmetricProductSpace S g} (hq : Function.Injective q)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hqd : ∀ (y : SymmetricProductSpace S g) j u, IsWhitneyDisk (torus fun j => range (a j))
      (torus fun j => range (b j)) y (q j) u → y ∈ range q) {c₀ : ℝ}
    (hc₀ : ∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) :
    ∃ rank : SymmetricProductSpace S g × ℕ → ℤ, ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε →
      ∀ K : Set S, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
        ∀ D : ℝ, ∀ᶠ n in atTop, ∀ G : ℝ → ExactField o, IsMildSegment G → ∀ μ : ℝ,
          (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G t) L μ) → ∀ Q : DataPath M,
          IsFieldPath Q (G 0) → Q.direction = d →
          ∀ {J₀ : Type*} (x₀ : J₀ → SymmetricProductSpace S g) (v₀ : J₀ → M → Fin 3 → ℝ),
          ∀ᶠ r in atTop, ∀ E,
            (F n).HasLabelDegrees Q x₀ v₀ ε r K E → ∃ m₀ : ℤ, ∀ m ≥ m₀, ∀ t ∈ Icc (0 : ℝ) 1,
              ∀ (B : ℕ → ℝ) (N : ℕ), KeepsLabels (Q.opposite.datum r).isLocalFrameOn
                (Q.opposite.datum r).field
                  ((F n).gradedSet d ε r c₀ (fun q z => E q z + m * rank q) q)
                    (fun (_ : Unit) _ => (r • (G t).field, 0)) B N 0 (D * r) := by
  borelize M
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_exists_lt hD hF hA hd hd1 hact hqT hqd
  obtain ⟨ε₂, hε₂, h2⟩ := exists_forall_exists_mem_gradedSet hD hF hA hd hd1 hqT
  obtain ⟨f, hrank⟩ := exists_rank (fun j => (F 0).action (q j)) c₀
  refine ⟨fun q => f ((F 0).action q.1 + q.2), min ε₁ ε₂, lt_min hε₁ hε₂,
    fun ε hε hε' K hK hK1 hK2 D => ?_⟩
  obtain ⟨hε1, hε2⟩ := lt_min_iff.1 hε
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  filter_upwards [h1 ε hε1 hε' K hK hK1 hK2 c₀ D hc₀, h2 ε hε2 hε' K hK hK1 hK2 c₀ hc₀,
    hF.eventually_isThin hD.lt] with n h1 h2 h3 G hG μ hv Q hQ hQd J₀ x₀ v₀
  have hfine := (hF.isFine_iff n).2 hε'
  obtain ⟨κ, hκ⟩ := hG.exists_forall_isMotion hv
  have hf := FurtherProofs.PropertyP.isLocalFrameOn_neg_fun (G 0).isFrame
  filter_upwards [h1 _ hf κ, h2 _ hf κ, eventually_gt_atTop 0] with r h1 h2 hr E hE
  subst hQd
  have hfr : (fun k x => -(G 0).frame k x) = (Q.opposite.datum r).frame := by
    funext k (x : M)
    change _ = -Q.frame r k x
    rw [hQ.frame_eq r]
  have hu : (fun x => ∑ k, Q.direction x k • -(G 0).frame k x) = (Q.opposite.datum r).field := by
    funext (x : M)
    change _ = ∑ k, Q.direction x k • -Q.frame r k x
    simp only [hQ.frame_eq r]
  rw [hu] at h1 h2
  revert hκ hf
  rw [hfr]
  intro hκ hf h1 h2
  have hE1 (q z w) (hz : (F n).IsClear Q.direction K z) (hw : (F n).IsClear Q.direction K w)
      (h : (F n).phaseClass Q.direction K z w = 1) : E q z = E q w := by
    obtain ⟨_, -, hE⟩ := hE.exists_forall_eq
    exact (hE q z w hz hw).2 h
  obtain ⟨k, e, -, hk, -, hE⟩ := hE
  replace hE (q z w) (hz : (F n).IsClear Q.direction K z) (hw : (F n).IsClear Q.direction K w) :=
    (hE q z w hz hw).2
  -- pairs with labels are clear
  have hcl {j l} {x : MonopoleFloer.Field M} (hx : IsSmoothField x)
      (h : x ∈ (F n).labelSet Q.direction ε r (q j) l) :
      (F n).IsClear Q.direction K (x.1, (√r)⁻¹ • x.2) := by
    obtain ⟨x', hx', h4, h5⟩ := h
    exact h4.isClear hd hd1 hfine hK1 hK2 (hqT j) ⟨hx.1, (contMDiff_const (c := (√r)⁻¹)
      (I' := 𝓘(ℝ, ℝ))).smul hx.2⟩ fun p => (h5 p).le.trans (by norm_num)
  have hG' (t : ℝ) : ((fun _ => (r • (G 0).field + t • r • ((G 1).field - (G 0).field), 0)) :
      MonopoleFloer.Field (Q.opposite.datum r).Slice → MonopoleFloer.Field M) =
        fun _ => (r • (G t).field, 0) := by
    refine funext fun _ => Prod.ext (funext fun (y : M) => ?_) rfl
    change r • (G 0).field y + t • r • ((G 1).field y - (G 0).field y) = r • (G t).field y
    rw [ExactField.field_eq_of_segment hG.frame_eq hG.form_eq t y]
    module
  obtain ⟨B, hB⟩ := SliceDatum.exists_forall_abs_degree_sub_le (D := Q.opposite.datum r)
    (lab := (F n).gradedSet Q.direction ε r c₀ E q) (w := r • (G 0).field)
    (w' := r • ((G 1).field - (G 0).field))
    (h3.isLabelling hd1 hd hK1 hK2 hE (Q.opposite.datum r).isLocalFrameOn hqT hD hfine hK hr c₀ hq)
    (fun {γ} hγ {m x} hx hx' {i l} hi hl => by
      have h4 : i - k γ = l := (hk γ hγ x i hx' hi).eq hl
      have h5 := h3.gaugeField_mem_gradedSet hd1 hd hK1 hK2 hE (Q.opposite.datum r).isLocalFrameOn
        hqT hfine hγ hx' hx
      rwa [show m.degree - k γ = m.degree + l - i by omega] at h5)
    (fun t => Eq.mpr (congrArg (IsTame (Q.opposite.datum r).isLocalFrameOn
      (Q.opposite.datum r).field) (hG' t)) <| ExactField.isTame_opposite
        (Q.opposite.isLocalFrameOn r) (hG.frame_opposite hQ r t) _ r)
    (fun t ht x hx hlim => h2 _ (hκ t ht) E hE1 x (Eq.mp (congrArg (fun p =>
      IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field p x) (hG' t)) hx)
        hlim) (D * r)
  refine ⟨|B| + 1, fun m hm t ht => KeepsLabels.of_forall_exists_le (fun x hx hlim => ?_)
    fun z hz hzD l hl => ?_⟩
  · exact h2 _ (hκ t ht) _ (fun q z w hz hw h => by rw [hE1 q z w hz hw h]) x hx hlim
  · obtain ⟨s, hs⟩ := hl.exists
    obtain ⟨i, l', h4, h5⟩ := h1 (fun _ => (G t).field) (hκ t ht) z hz hzD l.label.1 l.label.2
      (hF.action_eq n ▸ hs.1) (hl.mono fun t ht => ht.2.1)
    obtain h5 | ⟨h5, rfl, h6⟩ := h5
    · obtain ⟨s', hs'⟩ := eventually_atTop.1 h4
      have hz' := isSmoothField_slice hz.1
      set w : ℝ → MonopoleFloer.Field M := fun u => ((z u).1, (√r)⁻¹ • (z u).2)
      have h6 (u : ℝ) (hu : s' ≤ u) : E (q i, l') (w u) = E (q i, l') (w s') := by
        refine hE1 _ _ _ (hcl (hz' u) (hs' u hu)) (hcl (hz' s') (hs' s' le_rfl)) ?_
        refine PlugField.phaseClass_eq_one h3 hK0 hd1 hd.continuous hK.isCompact (v := w)
          (continuous_const.smul hz.1.2.continuous) fun t' ht' => hcl (hz' t') (hs' t' ?_)
        rw [uIcc_of_le hu] at ht'
        exact ht'.1
      have hc : (F n).action (q i) + l' ≤ c₀ := by
        rw [hF.action_eq n]
        exact h5.le.trans (hF.action_eq n ▸ hs.1)
      have h7 := hrank i l.label.1 l' l.label.2 (hF.action_eq n ▸ hs.1) h5
      have h8 := hB t ht z (Eq.mp (congrArg (fun p =>
        IsFlowOn (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field (fun _ => p) univ z)
          (hG' t).symm) hz) hzD
        ⟨l.label, l.degree + m * f ((F 0).action (q l.label.1) + l.label.2)⟩
        ⟨(i, l'), -E (q i, l') (w s')⟩ (hl.mono fun u hu => ⟨hu.1, hu.2.1, by linarith [hu.2.2]⟩)
        (eventually_atTop.2 ⟨s', fun u hu => ⟨hc, hs' u hu, (h6 u hu).trans (neg_neg _).symm⟩⟩)
      refine ⟨⟨(i, l'), -(E (q i, l') (w s') + m * f ((F 0).action (q i) + l'))⟩,
        .inr ⟨by simpa only [hF.action_eq n] using h5, ?_⟩,
        eventually_atTop.2 ⟨s', fun u hu =>
          ⟨hc, hs' u hu, (congrArg (· + _) (h6 u hu)).trans (neg_neg _).symm⟩⟩⟩
      have h9 := (abs_le.1 h8).1
      have h10 := le_abs_self B
      have h11 := abs_nonneg B
      dsimp only at h9 ⊢
      nlinarith
    · obtain rfl := hq h5
      refine ⟨l, le_rfl, h4.mono fun u hu => ⟨hs.1, hu, ?_⟩⟩
      rw [← hs.2.2]
      have h7 := hE1 (q l.label.1, l.label.2) _ _ (h6 u s).1 (h6 s s).1 (h6 u s).2
      simp only [h7]

end SeibergWitten.HeegaardPlug
