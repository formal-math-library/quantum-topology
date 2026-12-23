/-
Degrees near the generators of a plug that fall along holomorphic discs.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDegrees

/-!
# Degrees that fall along holomorphic discs

The pairs near the generators of a plug have degrees, relative to the monopoles near the generators.
If there are paths that follow the holomorphic discs and have the phases of such monopoles near the
ends, and the degrees of these fall at least by the indices of the discs, then this holds for all
pairs.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.HasReferenceStart`: paths that follow a disc and have the
  phases of monopoles near their ends.

## Main result

* `SeibergWitten.HeegaardPlug.exists_hasDegrees`
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L ε r : ℝ} {K : Set S} {J : Type*}
  {y : J → SymmetricProductSpace S g}

section One

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {Q : DataPath M}
  {v : J → M → Fin 3 → ℝ}

/-- The monopoles near the generators have no zeros over the rest of the surface. -/
theorem PlugField.IsReference.isClear {q : SymmetricProductSpace S g × ℕ}
    {w : MonopoleFloer.Field M} {δ : ℤ} (h : F.IsReference Q y v ε r q w δ)
    (hQ : ∀ z, Q.direction z ⬝ᵥ Q.direction z = 1) (hε : F.IsFine ε)
    (hK1 : Disjoint K (c.symm '' closedBall 0 1))
    (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
    (hy : ∀ j, y j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) :
    F.IsClear Q.direction K w := by
  obtain ⟨-, j, hj, x, ⟨x', -, hx', hxx⟩, ⟨_, hx⟩, -, hw⟩ := h
  have h1 := hx'.isClear Q.contMDiff_direction hQ hε hK1 hK2 (hj ▸ hy j) (w := (x.1, (√r)⁻¹ • x.2))
    ⟨hx.1.smooth.1, (contMDiff_const (c := (√r)⁻¹) (I' := 𝓘(ℝ, ℝ))).smul hx.1.smooth.2⟩
    fun p => (hxx p).le.trans (by norm_num)
  exact ⟨hw ▸ h1.continuous, hw ▸ h1.ne_zero⟩

/-- Pairs that tend to a monopole near a generator have its phase in the end. -/
theorem PlugField.IsReference.eventually_phaseClass_eq_one {q : SymmetricProductSpace S g × ℕ}
    {w : MonopoleFloer.Field M} {δ : ℤ} (h : F.IsReference Q y v ε r q w δ) (hF : F.IsThin)
    (hQ : ∀ z, Q.direction z ⬝ᵥ Q.direction z = 1) (hε : F.IsFine ε) (hK : IsCompact K)
    (hK1 : Disjoint K (c.symm '' closedBall 0 1))
    (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
    (hy : ∀ j, y j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {κ : Type*}
    {l : Filter κ} {z : κ → MonopoleFloer.Field M} (hz : ∀ᶠ t in l, IsSmoothField (z t))
    (hzw : TendstoUniformly (fun t => (z t).2) w.2 l) :
    ∀ᶠ t in l, F.phaseClass Q.direction K (z t) w = 1 := by
  obtain ⟨-, j, hj, x, ⟨x', -, hx', hxx⟩, ⟨_, hx⟩, -, hw⟩ := h
  filter_upwards [hz, Metric.tendstoUniformly_iff.1 hzw (1 / 32) (by norm_num)] with t hz ht
  have h1 := hx'.phaseClass_eq_one Q.contMDiff_direction hQ hε hK1 hK2 (hj ▸ hy j) hF hK hz
    (fun p => ?_) (w' := (x.1, (√r)⁻¹ • x.2))
    ⟨hx.1.smooth.1, (contMDiff_const (c := (√r)⁻¹) (I' := 𝓘(ℝ, ℝ))).smul hx.1.smooth.2⟩
    fun p => (hxx p).le.trans (by norm_num)
  · refine (congrArg (logClass K) (funext fun p => ?_)).trans h1
    rw [pagePhase, pagePhase, LargeField.phase, LargeField.phase, hw]
  · have h2 := (ht p).le
    rw [hw, dist_comm, dist_eq_norm] at h2
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h2 (hxx p).le).trans (by norm_num))

/-- Pairs with the same phase have the same degree. -/
theorem PlugField.HasLabelDegrees.exists_forall_eq
    {E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
    (h : F.HasLabelDegrees Q y v ε r K E) : ∃ e : LogClasses K → ℤ, e 1 = 0 ∧
      ∀ q z w, F.IsClear Q.direction K z → F.IsClear Q.direction K w →
        (∀ δ, F.IsReference Q y v ε r q w δ → E q z = δ + e (F.phaseClass Q.direction K z w)) ∧
          (F.phaseClass Q.direction K z w = 1 → E q z = E q w) := by
  obtain ⟨k, e, he, hk, -, h⟩ := h
  have h0 : IsSmoothField (0 : MonopoleFloer.Field M) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 : (fun _ => 1) ∈ gaugeGroup M := const_mem_gaugeGroup norm_one
  have hk1 : k (fun _ => 1) = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, (Q.opposite.datum r).HasDegree 0 m :=
      SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps h0)
    have h2 : gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
      (fun _ => 1) 0 = 0 := gaugeField_one _
    linarith [(h2 ▸ hk _ h1 0 m h0 hm).eq hm]
  refine ⟨e, he, fun q z w hz hw => ⟨(h q z w hz hw).1, fun h2 => ?_⟩⟩
  rw [(h q z w hz hw).2 _ h1 (h2.trans (logClass_eq_one (hasLogOn_const one_ne_zero K)).symm), hk1,
    add_zero]

/-- Some paths follow the map `u` of the strip and lead from pairs near the generator `q` to pairs
near `q'`. These have the phases of references whose degrees differ at least by `i`. -/
def PlugField.HasReferenceStart (F : PlugField o ι a b c thin T L) (Q : DataPath M)
    (y : J → SymmetricProductSpace S g) (v : J → M → Fin 3 → ℝ) (ε : ℝ) (K : Set S)
    (q q' : SymmetricProductSpace S g × ℕ) (i : ℤ) (u : ℂ → SymmetricProductSpace S g) : Prop :=
  ∃ z : ℝ → ℝ → MonopoleFloer.Field M, IsDiscStart F Q.direction q.1 q'.1 u z ∧
    ∀ᶠ r in atTop, ∃ w₀ w₁ p p', i ≤ p - p' ∧ (F.IsReference Q y v ε r q w₀ p ∧
      ∀ᶠ t in atBot, F.phaseClass Q.direction K (z r t) w₀ = 1) ∧
        F.IsReference Q y v ε r q' w₁ p' ∧ ∀ᶠ t in atTop, F.phaseClass Q.direction K (z r t) w₁ = 1

end One

variable [RiemannSurface S] [Nonempty S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L}

/-- **Degrees that fall along discs**, from monopoles near the generators. The paths that follow a
disc have the phases of these monopoles near their ends. -/
theorem exists_hasDegrees (hD : IsPlugDiagram a b c T) (hF : IsThinning F) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {m : M → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ z, m z ⬝ᵥ m z = 1) (hε : (F 0).IsFine ε)
    (hK1 : Disjoint K (c.symm '' closedBall 0 1))
    (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
    {Q : ℕ → DataPath M} (hQ : ∀ n, (Q n).direction = m)
    (hy : ∀ j, y j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    {v : ℕ → J → M → Fin 3 → ℝ}
    {E : ℕ → ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
    (hE : ∀ᶠ n in atTop, ∀ᶠ r in atTop, (F (φ n)).HasLabelDegrees (Q n) y (v n) ε r K (E n r))
    (h2 : ∀ j, ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) < T → ∀ᶠ n in atTop, ∀ᶠ r in atTop, ∃ z₀ z₁ i,
      (F (φ n)).IsReference (Q n) y (v n) ε r (y j, k) z₀ i ∧
        (F (φ n)).IsReference (Q n) y (v n) ε r (y j, k + 1) z₁ (i - 2) ∧
          (F (φ n)).phaseClass m K z₀ z₁ = 1)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hcl : ∀ i j u (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j))
      (y i) (y j) u) (μ : ℤ) (k l : ℕ),
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
      HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j)) (y i)
        (y j) u μ → HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) k → ((l + k : ℕ) : ℝ) < T →
      u ∈ closure {v' | IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j))
          (y i) (y j) v' ∧ IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) v' ∧
        ∀ᶠ n in atTop, ∃ κ ∈ Icc 0 (s n), (F (φ n)).HasReferenceStart (Q n) y (v n) ε K (y i, l)
          (y j, l + k) μ (squeezedDisc κ v')}) :
    ∃ Ref e, HasDegrees (fun n => F (φ n)) m K (range y) Ref E e := by
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  have h1 (n : ℕ) (r : ℝ) : ∃ e : LogClasses K → ℤ,
      (F (φ n)).HasLabelDegrees (Q n) y (v n) ε r K (E n r) → ∀ q z w,
        (F (φ n)).IsClear m K z → (F (φ n)).IsClear m K w →
          (∀ δ, (F (φ n)).IsReference (Q n) y (v n) ε r q w δ →
            E n r q z = δ + e ((F (φ n)).phaseClass m K z w)) ∧
            ((F (φ n)).phaseClass m K z w = 1 → E n r q z = E n r q w) := by
    by_cases h : (F (φ n)).HasLabelDegrees (Q n) y (v n) ε r K (E n r)
    · obtain ⟨e, -, he⟩ := h.exists_forall_eq
      exact ⟨e, fun _ => hQ n ▸ he⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose e he using h1
  have h5 {n r q w δ} (h : (F (φ n)).IsReference (Q n) y (v n) ε r q w δ) :
      (F (φ n)).IsClear m K w :=
    hQ n ▸ h.isClear (hQ n ▸ hm1) ((hF.isFine_iff _).2 hε) hK1 hK2 hy
  refine ⟨fun n r q z δ => ∃ w, (F (φ n)).IsReference (Q n) y (v n) ε r q w δ ∧
    (F (φ n)).phaseClass m K z w = 1, e, ?_, ?_, ?_⟩
  · filter_upwards [hE, hφ.tendsto_atTop.eventually (hF.eventually_isThin hD.lt)] with n hn h3
    refine hn.mono fun r hr q z w hz hw => ⟨?_, (he n r hr q z w hz hw).2⟩
    rintro δ ⟨w', hw', h4⟩
    rw [(he n r hr q z w' hz (h5 hw')).1 δ hw',
      ← PlugField.phaseClass_mul_phaseClass h3 hK0 hm1 hm.continuous hz hw (h5 hw'), h4, mul_one]
  · rintro _ ⟨j, rfl⟩ k hk
    filter_upwards [hE, h2 j k hk, hφ.tendsto_atTop.eventually (hF.eventually_isThin hD.lt)]
      with n h1 h2 h3
    filter_upwards [h1, h2] with r h1 ⟨z₀, z₁, i, hz₀, hz₁, h4⟩ z hz
    rw [(he n r h1 _ z z₀ hz (h5 hz₀)).1 i hz₀, (he n r h1 _ z z₁ hz (h5 hz₁)).1 _ hz₁,
      ← PlugField.phaseClass_mul_phaseClass h3 hK0 hm1 hm.continuous hz (h5 hz₀) (h5 hz₁), h4,
      mul_one]
    linarith
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ u hu μ k l h hμ hk hl
    refine closure_mono ?_ (hcl i j u hu μ k l h hμ hk hl)
    rintro v' ⟨h1, h2, h3⟩
    simp only [PlugField.HasReferenceStart, hQ] at h3
    obtain ⟨κ, h3⟩ := h3.choice
    obtain ⟨z, h4⟩ := (h3.mono fun _ hn => hn.2).choice
    refine ⟨h1, h2, fun n => |κ n|, z, fun n => abs_nonneg _, squeeze_zero'
      (.of_forall fun n => abs_nonneg _) (h3.mono fun n hn => (abs_of_nonneg hn.1.1).trans_le
        hn.1.2) hs, ?_, ?_⟩
    · filter_upwards [h3, h4] with n h3 h4
      rw [abs_of_nonneg h3.1.1]
      exact h4.1
    · filter_upwards [h4, hφ.tendsto_atTop.eventually (hF.eventually_isThin hD.lt)] with n h4 h6
      refine h4.2.mono fun r ⟨w₀, w₁, p, q, h7, h8, h9⟩ => ⟨w₀, w₁, p, q, h7,
        ⟨⟨w₀, h8.1, ?_⟩, h5 h8.1, h8.2⟩, ⟨w₁, h9.1, ?_⟩, h5 h9.1, h9.2⟩
      exacts [PlugField.phaseClass_self h6 hK0 hm1 hm.continuous (h5 h8.1),
        PlugField.phaseClass_self h6 hK0 hm1 hm.continuous (h5 h9.1)]

end SeibergWitten.HeegaardPlug
