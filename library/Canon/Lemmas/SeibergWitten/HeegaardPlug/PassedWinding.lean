/-
The spinors of solutions that pass a page turn once about this page.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSolutions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PassingEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStillSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedPath

/-!
# The spinors of solutions that pass a page

We consider solutions for larger and larger multiples of the field of a plug, which pass a page
outside the plug. After the choice of a subsequence, their zeros tend to one page there. If we know
one point of this page, then we know the page, and along small circles about it each component of
the spinors turns once.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.IsPassed`: solutions that pass a given page.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.PassesPage.exists_tendstoAt_planeMap`: the zeros tend to
  one page.
* `SeibergWitten.HeegaardPlug.PlugField.exists_passesPage`: single solutions form such sequences.
* `SeibergWitten.HeegaardPlug.PlugField.isPassed`: they pass the page of a given point.
* `SeibergWitten.HeegaardPlug.PlugField.IsPassed.eventually_hasWinding`: the components turn once.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Set SymmetricProductSpace Topology
open EmbeddedContact.Ends (HasWinding)
open SeibergWitten.LargeField (alphaPart)
open SeibergWitten.MovingPath (scaledPath)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {ε D : ℝ} {Q : PathSequence o}

/-- If the zeros of a sequence tend to one page, then they do not tend to points of other pages. -/
theorem IsFieldSequence.eq_of_frequently (h : IsFieldSequence F A ε D Q) (hT : 6 < T) {σ₀ σ : ℂ}
    (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2))
    (hQ : ∀ q : ℂ × ℂ, (σ₀ + q.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
      Q.TendstoAt (F.planeMap σ₀) (fun _ z => if z = 0 then 1 else 0) q) {p : ℝ × M}
    (hp : p ∈ F.plane σ) (hpQ : ∃ᶠ z in atTop ×ˢ 𝓝 p, z.2 ∈ Q.smallSet z.1) : σ = σ₀ := by
  by_contra hne
  obtain ⟨w, rfl⟩ : ∃ w, F.planeMap σ (w, 0) = p := by
    rw [PlugField.plane_eq_range hT hσ] at hp
    exact hp.imp fun w hw => (F.planeMap_zero w).trans hw
  have h1 : F.planeMap σ₀ (w, σ - σ₀) = F.planeMap σ (w, 0) := by
    simp [PlugField.planeMap]
  have h2 : (σ₀ + (σ - σ₀)).im ∈ Ioo (5 / 2) (T + 1 / 2) := by rwa [add_sub_cancel]
  have h3 := F.mem_back_source_of_mem h2 hT w
  have h4 : Q.IsSteadyAt D (F.planeMap σ₀ (w, σ - σ₀)).2 := h.isSteadyAt
    (h.backMap_notMem (q := (2 + I * (σ₀ + (σ - σ₀)), w)) (by simpa using h3.1))
  have h5 := (hQ (w, σ - σ₀) h2).eq_zero_iff h4 (h4.isBoxAt (κ := .refl ℂ)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (σ - σ₀)) trivial (.of_forall fun n =>
      ⟨_, F.isComplexChart_planeMap.isOpen, h3, h.field_eq n ▸ F.isBox_planeMap⟩)).map_nhds
  rw [h1] at h5
  exact hpQ (h5.1 (if_neg (sub_ne_zero.2 hne)))

end

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {d : M → Fin 3 → ℝ} {ε ε₀ D R : ℝ}
  {x : SymmetricProductSpace S g} {k : ℕ} {Q : PathSequence o} [RiemannSurface S]

/-- **Solutions that pass a page**, for larger and larger perturbations, are a sequence of such
paths. The field may be another one in the set `A`. -/
theorem PlugField.exists_passesPage (hFt : F.IsThin) (hD : IsPlugDiagram a b c T)
    (hF : F.IsFine ε₀) (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hA : IsClosed A) (hFA : F.handles ⊆ A) {G : ExactField o}
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (heG : e = G.frame)
    (hG : ∀ y ∉ A, G.field y = F.field y ∧ ∀ k, e k y = F.frame k y)
    {u : (y : M) → TangentSpace (𝓡 3) y} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {z : ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ i, F.IsPageLine he u G.field ε₀ D R (r i) x k (z i)) :
    ∃ Q : PathSequence o, Q.PassesPage F A (direction he u) ε₀ D (R + 1) x k ∧ Q.strength = r ∧
      Q.path = fun i => scaledPath (r i) (z i) := by
  have hdir := ExactField.direction_eq (G := F.toExactField) hu1
  have hs (i : ℕ) : MonopoleFloer.IsSmoothFamily (scaledPath (r i) (z i)) :=
    ⟨(hz i).isFlowOn.1.1,
      ((√(r i))⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hz i).isFlowOn.1.2⟩
  choose τ hτ using fun i => LargeField.exists_isWindingForm (he := F.isFrame)
    (u := fun y => F.vector (direction he u y) y) (v := F.field) (hdir.symm ▸ hu)
    (fun y => by rw [hdir, hu1]) F.contMDiff (hs i)
  let Q : PathSequence o :=
    { field := fun _ => F.toExactField
      direction := direction he u
      strength := r
      path := fun i => scaledPath (r i) (z i)
      form := τ
      contMDiff_direction := hu
      direction_self := hu1
      tendsto_strength := hr
      isWindingForm := hτ }
  have hl {i : ℕ} {y : SymmetricProductSpace S g} {k : ℕ} {t : ℝ}
      (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
      (h : ∀ s, |s - t| ≤ 1 → z i s ∈ F.labelSet (direction he u) ε₀ (r i) y k) :
      IsNearLabel Q F ε₀ y k i t :=
    hFt.isNearLabel_of_hasLabel hD hF hy rfl (hs i) fun s hs => by
      obtain ⟨x', h1, h2, h3⟩ := h s hs
      exact ⟨x', h1, h2, fun w => (h3 w).le.trans (by norm_num)⟩
  refine ⟨Q, ⟨fun _ => rfl, rfl, ?_, .of_forall fun i t => ⟨fun ht => hl hx fun s hs =>
    (hz i).mem_left (by linarith [(abs_le.1 hs).2]), fun ht => hl hx fun s hs =>
      (hz i).mem_right (by linarith [(abs_le.1 hs).1])⟩, .of_forall fun i => ?_⟩, rfl, rfl⟩
  · have h1 := (isMovingField_const G A).eventually_isPathOn hA hFA he heG
      (fun y hy => ⟨fun _ => (hG y hy).1, (hG y hy).2⟩) hu hu1 D
    filter_upwards [hr.eventually h1] with i hi S
    have h2 (t : ℝ) : stoppedField (fun _ => G) G G 0 t = G.field := funext fun y => by
      simp [stoppedField]
    exact hi 0 le_rfl (z i) (by simpa only [h2] using (hz i).isFlowOn)
      (fun s t => (hz i).integral_le) S
  · obtain ⟨t, y, hy, hy0, hty⟩ := (hz i).exists_small
    refine ⟨t, y, hy, hy0, ?_⟩
    rw [Q.smallSet_eq rfl]
    change ‖alphaPart _ (SeibergWitten.direction _ _ y) _‖ ^ 2 < 3 / 4
    rw [ExactField.direction_eq hu1]
    exact hty

variable [CompactSpace S]

/-- **Solutions that pass a page**: after the choice of a subsequence, their zeros outside the plug
tend to one page. -/
theorem PathSequence.PassesPage.exists_tendstoAt_planeMap (h : Q.PassesPage F A d ε₀ D R x k)
    (hAF : Disjoint A (F.inner ε)) (hFA : F.handles ⊆ A)
    (hp : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.IsProductAt F.height F.page q)
    (hD : IsPlugDiagram a b c T) (hε : ε ∈ Ioo 0 (3 / 8)) (hF : F.IsFine ε₀)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hk : (k + 1 : ℕ) < T) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (σ₀ : ℂ), σ₀.im ∈ Icc (11 / 4) (13 / 4) ∧
      IsFieldSequence F (F.inner ε)ᶜ ε D (Q.comp hφ) ∧
      ∀ q : ℂ × ℂ, (σ₀ + q.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
        (Q.comp hφ).TendstoAt (F.planeMap σ₀) (fun _ z => if z = 0 then 1 else 0) q := by
  obtain ⟨N₀, hN₀⟩ := h.exists_forall_isFieldSequence hAF hFA hp hD hε.2 hF hx
  have h0 (Q : PathSequence o) : Q.shift 0 = Q := by
    cases Q
    simp [PathSequence.shift, EmbeddedContact.raise]
  have hadd : StrictMono (· + N₀) := fun _ _ h => Nat.add_lt_add_right h N₀
  obtain ⟨φ, hφ, _, _, _, hL⟩ :=
    (hN₀ _ hadd 0 fun i => Nat.le_add_left N₀ i).exists_hasFieldLimit hε.1
  have hφ' := hadd.comp hφ
  have hQ := hN₀ _ hφ' 0 fun i => Nat.le_add_left N₀ _
  rw [h0] at hL hQ
  have h1 := hφ'.tendsto_atTop.eventually h.eventually_isNearLabel
  obtain ⟨σ₀, hσ₀, -, hσ, -⟩ := HasFieldLimit.exists_plane (P := Q.comp hφ') hD hQ hL hF hx hk
    (R := R) (fun s => h1.mono fun i hi t ht => isNearLabel_comp_iff.2 ((hi t).2 ht.1))
    (fun s hs => h1.mono fun i hi => isNearLabel_comp_iff.2 ((hi s).1 hs))
    ((h1.and (hφ'.tendsto_atTop.eventually h.eventually_exists)).frequently.mono
      fun i ⟨hi, t, y, hy, hy0, hty⟩ => ⟨t,
        ⟨not_lt.1 fun h => ((hi t).1 h).slab_notMem hD.lt hF hx hy hy0 hty,
          not_lt.1 fun h => ((hi t).2 h).slab_notMem hD.lt hF hx hy hy0 hty⟩, y, hy, hy0, hty⟩)
  exact ⟨_, hφ', σ₀, hσ₀, hQ, hσ⟩

/-- The solutions `z r` for the multiples `r • v` of a field pass the page with the time `σ`: for
larger and larger `r` the zeros of some of them tend to this page. -/
def PlugField.IsPassed (F : PlugField o ι a b c thin T L)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : M) → TangentSpace (𝓡 3) y) (v : M → Fin 3 → ℝ) (ε ε₀ D R : ℝ)
    (x : SymmetricProductSpace S g) (k : ℕ) (σ : ℂ) (z : ℝ → ℝ → MonopoleFloer.Field M) : Prop :=
  ∀ r : ℕ → ℝ, Tendsto r atTop atTop →
    (∀ i, F.IsPageLine he u v ε₀ D R (r i) x k (z (r i))) →
    ∃ (φ : ℕ → ℕ) (Q : PathSequence o), StrictMono φ ∧ Q.direction = direction he u ∧
      Q.strength = r ∘ φ ∧ (∀ i, Q.path i = scaledPath (Q.strength i) (z (Q.strength i))) ∧
      IsFieldSequence F (F.inner ε)ᶜ ε D Q ∧
      ∀ q : ℂ × ℂ, (σ + q.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
        Q.TendstoAt (F.planeMap σ) (fun _ z => if z = 0 then 1 else 0) q

/-- **Solutions that pass a page**: if their spinors are small near the point `p`, then this is the
page of `p`. -/
theorem PlugField.isPassed (hFt : F.IsThin) (hD : IsPlugDiagram a b c T) (hF : F.IsFine ε₀)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hk : (k + 1 : ℕ) < T)
    (hA : IsClosed A) (hFA : F.handles ⊆ A) (hε : ε ∈ Ioo 0 (3 / 8)) (hAF : Disjoint A (F.inner ε))
    (hp : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.IsProductAt F.height F.page q)
    {G : ExactField o} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (heG : e = G.frame)
    (hG : ∀ y ∉ A, G.field y = F.field y ∧ ∀ k, e k y = F.frame k y)
    {u : (y : M) → TangentSpace (𝓡 3) y} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {σ : ℂ}
    (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2)) {p : ℝ × M} (hpσ : p ∈ F.plane σ)
    {z : ℝ → ℝ → MonopoleFloer.Field M} (hz : ∀ O ∈ 𝓝 p, ∀ᶠ r in atTop, ∃ q ∈ O,
      ‖alphaPart (F.field q.2) (direction he u q.2) ((√r)⁻¹ • (z r q.1).2 q.2)‖ ^ 2 < 3 / 4) :
    F.IsPassed he u G.field ε ε₀ D R x k σ z := by
  intro r hr hzr
  obtain ⟨Q, hQ, rfl, hQz⟩ := exists_passesPage hFt hD hF hx hA hFA he heG hG hu hu1 hr hzr
  obtain ⟨φ, hφ, σ₀, -, h1, h2⟩ := hQ.exists_tendstoAt_planeMap hAF hFA hp hD hε hF hx hk
  refine ⟨φ, Q.comp hφ, hφ, hQ.direction_eq, rfl, fun i => congrFun hQz (φ i), h1, ?_⟩
  suffices σ = σ₀ from this ▸ h2
  refine h1.eq_of_frequently hD.lt hσ h2 hpσ fun h3 => ?_
  obtain ⟨N, hN, O, hO, h3⟩ := eventually_prod_iff.1 h3
  obtain ⟨i, hi, q, hq, hqs⟩ := (hN.and ((hr.comp hφ.tendsto_atTop).eventually (hz _ hO))).exists
  refine h3 hi hq ?_
  change q ∈ (Q.comp hφ).smallSet i
  rw [(Q.comp hφ).smallSet_eq (hQ.field_eq _)]
  change ‖alphaPart _ (SeibergWitten.direction _ _ q.2) ((Q.path (φ i) q.1).2 q.2)‖ ^ 2 < 3 / 4
  rw [ExactField.direction_eq (Q.comp hφ).direction_self, hQz]
  exact hQ.direction_eq ▸ hqs

omit [RiemannSurface S] [CompactSpace S] in
/-- **Components turn once** along circles about a page that the solutions pass. -/
theorem PlugField.IsPassed.eventually_hasWinding {X : F.PageDisc}
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {v : M → Fin 3 → ℝ} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (h : F.IsPassed he u v ε ε₀ D R x k X.time z) (hT : 6 < T) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (1 / 2))
    (hρX : ρ ≤ X.radius) {ψ : ℍ[ℝ]} (hψ : ∀ z, ‖z‖ ≤ ρ →
      alphaPart (F.field (X.point z)) (direction he u (X.point z)) ψ ≠ 0) :
    ∀ᶠ r in atTop, F.IsPageLine he u v ε₀ D R r x k (z r) → HasWinding (fun t =>
      spinorInner (direction he u (X.point (ρ * exp (2 * Real.pi * t * I))))
        ((z r 0).2 (X.point (ρ * exp (2 * Real.pi * t * I)))) ψ) 1 1 := by
  by_contra hw
  obtain ⟨r, hr, hw⟩ := exists_seq_forall_of_frequently (not_eventually.1 hw)
  simp only [Classical.not_imp] at hw
  obtain ⟨φ, Q, -, hQd, hQr, hQz, h1, h2⟩ := h r hr fun i => (hw i).1
  rw [← hQd] at hψ
  obtain ⟨i, hi⟩ := (h1.eventually_hasWinding hT X h2 hQz hρ hρX hψ).exists
  rw [hQd, hQr] at hi
  exact (hw (φ i)).2 hi

end SeibergWitten.HeegaardPlug
