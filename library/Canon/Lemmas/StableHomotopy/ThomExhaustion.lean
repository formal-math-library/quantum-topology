import Canon.Lemmas.StableHomotopy.EventualEquivalence
import Canon.Lemmas.StableHomotopy.ThomDeformation

/-!
# Equivariant Thom spectra from an exhaustion of the bundle

The equivariant Thom spectrum of a map `W : B → BO` is formed with the homotopy pullbacks of `W`
along the maps `BO(n) → BO`. If the total space of the principal bundle is exhausted by subsets
`A_n` over which `W` takes values in `BO(n)`, the Thom spaces over the `A_n` alone give a weakly
equivalent spectrum.

## Main statements

* `VirtualBundleTower.weakEquivalences_of_range_eq_flat`
-/

open CategoryTheory Topology Grassmannian RealInfinity Set StableGrassmannian
open scoped RealInfinity unitInterval

noncomputable section

/-- A continuous map with values in the range of an embedding lifts. -/
theorem Topology.IsEmbedding.exists_lift {Q X Y : Type*} [TopologicalSpace Q] [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) (g : C(Q, Y)) (hg : ∀ q, g q ∈ range f) :
    ∃ h : C(Q, X), ∀ q, f (h q) = g q := by
  choose h hh using hg
  exact ⟨⟨h, hf.continuous_iff.2 (g.continuous.congr fun q => (hh q).symm)⟩, hh⟩

/-- A family of maps of the cube that keeps the boundary at the base point is a homotopy. -/
theorem GenLoop.homotopic_of_family {X N : Type*} [TopologicalSpace X] {x : X}
    {γ γ' : GenLoop N X x} (H : C(I × (N → I), X)) (h₀ : ∀ y, H (0, y) = γ y)
    (h₁ : ∀ y, H (1, y) = γ' y) (h : ∀ t, ∀ y ∈ Cube.boundary N, H (t, y) = x) :
    GenLoop.Homotopic γ γ' :=
  ⟨{ toContinuousMap := H
     map_zero_left := h₀
     map_one_left := h₁
     prop' := fun t y hy => (h t y hy).trans (γ.2 y hy).symm }⟩

namespace VirtualBundleTower

open SequentialSpectrum PrincipalPullback

variable {B : Type} [TopologicalSpace B] {W : C(B, StableGrassmannian)}
  {G : Type} [Group G] [TopologicalSpace G] {P : PrincipalBundle.{0} G B} {n : ℕ}

/-- The points of the Thom space at infinity or over `A` with a constant path in `BO`. -/
def flat (A : Set P.E) (n : ℕ) : Set (ThomSpaceAt W P n) :=
  {z | ∀ d, thomMk d = z → supNorm d.1.2 < 1 →
    d.1.1.point ∈ A ∧ ∀ s, d.1.1.path s = d.1.1.path 0}

/-- The points of the Thom space far from the zero section, or over `A` with a path in `BO_N`. -/
def bounded (A : Set P.E) (N n : ℕ) : Set (ThomSpaceAt W P n) :=
  {z | ∀ d, thomMk d = z → supNorm d.1.2 ≤ 1 / 2 →
    d.1.1.point ∈ A ∧ ∀ s, d.1.1.path s ∈ range (ofBO N)}

theorem thomBase_mem_flat (A : Set P.E) : thomBase ∈ (flat A n : Set (ThomSpaceAt W P n)) :=
  fun _ hd h => (h.ne (thomMk_eq_thomBase_iff.1 hd)).elim

theorem thomScale_mem_flat {A : Set P.E} (s : I) {z : ThomSpaceAt W P n} (hz : z ∈ flat A n) :
    thomScale (s, z) ∈ flat A n := by
  induction z using thomInduction with
  | hd d =>
    intro d' hd' h
    obtain rfl := (thomMk_eq_thomMk_iff h).1 hd'
    refine hz d rfl ?_
    have h' : supNorm (clamp ((1 + (s : ℝ)) • d.1.2)) < 1 := h
    rw [supNorm_clamp, min_lt_iff, supNorm_smul, abs_of_pos (by linarith [s.2.1])] at h'
    nlinarith [s.2.1, supNorm_nonneg d.1.2, h'.resolve_left (lt_irrefl _)]
  | hb => exact thomBase_mem_flat A

theorem range_ofBO_mono {m n : ℕ} (h : m ≤ n) : range (ofBO m) ⊆ range (ofBO n) := by
  induction n, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n h ih =>
    rintro _ ⟨L, rfl⟩
    obtain ⟨L', h'⟩ := ih ⟨L, rfl⟩
    exact ⟨stabilize L', (Quot.sound ⟨n, L', rfl, rfl⟩ : ofBO n L' = _).symm.trans h'⟩

theorem thomStructMap_mem_bounded {A : Set P.E} {N : ℕ} (t : I) {z : ThomSpaceAt W P n}
    (hz : z ∈ bounded A N n) : thomStructMap W P n (t, z) ∈ bounded A N (n + 1) := by
  induction z using thomInduction with
  | hd d =>
    intro d' hd' h
    obtain rfl := (thomMk_eq_thomMk_iff (h.trans_lt (by norm_num))).1 hd'
    refine hz d rfl (supNorm_le_iff.2 fun i => ?_)
    exact (joinVector_succ t d.1.2 i).symm ▸ supNorm_le_iff.1 h (i + 1)
  | hb =>
    intro d hd h
    have := thomMk_eq_thomBase_iff.1 hd
    linarith

/-- A compact family of points of the Thom space lies in one of the bounded parts. -/
theorem exists_forall_mem_bounded {A : ℕ → Set P.E} (hA : Monotone A)
    (hAc : ∀ K, IsCompact K → ∃ N, K ⊆ A N) {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
    (γ : C(Q, ThomSpaceAt W P n)) : ∃ N, ∀ q, γ q ∈ bounded (A N) N n := by
  let K := {q // thomNorm (γ q) ≤ 1 / 2}
  have hK : IsClosed {q | thomNorm (γ q) ≤ 1 / 2} := isClosed_le (by fun_prop) continuous_const
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  obtain ⟨δ, hδ⟩ := exists_lift_disc (γ.restrict {q | thomNorm (γ q) ≤ 1 / 2})
    fun q => q.2.trans_lt (by norm_num)
  obtain ⟨N₁, h₁⟩ := hAc (range fun q : K => (δ q).1.1.point) (isCompact_range (by fun_prop))
  obtain ⟨N₂, h₂⟩ := exists_forall_subset_range_ofBO
    (isCompact_range (by fun_prop : Continuous fun p : K × I => (δ p.1).1.1.path p.2))
  refine ⟨max N₁ N₂, fun q d hd h => ?_⟩
  have hq : thomNorm (γ q) ≤ 1 / 2 := by rwa [← hd]
  obtain rfl := (thomMk_eq_thomMk_iff (h.trans_lt (by norm_num))).1 (hd.trans (hδ ⟨q, hq⟩).symm)
  exact ⟨hA (le_max_left _ _) (h₁ ⟨_, rfl⟩), fun s => h₂ _ (le_max_right _ _) ⟨(⟨q, hq⟩, s), rfl⟩⟩

variable {A : Set P.E} {T : Type} [TopologicalSpace T] {f : T → ThomSpaceAt W P n}
  (hf : IsEmbedding f) (hr : range f = flat A n) {t₀ : T} (ht₀ : f t₀ = thomBase)

include hf hr ht₀ in
/-- A cube in the bounded part of the Thom space can be deformed into the flat part. -/
theorem exists_homotopic_of_bounded {m : ℕ}
    (γ : GenLoop (Fin m) (ThomSpaceAt W P n) thomBase) (hγ : ∀ q, γ q ∈ bounded A n n) :
    ∃ (β : GenLoop (Fin m) T t₀) (β' : GenLoop (Fin m) (ThomSpaceAt W P n) thomBase),
      (∀ y, β' y = f (β y)) ∧ GenLoop.Homotopic β' γ := by
  obtain ⟨D, hD₀, hDb, hD⟩ := exists_deformation γ.1 fun q d hd h => (hγ q d hd h).2
  obtain ⟨β, hβ⟩ := hf.exists_lift (D.comp (.prodMk (.const _ 1) (.id _))) fun q => by
    rw [hr]
    intro d' hd' h
    obtain ⟨d, hd, h', hp, hs⟩ := hD 1 q d' hd' h
    refine ⟨hp ▸ (hγ q d hd h').1, fun s => ?_⟩
    rw [hs, hs, unitInterval.symm_one, mul_zero, mul_zero]
  have hb (t : I) {y} (hy : y ∈ Cube.boundary (Fin m)) : D (t, y) = thomBase :=
    hDb t y (γ.2 y hy)
  let β' : GenLoop (Fin m) (ThomSpaceAt W P n) thomBase :=
    ⟨D.comp (.prodMk (.const _ 1) (.id _)), fun y hy => hb 1 hy⟩
  let β₁ : GenLoop (Fin m) (ThomSpaceAt W P n) thomBase :=
    ⟨D.comp (.prodMk (.const _ 0) (.id _)), fun y hy => hb 0 hy⟩
  refine ⟨⟨β, fun y hy => hf.injective ((hβ y).trans ((hb 1 hy).trans ht₀.symm))⟩, β',
    fun y => (hβ y).symm, ?_⟩
  have h₁ : GenLoop.Homotopic β₁ β' :=
    GenLoop.homotopic_of_family D (fun y => rfl) (fun y => rfl) fun t y hy => hb t hy
  have h₂ : GenLoop.Homotopic γ β₁ := GenLoop.homotopic_of_family
    (thomScale.comp ((ContinuousMap.id I).prodMap γ.1)) (fun y => thomScale_zero _)
    (fun y => (hD₀ y).symm) fun t y hy => (congrArg (fun z => thomScale (t, z)) (γ.2 y hy)).trans
      (thomScale_thomBase t)
  exact (h₂.trans h₁).symm

include hf hr ht₀ in
/-- A cube in the flat part that can be contracted in the bounded part of the Thom space can be
contracted in the flat part. -/
theorem homotopic_const_of_bounded {m : ℕ} (β : GenLoop (Fin m) T t₀)
    (H : C(I × (Fin m → I), ThomSpaceAt W P n)) (h₀ : ∀ y, H (0, y) = f (β y))
    (h₁ : ∀ y, H (1, y) = thomBase) (hb : ∀ t, ∀ y ∈ Cube.boundary (Fin m), H (t, y) = thomBase)
    (hH : ∀ p, H p ∈ bounded A n n) : GenLoop.Homotopic β GenLoop.const := by
  have hflat (y : Fin m → I) : H (0, y) ∈ flat A n := hr ▸ ⟨β y, (h₀ y).symm⟩
  have hbase (y) (hy : y ∈ Cube.boundary (Fin m)) : f (β y) = thomBase :=
    (congrArg f (β.2 y hy)).trans ht₀
  obtain ⟨D, hD₀, hDb, hD⟩ := exists_deformation H fun q d hd h => (hH q d hd h).2
  -- the three homotopies
  obtain ⟨g, hg⟩ := hf.exists_lift (D.comp (.prodMk (.const _ 1) (.id _))) fun q => by
    rw [hr]
    intro d' hd' h
    obtain ⟨d, hd, h', hp, hs⟩ := hD 1 q d' hd' h
    refine ⟨hp ▸ (hH q d hd h').1, fun s => ?_⟩
    rw [hs, hs, unitInterval.symm_one, mul_zero, mul_zero]
  obtain ⟨g₁, hg₁⟩ := hf.exists_lift
    (⟨fun p => D (p.1, (0, p.2)), by fun_prop⟩ : C(I × (Fin m → I), _)) fun q => by
    rw [hr]
    intro d' hd' h
    obtain ⟨d, hd, h', hp, hs⟩ := hD _ _ d' hd' h
    obtain ⟨h₁, h₂⟩ := hflat q.2 d hd (h'.trans_lt (by norm_num))
    exact ⟨hp ▸ h₁, fun s => by rw [hs, hs, h₂, h₂ (0 * _)]⟩
  obtain ⟨g₂, hg₂⟩ := hf.exists_lift
    (⟨fun p => thomScale (p.1, H (0, p.2)), by fun_prop⟩ : C(I × (Fin m → I), _)) fun q => by
    rw [hr]
    exact thomScale_mem_flat _ (hflat q.2)
  have hb₁ (t : I) (y) (hy : y ∈ Cube.boundary (Fin m)) : g₁ (t, y) = t₀ :=
    hf.injective ((hg₁ (t, y)).trans ((hDb t (0, y) (hb 0 y hy)).trans ht₀.symm))
  let β₁ (t : I) : GenLoop (Fin m) T t₀ := ⟨g₁.comp (.prodMk (.const _ t) (.id _)), hb₁ t⟩
  have e₁ : GenLoop.Homotopic β (β₁ 0) := by
    refine GenLoop.homotopic_of_family g₂ (fun y => hf.injective ?_) (fun y => hf.injective ?_)
      fun t y hy => hf.injective ?_
    · exact (hg₂ (0, y)).trans ((thomScale_zero _).trans (h₀ y))
    · exact (hg₂ (1, y)).trans ((hD₀ (0, y)).symm.trans (hg₁ (0, y)).symm)
    · exact (hg₂ (t, y)).trans ((congrArg (fun z => thomScale (t, z)) (hb 0 y hy)).trans ht₀.symm)
  have e₂ : GenLoop.Homotopic (β₁ 0) (β₁ 1) :=
    GenLoop.homotopic_of_family g₁ (fun y => rfl) (fun y => rfl) hb₁
  refine e₁.trans (e₂.trans (GenLoop.homotopic_of_family g (fun y => hf.injective ?_)
    (fun y => hf.injective ?_) fun t y hy => hf.injective ?_))
  · exact (hg (0, y)).trans (hg₁ (1, y)).symm
  · exact (hg (1, y)).trans ((hDb 1 (1, y) (h₁ y)).trans ht₀.symm)
  · exact (hg (t, y)).trans ((hDb 1 (t, y) (hb t y hy)).trans ht₀.symm)

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- **The Thom spectrum of an exhaustion.** Let the principal bundle be exhausted by subsets `A_n`
and let a spectrum `T` map to the Thom spectrum, by embeddings onto the parts over the `A_n` where
the path in `BO` is constant. Then the map is a weak equivalence. -/
theorem weakEquivalences_of_range_eq_flat {T : SequentialSpectrum.{0}}
    (f : T ⟶ (thomGSpectrum W P).toSequentialSpectrum) {A : ℕ → Set P.E} (hA : Monotone A)
    (hAc : ∀ K, IsCompact K → ∃ N, K ⊆ A N) (hf : ∀ n, IsEmbedding (Hom.app f n))
    (hr : ∀ n, range (Hom.app f n) = flat (A n) n) : weakEquivalences f := by
  refine weakEquivalences_of_exhaustion (fun N n => bounded (A N) N n)
    (fun n h z hz d hd h' => ⟨hA h (hz d hd h').1, fun s => range_ofBO_mono h ((hz d hd h').2 s)⟩)
    (fun t z hz => thomStructMap_mem_bounded t hz)
    (fun n γ => exists_forall_mem_bounded hA hAc γ) (fun {n m} γ hγ => ?_) fun {n m} β H hH => ?_
  · obtain ⟨β, β', h, h'⟩ := exists_homotopic_of_bounded (hf n) (hr n) (f.app_base n) γ hγ
    exact ⟨β, (GenLoop.ext _ _ fun y => (h y).symm : f.mapLoop n β = β') ▸ h'⟩
  · exact homotopic_const_of_bounded (hf n) (hr n) (f.app_base n) β H.toMap H.zero_left H.one_left
      H.boundary hH

end VirtualBundleTower
