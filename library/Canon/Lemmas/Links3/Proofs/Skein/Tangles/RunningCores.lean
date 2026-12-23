import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.CoreTangle
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Push
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Represents
import Canon.Lemmas.Skein.RibbonSurgery.Window
import Canon.Other.Proofs.Lemmas.Manifold.TangentBundleTopology

/-!
# Cores of tangles of bands which run along each other

Several parametrised tangles of bands run along each other outside a closed set.  After a small push
at their ends they have cores, which have the same framed points outside the closed set.

## Main results

* `Published3.Links.Tangles.isCompact_support`: the framed points of a tangle form a compact set.
* `Published3.Links.Tangles.exists_cores`: the cores of several tangles.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon Canon.Skein Skein.KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The framed points of a stated tangle form a compact set. -/
theorem isCompact_support (α : Canon.Skein.StatedTangle F) : IsCompact α.support :=
  (isCompact_iUnion fun i => (α.isTangleBand.loops.periodic i).compact_of_continuous one_ne_zero
    (α.isTangleBand.loops.smooth i).continuous).union <|
      isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn
        (α.isTangleBand.smooth j).continuousOn

section Ends

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
  (htr : ∀ j b, (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0)
  (hh : ∀ x, ∀ t ∈ coreDom x, (core c a x t).2 ∈ Ioo (0 : ℝ) 1) {κ : ℝ} (hκ : 0 < κ)
  (σ : Fin m → Bool → ℤˣ)

/-- **The signed ends of the core** are its points in the signed ends of the bands. -/
theorem statedEnds_coreTangle_eq : (coreTangle h htr hh hκ σ).statedEnds =
    {e | (∃ z ∈ (coreTangle h htr hh hκ σ).support, z.proj = e.1) ∧
      e.1 ∈ Skein.bandEnds a σ e.2} := by
  rw [statedEnds_coreTangle, support_coreTangle]
  have i0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have key : ∀ (j : Fin m) (b : Bool) (s : ℝ) (l : ℤˣ), s ∈ Icc (-1 : ℝ) 1 → σ j b = l →
      (∃ x, ∃ t ∈ coreDom x, Sum.elim c a x (t, 0) = a j (endTime b, s)) →
      (a j (endTime b, s), l) ∈ range fun p : Fin m × Bool =>
        (a p.1 (endTime p.2, 0), σ p.1 p.2) := by
    rintro j b s l hs rfl ⟨x, t, ht, e⟩
    obtain ⟨-, rfl⟩ := (h.1.elim_eq_iff (k := x) (k' := .inr j) ht
      (Skein.MarkedBridge.endTime_mem_Icc b) i0 hs).1 e
    exact ⟨(j, b), rfl⟩
  ext ⟨y, l⟩
  constructor
  · rintro ⟨⟨j, b⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    refine ⟨⟨_, ⟨.inr j, endTime b, Skein.MarkedBridge.endTime_mem_Icc b, rfl⟩, rfl⟩, j, 0, i0, ?_⟩
    cases b
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
  · rintro ⟨⟨_, ⟨x, t, ht, rfl⟩, e⟩, j, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩
    · exact key j false s l hs hσ ⟨x, t, ht, e⟩
    · exact key j true s l hs hσ ⟨x, t, ht, e⟩

end Ends

variable [T2Space F]

/-- Tangles of bands which run along each other outside a closed set have cores with the same framed
points there. -/
theorem support_subset_of_runsAlong {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (htr : ∀ j b, (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0)
    (hh : ∀ x, ∀ t ∈ coreDom x, (core c a x t).2 ∈ Ioo (0 : ℝ) 1) {κ : ℝ} (hκ : 0 < κ)
    (σ : Fin m → Bool → ℤˣ)
    (h' : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a')
    (htr' : ∀ j b, (arcVelocity (fun t => a' j (t, 0)) (endTime b)).1 0 ≠ 0)
    (hh' : ∀ x, ∀ t ∈ coreDom x, (core c' a' x t).2 ∈ Ioo (0 : ℝ) 1)
    (σ' : Fin m' → Bool → ℤˣ) {K : Set (F × ℝ)} (hK : IsClosed K)
    (hrun : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∉ K →
      (core c a x s).1 ∉ (𝓡∂ 2).boundary F → RunsAlongAt c a c' a' x s)
    {z : FramedPoint F} (hz : z ∈ (coreTangle h htr hh hκ σ).support) (hzK : z.proj ∉ K) :
    z ∈ (coreTangle h' htr' hh' hκ σ').support := by
  have inner : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∉ K →
      (core c a x s).1 ∉ (𝓡∂ 2).boundary F → crossFrame κ (fun s' => Sum.elim c a x (s, s')) ∈
        (coreTangle h' htr' hh' hκ σ').support := by
    intro x s hs hsK hsb
    obtain ⟨x', s', hs', w, -, hev⟩ := hrun x s hs hsK hsb
    rw [support_coreTangle]
    refine ⟨x', s', interior_subset hs', crossFrame_congr_Icc (fun t ht => ?_) κ⟩
    simpa using hev.self_of_nhds t ht
  rw [support_coreTangle] at hz
  obtain ⟨x, t, ht, rfl⟩ := hz
  have hproj : core c a x t = Sum.elim c a x (t, 0) := by cases x <;> rfl
  by_cases hb : (core c a x t).1 ∈ (𝓡∂ 2).boundary F
  · have hb' := Skein.TangleStack.mem_boundary_prod_real_iff.2 hb
    cases x with
    | inl i =>
      exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h.1.1.2.2.2.2 i t 0 (by norm_num)) hb').elim
    | inr j =>
      have : T2Space (FramedPoint F) := t2Space_tangentBundle
      have hcl := (isCompact_support (coreTangle h' htr' hh' hκ σ')).isClosed
      have hs := ((coreTangle h htr hh hκ σ).isTangleBand.smooth j).continuousOn
      have hne : (𝓝[Ioo (0 : ℝ) 1] t).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (by rwa [closure_Ioo zero_ne_one])
      have hlim := (hs t ht).mono Ioo_subset_Icc_self
      refine hcl.mem_of_tendsto hlim ?_
      have hc : Tendsto (fun t => (crossFrame κ fun s => a j (t, s)).proj) (𝓝[Ioo 0 1] t)
          (𝓝 (crossFrame κ fun s => a j (t, s)).proj) :=
        ((FiberBundle.continuous_proj _ _).tendsto _).comp hlim
      filter_upwards [hc.eventually (hK.isOpen_compl.mem_nhds hzK), self_mem_nhdsWithin]
        with t' h1 h2
      refine inner (.inr j) t' (Ioo_subset_Icc_self h2) h1 fun hb => ?_
      have := (h.1.2.2.2.2.1 j (t', 0) ⟨Ioo_subset_Icc_self h2, by norm_num⟩).1
        (Skein.TangleStack.mem_boundary_prod_real_iff.2 hb)
      rcases this with h3 | h3
      exacts [h2.1.ne' h3, h2.2.ne h3]
  · exact inner x t ht (by rw [hproj]; exact hzK) hb

variable {ι : Type*} [Finite ι] {N M : ι → ℕ} {c : ∀ i, Fin (N i) → ℝ × ℝ → F × ℝ}
  {a : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ}

/-- **Cores of several tangles.**  Parametrised tangles with heights in the unit interval have the
same points outside a closed set `K` and run along each other there; they leave the boundary
transversally in `K`, where one of them has no ends.  Then their classes are represented by tangles
which consist in `K` of the middle lines of the bands, framed by `κ` times the velocities across
them, and have the same framed points outside `K`. -/
theorem exists_cores (i₀ : ι)
    (h : ∀ i, Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (c i) (a i))
    (hh : ∀ i x, ∀ t ∈ coreDom (n := N i) (m := M i) x,
      (core (c i) (a i) x t).2 ∈ Ioo (0 : ℝ) 1) {K : Set (F × ℝ)} (hK : IsClosed K)
    (hKb : ∀ p ∈ K, p ∈ Skein.bandSystemSet (c i₀) (a i₀) → p.1 ∉ (𝓡∂ 2).boundary F)
    (hsub : ∀ i, Skein.bandSystemSet (c i) (a i) \ K ⊆ Skein.bandSystemSet (c i₀) (a i₀))
    (hrun : ∀ i i' x, ∀ s ∈ coreDom (n := N i) (m := M i) x, core (c i) (a i) x s ∉ K →
      (core (c i) (a i) x s).1 ∉ (𝓡∂ 2).boundary F → RunsAlongAt (c i) (a i) (c i') (a i') x s)
    (htr : ∀ i j b, a i j (endTime b, 0) ∈ K →
      (arcVelocity (fun t => a i j (t, 0)) (endTime b)).1 0 ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (σ : ∀ i, Fin (M i) → Bool → ℤˣ) :
    ∃ α : ι → Canon.Skein.StatedTangle F,
      (∀ i, Represents (α i) (Skein.StatedTangle.ofParam (h i) (σ i))) ∧
      (∀ i z, z.proj ∈ K → (z ∈ (α i).support ↔ ∃ x, ∃ t ∈ coreDom (n := N i) (m := M i) x,
        crossFrame κ (fun s => Sum.elim (c i) (a i) x (t, s)) = z)) ∧
      (∀ i i' z, z ∈ (α i).support → z.proj ∉ K → z ∈ (α i').support) ∧
      ∀ i, (α i).statedEnds = {e | (∃ z ∈ (α i).support, z.proj = e.1) ∧
        e.1 ∈ Skein.bandEnds (a i) (σ i) e.2} := by
  obtain ⟨a', h', htr', hiso, hht, hin, hout⟩ := exists_endPush i₀ h hK hKb hsub hrun htr
  have hcore : ∀ (i : ι) (a : Fin (M i) → ℝ × ℝ → F × ℝ) (x : Fin (N i) ⊕ Fin (M i)) (t : ℝ),
      core (c i) a x t = Sum.elim (c i) a x (t, 0) := fun i a x t => by cases x <;> rfl
  have hh' : ∀ i x, ∀ t ∈ coreDom (n := N i) (m := M i) x,
      (core (c i) (a' i) x t).2 ∈ Ioo (0 : ℝ) 1 := by
    rintro i (k | j) t ht
    · exact hh i (.inl k) t ht
    · have := hh i (.inr j) t ht
      rwa [core_inr, ← (hht i j (t, 0) ⟨ht, by norm_num⟩).1] at this
  have hends : ∀ i, Skein.bandEnds (a' i) (σ i) = Skein.bandEnds (a i) (σ i) := by
    intro i
    funext l
    ext p
    refine exists_congr fun j => exists_congr fun s => and_congr_right fun hs => ?_
    rw [(hht i j (0, s) ⟨by norm_num, hs⟩).2 (.inl rfl),
      (hht i j (1, s) ⟨by norm_num, hs⟩).2 (.inr rfl)]
  refine ⟨fun i => coreTangle (h' i) (htr' i) (hh' i) hκ (σ i), fun i => ?_, fun i z hz => ?_,
    fun i i' z hz hzK => ?_, fun i => ?_⟩
  · exact (isThickening_coreTangle _ _ _ _ _).represents.congr (Quot.sound (hiso i (σ i))).symm
  · rw [support_coreTangle]
    refine exists_congr fun x => exists_congr fun t => and_congr_right fun ht => ?_
    constructor
    · rintro rfl
      exact crossFrame_congr_Icc (fun s hs => (hin i x t ht (.inr (by rwa [hcore])) s hs).symm) κ
    · rintro rfl
      exact crossFrame_congr_Icc (fun s hs => hin i x t ht (.inl (by rwa [hcore])) s hs) κ
  · exact support_subset_of_runsAlong _ _ _ hκ _ _ _ _ _ hK (hout i i') hz hzK
  · rw [statedEnds_coreTangle_eq, hends]

end Published3.Links.Tangles
