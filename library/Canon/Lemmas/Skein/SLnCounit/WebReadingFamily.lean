/-
Deformations of webs of the half-plane as families of readings.
-/
import Canon.Lemmas.Skein.SLnCounit.Openness
import Canon.Lemmas.Skein.SLnCounit.WebReading

/-!
# Deformations as families of readings

In a continuous family of webs of the half-plane the incidences of the ends of the edges and the
order of the heights on the wall stay the same when the vertices have at least two legs, so a
deformation is presented by a continuous family of readings of webs of one net.

## Main results

* `Skein.SLnCounit.net_fits_of_continuousOn`: the incidences are constant along a family.
* `Skein.SLnCounit.exists_family_presents`: a deformation gives a family of readings.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N : Net n}

/-- Near a parameter the ends on the wall stay there, coinciding ends stay coinciding, different
ends stay different, and different heights keep their order. -/
theorem eventually_incidence {nC nE : ℕ} (hn : 2 ≤ n)
    {c : ℝ → Fin nC → ℝ → HalfPlaneTangent} {e : ℝ → Fin nE → ℝ → HalfPlaneTangent}
    {K : Set ℝ} (hp : ∀ u ∈ K, IsWebParam n (c u) (e u))
    (he : ∀ x, ContinuousOn (fun u => (endFrame (e u) x).proj) K) {u₀ : ℝ} (hu₀ : u₀ ∈ K) :
    ∀ᶠ u in 𝓝[K] u₀, ∀ x y : Fin nE × Bool,
      ((endFrame (e u) x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔
          (endFrame (e u₀) x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ∧
        ((endFrame (e u) y).proj = (endFrame (e u) x).proj ↔
          (endFrame (e u₀) y).proj = (endFrame (e u₀) x).proj) ∧
        ((endFrame (e u₀) x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
          (endFrame (e u₀) y).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
          ((endFrame (e u) x).proj.2 < (endFrame (e u) y).proj.2 ↔
            (endFrame (e u₀) x).proj.2 < (endFrame (e u₀) y).proj.2)) := by
  have : T2Space (EuclideanHalfSpace 2 × ℝ) :=
    T2Space.of_injective_continuous injective_cubeCoord continuous_cubeCoord
  -- what is open persists
  have hne : ∀ᶠ u in 𝓝[K] u₀, ∀ x y, (endFrame (e u₀) y).proj ≠ (endFrame (e u₀) x).proj →
      (endFrame (e u) y).proj ≠ (endFrame (e u) x).proj :=
    eventually_all.2 fun x => eventually_all.2 fun y => by
      by_cases h : (endFrame (e u₀) y).proj = (endFrame (e u₀) x).proj
      · exact Eventually.of_forall fun u h' => absurd h h'
      · exact ((((he y).prodMk (he x)) u₀ hu₀).eventually_mem
          ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds h)).mono
            fun u hu _ => hu
  have hint : ∀ᶠ u in 𝓝[K] u₀, ∀ x,
      (endFrame (e u₀) x).proj.1 ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) →
        (endFrame (e u) x).proj.1 ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) :=
    eventually_all.2 fun x => by
      by_cases h : (endFrame (e u₀) x).proj.1 ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2)
      · exact (((continuous_fst.comp_continuousOn (he x)) u₀ hu₀).eventually_mem
          (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds h)).mono fun u hu _ => hu
      · exact Eventually.of_forall fun u h' => absurd h' h
  have hlt : ∀ᶠ u in 𝓝[K] u₀, ∀ x y,
      (endFrame (e u₀) x).proj.2 < (endFrame (e u₀) y).proj.2 →
        (endFrame (e u) x).proj.2 < (endFrame (e u) y).proj.2 :=
    eventually_all.2 fun x => eventually_all.2 fun y => by
      by_cases h : (endFrame (e u₀) x).proj.2 < (endFrame (e u₀) y).proj.2
      · exact ((((continuous_snd.comp_continuousOn (he x)).prodMk
          (continuous_snd.comp_continuousOn (he y))) u₀ hu₀).eventually_mem
            ((isOpen_lt continuous_fst continuous_snd).mem_nhds h)).mono fun u hu _ => hu
      · exact Eventually.of_forall fun u h' => absurd h' h
  filter_upwards [hne, hint, hlt, self_mem_nhdsWithin] with u hne hint hlt hu x y
  -- the class of an end at `u` lies in its class at `u₀`
  have hsub : ∀ x, {y | (endFrame (e u) y).proj = (endFrame (e u) x).proj} ⊆
      {y | (endFrame (e u₀) y).proj = (endFrame (e u₀) x).proj} :=
    fun x y hy => by_contra fun h => hne x y h hy
  -- on the wall the class is a single end
  have hone : ∀ x, (endFrame (e u₀) x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      {y | (endFrame (e u₀) y).proj = (endFrame (e u₀) x).proj} ⊆ {x} := fun x hx y hy =>
    IsWebParam.eq_of_height_eq (hp u₀ hu₀) (by rw [mem_ofPred_eq.mp hy]; exact hx) hx
      (congrArg Prod.snd (mem_ofPred_eq.mp hy))
  have hbd : ∀ x, (endFrame (e u₀) x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      (endFrame (e u) x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    intro x hx
    by_contra h
    have h1 := ((hp u hu).2.2.2.2.2.2.2 x ((mem_interior_halfPlane_iff _).2 h)).1
    have h2 := ncard_le_ncard ((hsub x).trans (hone x hx)) (finite_singleton x)
    rw [h1, ncard_singleton] at h2
    omega
  refine ⟨⟨fun h => by_contra fun h' =>
      (mem_interior_halfPlane_iff _).1 (hint x ((mem_interior_halfPlane_iff _).2 h')) h, hbd x⟩,
    ⟨fun h => hsub x h, fun h => ?_⟩, fun hx hy => ⟨fun h => ?_, hlt x y⟩⟩
  · by_cases hx : (endFrame (e u₀) x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)
    · rw [hone x hx h]
    · have h1 := ((hp u₀ hu₀).2.2.2.2.2.2.2 x ((mem_interior_halfPlane_iff _).2 hx)).1
      have h2 := ((hp u hu).2.2.2.2.2.2.2 x (hint x ((mem_interior_halfPlane_iff _).2 hx))).1
      exact (eq_of_subset_of_ncard_le (hsub x) (h1.trans h2.symm).le (toFinite _)).symm.le h
  · rcases lt_trichotomy (endFrame (e u₀) x).proj.2 (endFrame (e u₀) y).proj.2 with h' | h' | h'
    · exact h'
    · rw [IsWebParam.eq_of_height_eq (hp u₀ hu₀) hx hy h'] at h
      exact absurd h (lt_irrefl _)
    · exact absurd (hlt y x h') h.not_gt

/-- Whether a net fits depends only on the ends on the wall, the coincidences and the order of
the heights. -/
theorem Net.Fits.of_incidence {e e' : Fin N.edges → ℝ → HalfPlaneTangent} (h : N.Fits e)
    (hb : ∀ x, (endFrame e' x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔
      (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hq : ∀ x y, (endFrame e' y).proj = (endFrame e' x).proj ↔
      (endFrame e y).proj = (endFrame e x).proj)
    (hl : ∀ x y, (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      (endFrame e x).proj.2 < (endFrame e y).proj.2 →
        (endFrame e' x).proj.2 < (endFrame e' y).proj.2) : N.Fits e' where
  mem_boundary x i hx := (hb x).2 (h.mem_boundary x i hx)
  mem_interior x v hx := (mem_interior_halfPlane_iff _).2 fun h' =>
    (mem_interior_halfPlane_iff _).1 (h.mem_interior x v hx) ((hb x).1 h')
  vertex_iff x y v hx := (h.vertex_iff x y v hx).trans (hq x y).symm
  strictMono_height i j hij := hl _ _ (h.mem_boundary _ i ((N.attach_eq_inl _ _).2 rfl))
    (h.mem_boundary _ j ((N.attach_eq_inl _ _).2 rfl)) (h.strictMono_height hij)

/-- **The incidences are constant along a continuous family of webs.** -/
theorem net_fits_of_continuousOn {nC : ℕ} (hn : 2 ≤ n)
    {c : ℝ → Fin nC → ℝ → HalfPlaneTangent} {e : ℝ → Fin N.edges → ℝ → HalfPlaneTangent}
    {a b : ℝ} (hp : ∀ u ∈ Icc a b, IsWebParam n (c u) (e u))
    (he : ∀ x, ContinuousOn (fun u => (endFrame (e u) x).proj) (Icc a b)) {u₀ u : ℝ}
    (hu₀ : u₀ ∈ Icc a b) (hu : u ∈ Icc a b) (h : N.Fits (e u₀)) : N.Fits (e u) := by
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hloc : IsLocallyConstant fun v : Icc a b => N.Fits (e v) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
    have hev := eventually_incidence hn hp he v.2
    rw [← map_nhds_subtype_val, eventually_map] at hev
    filter_upwards [hev] with w hw
    refine propext ⟨fun hf => hf.of_incidence (fun x => (hw x x).1.symm)
      (fun x y => (hw x y).2.1.symm) (fun x y hx hy hxy => ((hw x y).2.2 ((hw x x).1.1 hx)
        ((hw y y).1.1 hy)).1 hxy),
      fun hf => hf.of_incidence (fun x => (hw x x).1) (fun x y => (hw x y).2.1)
        fun x y hx hy hxy => ((hw x y).2.2 hx hy).2 hxy⟩
  exact (iff_of_eq (hloc.apply_eq_of_preconnectedSpace ⟨u₀, hu₀⟩ ⟨u, hu⟩)).1 h

/-- The readings of a smooth family of circles and edges form a continuous family. -/
theorem isContinuousFamily_readingOf {c : ℝ → Fin N.loops → ℝ → HalfPlaneTangent}
    {e : ℝ → Fin N.edges → ℝ → HalfPlaneTangent}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => c p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
        ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1)) (K : Set ℝ) :
    Reading.IsContinuousFamily (fun u => readingOf N (c u) (e u)) K where
  loop i := ((continuous_fst.comp (continuous_cubeTangent.comp (hc i).2)).congr
    fun p => show (cubeTangent (c p.1 i p.2)).1 = cubeCoord (c p.1 i p.2).proj from rfl).continuousOn
  loopVel i := (continuousOn_cubeVelocity (F := fun u t => c u i t) uniqueDiffOn_univ
    (hc i).1.contMDiffOn).mono (prod_mono (subset_univ _) (subset_univ _))
  loopFraming i := (continuous_snd.comp (continuous_cubeTangent.comp (hc i).2)).continuousOn
  edge j := (((continuous_fst.comp continuous_cubeTangent).comp_continuousOn (he j).2).mono
    (prod_mono (subset_univ K) Subset.rfl)).congr
      fun p _ => show cubeCoord (e p.1 j p.2).proj = (cubeTangent (e p.1 j p.2)).1 from rfl
  edgeVel j := (continuousOn_cubeVelocity (F := fun u t => e u j t)
    (uniqueDiffOn_Icc zero_lt_one) (he j).1).mono (prod_mono (subset_univ _) Subset.rfl)
  edgeFraming j := ((continuous_snd.comp continuous_cubeTangent).comp_continuousOn (he j).2).mono
    (prod_mono (subset_univ _) Subset.rfl)

/-- The points of the ends along a smooth family of edges move continuously. -/
theorem continuousOn_endFrame_proj {nE : ℕ} {e : ℝ → Fin nE → ℝ → HalfPlaneTangent}
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1)) (x : Fin nE × Bool) :
    ContinuousOn (fun u => (endFrame (e u) x).proj) (Icc 0 1) :=
  (he x.1).continuousOn.comp (f := fun u : ℝ => (u, endTime x.2))
    (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨mem_univ _, endTime_mem_Icc _⟩

/-- **A deformation is presented by a continuous family of readings of webs.** -/
theorem exists_family_presents (hn : 2 ≤ n) {W W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (h : FramedWeb.Deformation W W') :
    ∃ (N : Net n) (γ : ℝ → Reading N) (σ : Fin N.ends → Fin n),
      Reading.IsContinuousFamily γ (Icc 0 1) ∧ (∀ u ∈ Icc (0 : ℝ) 1, (γ u).IsWeb) ∧
        (γ 0).Presents σ W ∧ (γ 1).Presents σ W' := by
  obtain ⟨nC, nE, c, e, s, hc, he, hp, hf, hv, hs, hf', hv', hs'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨V, E, att, fe, kind, h₁, h₂, h₃, hN⟩ := exists_net_fits (hp 0 h0)
  let N : Net n :=
    { loops := nC, edges := nE, vertices := V, ends := E, attach := att, freeEnd := fe,
      attach_eq_inl := h₁, kind := kind, side_eq := h₂, card_legs := h₃ }
  have hfit : ∀ u ∈ Icc (0 : ℝ) 1, N.Fits (e u) := fun u hu =>
    net_fits_of_continuousOn (N := N) hn hp (continuousOn_endFrame_proj fun j => (he j).1)
      h0 hu hN
  exact ⟨N, fun u => readingOf N (c u) (e u), fun i => s (fe i).1 (fe i).2,
    isContinuousFamily_readingOf (N := N) hc he _,
    fun u hu => (readingOf_reads N _ _).isWeb (hp u hu) (hfit u hu),
    ⟨c 0, e 0, s, hp 0 h0, hf, hv, hs, hN, readingOf_reads N _ _, fun _ => rfl⟩,
    ⟨c 1, e 1, s, hp 1 h1, hf', hv', hs', hfit 1 h1, readingOf_reads N _ _, fun _ => rfl⟩⟩

end Skein.SLnCounit

end
