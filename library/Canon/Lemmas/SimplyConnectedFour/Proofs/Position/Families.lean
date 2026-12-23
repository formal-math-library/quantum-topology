/-
Two families of spheres in a four-manifold made to cross along fibres.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Position.Crossed
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Classify
import Canon.Lemmas.SimplyConnectedFour.Position.CrossedPlanes

/-!
# Two families of spheres in crossed position

Given two finite families of sphere tubes with disjoint cores in each, an ambient isotopy with
support in an open set holding the cores makes every sphere of the second family cross every
sphere of the first along fibres, finitely often.  Near a crossing the two unions of cores are
then the axes of a chart.

## Main results

* `SimplyConnectedFour.exists_isotopy_transverse_families`: the families are made transverse.
* `SimplyConnectedFour.exists_isotopy_straight_families`: transverse families are straightened
  without a change of the crossings.
* `SimplyConnectedFour.exists_isotopy_crossed_families`: the families are made to cross along
  fibres.
* `SimplyConnectedFour.exists_isCrossChart_of_isCrossed`: the chart at a crossing.
-/

open Set Function Filter Topology Metric HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {M : ClosedFour} {ι κ : Type*} {F : ι → SphereModel → M.carrier}
  {G : κ → SphereModel → M.carrier}

/-- A map which keeps `C` and fixes the rest of `K` does not change what `K` has off `C`. -/
private theorem image_inter_of_fixed {α : Type*} {f : α → α} {K C S : Set α}
    (hfix : ∀ x ∈ K, x ∉ C → f x = x) (hmaps : ∀ x ∈ K, x ∈ C → f x ∈ C) (hS : Disjoint S C) :
    f '' K ∩ S = K ∩ S := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxC : x ∉ C := fun h => disjoint_left.1 hS hy (hmaps x hx h)
    exact ⟨(hfix x hx hxC).symm ▸ hx, hy⟩
  · rintro ⟨hy, hy'⟩
    exact ⟨⟨y, hy, hfix y hy (disjoint_left.1 hS hy')⟩, hy'⟩

/-- The constant isotopy. -/
private theorem isAmbientIsotopy_refl (U : Set M.carrier) :
    IsAmbientIsotopy M U fun _ => Diffeomorph.refl (𝓡∂ 4) M.carrier ∞ :=
  ⟨contMDiff_snd, fun _ => rfl, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩

/-- **The families are made transverse**: an ambient isotopy with support near the cores of the
first family makes the second family transverse to each of them. -/
theorem exists_isotopy_transverse_families [Finite ι] [Finite κ]
    (hF : ∀ i, IsSphereTube M (F i)) (hG : ∀ j, IsSphereTube M (G j))
    (hFd : Pairwise (Disjoint on fun i => sphereCore (F i))) {O : Set M.carrier} (hO : IsOpen O)
    (hFO : ∀ i, sphereCore (F i) ⊆ O) :
    ∃ Φ, IsAmbientIsotopy M O Φ ∧ ∀ i j, ∀ q : S2, Φ 1 (G j (q, 0)) ∈ sphereCore (F i) →
      IsTransverseAt (F i) (Φ 1 ∘ G j) q := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ t : Finset ι, ∃ Φ, IsAmbientIsotopy M O Φ ∧ ∀ i ∈ t, ∀ j, ∀ q : S2,
      Φ 1 (G j (q, 0)) ∈ sphereCore (F i) → IsTransverseAt (F i) (Φ 1 ∘ G j) q by
    obtain ⟨Φ, hΦ, h⟩ := this Finset.univ
    exact ⟨Φ, hΦ, fun i => h i (Finset.mem_univ i)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨_, isAmbientIsotopy_refl O, by simp⟩
  | @insert i₀ t hi₀ ih =>
    obtain ⟨Φ, hΦ, htr⟩ := ih
    have hG' : ∀ j, IsSphereTube M (Φ 1 ∘ G j) := fun j => (hG j).map _ (hΦ.preserves 1)
    set U : Set M.carrier := O \ ⋃ i : {i // i ≠ i₀}, sphereCore (F i)
    have hU : IsOpen U := hO.sdiff (isClosed_iUnion_of_finite fun i => (hF i).isClosed_core)
    have hFU : sphereCore (F i₀) ⊆ U := fun y hy => ⟨hFO i₀ hy, fun h => by
      obtain ⟨⟨i, hi⟩, hyi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hFd hi) hyi hy⟩
    obtain ⟨Ψ, hΨ, htr'⟩ := exists_isotopy_transverse (hF i₀) hG' hU hFU
    refine ⟨_, hΦ.trans (hΨ.mono sdiff_subset), fun i hi j q hq => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hit
    · exact htr' j q hq
    obtain ⟨C, hC, hCU, hfix⟩ := hΨ.support
    have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hit)
    have hq' : Ψ 1 (Φ 1 (G j (q, 0))) ∈ sphereCore (F i) := hq
    have hnC : Ψ 1 (Φ 1 (G j (q, 0))) ∉ C := fun h =>
      (hCU h).2 (mem_iUnion.2 ⟨⟨i, hne⟩, hq'⟩)
    have hfix' : Ψ 1 (Φ 1 (G j (q, 0))) = Φ 1 (G j (q, 0)) :=
      (Ψ 1).injective (hfix 1 _ hnC)
    have h := htr i hit j q (hfix' ▸ hq')
    have hqC : (Φ 1 ∘ G j) (q, 0) ∉ C := by
      show Φ 1 (G j (q, 0)) ∉ C
      rwa [← hfix']
    have hev : (fun x : S2 => (sphereCoords (F i) (((Φ 1).trans (Ψ 1) ∘ G j) (x, 0))).2) =ᶠ[𝓝 q]
        fun x : S2 => (sphereCoords (F i) ((Φ 1 ∘ G j) (x, 0))).2 :=
      eventually_of_mem ((hC.isClosed.isOpen_compl.preimage
        (hG' j).contMDiff_core.continuous).mem_nhds hqC)
        fun x hx => congrArg (fun y => (sphereCoords (F i) y).2) (hfix 1 _ hx)
    unfold IsTransverseAt at h ⊢
    rwa [hev.mfderiv_eq]

/-- Finitely many crossings of transverse families are straightened one after the other. -/
private theorem exists_straight [Finite ι] [Finite κ]
    (hF : ∀ i, IsSphereTube M (F i)) (hG : ∀ j, IsSphereTube M (G j))
    (hFd : Pairwise (Disjoint on fun i => sphereCore (F i)))
    (hGd : Pairwise (Disjoint on fun j => sphereCore (G j)))
    (htr : ∀ i j, ∀ q : S2, G j (q, 0) ∈ sphereCore (F i) → IsTransverseAt (F i) (G j) q)
    {O : Set M.carrier} (hO : IsOpen O) (hGO : ∀ j, sphereCore (G j) ⊆ O) (t : Finset (κ × S2))
    (ht : ∀ z ∈ t, ∃ i, G z.1 (z.2, 0) ∈ sphereCore (F i)) :
    ∃ Φ, IsAmbientIsotopy M O Φ ∧
      (∀ i j, sphereCore (Φ 1 ∘ G j) ∩ sphereCore (F i) = sphereCore (G j) ∩ sphereCore (F i)) ∧
      ∀ i j, ∀ q : S2, G j (q, 0) ∈ sphereCore (F i) → Φ 1 (G j (q, 0)) = G j (q, 0) ∧
        ((j, q) ∈ t → ∀ p : S2, F i (p, 0) = G j (q, 0) → ∃ U, IsOpen U ∧ F i (p, 0) ∈ U ∧
          sphereCore (Φ 1 ∘ G j) ∩ U = F i '' ({p} ×ˢ univ) ∩ U) ∧
        ((j, q) ∉ t → IsTransverseAt (F i) (Φ 1 ∘ G j) q) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨_, isAmbientIsotopy_refl O, fun _ _ => rfl,
      fun i j q hq => ⟨rfl, by simp, fun _ => htr i j q hq⟩⟩
  | @insert z₀ t hz₀ ih =>
    obtain ⟨j₀, q₀⟩ := z₀
    obtain ⟨Φ, hΦ, hS, hcr⟩ := ih fun z hz => ht z (Finset.mem_insert_of_mem hz)
    obtain ⟨i₀, h₀⟩ := ht (j₀, q₀) (Finset.mem_insert_self _ t)
    obtain ⟨hfix₀, -, htr₀⟩ := hcr i₀ j₀ q₀ h₀
    obtain ⟨⟨p₀, w⟩, hw, hp₀⟩ := h₀
    obtain rfl : w = 0 := hw
    have hG' : ∀ j, IsSphereTube M (Φ 1 ∘ G j) := fun j => (hG j).map _ (hΦ.preserves 1)
    -- what is to stay: the other cores and the other crossings
    set A : Set M.carrier := ⋃ j : {j // j ≠ j₀}, sphereCore (Φ 1 ∘ G j)
    set B : Set M.carrier := ⋃ i : {i // i ≠ i₀}, sphereCore (F i)
    set P : Set M.carrier := (fun q : S2 => G j₀ (q, 0)) ''
      ({q : S2 | G j₀ (q, 0) ∈ sphereCore (F i₀)} \ {q₀})
    have hA : IsClosed A := isClosed_iUnion_of_finite fun j => (hG' j).isClosed_core
    have hB : IsClosed B := isClosed_iUnion_of_finite fun i => (hF i).isClosed_core
    have hP : P.Finite := (finite_crossings (hF i₀) (hG j₀) (htr i₀ j₀)).sdiff.image _
    have hGOA : sphereCore (Φ 1 ∘ G j₀) ⊆ O \ A := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨by_contra fun h => h ?_, fun h => ?_⟩
      · rw [Function.comp_apply, show Φ 1 (G j₀ x) = G j₀ x from
          (Φ 1).injective (hΦ.apply_of_notMem 1 h)]
        exact hGO j₀ ⟨x, hx, rfl⟩
      · obtain ⟨⟨j, hj⟩, y, hy, hye⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hGd hj) ⟨y, hy, rfl⟩ ⟨x, hx, ((Φ 1).injective hye).symm⟩
    have hpO : F i₀ (p₀, 0) ∈ (O \ A) \ (B ∪ P) := by
      refine ⟨hp₀ ▸ hfix₀ ▸ hGOA ⟨(q₀, 0), rfl, rfl⟩, ?_⟩
      rintro (h | ⟨q, ⟨-, hne⟩, hqe⟩)
      · obtain ⟨⟨i, hi⟩, hy⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hFd hi) hy ⟨(p₀, 0), rfl, rfl⟩
      · exact hne ((hG j₀).injective_core (hqe.trans hp₀))
    obtain ⟨Ψ, C, hΨ, hC, hCO, hfix, hmaps, hq₀fix, hcore, hU⟩ :=
      exists_isotopy_fibre (hF i₀) (hG' j₀) (p := p₀) (q := q₀) (hp₀.trans hfix₀.symm)
        (htr₀ hz₀) ((hO.sdiff hA).sdiff (hB.union hP.isClosed)) hpO (hO.sdiff hA) hGOA
    -- every sphere is fixed off `C`, which is kept
    have hfixA : ∀ j, ∀ x ∈ sphereCore (Φ 1 ∘ G j), x ∉ C → Ψ 1 x = x := by
      intro j x hx hxC
      by_cases hj : j = j₀
      · subst hj
        obtain ⟨⟨u, v⟩, hv, rfl⟩ := hx
        obtain rfl : v = 0 := hv
        exact hfix u hxC
      · refine hΨ.apply_of_notMem 1 ?_
        have hxA : x ∈ A := mem_iUnion.2 ⟨⟨j, hj⟩, hx⟩
        rintro (h | h)
        exacts [h.2 hxA, h.1.2 hxA]
    have hmapsA : ∀ j, ∀ x ∈ sphereCore (Φ 1 ∘ G j), x ∈ C → Ψ 1 x ∈ C := by
      intro j x hx hxC
      by_cases hj : j = j₀
      · subst hj
        obtain ⟨⟨u, v⟩, hv, rfl⟩ := hx
        obtain rfl : v = 0 := hv
        exact hmaps u hxC
      · exact absurd (mem_iUnion.2 ⟨⟨j, hj⟩, hx⟩) (hCO hxC).1.2
    have hΨO : IsAmbientIsotopy M O Ψ :=
      hΨ.mono (union_subset sdiff_subset (sdiff_subset.trans sdiff_subset))
    have himage : ∀ j, sphereCore (((Φ 1).trans (Ψ 1)) ∘ G j) =
        Ψ 1 '' sphereCore (Φ 1 ∘ G j) := fun j => sphereCore_comp (Φ 1 ∘ G j) (Ψ 1)
    refine ⟨_, hΦ.trans hΨO, fun i j => ?_, fun i j q hqS => ?_⟩
    · rw [← hS i j, himage]
      by_cases hij : i = i₀ ∧ j = j₀
      · obtain ⟨rfl, rfl⟩ := hij
        rw [← himage]
        exact hcore
      by_cases hi : i = i₀
      · subst hi
        have hj : j ≠ j₀ := fun h => hij ⟨rfl, h⟩
        rw [image_congr fun x hx => hfixA j x hx fun h =>
          (hCO h).1.2 (mem_iUnion.2 ⟨⟨j, hj⟩, hx⟩), image_id']
      · exact image_inter_of_fixed (hfixA j) (hmapsA j) (disjoint_left.2 fun y hy hyC =>
          (hCO hyC).2 (Or.inl (mem_iUnion.2 ⟨⟨i, hi⟩, hy⟩)))
    obtain ⟨hqfix, hst, htrq⟩ := hcr i j q hqS
    by_cases hz : (j, q) = (j₀, q₀)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hz
      refine ⟨hq₀fix.trans hfix₀, fun _ p hp => ?_, fun h => absurd (Finset.mem_insert_self _ t) h⟩
      obtain rfl : i = i₀ := by
        by_contra hne
        exact disjoint_left.1 (hFd hne) hqS ⟨(p₀, 0), rfl, hp₀⟩
      obtain rfl : p = p₀ := (hF i).injective_core (hp.trans hp₀.symm)
      exact hU
    have hqC : G j (q, 0) ∉ C := by
      intro h
      by_cases hj : j = j₀
      · subst hj
        by_cases hi : i = i₀
        · subst hi
          exact (hCO h).2 (Or.inr ⟨q, ⟨hqS, fun e => hz (Prod.ext rfl e)⟩, rfl⟩)
        · exact (hCO h).2 (Or.inl (mem_iUnion.2 ⟨⟨i, hi⟩, hqS⟩))
      · exact (hCO h).1.2 (mem_iUnion.2 ⟨⟨j, hj⟩, (q, 0), rfl, hqfix⟩)
    have hmem : G j (q, 0) ∈ sphereCore (Φ 1 ∘ G j) := ⟨(q, 0), rfl, hqfix⟩
    refine ⟨?_, fun hqt p hp => ?_, fun hqt => ?_⟩
    · show Ψ 1 (Φ 1 (G j (q, 0))) = G j (q, 0)
      rw [hqfix]
      exact hfixA j _ hmem hqC
    · obtain ⟨U, hU', hpU, hUe⟩ := hst ((Finset.mem_insert.1 hqt).resolve_left hz) p hp
      refine ⟨U \ C, hU'.sdiff hC, ⟨hpU, hp ▸ hqC⟩, ?_⟩
      rw [himage, image_inter_of_fixed (hfixA j) (hmapsA j) disjoint_sdiff_left,
        ← inter_sdiff_assoc, hUe, inter_sdiff_assoc]
    · have h := htrq fun h => hqt (Finset.mem_insert_of_mem h)
      have hev : (fun x : S2 => (sphereCoords (F i) (((Φ 1).trans (Ψ 1) ∘ G j) (x, 0))).2)
          =ᶠ[𝓝 q] fun x : S2 => (sphereCoords (F i) ((Φ 1 ∘ G j) (x, 0))).2 :=
        eventually_of_mem ((hC.isOpen_compl.preimage (hG' j).contMDiff_core.continuous).mem_nhds
          (show Φ 1 (G j (q, 0)) ∉ C from hqfix.symm ▸ hqC))
          fun x hx => congrArg (fun y => (sphereCoords (F i) y).2)
            (hfixA j _ ⟨(x, 0), rfl, rfl⟩ hx)
      unfold IsTransverseAt at h ⊢
      rwa [hev.mfderiv_eq]

/-- **Transverse families are straightened**: an ambient isotopy with support in any open set
holding the second family makes it cross the first along fibres, in the same points. -/
theorem exists_isotopy_straight_families [Finite ι] [Finite κ]
    (hF : ∀ i, IsSphereTube M (F i)) (hG : ∀ j, IsSphereTube M (G j))
    (hFd : Pairwise (Disjoint on fun i => sphereCore (F i)))
    (hGd : Pairwise (Disjoint on fun j => sphereCore (G j)))
    (htr : ∀ i j, ∀ q : S2, G j (q, 0) ∈ sphereCore (F i) → IsTransverseAt (F i) (G j) q)
    {O : Set M.carrier} (hO : IsOpen O) (hGO : ∀ j, sphereCore (G j) ⊆ O) :
    ∃ Φ, IsAmbientIsotopy M O Φ ∧
      (∀ i j, sphereCore (Φ 1 ∘ G j) ∩ sphereCore (F i) = sphereCore (G j) ∩ sphereCore (F i)) ∧
      ∀ i j, ∃ s, IsCrossed (F i) (Φ 1 ∘ G j) s := by
  classical
  have hfin : {z : κ × S2 | ∃ i, G z.1 (z.2, 0) ∈ sphereCore (F i)}.Finite := by
    refine (finite_iUnion fun i => finite_iUnion fun j =>
      ((finite_crossings (hF i) (hG j) (htr i j)).image (Prod.mk j))).subset ?_
    rintro ⟨j, q⟩ ⟨i, h⟩
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, q, h, rfl⟩⟩
  obtain ⟨Φ, hΦ, hS, hcr⟩ :=
    exists_straight hF hG hFd hGd htr hO hGO hfin.toFinset fun z hz => hfin.mem_toFinset.1 hz
  refine ⟨Φ, hΦ, hS, fun i j => ?_⟩
  have hQ := finite_crossings (hF i) (hG j) (htr i j)
  refine ⟨hQ.toFinset.image fun q => (sphereCoords (F i) (G j (q, 0))).1, ?_, fun p hp => ?_⟩
  · rw [inter_comm, hS, Finset.coe_image, Set.Finite.coe_toFinset]
    ext y
    constructor
    · rintro ⟨⟨⟨x, v⟩, hv, rfl⟩, hy⟩
      obtain rfl : v = 0 := hv
      exact ⟨_, mem_image_of_mem _ (show x ∈ {q : S2 | G j (q, 0) ∈ sphereCore (F i)} from hy),
        (hF i).apply_foot hy⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨(x, 0), rfl, ((hF i).apply_foot hx).symm⟩, ⟨_, rfl, rfl⟩⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have hqS := hQ.mem_toFinset.1 hq
    exact (hcr i j q hqS).2.1 (hfin.mem_toFinset.2 ⟨i, hqS⟩) _ ((hF i).apply_foot hqS)

/-- **Crossed position of two families**: an ambient isotopy with support in an open set holding
all cores makes every sphere of the second family cross every sphere of the first along fibres,
finitely often. -/
theorem exists_isotopy_crossed_families [Finite ι] [Finite κ]
    (hF : ∀ i, IsSphereTube M (F i)) (hG : ∀ j, IsSphereTube M (G j))
    (hFd : Pairwise (Disjoint on fun i => sphereCore (F i)))
    (hGd : Pairwise (Disjoint on fun j => sphereCore (G j))) {O : Set M.carrier} (hO : IsOpen O)
    (hFO : ∀ i, sphereCore (F i) ⊆ O) (hGO : ∀ j, sphereCore (G j) ⊆ O) :
    ∃ Φ, IsAmbientIsotopy M O Φ ∧ ∀ i j, ∃ s, IsCrossed (F i) (Φ 1 ∘ G j) s := by
  obtain ⟨Φ, hΦ, htr⟩ := exists_isotopy_transverse_families hF hG hFd hO hFO
  have hG' : ∀ j, IsSphereTube M (Φ 1 ∘ G j) := fun j => (hG j).map _ (hΦ.preserves 1)
  obtain ⟨Ψ, hΨ, -, hcr⟩ := exists_isotopy_straight_families hF hG' hFd
    (fun j j' h => by
      show Disjoint (sphereCore (Φ 1 ∘ G j)) (sphereCore (Φ 1 ∘ G j'))
      rw [sphereCore_comp, sphereCore_comp]
      exact (disjoint_image_iff (Φ 1).injective).2 (hGd h))
    htr hO fun j => by
      rintro _ ⟨x, hx, rfl⟩
      by_contra h
      rw [Function.comp_apply] at h
      exact h ((show Φ 1 (G j x) = G j x from (Φ 1).injective (hΦ.apply_of_notMem 1 h)).symm ▸
        hGO j ⟨x, hx, rfl⟩)
  exact ⟨_, hΦ.trans hΨ, hcr⟩

/-- The plane onto an open disc, the origin going to the centre. -/
private theorem exists_disc (c : R2) {r : ℝ} (hr : 0 < r) :
    ∃ d : ℂ → R2, IsOpenEmbedding d ∧ range d = ball c r ∧ d 0 = c := by
  refine ⟨OpenPartialHomeomorph.univBall c r ∘ Complex.orthonormalBasisOneI.repr, ?_, ?_, by
    rw [Function.comp_apply, map_zero, OpenPartialHomeomorph.univBall_apply_zero]⟩
  · exact (OpenPartialHomeomorph.isOpenEmbedding _
      (OpenPartialHomeomorph.univBall_source c r)).comp
        Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding
  · rw [range_comp, Complex.orthonormalBasisOneI.repr.surjective.range_eq,
      ← OpenPartialHomeomorph.univBall_source c r, OpenPartialHomeomorph.image_source_eq_target,
      OpenPartialHomeomorph.univBall_target c hr]

/-- **The chart at a crossing**: where families crossed along fibres meet, coordinates of a tube
of the first make its cores and those of the second the two axes, inside any neighbourhood. -/
theorem exists_isCrossChart_of_isCrossed [Finite ι] [Finite κ]
    (hF : ∀ i, IsSphereTube M (F i)) (hG : ∀ j, IsSphereTube M (G j))
    (hFd : Pairwise (Disjoint on fun i => sphereCore (F i)))
    (hGd : Pairwise (Disjoint on fun j => sphereCore (G j)))
    (hcr : ∀ i j, ∃ s, IsCrossed (F i) (G j) s) {i : ι} {j : κ} {p : S2}
    (hp : F i (p, 0) ∈ sphereCore (G j)) {V : Set M.carrier} (hV : IsOpen V)
    (hpV : F i (p, 0) ∈ V) :
    ∃ (σ : ℂ → S2) (τ : ℂ → R2), IsOpenEmbedding σ ∧ IsOpenEmbedding τ ∧ σ 0 = p ∧ τ 0 = 0 ∧
      IsCrossChart (⋃ i, sphereCore (F i)) (⋃ j, sphereCore (G j))
        (fun z => F i (σ z.2, τ z.1)) ∧ ∀ z : ℂ × ℂ, F i (σ z.2, τ z.1) ∈ V := by
  obtain ⟨s, hs, hloc⟩ := hcr i j
  have hps : p ∈ s := by
    obtain ⟨p', hp', he⟩ := hs.subset ⟨⟨(p, 0), rfl, rfl⟩, hp⟩
    exact (hF i).injective_core he ▸ hp'
  obtain ⟨U, hU, hpU, hUe⟩ := hloc p hps
  set V' : Set M.carrier := (V ∩ U) \
    ((⋃ i' : {i' // i' ≠ i}, sphereCore (F i')) ∪ ⋃ j' : {j' // j' ≠ j}, sphereCore (G j'))
  have hV' : IsOpen V' := (hV.inter hU).sdiff
    ((isClosed_iUnion_of_finite fun i' : {i' // i' ≠ i} => (hF i').isClosed_core).union
      (isClosed_iUnion_of_finite fun j' : {j' // j' ≠ j} => (hG j').isClosed_core))
  have hpV' : F i (p, 0) ∈ V' := by
    refine ⟨⟨hpV, hpU⟩, ?_⟩
    rintro (h | h)
    · obtain ⟨⟨i', hi⟩, hy⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hFd hi) hy ⟨(p, 0), rfl, rfl⟩
    · obtain ⟨⟨j', hj⟩, hy⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hGd hj) hy hp
  have hsrc := mem_chart_source R2 p
  generalize chartAt R2 p = χ at hsrc
  have hW : IsOpen (χ.source ×ˢ (univ : Set R2) ∩ F i ⁻¹' V') :=
    (χ.open_source.prod isOpen_univ).inter (hV'.preimage (hF i).isOpenEmbedding.continuous)
  obtain ⟨A, B, hA, hB, hpA, h0B, hAB⟩ := isOpen_prod_iff.1 hW p 0 ⟨⟨hsrc, mem_univ _⟩, hpV'⟩
  obtain ⟨r, hr, hrA⟩ := nhds_basis_ball.mem_iff.1
    ((χ.isOpen_inter_preimage_symm hA).mem_nhds
      (show χ p ∈ χ.target ∩ χ.symm ⁻¹' A from
        ⟨χ.map_source hsrc, show χ.symm (χ p) ∈ A by rwa [χ.left_inv hsrc]⟩))
  obtain ⟨r', hr', hrB⟩ := nhds_basis_ball.mem_iff.1 (hB.mem_nhds h0B)
  obtain ⟨d, hd, hdr, hd0⟩ := exists_disc (χ p) hr
  obtain ⟨τ, hτ, hτr, hτ0⟩ := exists_disc (0 : R2) hr'
  have hdt : ∀ w, d w ∈ χ.target ∩ χ.symm ⁻¹' A := fun w => hrA (hdr ▸ mem_range_self w)
  have hσ : IsOpenEmbedding fun w => χ.symm (d w) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (χ.continuousOn_symm.comp_continuous hd.continuous fun w => (hdt w).1)
      (fun a b h => hd.injective (χ.symm.injOn (hdt a).1 (hdt b).1 h)) fun S hS => ?_
    rw [show (fun w => χ.symm (d w)) '' S = χ.symm '' (d '' S) from image_comp χ.symm d S]
    exact χ.symm.isOpen_image_of_subset_source (hd.isOpenMap S hS)
      (image_subset_iff.2 fun w _ => (hdt w).1)
  have hσ0 : χ.symm (d 0) = p := by rw [hd0, χ.left_inv hsrc]
  have hin : ∀ z : ℂ × ℂ, F i (χ.symm (d z.2), τ z.1) ∈ V' := fun z =>
    (hAB (mk_mem_prod (hdt z.2).2 (hrB (hτr ▸ mem_range_self z.1)))).2
  refine ⟨_, τ, hσ, hτ, hσ0, hτ0, ⟨?_, fun z => ?_, fun z => ?_⟩, fun z => (hin z).1.1⟩
  · exact ((hF i).isOpenEmbedding.comp (hσ.prodMap hτ)).comp
      (Homeomorph.prodComm ℂ ℂ).isOpenEmbedding
  · constructor
    · intro h
      obtain ⟨i', hi'⟩ := mem_iUnion.1 h
      by_cases he : i' = i
      · subst he
        exact hτ.injective (((hF i').mem_core_iff.1 hi').trans hτ0.symm)
      · exact absurd (Or.inl (mem_iUnion.2 ⟨⟨i', he⟩, hi'⟩)) (hin z).2
    · intro h
      exact mem_iUnion.2 ⟨i, (hF i).mem_core_iff.2 (h ▸ hτ0)⟩
  · constructor
    · intro h
      obtain ⟨j', hj'⟩ := mem_iUnion.1 h
      by_cases he : j' = j
      · subst he
        obtain ⟨⟨u, v⟩, ⟨hu, -⟩, huv⟩ := (hUe.subset ⟨hj', (hin z).1.2⟩).1
        have h1 := (Prod.ext_iff.1 ((hF i).injective huv)).1
        exact hσ.injective ((h1.symm.trans hu).trans hσ0.symm)
      · exact absurd (Or.inr (mem_iUnion.2 ⟨⟨j', he⟩, hj'⟩)) (hin z).2
    · intro h
      refine mem_iUnion.2 ⟨j, (hUe.symm.subset ⟨⟨(χ.symm (d z.2), τ z.1), ⟨?_, mem_univ _⟩, rfl⟩,
        (hin z).1.2⟩).1⟩
      rw [h, hσ0]
      exact rfl

end SimplyConnectedFour
