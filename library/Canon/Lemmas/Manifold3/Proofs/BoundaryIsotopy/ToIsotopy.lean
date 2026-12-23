/-
Boundary-parallel surfaces can be isotoped into the boundary.
-/
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.Filling
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.PinchedProduct
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.RimFlowExists
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.RimGerm
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.Side
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.Universe

/-!
# Boundary-parallel surfaces are isotopic into the boundary

An embedded product region between a properly embedded surface and the boundary of a 3-manifold
gives a smooth isotopy that moves the surface into the boundary.

Route: a flow across the surface and the boundary gives the isotopy near the sides of the product
region, and the region is filled by a parametrisation that is a local diffeomorphism inside.

## Main results

* `Manifold3.exists_isotopy_of_isBoundaryParallel`
-/

open Function Set Topology
open scoped Manifold ContDiff

namespace Manifold3

/-- The pinched product, its upper face moved by the end of an isotopy that fixes the boundary. -/
theorem exists_pinchedProduct_comp {S : Type*} [TopologicalSpace S] {B : Set S} {g : S ≃ₜ S}
    (hg : Canon.IsIsotopicToIdRel B g) {p : unitInterval × S → S × unitInterval}
    (hp : Continuous p) (hps : Surjective p) (hp0 : ∀ x, p (0, x) = (x, 0))
    (hpi : ∀ u v, p u = p v ↔ u.2 = v.2 ∧ (u.2 ∈ B ∨ u.1 = v.1))
    (hpb : ∀ u, (p u).1 ∈ B ∨ (p u).2 = 0 ∨ (p u).2 = 1 ↔ u.2 ∈ B ∨ u.1 = 0 ∨ u.1 = 1) :
    ∃ q : unitInterval × S → S × unitInterval, Continuous q ∧ Surjective q ∧
      (∀ x, q (0, x) = (x, 0)) ∧ (∀ x, q (1, x) = p (1, g x)) ∧
      (∀ u v, q u = q v ↔ u.2 = v.2 ∧ (u.2 ∈ B ∨ u.1 = v.1)) ∧
      ∀ u, (q u).1 ∈ B ∨ (q u).2 = 0 ∨ (q u).2 = 1 ↔ u.2 ∈ B ∨ u.1 = 0 ∨ u.1 = 1 := by
  obtain ⟨H, hH, hH0, hH1, hHB⟩ := hg
  have hHe : ∀ {u}, (H u).2 ∈ B ∨ u.2 ∈ B → H u = u := fun {u} h => h.elim (fun h =>
    have e : H u = (u.1, (H u).2) := Prod.ext (hH u) rfl
    H.injective ((congrArg H e).trans ((hHB _ _ h).trans e.symm))) fun h => hHB _ _ h
  have hb : ∀ u, (H u).2 ∈ B ↔ u.2 ∈ B := fun u =>
    ⟨fun h => hHe (.inl h) ▸ h, fun h => (hHe (.inr h)).symm ▸ h⟩
  refine ⟨p ∘ H, hp.comp H.continuous, hps.comp H.surjective, fun x => ?_, fun x => ?_,
    fun u v => ?_, fun u => ?_⟩
  · exact (congrArg p (hH0 x)).trans (hp0 x)
  · exact congrArg p (hH1 x)
  · refine (hpi _ _).trans ?_
    rw [hb, hH, hH]
    by_cases hu : u.2 ∈ B
    · simp only [hu, true_or, and_true]
      rw [hHe (.inr hu)]
      exact ⟨fun h => by rwa [hHe (.inl (h ▸ hu))] at h, fun h => by rwa [hHe (.inr (h ▸ hu))]⟩
    · simp only [hu, false_or]
      exact ⟨fun h => ⟨congrArg Prod.snd (H.injective (Prod.ext ((hH u).trans
        (h.2.trans (hH v).symm)) h.1)), h.2⟩, fun h => ⟨by rw [Prod.ext h.2 h.1], h.2⟩⟩
  · exact (hpb (H u)).trans (by rw [hb, hH])

/-- A map of `[0, 1] × S` that is a local diffeomorphism inside and follows a family of immersions
near its sides is a family of immersions. -/
theorem contMDiffOn_and_injective_mfderiv {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {E F : ℝ × S → M} {O : Set (ℝ × S)} (hO : IsOpen O)
    (hOb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ (𝓡∂ 2).boundary S ∨ t = 0 ∨ t = 1 → (t, x) ∈ O)
    (hE : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ E (O ∩ Icc 0 1 ×ˢ univ))
    (hEm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ (𝓡∂ 2).boundary S ∨ t = 0 ∨ t = 1 →
      Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (fun x => E (t, x)) x))
    (hFE : ∀ p ∈ O, p.1 ∈ Icc (0 : ℝ) 1 → F p = E p)
    (hF : ∀ p : ℝ × S, p.1 ∈ Ioo (0 : ℝ) 1 → p.2 ∉ (𝓡∂ 2).boundary S →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ F p) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ F (Icc 0 1 ×ˢ univ) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (fun x => F (t, x)) x) := by
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x ∈ (𝓡∂ 2).boundary S ∨ t = 0 ∨ t = 1) ∨
      t ∈ Ioo (0 : ℝ) 1 ∧ x ∉ (𝓡∂ 2).boundary S := fun t ht x => by
    by_cases h : x ∈ (𝓡∂ 2).boundary S ∨ t = 0 ∨ t = 1
    · exact .inl h
    · rw [not_or, not_or] at h
      exact .inr ⟨⟨ht.1.lt_of_ne' h.2.1, ht.2.lt_of_ne h.2.2⟩, h.1⟩
  refine ⟨fun p hp => ?_, fun t ht x => ?_⟩
  · rcases hs p.1 hp.1 p.2 with h | h
    · have hpO := hOb _ hp.1 _ h
      exact ((hE p ⟨hpO, hp⟩).congr (fun q hq => hFE q hq.1 hq.2.1)
        (hFE p hpO hp.1)).mono_of_mem_nhdsWithin
          (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hpO)) self_mem_nhdsWithin)
    · exact (hF p h.1 h.2).contMDiffAt.contMDiffWithinAt
  · rcases hs t ht x with h | h
    · have h1 : (fun x => F (t, x)) =ᶠ[𝓝 x] fun x => E (t, x) := by
        filter_upwards [(hO.preimage (by fun_prop : Continuous fun x : S => (t, x))).mem_nhds
          (hOb t ht x h)] with y hy
        exact hFE _ hy ht
      rw [h1.mfderiv_eq]
      exact hEm t ht x h
    · have h1 := hF (t, x) h.1 h.2
      have h2 := mfderiv_comp (I := 𝓡∂ 2) x (h1.mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
          MDifferentiableAt (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (fun x : S => (t, x)) x)
      rw [mfderiv_prod_right] at h2
      rw [show (fun x => F (t, x)) = F ∘ fun x => (t, x) from rfl, h2]
      exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective.comp fun v w h =>
        congrArg Prod.snd h

private theorem exists_isotopy_of_isBoundaryParallel_zero {M S : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {i : S → M}
    (hi : Manifold.IsProperlyEmbedded (𝓡∂ 2) (𝓡∂ 3) i) (hp : IsBoundaryParallel (range i)) :
    ∃ F : ℝ → S → M, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ (fun p : ℝ × S => F p.1 p.2)
      (Icc 0 1 ×ˢ univ) ∧ (∀ t ∈ Icc (0 : ℝ) 1, Injective (F t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (F t) x)) ∧ F 0 = i ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (𝓡∂ 2).boundary S, F t x ∈ (𝓡∂ 3).boundary M) ∧
      ∀ x, F 1 x ∈ (𝓡∂ 3).boundary M := by
  have hib : ∀ x ∈ (𝓡∂ 2).boundary S, i x ∈ (𝓡∂ 3).boundary M := fun x =>
    (Set.ext_iff.1 hi.preimage_boundary x).2
  -- the product region
  obtain ⟨k, hk, hk0, hk1, hkb⟩ := hp
  rw [TopManifold.boundary_eq_modelBoundary] at hk1 hkb
  let j : S ≃ₜ range i := hi.isSmoothEmbedding.isEmbedding.toHomeomorph
  let h : S × unitInterval → M := fun q => k (j q.1, q.2)
  have hh : IsEmbedding h := hk.comp (j.prodCongr (.refl _)).isEmbedding
  have h0 : ∀ x, h (x, 0) = i x := fun x => hk0 _
  obtain ⟨hRo, hin, hout, hhb⟩ := region_sides (fun x => (Set.ext_iff.1 hi.preimage_boundary x).1)
    hh h0 (fun x => hk1 (j x)) fun x hx => hkb (j x) (hib x hx)
  have hiR : range i ⊆ range h := range_subset_iff.2 fun x => ⟨(x, 0), h0 x⟩
  obtain ⟨e, φ, ε, hf⟩ :=
    exists_isRimFlow hi (isCompact_range hh.continuous).isClosed hiR hRo hin hout
  -- its pinched parametrisation
  obtain ⟨p, hpc, hps, hp0, hpi, hpb, hp1⟩ := exists_pinchedProduct 1 S
  have hpx : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary S, p (t, x) = (x, 0) := fun t x hx =>
    ((hpi (t, x) (0, x)).2 ⟨rfl, .inl hx⟩).trans (hp0 x)
  let d₀ : S → (𝓡∂ 3).boundary M := fun x => ⟨h (p (1, x)), (hhb _ _).2 (hp1 x).symm⟩
  have hd₀ : Continuous d₀ := (hh.continuous.comp (hpc.comp (by fun_prop))).subtype_mk _
  have hd₀i : Injective d₀ := fun x y hxy =>
    ((hpi _ _).1 (hh.injective (congrArg Subtype.val hxy))).1
  have hd₀r : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ range h → y ∈ range d₀ := fun y ⟨q, hq⟩ => by
    obtain ⟨⟨t, x⟩, rfl⟩ := hps q
    have h1 : x ∈ (𝓡∂ 2).boundary S ∨ t = 1 := by
      have h2 := (hhb (p (t, x)).1 (p (t, x)).2).1 (hq ▸ y.2)
      rcases (hpb (t, x)).1 (h2.elim (fun h => .inr (.inr h)) .inl) with h3 | rfl | h3
      · exact .inl h3
      · rw [hp0] at h2
        exact .inl (h2.resolve_left zero_ne_one)
      · exact .inr h3
    exact ⟨x, Subtype.ext ((congrArg h ((hpi (1, x) (t, x)).2
      ⟨rfl, h1.imp_right Eq.symm⟩)).trans hq)⟩
  obtain ⟨d, g, E, O, hg, hdg, hO, hOb, hE, hE0, hE1, hEb, hEr, hEi, hEd, hEm⟩ :=
    exists_rimGerm hi hiR hRo hf hd₀ hd₀i
      (fun y => ⟨fun ⟨_, hx⟩ => hx ▸ mem_range_self _, hd₀r y⟩)
      fun x hx => (congrArg h (hpx 1 x hx)).trans (h0 x)
  obtain ⟨q, hqc, hqs, hq0, hq1, hqi, hqb⟩ := exists_pinchedProduct_comp hg hpc hps hp0 hpi hpb
  -- the smooth parametrisation
  obtain ⟨F, O', hO', hO'O, hO'b, hFE, hFd, hFi⟩ := exists_fill hh (K := h ∘ q)
    (hh.continuous.comp hqc) (hqs.range_comp h) (fun u v => hh.injective.eq_iff.trans (hqi u v))
    (fun u v huv => hh.injective huv ▸ hqb u)
    hO (fun t x hx => ⟨hOb t t.2 x (by simpa using hx), by
      rcases hx with hx | rfl | rfl
      · exact (hEb t t.2 x hx).trans ((h0 x).symm.trans (congrArg h
          ((hq0 x).symm.trans ((hqi (0, x) (t, x)).2 ⟨rfl, .inl hx⟩))))
      · exact (hE0 x).trans ((h0 x).symm.trans (congrArg h (hq0 x).symm))
      · exact (hE1 x).trans ((congrArg Subtype.val (hdg x)).trans (congrArg h (hq1 x).symm))⟩)
    hE.continuousOn hEi hEr hEd
  have hO'b' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ (𝓡∂ 2).boundary S ∨ t = 0 ∨ t = 1 → (t, x) ∈ O' :=
    fun t ht x hx => hO'b ⟨t, ht⟩ x (by simpa [Subtype.ext_iff] using hx)
  obtain ⟨hF, hFm⟩ := contMDiffOn_and_injective_mfderiv hO' hO'b'
    (hE.mono (inter_subset_inter_left _ hO'O)) hEm hFE hFd
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun t x => F (t, x), hF, fun t ht x y hxy => (hFi (t, x) (t, y) ht ht hxy).1, hFm,
    funext fun x => (hFE _ (hO'b' 0 h01 x (.inr (.inl rfl))) h01).trans (hE0 x),
    fun t ht x hx => ?_, fun x => ?_⟩
  · show F (t, x) ∈ _
    rw [hFE _ (hO'b' t ht x (.inl hx)) ht, hEb t ht x hx]
    exact hib x hx
  · show F (1, x) ∈ _
    rw [hFE _ (hO'b' 1 h11 x (.inr (.inr rfl))) h11, hE1]
    exact (d x).2

/-- A boundary-parallel surface is moved into the boundary by a smooth isotopy. -/
theorem exists_isotopy_of_isBoundaryParallel {M S : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {i : S → M}
    (hi : Manifold.IsProperlyEmbedded (𝓡∂ 2) (𝓡∂ 3) i) (hp : IsBoundaryParallel (range i)) :
    ∃ F : ℝ → S → M, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ (fun p : ℝ × S => F p.1 p.2)
      (Icc 0 1 ×ˢ univ) ∧ (∀ t ∈ Icc (0 : ℝ) 1, Injective (F t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (F t) x)) ∧ F 0 = i ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (𝓡∂ 2).boundary S, F t x ∈ (𝓡∂ 3).boundary M) ∧
      ∀ x, F 1 x ∈ (𝓡∂ 3).boundary M := by
  obtain ⟨M', _, _, _, ⟨φ⟩⟩ := Manifold.exists_diffeomorph_type_zero (𝓡∂ 3) M
  obtain ⟨S', _, _, _, ⟨ψ⟩⟩ := Manifold.exists_diffeomorph_type_zero (𝓡∂ 2) S
  have := φ.symm.toHomeomorph.compactSpace
  have := φ.symm.toHomeomorph.t2Space
  have := ψ.symm.toHomeomorph.compactSpace
  have := ψ.symm.toHomeomorph.t2Space
  refine exists_isotopy_of_diffeomorph φ.symm ψ
    (exists_isotopy_of_isBoundaryParallel_zero (hi.comp_diffeomorph φ.symm ψ) ?_)
  rw [← comp_assoc, (show Surjective ψ from ψ.surjective).range_comp, range_comp]
  exact (isBoundaryParallel_image_iff φ.symm.toHomeomorph).2 hp

end Manifold3
