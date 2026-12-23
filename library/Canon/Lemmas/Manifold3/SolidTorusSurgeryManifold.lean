/-
A Dehn filling of the complement of a solid torus in a manifold is a manifold.
-/
import Canon.Lemmas.Manifold3.SolidTorusSurgeryHomeomorph
import Canon.Lemmas.Manifold3.DehnSurgeryManifold
import Canon.Lemmas.Manifold3.DehnFillingManifold

/-!
# Dehn fillings of the complement of a solid torus are locally like the ambient space

Let `ν` embed the solid torus `S¹ × D²` in a Hausdorff space `M`, with the image of the open
solid torus open, and let `W` be a Dehn filling of the complement of that image along a curve on
the boundary torus.  Then `W` is covered by two open sets: the interior of the attached solid torus,
which is a copy of the open solid torus of `ν`, and the complement of the attached solid torus of
half the thickness, which is a copy of the complement in `M` of the solid torus of `ν` of half the
thickness.  So `W` is locally homeomorphic to `M`.

* `Manifold3.t2Space_of_isClosedEmbedding_of_union_eq_univ`: a space covered by two closed
  Hausdorff subspaces is Hausdorff.
* `Manifold3.IsDehnFilling.t2Space_of_fin_one`, `Manifold3.IsDehnFilling.compactSpace_of_fin_one`:
  attaching one solid torus to a Hausdorff, respectively compact, space gives a Hausdorff,
  respectively compact, space.
* `Manifold3.nonempty_chartedSpace_of_isDehnFilling_compl_image`: a Dehn filling of the
  complement of an open solid torus in a Hausdorff space with charts in `H` has charts in `H`.
-/

open Set Metric Topology

namespace Manifold3

/-- Two distinct points of the target of an injective map from a Hausdorff space have disjoint
open sets of the source which contain their preimages, if there are any. -/
theorem exists_isOpen_disjoint_of_injective {A W : Type*} [TopologicalSpace A] [T2Space A]
    {a : A → W} (ha : Function.Injective a) {x y : W} (hxy : x ≠ y) :
    ∃ P Q : Set A, IsOpen P ∧ IsOpen Q ∧ Disjoint P Q ∧ (∀ n, a n = x → n ∈ P) ∧
      ∀ n, a n = y → n ∈ Q := by
  by_cases hx : ∃ n, a n = x
  · obtain ⟨n, rfl⟩ := hx
    by_cases hy : ∃ m, a m = y
    · obtain ⟨m, rfl⟩ := hy
      have hnm : n ≠ m := fun h => hxy (congrArg a h)
      obtain ⟨P, Q, hP, hQ, hnP, hmQ, hPQ⟩ := t2_separation hnm
      exact ⟨P, Q, hP, hQ, hPQ, fun k hk => ha hk ▸ hnP, fun k hk => ha hk ▸ hmQ⟩
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, disjoint_empty _, fun k _ => mem_univ k,
        fun k hk => absurd ⟨k, hk⟩ hy⟩
  · exact ⟨∅, univ, isOpen_empty, isOpen_univ, empty_disjoint _,
      fun k hk => absurd ⟨k, hk⟩ hx, fun k _ => mem_univ k⟩

/-- A space covered by the images of two closed embeddings of Hausdorff spaces is Hausdorff. -/
theorem t2Space_of_isClosedEmbedding_of_union_eq_univ {A B W : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace W] [T2Space A] [T2Space B] {a : A → W} {b : B → W}
    (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b) (hcov : range a ∪ range b = univ) :
    T2Space W := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨P, Q, hP, hQ, hPQ, hxP, hyQ⟩ := exists_isOpen_disjoint_of_injective ha.injective hxy
  obtain ⟨P', Q', hP', hQ', hPQ', hxP', hyQ'⟩ :=
    exists_isOpen_disjoint_of_injective hb.injective hxy
  refine ⟨(a '' Pᶜ ∪ b '' P'ᶜ)ᶜ, (a '' Qᶜ ∪ b '' Q'ᶜ)ᶜ, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((ha.isClosedMap _ hP.isClosed_compl).union
      (hb.isClosedMap _ hP'.isClosed_compl)).isOpen_compl
  · exact ((ha.isClosedMap _ hQ.isClosed_compl).union
      (hb.isClosedMap _ hQ'.isClosed_compl)).isOpen_compl
  · rintro (⟨n, hn, hnx⟩ | ⟨n, hn, hnx⟩)
    · exact hn (hxP n hnx)
    · exact hn (hxP' n hnx)
  · rintro (⟨n, hn, hny⟩ | ⟨n, hn, hny⟩)
    · exact hn (hyQ n hny)
    · exact hn (hyQ' n hny)
  · rw [Set.disjoint_left]
    intro w hw hw'
    have hw0 : w ∈ range a ∪ range b := hcov ▸ mem_univ w
    rcases hw0 with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have h1 : n ∈ P := by
        by_contra h
        exact hw (Or.inl ⟨n, h, rfl⟩)
      have h2 : n ∈ Q := by
        by_contra h
        exact hw' (Or.inl ⟨n, h, rfl⟩)
      exact Set.disjoint_left.1 hPQ h1 h2
    · have h1 : n ∈ P' := by
        by_contra h
        exact hw (Or.inr ⟨n, h, rfl⟩)
      have h2 : n ∈ Q' := by
        by_contra h
        exact hw' (Or.inr ⟨n, h, rfl⟩)
      exact Set.disjoint_left.1 hPQ' h1 h2

section Gluing

variable {N W : Type*} [TopologicalSpace N] [TopologicalSpace W] {j : N → W}
  {g : closedBall (0 : ℂ) 1 × Circle → W} {T : Set N} {c : Circle → N}

/-- The images of the two gluing maps of a Dehn filling along one torus cover the filling. -/
theorem IsDehnFillingGluing.range_union_range_eq_univ
    (h : IsDehnFillingGluing j (fun _ : Fin 1 => g) (fun _ => T) (fun _ => c)) :
    range j ∪ range g = univ := by
  obtain ⟨-, -, -, hcov, -, -, -⟩ := h
  rw [← hcov]
  congr 1
  ext w
  simp

/-- A point of the filled space is glued to the attached solid torus of a Dehn filling exactly
if it lies on the torus along which the solid torus is attached. -/
theorem IsDehnFillingGluing.apply_mem_range_iff_mem
    (h : IsDehnFillingGluing j (fun _ : Fin 1 => g) (fun _ => T) (fun _ => c)) (n : N) :
    j n ∈ range g ↔ n ∈ T := by
  obtain ⟨hj, -, -, -, hint, -, -⟩ := h
  have hint0 : range j ∩ range g = j '' T := hint 0
  constructor
  · intro hn
    have h1 : j n ∈ j '' T := by
      rw [← hint0]
      exact ⟨mem_range_self n, hn⟩
    obtain ⟨n', hn', hnn⟩ := h1
    rw [← hj.injective hnn]
    exact hn'
  · intro hn
    have h1 : j n ∈ range j ∩ range g := by
      rw [hint0]
      exact ⟨n, hn, rfl⟩
    exact h1.2

/-- Attaching one solid torus to a Hausdorff space gives a Hausdorff space. -/
theorem IsDehnFillingGluing.t2Space_of_fin_one [T2Space N]
    (h : IsDehnFillingGluing j (fun _ : Fin 1 => g) (fun _ => T) (fun _ => c)) : T2Space W :=
  t2Space_of_isClosedEmbedding_of_union_eq_univ h.1 (h.2.1 0) h.range_union_range_eq_univ

/-- Attaching one solid torus to a compact space gives a compact space. -/
theorem IsDehnFillingGluing.compactSpace_of_fin_one [CompactSpace N]
    (h : IsDehnFillingGluing j (fun _ : Fin 1 => g) (fun _ => T) (fun _ => c)) :
    CompactSpace W := by
  have hc : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨?_⟩
  rw [← h.range_union_range_eq_univ]
  exact (isCompact_range h.1.continuous).union (isCompact_range (h.2.1 0).continuous)

/-- A Dehn filling of a Hausdorff space along one torus is a Hausdorff space. -/
theorem IsDehnFilling.t2Space_of_fin_one [T2Space N]
    (h : IsDehnFilling N (fun _ : Fin 1 => T) (fun _ => c) W) : T2Space W := by
  obtain ⟨j, g, hgl⟩ := h.exists_gluing
  have hg : g = fun _ : Fin 1 => g 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hg] at hgl
  exact hgl.t2Space_of_fin_one

/-- A Dehn filling of a compact space along one torus is compact. -/
theorem IsDehnFilling.compactSpace_of_fin_one [CompactSpace N]
    (h : IsDehnFilling N (fun _ : Fin 1 => T) (fun _ => c) W) : CompactSpace W := by
  obtain ⟨j, g, hgl⟩ := h.exists_gluing
  have hg : g = fun _ : Fin 1 => g 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hg] at hgl
  exact hgl.compactSpace_of_fin_one

/-- The part of the filled space away from the attaching torus is an open subspace of a Dehn
filling: it is the complement of the attached solid torus. -/
theorem IsDehnFillingGluing.isOpenEmbedding_comp_val_compl
    (h : IsDehnFillingGluing j (fun _ : Fin 1 => g) (fun _ => T) (fun _ => c)) :
    IsOpenEmbedding (fun n : (Tᶜ : Set N) => j n) ∧
      range (fun n : (Tᶜ : Set N) => j n) = (range g)ᶜ := by
  have hr : range (fun n : (Tᶜ : Set N) => j n) = (range g)ᶜ := by
    ext w
    constructor
    · rintro ⟨n, rfl⟩ hw
      exact n.2 ((h.apply_mem_range_iff_mem n.1).1 hw)
    · intro hw
      have hw0 : w ∈ range j ∪ range g := h.range_union_range_eq_univ ▸ mem_univ w
      rcases hw0 with ⟨n, rfl⟩ | hw0
      · exact ⟨⟨n, fun hn => hw ((h.apply_mem_range_iff_mem n).2 hn)⟩, rfl⟩
      · exact absurd hw0 hw
  refine ⟨⟨h.1.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩, hr⟩
  rw [hr]
  exact (h.2.1 0).isClosed_range.isOpen_compl

/-- The interior of the attached solid torus is an open subspace of a Dehn filling: it is the
complement of the image of the filled space. -/
theorem IsDehnFillingGluing.isOpenEmbedding_comp_val_lt
    (h : IsDehnFillingGluing j (fun _ : Fin 1 => g) (fun _ => T) (fun _ => c)) :
    IsOpenEmbedding (fun z : {z : closedBall (0 : ℂ) 1 × Circle | ‖(z.1 : ℂ)‖ < 1} => g z) ∧
      range (fun z : {z : closedBall (0 : ℂ) 1 × Circle | ‖(z.1 : ℂ)‖ < 1} => g z) =
        (range j)ᶜ := by
  have hr : range (fun z : {z : closedBall (0 : ℂ) 1 × Circle | ‖(z.1 : ℂ)‖ < 1} => g z) =
      (range j)ᶜ := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩ hw
      have h1 : ‖(z.1.1 : ℂ)‖ < 1 := z.2
      exact h1.ne ((h.apply_mem_range_iff_norm_eq_one 0 z.1).1 hw)
    · intro hw
      have hw0 : w ∈ range j ∪ range g := h.range_union_range_eq_univ ▸ mem_univ w
      rcases hw0 with hw0 | ⟨z, rfl⟩
      · exact absurd hw0 hw
      · have h1 : ‖(z.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.1.2
        have h2 : ‖(z.1 : ℂ)‖ ≠ 1 := fun hz => hw ((h.apply_mem_range_iff_norm_eq_one 0 z).2 hz)
        exact ⟨⟨z, lt_of_le_of_ne h1 h2⟩, rfl⟩
  refine ⟨⟨(h.2.1 0).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩, hr⟩
  rw [hr]
  exact h.1.isClosed_range.isOpen_compl

end Gluing

section Charts

variable {M H W : Type*} [TopologicalSpace M] [TopologicalSpace H] [TopologicalSpace W]
  {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- Away from the attached solid torus, a Dehn filling of the complement of the open solid torus
of a continuous map `ν` into a Hausdorff space looks like the complement of the image of `ν`:
if the ambient space has charts in `H`, the filling is locally homeomorphic to `H` at each point
outside the attached solid torus. -/
theorem IsDehnFillingGluing.exists_openPartialHomeomorph_of_notMem_range [T2Space M]
    [ChartedSpace H M] (hν : Continuous ν) {j : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ → W}
    {g : closedBall (0 : ℂ) 1 × Circle → W} {c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ}
    (h : IsDehnFillingGluing j (fun _ : Fin 1 => g)
      (fun _ => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c))
    {w : W} (hw : w ∉ range g) : ∃ e : OpenPartialHomeomorph W H, w ∈ e.source := by
  obtain ⟨hf, hr⟩ := h.isOpenEmbedding_comp_val_compl
  have hw' : w ∈ range (fun n : ((Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}))ᶜ :
      Set ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) => j n) := by
    rw [hr]
    exact hw
  obtain ⟨n, rfl⟩ := hw'
  have hc : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hval : IsOpenEmbedding (fun n : ((Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}))ᶜ :
      Set ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) => ((n : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) : M)) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have hrange : range (fun n : ((Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}))ᶜ :
        Set ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) => ((n : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) : M)) =
        (range ν)ᶜ := by
      ext m
      constructor
      · rintro ⟨n, rfl⟩ ⟨x, hx⟩
        have h1 : ‖(x.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2.2
        rcases h1.lt_or_eq with h2 | h2
        · exact n.1.2 ⟨x, h2, hx⟩
        · exact n.2 ⟨x, h2, hx⟩
      · intro hm
        exact ⟨⟨⟨m, fun ⟨x, _, hx⟩ => hm ⟨x, hx⟩⟩, fun ⟨x, _, hx⟩ => hm ⟨x, hx⟩⟩, rfl⟩
    rw [hrange]
    exact (isCompact_range hν).isClosed.isOpen_compl
  exact exists_openPartialHomeomorph_of_isOpenEmbedding hf n
    (exists_openPartialHomeomorph_of_isOpenEmbedding_chartedSpace hval n)

/-- In the interior of the attached solid torus, a Dehn filling of the complement of the open
solid torus of an embedding `ν` looks like this open solid torus: if it is open in an ambient
space with charts in `H`, the filling is locally homeomorphic to `H` at each point outside the
image of the complement. -/
theorem IsDehnFillingGluing.exists_openPartialHomeomorph_of_notMem_range_left
    [ChartedSpace H M] (hν : IsEmbedding ν) (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}))
    {N : Type*} [TopologicalSpace N] {j : N → W} {g : closedBall (0 : ℂ) 1 × Circle → W}
    {T : Set N} {c : Circle → N}
    (h : IsDehnFillingGluing j (fun _ : Fin 1 => g) (fun _ => T) (fun _ => c))
    {w : W} (hw : w ∉ range j) : ∃ e : OpenPartialHomeomorph W H, w ∈ e.source := by
  obtain ⟨hf, hr⟩ := h.isOpenEmbedding_comp_val_lt
  have hw' : w ∈ range
      (fun z : {z : closedBall (0 : ℂ) 1 × Circle | ‖(z.1 : ℂ)‖ < 1} => g z) := by
    rw [hr]
    exact hw
  obtain ⟨z, rfl⟩ := hw'
  have hswap : IsEmbedding (fun z : closedBall (0 : ℂ) 1 × Circle => (z.2, z.1)) :=
    (Homeomorph.prodComm (closedBall (0 : ℂ) 1) Circle).isEmbedding
  have hval : IsOpenEmbedding
      (fun z : {z : closedBall (0 : ℂ) 1 × Circle | ‖(z.1 : ℂ)‖ < 1} => ν (z.1.2, z.1.1)) := by
    refine ⟨hν.comp (hswap.comp IsEmbedding.subtypeVal), ?_⟩
    have hrange : range
        (fun z : {z : closedBall (0 : ℂ) 1 × Circle | ‖(z.1 : ℂ)‖ < 1} => ν (z.1.2, z.1.1)) =
        ν '' {x | ‖(x.2 : ℂ)‖ < 1} := by
      ext m
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨(z.1.2, z.1.1), z.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨(x.2, x.1), hx⟩, rfl⟩
    rw [hrange]
    exact hopen
  exact exists_openPartialHomeomorph_of_isOpenEmbedding hf z
    (exists_openPartialHomeomorph_of_isOpenEmbedding_chartedSpace hval z)

/-- **A Dehn filling of the complement of a solid torus in a manifold is a manifold.**  Let `ν`
embed the solid torus `S¹ × D²` in a Hausdorff space `M` with charts in `H`, with the image of
the open solid torus open.  A Dehn filling of the complement of that image, along a curve
`ν ∘ κ` on the boundary torus, has charts in `H`: the interior of the attached solid torus is a
copy of the open solid torus of `ν`, and the complement of the attached solid torus of half the
thickness is a copy of the complement of the solid torus of `ν` of half the thickness. -/
theorem nonempty_chartedSpace_of_isDehnFilling_compl_image [T2Space M] [ChartedSpace H M]
    (hν : IsEmbedding ν) (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}))
    {c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ}
    {κ : Circle → Circle × closedBall (0 : ℂ) 1} (hκ : ∀ u, ‖((κ u).2 : ℂ)‖ = 1)
    (hc : ∀ u, (c u : M) = ν (κ u))
    (h : IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
      (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W) :
    Nonempty (ChartedSpace H W) := by
  obtain ⟨j, g, hgl⟩ := h.exists_gluing
  have hg : g = fun _ : Fin 1 => g 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hg] at hgl
  have hmem : ∀ u, ν (solidTorusShrink (κ u)) ∈
      ((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
    rintro u ⟨x, hx, hxu⟩
    have h1 : x = κ u := injective_solidTorusShrink (hν.injective hxu)
    have h2 : ‖(x.2 : ℂ)‖ < 1 := hx
    rw [h1, hκ u] at h2
    exact lt_irrefl _ h2
  obtain ⟨j', hgl'⟩ := hgl.exists_shrink hν hopen hκ hc
    (c' := fun u => ⟨ν (solidTorusShrink (κ u)), hmem u⟩) fun u => rfl
  refine nonempty_chartedSpace_of_forall_exists fun w => ?_
  by_cases hw : w ∈ range j
  · refine hgl'.exists_openPartialHomeomorph_of_notMem_range
      (hν.continuous.comp continuous_solidTorusShrink) ?_
    rintro ⟨z, rfl⟩
    have h1 : ‖((solidTorusHalf z).1 : ℂ)‖ = 1 := (hgl.apply_mem_range_iff_norm_eq_one 0 _).1 hw
    rw [norm_solidTorusHalf] at h1
    have h2 : ‖(z.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.1.2
    linarith
  · exact hgl.exists_openPartialHomeomorph_of_notMem_range_left hν hopen hw

end Charts

end Manifold3
