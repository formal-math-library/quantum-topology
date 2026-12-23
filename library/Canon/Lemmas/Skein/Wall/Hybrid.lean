/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Steps
import Canon.Lemmas.Skein.Fibred.CoreFamilyOps

/-!
# Hybrids of a family of germs of tangles with constant cores

Let `C u`, `A u` be a smooth family of germs of tangles (`Skein.KRel.IsTangleGermFamily`) all of
whose members have the same cores: a homotopy of framings of these cores.  If the time of the
family is made to depend on the parameter of the core, by smooth profiles `lc i` on the closed
cores (of period `1`) and `la j` on the arcs, the maps

`(s, t) ↦ C (lc i s) i (s, t)`, `(s, t) ↦ A (la j s) j (s, t)`

are again a germ of a tangle with the same cores: along a core the differential of the hybrid is
that of the member of the family at the time of that parameter, because the two maps agree on the
core and on the transversal through the point, and all other conditions of a germ of a tangle
are read at one parameter of the core.  No bound on the slope of the profiles is needed, in
contrast with the hybrids of a family whose cores move
(`Skein.KRel.IsTangleGermFamily.exists_pos_forall_isTangleGerm_slice`).

So a homotopy of framings can be frozen near some parameters of the cores and run through
elsewhere.

## Main statements

* `Skein.KRel.injective_mfderiv_of_eq_on_axes`,
  `Skein.KRel.injective_mfderivWithin_strip_of_eq_on_axes`: maps of the plane, or of the strip
  over `[0, 1]`, which agree on the two lines through a point parallel to the axes have the same
  differential at the point; stated for the injectivity of the differential.
* `Skein.KRel.IsTangleGermFamily.isTangleGerm_hybrid`: a hybrid of a family with constant cores
  is a germ of a tangle.
* `Skein.KRel.sameCores_hybrid`: it has the cores of the family.
* `Skein.KRel.IsTangleGermFamily.isTangleGermFamily_hybrid`: hybrids with profiles depending
  smoothly on a time form a family of germs of tangles.
* `Skein.KRel.IsTangleGermFamily.isTangleGermFamily_hybrid_step`: the same for a family given on
  the times of `[0, 1]`, the profiles being read through the smooth step `Skein.Fibred.step`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### Differentials of maps which agree on the axes -/

section Axes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

/-- If two maps of the plane into a manifold are differentiable at a point and agree on the two
lines through this point parallel to the axes, and the differential of the second one at the
point is injective, so is the differential of the first: the two differentials are equal. -/
theorem injective_mfderiv_of_eq_on_axes {f g : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J f p) (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J g p)
    (h1 : ∀ s, f (s, p.2) = g (s, p.2)) (h2 : ∀ t, f (p.1, t) = g (p.1, t))
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J g p)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J f p) := by
  -- the two lines
  have hι1 : HasFDerivAt (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hι2 : HasFDerivAt (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hm1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) p.1 :=
    hι1.differentiableAt.mdifferentiableAt
  have hm2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) p.2 :=
    hι2.differentiableAt.mdifferentiableAt
  have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) p.1 =
      ContinuousLinearMap.inl ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact hι1.fderiv
  have hd2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) p.2 =
      ContinuousLinearMap.inr ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact hι2.fderiv
  have e1 : (f ∘ fun s : ℝ => ((s, p.2) : ℝ × ℝ)) = g ∘ fun s : ℝ => ((s, p.2) : ℝ × ℝ) :=
    funext h1
  have e2 : (f ∘ fun t : ℝ => ((p.1, t) : ℝ × ℝ)) = g ∘ fun t : ℝ => ((p.1, t) : ℝ × ℝ) :=
    funext h2
  have c1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := J) p.1 (g := f)
    (f := fun s : ℝ => ((s, p.2) : ℝ × ℝ)) hf hm1
  have c1' := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := J) p.1 (g := g)
    (f := fun s : ℝ => ((s, p.2) : ℝ × ℝ)) hg hm1
  have c2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := J) p.2 (g := f)
    (f := fun t : ℝ => ((p.1, t) : ℝ × ℝ)) hf hm2
  have c2' := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := J) p.2 (g := g)
    (f := fun t : ℝ => ((p.1, t) : ℝ × ℝ)) hg hm2
  rw [e1, c1', hd1] at c1
  rw [e2, c2', hd2] at c2
  -- the differentials as maps of the model spaces
  set Lf : ℝ × ℝ →L[ℝ] F := mfderiv 𝓘(ℝ, ℝ × ℝ) J f p with hLf
  set Lg : ℝ × ℝ →L[ℝ] F := mfderiv 𝓘(ℝ, ℝ × ℝ) J g p with hLg
  have k1 : Lg.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) = Lf.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    c1
  have k2 : Lg.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) = Lf.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    c2
  have key : Lf = Lg := by
    rw [← ContinuousLinearMap.coprod_comp_inl_inr Lf, ← ContinuousLinearMap.coprod_comp_inl_inr Lg,
      k1, k2]
  have hinj' : Function.Injective Lg := hinj
  rw [← key] at hinj'
  exact hinj'

/-- The version on the strip over `[0, 1]`: if two maps of the strip into a manifold are
differentiable within the strip at a point and agree on the two lines through this point
parallel to the axes, and the differential within the strip of the second one at the point is
injective, so is that of the first. -/
theorem injective_mfderivWithin_strip_of_eq_on_axes {f g : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J f (Icc (0 : ℝ) 1 ×ˢ univ) p)
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J g (Icc (0 : ℝ) 1 ×ˢ univ) p)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, f (s, p.2) = g (s, p.2)) (h2 : ∀ t, f (p.1, t) = g (p.1, t))
    (hinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g (Icc (0 : ℝ) 1 ×ˢ univ) p)) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (Icc (0 : ℝ) 1 ×ˢ univ) p) := by
  have hu1 : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) p.1 :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one p.1 hp)
  have hu2 : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (univ : Set ℝ) p.2 :=
    uniqueMDiffWithinAt_univ 𝓘(ℝ, ℝ)
  -- the two lines
  have hι1 : HasFDerivAt (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hι2 : HasFDerivAt (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hm1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, p.2) : ℝ × ℝ))
      (Icc (0 : ℝ) 1) p.1 :=
    hι1.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  have hm2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((p.1, t) : ℝ × ℝ))
      univ p.2 :=
    hι2.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  have hd1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, p.2) : ℝ × ℝ))
      (Icc (0 : ℝ) 1) p.1 = ContinuousLinearMap.inl ℝ ℝ ℝ := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hι1.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one p.1 hp)
  have hd2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((p.1, t) : ℝ × ℝ))
      univ p.2 = ContinuousLinearMap.inr ℝ ℝ ℝ := by
    rw [mfderivWithin_univ, mfderiv_eq_fderiv]
    exact hι2.fderiv
  have hmaps1 : Icc (0 : ℝ) 1 ⊆ (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun s hs => ⟨hs, mem_univ _⟩
  have hmaps2 : (univ : Set ℝ) ⊆
      (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun t _ => ⟨hp, mem_univ _⟩
  have c1 := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := J) p.1 (g := f)
    (f := fun s : ℝ => ((s, p.2) : ℝ × ℝ)) hf hm1 hmaps1 hu1
  have c1' := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := J) p.1 (g := g)
    (f := fun s : ℝ => ((s, p.2) : ℝ × ℝ)) hg hm1 hmaps1 hu1
  have c2 := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := J) p.2 (g := f)
    (f := fun t : ℝ => ((p.1, t) : ℝ × ℝ)) hf hm2 hmaps2 hu2
  have c2' := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := J) p.2 (g := g)
    (f := fun t : ℝ => ((p.1, t) : ℝ × ℝ)) hg hm2 hmaps2 hu2
  have e1 : mfderivWithin 𝓘(ℝ, ℝ) J (f ∘ fun s : ℝ => ((s, p.2) : ℝ × ℝ)) (Icc (0 : ℝ) 1) p.1 =
      mfderivWithin 𝓘(ℝ, ℝ) J (g ∘ fun s : ℝ => ((s, p.2) : ℝ × ℝ)) (Icc (0 : ℝ) 1) p.1 :=
    mfderivWithin_congr (fun s hs => h1 s hs) (h1 p.1 hp)
  have e2 : (f ∘ fun t : ℝ => ((p.1, t) : ℝ × ℝ)) = g ∘ fun t : ℝ => ((p.1, t) : ℝ × ℝ) :=
    funext h2
  rw [e1, c1', hd1] at c1
  rw [e2, c2', hd2] at c2
  -- the differentials as maps of the model spaces
  set Lf : ℝ × ℝ →L[ℝ] F := mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f (Icc (0 : ℝ) 1 ×ˢ univ) p with hLf
  set Lg : ℝ × ℝ →L[ℝ] F := mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g (Icc (0 : ℝ) 1 ×ˢ univ) p with hLg
  have k1 : Lg.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) = Lf.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    c1
  have k2 : Lg.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) = Lf.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    c2
  have key : Lf = Lg := by
    rw [← ContinuousLinearMap.coprod_comp_inl_inr Lf, ← ContinuousLinearMap.coprod_comp_inl_inr Lg,
      k1, k2]
  have hinj' : Function.Injective Lg := hinj
  rw [← key] at hinj'
  exact hinj'

end Axes

/-! ### Hybrids -/

section Hybrid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- A hybrid of a family with constant cores has the cores of the family. -/
theorem sameCores_hybrid (hcore : ∀ u, SameCores (C u) (C 0) (A u) (A 0))
    (lc : Fin n → ℝ → ℝ) (la : Fin m → ℝ → ℝ) :
    SameCores (fun i q => C (lc i q.1) i q) (C 0) (fun j q => A (la j q.1) j q) (A 0) := by
  rintro (i | j) s hs
  · exact hcore (lc i s) (Sum.inl i) s hs
  · exact hcore (la j s) (Sum.inr j) s hs

/-- **Hybrids of a family with constant cores are germs of tangles.**  Let `C u`, `A u` be a
smooth family of maps which, at all times, are germs of tangles with the same cores.  If the
time is made to depend on the parameter of the core, by smooth profiles `lc i`, of period `1`,
on the closed components and `la j` on the arcs, the maps `(s, t) ↦ C (lc i s) i (s, t)` and
`(s, t) ↦ A (la j s) j (s, t)` form a germ of a tangle. -/
theorem IsTangleGermFamily.isTangleGerm_hybrid (h : IsTangleGermFamily I X C A)
    (hall : ∀ u, IsTangleGerm I X (C u) (A u))
    (hcore : ∀ u, SameCores (C u) (C 0) (A u) (A 0))
    {lc : Fin n → ℝ → ℝ} {la : Fin m → ℝ → ℝ} (hlc : ∀ i, ContDiff ℝ ∞ (lc i))
    (hper : ∀ i s, lc i (s + 1) = lc i s) (hla : ∀ j, ContDiff ℝ ∞ (la j)) :
    IsTangleGerm I X (fun i q => C (lc i q.1) i q) (fun j q => A (la j q.1) j q) := by
  have hsame := sameCores_hybrid hcore lc la
  -- the cores of the hybrid are the cores at the time `0`
  have hc0 : ∀ i s, C (lc i s) i (s, 0) = C 0 i (s, 0) := fun i s =>
    hsame (Sum.inl i) s (mem_univ _)
  have ha0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, A (la j t) j (t, 0) = A 0 j (t, 0) := fun j t ht =>
    hsame (Sum.inr j) t ht
  have hcu : ∀ u i s, C u i (s, 0) = C 0 i (s, 0) := fun u i s =>
    hcore u (Sum.inl i) s (mem_univ _)
  have hau : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, A u j (t, 0) = A 0 j (t, 0) := fun u j t ht =>
    hcore u (Sum.inr j) t ht
  have h01 : ({0, 1} : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
  -- smoothness of the hybrids
  have hsmc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ => C (lc i q.1) i q := by
    intro i
    have hmap : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((lc i q.1, q) : ℝ × ℝ × ℝ) :=
      ((hlc i).comp contDiff_fst).prodMk contDiff_id
    exact (h.contMDiff i).comp (contMDiff_iff_contDiff.2 hmap)
  have hsma : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ => A (la j q.1) j q) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro j
    have hmap : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((la j q.1, q) : ℝ × ℝ × ℝ) :=
      ((hla j).comp contDiff_fst).prodMk contDiff_id
    exact (h.contMDiffOn j).comp (contMDiff_iff_contDiff.2 hmap).contMDiffOn
      fun q hq => ⟨mem_univ _, hq⟩
  refine ⟨⟨hsmc, fun i s t => ?_, fun i s => ?_, fun i j s s' hss => ?_, fun i s => ?_⟩, hsma,
    fun j t ht => ?_, fun j j' t ht t' ht' htt => ?_, fun i s j t ht => ?_,
    fun j t ht s => (hall (la j t)).mem_boundary_iff j t ht s,
    fun j t ht s => (hall (la j t)).end_vertical j t ht s,
    fun j t ht => (hall (la j t)).end_upward j t ht, fun j j' t ht t' ht' hcomp hh => ?_⟩
  · -- period `1`
    change C (lc i (s + 1)) i (s + 1, t) = C (lc i s) i (s, t)
    rw [hper i s]
    exact (hall (lc i s)).closed.2.1 i s t
  · -- the differential along a closed core
    refine injective_mfderiv_of_eq_on_axes (g := C (lc i s) i) (p := (s, 0))
      ((hsmc i).mdifferentiableAt (by simp)) (((hall (lc i s)).closed.1 i).mdifferentiableAt (by simp))
      (fun s' => ?_) (fun t => rfl) ((hall (lc i s)).closed.2.2.1 i s)
    change C (lc i s') i (s', 0) = C (lc i s) i (s', 0)
    rw [hc0, hcu (lc i s)]
  · -- the closed cores are embedded
    change C (lc i s) i (s, 0) = C (lc j s') j (s', 0) at hss
    rw [hc0, hc0] at hss
    exact (hall 0).closed.2.2.2.1 i j s s' hss
  · -- the closed cores are in the interior
    change (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (C (lc i s) i (s, 0))
    rw [hc0]
    exact (hall 0).closed.2.2.2.2 i s
  · -- the differential along an arc
    refine injective_mfderivWithin_strip_of_eq_on_axes (g := A (la j t) j) (p := (t, 0)) ht
      ((hsma j (t, 0) ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp))
      ((((hall (la j t)).contMDiffOn j) (t, 0) ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp))
      (fun t' ht' => ?_) (fun s => rfl) ((hall (la j t)).injective_mfderivWithin j t ht)
    change A (la j t') j (t', 0) = A (la j t) j (t', 0)
    rw [ha0 j t' ht', hau (la j t) j t' ht']
  · -- the arcs are embedded
    change A (la j t) j (t, 0) = A (la j' t') j' (t', 0) at htt
    rw [ha0 j t ht, ha0 j' t' ht'] at htt
    exact (hall 0).arc_injective j j' t ht t' ht' htt
  · -- closed cores and arcs are disjoint
    change C (lc i s) i (s, 0) ≠ A (la j t) j (t, 0)
    rw [hc0, ha0 j t ht]
    exact (hall 0).closed_ne_arc i s j t ht
  · -- the heights of the ends
    change connectedComponentIn X (A (la j t) j (t, 0)).1 =
      connectedComponentIn X (A (la j' t') j' (t', 0)).1 at hcomp
    change (A (la j t) j (t, 0)).2 = (A (la j' t') j' (t', 0)).2 at hh
    rw [ha0 j t (h01 ht), ha0 j' t' (h01 ht')] at hcomp hh
    exact (hall 0).end_height j j' t ht t' ht' hcomp hh

/-- **A family of hybrids.**  Hybrids of a smooth family of germs of tangles with constant cores
whose profiles depend smoothly on a time form a family of germs of tangles. -/
theorem IsTangleGermFamily.isTangleGermFamily_hybrid (h : IsTangleGermFamily I X C A)
    (hall : ∀ u, IsTangleGerm I X (C u) (A u))
    (hcore : ∀ u, SameCores (C u) (C 0) (A u) (A 0))
    {Lc : ℝ → Fin n → ℝ → ℝ} {La : ℝ → Fin m → ℝ → ℝ}
    (hLc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Lc q.1 i q.2)
    (hper : ∀ v i s, Lc v i (s + 1) = Lc v i s)
    (hLa : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => La q.1 j q.2) :
    IsTangleGermFamily I X (fun v i q => C (Lc v i q.1) i q) (fun v j q => A (La v j q.1) j q) := by
  refine ⟨fun i => ?_, fun j => ?_, fun v _ => ?_⟩
  · have hmap : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((Lc q.1 i q.2.1, q.2) : ℝ × ℝ × ℝ) :=
      ((hLc i).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk contDiff_snd
    exact (h.contMDiff i).comp (contMDiff_iff_contDiff.2 hmap)
  · have hmap : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((La q.1 j q.2.1, q.2) : ℝ × ℝ × ℝ) :=
      ((hLa j).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk contDiff_snd
    exact (h.contMDiffOn j).comp (contMDiff_iff_contDiff.2 hmap).contMDiffOn
      fun q hq => ⟨mem_univ _, hq.2⟩
  · exact h.isTangleGerm_hybrid hall hcore
      (fun i => (hLc i).comp (contDiff_const.prodMk contDiff_id)) (hper v)
      (fun j => (hLa j).comp (contDiff_const.prodMk contDiff_id))

/-- The family of a family of germs of tangles on the times of `[0, 1]`, run through by the
smooth step, is a family of germs of tangles at all real times. -/
theorem IsTangleGermFamily.isTangleGerm_step (h : IsTangleGermFamily I X C A) (u : ℝ) :
    IsTangleGerm I X (C (Fibred.step u)) (A (Fibred.step u)) :=
  h.isTangleGerm (Fibred.step_mem_Icc u)

/-- **A family of hybrids, for a family on the times of `[0, 1]`.**  Let `C u`, `A u`,
`0 ≤ u ≤ 1`, be a smooth family of germs of tangles with constant cores, and let the profiles
`Lc v i`, of period `1`, and `La v j` depend smoothly on the time `v`.  The hybrids in which the
time of the family at the parameter `s` of a core is the smooth step of the profile, `0` where
the profile is at most `1/4` and `1` where it is at least `3/4`, form a family of germs of
tangles with the same cores. -/
theorem IsTangleGermFamily.isTangleGermFamily_hybrid_step (h : IsTangleGermFamily I X C A)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, SameCores (C u) (C 0) (A u) (A 0))
    {Lc : ℝ → Fin n → ℝ → ℝ} {La : ℝ → Fin m → ℝ → ℝ}
    (hLc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Lc q.1 i q.2)
    (hper : ∀ v i s, Lc v i (s + 1) = Lc v i s)
    (hLa : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => La q.1 j q.2) :
    IsTangleGermFamily I X (fun v i q => C (Fibred.step (Lc v i q.1)) i q)
      (fun v j q => A (Fibred.step (La v j q.1)) j q) ∧
    ∀ v, SameCores (fun i q => C (Fibred.step (Lc v i q.1)) i q) (C 0)
      (fun j q => A (Fibred.step (La v j q.1)) j q) (A 0) := by
  have h' : IsTangleGermFamily I X (fun u => C (Fibred.step u)) fun u => A (Fibred.step u) :=
    h.comp Fibred.contDiff_step fun u _ => Fibred.step_mem_Icc u
  have h0 : Fibred.step 0 = 0 := Fibred.step_eq_zero (by norm_num)
  have hcore' : ∀ u, SameCores (C (Fibred.step u)) (C (Fibred.step 0)) (A (Fibred.step u))
      (A (Fibred.step 0)) := by
    intro u
    rw [h0]
    exact hcore _ (Fibred.step_mem_Icc u)
  refine ⟨h'.isTangleGermFamily_hybrid (fun u => h.isTangleGerm_step u) hcore' hLc hper hLa,
    fun v => ?_⟩
  have := sameCores_hybrid (C := fun u => C (Fibred.step u)) (A := fun u => A (Fibred.step u))
    hcore' (Lc v) (La v)
  simpa only [h0] using this

end Hybrid

end Skein.KRel
