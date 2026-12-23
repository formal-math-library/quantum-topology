/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Marks
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmallModel
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.Lemmas.Triangulation.OrientationCycle
import Canon.Lemmas.Triangulation.SignedChain
import Mathlib.Topology.Instances.Shrink

/-!
# The signs of a triangulation of a manifold with boundary

A `C¹` triangulation of an oriented manifold with boundary has exactly one choice of signs on its
top simplices whose chain is a fundamental cycle relative to the boundary: the signs with which
the simplices represent the orientation at their inner points.  An injective `C¹` map that
preserves orientation so carries a top simplex to one of the same sign.  The manifolds may live in
any universe; the proofs are made in the lowest one and carried over to a model there.

## Main results

* `TriangulationB.IsOfClass.exists_signedChain_isFundamentalCycle`: the signs exist.
* `TriangulationB.IsOfClass.sign_eq_of_injective`: they are kept by orientation preserving maps.
* `TriangulationB.IsOfClass.signs_unique`: they are unique.
-/

open Set Filter Topology Module AlgebraicTopology
open scoped Manifold

noncomputable section

universe u v

namespace TriangulationB

/-- Near a point of a top simplex none of whose barycentric coordinates vanishes, a chain of signs
on the top simplices is that simplex with its sign. -/
theorem homologousRel_signedChain_single {X : Type} [TopologicalSpace X] {T : TriangulationB X}
    {d : ℕ} (ε : T.Simplex d → ℤˣ) (s : T.Simplex d) {b : stdSimplex ℝ (Fin (d + 1))}
    (hb : ∀ i, b i ≠ 0) :
    HomologousRel {s.toSingular b}ᶜ (Finsupp.single s.toSSet ((ε s : ℤˣ) : ℤ))
      (T.signedChain ε) := by
  classical
  have hrest : ∑ t ∈ Finset.univ.erase s, Finsupp.single t.toSSet ((ε t : ℤˣ) : ℤ) ∈
      singularChainsIn X {s.toSingular b}ᶜ d := by
    refine Submodule.sum_mem _ fun t ht => single_mem_singularChainsIn_of_forall_mem _
      (fun y hy => ?_) _
    rw [Simplex.toMap_toSSet] at hy
    exact (Finset.mem_erase.1 ht).1 (Simplex.eq_of_toSingular_eq hb hy)
  refine ⟨0, _, hrest, ?_⟩
  rw [map_zero, signedChain, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  abel

section LowestUniverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {T : TriangulationB M}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {T' : TriangulationB M'}

omit [IsManifold I 1 M] in
/-- An inner point of the manifold in a simplex has inner points of the simplex next to it. -/
theorem exists_isInteriorPoint_of_toSingular {d : ℕ} (t : T.Simplex d)
    {p : stdSimplex ℝ (Fin (d + 1))} (hp : I.IsInteriorPoint (t.toSingular p)) :
    ∃ b : stdSimplex ℝ (Fin (d + 1)), (∀ j, b j ≠ 0) ∧ I.IsInteriorPoint (t.toSingular b) :=
  t.exists_toSingular_mem_of_mem_nhds p ((Brouwer.isOpen_manifoldInterior I).mem_nhds hp)

/-- The case of the lowest universe of `exists_signedChain_isFundamentalCycle`. -/
theorem IsOfClass.exists_signedChain_isFundamentalCycle_aux (hT : T.IsOfClass I 1)
    (o : Manifold.Orientation I M) {d : ℕ} (hd : finrank ℝ E = d + 1) :
    ∃ ε : T.Simplex (d + 1) → ℤˣ, Manifold.IsFundamentalCycle o (T.signedChain ε) := by
  classical
  have : T2Space M := T.toHomeomorph.t2Space
  obtain ⟨σ, hσ, hA⟩ := hT.exists_signs_cancel o hd
  have hbd : singularChainBoundary M (d + 1) (T.signedChain σ) ∈
      singularChainsIn M (I.boundary M) d := by
    rw [singularChainBoundary_signedChain]
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases h : ∃ b : stdSimplex ℝ (Fin (d + 1)),
        (∀ j, b j ≠ 0) ∧ I.IsInteriorPoint (t.toSingular b)
    · obtain ⟨b, hb, hint⟩ := h
      rw [show ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
          (if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((σ s : ℤˣ) : ℤ) else 0) = 0 from
        (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
          if_congr (by rw [Subtype.ext_iff]; rfl) rfl rfl).trans (hA t b hb hint),
        Finsupp.single_zero]
      exact Submodule.zero_mem _
    · refine single_mem_singularChainsIn_of_forall_mem _ (fun p => ?_) _
      rw [Simplex.toMap_toSSet, ← I.compl_interior]
      exact fun hp => h (exists_isInteriorPoint_of_toSingular t hp)
  refine ⟨σ, hd, hbd, fun x hx => ?_⟩
  obtain ⟨N, hN, -, hNi, -, hprop⟩ :=
    Manifold.exists_nhds_isLocalCycleAt o hd hx (Filter.univ_mem (f := 𝓝 x))
  obtain ⟨s, b, hb, hbN⟩ : ∃ (s : T.Simplex (d + 1)) (b : stdSimplex ℝ (Fin (d + 2))),
      (∀ i, 0 < b i) ∧ s.toSingular b ∈ N := by
    have h := T.exists_simplex_toSingular_mem hx hN
    rw [hd] at h
    exact h
  refine hprop _ (singularChainsIn_mono (fun y hy hyN => ?_) _ hbd) _ hbN _ (mem_of_mem_nhds hN)
    ((hσ s b fun i => (hb i).ne').of_homologousRel
      (homologousRel_signedChain_single σ s fun i => (hb i).ne'))
  rw [← I.compl_interior] at hy
  exact hy (hNi y hyN)

/-- A fundamental chain of signs represents the orientation by every top simplex with its sign. -/
theorem IsOfClass.isLocalCycleAt_single_of_isFundamentalCycle (hT : T.IsOfClass I 1)
    {o : Manifold.Orientation I M} {d : ℕ} {ε : T.Simplex (d + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (s : T.Simplex (d + 1))
    {b : stdSimplex ℝ (Fin (d + 2))} (hb : ∀ i, b i ≠ 0) :
    Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet ((ε s : ℤˣ) : ℤ)) (s.toSingular b) :=
  Manifold.IsLocalCycleAt.of_homologousRel
    (hε.2.2 _ (hT.isInteriorPoint_toSingular hε.1 s hb))
    (homologousRel_signedChain_single ε s hb).symm

/-- The case of the lowest universe of `sign_eq_of_injective`. -/
theorem IsOfClass.sign_eq_of_injective_aux (hT : T.IsOfClass I 1) (hT' : T'.IsOfClass I' 1)
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {d : ℕ}
    {ε : T.Simplex (d + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    {ε' : T'.Simplex (d + 1) → ℤˣ} (hε' : Manifold.IsFundamentalCycle o' (T'.signedChain ε'))
    {f : M → M'} (hf : ContMDiff I I' 1 f) (hinj : Function.Injective f)
    (ho : ∀ x, I.IsInteriorPoint x → o.PreservesAt o' f x) {s : T.Simplex (d + 1)}
    {s' : T'.Simplex (d + 1)} (hs : ∀ y, s'.toSingular y = f (s.toSingular y)) :
    ε' s' = ε s := by
  have : T2Space M' := T'.toHomeomorph.t2Space
  set b : stdSimplex ℝ (Fin (d + 2)) := stdSimplex.barycenter
  have hb : ∀ i, b i ≠ 0 := fun i => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hx := hT.isInteriorPoint_toSingular hε.1 s hb
  have hx' := hT'.isInteriorPoint_toSingular hε'.1 s' hb
  have hmap : singularSimplexMap (d + 1) (⟨f, hf.continuous⟩ : C(M, M')) s.toSSet = s'.toSSet :=
    SingularSimplex.ext_toMap fun y => by
      rw [toMap_singularSimplexMap, Simplex.toMap_toSSet, Simplex.toMap_toSSet]
      exact (hs y).symm
  have h := (hT.isLocalCycleAt_single_of_isFundamentalCycle hε s hb).push hε.1
    (⟨f, hf.continuous⟩ : C(M, M')) hx (show I'.IsInteriorPoint (f (s.toSingular b)) by rw [← hs b]; exact hx')
    ((hf _).mdifferentiableAt one_ne_zero) (ho _ hx) fun y h => hinj h
  rw [singularChainPush_single, hmap] at h
  have h' := hT'.isLocalCycleAt_single_of_isFundamentalCycle hε' s' hb
  rw [hs b] at h'
  have hx₁ : I'.IsInteriorPoint (f (s.toSingular b)) := hs b ▸ hx'
  rcases Int.units_eq_one_or (ε' s' * ε s) with he | he
  · rw [← mul_one (ε' s'), ← Int.units_mul_self (ε s), ← mul_assoc, he, one_mul]
  exfalso
  have hneg : ε' s' = -ε s := by
    rw [← mul_one (ε' s'), ← Int.units_mul_self (ε s), ← mul_assoc, he, neg_one_mul]
  rw [hneg, Units.val_neg, Finsupp.single_neg] at h'
  obtain ⟨w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.homologousRel hε'.1 hx₁ h h'
  refine h.zsmul_not_homologousRel_zero hε'.1 hx₁ (two_ne_zero (α := ℤ)) ⟨w, u, hu, ?_⟩
  rw [hw, two_zsmul]
  abel

end LowestUniverse

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N] (e : N ≃ₜ M)
  (hchart : ∀ x, chartAt H x = e.toOpenPartialHomeomorph.trans (chartAt H (e x)))
  {T : TriangulationB M}
include hchart

/-- A `C¹` triangulation read in a model with the same charts is of class `C¹`. -/
theorem IsOfClass.transfer (hT : T.IsOfClass I 1) :
    ({ T with toHomeomorph := T.toHomeomorph.trans e.symm } : TriangulationB N).IsOfClass I 1 :=
  hT.map_diffeomorph
    { toEquiv := e.symm.toEquiv
      contMDiff_toFun :=
        Manifold.contMDiff_of_chartAt_eq e.symm (Manifold.chartAt_eq_symm e hchart)
      contMDiff_invFun := Manifold.contMDiff_of_chartAt_eq e hchart }

/-- The signs that are fundamental in a model with the same charts and orientation are
fundamental. -/
theorem signedChain_isFundamentalCycle_transfer_iff {o : Manifold.Orientation I M}
    {o₀ : Manifold.Orientation I N}
    (ho : ∀ x, (o₀.toFun x : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = o.toFun (e x)) {d : ℕ}
    (ε : T.Simplex d → ℤˣ) :
    Manifold.IsFundamentalCycle o (T.signedChain ε) ↔
      Manifold.IsFundamentalCycle o₀
        (({ T with toHomeomorph := T.toHomeomorph.trans e.symm } :
          TriangulationB N).signedChain ε) := by
  rw [← Manifold.isFundamentalCycle_transfer_iff e hchart ho]
  refine Eq.to_iff (congrArg _ ?_)
  simp only [signedChain, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [singularChainEquivOfHomeomorph, Finsupp.domLCongr_single]
  congr 1
  refine SingularSimplex.ext_toMap fun y => ?_
  simp [SingularSimplex.toMap, simplexEquivOfHomeomorph, Simplex.toSSet, Simplex.toSingular]
  rfl

end Model

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {T : TriangulationB M}

/-- A triangulated space has a model in the lowest universe. -/
theorem small_of_triangulationB {X : Type u} [TopologicalSpace X] (T : TriangulationB X) :
    Small.{0} X :=
  small_map T.toHomeomorph.symm.toEquiv

/-- **The signs exist.**  Some signs on the top simplices of a `C¹` triangulation of an oriented
manifold with boundary make a fundamental cycle relative to the boundary. -/
theorem IsOfClass.exists_signedChain_isFundamentalCycle (hT : T.IsOfClass I 1)
    (o : Manifold.Orientation I M) {d : ℕ} (hd : finrank ℝ E = d + 1) :
    ∃ ε : T.Simplex (d + 1) → ℤˣ, Manifold.IsFundamentalCycle o (T.signedChain ε) := by
  have := small_of_triangulationB T
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := e.chartedSpacePullback (H := H)
  have := Homeomorph.isManifold_pullback (I := I) e 1
  obtain ⟨o₀, ho₀⟩ := Manifold.exists_orientation_comp (I := I) e (fun _ => rfl) o
  obtain ⟨ε, hε⟩ :=
    (hT.transfer e fun _ => rfl).exists_signedChain_isFundamentalCycle_aux o₀ hd
  exact ⟨ε, (signedChain_isFundamentalCycle_transfer_iff e (fun _ => rfl) ho₀ ε).2 hε⟩

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {T' : TriangulationB M'}

/-- **An orientation preserving injective map keeps the signs.**  If it carries the top simplex `s`
to the top simplex `s'`, in the same order of the vertices, fundamental signs give both the same
sign. -/
theorem IsOfClass.sign_eq_of_injective (hT : T.IsOfClass I 1) (hT' : T'.IsOfClass I' 1)
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {d : ℕ}
    {ε : T.Simplex (d + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    {ε' : T'.Simplex (d + 1) → ℤˣ} (hε' : Manifold.IsFundamentalCycle o' (T'.signedChain ε'))
    {f : M → M'} (hf : ContMDiff I I' 1 f) (hinj : Function.Injective f)
    (ho : ∀ x, I.IsInteriorPoint x → o.PreservesAt o' f x) {s : T.Simplex (d + 1)}
    {s' : T'.Simplex (d + 1)} (hs : ∀ y, s'.toSingular y = f (s.toSingular y)) :
    ε' s' = ε s := by
  have := small_of_triangulationB T
  have := small_of_triangulationB T'
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let e' : Shrink.{0} M' ≃ₜ M' := (Shrink.homeomorph M').symm
  let _ := e.chartedSpacePullback (H := H)
  let _ := e'.chartedSpacePullback (H := H')
  have := Homeomorph.isManifold_pullback (I := I) e 1
  have := Homeomorph.isManifold_pullback (I := I') e' 1
  obtain ⟨o₀, ho₀⟩ := Manifold.exists_orientation_comp (I := I) e (fun _ => rfl) o
  obtain ⟨o₀', ho₀'⟩ := Manifold.exists_orientation_comp (I := I') e' (fun _ => rfl) o'
  have he := Manifold.contMDiff_of_chartAt_eq (I := I) (n := 1) e fun _ => rfl
  have he' := Manifold.contMDiff_of_chartAt_eq (I := I') (n := 1) e'.symm
    (Manifold.chartAt_eq_symm e' fun _ => rfl)
  refine (hT.transfer e fun _ => rfl).sign_eq_of_injective_aux (hT'.transfer e' fun _ => rfl)
    ((signedChain_isFundamentalCycle_transfer_iff e (fun _ => rfl) ho₀ ε).1 hε)
    ((signedChain_isFundamentalCycle_transfer_iff e' (fun _ => rfl) ho₀' ε').1 hε')
    (f := e'.symm ∘ f ∘ e) (he'.comp (hf.comp he))
    (e'.symm.injective.comp (hinj.comp e.injective)) (fun x hx => ?_) fun y => ?_
  · have h1 := Manifold.preservesAt_of_chartAt_eq (I := I) e (fun _ => rfl) (ho₀ x)
    have h2 := ho _ ((Manifold.isInteriorPoint_iff_of_chartAt_eq e (fun _ => rfl) x).1 hx)
    have h3 : o'.PreservesAt o₀' e'.symm (f (e x)) :=
      Manifold.preservesAt_of_chartAt_eq e'.symm (Manifold.chartAt_eq_symm e' fun _ => rfl)
        (by rw [ho₀', e'.apply_symm_apply])
    exact Manifold.Orientation.PreservesAt.comp (f := f ∘ e) h3 (h2.comp h1 ((hf _).mdifferentiableAt one_ne_zero)
      ((he x).mdifferentiableAt one_ne_zero)) ((he' _).mdifferentiableAt one_ne_zero)
      (((hf.comp he) x).mdifferentiableAt one_ne_zero)
  · change e'.symm (s'.toSingular y) = e'.symm (f (e (e.symm (s.toSingular y))))
    rw [e.apply_symm_apply, hs]

/-- **The signs are unique.** -/
theorem IsOfClass.signs_unique (hT : T.IsOfClass I 1) {o : Manifold.Orientation I M} {d : ℕ}
    {ε ε' : T.Simplex (d + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle o (T.signedChain ε')) : ε' = ε :=
  funext fun _ => hT.sign_eq_of_injective hT hε hε' contMDiff_id Function.injective_id
    (fun x _ => o.preservesAt_id x) fun _ => rfl

end TriangulationB

end
