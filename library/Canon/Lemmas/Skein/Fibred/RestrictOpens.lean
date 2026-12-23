/-
Restricting a fibred map with a section to the part over an open subset of the base.
-/
import Canon.Lemmas.Skein.Fibred.ChartShrink
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Fibred maps over an open subset of the base

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface, with a section
`s`.  For an open subset `V` of `F` and the open subset `U` of `M` of the points over `V`, the
map `p` restricts to a map `U → V` and `s` to a section `V → U` of it.  The restricted pair is
again a smooth map with a smooth section, and the restricted map is again fibred: a fibre chart
of `p` can be shrunk to a fibre chart over a small round disc of the base inside `V`.  So every
statement about fibred maps with a section applies to the part of `M` over `V`.

## Main results

* `Skein.Fibred.IsFibreChart.exists_source_subset`: a fibre chart about a point over a given
  open subset of the base, with the domain of its base chart inside the subset.
* `Skein.Fibred.IsSectioned.restrict_opens`: the restriction of a smooth map with a smooth
  section.
* `Skein.Fibred.IsFibred.restrict_opens`: the restriction of a fibred map.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F]

/-! ### The restriction of a map with a section -/

section Sectioned

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' F]
  {p : M → F} {s : F → M}

/-- **The restriction of a smooth map with a smooth section.**  Let `(p, s)` be a smooth map
with a smooth section, `U` an open subset of the source and `V` an open subset of the base.
Maps `p' : U → V` and `s' : V → U` which are `p` and `s` on the underlying points form again a
smooth map with a smooth section. -/
theorem IsSectioned.restrict_opens (hps : IsSectioned I J p s) {U : TopologicalSpace.Opens M}
    {V : TopologicalSpace.Opens F} {p' : U → V} {s' : V → U} (hp' : ∀ x, (p' x : F) = p x)
    (hs' : ∀ y, (s' y : M) = s y) : IsSectioned I J p' s' := by
  refine ⟨fun y => Subtype.ext ?_, ?_, ?_, fun {x} hx => ?_, fun {y} hy => ?_⟩
  · rw [hp', hs', hps.proj_section]
  · refine (ContMDiff.subtypeVal_comp_iff V p').1 ?_
    have h1 : (Subtype.val ∘ p' : U → F) = p ∘ Subtype.val := funext hp'
    rw [h1]
    exact hps.contMDiff_proj.comp contMDiff_subtype_val
  · refine (ContMDiff.subtypeVal_comp_iff U s').1 ?_
    have h1 : (Subtype.val ∘ s' : V → M) = s ∘ Subtype.val := funext hs'
    rw [h1]
    exact hps.contMDiff_section.comp contMDiff_subtype_val
  · have h1 : J.IsInteriorPoint (p (x : M)) :=
      hps.isInteriorPoint_proj ((isInteriorPoint_opens_iff x).1 hx)
    rw [← hp'] at h1
    exact (isInteriorPoint_opens_iff (p' x)).2 h1
  · have h1 : I.IsInteriorPoint (s (y : F)) :=
      hps.isInteriorPoint_section ((isInteriorPoint_opens_iff y).1 hy)
    rw [← hs'] at h1
    exact (isInteriorPoint_opens_iff (s' y)).2 h1

end Sectioned

/-! ### Fibre charts over small discs -/

section Chart

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The differential at the origin of Mathlib's radial map of an inner product space onto the
ball of radius `r` about `c` is the homothety of ratio `r`. -/
theorem hasFDerivAt_univBall {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : V) {r : ℝ} (hr : 0 < r) :
    HasFDerivAt (OpenPartialHomeomorph.univBall c r) (r • ContinuousLinearMap.id ℝ V) 0 := by
  have hfun : (OpenPartialHomeomorph.univBall c r : V → V) =
      fun v => OpenPartialHomeomorph.univBall (0 : V) r v + c := by
    funext v
    have h1 : OpenPartialHomeomorph.univBall c r v = r • ((√(1 + ‖v‖ ^ 2))⁻¹ • v) +ᵥ c := by
      rw [OpenPartialHomeomorph.univBall, dif_pos hr]
      rfl
    rw [h1, univBall_zero_apply hr, vadd_eq_add, smul_smul]
  rw [hfun]
  exact (hasFDerivAt_univBall_zero hr).add_const c

/-- **A fibre chart inside an open subset of the base.**  Let `ψ` be a fibre chart over the
chart `e` of the base, `y` a point of the domain of `e` and `V` an open subset of the base which
contains `y`.  Then there is a fibre chart over a chart of the base whose domain contains `y`
and lies in `V`: the part of `ψ` over a small round disc about `y`. -/
theorem IsFibreChart.exists_source_subset (h : IsFibreChart o p e ψ) {y : F}
    (hy : y ∈ e.source) {V : Set F} (hV : IsOpen V) (hyV : y ∈ V) :
    ∃ e₁ ψ₁, IsFibreChart o p e₁ ψ₁ ∧ y ∈ e₁.source ∧ e₁.source ⊆ V := by
  have hS : IsOpen (e '' (e.source ∩ V)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hV) inter_subset_left
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hS (e y) ⟨y, ⟨hy, hyV⟩, rfl⟩
  let K : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    OpenPartialHomeomorph.univBall (e y) r
  have htgt : K.target = Metric.ball (e y) r := OpenPartialHomeomorph.univBall_target _ hr
  refine ⟨e.trans K.symm, _, h.comp_fibreShift_openPartialHomeomorph K
    (OpenPartialHomeomorph.univBall_source _ _) OpenPartialHomeomorph.contDiff_univBall
    (htgt ▸ OpenPartialHomeomorph.contDiffOn_univBall_symm) hr
    (hasFDerivAt_univBall (e y) hr), ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, htgt]
    exact ⟨hy, Metric.mem_ball_self hr⟩
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, htgt] at hx
    obtain ⟨x', ⟨hx', hx'V⟩, hxx'⟩ := hball hx.2
    rw [e.injOn hx.1 hx' hxx'.symm]
    exact hx'V

end Chart

/-! ### The restriction of a fibred map -/

section Fibred

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {p : M → F}

/-- **The restriction of a fibred map.**  Let `p : M → F` be a fibred map, `V` an open subset of
the base and `U` an open subset of `M` which contains every point over `V`.  A map `p' : U → V`
which is `p` on the underlying points is fibred, for the restricted orientation. -/
theorem IsFibred.restrict_opens (hfib : IsFibred o p) {U : TopologicalSpace.Opens M}
    {V : TopologicalSpace.Opens F} {p' : U → V} (hp' : ∀ x, (p' x : F) = p x)
    (hU : ∀ x : M, p x ∈ V → x ∈ U) : IsFibred (o.restrictOpens U) p' := by
  intro x hx
  obtain ⟨e, ψ, hψ, hpx⟩ := hfib (x : M) ((isInteriorPoint_opens_iff x).1 hx)
  have hxV : p (x : M) ∈ V := by
    rw [← hp']
    exact (p' x).2
  obtain ⟨e₁, ψ₁, h₁, hy, hsub⟩ := hψ.exists_source_subset hpx V.isOpen hxV
  have hne : Nonempty V := ⟨p' x⟩
  have htgt : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ e₁.target := fun v => by
    rw [h₁.target_eq]
    exact mem_univ v
  have hmem : ∀ q, ψ₁ q ∈ U := fun q => hU _ (by
    rw [h₁.proj]
    exact hsub (e₁.map_target (htgt _)))
  have htgt' : (e₁.subtypeRestr hne).target = univ := by
    refine eq_univ_of_forall fun v => ?_
    have h1 : e₁.symm v ∈ V := hsub (e₁.map_target (htgt v))
    have h2 := e₁.map_subtype_source hne (x := ⟨e₁.symm v, h1⟩) (e₁.map_target (htgt v))
    rwa [e₁.right_inv (htgt v)] at h2
  have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞
      (fun q => (⟨ψ₁ q, hmem q⟩ : U)) :=
    (ContMDiff.subtypeVal_comp_iff U _).1 h₁.contMDiff
  refine ⟨e₁.subtypeRestr hne, fun q => ⟨ψ₁ q, hmem q⟩,
    { target_eq := htgt'
      contMDiff := hsm
      preserves := fun q => preservesAt_restrictOpens_of_comp (hsm.mdifferentiableAt (by simp))
        (h₁.preserves q)
      injective := fun q q' hqq' => h₁.injective (congrArg Subtype.val hqq')
      isInteriorPoint := fun q => (isInteriorPoint_opens_iff _).2 (h₁.isInteriorPoint q)
      proj := fun q => ?_
      mem_range := fun x' hx' hpx' => ?_ }, ?_⟩
  · refine Subtype.ext ?_
    rw [hp']
    have h2 := e₁.subtypeRestr_symm_apply hne (y := !₂[q 0, q 1]) (by
      rw [htgt']
      exact mem_univ _)
    exact (h₁.proj q).trans h2.symm
  · rw [e₁.subtypeRestr_source] at hpx'
    have h2 : p (x' : M) ∈ e₁.source := by
      rw [← hp']
      exact hpx'
    obtain ⟨q, hq⟩ := h₁.mem_range (x' : M) ((isInteriorPoint_opens_iff x').1 hx') h2
    exact ⟨q, Subtype.ext hq⟩
  · rw [e₁.subtypeRestr_source]
    change (p' x : F) ∈ e₁.source
    rw [hp']
    exact hy

end Fibred

end Skein.Fibred
