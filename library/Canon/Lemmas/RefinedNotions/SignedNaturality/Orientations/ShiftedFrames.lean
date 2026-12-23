/-
The translation of the rectangle of a flat pair carries the turned frames to themselves.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.PushedSystems
import Canon.Lemmas.FloerAnalysis.OneHandle.MappedDisc
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.FlatPairs

/-!
# Shifted frames

The translation by minus one in the coordinate of a flat pair carries the right half of the
rectangle to the left one.  It exchanges the two lower circles and moves the upper ones along
themselves.  With the identity near the other circles it is a partial biholomorphism, and it carries
the frames of the two tori at the end of the turn to themselves.

## Main definitions

* `RefinedNotions.SignedNaturality.IsShift`: the translation.

## Main results

* `RefinedNotions.SignedNaturality.IsFlatPair.exists_isShift`: it exists.
* `RefinedNotions.SignedNaturality.IsShift.carriesTori`: it carries the framed tori to themselves.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov FarFloer.Signs
open FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.IndexBridge FloerAnalysis.Transport
open FarFloer.Sutured SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace RefinedNotions.SignedNaturality

section Derivative

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {χ : OpenPartialHomeomorph S ℂ}

/-- The velocity in a chart is the velocity times the derivative of the chart. -/
theorem derivFactor_mul_velocity (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {s : Circle}
    (hs : c s ∈ χ.source) :
    derivFactor χ (c s) ≠ 0 ∧ derivFactor χ (c s) * velocity c s = chartVelocity χ c s := by
  obtain ⟨h1, h2⟩ := chartVelocity_eq hχ hc hs
  have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) χ (c s) :=
    (contMDiffAt_of_mem_maximalAtlas hχ hs).mdifferentiableAt (by simp)
  have h4 : deriv (χ ∘ (chartAt ℂ (c s)).symm) (chartAt ℂ (c s) (c s)) = derivFactor χ (c s) :=
    (hasFDerivAt_chart h3).hasDerivAt.deriv.trans (mul_one _)
  rw [← h4]
  exact ⟨h1, h2.symm⟩

end Derivative

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- **The frame of a torus carried by a partial biholomorphism** that carries its points to points
of the torus with the circles in another order. -/
theorem pushDeriv_torusFrame {e : OpenPartialHomeomorph S S}
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    {c : Fin d → Circle → S} {σ τ : Fin d → Circle} (hσ : ∀ k, c k (σ k) ∈ e.source)
    {ρ : Equiv.Perm (Fin d)} (hρ : (fun k => c k (τ k)) = (fun k => e (c k (σ k))) ∘ ρ)
    {M N : Matrix (Fin d) (Fin d) ℝ} {v w : Fin d → ℂ}
    (h : ∀ k, derivFactor e (c (ρ k) (σ (ρ k))) *
      ((M.map fun r : ℝ => (r : ℂ)).mulVec v (ρ k) * velocity (c (ρ k)) (σ (ρ k))) =
        (N.map fun r : ℝ => (r : ℂ)).mulVec w k * velocity (c k) (τ k)) :
    pushDeriv (Stab.mapPoints d e) (mk fun k => c k (σ k)) (torusFrame c σ M v) =
      torusFrame c τ N w := by
  have hm : mk (fun k => c k (σ k)) ∈ (Stab.mapPoints d e).source := fun p hp => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
    exact hσ k
  have h1 : pushDeriv (Stab.mapPoints d e) (mk fun k => c k (σ k)) (torusFrame c σ M v) =
      quotientDeriv mk (fun k => e (c k (σ k))) fun k => derivFactor e (c k (σ k)) *
        ((M.map fun r : ℝ => (r : ℂ)).mulVec v k * velocity (c k) (σ k)) := by
    simp only [pushDeriv]
    rw [mfderiv_real_eq (((Stab.contMDiffOn_mapPoints he hes).contMDiffAt
      ((Stab.mapPoints d e).open_source.mem_nhds hm)).mdifferentiableAt (by simp)),
      torusFrame_apply]
    exact (OneHandle.mfderiv_mapPoints_mk he hes hσ _).trans
      (congrArg _ (funext fun k => mfderiv_eq_mul _ _ _))
  rw [h1, torusFrame_apply, torusVector, hρ,
    ← quotientDeriv_comp_perm (SymmetricProductSpace.contMDiff_mk.mdifferentiable one_ne_zero)
      SymmetricProductSpace.mk_eq_mk_iff _ ρ]
  exact congrArg _ (funext h)

variable {a b : Fin d → Circle → S} {κ ς : Fin d} {δ : ℝ} {χ : OpenPartialHomeomorph S ℂ}

/-- The *shift* of a flat pair: a partial biholomorphism that is the translation by minus one near
the right half of the rectangle and the identity near the other circles. -/
structure IsShift (a b : Fin d → Circle → S) (κ ς : Fin d) (δ : ℝ) (χ : OpenPartialHomeomorph S ℂ)
    (e : OpenPartialHomeomorph S S) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
  mem_source : ∀ z ∈ Icc (1 : ℝ) 2 ×ℂ Icc (0 : ℝ) 1, χ.symm z ∈ e.source
  range_subset : ∀ k, k ≠ κ → k ≠ ς → range (a k) ⊆ e.source
  apply_eq : ∀ z ∈ flatWindow δ, e (χ.symm z) = χ.symm (z - 1)
  apply_eq_self : ∀ p ∉ χ.symm '' flatWindow δ, e p = p
  source_subset : ∀ p ∈ e.source, p ∈ χ.symm '' (Ioo (1 - δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ)) ∨
    p ∉ closure (χ.symm '' flatWindow δ) ∧ ∀ k, k = κ ∨ k = ς → p ∉ range (a k) ∪ range (b k)

/-- The translation by minus one in a chart. -/
def chartShift (χ : OpenPartialHomeomorph S ℂ) : OpenPartialHomeomorph S S :=
  (χ ≫ₕ (Homeomorph.addRight (-1 : ℂ)).toOpenPartialHomeomorph) ≫ₕ χ.symm

omit [RiemannSurface S] [Nonempty S] in
/-- The translation is holomorphic. -/
theorem contMDiffOn_chartShift (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (chartShift χ) (chartShift χ).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (chartShift χ).symm (chartShift χ).target := by
  have h (c : ℂ) {s : Set S} (hs : s ⊆ χ.source) (hs' : ∀ p ∈ s, χ p + c ∈ χ.target) :
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (fun p => χ.symm (χ p + c)) s :=
    (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp
      (((contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hχ)).mono hs) hs'
  exact ⟨h (-1) (fun p hp => hp.1.1) fun p hp => hp.2,
    h (- -1) (fun p hp => hp.1) fun p hp => hp.2.2⟩

/-- **The shift** of a flat pair. -/
theorem IsFlatPair.exists_isShift (h : IsFlatPair a b κ ς δ χ) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {ρ : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ) (hρ' : ρ < 1) :
    ∃ e : OpenPartialHomeomorph S S, IsShift a b κ ς ρ χ e := by
  classical
  have htgt := (flatWindow_mono hρδ.le).trans h.subset_target
  set R := Ioo (1 - ρ) (2 + ρ) ×ℂ Ioo (-ρ) (1 + ρ)
  have hR : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRw : R ⊆ flatWindow ρ := fun z hz => ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
  set f : S → S := fun p => if p ∈ χ.symm '' flatWindow ρ then χ.symm (χ p - 1) else p
  have hf (z : ℂ) (hz : z ∈ flatWindow ρ) : f (χ.symm z) = χ.symm (z - 1) := by
    simp only [f]
    rw [if_pos ⟨z, hz, rfl⟩, χ.right_inv (htgt hz)]
  have hf' (p : S) (hp : p ∉ χ.symm '' flatWindow ρ) : f p = p := if_neg hp
  -- the domain
  set C : Set S := closure (χ.symm '' flatWindow ρ) ∪
    ((range (a κ) ∪ range (b κ)) ∪ (range (a ς) ∪ range (b ς)))
  have hC : IsClosed C := isClosed_closure.union
    (((isCompact_range (ha.continuous κ)).isClosed.union
      (isCompact_range (hb.continuous κ)).isClosed).union
      ((isCompact_range (ha.continuous ς)).isClosed.union
        (isCompact_range (hb.continuous ς)).isClosed))
  have hRo : IsOpen (χ.symm '' R) :=
    χ.symm.isOpen_image_of_subset_source hR (hRw.trans htgt)
  have hloc (Φ : OpenPartialHomeomorph S S) (h1 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω Φ Φ.source)
      (h2 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω Φ.symm Φ.target) {s : Set S} (hs : IsOpen s) (x : S)
      (hx : x ∈ Φ.source) (hxs : x ∈ s) (he : EqOn f Φ s) :
      IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω f x :=
    ⟨{ toPartialEquiv := (Φ.restrOpen s hs).toPartialEquiv
       open_source := (Φ.restrOpen s hs).open_source
       open_target := (Φ.restrOpen s hs).open_target
       contMDiffOn_toFun := h1.mono inter_subset_left
       contMDiffOn_invFun := h2.mono fun p hp => hp.1 }, ⟨hx, hxs⟩, fun p hp => he hp.2⟩
  have hs := contMDiffOn_chartShift h.chart_mem
  have hR1 (z : ℂ) (hz : z ∈ R) : z - 1 ∈ flatWindow ρ := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im] <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hsh (z : ℂ) (hz : z ∈ R) : χ.symm z ∈ (chartShift χ).source ∧
      chartShift χ (χ.symm z) = χ.symm (z - 1) := by
    have h1 := χ.right_inv (htgt (hRw hz))
    refine ⟨⟨⟨χ.map_target (htgt (hRw hz)), trivial⟩, ?_⟩, congrArg (fun w => χ.symm (w + -1)) h1⟩
    show χ (χ.symm z) + -1 ∈ χ.target
    rw [h1]
    exact htgt (hR1 z hz)
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω f (χ.symm '' R ∪ Cᶜ) := by
    rintro ⟨p, ⟨z, hz, rfl⟩ | hp⟩
    · refine hloc _ hs.1 hs.2 hRo _ (hsh z hz).1 ⟨z, hz, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [hf w (hRw hw), (hsh w hw).2]
    · exact hloc (.refl S) contMDiffOn_id contMDiffOn_id hC.isOpen_compl _ trivial hp fun q hq =>
        hf' q fun hq' => hq (.inl (subset_closure hq'))
  set K : Set S := χ.symm '' (Icc (1 : ℝ) 2 ×ℂ Icc (0 : ℝ) 1) ∪
    ⋃ k ∈ {k | k ≠ κ ∧ k ≠ ς}, range (a k)
  have hQ : Icc (1 : ℝ) 2 ×ℂ Icc (0 : ℝ) 1 ⊆ R := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hKc : IsCompact K :=
    ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
      (χ.continuousOn_symm.mono (hQ.trans (hRw.trans htgt)))).union
      ((toFinite {k | k ≠ κ ∧ k ≠ ς}).isCompact_biUnion fun k _ =>
        isCompact_range (ha.continuous k))
  have hcl : closure (χ.symm '' flatWindow ρ) ⊆ χ.symm '' flatWindow δ := by
    have h1 : Icc (-ρ) (2 + ρ) ×ℂ Icc (-ρ) (1 + ρ) ⊆ flatWindow δ := fun z hz =>
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    refine (closure_minimal (image_mono fun z hz => ?_)
      ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (χ.continuousOn_symm.mono
        (h1.trans h.subset_target))).isClosed).trans (image_mono h1)
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1.le, hz.2.2.le⟩
  have hoff (k : Fin d) (hk : k ≠ κ ∧ k ≠ ς) : range (a k) ⊆ Cᶜ := by
    have hne {j : Fin d} {s t : Circle} (hkj : k ≠ j) (hj : j = κ ∨ j = ς) : a k s ≠ b j t :=
      fun e => (h.eq_or k j s t e).elim hkj fun h => h.1.elim hk.1 hk.2
    rintro _ ⟨s, rfl⟩ (hs | (⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩ | ⟨t, ht⟩)
    · exact disjoint_left.1 (h.disjoint k hk.1 hk.2) (.inl ⟨s, rfl⟩) (hcl hs)
    · exact disjoint_left.1 (ha.disjoint hk.1) ⟨s, rfl⟩ ⟨t, ht⟩
    · exact hne hk.1 (.inl rfl) ht.symm
    · exact disjoint_left.1 (ha.disjoint hk.2) ⟨s, rfl⟩ ⟨t, ht⟩
    · exact hne hk.2 (.inr rfl) ht.symm
  have hKΩ : K ⊆ χ.symm '' R ∪ Cᶜ :=
    union_subset_union (image_mono hQ) (iUnion₂_subset hoff)
  have hfix (q : S) (hq : q ∈ ⋃ k ∈ {k | k ≠ κ ∧ k ≠ ς}, range (a k)) :
      q ∉ χ.symm '' flatWindow ρ ∧ f q = q := by
    obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 hq
    have h1 : q ∉ χ.symm '' flatWindow ρ := fun h => hoff k hk hq (.inl (subset_closure h))
    exact ⟨h1, hf' q h1⟩
  have hinj : InjOn f K := by
    rintro _ (⟨z, hz, rfl⟩ | hp) q (⟨w, hw, rfl⟩ | hq) e
    · rw [hf z (hRw (hQ hz)), hf w (hRw (hQ hw))] at e
      rw [sub_left_injective (χ.symm.injOn (htgt (hR1 z (hQ hz))) (htgt (hR1 w (hQ hw))) e)]
    · rw [hf z (hRw (hQ hz)), (hfix q hq).2] at e
      exact absurd ⟨_, hR1 z (hQ hz), e⟩ (hfix q hq).1
    · rw [hf w (hRw (hQ hw)), (hfix _ hp).2] at e
      exact absurd ⟨_, hR1 w (hQ hw), e.symm⟩ (hfix _ hp).1
    · rwa [(hfix _ hp).2, (hfix q hq).2] at e
  obtain ⟨e, hKe, hes, hef, h1, h2⟩ := exists_piece (hRo.union hC.isOpen_compl) hlocal hKc hKΩ hinj
  refine ⟨e, h1, h2, fun z hz => hKe (.inl ⟨z, hz, rfl⟩), fun k hk hk' =>
    (subset_iUnion₂_of_subset k ⟨hk, hk'⟩ subset_rfl).trans (subset_union_right.trans hKe),
    fun z hz => hef ▸ hf z hz, fun p hp => hef ▸ hf' p hp, fun p hp => (hes hp).imp id fun hp =>
      ⟨fun h => hp (.inl h), fun k hk h' => hp (.inr ?_)⟩⟩
  rcases hk with rfl | rfl
  exacts [.inl h', .inr h']

section Points

variable {ρ : ℝ} {e : OpenPartialHomeomorph S S} (he : IsShift a b κ ς ρ χ e)
  (h : IsFlatPair a b κ ς δ χ) (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (hρ' : ρ ≤ 1 / 2)
include he h hρ hρδ hρ'

omit [RiemannSurface S] [Nonempty S] in
/-- The shift carries the line `1` of the circle `κ` to the line `0` of `ς`. -/
theorem IsShift.exists_kept {s : Circle} (hs : a κ s ∈ e.source) :
    ∃ x ∈ Ioo (-ρ) (1 + ρ), a κ s = χ.symm ⟨1, x⟩ ∧ ∃ t, a ς t = χ.symm ⟨0, x⟩ ∧
      e (a κ s) = a ς t := by
  obtain ⟨z, hz, hzs⟩ :=
    (he.source_subset _ hs).resolve_right fun h => h.2 κ (.inl rfl) (.inl ⟨s, rfl⟩)
  have hzw : z ∈ flatWindow ρ := ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
  have h1 := ((h.kept z (flatWindow_mono hρδ hzw)).1 ⟨_, hzs.symm⟩).resolve_left fun h1 => by
    linarith [hz.1.1]
  obtain ⟨t, ht⟩ := (h.old ⟨0, z.im⟩ (flatWindow_mono hρδ ⟨⟨by simpa using hρ, by simp; linarith⟩,
    hz.2⟩)).2 (.inl rfl)
  refine ⟨z.im, hz.2, hzs.symm.trans (congrArg _ (Complex.ext h1 rfl)), t, ht, ?_⟩
  rw [← hzs, he.apply_eq z hzw, ht]
  exact congrArg _ (Complex.ext (by simp [h1]) (by simp))

omit [RiemannSurface S] [Nonempty S] in
/-- The shift carries the line `2` of the circle `ς` to the line `1` of `κ`. -/
theorem IsShift.exists_old {s : Circle} (hs : a ς s ∈ e.source) :
    ∃ y ∈ Ioo (-ρ) (1 + ρ), a ς s = χ.symm ⟨2, y⟩ ∧ ∃ t, a κ t = χ.symm ⟨1, y⟩ ∧
      e (a ς s) = a κ t := by
  obtain ⟨z, hz, hzs⟩ :=
    (he.source_subset _ hs).resolve_right fun h => h.2 ς (.inr rfl) (.inl ⟨s, rfl⟩)
  have hzw : z ∈ flatWindow ρ := ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
  have h1 := ((h.old z (flatWindow_mono hρδ hzw)).1 ⟨_, hzs.symm⟩).resolve_left fun h1 => by
    linarith [hz.1.1]
  obtain ⟨t, ht⟩ := (h.kept ⟨1, z.im⟩ (flatWindow_mono hρδ ⟨⟨by simp; linarith, by simp; linarith⟩,
    hz.2⟩)).2 (.inr rfl)
  refine ⟨z.im, hz.2, hzs.symm.trans (congrArg _ (Complex.ext h1 rfl)), t, ht, ?_⟩
  rw [← hzs, he.apply_eq z hzw, ht]
  exact congrArg _ (Complex.ext (by norm_num [h1]) (by simp))

omit [RiemannSurface S] [Nonempty S] in
/-- The shift moves the two upper circles along themselves. -/
theorem IsShift.exists_above {k : Fin d} {v : ℝ} (hk : k = κ ∧ v = 0 ∨ k = ς ∧ v = 1) {s : Circle}
    (hs : b k s ∈ e.source) : ∃ x ∈ Ioo (1 - ρ) (2 + ρ), b k s = χ.symm ⟨x, v⟩ ∧
      ∃ t, b k t = χ.symm ⟨x - 1, v⟩ ∧ e (b k s) = b k t := by
  have hv : v ∈ Ioo (-ρ) (1 + ρ) := by
    rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> constructor <;> linarith
  have hkv (z : ℂ) (hz : z ∈ flatWindow ρ) : χ.symm z ∈ range (b k) ↔ z.im = v := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h.inner z (flatWindow_mono hρδ hz), h.outer z (flatWindow_mono hρδ hz)]
  obtain ⟨z, hz, hzs⟩ := (he.source_subset _ hs).resolve_right fun h =>
    h.2 k (hk.imp And.left And.left) (.inr ⟨s, rfl⟩)
  have hzw : z ∈ flatWindow ρ := ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
  have h1 := (hkv z hzw).1 ⟨_, hzs.symm⟩
  obtain ⟨t, ht⟩ := (hkv ⟨z.re - 1, v⟩ ⟨⟨by simp; linarith [hz.1.1], by simp; linarith [hz.1.2]⟩,
    hv⟩).2 rfl
  refine ⟨z.re, hz.1, hzs.symm.trans (congrArg _ (Complex.ext rfl h1)), t, ht, ?_⟩
  rw [← hzs, he.apply_eq z hzw, ht]
  exact congrArg _ (Complex.ext (by simp) (by simp [h1]))

omit [RiemannSurface S] [Nonempty S] hρ hρ' in
/-- The shift rests on the other circles. -/
theorem IsShift.apply_other {k : Fin d} (hk : k ≠ κ) (hk' : k ≠ ς) {p : S}
    (hp : p ∈ range (a k) ∪ range (b k)) : e p = p :=
  he.apply_eq_self _ fun h' =>
    disjoint_left.1 (h.disjoint k hk hk') hp (image_mono (flatWindow_mono hρδ) h')

omit [RiemannSurface S] [Nonempty S] in
/-- The shift carries the lower torus to itself and exchanges two circles. -/
theorem IsShift.exists_lower {σ : Fin d → Circle} (hσ : ∀ k, a k (σ k) ∈ e.source) :
    ∃ (τ : Fin d → Circle) (x y : ℝ),
      (fun k => a k (τ k)) = (fun k => e (a k (σ k))) ∘ Equiv.swap κ ς ∧
      (∀ k, k ≠ κ → k ≠ ς → τ k = σ k) ∧ x ∈ Ioo (-ρ) (1 + ρ) ∧ y ∈ Ioo (-ρ) (1 + ρ) ∧
      a κ (σ κ) = χ.symm ⟨1, x⟩ ∧ a ς (σ ς) = χ.symm ⟨2, y⟩ ∧
      a κ (τ κ) = χ.symm ⟨1, y⟩ ∧ a ς (τ ς) = χ.symm ⟨0, x⟩ := by
  obtain ⟨x, hx, hκ, t, ht, het⟩ := he.exists_kept h hρ hρδ hρ' (hσ κ)
  obtain ⟨y, hy, hς, s, hs, hes⟩ := he.exists_old h hρ hρδ hρ' (hσ ς)
  obtain ⟨τ, rfl, rfl, hτ⟩ : ∃ τ : Fin d → Circle, τ κ = s ∧ τ ς = t ∧
      ∀ k, k ≠ κ → k ≠ ς → τ k = σ k :=
    ⟨fun k => if k = κ then s else if k = ς then t else σ k, if_pos rfl, by simp [h.ne.symm],
      fun k h1 h2 => by simp [h1, h2]⟩
  refine ⟨τ, x, y, funext fun k => ?_, hτ, hx, hy, hκ, hς, hs, ht⟩
  rw [Function.comp_apply]
  by_cases hk : k = κ
  · rw [hk, Equiv.swap_apply_left, hes]
  · by_cases hk' : k = ς
    · rw [hk', Equiv.swap_apply_right, het]
    · rw [Equiv.swap_apply_of_ne_of_ne hk hk', hτ k hk hk',
        he.apply_other h hρδ hk hk' (.inl ⟨_, rfl⟩)]

omit [RiemannSurface S] [Nonempty S] in
/-- The shift carries the upper torus to itself. -/
theorem IsShift.exists_upper {σ : Fin d → Circle} (hσ : ∀ k, b k (σ k) ∈ e.source) :
    ∃ (τ : Fin d → Circle) (x y : ℝ), (fun k => b k (τ k)) = (fun k => e (b k (σ k))) ∧
      (∀ k, k ≠ κ → k ≠ ς → τ k = σ k) ∧ x ∈ Ioo (1 - ρ) (2 + ρ) ∧ y ∈ Ioo (1 - ρ) (2 + ρ) ∧
      b κ (σ κ) = χ.symm ⟨x, 0⟩ ∧ b ς (σ ς) = χ.symm ⟨y, 1⟩ ∧
      b κ (τ κ) = χ.symm ⟨x - 1, 0⟩ ∧ b ς (τ ς) = χ.symm ⟨y - 1, 1⟩ := by
  obtain ⟨x, hx, hκ, s, hs, hes⟩ := he.exists_above h hρ hρδ hρ' (.inl ⟨rfl, rfl⟩) (hσ κ)
  obtain ⟨y, hy, hς, t, ht, het⟩ := he.exists_above h hρ hρδ hρ' (.inr ⟨rfl, rfl⟩) (hσ ς)
  obtain ⟨τ, rfl, rfl, hτ⟩ : ∃ τ : Fin d → Circle, τ κ = s ∧ τ ς = t ∧
      ∀ k, k ≠ κ → k ≠ ς → τ k = σ k :=
    ⟨fun k => if k = κ then s else if k = ς then t else σ k, if_pos rfl, by simp [h.ne.symm],
      fun k h1 h2 => by simp [h1, h2]⟩
  refine ⟨τ, x, y, funext fun k => ?_, hτ, hx, hy, hκ, hς, hs, ht⟩
  by_cases hk : k = κ
  · rw [hk, hes]
  · by_cases hk' : k = ς
    · rw [hk', het]
    · rw [hτ k hk hk', he.apply_other h hρδ hk hk' (.inr ⟨_, rfl⟩)]

omit [RiemannSurface S] [Nonempty S] in
/-- The derivative of the shift in the window, in the chart. -/
theorem IsShift.derivFactor_mul {z : ℂ} (hz : z ∈ Ioo (1 - ρ) (2 + ρ) ×ℂ Ioo (-ρ) (1 + ρ))
    (hzs : χ.symm z ∈ e.source) :
    derivFactor χ (χ.symm (z - 1)) * derivFactor e (χ.symm z) = derivFactor χ (χ.symm z) := by
  have hzw : z ∈ flatWindow ρ := ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
  have hzw' : z - 1 ∈ flatWindow ρ := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im] <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have htgt := (flatWindow_mono hρδ).trans h.subset_target
  have hχ {w : ℂ} (hw : w ∈ flatWindow ρ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) χ (χ.symm w) :=
    (contMDiffAt_of_mem_maximalAtlas h.chart_mem (χ.map_target (htgt hw))).mdifferentiableAt
      (by simp)
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (χ.symm z) :=
    (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hzs)).mdifferentiableAt (by simp)
  have hev : (χ ∘ e : S → ℂ) =ᶠ[𝓝 (χ.symm z)] (fun w : ℂ => w - 1) ∘ χ := by
    have h1 : ∀ᶠ w in 𝓝 z, w ∈ flatWindow ρ ∧ w - 1 ∈ flatWindow ρ :=
      ((isOpen_Ioo.reProdIm isOpen_Ioo).eventually_mem hzw).and
        ((continuous_id.sub continuous_const).continuousAt.eventually_mem
          ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hzw'))
    have h2 := χ.continuousAt (χ.map_target (htgt hzw))
    rw [ContinuousAt, χ.right_inv (htgt hzw)] at h2
    filter_upwards [h2.eventually h1, χ.open_source.eventually_mem (χ.map_target (htgt hzw))]
      with p hp hps
    have h3 := he.apply_eq _ hp.1
    rw [χ.left_inv hps] at h3
    rw [Function.comp_apply, h3, χ.right_inv (htgt hp.2), Function.comp_apply]
  have h1 := hev.mfderiv_eq (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))
  rw [mfderiv_comp (χ.symm z) (by rw [he.apply_eq _ hzw]; exact hχ hzw') hd,
    mfderiv_comp (I' := 𝓘(ℂ)) (χ.symm z) (by
      exact (differentiableAt_id.sub_const 1).mdifferentiableAt) (hχ hzw), mfderiv_eq_fderiv,
    fderiv_sub_const, fderiv_fun_id] at h1
  rw [← he.apply_eq _ hzw]
  exact (mfderiv_eq_mul χ _ _).symm.trans (DFunLike.congr_fun h1 (1 : ℂ))

omit [RiemannSurface S] [Nonempty S] in
/-- The shift rests near the other circles. -/
theorem IsShift.derivFactor_eq_one {k : Fin d} (hk : k ≠ κ) (hk' : k ≠ ς) {p : S}
    (hp : p ∈ e.source) (hpk : p ∈ range (a k) ∪ range (b k)) : derivFactor e p = 1 := by
  have h1 : p ∉ χ.symm '' flatWindow ρ := fun h' =>
    disjoint_left.1 (h.disjoint k hk hk') hpk (image_mono (flatWindow_mono hρδ) h')
  have h2 : p ∉ closure (χ.symm '' flatWindow ρ) := by
    refine ((he.source_subset p hp).resolve_left fun h' => h1 ?_).1
    obtain ⟨z, hz, hzp⟩ := h'
    exact ⟨z, ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩, hzp⟩
  have h3 : (e : S → S) =ᶠ[𝓝 p] id := by
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem h2] with q hq
    exact he.apply_eq_self q fun h' => hq (subset_closure h')
  rw [derivFactor, h3.mfderiv_eq, mfderiv_id]
  rfl

end Points

section Directions

variable {ρ : ℝ} {T : SlideTurns a b κ ς} (hT : T.IsFlat ρ χ)
include hT

omit [RiemannSurface S] [Nonempty S] in
/-- The product of two directions in the window. -/
theorem SlideTurns.IsFlat.direction_mul {k : Fin d} (hk : k = κ ∨ k = ς) {s t : Circle} {z w : ℂ}
    (hz : z ∈ flatWindow ρ) (hw : w ∈ flatWindow ρ) (hs : a k s = χ.symm z)
    (ht : a k t = χ.symm w) : ∃ r > 0, T.direction k s * T.direction k t =
      r * ((chartVelocity χ (a k) s).im * (chartVelocity χ (a k) t).im) := by
  have key {u : Circle} {x : ℂ} (hx : x ∈ flatWindow ρ) (hu : a k u = χ.symm x) :
      T.direction k u = -(Real.exp (T.lower k u) * (chartVelocity χ (a k) u).im) := by
    have h1 := congrArg Complex.im (hT.exp_lower_mul k u hk ⟨x, hx, hu.symm⟩)
    rw [Complex.im_ofReal_mul, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re] at h1
    rw [h1, neg_neg]
  refine ⟨Real.exp (T.lower k s) * Real.exp (T.lower k t), by positivity, ?_⟩
  rw [key hz hs, key hw ht]
  ring

variable (h : IsFlatPair a b κ ς δ χ) (hρ : 0 < ρ) (hρδ : ρ ≤ δ)
include h hρ hρδ

omit [RiemannSurface S] [Nonempty S] in
/-- On the line `1` the direction is constant, and on the lines `0` and `2` there are opposite
directions. -/
theorem SlideTurns.IsFlat.direction_eq {x y : ℝ} (hx : x ∈ Ioo (-ρ) (1 + ρ))
    (hy : y ∈ Ioo (-ρ) (1 + ρ)) {s t s' t' : Circle} (hs : a κ s = χ.symm ⟨1, x⟩)
    (ht : a κ t = χ.symm ⟨1, y⟩) (hs' : a ς s' = χ.symm ⟨2, y⟩) (ht' : a ς t' = χ.symm ⟨0, x⟩) :
    T.direction κ t = T.direction κ s ∧ T.direction ς t' = -T.direction ς s' := by
  have hmem {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 2) (hv : v ∈ Ioo (-ρ) (1 + ρ)) :
      (⟨u, v⟩ : ℂ) ∈ flatWindow ρ := ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, hv⟩
  have h1 := hmem (show (1 : ℝ) ∈ _ by norm_num) hx
  have h2 := hmem (show (1 : ℝ) ∈ _ by norm_num) hy
  have h3 := hmem (show (2 : ℝ) ∈ _ by norm_num) hy
  have h4 := hmem (show (0 : ℝ) ∈ _ by norm_num) hx
  have hsub := flatWindow_mono hρδ
  have hre {z : ℂ} (hz : z ∈ flatWindow ρ) {p : S} (hp : p = χ.symm z) : (χ p).re = z.re := by
    rw [hp, χ.right_inv (h.subset_target (hsub hz))]
  constructor
  · obtain ⟨r, hr, e⟩ := hT.direction_mul (.inl rfl) h1 h2 hs ht
    have h5 := mul_pos hr (h.kept_turn s t ⟨_, hsub h1, hs.symm⟩ ⟨_, hsub h2, ht.symm⟩ (hre h1 hs)
      (hre h2 ht))
    rw [← e] at h5
    rcases hT.eq_one_or κ s (.inl rfl) ⟨_, h1, hs.symm⟩ with h6 | h6 <;>
      rcases hT.eq_one_or κ t (.inl rfl) ⟨_, h2, ht.symm⟩ with h7 | h7 <;> rw [h6, h7] at h5 ⊢ <;>
      linarith
  · obtain ⟨r, hr, e⟩ := hT.direction_mul (.inr rfl) h4 h3 ht' hs'
    have h5 := mul_neg_of_pos_of_neg hr (h.old_turn t' s' ⟨_, hsub h4, ht'.symm⟩
      ⟨_, hsub h3, hs'.symm⟩ (hre h4 ht') (hre h3 hs'))
    rw [← e] at h5
    rcases hT.eq_one_or ς t' (.inr rfl) ⟨_, h4, ht'.symm⟩ with h6 | h6 <;>
      rcases hT.eq_one_or ς s' (.inr rfl) ⟨_, h3, hs'.symm⟩ with h7 | h7 <;> rw [h6, h7] at h5 ⊢ <;>
      linarith

end Directions

section Frames

variable {ρ : ℝ} {e : OpenPartialHomeomorph S S} (he : IsShift a b κ ς ρ χ e)
  (h : IsFlatPair a b κ ς δ χ) (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (hρ' : ρ ≤ 1 / 2)
include he h hρ hρδ hρ'

omit [Nonempty S] in
/-- A velocity carried by the shift, read in the chart. -/
theorem IsShift.eq_of_chartVelocity {c c' : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c' (Circle.exp θ)) {s t : Circle} {z : ℂ}
    (hz : z ∈ Ioo (1 - ρ) (2 + ρ) ×ℂ Ioo (-ρ) (1 + ρ)) (hs : c s = χ.symm z) (hse : c s ∈ e.source)
    (ht : c' t = χ.symm (z - 1)) {m n : ℂ}
    (hmn : m * chartVelocity χ c s = n * chartVelocity χ c' t) :
    derivFactor e (c s) * (m * velocity c s) = n * velocity c' t := by
  have hzw' : z - 1 ∈ flatWindow ρ := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im] <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have htgt := (flatWindow_mono hρδ).trans h.subset_target
  have h1 := derivFactor_mul_velocity h.chart_mem hc (s := s)
    (hs ▸ χ.map_target (htgt ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩))
  have h2 := derivFactor_mul_velocity h.chart_mem hc' (s := t) (ht ▸ χ.map_target (htgt hzw'))
  have h3 := he.derivFactor_mul h hρ hρδ hρ' hz (hs ▸ hse)
  rw [← ht, ← hs] at h3
  refine mul_left_cancel₀ h2.1 ?_
  linear_combination (m * velocity c s) * h3 + m * h1.2 + hmn - n * h2.2

variable {T : SlideTurns a b κ ς} (hT : T.IsFlat ρ χ)
include hT

/-- **The shift carries the lower frames** of the full turn to themselves. -/
theorem IsShift.pushDeriv_lower (ha : IsSmoothFamily a) {σ : Fin d → Circle}
    (hσ : ∀ k, a k (σ k) ∈ e.source) : ∃ τ : Fin d → Circle,
      Stab.mapPoints d e (SymmetricProductSpace.mk fun k => a k (σ k)) =
        SymmetricProductSpace.mk (fun k => a k (τ k)) ∧
      ∀ v, pushDeriv (Stab.mapPoints d e) (SymmetricProductSpace.mk fun k => a k (σ k))
        (torusFrame a σ (T.lowerMatrix 1 σ) v) = torusFrame a τ (T.lowerMatrix 1 τ) v := by
  obtain ⟨τ, x, y, h1, h2, hx, hy, hκ, hς, hκ', hς'⟩ := he.exists_lower h hρ hρδ hρ' hσ
  obtain ⟨e1, e2⟩ := hT.direction_eq h hρ hρδ hx hy hκ hκ' hς hς'
  refine ⟨τ, (map_mk e _).trans ((mk_eq_mk_iff _ _).2 ⟨_, h1⟩), fun v =>
    pushDeriv_torusFrame he.contMDiffOn he.contMDiffOn_symm hσ h1 fun k => ?_⟩
  have hc (k : Fin d) := (ha.2 k).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hmem {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 2) (hv : v ∈ Ioo (-ρ) (1 + ρ)) :
      (⟨u, v⟩ : ℂ) ∈ flatWindow ρ := ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, hv⟩
  have hsgn {k : Fin d} (hk : k = κ ∨ k = ς) {s : Circle} {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 2)
      (hv : v ∈ Ioo (-ρ) (1 + ρ)) (hs : a k s = χ.symm ⟨u, v⟩) :=
    (⟨hT.exp_lower_mul k s hk ⟨_, hmem hu hv, hs.symm⟩,
      hT.eq_one_or k s hk ⟨_, hmem hu hv, hs.symm⟩⟩ : _ ∧ _)
  obtain ⟨a1, a2⟩ := hsgn (.inl rfl) (by norm_num) hx hκ
  obtain ⟨b1, b2⟩ := hsgn (.inr rfl) (by norm_num) hy hς
  obtain ⟨c1, -⟩ := hsgn (.inl rfl) (by norm_num) hy hκ'
  obtain ⟨d1, -⟩ := hsgn (.inr rfl) (by norm_num) hx hς'
  rw [e1] at c1
  rw [e2] at d1
  have hcos : Real.cos (1 * (π / 4) * (T.direction κ (σ κ) * T.direction ς (σ ς))) = √2 / 2 := by
    rcases a2 with h | h <;> rcases b2 with h' | h' <;> simp [h, h']
  have hsin : Real.sin (1 * (π / 4) * (T.direction κ (σ κ) * T.direction ς (σ ς))) =
      T.direction κ (σ κ) * T.direction ς (σ ς) * (√2 / 2) := by
    rcases a2 with h | h <;> rcases b2 with h' | h' <;> simp [h, h']
  have hκ2 : (T.direction κ (σ κ) : ℂ) * T.direction κ (σ κ) = 1 := by
    rcases a2 with h | h <;> simp [h]
  have hς2 : (T.direction ς (σ ς) : ℂ) * T.direction ς (σ ς) = 1 := by
    rcases b2 with h | h <;> simp [h]
  simp only [SlideTurns.lowerMatrix, diagonal_mul_planeTurn_mulVec h.ne, e1, e2, mul_neg,
    Real.cos_neg, Real.sin_neg, hcos, hsin]
  by_cases hk : k = κ
  · subst hk
    rw [Equiv.swap_apply_left]
    refine he.eq_of_chartVelocity h hρ hρδ hρ' (hc ς) (hc k) (z := ⟨2, y⟩)
      ⟨⟨by simp; linarith, by simp; linarith⟩, hy⟩ hς (hσ ς)
      (hκ'.trans (congrArg _ (by norm_num [Complex.ext_iff]))) ?_
    rw [if_neg h.ne.symm, if_pos rfl, if_pos rfl]
    push_cast at b1 c1 ⊢
    linear_combination (T.direction k (σ k) * T.direction ς (σ ς) * (√2 / 2) * v k +
      √2 / 2 * v ς) * b1 - (√2 / 2 * v k + T.direction k (σ k) * T.direction ς (σ ς) * (√2 / 2) *
        v ς) * c1 - Complex.I * (√2 / 2) * T.direction k (σ k) * v k * hς2 +
          Complex.I * (√2 / 2) * T.direction ς (σ ς) * v ς * hκ2
  · by_cases hk' : k = ς
    · subst hk'
      rw [Equiv.swap_apply_right]
      refine he.eq_of_chartVelocity h hρ hρδ hρ' (hc κ) (hc k) (z := ⟨1, x⟩)
        ⟨⟨by simp; linarith, by simp; linarith⟩, hx⟩ hκ (hσ κ)
        (hς'.trans (congrArg _ (by norm_num [Complex.ext_iff]))) ?_
      rw [if_neg h.ne.symm, if_pos rfl, if_pos rfl]
      push_cast at a1 d1 ⊢
      linear_combination (√2 / 2 * v κ - T.direction κ (σ κ) * T.direction k (σ k) * (√2 / 2) *
        v k) * a1 - (√2 / 2 * v k - T.direction κ (σ κ) * T.direction k (σ k) * (√2 / 2) * v κ) *
          d1 + Complex.I * (√2 / 2) * T.direction κ (σ κ) * v κ * hς2 +
            Complex.I * (√2 / 2) * T.direction k (σ k) * v k * hκ2
    · rw [Equiv.swap_apply_of_ne_of_ne hk hk', h2 k hk hk', if_neg hk, if_neg hk', if_neg hk,
        if_neg hk', he.derivFactor_eq_one h hρ hρδ hρ' hk hk' (hσ k) (.inl ⟨_, rfl⟩), one_mul]

/-- **The shift carries the upper frames** of the full turn to themselves. -/
theorem IsShift.pushDeriv_upper (hb : IsSmoothFamily b) {σ : Fin d → Circle}
    (hσ : ∀ k, b k (σ k) ∈ e.source) : ∃ τ : Fin d → Circle,
      Stab.mapPoints d e (SymmetricProductSpace.mk fun k => b k (σ k)) =
        SymmetricProductSpace.mk (fun k => b k (τ k)) ∧
      ∀ v, pushDeriv (Stab.mapPoints d e) (SymmetricProductSpace.mk fun k => b k (σ k))
        (torusFrame b σ (T.upperMatrix 1 σ) v) = torusFrame b τ (T.upperMatrix 1 τ) v := by
  obtain ⟨τ, x, y, h1, h2, hx, hy, hκ, hς, hκ', hς'⟩ := he.exists_upper h hρ hρδ hρ' hσ
  refine ⟨τ, (map_mk e _).trans (congrArg _ h1.symm), fun v =>
    pushDeriv_torusFrame he.contMDiffOn he.contMDiffOn_symm hσ (ρ := .refl _) h1 fun k => ?_⟩
  have hc (k : Fin d) := (hb.2 k).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hmem {u v : ℝ} (hu : u ∈ Ioo (-ρ) (2 + ρ)) (hv : v ∈ Icc (0 : ℝ) 1) :
      (⟨u, v⟩ : ℂ) ∈ flatWindow ρ := ⟨hu, by linarith [hv.1], by linarith [hv.2]⟩
  have hsgn {k : Fin d} (hk : k = κ ∨ k = ς) {s : Circle} {u v : ℝ} (hu : u ∈ Ioo (-ρ) (2 + ρ))
      (hv : v ∈ Icc (0 : ℝ) 1) (hs : b k s = χ.symm ⟨u, v⟩) :=
    hT.exp_upper_mul k s hk ⟨_, hmem hu hv, hs.symm⟩
  have hx' : x ∈ Ioo (-ρ) (2 + ρ) ∧ x - 1 ∈ Ioo (-ρ) (2 + ρ) :=
    ⟨⟨by linarith [hx.1], hx.2⟩, by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y ∈ Ioo (-ρ) (2 + ρ) ∧ y - 1 ∈ Ioo (-ρ) (2 + ρ) :=
    ⟨⟨by linarith [hy.1], hy.2⟩, by linarith [hy.1], by linarith [hy.2]⟩
  have a1 := hsgn (.inl rfl) hx'.1 (by norm_num) hκ
  have b1 := hsgn (.inr rfl) hy'.1 (by norm_num) hς
  have c1 := hsgn (.inl rfl) hx'.2 (by norm_num) hκ'
  have d1 := hsgn (.inr rfl) hy'.2 (by norm_num) hς'
  simp only [SlideTurns.upperMatrix, diagonal_mul_planeTurn_mulVec h.ne, sub_self, zero_mul,
    add_zero, Equiv.refl_apply]
  by_cases hk : k = κ
  · subst hk
    refine he.eq_of_chartVelocity h hρ hρδ hρ' (hc k) (hc k) (z := ⟨x, 0⟩)
      ⟨hx, by simpa using hρ, by simp; linarith⟩ hκ (hσ k)
      (hκ'.trans (congrArg _ (by norm_num [Complex.ext_iff]))) ?_
    rw [if_pos rfl, mul_right_comm, a1, mul_right_comm, c1]
  · by_cases hk' : k = ς
    · subst hk'
      refine he.eq_of_chartVelocity h hρ hρδ hρ' (hc k) (hc k) (z := ⟨y, 1⟩)
        ⟨hy, by simp; linarith, by simpa using hρ⟩ hς (hσ k)
        (hς'.trans (congrArg _ (by norm_num [Complex.ext_iff]))) ?_
      rw [if_neg hk, if_pos rfl, mul_right_comm, b1, mul_right_comm, d1]
    · rw [h2 k hk hk', if_neg hk, if_neg hk',
        he.derivFactor_eq_one h hρ hρδ hρ' hk hk' (hσ k) (.inr ⟨_, rfl⟩), one_mul]

variable (ha : IsSmoothFamily a) (hb : IsSmoothFamily b)
include ha hb

/-- **The shift keeps the angles** at the common points of the tori. -/
theorem IsShift.angle_eq {z : SymmetricProductSpace S d}
    (hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hze : z ∈ (Stab.mapPoints d e).source) :
    T.angle z = T.angle (Stab.mapPoints d e z) := by
  have hza := mk_torusParam ha.1 hz.1
  have hzb := mk_torusParam hb.1 hz.2
  have hσ (k : Fin d) : a k (torusParam a z k) ∈ e.source :=
    hze _ ((congrArg (_ ∈ points ·) hza).mp (mem_points_mk.2 ⟨k, rfl⟩))
  have hσ' (k : Fin d) : b k (torusParam b z k) ∈ e.source :=
    hze _ ((congrArg (_ ∈ points ·) hzb).mp (mem_points_mk.2 ⟨k, rfl⟩))
  obtain ⟨τ, x, y, h1, h2, hx, hy, hκ, hς, hκ', hς'⟩ := he.exists_lower h hρ hρδ hρ' hσ
  obtain ⟨τ', x', y', h1', h2', hx', hy', hbκ, hbς, hbκ', hbς'⟩ := he.exists_upper h hρ hρδ hρ' hσ'
  obtain ⟨e1, e2⟩ := hT.direction_eq h hρ hρδ hx hy hκ hκ' hς hς'
  have e3 : torusParam a (Stab.mapPoints d e z) = τ := by
    rw [← hza, ← torusParam_apply ha.1 τ]
    exact congrArg _ ((map_mk e _).trans ((mk_eq_mk_iff _ _).2 ⟨_, h1⟩))
  have e4 : torusParam b (Stab.mapPoints d e z) = τ' := by
    rw [← hzb, ← torusParam_apply hb.1 τ']
    exact congrArg _ ((map_mk e _).trans (congrArg _ h1'.symm))
  funext k
  simp only [SlideTurns.angle, e3, e4]
  by_cases hk : k = κ
  · rw [if_pos hk, if_pos hk, e1]
  · rw [if_neg hk, if_neg hk]
    by_cases hk' : k = ς
    · rw [if_pos hk', if_pos hk', e2]
      suffices key : T.exchange (torusParam b z ς) = 1 - T.exchange (τ' ς) by
        rw [key]
        ring
      have hsub := (flatWindow_mono hρδ).trans h.subset_target
      have hmem {u v : ℝ} (hu : u ∈ Ioo (-ρ) (2 + ρ)) (hv : v ∈ Ioo (-ρ) (1 + ρ)) :
          (⟨u, v⟩ : ℂ) ∈ flatWindow ρ := ⟨hu, hv⟩
      have h1 : (1 : ℝ) ∈ Ioo (-ρ) (1 + ρ) := ⟨by linarith, by linarith⟩
      have hre {u v : ℝ} (hu : u ∈ Ioo (-ρ) (2 + ρ)) (hv : v ∈ Ioo (-ρ) (1 + ρ))
          (e : χ.symm ⟨y', 1⟩ = χ.symm ⟨u, v⟩) : y' = u :=
        congrArg Complex.re (χ.symm.injOn (hsub (hmem ⟨by linarith [hy'.1], hy'.2⟩ h1))
          (hsub (hmem hu hv)) e)
      obtain ⟨r, hr, -, ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩⟩ := T.exists_perm ha.1 hb.1 hz
      · have h5 := congrFun hr ς
        rw [Function.comp_apply, h3, hbς, hς] at h5
        obtain rfl := hre ⟨by linarith, by linarith⟩ hy h5
        obtain ⟨s, hs⟩ := (h.kept ⟨1, 1⟩ (flatWindow_mono hρδ (hmem ⟨by linarith, by linarith⟩
          h1))).2 (.inr rfl)
        rw [h4, T.exchange_kept s (τ' ς) (by rw [hs, hbς']; norm_num), sub_self]
      · have h5 := congrFun hr ς
        rw [Function.comp_apply, h3, hbς, hκ] at h5
        obtain rfl := hre ⟨by linarith, by linarith⟩ hx h5
        obtain ⟨s, hs⟩ := (h.old ⟨0, 1⟩ (flatWindow_mono hρδ (hmem ⟨by linarith, by linarith⟩
          h1))).2 (.inl rfl)
        rw [h4, T.exchange_old s (τ' ς) (by rw [hs, hbς']; norm_num), sub_zero]
    · rw [if_neg hk', if_neg hk', h2 k hk hk', h2' k hk hk']

/-- **The shift carries the framed tori** of the full turn to themselves. -/
theorem IsShift.carriesTori [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
    (hab : Crosses a b) : CarriesTori (Stab.mapPoints d e) ((T.frames ha hb hab).tori ha hb 1)
      ((T.frames ha hb hab).tori ha hb 1) := by
  have hpt {c : Fin d → Circle → S} (hc : IsCurveFamily c) {z : SymmetricProductSpace S d}
      (hz : z ∈ torus (range ∘ c) ∩ (Stab.mapPoints d e).source) (k : Fin d) :
      c k (torusParam c z k) ∈ e.source :=
    hz.2 _ ((congrArg (_ ∈ points ·) (mk_torusParam hc hz.1)).mp (mem_points_mk.2 ⟨k, rfl⟩))
  have hlow {z} (hz) := he.pushDeriv_lower h hρ hρδ hρ' hT ha (hpt (z := z) ha.1 hz)
  have hup {z} (hz) := he.pushDeriv_upper h hρ hρδ hρ' hT hb (hpt (z := z) hb.1 hz)
  refine ⟨⟨(Stab.contMDiffOn_mapPoints he.contMDiffOn he.contMDiffOn_symm).mdifferentiableOn
      (by simp), (Stab.contMDiffOn_mapPoints_symm he.contMDiffOn
        he.contMDiffOn_symm).mdifferentiableOn (by simp)⟩,
    Stab.contMDiffOn_mapPoints_real he.contMDiffOn he.contMDiffOn_symm,
    Stab.contMDiffOn_mapPoints_symm_real he.contMDiffOn he.contMDiffOn_symm, fun z hz => ?_,
    fun z hz => ?_, fun z hz v => ?_, fun z hz v => ?_,
    fun z hz => he.angle_eq h hρ hρδ hρ' hT ha hb hz.1 hz.2⟩
  · obtain ⟨τ, h1, -⟩ := hlow hz
    rw [mk_torusParam ha.1 hz.1] at h1
    exact h1 ▸ ⟨_, fun k => ⟨τ k, rfl⟩, rfl⟩
  · obtain ⟨τ, h1, -⟩ := hup hz
    rw [mk_torusParam hb.1 hz.1] at h1
    exact h1 ▸ ⟨_, fun k => ⟨τ k, rfl⟩, rfl⟩
  · obtain ⟨τ, h1, h2⟩ := hlow hz
    rw [mk_torusParam ha.1 hz.1] at h1 h2
    rw [TurningFrames.tori_frameα, TurningFrames.tori_frameα, h1, torusParam_apply ha.1]
    exact h2 v
  · obtain ⟨τ, h1, h2⟩ := hup hz
    rw [mk_torusParam hb.1 hz.1] at h1 h2
    rw [TurningFrames.tori_frameβ, TurningFrames.tori_frameβ, h1, torusParam_apply hb.1]
    exact h2 v

end Frames

end RefinedNotions.SignedNaturality

end
