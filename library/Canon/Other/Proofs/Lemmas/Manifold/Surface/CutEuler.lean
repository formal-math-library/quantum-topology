import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CollarComplementGroup
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.TopHomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerPieces
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The Euler characteristic of a surface cut along a circle and capped

Every closed oriented surface has an Euler characteristic, at most twice its number of components.
If off a circle a surface is another one less two points, then the Euler characteristic of the
other one is larger by two.

## Main results

* `Canon.ClosedOrientedManifold.exists_hasEulerChar`.
* `Canon.ClosedOrientedManifold.hasEulerChar_add_two_of_cut`.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {e : ℝ × ℝ → M}

omit [IsManifold (𝓡 2) ∞ M] in
/-- A band is an open embedding of the product of the circle with the line, read on the plane. -/
theorem IsAnnularBand.exists_isOpenEmbedding_circle (he : IsAnnularBand (𝓡 2) e) :
    ∃ b : Circle × ℝ → M, IsOpenEmbedding b ∧
      ∀ x s, b (Circle.exp (2 * Real.pi * x), s) = e (x, s) := by
  let b : Circle × ℝ → M := fun z => e (Complex.arg (z.1 : ℂ) / (2 * Real.pi), z.2)
  let π' : ℝ × ℝ → Circle × ℝ := fun z => (Circle.exp (2 * Real.pi * z.1), z.2)
  have hb : ∀ z, b (π' z) = e z := fun z => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (π' z).1)
    show e (_, z.2) = e z
    rw [hm, add_div, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
      mul_div_cancel_right₀ _ Real.two_pi_pos.ne', he.apply_add_int]
  have hsurj : Surjective π' := fun z => ⟨(Complex.arg (z.1 : ℂ) / (2 * Real.pi), z.2), by
    simp only [π', mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  have hopen : IsOpenMap π' :=
    ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
      (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isOpenMap).prodMap (IsOpenMap.id (X := ℝ)) :)
  have hq : IsQuotientMap π' := hopen.isQuotientMap (by fun_prop) hsurj
  refine ⟨b, .of_continuous_injective_isOpenMap ?_ ?_ ?_, fun x s => hb (x, s)⟩
  · rw [hq.continuous_iff, show b ∘ π' = e from funext hb]
    exact he.contMDiff.continuous
  · intro z w h
    obtain ⟨h2, m, h1⟩ := he.injective_mod _ _ h
    refine Prod.ext ?_ h2
    have h0 : Complex.arg (w.1 : ℂ) = Complex.arg (z.1 : ℂ) + m * (2 * Real.pi) := by
      simp only at h1
      field_simp at h1
      linarith
    rw [← Circle.exp_arg z.1, ← Circle.exp_arg w.1, Circle.exp_eq_exp]
    exact ⟨-m, by push_cast; linarith⟩
  · intro W hW
    rw [← image_preimage_eq W hsurj, image_image, funext hb]
    exact he.isLocalDiffeomorph.isOpenMap _ (hW.preimage hq.continuous)

omit [IsManifold (𝓡 2) ∞ M] in
/-- Inside every neighbourhood of a point lies a disc centred at it. -/
theorem exists_isOpenEmbedding_disc {O : Set M} (hO : IsOpen O) {p : M} (hp : p ∈ O) :
    ∃ d : EuclideanSpace ℝ (Fin 2) → M, IsOpenEmbedding d ∧ d 0 = p ∧ range d ⊆ O := by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) p
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (c.isOpen_inter_preimage_symm hO) (c p)
    ⟨c.map_source (mem_chart_source _ p), by
      show c.symm (c p) ∈ O
      rwa [c.left_inv (mem_chart_source _ p)]⟩
  let d := (OpenPartialHomeomorph.univBall (c p) r).trans c.symm
  have hs : d.source = univ := by
    refine eq_univ_of_forall fun v => ⟨by simp, ?_⟩
    have := (OpenPartialHomeomorph.univBall (c p) r).map_source (x := v) (by simp)
    rw [OpenPartialHomeomorph.univBall_target _ hr] at this
    exact (hb this).1
  refine ⟨d, d.isOpenEmbedding hs, ?_, ?_⟩
  · show c.symm (OpenPartialHomeomorph.univBall (c p) r 0) = p
    rw [OpenPartialHomeomorph.univBall_apply_zero, c.left_inv (mem_chart_source _ p)]
  · rintro _ ⟨v, rfl⟩
    have := (OpenPartialHomeomorph.univBall (c p) r).map_source (x := v) (by simp)
    rw [OpenPartialHomeomorph.univBall_target _ hr] at this
    exact (hb this).2

namespace ClosedOrientedManifold

/-- A closed oriented surface has an Euler characteristic, at most twice the number of its
components. -/
theorem exists_hasEulerChar (S : ClosedOrientedManifold 2) :
    ∃ χ : ℤ, HasEulerChar S.carrier χ ∧ χ ≤ 2 * Nat.card (ConnectedComponents S.carrier) := by
  classical
  have := Fintype.ofFinite (ConnectedComponents S.carrier)
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hclopen : ∀ s : Set (ConnectedComponents S.carrier),
      IsClopen (ConnectedComponents.mk ⁻¹' s : Set S.carrier) := fun s =>
    have : DiscreteTopology (ConnectedComponents S.carrier) :=
      ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
    (isClopen_discrete s).preimage ConnectedComponents.continuous_coe
  have h1 : ∀ c : ConnectedComponents S.carrier, ∃ χ : ℤ,
      HasEulerChar ↥(ConnectedComponents.mk ⁻¹' {c} : Set S.carrier) χ ∧ χ ≤ 2 := fun c => by
    let U : TopologicalSpace.Opens S.carrier := ⟨_, (hclopen {c}).isOpen⟩
    have : CompactSpace U := isCompact_iff_compactSpace.1 (hclopen {c}).isClosed.isCompact
    let T : ClosedOrientedManifold 2 :=
      { carrier := U, orientation := S.orientation.restrict U }
    have : ConnectedSpace T.carrier := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      exact Subtype.connectedSpace
        (connectedComponents_preimage_singleton (α := S.carrier) (x := x) ▸
        isConnected_connectedComponent :
          IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set S.carrier))
    exact T.exists_hasEulerChar_le_two
  choose χ hχ hle using h1
  have key : ∀ s : Finset (ConnectedComponents S.carrier),
      HasEulerChar ↥(ConnectedComponents.mk ⁻¹' (s : Set (ConnectedComponents S.carrier)) :
        Set S.carrier) (∑ c ∈ s, χ c) := fun s => by
    induction s using Finset.induction with
    | empty =>
      rw [Finset.coe_empty, preimage_empty, Finset.sum_empty]
      exact hasEulerChar_of_isEmpty
    | @insert c s hc ih =>
      rw [Finset.sum_insert hc, Finset.coe_insert, insert_eq, preimage_union]
      exact (hχ c).union (hclopen _).isOpen (hclopen _).isOpen
        ((disjoint_singleton_left.2 hc).preimage _) ih
  have huniv := key Finset.univ
  rw [Finset.coe_univ, preimage_univ] at huniv
  refine ⟨_, huniv.of_homeomorph (Homeomorph.Set.univ S.carrier), ?_⟩
  refine (Finset.sum_le_sum fun c _ => hle c).trans (le_of_eq ?_)
  simp [mul_comm]

variable {S S' : ClosedOrientedManifold 2}

/-- If off a circle a surface is another one less two points, the Euler characteristic of the
other one is larger by two. -/
theorem hasEulerChar_add_two_of_cut (C : SimpleClosedCurve (𝓡 2) S.carrier) {p q : S'.carrier}
    (hpq : p ≠ q) {f : S.carrier → S'.carrier} {g : S'.carrier → S.carrier}
    (hf : ContinuousOn f C.rangeᶜ) (hg : ContinuousOn g {p, q}ᶜ)
    (hfm : MapsTo f C.rangeᶜ {p, q}ᶜ) (hgm : MapsTo g {p, q}ᶜ C.rangeᶜ)
    (hgf : LeftInvOn g f C.rangeᶜ) (hfg : RightInvOn g f {p, q}ᶜ) {χ : ℤ}
    (hχ : HasEulerChar S.carrier χ) : HasEulerChar S'.carrier (χ + 2) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  -- the surface: the complement of the circle and a band
  obtain ⟨e, he, hcore, -⟩ := C.exists_band S.orientation (Module.finBasis ℝ (ℝ × ℝ)).orientation
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  let side : ℝ → Circle × ℝ → S.carrier := fun ε z => b (z.1, ε * Real.exp z.2)
  have hside : ∀ ε : ℝ, ε ≠ 0 → IsOpenEmbedding (side ε) := fun ε hε =>
    hb.comp (IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ ε hε).isOpenEmbedding.comp
      Real.isOpenEmbedding_exp))
  have hC : C.range = b '' (univ ×ˢ {0}) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(Circle.exp (2 * Real.pi * t), 0), ⟨trivial, rfl⟩, (hbe t 0).trans (hcore t)⟩
    · rintro ⟨⟨u, s⟩, ⟨-, rfl : s = 0⟩, rfl⟩
      refine ⟨Complex.arg (u : ℂ) / (2 * Real.pi), ?_⟩
      rw [← hcore, ← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  have hI : C.rangeᶜ ∩ range b = range (side 1) ∪ range (side (-1)) := by
    ext x
    constructor
    · rintro ⟨hx, ⟨u, s⟩, rfl⟩
      rcases lt_trichotomy s 0 with h | rfl | h
      · exact .inr ⟨(u, Real.log (-s)),
          congrArg (fun r => b (u, r)) (by rw [Real.exp_log (neg_pos.2 h)]; ring)⟩
      · exact absurd (hC ▸ ⟨(u, 0), ⟨trivial, rfl⟩, rfl⟩) hx
      · exact .inl ⟨(u, Real.log s), by simp [side, Real.exp_log h]⟩
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩) <;>
      · refine ⟨fun h => ?_, _, rfl⟩
        rw [hC] at h
        obtain ⟨w, ⟨-, hw : w.2 = 0⟩, hw'⟩ := h
        exact absurd (congrArg Prod.snd (hb.injective hw')) (by simp [hw, (Real.exp_pos _).ne])
  have hd : Disjoint (range (side 1)) (range (side (-1))) := by
    refine Set.disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ => ?_
    have := congrArg Prod.snd (hb.injective (hz.trans hw.symm))
    simp at this
    linarith [Real.exp_pos z.2, Real.exp_pos w.2]
  have hIχ : HasEulerChar ↥(C.rangeᶜ ∩ range b) 0 := by
    rw [hI]
    simpa using (hasEulerChar_range_annulus (hside 1 one_ne_zero).isEmbedding).union
      (hside 1 one_ne_zero).isOpen_range (hside (-1) (by norm_num)).isOpen_range hd
      (hasEulerChar_range_annulus (hside (-1) (by norm_num)).isEmbedding)
  have hcov : C.rangeᶜ ∪ range b = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ C.range
    · rw [hC] at hx
      obtain ⟨z, -, rfl⟩ := hx
      exact .inr ⟨z, rfl⟩
    · exact .inl hx
  obtain ⟨a, ha⟩ := HasEulerChar.exists_of_cover C.isCompact_range.isClosed.isOpen_compl
    hb.isOpen_range hcov hχ hIχ
  have hχa := hχ.unique (ha.of_cover C.isCompact_range.isClosed.isOpen_compl hb.isOpen_range hcov
    (hasEulerChar_range_annulus hb.isEmbedding) hIχ)
  -- the other surface: the complement of the points and two discs
  let φ : ↥(C.rangeᶜ) ≃ₜ ↥({p, q}ᶜ : Set S'.carrier) :=
    { toFun := hfm.restrict f _ _
      invFun := hgm.restrict g _ _
      left_inv := fun x => Subtype.ext (hgf x.2)
      right_inv := fun y => Subtype.ext (hfg y.2)
      continuous_toFun := hf.mapsToRestrict hfm
      continuous_invFun := hg.mapsToRestrict hgm }
  obtain ⟨O₁, O₂, hO₁, hO₂, hp, hq, hO⟩ := t2_separation hpq
  obtain ⟨d₁, hd₁, hd₁0, hd₁O⟩ := exists_isOpenEmbedding_disc hO₁ hp
  obtain ⟨d₂, hd₂, hd₂0, hd₂O⟩ := exists_isOpenEmbedding_disc hO₂ hq
  let polar : Circle × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun z => Complex.orthonormalBasisOneI.repr (circleProdRealHomeomorph z)
  have hpol : IsOpenEmbedding polar :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.comp
      ((isOpen_compl_singleton (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.comp
        circleProdRealHomeomorph.isOpenEmbedding)
  have hpolr : range polar = {0}ᶜ := by
    ext v
    constructor
    · rintro ⟨z, rfl⟩ h
      exact (circleProdRealHomeomorph z).2 (LinearIsometryEquiv.map_eq_zero_iff _ |>.1 h)
    · intro hv
      exact ⟨circleProdRealHomeomorph.symm ⟨Complex.orthonormalBasisOneI.repr.symm v, fun h =>
        hv (Complex.orthonormalBasisOneI.repr.symm.map_eq_zero_iff.1 h)⟩,
        (congrArg (fun w : {w : ℂ // w ≠ 0} => Complex.orthonormalBasisOneI.repr w.1)
          (circleProdRealHomeomorph.apply_symm_apply _)).trans
          (LinearIsometryEquiv.apply_symm_apply _ v)⟩
  have hdisj : Disjoint (range d₁) (range d₂) := hO.mono hd₁O hd₂O
  have hJ : ({p, q}ᶜ : Set S'.carrier) ∩ (range d₁ ∪ range d₂) =
      range (d₁ ∘ polar) ∪ range (d₂ ∘ polar) := by
    rw [range_comp, range_comp, hpolr]
    ext y
    constructor
    · rintro ⟨hy, ⟨v, rfl⟩ | ⟨v, rfl⟩⟩
      · exact .inl ⟨v, fun (h : v = 0) => hy (.inl (h ▸ hd₁0)), rfl⟩
      · exact .inr ⟨v, fun (h : v = 0) => hy (.inr (h ▸ hd₂0)), rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · refine ⟨fun h => h.elim (fun h => hv (hd₁.injective (h.trans hd₁0.symm))) fun h => ?_,
          .inl ⟨v, rfl⟩⟩
        exact Set.disjoint_left.1 hdisj ⟨v, rfl⟩ (h ▸ ⟨0, hd₂0⟩)
      · refine ⟨fun h => h.elim (fun h => ?_) fun h => hv (hd₂.injective (h.trans hd₂0.symm)),
          .inr ⟨v, rfl⟩⟩
        exact Set.disjoint_left.1 hdisj (h ▸ ⟨0, hd₁0⟩) ⟨v, rfl⟩
  have hJχ : HasEulerChar ↥(({p, q}ᶜ : Set S'.carrier) ∩ (range d₁ ∪ range d₂)) 0 := by
    rw [hJ]
    simpa using (hasEulerChar_range_annulus (hd₁.comp hpol).isEmbedding).union
      (hd₁.comp hpol).isOpen_range (hd₂.comp hpol).isOpen_range
      (hdisj.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))
      (hasEulerChar_range_annulus (hd₂.comp hpol).isEmbedding)
  have hD := (hasEulerChar_range_of_contractible hd₁.isEmbedding).union
    hd₁.isOpen_range hd₂.isOpen_range hdisj (hasEulerChar_range_of_contractible hd₂.isEmbedding)
  have := (ha.of_homeomorph φ).of_cover (Set.toFinite _).isClosed.isOpen_compl
    (hd₁.isOpen_range.union hd₂.isOpen_range) (eq_univ_of_forall fun y => by
      by_cases hy : y ∈ ({p, q} : Set S'.carrier)
      · rcases hy with rfl | rfl
        exacts [.inr (.inl ⟨0, hd₁0⟩), .inr (.inr ⟨0, hd₂0⟩)]
      · exact .inl hy) hD hJχ
  convert this using 1
  omega

end ClosedOrientedManifold

end Canon

end
