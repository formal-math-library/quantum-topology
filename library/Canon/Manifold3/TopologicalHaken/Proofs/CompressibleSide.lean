/-
A compressible two-sided surface compresses into one of its sides.
-/
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Bridge.Proofs.Surface.Piece
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# Compressible sides

Let the complement of an open band about a collared surface be the union of two parts, each with one
end of the band.  If the surface is not injective on fundamental groups, some disc meets it in its
rim only, so lies in one of the parts with the half band added; pushed along the band it shows that
the end of that part is not injective.

## Main results

* `NormalSurfaces.Haken.exists_not_isPi1Injective_end`.
-/

open Set Topology Metric Manifold3

namespace NormalSurfaces.Haken

variable {M : Type} [TopologicalSpace M] [T2Space M] (C : Canon.TwoSidedCut M)

/-- A part of the complement of the band with the end at the height `a`, where `a` may be negative,
pulls the band between it and the surface back to that end. -/
theorem exists_pushToEnd {P : Set M} (hP : IsClosed P) {a : ℝ} {I : Set ℝ}
    (hI : IsCompact I) (hmeet : ∀ s, ∀ t ∈ I, C.collar (s, t) ∈ P → t = a)
    (hend : ∀ s, C.collar (s, a) ∈ P) :
    ∃ r : M → M, ContinuousOn r (P ∪ C.collar '' (univ ×ˢ I)) ∧
      MapsTo r (P ∪ C.collar '' (univ ×ˢ I)) P ∧
      ∀ s, ∀ t ∈ I, r (C.collar (s, t)) = C.collar (s, a) := by
  classical
  set K := C.collar '' (univ ×ˢ I) with hK
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hKc : IsClosed K :=
    ((isCompact_univ.prod hI).image C.isOpenEmbedding.continuous).isClosed
  let r : M → M := fun x =>
    if hx : x ∈ range C.collar then
      (if x ∈ K then C.collar ((C.coord ⟨x, hx⟩).1, a) else x) else x
  have hrK : ∀ s, ∀ t ∈ I, r (C.collar (s, t)) = C.collar (s, a) := fun s t ht => by
    have hx : C.collar (s, t) ∈ range C.collar := mem_range_self _
    simp only [r, dif_pos hx, if_pos (show C.collar (s, t) ∈ K from ⟨(s, t), ⟨trivial, ht⟩, rfl⟩)]
    rw [show C.coord ⟨_, hx⟩ = (s, t) from
      C.isOpenEmbedding.injective (C.collar_coord ⟨_, hx⟩)]
  have hrP : ∀ x ∈ P, r x = x := fun x hx => by
    by_cases hxK : x ∈ K
    · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hxK
      rw [hrK s t ht, hmeet s t ht hx]
    · simp only [r]
      split_ifs <;> rfl
  refine ⟨r, (continuousOn_id.congr hrP).union_of_isClosed ?_ hP hKc, ?_, hrK⟩
  · have hsub : K ⊆ range C.collar := image_subset_range _ _
    refine (continuousOn_iff_continuous_domRestrict.2 ?_)
    have : Continuous fun x : K => C.collar ((C.coord ⟨x, hsub x.2⟩).1, a) :=
      C.isOpenEmbedding.continuous.comp ((continuous_fst.comp
        (C.continuous_coord.comp (continuous_subtype_val.subtype_mk _))).prodMk continuous_const)
    refine this.congr fun x => ?_
    obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hx⟩ := x.2
    show _ = r x
    simp only [r, dif_pos (hsub x.2), if_pos x.2]
  · rintro x (hx | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩)
    · exact (hrP x hx).symm ▸ hx
    · exact (hrK s t ht).symm ▸ hend s

/-- A disc on the surface's rim in a part with half the band shows that the end of the part is not
injective. -/
theorem not_isPi1Injective_end_of_disc {P : Set M} (hP : IsClosed P) {a : ℝ} {I : Set ℝ}
    (hI : IsCompact I) (h0I : (0 : ℝ) ∈ I)
    (hmeet : ∀ s, ∀ t ∈ I, C.collar (s, t) ∈ P → t = a) (hend : ∀ s, C.collar (s, a) ∈ P)
    (d : C(closedBall (0 : ℂ) 1, M)) (hd : range d ⊆ P ∪ C.collar '' (univ ×ˢ I))
    (R : C(Circle, C.surface))
    (hR : ∀ z : Circle, (R z : M) = d ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩)
    (hne : ¬ R.Nullhomotopic) :
    ¬ Canon.IsPi1Injective
      ((Subtype.val : P → M) ⁻¹' (C.collar '' (univ ×ˢ {a}))) := by
  intro hinj
  obtain ⟨r, hr, hmaps, hrend⟩ := exists_pushToEnd C hP hI hmeet hend
  set E := (Subtype.val : P → M) ⁻¹' (C.collar '' (univ ×ˢ {a})) with hE
  let φ : C(C.surface, E) :=
    ⟨fun s => ⟨⟨C.collar (s, a), hend s⟩, (s, a), ⟨trivial, rfl⟩, rfl⟩,
      ((C.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _).subtype_mk _⟩
  let ψ : C(E, C.surface) :=
    ⟨fun x => (C.coord ⟨(x.1 : M), image_subset_range _ _ x.2⟩).1,
      continuous_fst.comp (C.continuous_coord.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))⟩
  have hψφ : ψ.comp φ = ContinuousMap.id _ := ContinuousMap.ext fun s =>
    congrArg Prod.fst (C.isOpenEmbedding.injective
      (C.collar_coord ⟨C.collar (s, a), mem_range_self _⟩))
  let d' : C(closedBall (0 : ℂ) 1, P) :=
    ⟨fun z => ⟨r (d z), hmaps (hd (mem_range_self z))⟩,
      (hr.comp_continuous d.continuous fun z => hd (mem_range_self z)).subtype_mk _⟩
  have hnull : ((⟨Subtype.val, continuous_subtype_val⟩ : C(E, P)).comp
      (φ.comp R)).Nullhomotopic := by
    convert Manifold3.nullhomotopic_comp_rim d' using 1
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    show C.collar (R z, a) = r (d _)
    rw [← hrend (R z) 0 h0I, C.collar_zero, hR]
    rfl
  have hg := Canon.nullhomotopic_of_injective _ (φ.comp R) (hinj _) hnull
  refine hne ?_
  have := hg.comp_right ψ
  rwa [← ContinuousMap.comp_assoc, hψφ, ContinuousMap.id_comp] at this

variable {C}

/-- **A surface that is not injective compresses into one of its sides.** -/
theorem exists_not_isPi1Injective_end (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface) (h2 : IsTwoSided C.surface)
    (hinj : ¬ Manifold3.IsPi1Injective C.surface) {A B : Set M} (hA : IsClosed A)
    (hB : IsClosed B) (hdis : Disjoint A B) {a : ℝ} (ha : 0 < a)
    (hAB : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hAm : ∀ s t, C.collar (s, t) ∈ A ↔ a ≤ t) (hBm : ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -a) :
    ¬ Canon.IsPi1Injective ((Subtype.val : A → M) ⁻¹' (C.collar '' (univ ×ˢ {a}))) ∨
      ¬ Canon.IsPi1Injective ((Subtype.val : B → M) ⁻¹' (C.collar '' (univ ×ˢ {-a}))) := by
  let _ := hM.toOther.atlas
  have hT := (hS.isProperlyEmbeddedSurface h2 hM).isSurface
  obtain ⟨γ, hγ, ⟨d, hd, hdim, hdS⟩, hnd⟩ : ∃ γ : Set C.surface, Surface.IsSimpleClosedCurve γ ∧
      (∃ d : closedBall (0 : ℂ) 1 → M, IsEmbedding d ∧
        d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = Subtype.val '' γ ∧
        range d ∩ C.surface = Subtype.val '' γ) ∧ ¬ Surface.BoundsDisk γ := by
    have h := mt (Manifold3.loopCondition_iff_injective hS h2).1 hinj
    push Not at h
    exact h
  have hrim : ∀ z : Circle, d ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩ ∈
      (Subtype.val '' γ : Set M) := fun z => hdim.subset ⟨_, Circle.norm_coe z, rfl⟩
  let R : C(Circle, C.surface) :=
    ⟨fun z => ⟨d _, image_subset_range _ _ |>.trans Subtype.range_coe.subset (hrim z)⟩,
      (hd.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hRi : Function.Injective R := fun z w h => by
    have := hd.injective (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun q : closedBall (0 : ℂ) 1 => (q : ℂ)) this)
  have hRr : range R = γ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨y, hy, e⟩ := hrim z
      rwa [← Subtype.ext (show (y : M) = (R z : M) from e)]
    · intro hx
      obtain ⟨z, hz, e⟩ := hdim.superset ⟨x, hx, rfl⟩
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext e⟩
  have hne : ¬ R.Nullhomotopic := fun h =>
    hnd (hRr ▸ Manifold3.boundsDisk_range_of_nullhomotopic hT hRi h)
  -- the half bands
  set Ap := A ∪ C.collar '' (univ ×ˢ Icc 0 a) with hAp
  set Bp := B ∪ C.collar '' (univ ×ˢ Icc (-a) 0) with hBp
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hApc : IsClosed Ap := hA.union
    ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed
  have hBpc : IsClosed Bp := hB.union
    ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed
  have hcover : ∀ x, x ∈ Ap ∨ x ∈ Bp := fun x => by
    by_cases hx : x ∈ C.collar '' (univ ×ˢ Ioo (-a) a)
    · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hx
      rcases le_total 0 t with h | h
      · exact Or.inl (Or.inr ⟨(s, t), ⟨trivial, h, ht.2.le⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨(s, t), ⟨trivial, ht.1.le, h⟩, rfl⟩)
    · exact (hAB.superset hx).imp Or.inl Or.inl
  have hmeet : Ap ∩ Bp ⊆ C.surface := by
    rintro x ⟨hxA | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩, hxB | ⟨⟨s', t'⟩, ⟨-, ht'⟩, e⟩⟩
    · exact absurd hxB (disjoint_left.1 hdis hxA)
    · subst e
      have := (hAm s' t').1 hxA
      linarith [ht'.2]
    · have := (hBm s t).1 hxB
      linarith [ht.1]
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (C.isOpenEmbedding.injective e)
      exact C.collar_mem_surface_iff.2 (le_antisymm ht'.2 ht.1)
  have hside : range d ⊆ Ap ∨ range d ⊆ Bp := by
    set U := {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1}
    have hU : IsPreconnected U := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert (convex_ball (0 : ℂ) 1).isPreconnected using 1
      ext z
      simp only [U, mem_image, mem_ofPred_eq, mem_ball_zero_iff]
      exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hz => ⟨⟨z, mem_closedBall_zero_iff.2 hz.le⟩, hz, rfl⟩⟩
    have hno : ∀ z ∈ U, ¬(d z ∈ Ap ∧ d z ∈ Bp) := fun z hz h => by
      obtain ⟨w, hw, e⟩ := hdim.superset (hdS.subset ⟨mem_range_self z, hmeet h⟩)
      rw [hd.injective e] at hw
      exact absurd hw (ne_of_lt hz)
    have hsplit : U ⊆ d ⁻¹' Ap ∨ U ⊆ d ⁻¹' Bp := by
      by_contra! hcon
      obtain ⟨⟨z, hz, hzA⟩, ⟨w, hw, hwB⟩⟩ := And.intro (not_subset.1 hcon.1) (not_subset.1 hcon.2)
      obtain ⟨q, hq, hqA, hqB⟩ := isPreconnected_closed_iff.1 hU _ _
        (hApc.preimage hd.continuous) (hBpc.preimage hd.continuous) (fun q _ => hcover _)
        ⟨w, hw, (hcover _).resolve_right hwB⟩ ⟨z, hz, (hcover _).resolve_left hzA⟩
      exact hno q hq ⟨hqA, hqB⟩
    refine hsplit.imp (fun h => ?_) fun h => ?_ <;> rintro _ ⟨z, rfl⟩ <;>
      rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz
    · exact h hz
    · obtain ⟨x, hx, e⟩ := hdim.subset ⟨z, hz, rfl⟩
      exact Or.inr ⟨(x, 0), ⟨trivial, le_rfl, ha.le⟩, (C.collar_zero x).trans e⟩
    · exact h hz
    · obtain ⟨x, hx, e⟩ := hdim.subset ⟨z, hz, rfl⟩
      exact Or.inr ⟨(x, 0), ⟨trivial, neg_nonpos.2 ha.le, le_rfl⟩, (C.collar_zero x).trans e⟩
  rcases hside with h | h
  · exact Or.inl (not_isPi1Injective_end_of_disc C hA isCompact_Icc
      (left_mem_Icc.2 ha.le) (fun s t ht hm => le_antisymm ht.2 ((hAm s t).1 hm))
      (fun s => (hAm s a).2 le_rfl) ⟨d, hd.continuous⟩ h R (fun _ => rfl) hne)
  · exact Or.inr (not_isPi1Injective_end_of_disc C hB isCompact_Icc
      (right_mem_Icc.2 (neg_nonpos.2 ha.le))
      (fun s t ht hm => le_antisymm ((hBm s t).1 hm) ht.1)
      (fun s => (hBm s (-a)).2 le_rfl) ⟨d, hd.continuous⟩ h R (fun _ => rfl) hne)

end NormalSurfaces.Haken
