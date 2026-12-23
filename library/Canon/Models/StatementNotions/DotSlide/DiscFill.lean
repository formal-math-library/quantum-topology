/-
Filling the dot of a dotted diagram with the flat disc.
-/
import Canon.Models.StatementNotions.DotSlide.Straight

/-!
# A dot filled with the flat disc

Inserting the flat disc, as a diagram without inner balls, into the dot of a diagram dotted on
`E₀` with `e₂` carried to the framing along the disc gives `E₀` back.  So the value of `E₀` is
that of the dotted diagram with the value of the disc on the dot.

## Main results

* `Lasagna.exists_flatDiscDiagram`: the disc as a diagram.
* `Lasagna.Theory.of_evaluate_eq_of_disc`: the values agree.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Filter Module Metric

noncomputable section

namespace Lasagna

universe v w

local instance : ChartedSpace (EuclideanHalfSpace 2) SeifertSurface.Hemisphere.Hemi :=
  SeifertSurface.Hemisphere.hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ SeifertSurface.Hemisphere.Hemi :=
  SeifertSurface.Hemisphere.hemiIsManifold

open FlatDisc Knot.SphereTube in
/-- The flat disc framed by `e₂` is a diagram from no balls to the round unknot. -/
theorem exists_flatDiscDiagram :
    ∃ U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot,
      U.surface.carrier = flatDisc ∧ U.surface.frames = discFrames ∧
      U.surface.normal = Set.range discField := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
    { carrier := Set.range disc
      boundary := disc '' (𝓡∂ 2).boundary Kirby.UnknotZeroTrace.Disc
      frames := discFrames
      normal := Set.range discField
      exists_parametrization' := ⟨Kirby.UnknotZeroTrace.Disc, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, Kirby.UnknotZeroTrace.Disc.orientation, disc, discField,
        contMDiff_disc, disc_injective,
        mfderiv_disc_injective, contMDiff_discField, fun _ => rfl, discField_ne, rfl, rfl,
        frames_eq.symm, rfl⟩ }
  have hcar : Set.range disc = flatDisc := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨(norm_plane _).trans_le s.norm_val_le, ?_, ?_⟩ <;> simp [disc, plane_apply]
    · rintro ⟨hx, h2, h3⟩
      have hn : ‖(!₂[x 0, x 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
        refine le_trans (le_of_eq ?_) hx
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_two, h2, h3]
      refine ⟨Kirby.UnknotZeroTrace.Disc.mk _ hn, ?_⟩
      rw [disc, Kirby.UnknotZeroTrace.Disc.val_mk, plane_apply]
      ext i
      fin_cases i <;> simp [h2, h3]
  have hcirc : roundUnknot.carrier = greatCircle.carrier := by
    ext x
    constructor
    · rintro ⟨v, ⟨t, a, -, rfl⟩, rfl⟩
      exact Set.mem_iUnion.2 ⟨0, t, rfl⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨_, ⟨t, 1, one_pos, rfl⟩, rfl⟩
  have hb : S.boundary = Ball.standard.sphereMap '' roundUnknot.carrier := by
    rw [hcirc]
    exact disc_image_boundary
  have hsub : S.boundary ⊆ S.carrier := Set.image_subset_range _ _
  refine ⟨⟨fun e => e.elim, S, fun e => e.elim, fun e => e.elim, fun e => e.elim,
    fun e => e.elim, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, hcar, rfl, rfl⟩
  · show Set.range disc ⊆ _
    rw [hcar]
    exact fun x hx => mem_closedBall_zero_iff.2 hx.1
  · rw [← hb]
    ext x
    constructor
    · rintro ⟨⟨s, rfl⟩, p, hp⟩
      refine ⟨s, (Kirby.UnknotZeroTrace.Disc.norm_val_eq_one_iff s).1 ?_, rfl⟩
      rw [← norm_plane]
      exact (congrArg norm hp.symm).trans (mem_sphere_zero_iff_norm.1 p.2)
    · intro hx
      refine ⟨hsub hx, ?_⟩
      obtain ⟨p, -, rfl⟩ := hb.subset hx
      exact Set.mem_range_self p
  · rintro v ⟨t, a, ha, rfl⟩
    have hn : ‖(!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    refine ⟨plane !₂[Real.cos t, Real.sin t], ?_, !₂[Real.cos t, Real.sin t],
      !₂[Real.cos t, Real.sin t], a • !₂[-Real.sin t, Real.cos t], hn.le, ?_, Prod.ext ?_ ?_⟩
    · rw [coe_greatCircle_eq_plane, real_inner_self_eq_norm_sq, norm_plane, hn]
      norm_num
    · simp
      nlinarith [Real.cos_sq_add_sin_sq t]
    · refine Bundle.TotalSpace.ext (coe_greatCircle_eq_plane t) (heq_of_eq ?_)
      rw [show Ball.standard.toFun = id from rfl, mfderiv_id]
      rfl
    · exact Bundle.TotalSpace.ext (coe_greatCircle_eq_plane t)
        (heq_of_eq (mfderiv_coe_greatCircle t a))
  · rintro _ ⟨v, ⟨t, rfl⟩, rfl⟩
    have hn : ‖(!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    refine ⟨Kirby.UnknotZeroTrace.Disc.mk _ hn.le, Eq.trans ?_ (tangentMap_coe_coreField t).symm⟩
    change (⟨plane (Kirby.UnknotZeroTrace.Disc.mk _ hn.le).val, normalVector⟩ :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) = _
    rw [Kirby.UnknotZeroTrace.Disc.val_mk]
  · rw [hb]
    simp

namespace DotSlide

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {E₀ : Diagram L T}
  {D : Diagram (fun b : Option ι => b.elim roundUnknot L) T}

/-- The positive bases of the diagram below at the points of the disc of a dot. -/
theorem frames_iff_on_disc (h : E₀.IsDottedOn D) {x : Space} (hx : x ∈ closedBall (0 : Space) 1)
    (hxP : x ∈ flatPlane) (v w : Space) :
    ((⟨(D.ball none).toFun x, v⟩, ⟨(D.ball none).toFun x, w⟩) :
        TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) ∈ E₀.surface.frames ↔
      ∃ a ∈ flatPlane, ∃ b ∈ flatPlane, fderiv ℝ (D.ball none).toFun x a = v ∧
        fderiv ℝ (D.ball none).toFun x b = w ∧ 0 < planeDet a b := by
  obtain ⟨Rt, Ψ, W, hR, hRS, -, hΨ, hW, hRφ⟩ := exists_twist_of_isDottedOn h
  set φ := (D.ball none).toFun
  have hS : φ x ∈ E₀.surface.carrier :=
    (h.inter.superset (mem_image_of_mem φ (mem_flatDisc_iff.2 ⟨hx, hxP⟩))).2
  have hxΨ : Ψ x = φ x := (hRφ hx).symm.trans (hRS 1 _ hS)
  have hφd : DifferentiableAt ℝ φ x :=
    mdifferentiableAt_iff_differentiableAt.1 ((D.ball none).mdifferentiableAt_toFun hx)
  have hRd : DifferentiableAt ℝ (Rt 1) (φ x) := (hR.contDiff 1).differentiable (by simp) _
  have hD : ∀ a ∈ flatPlane, fderiv ℝ φ x a = fderiv ℝ Ψ x a := fun a ha => by
    have h1 : fderiv ℝ (Rt 1 ∘ φ) x = fderiv ℝ Ψ x :=
      fderiv_eq_of_eqOn_closedBall hx (hRd.comp x hφd) (hΨ.differentiableAt (hW hx)) hRφ
    rw [fderiv_comp x hRd hφd] at h1
    have ht : fderiv ℝ Ψ x a ∈ tangentPlane E₀.surface (φ x) :=
      hxΨ ▸ hΨ.mem_tangentPlane (hW hx) hxP ha
    have h2 : fderiv ℝ (Rt 1) (φ x) (fderiv ℝ φ x a) = fderiv ℝ Ψ x a :=
      congrArg (fun L : Space →L[ℝ] Space => L a) h1
    exact (hR.bijective_fderiv 1 (φ x)).1
      (h2.trans (fderiv_eq_self_of_mem_tangentPlane (hR.contDiff 1) (hRS 1) ht).symm)
  rw [← hxΨ, hΨ.frames_iff x (hW hx) hxP]
  refine exists_congr fun a => and_congr_right fun ha => exists_congr fun b =>
    and_congr_right fun hb => ?_
  rw [hD a ha, hD b hb]

/-- A diagram with balls added over the empty type. -/
def withEmpty (E₀ : Diagram L T) :
    Diagram (Sum.elim (fun e : Empty => (e.elim : SphereLink)) L) T where
  ball := Sum.elim (fun e => e.elim) E₀.ball
  surface := E₀.surface
  disjoint' := by
    rintro (e | i) (e' | j) h
    exacts [e.elim, e.elim, e'.elim, E₀.disjoint' fun he => h (congrArg Sum.inr he)]
  inter_image' := by rintro (e | i); exacts [e.elim, E₀.inter_image' i]
  crosses' := by rintro (e | i); exacts [e.elim, E₀.crosses' i]
  image_subset' := by rintro (e | i); exacts [e.elim, E₀.image_subset' i]
  carrier_subset' := E₀.carrier_subset'
  crosses_standard' := E₀.crosses_standard'
  boundary_eq' := by
    rw [E₀.boundary_eq']
    simp [Set.iUnion_sum]

/-- Inserting the disc into the dot gives the diagram below. -/
theorem isInsertion_disc (h : E₀.IsDottedOn D)
    (hn : ∀ x ∈ flatDisc, (⟨(D.ball none).toFun x,
      fderiv ℝ (D.ball none).toFun x planeNormal⟩ : TangentBundle (𝓡 4) Space) ∈ E₀.surface.normal)
    {U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hUc : U.surface.carrier = flatDisc) (hUf : U.surface.frames = FlatDisc.discFrames)
    (hUn : U.surface.normal = Set.range FlatDisc.discField) :
    IsInsertion U D.ball D.surface (withEmpty E₀).ball (withEmpty E₀).surface := by
  set φ := (D.ball none).toFun
  have hdisc : ∀ y, y ∈ E₀.surface.carrier → y ∈ φ '' ball 0 1 → y ∈ φ '' flatDisc := fun y hy hy' =>
    h.inter.subset ⟨image_mono ball_subset_closedBall hy', hy⟩
  have hplane : ∀ a : EuclideanSpace ℝ (Fin 2), FlatDisc.plane a ∈ flatPlane := fun a => by
    simp [mem_flatPlane, FlatDisc.plane_apply]
  have hofP : ∀ a : Space, a ∈ flatPlane → FlatDisc.plane !₂[a 0, a 1] = a := fun a ha => by
    rw [FlatDisc.plane_apply]
    ext i
    fin_cases i <;> simp [ha.1, ha.2]
  refine ⟨fun e => e.elim, fun i p hp => (h.ball_eq i hp).symm, ?_, ?_, ?_⟩
  · show E₀.surface.carrier = D.surface.carrier ∪ φ '' U.surface.carrier
    rw [hUc, h.carrier]
    ext y
    constructor
    · intro hy
      by_cases hy' : y ∈ φ '' ball 0 1
      · exact Or.inr (hdisc y hy hy')
      · exact Or.inl ⟨hy, hy'⟩
    · rintro (⟨hy, -⟩ | hy)
      · exact hy
      · exact (h.inter.superset hy).2
  · show E₀.surface.frames = D.surface.frames ∪
      Prod.map (tangentMap (𝓡 4) (𝓡 4) φ) (tangentMap (𝓡 4) (𝓡 4) φ) '' U.surface.frames
    rw [hUf, h.frames]
    ext q
    constructor
    · intro hq
      by_cases hy : q.1.proj ∈ φ '' ball 0 1
      · obtain ⟨x, hx, hxq⟩ := hdisc _ (E₀.surface.proj_mem_carrier_of_mem_frames hq).1 hy
        obtain ⟨hxc, hxP⟩ := mem_flatDisc_iff.1 hx
        obtain ⟨⟨y, v⟩, ⟨y', w⟩⟩ := q
        obtain rfl : y' = y := proj_snd_of_mem_frames hq
        change φ x = y' at hxq
        subst hxq
        obtain ⟨a, ha, b, hb, rfl, rfl, hab⟩ := (frames_iff_on_disc h hxc hxP v w).1 hq
        refine Or.inr ⟨_, ⟨!₂[x 0, x 1], !₂[a 0, a 1], !₂[b 0, b 1], ?_, by
          simpa [planeDet] using hab, rfl⟩, ?_⟩
        · rw [← FlatDisc.norm_plane, hofP x hxP]
          exact mem_closedBall_zero_iff.1 hxc
        · rw [Prod.map, tangentMap_space, tangentMap_space, hofP x hxP, hofP a ha, hofP b hb]
      · exact Or.inl ⟨hq, hy⟩
    · rintro (⟨hq, -⟩ | ⟨_, ⟨x, u, v, hx, huv, rfl⟩, rfl⟩)
      · exact hq
      · rw [Prod.map, tangentMap_space, tangentMap_space]
        refine (frames_iff_on_disc h (mem_closedBall_zero_iff.2 (by rwa [FlatDisc.norm_plane]))
          (hplane x) _ _).2 ⟨_, hplane u, _, hplane v, rfl, rfl, ?_⟩
        simpa [planeDet, FlatDisc.plane_apply] using huv
  · show E₀.surface.normal = D.surface.normal ∪ tangentMap (𝓡 4) (𝓡 4) φ '' U.surface.normal
    rw [hUn, h.normal]
    have hfield : ∀ s, tangentMap (𝓡 4) (𝓡 4) φ (FlatDisc.discField s) ∈ E₀.surface.normal :=
      fun s => by
      rw [tangentMap_space]
      exact hn _ ⟨(FlatDisc.norm_plane _).trans_le s.norm_val_le,
        by simp [FlatDisc.discField, FlatDisc.disc, FlatDisc.plane_apply],
        by simp [FlatDisc.discField, FlatDisc.disc, FlatDisc.plane_apply]⟩
    ext v
    constructor
    · intro hv
      by_cases hy : v.proj ∈ φ '' ball 0 1
      · obtain ⟨x, hx, hxv⟩ := hdisc _ (E₀.surface.proj_mem_carrier_of_mem_normal hv) hy
        obtain ⟨s, rfl⟩ : ∃ s, FlatDisc.disc s = x := by
          refine ⟨Kirby.UnknotZeroTrace.Disc.mk !₂[x 0, x 1] ?_, ?_⟩
          · rw [← FlatDisc.norm_plane, hofP x (mem_flatDisc_iff.1 hx).2]
            exact hx.1
          · rw [FlatDisc.disc, Kirby.UnknotZeroTrace.Disc.val_mk]
            exact hofP x (mem_flatDisc_iff.1 hx).2
        exact Or.inr ⟨_, mem_range_self s, normal_unique (hfield s) hv
          (by rw [tangentMap_space]; exact hxv)⟩
      · exact Or.inl ⟨hv, hy⟩
    · rintro (⟨hv, -⟩ | ⟨_, ⟨s, rfl⟩, rfl⟩)
      · exact hv
      · exact hfield s

end DotSlide

variable {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}

open DotSlide in
/-- **The filled dot.**  The value of a diagram dotted on `E₀`, with `e₂` carried to the framing
along the disc, on the value of the flat disc at the dot is the value of `E₀`. -/
theorem Theory.of_evaluate_eq_of_disc {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {E₀ : Diagram L T} {D : Diagram (fun b : Option ι => b.elim roundUnknot L) T}
    (h : E₀.IsDottedOn D)
    (hn : ∀ x ∈ flatDisc, (⟨(D.ball none).toFun x,
      fderiv ℝ (D.ball none).toFun x (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ E₀.surface.normal)
    {U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hUc : U.surface.carrier = flatDisc) (hUf : U.surface.frames = FlatDisc.discFrames)
    (hUn : U.surface.normal = Set.range FlatDisc.discField) (d : ι → ℤ × ℤ)
    (lab : ∀ i, A.space (L i) (d i)) :
    letI := optionOrder ι
    DirectSum.of (fun p => A.space T p)
        (D.surface.degree N fun b : Option ι =>
          b.elim (U.surface.degree N fun e : Empty => e.elim) d)
        (A.evaluate D (fun b : Option ι => b.elim (U.surface.degree N fun e : Empty => e.elim) d)
          fun b => match b with
          | none => A.evaluate U (fun e : Empty => e.elim) fun e => e.elim
          | some i => lab i) =
      DirectSum.of (fun p => A.space T p) (E₀.surface.degree N d) (A.evaluate E₀ d lab) := by
  let := optionOrder ι
  let := sumOrder Empty ι
  have hcomp := A.evaluate_comp' U D (withEmpty E₀) (isInsertion_disc h hn hUc hUf hUn)
    (fun e : Empty => e.elim) d (fun e => e.elim) lab
  have hmono : @StrictMono (Empty ⊕ ι) ι (sumOrder Empty ι).toPartialOrder.toPreorder _
      (Equiv.emptySum Empty ι) := by
    rintro (e | i) (e' | j) hlt
    · exact e.elim
    · exact e.elim
    · exact e'.elim
    · exact Sum.Lex.inr_lt_inr_iff.1 hlt
  refine hcomp.symm.trans ?_
  refine ((A.of_evaluate_eq_of_isCarriedTo (withEmpty E₀) E₀ (f := Diffeomorph.refl _ _ ∞)
    (e := Equiv.emptySum Empty ι) (g := fun _ => Diffeomorph.refl _ _ ∞) ⟨?_, ?_, ?_, ?_, ?_,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, ?_⟩
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (fun p _ => rfl) (d' := d) (v' := lab) ?_).trans
    (by rw [koszulSign_of_strictMono hmono, Units.val_one, one_smul])).symm
  · simp [withEmpty, Diffeomorph.coe_refl]
  · simp [withEmpty, tangentMap_id, Prod.map, Diffeomorph.coe_refl]
  · simp [withEmpty, tangentMap_id, Diffeomorph.coe_refl]
  · rintro (e | i)
    · exact e.elim
    · simp [withEmpty, Diffeomorph.coe_refl]
  · rintro (e | i) p
    · exact e.elim
    · rfl
  · rintro (e | i)
    · exact e.elim
    · exact (L i).isMappedTo_refl
  · rintro (e | i)
    · exact e.elim
    · exact congrArg _ (A.transport_refl' _ _ _ _ _).symm

end Lasagna

end
