/-
Frames with some of the points of others.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ForgetPoints
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Based

/-!
# Subframes

A frame is a subframe of another when its further points are some of those of the other and the
same coordinates are normalised there.  A curve based at the larger frame keeps a curve based at
the smaller one, and every curve based at the smaller extends to one based at the larger.  Two
frames without common further points have a union, and there are frames with further points off
any finite set.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.IsSubframe`: subframes.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsSubframe.exists_keep` and
  `FarTopology.ConformalBlocks.PointedCurve.IsSubframe.exists_extend`: based curves.
* `FarTopology.ConformalBlocks.PointedCurve.exists_union`: unions.
* `FarTopology.ConformalBlocks.PointedCurve.exists_frame_avoiding`: frames off a finite set.
-/

open BordismB CFT Complex Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {m m' m'' : ℕ}

/-- A curve with some of the points of another, which both extend it, is extended by that one. -/
theorem IsExtension.of_trans {j : Fin m ↪ Fin m'} {j' : Fin m' ↪ Fin m''}
    {c : PointedCurve S m} {c' : PointedCurve S m'} {c'' : PointedCurve S m''}
    (h : IsExtension (j.trans j') c c'') (h' : IsExtension j' c' c'') : IsExtension j c c' := by
  refine ⟨MDifferentiable.comp (M' := c''.complexStructure.Curve)
    (ComplexStructure.mdifferentiable_id_symm h'.1) h.1, fun i => ?_⟩
  have hi : i.map id (j.trans j') = (i.map id j).map id j' := by cases i <;> rfl
  obtain ⟨hp, hc⟩ := h.2 i
  obtain ⟨hp', hc'⟩ := h'.2 (i.map id j)
  rw [hi] at hp hc
  have hpt : c'.point (i.map id j) = c.point i := hp'.symm.trans hp
  rw [hpt] at hc'
  exact ⟨hpt, hc'.symm.trans hc⟩

/-- Curves with the same germs are symmetric. -/
theorem IsExtension.symm {c c' : PointedCurve S m}
    (h : IsExtension (Embedding.refl _) c c') : IsExtension (Embedding.refl _) c' c := by
  refine ⟨ComplexStructure.mdifferentiable_id_symm h.1, fun i => ?_⟩
  obtain ⟨hp, hc⟩ := h.2 i
  have hi : i.map id (Embedding.refl (Fin m)) = i := by cases i <;> rfl
  rw [hi] at hp hc ⊢
  exact ⟨hp.symm, hp.symm ▸ hc.symm⟩

namespace PointedCurve

/-- The paths of the curves with some of the points of a smooth path are smooth. -/
theorem IsSmoothPath.of_isExtension {j : Fin m ↪ Fin m'} {c : ℝ → PointedCurve S m'}
    (hc : IsSmoothPath c) (h : ∀ t x, ∃ i : PointIndex S m,
      (c t).point (i.map id j) ∈ connectedComponent (α := S.surface.carrier) x) :
    IsSmoothPath fun t => (c t).keepPoints j (h t) :=
  ⟨hc.1, fun t i => hc.2 t (i.map id j)⟩

/-- The frame `F` is a **subframe** of `G` along `j`: the further points of `F` are points of `G`
and the same coordinates are normalised there for the two. -/
def IsSubframe (j : Fin m ↪ Fin m') (F : Frame S m) (G : Frame S m') : Prop :=
  ∀ k, G.point (Sum.inr (j k)) = F.point (Sum.inr k) ∧
    ∀ f, IsNormalisedAt (F.point (Sum.inr k)) (G.dir (Sum.inr (j k))) f ↔
      IsNormalisedAt (F.point (Sum.inr k)) (F.dir (Sum.inr k)) f

variable {F : Frame S m} {G : Frame S m'} {j : Fin m ↪ Fin m'}

/-- All the points of a subframe are points of the frame. -/
theorem IsSubframe.point_map (h : IsSubframe j F G) (i : PointIndex S m) :
    G.point (i.map id j) = F.point i := by
  rcases i with p | k
  · exact (G.point_inl p).trans (F.point_inl p).symm
  · exact (h k).1

/-- A subframe of a subframe is one. -/
theorem IsSubframe.trans {H : Frame S m''} {j' : Fin m' ↪ Fin m''} (h : IsSubframe j F G)
    (h' : IsSubframe j' G H) : IsSubframe (j.trans j') F H := fun k => by
  refine ⟨(h' (j k)).1.trans (h k).1, fun f => ?_⟩
  have h2 := (h' (j k)).2 f
  rw [(h k).1] at h2
  exact h2.trans ((h k).2 f)

/-- What a curve based at the larger frame extends is based at the smaller. -/
theorem IsSubframe.isBasedAt (h : IsSubframe j F G) {b : PointedCurve S m}
    {e : PointedCurve S m'} (he : e.IsBasedAt G) (hbe : IsExtension j b e) : b.IsBasedAt F := by
  have hp : ∀ i, b.point i = F.point i := fun i =>
    ((hbe.2 i).1.symm.trans (he _).1).trans (h.point_map i)
  refine isBasedAt_of_inr (fun k => hp _) fun k => ?_
  obtain ⟨-, h0, hd⟩ := he (Sum.inr (j k))
  rw [(h k).1] at h0 hd
  have hg : e.coord (Sum.inr (j k)) =ᶠ[𝓝 (F.point (Sum.inr k))] b.coord (Sum.inr k) := by
    rw [← hp]
    exact (hbe.2 (Sum.inr k)).2
  refine ((h k).2 _).1 ⟨hg.eq_of_nhds.symm.trans h0, ?_⟩
  rw [coordinateDifferential, ← hg.mfderiv_eq]
  exact hd

/-- A curve based at a frame keeps one based at a subframe. -/
theorem IsSubframe.exists_keep (h : IsSubframe j F G) {e : PointedCurve S m'}
    (he : e.IsBasedAt G) :
    ∃ b : PointedCurve S m, b.IsBasedAt F ∧ IsExtension j b e :=
  have hx : ∀ x, ∃ i : PointIndex S m,
      e.point (i.map id j) ∈ connectedComponent (α := S.surface.carrier) x := fun x => by
    obtain ⟨i, hi⟩ := F.exists_point_mem x
    exact ⟨i, by rwa [(he _).1, h.point_map]⟩
  ⟨_, h.isBasedAt he (e.isExtension_keepPoints j hx), e.isExtension_keepPoints j hx⟩

/-- A curve based at a subframe extends to one based at the frame. -/
theorem IsSubframe.exists_extend (h : IsSubframe j F G) {b : PointedCurve S m}
    (hb : b.IsBasedAt F) :
    ∃ e : PointedCurve S m', e.IsBasedAt G ∧ IsExtension j b e := by
  have key : ∀ k : Fin m', ∃ f : OpenPartialHomeomorph b.complexStructure.Curve ℂ,
      (f ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω b.complexStructure.Curve ∧
        G.point (Sum.inr k) ∈ f.source ∧ f (G.point (Sum.inr k)) = 0) ∧
        IsNormalisedAt (G.point (Sum.inr k)) (G.dir (Sum.inr k)) (f : S.surface.carrier → ℂ) ∧
        ∀ k₀, j k₀ = k → (f : S.surface.carrier → ℂ) = b.coord (Sum.inr k₀) := by
    intro k
    by_cases hk : k ∈ range j
    · obtain ⟨k₀, rfl⟩ := hk
      obtain ⟨hp, hn⟩ := hb (Sum.inr k₀)
      refine ⟨b.insertion.coord (Sum.inr k₀), ?_, ?_,
        fun k₁ hk₁ => by rw [j.injective hk₁]; rfl⟩
      · rw [(h k₀).1, ← hp]
        exact b.insertion.2 (Sum.inr k₀)
      · rw [(h k₀).1]
        exact ((h k₀).2 _).2 hn
    · obtain ⟨f, hf, hfm, hf0, hfd⟩ :=
        b.complexStructure.exists_coordinate (G.point (Sum.inr k)) (G.dir_ne_zero (Sum.inr k))
      refine ⟨f, ⟨hf, hfm, hf0⟩, ⟨hf0, ?_⟩, fun k₀ hk₀ => absurd ⟨k₀, hk₀⟩ hk⟩
      rw [hfd]
      exact ⟨one_im, by rw [one_re]; exact one_pos⟩
  choose f hf hn hold using key
  let e : PointedCurve S m' :=
    { complexStructure := b.complexStructure
      insertion := ⟨(⟨G.point, G.point.injective⟩,
        Sum.elim (fun p => b.insertion.coord (Sum.inl p)) f), by
          rintro (p | k)
          · have hp := b.insertion.2 (Sum.inl p)
            show _ ∧ G.point (Sum.inl p) ∈ _ ∧ (b.insertion.coord (Sum.inl p)) (G.point _) = 0
            rw [show G.point (Sum.inl p) = b.insertion.1.1 (Sum.inl p) from
              (G.point_inl p).trans (b.point_inl p).symm]
            exact hp
          · exact hf k⟩
      point_inl := G.point_inl
      exists_point_mem := G.exists_point_mem
      coord_ray := b.coord_ray }
  have he : e.IsBasedAt G := isBasedAt_of_inr (fun k => rfl) hn
  refine ⟨e, he, mdifferentiable_id, fun i => ?_⟩
  refine ⟨(h.point_map i).trans (hb i).1.symm, ?_⟩
  rcases i with p | k
  · exact .rfl
  · exact .of_eq (hold _ k rfl)

/-- The frame at which a curve is based is a subframe of one at which an extension is. -/
theorem isSubframe_of_isExtension {c : PointedCurve S m} {c' : PointedCurve S m'}
    (hc : c.IsBasedAt F) (hc' : c'.IsBasedAt G) (h : IsExtension j c c') :
    IsSubframe j F G := fun k => by
  have hpt : G.point (Sum.inr (j k)) = F.point (Sum.inr k) :=
    ((hc' _).1.symm.trans (h.2 (Sum.inr k)).1).trans (hc _).1
  refine ⟨hpt, fun f => ?_⟩
  obtain ⟨hp, -, hd⟩ := hc (Sum.inr k)
  obtain ⟨-, -, hd'⟩ := hc' (Sum.inr (j k))
  have hg : c'.coord (Sum.inr (j k)) =ᶠ[𝓝 (F.point (Sum.inr k))] c.coord (Sum.inr k) :=
    hp ▸ (h.2 (Sum.inr k)).2
  rw [hpt, coordinateDifferential, hg.mfderiv_eq] at hd'
  have hb : Injective (coordinateDifferential (c.coord (Sum.inr k)) (F.point (Sum.inr k))) :=
    hp ▸ (bijective_coordinateDifferential_of_preservesAt
      (c.preservesAt_coord (c.insertion.2 (Sum.inr k)).2.1)).1
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    coordinateDifferential (c.coord (Sum.inr k)) (F.point (Sum.inr k))
  change (D (F.dir (Sum.inr k))).im = 0 ∧ 0 < (D (F.dir (Sum.inr k))).re at hd
  change (D (G.dir (Sum.inr (j k)))).im = 0 ∧ 0 < (D (G.dir (Sum.inr (j k)))).re at hd'
  obtain ⟨r, hr, hrv⟩ : ∃ r : ℝ, 0 < r ∧ G.dir (Sum.inr (j k)) = r • F.dir (Sum.inr k) := by
    refine ⟨(D (G.dir (Sum.inr (j k)))).re / (D (F.dir (Sum.inr k))).re, div_pos hd'.2 hd.2,
      hb ?_⟩
    show D _ = D _
    rw [map_smul]
    apply Complex.ext
    · rw [smul_re, smul_eq_mul, div_mul_cancel₀ _ hd.2.ne']
    · rw [smul_im, smul_eq_mul, hd.1, hd'.1, mul_zero]
  simp only [IsNormalisedAt, hrv]
  erw [map_smul]
  simp [hr, hr.ne', mul_pos_iff_of_pos_left]

/-- A frame is a subframe of a union of two whenever both are subframes of a third. -/
theorem IsSubframe.exists_pair {n : ℕ} {F₂ : Frame S n} {U : Frame S (m + n)} {T : Frame S m''}
    {j₁ : Fin m ↪ Fin m''} {j₂ : Fin n ↪ Fin m''}
    (hU₁ : IsSubframe (Fin.castAddEmb n) F U) (hU₂ : IsSubframe (Fin.natAddEmb m) F₂ U)
    (h₁ : IsSubframe j₁ F T) (h₂ : IsSubframe j₂ F₂ T) :
    ∃ J : Fin (m + n) ↪ Fin m'', IsSubframe J U T ∧
      (Fin.castAddEmb n).trans J = j₁ ∧ (Fin.natAddEmb m).trans J = j₂ := by
  have hne : ∀ a b, j₁ a ≠ j₂ b := fun a b hab => by
    have h := ((h₁ a).1.symm.trans (congrArg (fun k => T.point (Sum.inr k)) hab)).trans (h₂ b).1
    rw [← (hU₁ a).1, ← (hU₂ b).1] at h
    have h' : (Fin.castAdd n a).val = (Fin.natAdd m b).val :=
      congrArg Fin.val (Sum.inr.inj (U.point.injective h))
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
    exact a.2.not_ge ((Nat.le_add_right _ _).trans_eq h'.symm)
  refine ⟨⟨Fin.addCases j₁ j₂, ?_⟩, ?_, ?_, ?_⟩
  · intro a b hab
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b => simp only [Fin.addCases_left] at hab; rw [j₁.injective hab]
      | right b =>
        simp only [Fin.addCases_left, Fin.addCases_right] at hab
        exact absurd hab (hne _ _)
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.addCases_left, Fin.addCases_right] at hab
        exact absurd hab.symm (hne _ _)
      | right b => simp only [Fin.addCases_right] at hab; rw [j₂.injective hab]
  · intro k
    induction k using Fin.addCases with
    | left a =>
      show T.point (Sum.inr (Fin.addCases j₁ j₂ (Fin.castAdd n a))) = _ ∧ ∀ f,
        IsNormalisedAt _ (T.dir (Sum.inr (Fin.addCases j₁ j₂ (Fin.castAdd n a)))) f ↔ _
      obtain ⟨hp, hn⟩ := hU₁ a
      rw [Fin.addCases_left]
      rw [show Fin.castAdd n a = Fin.castAddEmb n a from rfl, hp]
      exact ⟨(h₁ a).1, fun f => ((h₁ a).2 f).trans (hn f).symm⟩
    | right b =>
      show T.point (Sum.inr (Fin.addCases j₁ j₂ (Fin.natAdd m b))) = _ ∧ ∀ f,
        IsNormalisedAt _ (T.dir (Sum.inr (Fin.addCases j₁ j₂ (Fin.natAdd m b)))) f ↔ _
      obtain ⟨hp, hn⟩ := hU₂ b
      rw [Fin.addCases_right]
      rw [show Fin.natAdd m b = Fin.natAddEmb m b from rfl, hp]
      exact ⟨(h₂ b).1, fun f => ((h₂ b).2 f).trans (hn f).symm⟩
  · exact Embedding.ext fun a => show Fin.addCases j₁ j₂ (Fin.castAdd n a) = j₁ a from
      Fin.addCases_left a
  · exact Embedding.ext fun b => show Fin.addCases j₁ j₂ (Fin.natAdd m b) = j₂ b from
      Fin.addCases_right b

/-- **Unions of frames**: two frames without common further points are subframes of one. -/
theorem exists_union {n : ℕ} (F₁ : Frame S m) (F₂ : Frame S n)
    (h : ∀ a b, F₁.point (Sum.inr a) ≠ F₂.point (Sum.inr b)) :
    ∃ U : Frame S (m + n),
      IsSubframe (Fin.castAddEmb n) F₁ U ∧ IsSubframe (Fin.natAddEmb m) F₂ U := by
  let g : Fin (m + n) → S.surface.carrier :=
    Fin.addCases (fun a => F₁.point (Sum.inr a)) fun b => F₂.point (Sum.inr b)
  let d : Fin (m + n) → EuclideanSpace ℝ (Fin 2) :=
    Fin.addCases (fun a => F₁.dir (Sum.inr a)) fun b => F₂.dir (Sum.inr b)
  have hinj : Injective (Sum.elim (fun p : S.points => (p : S.surface.carrier)) g) := by
    refine Subtype.val_injective.sumElim ?_ fun p k hpk => ?_
    · intro a b hab
      induction a using Fin.addCases with
      | left a =>
        induction b using Fin.addCases with
        | left b =>
          simp only [g, Fin.addCases_left] at hab
          rw [Sum.inr.inj (F₁.point.injective hab)]
        | right b =>
          simp only [g, Fin.addCases_left, Fin.addCases_right] at hab
          exact absurd hab (h _ _)
      | right a =>
        induction b using Fin.addCases with
        | left b =>
          simp only [g, Fin.addCases_left, Fin.addCases_right] at hab
          exact absurd hab.symm (h _ _)
        | right b =>
          simp only [g, Fin.addCases_right] at hab
          rw [Sum.inr.inj (F₂.point.injective hab)]
    · induction k using Fin.addCases with
      | left a =>
        simp only [g, Fin.addCases_left, ← F₁.point_inl p] at hpk
        exact Sum.inl_ne_inr (F₁.point.injective hpk)
      | right b =>
        simp only [g, Fin.addCases_right, ← F₂.point_inl p] at hpk
        exact Sum.inl_ne_inr (F₂.point.injective hpk)
  refine ⟨⟨⟨_, hinj⟩, fun p => rfl, fun x => ?_,
    Sum.elim (fun p => F₁.dir (Sum.inl p)) d, ?_, F₁.ray_dir⟩, fun a => ?_, fun b => ?_⟩
  · obtain ⟨i, hi⟩ := F₁.exists_point_mem x
    rcases i with p | a
    · refine ⟨Sum.inl p, ?_⟩
      show (p : S.surface.carrier) ∈ _
      rwa [← F₁.point_inl p]
    · refine ⟨Sum.inr (Fin.castAdd n a), ?_⟩
      show g (Fin.castAdd n a) ∈ _
      simpa only [g, Fin.addCases_left] using hi
  · rintro (p | k)
    · exact F₁.dir_ne_zero _
    · induction k using Fin.addCases with
      | left a => simpa only [Sum.elim_inr, d, Fin.addCases_left] using F₁.dir_ne_zero _
      | right b => simpa only [Sum.elim_inr, d, Fin.addCases_right] using F₂.dir_ne_zero _
  · refine ⟨show g (Fin.castAdd n a) = F₁.point (Sum.inr a) from Fin.addCases_left a,
      fun f => ?_⟩
    show IsNormalisedAt _ (d (Fin.castAdd n a)) f ↔ _
    rw [show d (Fin.castAdd n a) = F₁.dir (Sum.inr a) from Fin.addCases_left a]
  · refine ⟨show g (Fin.natAdd m b) = F₂.point (Sum.inr b) from Fin.addCases_right b,
      fun f => ?_⟩
    show IsNormalisedAt _ (d (Fin.natAdd m b)) f ↔ _
    rw [show d (Fin.natAdd m b) = F₂.dir (Sum.inr b) from Fin.addCases_right b]

/-- **Frames off a finite set**, with a further point in each component. -/
theorem exists_frame_avoiding {X : Set S.surface.carrier} (hX : X.Finite) :
    ∃ (n : ℕ) (F : Frame S n), ∀ k, F.point (Sum.inr k) ∉ X := by
  classical
  have := S.surface.finite_connectedComponents
  have : LocallyConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : Fintype (ConnectedComponents S.surface.carrier) := Fintype.ofFinite _
  have hfree : ∀ K : ConnectedComponents S.surface.carrier,
      ∃ x, ConnectedComponents.mk x = K ∧ x ∉ X ∪ S.points := by
    intro K
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
    let e := chartAt (EuclideanSpace ℝ (Fin 2)) y
    have hinf : (e '' (e.source ∩ connectedComponent y)).Infinite :=
      infinite_of_mem_nhds (e y) ((e.isOpen_image_source_inter
        isOpen_connectedComponent).mem_nhds
          ⟨y, ⟨mem_chart_source _ y, mem_connectedComponent⟩, rfl⟩)
    obtain ⟨x, hx, hx'⟩ :=
      (hinf.of_image e).exists_notMem_finite (hX.union S.points.finite_toSet)
    exact ⟨x, ConnectedComponents.coe_eq_coe'.2 hx.2, hx'⟩
  choose x hx hxX using hfree
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  let e := (Fintype.equivFin (ConnectedComponents S.surface.carrier)).symm
  have hinj : Injective (Sum.elim (fun p : S.points => (p : S.surface.carrier))
      fun k => x (e k)) :=
    Subtype.val_injective.sumElim
      (fun a b h => e.injective ((hx _).symm.trans ((congrArg _ h).trans (hx _))))
      fun p k h => hxX (e k) (Or.inr (h ▸ p.2))
  refine ⟨_, ⟨⟨_, hinj⟩, fun p => rfl, fun y => ⟨Sum.inr (e.symm (ConnectedComponents.mk y)), ?_⟩,
    Sum.elim (fun p => (S.ray p).someVector) fun _ => v, ?_,
    fun p => (S.ray p).someVector_ray⟩, fun k h => hxX (e k) (Or.inl h)⟩
  · refine ConnectedComponents.coe_eq_coe'.1 ?_
    show ConnectedComponents.mk (x (e (e.symm _))) = _
    rw [e.apply_symm_apply, hx]
  · rintro (p | k)
    · exact (S.ray p).someVector_ne_zero
    · exact hv

end PointedCurve

end FarTopology.ConformalBlocks

end
