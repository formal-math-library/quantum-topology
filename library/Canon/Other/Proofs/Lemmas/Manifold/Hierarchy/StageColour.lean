import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.PieceSides
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageGaps
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.TraceCorners
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Mesh
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Colouring a plain stage

A gap of a plain stage returns if both its ends are on the edge of the stage. The pieces through
such ends part each tetrahedron of the mesh, and the parity of the pieces crossed, fitted together
and read in the manifold through the map of the mesh, is a colour of the open stage that is one in
a returning gap and zero on the next edge. The open stage is connected, so no gap returns.

## Main definitions

* `Canon.Chartwise.InReturnGap`, `Canon.Chartwise.returnPieces`

## Main results

* `Canon.Chartwise.exists_parity`: the parity of a union of pieces in a tetrahedron.
* `Canon.Chartwise.IsStageGap.apply_succ_eq_zero`: a gap of a plain stage reaches the next edge.
-/

noncomputable section

open Set Metric Filter Topology Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E}
  {H : ℕ → E → ℝ} {n j : ℕ} {f : E → ℝ} {T : Finset E} {p q a b z : E}

/-! ### The mesh -/

omit [FiniteDimensional ℝ E] in
/-- A point of an edge other than a vertex lies only in the faces that hold the edge. -/
theorem subset_face_of_mem_segment (hpq : {p, q} ∈ K.faces) (hT : T ∈ K.faces)
    (hz : z ∈ segment ℝ p q) (hzT : z ∈ convexHull ℝ (T : Set E)) (hzv : {z} ∉ K.faces) :
    p ∈ T ∧ q ∈ T := by
  classical
  have hmem := K.inter_subset_convexHull hpq hT ⟨by simpa using hz, hzT⟩
  rw [← Finset.coe_inter] at hmem
  have hfull : ({p, q} : Finset E) ∩ T = {p, q} := by
    by_contra hne
    have hcard : (({p, q} : Finset E) ∩ T).card ≤ 1 := by
      have h1 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.inter_subset_left (s₁ := ({p, q} : Finset E)) (s₂ := T), hne⟩)
      have h2 : ({p, q} : Finset E).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨v, hv⟩ := Finset.card_le_one_iff_subset_singleton.1 hcard
    rcases Finset.subset_singleton_iff.1 hv with he | he
    · simp [he] at hmem
    · rw [he, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hmem
      subst hmem
      refine hzv (K.down_closed hT ?_ (by simp))
      exact he ▸ Finset.inter_subset_right
  exact ⟨Finset.inter_subset_right (hfull.ge (by simp)),
    Finset.inter_subset_right (hfull.ge (by simp))⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Next to each point of a simplex there are points where a transverse function is not zero. -/
theorem IsTransverseTo.nonempty_inter_ne_zero (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hT : T ∈ K.faces) (hz : z ∈ convexHull ℝ (T : Set E)) {U : Set E} (hU : U ∈ 𝓝 z) :
    ∃ x ∈ U ∩ convexHull ℝ (T : Set E), f x ≠ 0 := by
  by_contra! hzero
  obtain ⟨w, hw, hne⟩ := hf T hT z hz (hzero z ⟨mem_of_mem_nhds hU, hz⟩)
  have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
    ((hd.contDiffAt (K.convexHull_subset_space hT hz)).differentiableAt (by simp)).hasFDerivAt
  -- the derivative vanishes towards each vertex
  have hvert : ∀ v ∈ T, fderiv ℝ f z (v - z) = 0 := fun v hv => by
    have hline : Tendsto (fun r : ℝ => z + r • (v - z)) (𝓝 0) (𝓝 z) := by
      simpa using ((continuous_id.smul continuous_const).const_add z).tendsto (0 : ℝ)
    have hder : HasDerivWithinAt (fun r : ℝ => f (z + r • (v - z))) (fderiv ℝ f z (v - z))
        (Ici 0) 0 := by
      refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hfd) ?_).hasDerivWithinAt
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v - z)).const_add z
    have hev : (fun r : ℝ => f (z + r • (v - z))) =ᶠ[𝓝[Ici 0] 0] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iic_mem_nhds zero_lt_one), (hline.mono_left nhdsWithin_le_nhds).eventually hU]
        with r hr0 hr1 hrU
      exact hzero _ ⟨hrU, (convex_convexHull ℝ _).add_smul_sub_mem hz
        (subset_convexHull ℝ _ hv) ⟨hr0, hr1⟩⟩
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hder
      ((hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr_of_eventuallyEq hev
        (by simpa using hzero z ⟨mem_of_mem_nhds hU, hz⟩))
  refine hne ?_
  have hle : vectorSpan ℝ (T : Set E) ≤ LinearMap.ker (fderiv ℝ f z).toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub]
    rw [← sub_sub_sub_cancel_right u v z, map_sub, hvert u hu, hvert v hv, sub_zero]
  exact hle hw

/-! ### The parity of a union of pieces -/

omit [DecidableEq E] in
/-- A union of pieces of a transverse function in a tetrahedron is closed and has a parity, which
changes with the sign of the function across it and nowhere else. -/
theorem exists_parity (hf : IsTransverseTo K f) (hd : IsSmoothNear K f) (hT : T ∈ K.faces)
    {B : Set E} (hB : B ⊆ {x | f x = 0} ∩ convexHull ℝ (T : Set E))
    (hsat : ∀ y ∈ B, connectedComponentIn ({x | f x = 0} ∩ convexHull ℝ (T : Set E)) y ⊆ B) :
    IsClosed B ∧ ∃ (ε : E → ZMod 2) (c : E → ZMod 2),
      (∀ C ⊆ convexHull ℝ (T : Set E) \ B, IsPreconnected C → ∀ x ∈ C, ∀ x' ∈ C, ε x = ε x') ∧
      (∀ y ∈ B, ∀ᶠ x in 𝓝 y, x ∈ convexHull ℝ (T : Set E) \ B →
        ε x = c y + if 0 < f x then 1 else 0) ∧
      ∀ y ∈ B, ∀ᶠ x in 𝓝 y, x ∈ B → c x = c y := by
  classical
  set D := convexHull ℝ (T : Set E)
  set Z := {x | f x = 0} ∩ D
  have hDc : IsCompact D := T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hZc : IsCompact Z := by
    refine hDc.of_isClosed_subset ?_ inter_subset_right
    rw [show Z = D ∩ f ⁻¹' {0} from inter_comm _ _]
    exact (hd.continuousOn.mono (K.convexHull_subset_space hT)).preimage_isClosed_of_isClosed
      hDc.isClosed isClosed_singleton
  set cc := connectedComponentIn Z
  have hloc : ∀ y ∈ Z, ∀ᶠ x in 𝓝 y, x ∈ Z → x ∈ cc y := fun y hy =>
    hf.eventually_mem_connectedComponentIn hd hT hy
  have hfin : (cc '' B).Finite := by
    obtain ⟨t, ht⟩ := hZc.elim_nhds_subcover' (fun y _ => {x | x ∈ Z → x ∈ cc y})
      fun y hy => hloc y hy
    refine (t.finite_toSet.image fun y : Z => cc y).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (hB hx))
    exact ⟨y, hy, connectedComponentIn_eq (hxy (hB hx))⟩
  have hclosed : ∀ y, IsClosed (cc y) := fun y => by
    refine closure_subset_iff_isClosed.1 fun x hx => ?_
    have hxZ : x ∈ Z := closure_minimal (connectedComponentIn_subset _ _) hZc.isClosed hx
    obtain ⟨w, hw, hwy⟩ := mem_closure_iff_nhds.1 hx _ (hloc x hxZ)
    have hwZ := connectedComponentIn_subset _ _ hwy
    show x ∈ connectedComponentIn Z y
    rw [connectedComponentIn_eq hwy, ← connectedComponentIn_eq (hw hwZ)]
    exact mem_connectedComponentIn hxZ
  have hBU : B = ⋃ P ∈ cc '' B, P := by
    refine subset_antisymm (fun y hy => mem_iUnion₂.2
      ⟨cc y, mem_image_of_mem cc hy, mem_connectedComponentIn (hB hy)⟩) ?_
    simp only [biUnion_image, iUnion₂_subset_iff]
    exact fun y hy => hsat y hy
  have hBc : IsClosed B := by
    rw [hBU]
    exact hfin.isClosed_biUnion fun P ⟨y, _, hy⟩ => hy ▸ hclosed y
  have hex : ∀ P ∈ cc '' B, ∃ s : E → ZMod 2,
      (∀ C ⊆ D \ P, IsPreconnected C → ∀ x ∈ C, ∀ x' ∈ C, s x = s x') ∧
      ∀ y ∈ P, ∃ U ∈ 𝓝 y, ∃ c : ZMod 2, ∀ x ∈ U ∩ (D \ P),
        s x = c + if 0 < f x then 1 else 0 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hf.exists_sides hd hT (hB hy)
  choose! s hs₁ hs₂ using hex
  let ε : E → ZMod 2 := fun x => ∑ P ∈ hfin.toFinset, s P x
  have hsub : ∀ P ∈ cc '' B, P ⊆ B := fun P hP x hx => hBU ▸ mem_biUnion hP hx
  have hlocal : ∀ y ∈ B, ∃ U ∈ 𝓝 y, ∃ c : ZMod 2, ∀ x ∈ U ∩ (D \ B),
      ε x = c + if 0 < f x then 1 else 0 := fun y hy => by
    have hP₀ : cc y ∈ cc '' B := mem_image_of_mem cc hy
    obtain ⟨U, hU, c, hc⟩ := hs₂ (cc y) hP₀ y (mem_connectedComponentIn (hB hy))
    have hothers : IsClosed (⋃ P ∈ cc '' B \ {cc y}, P) :=
      (hfin.sdiff).isClosed_biUnion fun P hP => by
        obtain ⟨w, -, rfl⟩ := hP.1
        exact hclosed w
    have hyo : y ∉ ⋃ P ∈ cc '' B \ {cc y}, P := by
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      rintro P ⟨⟨w, hw, rfl⟩, hne⟩ hyw
      exact hne (connectedComponentIn_eq hyw)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (inter_mem hU (hothers.isOpen_compl.mem_nhds hyo))
    refine ⟨ball y r, ball_mem_nhds y hr,
      c + ∑ P ∈ hfin.toFinset.erase (cc y), s P y, fun x hx => ?_⟩
    show ∑ P ∈ hfin.toFinset, s P x = _
    rw [← Finset.add_sum_erase _ _ (hfin.mem_toFinset.2 hP₀),
      hc x ⟨(hball hx.1).1, hx.2.1, fun hxP => hx.2.2 (hsub _ hP₀ hxP)⟩]
    have hrest : ∀ P ∈ hfin.toFinset.erase (cc y), s P x = s P y := fun P hP => by
      obtain ⟨hne, hP⟩ := Finset.mem_erase.1 hP
      rw [hfin.mem_toFinset] at hP
      exact hs₁ P hP (ball y r ∩ D)
        (fun w hw => ⟨hw.2, fun hwP => (hball hw.1).2 (mem_biUnion ⟨hP, hne⟩ hwP)⟩)
        ((convex_ball y r).inter (convex_convexHull ℝ _)).isPreconnected x ⟨hx.1, hx.2.1⟩
        y ⟨mem_ball_self hr, (hB hy).2⟩
    rw [Finset.sum_congr rfl hrest]
    abel
  choose! U hU c hc using hlocal
  refine ⟨hBc, ε, c, fun C hC hCp x hx x' hx' => Finset.sum_congr rfl fun P hP => ?_,
    fun y hy => mem_of_superset (hU y hy) fun x hx hxD => hc y hy x ⟨hx, hxD⟩,
    fun y hy => mem_of_superset (interior_mem_nhds.2 (hU y hy)) fun x hx hxB => ?_⟩
  · rw [hfin.mem_toFinset] at hP
    exact hs₁ P hP C (fun w hw => ⟨(hC hw).1, fun hwP => (hC hw).2 (hsub P hP hwP)⟩) hCp x hx
      x' hx'
  · -- the constant is read from a point off the pieces
    obtain ⟨w, ⟨⟨hwy, hwx⟩, hwD⟩, hw⟩ := hf.nonempty_inter_ne_zero hd hT (hB hxB).2
      (inter_mem (mem_interior_iff_mem_nhds.1 hx) (hU x hxB))
    have hwB : w ∉ B := fun hwB => hw (hB hwB).1
    exact add_right_cancel ((hc x hxB w ⟨hwx, hwD, hwB⟩).symm.trans (hc y hy w ⟨hwy, hwD, hwB⟩))

/-! ### Returning gaps -/

/-- The point is inside a gap both ends of which are on the edge of the stage. -/
def InReturnGap (K : SimplicialComplex ℝ E) (H : ℕ → E → ℝ) (j : ℕ) (z : E) : Prop :=
  ∃ a b, IsStageGap K H j a b ∧ H j a = 0 ∧ H j b = 0 ∧ z ∈ openSegment ℝ a b

/-- The pieces of the edge of the stage in the simplex that hold an end of a returning gap. -/
def returnPieces (K : SimplicialComplex ℝ E) (H : ℕ → E → ℝ) (j : ℕ) (T : Finset E) : Set E :=
  {z ∈ {x | H j x = 0} ∩ convexHull ℝ (T : Set E) | ∃ a ∈ connectedComponentIn
    ({x | H j x = 0} ∩ convexHull ℝ (T : Set E)) z, ∃ b, IsStageGap K H j a b ∧ H j b = 0}

omit [FiniteDimensional ℝ E] in
/-- Along an edge, a parity of the returning pieces is the returning gaps up to a constant. -/
theorem parity_add_inReturnGap_eq [∀ x, Decidable (InReturnGap K H j x)]
    (hf : IsTransverseTo K (H j)) (hd : IsSmoothNear K (H j))
    (hvert : ∀ v, {v} ∈ K.faces → ¬ (0 ≤ H j v ∧ H (j + 1) v ≤ 0))
    (hp : p ∈ T) (hq : q ∈ T) (hpq : {p, q} ∈ K.faces) (hne : p ≠ q)
    (hmem : ∀ x ∈ segment ℝ p q,
      x ∈ returnPieces K H j T ↔ H j x = 0 ∧ ∃ b, IsStageGap K H j x b ∧ H j b = 0)
    {ε c : E → ZMod 2}
    (hε : ∀ C ⊆ convexHull ℝ (T : Set E) \ returnPieces K H j T, IsPreconnected C →
      ∀ x ∈ C, ∀ x' ∈ C, ε x = ε x')
    (hεc : ∀ y ∈ returnPieces K H j T, ∀ᶠ x in 𝓝 y,
      x ∈ convexHull ℝ (T : Set E) \ returnPieces K H j T →
        ε x = c y + if 0 < H j x then 1 else 0)
    (hBc : IsClosed (returnPieces K H j T))
    (hz : z ∈ segment ℝ p q) (hzB : z ∉ returnPieces K H j T) :
    (ε z + if InReturnGap K H j z then 1 else 0) = ε p := by
  classical
  set D := convexHull ℝ (T : Set E)
  set B := returnPieces K H j T
  set u : ℝ → E := fun t => AffineMap.lineMap p q t with hu
  have huc : Continuous u := AffineMap.lineMap_continuous
  have huseg : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ segment ℝ p q := fun t ht =>
    segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ ht
  have hsegD : segment ℝ p q ⊆ D :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)
  -- a returning gap on the edge, in the coordinate of the edge
  have hgap : ∀ t ∈ Icc (0 : ℝ) 1, InReturnGap K H j (u t) →
      ∃ ta ∈ Icc (0 : ℝ) 1, ∃ tb ∈ Icc (0 : ℝ) 1, u ta ∈ B ∧ u tb ∈ B ∧ ta < t ∧ t < tb ∧
        ∀ s ∈ Ioo ta tb, InReturnGap K H j (u s) := by
    rintro t ht ⟨a, b, hab, ha, hb, htab⟩
    obtain ⟨⟨p', q', hne', hpq', ha', hb'⟩, -, -, -, hin⟩ := id hab
    have hv : {u t} ∉ K.faces := fun hv => hvert _ hv ⟨(hin _ htab).1.le, (hin _ htab).2.le⟩
    have htT' : u t ∈ convexHull ℝ (({p', q'} : Finset E) : Set E) := by
      rw [Finset.coe_pair, convexHull_pair]
      exact (convex_segment p' q').segment_subset ha' hb' (openSegment_subset_segment ℝ a b htab)
    obtain ⟨h1, h2⟩ := subset_face_of_mem_segment hpq hpq' (huseg t ht) htT' hv
    have hseg : segment ℝ p' q' = segment ℝ p q := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
        first | exact absurd rfl hne | rfl | exact segment_symm ℝ _ _
    rw [hseg, segment_eq_image_lineMap] at ha' hb'
    obtain ⟨ta, hta, rfl⟩ := ha'
    obtain ⟨tb, htb, rfl⟩ := hb'
    wlog hlt : ta < tb generalizing ta tb
    · rcases (not_lt.1 hlt).lt_or_eq with hlt' | rfl
      · exact this tb htb hb ta hta ha hab.symm (by rwa [openSegment_symm])
          (fun x hx => hin x (by rwa [openSegment_symm])) hlt'
      · exact absurd rfl hab.2.1
    have hgi := openSegment_lineMap p q hlt
    obtain ⟨s, hs, hst⟩ := hgi ▸ htab
    obtain rfl : s = t := AffineMap.lineMap_injective ℝ hne hst
    exact ⟨ta, hta, tb, htb, (hmem _ (huseg ta hta)).2 ⟨ha, _, hab, hb⟩,
      (hmem _ (huseg tb htb)).2 ⟨hb, _, hab.symm, ha⟩, hs.1, hs.2,
      fun s' hs' => ⟨_, _, hab, ha, hb, hgi ▸ mem_image_of_mem _ hs'⟩⟩
  let G : Icc (0 : ℝ) 1 → ZMod 2 := fun t =>
    if u t ∈ B then c (u t) else ε (u t) + if InReturnGap K H j (u t) then 1 else 0
  have hG : IsLocallyConstant G := by
    refine (IsLocallyConstant.iff_eventually_eq G).2 fun ⟨t, ht⟩ => ?_
    rw [nhds_subtype, eventually_comap]
    by_cases htB : u t ∈ B
    · -- at an end of a returning gap both terms change with the sign
      obtain ⟨ht0, b, hgb, hb0⟩ := (hmem _ (huseg t ht)).1 htB
      obtain ⟨hne'', hin⟩ := hgb.2.1, hgb.2.2.2.2
      obtain ⟨⟨p', q', hne', hpq', ha', hb'⟩, -, -, -, -⟩ := hgb
      have hseg : segment ℝ p' q' = segment ℝ p q := by
        rw [← convexHull_pair, ← convexHull_pair, ← Finset.coe_pair, ← Finset.coe_pair,
          hf.pair_eq hpq hne hpq' hne' (huseg t ht) ha' ht0]
      rw [hseg, segment_eq_image_lineMap] at hb'
      obtain ⟨tb, htb, rfl⟩ := hb'
      have htne : t ≠ tb := fun e => hne'' (by rw [e])
      have hfin' : {s ∈ Icc (0 : ℝ) 1 | u s ∈ B}.Finite := by
        refine (hf.finite_edge hd hpq (Finset.card_pair hne)).preimage
          (AffineMap.lineMap_injective ℝ hne).injOn |>.subset fun s hs => ⟨hs.2.1.1, ?_⟩
        rw [Finset.coe_pair, convexHull_pair]
        exact huseg s hs.1
      have hothers : ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) 1 → s ≠ t → u s ∉ B := by
        filter_upwards [(hfin'.sdiff (t := {t})).isClosed.isOpen_compl.mem_nhds
          (show t ∉ {s ∈ Icc (0 : ℝ) 1 | u s ∈ B} \ {t} from fun h' => h'.2 rfl)] with s hs h1 h2 h3
        exact hs ⟨⟨h1, h3⟩, h2⟩
      have hεt : ∀ᶠ s in 𝓝 t, u s ∈ D \ B → ε (u s) = c (u t) + if 0 < H j (u s) then 1 else 0 :=
        huc.continuousAt.eventually (hεc _ htB)
      -- on the side of the partner in the gap, on the other side outside the stage
      have hsgn := hf.eventually_sign hd hpq (huseg t ht) ht0
      have hkey : ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) 1 → s ≠ t →
          (InReturnGap K H j (u s) ↔ 0 < H j (u s)) := by
        rw [eventually_nhdsWithin_iff] at hsgn
        obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hsgn
        have hwin : ∀ s, (t < s ∧ s < tb ∨ tb < s ∧ s < t) →
            u s ∈ openSegment ℝ (u t) (u tb) := by
          rintro s (hs | hs)
          · rw [hu, openSegment_lineMap p q (hs.1.trans hs.2)]
            exact mem_image_of_mem _ hs
          · rw [openSegment_symm, hu, openSegment_lineMap p q (hs.1.trans hs.2)]
            exact mem_image_of_mem _ hs
        have hpair : ∀ r : ℝ, 0 < r → r < δ → H j (u (t + r)) * H j (u (t - r)) < 0 :=
          fun r hr hrδ => by
          have := hδs (y := r) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hr]) hr
          have e₁ : u t + r • (q - p) = u (t + r) := by
            simp only [hu, AffineMap.lineMap_apply_module]; module
          have e₂ : u t - r • (q - p) = u (t - r) := by
            simp only [hu, AffineMap.lineMap_apply_module]; module
          rwa [e₁, e₂] at this
        refine Metric.eventually_nhds_iff.2 ⟨min δ |tb - t|,
          lt_min hδ (abs_pos.2 (sub_ne_zero.2 htne.symm)), fun s hs _ hst => ⟨?_, fun hpos => ?_⟩⟩
        · rintro ⟨a', b', hg', -, -, hs'⟩
          exact (hg'.2.2.2.2 _ hs').1
        rw [Real.dist_eq, lt_min_iff] at hs
        obtain ⟨hs₁, hs₂⟩ := hs
        -- the mirror image of the point, if it is not in the gap, is
        have hopp : ∀ s', (t < s' ∧ s' < tb ∨ tb < s' ∧ s' < t) → 0 < H j (u s') :=
          fun s' hs' => (hin _ (hwin s' hs')).1
        by_contra hnot
        have hsout : ¬ (t < s ∧ s < tb ∨ tb < s ∧ s < t) := fun hs' =>
          hnot ⟨_, _, ⟨⟨p, q, hne, hpq, huseg t ht, huseg tb htb⟩, hne'', .inl ht0, .inl hb0, hin⟩,
            ht0, hb0, hwin s hs'⟩
        have hmir : t < 2 * t - s ∧ 2 * t - s < tb ∨ tb < 2 * t - s ∧ 2 * t - s < t := by
          rcases hst.lt_or_gt with h1 | h1 <;> rcases htne.lt_or_gt with h2 | h2
          · rw [abs_of_neg (by linarith)] at hs₂
            rw [abs_of_pos (by linarith)] at hs₂
            left; constructor <;> linarith
          · rw [abs_of_neg (by linarith)] at hs₂
            rw [abs_of_neg (by linarith)] at hs₂
            exact absurd (Or.inr ⟨by linarith, h1⟩) hsout
          · rw [abs_of_pos (by linarith)] at hs₂
            rw [abs_of_pos (by linarith)] at hs₂
            exact absurd (Or.inl ⟨h1, by linarith⟩) hsout
          · rw [abs_of_pos (by linarith)] at hs₂
            rw [abs_of_neg (by linarith)] at hs₂
            right; constructor <;> linarith
        have hpos' := hopp _ hmir
        have hneg := hpair |s - t| (abs_pos.2 (sub_ne_zero.2 hst)) hs₁
        rcases hst.lt_or_gt with h1 | h1
        · rw [abs_of_neg (by linarith), show t + -(s - t) = 2 * t - s by ring,
            show t - -(s - t) = s by ring] at hneg
          exact absurd hneg (not_lt.2 (mul_pos hpos' hpos).le)
        · rw [abs_of_pos (by linarith), show t + (s - t) = s by ring,
            show t - (s - t) = 2 * t - s by ring] at hneg
          exact absurd hneg (not_lt.2 (mul_pos hpos hpos').le)
      filter_upwards [hothers, hεt, hkey] with s h1 h2 h3
      rintro ⟨s', hs'⟩ rfl
      simp only [G, htB, if_true]
      rcases eq_or_ne s' t with rfl | hst
      · simp [htB]
      · rw [if_neg (h1 hs' hst), h2 ⟨hsegD (huseg s' hs'), h1 hs' hst⟩, add_assoc]
        by_cases hpos : 0 < H j (u s')
        · rw [if_pos hpos, if_pos ((h3 hs' hst).2 hpos), CharTwo.add_self_eq_zero, add_zero]
        · rw [if_neg hpos, if_neg (fun hi => hpos ((h3 hs' hst).1 hi)), add_zero, add_zero]
    · -- elsewhere both terms are constant
      obtain ⟨r, hr, hball⟩ :=
        Metric.mem_nhds_iff.1 (huc.continuousAt (hBc.isOpen_compl.mem_nhds htB))
      filter_upwards [Metric.ball_mem_nhds t hr] with s hs
      rintro ⟨s', hs'⟩ rfl
      have hsB : u s' ∉ B := hball hs
      simp only [G, htB, hsB, if_false]
      have hIcc : segment ℝ t s' ⊆ Icc 0 1 ∩ ball t r :=
        subset_inter ((convex_Icc 0 1).segment_subset ht hs')
          ((convex_ball t r).segment_subset (mem_ball_self hr) hs)
      have hiff : InReturnGap K H j (u s') ↔ InReturnGap K H j (u t) := by
        constructor <;> intro hi
        · obtain ⟨ta, hta, tb, htb, haB, hbB, h1, h2, hall⟩ := hgap s' hs' hi
          refine hall t ⟨?_, ?_⟩ <;> by_contra! hle
          · exact hball (hIcc (segment_eq_uIcc t s' ▸ mem_uIcc.2 (.inl ⟨hle, h1.le⟩))).2 haB
          · exact hball (hIcc (segment_eq_uIcc t s' ▸ mem_uIcc.2 (.inr ⟨h2.le, hle⟩))).2 hbB
        · obtain ⟨ta, hta, tb, htb, haB, hbB, h1, h2, hall⟩ := hgap t ht hi
          refine hall s' ⟨?_, ?_⟩ <;> by_contra! hle
          · exact hball (hIcc (segment_eq_uIcc t s' ▸ mem_uIcc.2 (.inr ⟨hle, h1.le⟩))).2 haB
          · exact hball (hIcc (segment_eq_uIcc t s' ▸ mem_uIcc.2 (.inl ⟨h2.le, hle⟩))).2 hbB
      rw [hε (u '' segment ℝ t s')
        (image_subset_iff.2 fun w hw => ⟨hsegD (huseg w (hIcc hw).1), hball (hIcc hw).2⟩)
        ((convex_segment t s').isPreconnected.image u huc.continuousOn) (u s')
        (mem_image_of_mem u (right_mem_segment ℝ t s')) (u t)
        (mem_image_of_mem u (left_mem_segment ℝ t s'))]
      simp only [hiff]
  have hp0 : ¬ InReturnGap K H j p := fun ⟨_, _, hg', _, _, hp'⟩ =>
    hvert p (left_mem_faces hpq) ⟨(hg'.2.2.2.2 p hp').1.le, (hg'.2.2.2.2 p hp').2.le⟩
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have heq := hG.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hpB : p ∉ B := fun hpB => hf.apply_vertex_ne_zero (left_mem_faces hpq) hpB.1.1
  have hu0 : u 0 = p := AffineMap.lineMap_apply_zero p q
  simpa [G, hu0, hzB, hpB, hp0, hu] using heq

/-! ### The colour -/

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {φ : E → N} {O : Set N}
  {h : ℕ → N → ℝ} {g : ℕ → N → Circle}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The pieces of the edge of a plain stage with an end of a returning gap hold only such ends. -/
theorem mem_returnPieces_iff (hc : IsStageChain O h g n) (hm : IsMeshed K φ h n)
    (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hj : j ∈ Finset.Icc 1 n)
    (hT : T ∈ K.faces) (h4 : T.card = 4) (hp : IsPlainStage K (fun i => h i ∘ φ) j)
    (hz : z ∈ {x | h j (φ x) = 0} ∩ convexHull ℝ (T : Set E))
    (ha : a ∈ connectedComponentIn ({x | h j (φ x) = 0} ∩ convexHull ℝ (T : Set E)) z)
    (hedge : ∃ p q, p ≠ q ∧ {p, q} ∈ K.faces ∧ a ∈ segment ℝ p q) :
    z ∈ returnPieces K (fun i => h i ∘ φ) j T ↔
      ∃ b, IsStageGap K (fun i => h i ∘ φ) j a b ∧ h j (φ b) = 0 := by
  classical
  refine ⟨?_, fun hb => ⟨hz, a, ha, hb⟩⟩
  rintro ⟨-, a₀, ha₀, b₀, hg₀, hb₀⟩
  have hf := hm.isTransverseTo j hj
  have hpair : ∀ {x : E}, (∃ p q, p ≠ q ∧ {p, q} ∈ K.faces ∧ x ∈ segment ℝ p q) →
      ∃ t ∈ K.faces, t.card = 2 ∧ x ∈ convexHull ℝ (t : Set E) :=
    fun ⟨p, q, hne, hpq, hx⟩ => ⟨{p, q}, hpq, Finset.card_pair hne, by simpa using hx⟩
  have hcomp := connectedComponentIn_eq ha₀
  obtain ⟨p₀, q₀, hne₀, hpq₀, ha₀', -⟩ := hg₀.1
  have hchain := hc.reflTransGen_arePartners hm hD hj hT h4
    (hpair ⟨p₀, q₀, hne₀, hpq₀, ha₀'⟩) (hpair hedge) (hcomp ▸ ha)
  clear hz ha ha₀ hcomp hedge
  induction hchain with
  | refl => exact ⟨b₀, hg₀, hb₀⟩
  | @tail c d _ hcd ih =>
    obtain ⟨b, hcb, hb⟩ := ih
    obtain ⟨s, hs, hs3, -, hpart⟩ := hcd
    obtain ⟨p', q', hne', hpq', hc', hb'⟩ := hcb.1
    obtain ⟨p'', hp'', q'', hq'', hne'', hc''⟩ := hpart.2.2.1
    have hpq'' : {p'', q''} ∈ K.faces :=
      K.down_closed hs (Finset.insert_subset hp'' (Finset.singleton_subset_iff.2 hq'')) (by simp)
    have hseg : segment ℝ p' q' = segment ℝ p'' q'' := by
      rw [← convexHull_pair, ← convexHull_pair, ← Finset.coe_pair, ← Finset.coe_pair,
        hf.pair_eq hpq' hne' hpq'' hne'' hc' hc'' hpart.eq_zero.1]
    obtain ⟨b', hbb', -⟩ := hc.existsUnique_partner hm hj hs hs3 hp'' hq'' hne''
      (⟨hb, hseg ▸ hb'⟩ : b ∈ {x | h j (φ x) = 0} ∩ segment ℝ p'' q'')
    exact ⟨b', hp.2 s hs hs3 c b hcb j j d b' (.inl rfl) (.inl rfl) hpart hbb',
      hbb'.eq_zero.2⟩

/-- No gap of a plain stage returns: one of its ends is on the next edge. -/
theorem IsStageGap.apply_succ_eq_zero (hg : IsStageGap K (fun i => h i ∘ φ) j a b)
    (hc : IsStageChain O h g n) (hKO : φ '' K.space ⊆ O) (hm : IsMeshed K φ h n)
    (hD : HasDiscPieces K (fun i => h i ∘ φ) n)
    (hj₀ : 1 ≤ j) (hj : j < n) (hp : IsPlainStage K (fun i => h i ∘ φ) j) :
    h (j + 1) (φ a) = 0 ∨ h (j + 1) (φ b) = 0 := by
  classical
  set H : ℕ → E → ℝ := fun i => h i ∘ φ
  show H (j + 1) a = 0 ∨ H (j + 1) b = 0
  by_contra! hnot
  have ha : H j a = 0 := hg.2.2.1.resolve_right hnot.1
  have hb : H j b = 0 := hg.2.2.2.1.resolve_right hnot.2
  have hjn : j ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨hj₀, hj.le⟩
  have hf : IsTransverseTo K (H j) := hm.isTransverseTo j hjn
  have hd : IsSmoothNear K (H j) := hm.isSmoothNear hc hj.le
  have hedge : ∀ {S : Finset E}, S ∈ K.faces → ∀ {p q}, p ∈ S → q ∈ S → {p, q} ∈ K.faces :=
    fun {S} hS {p q} hp' hq' =>
      K.down_closed hS (Finset.insert_subset hp' (Finset.singleton_subset_iff.2 hq')) (by simp)
  -- on an edge the returning pieces are the ends of the returning gaps
  have hmem : ∀ T ∈ K.faces, T.card = 4 → ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∀ x ∈ segment ℝ p q,
      x ∈ returnPieces K H j T ↔ H j x = 0 ∧ ∃ b, IsStageGap K H j x b ∧ H j b = 0 :=
    fun T hT h4 p hp' q hq' hpq x hx => by
      have hxT : x ∈ convexHull ℝ (T : Set E) := (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ hp') (subset_convexHull ℝ _ hq') hx
      have key : H j x = 0 → (x ∈ returnPieces K H j T ↔ ∃ b, IsStageGap K H j x b ∧ H j b = 0) :=
        fun h0 => mem_returnPieces_iff hc hm hD hjn hT h4 hp ⟨h0, hxT⟩
          (mem_connectedComponentIn ⟨h0, hxT⟩) ⟨p, q, hpq, hedge hT hp' hq', hx⟩
      exact ⟨fun hB => ⟨hB.1.1, (key hB.1.1).1 hB⟩, fun h' => (key h'.1).2 h'.2⟩
  -- the parity in each tetrahedron, zero at the vertices
  have hpar : ∀ T ∈ K.faces, T.card = 4 → IsClosed (returnPieces K H j T) ∧
      ∃ ε c : E → ZMod 2,
      (∀ C ⊆ convexHull ℝ (T : Set E) \ returnPieces K H j T, IsPreconnected C →
        ∀ x ∈ C, ∀ x' ∈ C, ε x = ε x') ∧
      (∀ y ∈ returnPieces K H j T, ∀ᶠ x in 𝓝 y,
        x ∈ convexHull ℝ (T : Set E) \ returnPieces K H j T →
          ε x = c y + if 0 < H j x then 1 else 0) ∧
      (∀ y ∈ returnPieces K H j T, ∀ᶠ x in 𝓝 y, x ∈ returnPieces K H j T → c x = c y) ∧
      ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∀ x ∈ segment ℝ p q, x ∉ returnPieces K H j T →
        ε x = if InReturnGap K H j x then 1 else 0 := fun T hT h4 => by
    obtain ⟨hBc, ε, c, h₁, h₂, h₃⟩ := exists_parity hf hd hT
      (B := returnPieces K H j T) (fun y hy => hy.1) fun y hy x hx => by
        obtain ⟨hy', a', ha', hb'⟩ := hy
        exact ⟨connectedComponentIn_subset _ _ hx, a', connectedComponentIn_eq hx ▸ ha', hb'⟩
    obtain ⟨v, hv⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    have hgen : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∀ x ∈ segment ℝ p q, x ∉ returnPieces K H j T →
        (ε x + if InReturnGap K H j x then 1 else 0) = ε p := fun p hp' q hq' hpq x hx hxB =>
      parity_add_inReturnGap_eq hf hd hp.1 hp' hq' (hedge hT hp' hq') hpq
        (hmem T hT h4 p hp' q hq' hpq) h₁ h₂ hBc hx hxB
    have hvv : ∀ p ∈ T, ε p = ε v := fun p hp' => by
      rcases eq_or_ne p v with rfl | hpv
      · rfl
      have hpB : p ∉ returnPieces K H j T := fun hB =>
        hf.apply_vertex_ne_zero (left_mem_faces (hedge hT hp' hv)) hB.1.1
      have hgap : ¬ InReturnGap K H j p := fun ⟨_, _, hg', _, _, hp''⟩ =>
        hp.1 p (left_mem_faces (hedge hT hp' hv))
          ⟨(hg'.2.2.2.2 p hp'').1.le, (hg'.2.2.2.2 p hp'').2.le⟩
      have := hgen v hv p hp' hpv.symm p (right_mem_segment ℝ v p) hpB
      rwa [if_neg hgap, add_zero] at this
    refine ⟨hBc, fun x => ε x + ε v, fun y => c y + ε v,
      fun C hC hCp x hx x' hx' => by simp only; rw [h₁ C hC hCp x hx x' hx'],
      fun y hy => (h₂ y hy).mono fun x hx hxD => by simp only; rw [hx hxD]; abel,
      fun y hy => (h₃ y hy).mono fun x hx hxB => by simp only; rw [hx hxB],
      fun p hp' q hq' hpq x hx hxB => ?_⟩
    show ε x + ε v = _
    rw [← hvv p hp', ← hgen p hp' q hq' hpq x hx hxB, ← add_assoc, CharTwo.add_self_eq_zero,
      zero_add]
  choose! hBc ε c h₁ h₂ h₃ h₄ using hpar
  -- two tetrahedra agree where they meet
  have hagree : ∀ T ∈ K.faces, T.card = 4 → ∀ T' ∈ K.faces, T'.card = 4 →
      ∀ x ∈ convexHull ℝ (T : Set E) ∩ convexHull ℝ (T' : Set E), H j x ≠ 0 →
        ε T x = ε T' x := fun T hT h4 T' hT' h4' x hx hx0 => by
    have hxB : ∀ S, x ∉ returnPieces K H j S := fun S hB => hx0 hB.1.1
    rcases eq_or_ne T T' with rfl | hne
    · rfl
    set s := T ∩ T' with hs
    have hxs : x ∈ convexHull ℝ (s : Set E) := by
      rw [hs, Finset.coe_inter]
      exact K.inter_subset_convexHull hT hT' hx
    have hsT : s ⊆ T := Finset.inter_subset_left
    have hsT' : s ⊆ T' := Finset.inter_subset_right
    have hs0 : s.Nonempty := by
      rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
      exact ⟨x, hxs⟩
    have hsK : s ∈ K.faces := K.down_closed hT hsT hs0
    have hs3 : s.card ≤ 3 := by
      by_contra! hlt
      exact hne ((Finset.eq_of_subset_of_card_le hsT (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le hsT' (by omega)))
    have hedgecase : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → x ∈ segment ℝ p q → ε T x = ε T' x :=
      fun p hp' q hq' hpq hxpq => by
        rw [h₄ T hT h4 p (hsT hp') q (hsT hq') hpq x hxpq (hxB T),
          h₄ T' hT' h4' p (hsT' hp') q (hsT' hq') hpq x hxpq (hxB T')]
    rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by have := hs0.card_pos; omega) with
      h1 | h2 | h3
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1
      rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxs
      subst hxs
      have hxT : x ∈ T := hsT (hv ▸ Finset.mem_singleton_self x)
      have hxT' : x ∈ T' := hsT' (hv ▸ Finset.mem_singleton_self x)
      obtain ⟨q, hq, hqx⟩ := Finset.exists_mem_ne (show 1 < T.card by omega) x
      obtain ⟨q', hq', hqx'⟩ := Finset.exists_mem_ne (show 1 < T'.card by omega) x
      rw [h₄ T hT h4 x hxT q hq hqx.symm x (left_mem_segment ℝ x q) (hxB T),
        h₄ T' hT' h4' x hxT' q' hq' hqx'.symm x (left_mem_segment ℝ x q') (hxB T')]
    · obtain ⟨p, q, hpq, hpqs⟩ := Finset.card_eq_two.1 h2
      rw [hpqs, Finset.coe_pair, convexHull_pair] at hxs
      exact hedgecase p (hpqs ▸ Finset.mem_insert_self p _) q
        (hpqs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)) hpq hxs
    · -- on a common triangle the difference is constant
      set F := convexHull ℝ (s : Set E)
      have hsD : F ⊆ convexHull ℝ (T : Set E) := convexHull_mono (Finset.coe_subset.2 hsT)
      have hsD' : F ⊆ convexHull ℝ (T' : Set E) := convexHull_mono (Finset.coe_subset.2 hsT')
      have hsame : ∀ y ∈ F, (y ∈ returnPieces K H j T ↔ y ∈ returnPieces K H j T') := by
        intro y hy
        by_cases h0 : H j y = 0
        · obtain ⟨a', ha', p, hp', q, hq', hpq, haseg⟩ :=
            hc.exists_mem_edge hKO hm hD hjn hsK h3 (x := y) ⟨h0, hy⟩
          have hed : ∃ p q, p ≠ q ∧ {p, q} ∈ K.faces ∧ a' ∈ segment ℝ p q :=
            ⟨p, q, hpq, hedge hsK hp' hq', haseg⟩
          rw [mem_returnPieces_iff hc hm hD hjn hT h4 hp ⟨h0, hsD hy⟩
              (connectedComponentIn_mono y (inter_subset_inter_right _ hsD) ha') hed,
            mem_returnPieces_iff hc hm hD hjn hT' h4' hp ⟨h0, hsD' hy⟩
              (connectedComponentIn_mono y (inter_subset_inter_right _ hsD') ha') hed]
        · exact ⟨fun hB => absurd hB.1.1 h0, fun hB => absurd hB.1.1 h0⟩
      let G : F → ZMod 2 := fun y => if (y : E) ∈ returnPieces K H j T then c T y + c T' y
        else ε T y + ε T' y
      have hG : IsLocallyConstant G := by
        refine (IsLocallyConstant.iff_eventually_eq G).2 fun ⟨y, hy⟩ => ?_
        rw [nhds_subtype, eventually_comap]
        by_cases hyB : y ∈ returnPieces K H j T
        · have hyB' := (hsame y hy).1 hyB
          filter_upwards [h₂ T hT h4 y hyB, h₂ T' hT' h4' y hyB', h₃ T hT h4 y hyB,
            h₃ T' hT' h4' y hyB'] with w e₁ e₂ e₃ e₄
          rintro ⟨w', hw'⟩ rfl
          simp only [G, if_pos hyB]
          by_cases hwB : w' ∈ returnPieces K H j T
          · rw [if_pos hwB, e₃ hwB, e₄ ((hsame w' hw').1 hwB)]
          · rw [if_neg hwB, e₁ ⟨hsD hw', hwB⟩,
              e₂ ⟨hsD' hw', fun hw => hwB ((hsame w' hw').2 hw)⟩, add_add_add_comm,
              CharTwo.add_self_eq_zero, add_zero]
        · have hyB' : y ∉ returnPieces K H j T' := fun hB => hyB ((hsame y hy).2 hB)
          obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
            (inter_mem ((hBc T hT h4).isOpen_compl.mem_nhds hyB)
              ((hBc T' hT' h4').isOpen_compl.mem_nhds hyB'))
          filter_upwards [Metric.ball_mem_nhds y hr] with w hw
          rintro ⟨w', hw'⟩ rfl
          simp only [G, if_neg hyB, if_neg (show w' ∉ returnPieces K H j T from (hball hw).1)]
          rw [h₁ T hT h4 (ball y r ∩ F) (fun v hv => ⟨hsD hv.2, (hball hv.1).1⟩)
              ((convex_ball y r).inter (convex_convexHull ℝ _)).isPreconnected w' ⟨hw, hw'⟩ y
              ⟨mem_ball_self hr, hy⟩,
            h₁ T' hT' h4' (ball y r ∩ F) (fun v hv => ⟨hsD' hv.2, (hball hv.1).2⟩)
              ((convex_ball y r).inter (convex_convexHull ℝ _)).isPreconnected w' ⟨hw, hw'⟩ y
              ⟨mem_ball_self hr, hy⟩]
      obtain ⟨v, hv⟩ := hs0
      obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (show 1 < s.card by omega) v
      have : PreconnectedSpace F :=
        isPreconnected_iff_preconnectedSpace.1 (convex_convexHull ℝ _).isPreconnected
      have hvB : ∀ S, v ∉ returnPieces K H j S := fun S hB =>
        hf.apply_vertex_ne_zero (left_mem_faces (hedge hsK hv hw)) hB.1.1
      have heq := hG.apply_eq_of_preconnectedSpace ⟨x, hxs⟩ ⟨v, subset_convexHull ℝ _ hv⟩
      simp only [G, if_neg (hxB T), if_neg (hvB T)] at heq
      rw [h₄ T hT h4 v (hsT hv) w (hsT hw) hwv.symm v (left_mem_segment ℝ v w) (hvB T),
        h₄ T' hT' h4' v (hsT' hv) w (hsT' hw) hwv.symm v (left_mem_segment ℝ v w) (hvB T'),
        CharTwo.add_self_eq_zero] at heq
      exact (CharTwo.add_eq_zero.1 heq)
  -- the colour of the open stage, read through the inverse of the map
  set π := Function.invFunOn φ K.space
  have hπ : ∀ x ∈ K.space, π (φ x) = x := hm.isMesh.injOn.leftInvOn_invFunOn
  have hint : ∀ x : N, 0 ≤ h j x →
      ∃ T ∈ K.faces, T.card = 4 ∧ π x ∈ convexHull ℝ (T : Set E) := fun x hx => by
    obtain ⟨T, hT, h4, y, hy, rfl⟩ :=
      hm.isMesh.isSmoothComplex.exists_mem_tetrahedron (hm.subset_interior hc hj.le hx)
    exact ⟨T, hT, h4, by rwa [hπ y (K.convexHull_subset_space hT hy)]⟩
  have hHπ : ∀ x : N, 0 ≤ h j x → H j (π x) = h j x := fun x hx =>
    congrArg (h j) (Function.invFunOn_eq
      (show x ∈ φ '' K.space from interior_subset (hm.subset_interior hc hj.le hx)))
  choose! τ hτ using hint
  let col : {x : N | 0 < h j x} → ZMod 2 := fun x => ε (τ x) (π x)
  have hcol : IsLocallyConstant col := by
    refine (IsLocallyConstant.iff_eventually_eq col).2 fun ⟨x, hx⟩ => ?_
    rw [nhds_subtype, eventually_comap]
    obtain ⟨hT₀, h4₀, hxT₀⟩ := hτ x (show 0 < h j x from hx).le
    have hpos : 0 < H j (π x) := by
      rwa [hHπ x (show 0 < h j x from hx).le]
    set far := {T ∈ K.faces | π x ∉ convexHull ℝ (T : Set E)}
    have hfar : IsClosed (⋃ T ∈ far, convexHull ℝ (T : Set E)) :=
      (hm.finite.sep _).isClosed_biUnion fun T _ =>
        (T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hxfar : π x ∉ ⋃ T ∈ far, convexHull ℝ (T : Set E) := by
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      exact fun T hT => hT.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hfar.isOpen_compl.mem_nhds hxfar)
      ((hd.continuousAt (K.convexHull_subset_space hT₀ hxT₀)).eventually_const_lt hpos))
    have hπc : ContinuousAt π x :=
      (continuousOn_invFunOn hm.isMesh.isSmoothComplex.isCompact_space
        hm.isMesh.isSmoothComplex.continuousOn hm.isMesh.injOn).continuousAt
        (mem_interior_iff_mem_nhds.1 (hm.subset_interior hc hj.le (show 0 < h j x from hx).le))
    filter_upwards [hπc.eventually (Metric.ball_mem_nhds (π x) hr)] with w hw
    rintro ⟨w', hw'⟩ rfl
    obtain ⟨hT, h4, hwT⟩ := hτ w' (show 0 < h j w' from hw').le
    have hxT : π x ∈ convexHull ℝ (τ w' : Set E) :=
      not_not.1 fun hxn => (hball hw).1 (mem_biUnion ⟨hT, hxn⟩ hwT)
    show ε (τ w') (π w') = ε (τ x) (π x)
    rw [h₁ _ hT h4 (ball (π x) r ∩ convexHull ℝ (τ w' : Set E))
      (fun v hv => ⟨hv.2, fun hB =>
        (show 0 < H j v from (hball hv.1).2).ne' hB.1.1⟩)
      ((convex_ball _ r).inter (convex_convexHull ℝ _)).isPreconnected _ ⟨hw, hwT⟩ _
      ⟨mem_ball_self hr, hxT⟩]
    exact hagree _ hT h4 _ hT₀ h4₀ _ ⟨hxT, hxT₀⟩
      (hHπ x (show 0 < h j x from hx).le ▸ (show 0 < h j x from hx).ne')
  have hconn : IsPreconnected {x : N | 0 < h j x} := by
    obtain ⟨δ, hδ, hshr⟩ := (hc.isCompactSide j hj.le).exists_shrink
    have hA : ∀ v, 0 < v → v ≤ δ → IsConnected {x : N | v ≤ h j x} := fun v hv hvδ => by
      obtain ⟨e, -, -, he, -⟩ := hshr v hv.le hvδ
      have himg : e '' {x | 0 ≤ h j x} = {x | v ≤ h j x} := by
        ext x
        refine ⟨?_, fun hx => ⟨e.symm x, (he _).1 (by rw [e.apply_symm_apply]; exact hx),
          e.apply_symm_apply x⟩⟩
        rintro ⟨y, hy, rfl⟩
        exact (he y).2 hy
      exact himg ▸ (hc.isConnected j hj.le).image e e.continuous.continuousOn
    obtain ⟨x₀, hx₀⟩ := (hA δ hδ le_rfl).nonempty
    rw [show {x : N | 0 < h j x} = ⋃ v : Ioc 0 δ, {x | (v : ℝ) ≤ h j x} from
      subset_antisymm (fun x hx => mem_iUnion.2 ⟨⟨min δ (h j x), lt_min hδ hx, min_le_left _ _⟩,
        min_le_right δ (h j x)⟩) (iUnion_subset fun v x hx => v.2.1.trans_le hx)]
    exact isPreconnected_iUnion ⟨x₀, mem_iInter.2 fun v => (v.2.2.trans hx₀ : (v : ℝ) ≤ h j x₀)⟩
      fun v => (hA v v.2.1 v.2.2).isPreconnected
  have : PreconnectedSpace {x : N | 0 < h j x} := isPreconnected_iff_preconnectedSpace.1 hconn
  have hedgecol : ∀ p q, p ≠ q → {p, q} ∈ K.faces → ∀ x ∈ segment ℝ p q, ∀ hx : 0 < H j x,
      H (j + 1) x ≤ 0 → col ⟨φ x, hx⟩ = if InReturnGap K H j x then 1 else 0 := by
    intro p q hpq hpqK x hxpq hx hx'
    have hxK : x ∈ K.space := K.convexHull_subset_space hpqK
      (by rwa [Finset.coe_pair, convexHull_pair])
    obtain ⟨hT, h4, hxT⟩ := hτ (φ x) (show 0 < h j (φ x) from hx).le
    rw [hπ x hxK] at hxT
    obtain ⟨hpT, hqT⟩ := subset_face_of_mem_segment hpqK hT hxpq hxT
      fun hv => hp.1 x hv ⟨hx.le, hx'⟩
    show ε _ (π (φ x)) = _
    rw [hπ x hxK]
    exact h₄ _ hT h4 p hpT q hqT hpq x hxpq fun hB => hx.ne' hB.1.1
  -- one in the gap
  obtain ⟨⟨p, q, hpq, hpqK, hap, hbp⟩, hab, -, -, hin⟩ := hg
  obtain ⟨m, hmab⟩ : (openSegment ℝ a b).Nonempty := by
    rw [openSegment_eq_image_lineMap]
    exact (nonempty_Ioo.2 zero_lt_one).image _
  have hone := hedgecol p q hpq hpqK m
    ((convex_segment p q).segment_subset hap hbp (openSegment_subset_segment ℝ a b hmab))
    (hin m hmab).1 (hin m hmab).2.le
  rw [if_pos ⟨a, b, ⟨⟨p, q, hpq, hpqK, hap, hbp⟩, hab, .inl ha, .inl hb, hin⟩, ha, hb, hmab⟩]
    at hone
  -- zero at an edge point of the next edge
  obtain ⟨y, hy⟩ : ∃ y, h (j + 1) y = 0 := by
    by_contra! hne'
    have heq : {x | 0 ≤ h (j + 1) x} = {x | 0 < h (j + 1) x} :=
      ext fun x => ⟨fun hx => lt_of_le_of_ne hx (hne' x).symm,
        fun hx => le_of_lt (show 0 < h (j + 1) x from hx)⟩
    have hside := hc.isCompactSide (j + 1) hj
    have hclopen : IsClopen {x | 0 ≤ h (j + 1) x} :=
      ⟨hside.isCompact.isClosed,
        heq ▸ isOpen_lt continuous_const hside.contMDiff.continuous⟩
    obtain ⟨w, hw⟩ := (hc.isConnected _ hj).nonempty
    exact (show H (j + 1) m < 0 from (hin m hmab).2).not_ge
      (hconn.subset_isClopen hclopen ⟨w, hc.nested j hj hw, hw⟩
        (show φ m ∈ {x : N | 0 < h j x} from (hin m hmab).1))
  have hy' : 0 < h j y := hc.nested j hj hy.ge
  obtain ⟨hT, h4, hyT⟩ := hτ y hy'.le
  have hyH : H (j + 1) (π y) = 0 :=
    (congrArg (h (j + 1)) (Function.invFunOn_eq
      (show y ∈ φ '' K.space from interior_subset (hm.subset_interior hc hj.le hy'.le)))).trans hy
  obtain ⟨e, hecomp, p', hp', q', hq', hpq', heseg⟩ := hc.exists_mem_edge_tetrahedron hKO hm hD
    (Finset.mem_Icc.2 ⟨le_add_self, hj⟩ : j + 1 ∈ Finset.Icc 1 n) hT h4 (x := π y) ⟨hyH, hyT⟩
  have he : H (j + 1) e = 0 := (connectedComponentIn_subset _ _ hecomp).1
  have hzero := hedgecol p' q' hpq' (hedge hT hp' hq') e heseg
    (hc.nested j hj (show 0 ≤ h (j + 1) (φ e) from he.ge)) he.le
  rw [if_neg fun ⟨_, _, hg', _, _, he'⟩ => (hg'.2.2.2.2 e he').2.ne he] at hzero
  exact zero_ne_one (hzero.symm.trans ((hcol.apply_eq_of_preconnectedSpace _ _).trans hone))

end Canon.Chartwise

end
