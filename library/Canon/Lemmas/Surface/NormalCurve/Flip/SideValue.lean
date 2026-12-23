/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.CrossingWords
import Canon.Lemmas.Surface.NormalCurvePieces.Lift

/-!
# Path transports that read the crossings of some edges

Let `C` be a set of edges of an ideal triangulation. There is a path transport with values in the
free group on the edges that is trivial on the paths that avoid the edges in `C` and gives the
letter `e` or its inverse for a crossing of the edge `e` in `C`. It is described by its values on
short paths that start on a side of a face and end in this face. In this form the same transport can
be compared with two triangulations that have the edges in `C` in common.

## Main definitions

* `Surface.IdealTriangulation.sideValue`: the value on the segment from the midpoint of a side to
  the centre of the face.
* `Surface.IdealTriangulation.ReadsCrossings`: the transports that read the crossings of the edges
  in `C`.

## Main statements

* `Surface.IdealTriangulation.exists_readsCrossings`: there is such a transport.
* `Surface.IdealTriangulation.ReadsCrossings.of_edgeSet_eq`: it reads the crossings for every other
  triangulation that has the edges in `C`.
-/

open Set unitInterval

noncomputable section

namespace Surface

/-- Some of the walls of a wall system form a wall system. -/
theorem IsWallSystem.restrict {X J : Type*} [TopologicalSpace X] {K V : J → Set X} {s : J → X → ℝ}
    (hW : IsWallSystem K V s) (C : Set J) :
    IsWallSystem (fun j => ⋃ _ : j ∈ C, K j) (fun j => ⋃ _ : j ∈ C, V j) s where
  isClosed_iUnion := by
    have h : ⋃ j ∈ C, K j = (⋃ j, K j) ∩ (⋃ j ∈ Cᶜ, V j)ᶜ := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_compl_iff, not_exists, exists_prop]
      constructor
      · rintro ⟨j, hj, hx⟩
        refine ⟨⟨j, hx⟩, fun i hi => ?_⟩
        exact (hW.pairwise_disjoint fun h : j = i => hi.1 (h ▸ hj)).le_bot ⟨hW.subset j hx, hi.2⟩
      · rintro ⟨⟨j, hx⟩, h⟩
        exact ⟨j, not_not.1 fun hj => h j ⟨hj, hW.subset j hx⟩, hx⟩
    rw [h]
    exact hW.isClosed_iUnion.inter (isOpen_biUnion fun j _ => hW.isOpen j).isClosed_compl
  isOpen j := isOpen_iUnion fun _ => hW.isOpen j
  pairwise_disjoint i j hij := disjoint_iUnion_left.2 fun _ => disjoint_iUnion_right.2 fun _ =>
    hW.pairwise_disjoint hij
  subset j := iUnion_mono fun _ => hW.subset j
  continuousOn j := (hW.continuousOn j).mono (iUnion_subset fun _ => Subset.rfl)
  eq_zero_iff j x hx := by
    obtain ⟨hj, hx⟩ := mem_iUnion.1 hx
    rw [hW.eq_zero_iff j x hx]
    simp [hj]

/-- The centre of the ideal triangle. -/
def triangleCentroid : idealTriangle :=
  ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

section FaceTransport

variable {G : Type*} [Group G] (lam : IdealTriangulation S F E) (τ : PathTransport S G)

/-- The value of a path transport on the segment from `x` to `z` in the face `f`. -/
def faceTransport (f : F) (x z : idealTriangle) : G :=
  τ.toFun ((trianglePath x z).map (lam.continuous_faceMap f))

/-- The value on any path in the face `f` is that of the segment with the same ends. -/
theorem toFun_map_faceMap (f : F) {x z : idealTriangle} (P : Path x z) :
    τ.toFun (P.map (lam.continuous_faceMap f)) = lam.faceTransport τ f x z :=
  τ.map_homotopic ((homotopic_idealTriangle P _).map (lam.faceC f))

theorem faceTransport_mul (f : F) (x y z : idealTriangle) :
    lam.faceTransport τ f x y * lam.faceTransport τ f y z = lam.faceTransport τ f x z := by
  rw [← lam.toFun_map_faceMap τ f ((trianglePath x y).trans (trianglePath y z)), Path.map_trans,
    τ.map_trans]
  rfl

/-- The value of a path transport on the segment from the midpoint of the side `k` of the face `f`
to the centre of the face. -/
def sideValue (f : F) (k : Fin 3) : G :=
  lam.faceTransport τ f (triangleMid k) triangleCentroid

end FaceTransport

variable {lam : IdealTriangulation S F E} {C : Set E} {τ : PathTransport S (FreeGroup E)}

variable (lam C τ) in
/-- The path transport `τ` *reads the crossings* of the edges in `C`. It is trivial on the paths
that avoid these edges and on the paths inside one of them. The two sides of an edge `e` in `C` have
the values `1` and `e`. -/
structure ReadsCrossings : Prop where
  off : τ.IsPotentialOn (⋃ e ∈ C, lam.edgeSet e)ᶜ fun _ => 1
  on : ∀ e ∈ C, τ.IsPotentialOn (lam.edgeSet e) fun _ => 1
  value : ∀ f k, lam.side f k ∈ C →
    lam.sideValue τ f k = 1 ∨ lam.sideValue τ f k = .of (lam.side f k)
  ne : ∀ p q, lam.IsMate p q → lam.side p.1 p.2 ∈ C →
    lam.sideValue τ p.1 p.2 ≠ lam.sideValue τ q.1 q.2

/-- A point on the segment from a point of the triangle to the centre is an inner point of the
triangle, unless it is the first point. -/
theorem trianglePath_centroid_pos (x : idealTriangle) {s : I} (hs : s ≠ 0) (i : Fin 3) :
    0 < (trianglePath x triangleCentroid s : Fin 3 → ℝ) i := by
  have h0 : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
  have h1 := mul_nonneg (sub_nonneg.2 s.2.2) (idealTriangle_nonneg x.2 i)
  show 0 < (1 - (s : ℝ)) * (x : Fin 3 → ℝ) i + s * (1 / 3)
  linarith

/-- The transport from a point that lies on no edge in `C` to the centre is trivial. -/
theorem faceTransport_eq_one (h : τ.IsPotentialOn (⋃ e ∈ C, lam.edgeSet e)ᶜ fun _ => 1) {f : F}
    {x : idealTriangle} (hx : ∀ e ∈ C, lam.faceMap f x ∉ lam.edgeSet e) :
    lam.faceTransport τ f x triangleCentroid = 1 := by
  rw [faceTransport, h _ fun s => ?_, inv_one, one_mul]
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  intro e he
  by_cases hs : s = 0
  · subst hs
    simpa using hx e he
  · exact lam.faceMap_notMem_edgeSet_of_pos (trianglePath_centroid_pos x hs) e

/-- The transport from any point of a side to the centre is the value of the side. -/
theorem faceTransport_eq_sideValue (h : ∀ e ∈ C, τ.IsPotentialOn (lam.edgeSet e) fun _ => 1)
    {f : F} {k : Fin 3} (hk : lam.side f k ∈ C) {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    lam.faceTransport τ f x triangleCentroid = lam.sideValue τ f k := by
  rw [sideValue, ← lam.faceTransport_mul τ f x (triangleMid k) triangleCentroid]
  refine mul_eq_right.2 ?_
  rw [faceTransport, h _ hk _ fun s => ?_, inv_one, one_mul]
  refine lam.faceMap_mem_edgeSet ?_
  show (1 - (s : ℝ)) * (x : Fin 3 → ℝ) (k + 2) + s * sideAt k (1 / 2) (k + 2) = 0
  rw [hx, sideAt_add_two]
  ring

variable (lam C) in
/-- For every set of edges there is a path transport that reads the crossings of these edges. -/
theorem exists_readsCrossings : ∃ τ, ReadsCrossings lam C τ := by
  classical
  obtain ⟨lab, hlab, -⟩ := lam.exists_isSideLabel_crossingWord
  let pos (f : F) (k : Fin 3) : Bool := (lab (f, k)).2
  have hW := (lam.exists_isWallSystem_edgeSet pos).restrict C
  obtain ⟨τ, hτK, hτV⟩ := hW.exists_transport
  have hon : ∀ e ∈ C, τ.IsPotentialOn (lam.edgeSet e) fun _ => 1 := by
    intro e he x z P hP
    have h1 (s : I) : P s ∈ ⋃ _ : e ∈ C, lam.edgeSet e := mem_iUnion.2 ⟨he, hP s⟩
    have h2 (s : I) : wallSide (fun j => ⋃ _ : j ∈ C, lam.collar j) (lam.collarSide pos) (P s) =
        1 := by
      rw [hW.wallSide_of_mem (hW.subset e (h1 s)),
        (hW.eq_zero_iff e _ (hW.subset e (h1 s))).2 (h1 s), if_neg (lt_irrefl _)]
    rw [hτV P fun s => mem_iUnion.2 ⟨e, hW.subset e (h1 s)⟩]
    simpa using congrArg₂ (fun a b => a⁻¹ * b) (h2 0) (h2 1)
  have hval (f : F) (k : Fin 3) (hk : lam.side f k ∈ C) :
      lam.sideValue τ f k = if pos f k then .of (lam.side f k) else 1 := by
    let M := trianglePath (triangleMid k) triangleCentroid ⟨1 / 2, by norm_num, by norm_num⟩
    have hM (i : Fin 3) : (M : Fin 3 → ℝ) i = sideAt k (1 / 2) i / 2 + 1 / 6 := by
      show (1 - (1 / 2 : ℝ)) * sideAt k (1 / 2) i + 1 / 2 * (1 / 3) = _
      ring
    have hin (s : I) : (trianglePath (triangleMid k) M s : Fin 3 → ℝ) ∈ sideCone k := by
      have h1 (i : Fin 3) : (trianglePath (triangleMid k) M s : Fin 3 → ℝ) i =
          (1 - (s : ℝ) / 2) * sideAt k (1 / 2) i + s / 6 := by
        show (1 - (s : ℝ)) * sideAt k (1 / 2) i + s * (M : Fin 3 → ℝ) i = _
        rw [hM]
        ring
      refine ⟨?_, ?_⟩ <;> rw [h1, h1, sideAt_add_two]
      · rw [sideAt_self]
        linarith [s.2.2]
      · rw [sideAt_add_one]
        linarith [s.2.2]
    have hcone (x : idealTriangle) (hx : (x : Fin 3 → ℝ) ∈ sideCone k) :
        lam.faceMap f x ∈ ⋃ _ : lam.side f k ∈ C, lam.collar (lam.side f k) :=
      mem_iUnion.2 ⟨hk, f, k, x, rfl, hx, rfl⟩
    have h0 : ((triangleMid k : idealTriangle) : Fin 3 → ℝ) ∈ sideCone k := by simpa using hin 0
    have h1 : (M : Fin 3 → ℝ) ∈ sideCone k := by simpa using hin 1
    rw [sideValue, ← lam.faceTransport_mul τ f _ M,
      lam.faceTransport_eq_one hτK fun e _ => lam.faceMap_notMem_edgeSet_of_pos
        (trianglePath_centroid_pos _ (by simp [← Subtype.coe_inj])) e, mul_one, faceTransport,
      hτV _ fun s => mem_iUnion.2 ⟨_, hcone _ (hin s)⟩, hW.wallSide_of_mem (hcone _ h0),
      hW.wallSide_of_mem (hcone _ h1), collarSide_faceMap lam pos h0, collarSide_faceMap lam pos h1,
      hM]
    simp only [triangleMid, sideAt_add_two]
    cases pos f k <;> simp
  refine ⟨τ, hτK, hon, fun f k hk => ?_, fun p q hpq hp => ?_⟩
  · rw [hval f k hk]
    split_ifs
    · exact .inr rfl
    · exact .inl rfl
  · have h1 : pos q.1 q.2 = !pos p.1 p.2 := congrArg Prod.snd (hlab.opp hpq)
    rw [hval _ _ hp, hval _ _ (hpq.2 ▸ hp), h1, hpq.2]
    cases pos p.1 p.2
    · simp
    · simp [FreeGroup.of_ne_one]

/-- The value of a path transport along a piece of a curve in the face `f`. -/
theorem alongCurve_eq_faceTransport {G : Type*} [Group G] (τ : PathTransport S G) {γ : ℝ → S}
    (hγ : Continuous γ) {f : F} {u v : ℝ} (huv : u ≤ v) {y : ℝ → Fin 3 → ℝ}
    (hy : ContinuousOn y (Icc u v))
    (hl : ∀ s ∈ Icc u v, ∃ h : y s ∈ idealTriangle, lam.faceMap f ⟨y s, h⟩ = γ s) :
    τ.alongCurve hγ u v = lam.faceTransport τ f ⟨y u, (hl u ⟨le_rfl, huv⟩).1⟩
      ⟨y v, (hl v ⟨huv, le_rfl⟩).1⟩ := by
  have hs (s : I) : Path.segment u v s ∈ Icc u v := by
    rw [← segment_eq_Icc huv, ← Path.range_segment]
    exact ⟨s, rfl⟩
  let P : Path (⟨y u, (hl u ⟨le_rfl, huv⟩).1⟩ : idealTriangle) ⟨y v, (hl v ⟨huv, le_rfl⟩).1⟩ :=
    { toFun := fun s => ⟨y (Path.segment u v s), (hl _ (hs s)).1⟩
      continuous_toFun := Continuous.subtype_mk
        (hy.comp_continuous (Path.segment u v).continuous hs) _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  rw [← lam.toFun_map_faceMap τ f P]
  exact τ.toFun_congr _ _ fun s => (hl _ (hs s)).2.symm

/-- The value of a path transport along a piece of a curve that starts on a side of the face `f`,
runs in this face and ends off the edges in `C`. -/
theorem alongCurve_eq_sideValue (hoff : τ.IsPotentialOn (⋃ e ∈ C, lam.edgeSet e)ᶜ fun _ => 1)
    (hon : ∀ e ∈ C, τ.IsPotentialOn (lam.edgeSet e) fun _ => 1) {γ : ℝ → S} (hγ : Continuous γ)
    {f : F} {k : Fin 3} (hk : lam.side f k ∈ C) {u v : ℝ} (huv : u ≤ v) {y : ℝ → Fin 3 → ℝ}
    (hy : ContinuousOn y (Icc u v))
    (hl : ∀ s ∈ Icc u v, ∃ h : y s ∈ idealTriangle, lam.faceMap f ⟨y s, h⟩ = γ s)
    (hu : y u (k + 2) = 0) (hv : ∀ e ∈ C, γ v ∉ lam.edgeSet e) :
    τ.alongCurve hγ u v = lam.sideValue τ f k := by
  rw [alongCurve_eq_faceTransport τ hγ huv hy hl, ← faceTransport_eq_sideValue hon hk
      (x := ⟨y u, (hl u ⟨le_rfl, huv⟩).1⟩) hu, ← lam.faceTransport_mul τ f _
      ⟨y v, (hl v ⟨huv, le_rfl⟩).1⟩ triangleCentroid, faceTransport_eq_one hoff fun e he => ?_,
    mul_one]
  rw [(hl v ⟨huv, le_rfl⟩).2]
  exact hv e he

/-- A transport that reads the crossings of the edges in `C` for one ideal triangulation reads them
for every other ideal triangulation with the same edges in `C`. -/
theorem ReadsCrossings.of_edgeSet_eq (h : ReadsCrossings lam C τ)
    (hm : ∀ p : F × Fin 3, lam.side p.1 p.2 ∈ C → ∃ q, lam.IsMate p q)
    {lam' : IdealTriangulation S F E} (he : ∀ e ∈ C, lam'.edgeSet e = lam.edgeSet e) :
    ReadsCrossings lam' C τ := by
  have hoff : τ.IsPotentialOn (⋃ e ∈ C, lam'.edgeSet e)ᶜ fun _ => 1 := by
    rw [iUnion₂_congr he]
    exact h.off
  have hon : ∀ e ∈ C, τ.IsPotentialOn (lam'.edgeSet e) fun _ => 1 := fun e hC => by
    rw [he e hC]
    exact h.on e hC
  -- every side has a counterpart with the same value
  have key (p : F × Fin 3) (hp : lam.side p.1 p.2 ∈ C) : ∃ p' : F × Fin 3,
      lam'.side p'.1 p'.2 = lam.side p.1 p.2 ∧
        lam'.sideValue τ p'.1 p'.2 = lam.sideValue τ p.1 p.2 := by
    let P := trianglePath (triangleMid p.2) triangleCentroid
    let γ : ℝ → S := (P.map (lam.continuous_faceMap p.1)).extend
    have hγ : Continuous γ := Path.continuous_extend _
    have hγP (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : γ s = lam.faceMap p.1 (P ⟨s, hs⟩) :=
      Path.extend_apply _ hs
    have hW := lam'.exists_isWallSystem_edgeSet fun _ _ => true
    have hP0 : ((triangleMid p.2 : idealTriangle) : Fin 3 → ℝ) (p.2 + 2) = 0 := sideAt_add_two _ _
    have h0 : γ 0 ∈ lam'.edgeSet (lam.side p.1 p.2) := by
      rw [he _ hp, show γ 0 = _ from Path.extend_zero _]
      exact lam.faceMap_mem_edgeSet hP0
    -- at first the path to the centre meets no other edge
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 <| mem_nhdsWithin_of_mem_nhds <|
      Filter.inter_mem (((hW.isOpen _).preimage hγ).mem_nhds (hW.subset _ h0))
        (Iio_mem_nhds one_pos)
    have hδ : 0 < δ := hδ
    have hδ1 : δ < 1 := (hsub ⟨hδ.le, le_rfl⟩).2
    have hlam (s : ℝ) (hs : s ∈ Ioc 0 δ) (e : E) : γ s ∉ lam.edgeSet e := by
      rw [hγP s ⟨hs.1.le, hs.2.trans hδ1.le⟩]
      exact lam.faceMap_notMem_edgeSet_of_pos
        (trianglePath_centroid_pos _ fun h => hs.1.ne' (congrArg Subtype.val h)) e
    have hlam' (s : ℝ) (hs : s ∈ Ioo 0 δ) (e : E) : γ s ∉ lam'.edgeSet e := by
      intro h1
      by_cases h2 : e = lam.side p.1 p.2
      · exact hlam s ⟨hs.1, hs.2.le⟩ e (he e (h2 ▸ hp) ▸ h1)
      · exact (hW.pairwise_disjoint h2).le_bot ⟨hW.subset _ h1, (hsub ⟨hs.1.le, hs.2.le⟩).1⟩
    obtain ⟨f', y, hy, hl, -⟩ :=
      lam'.exists_continuousOn_lift_of_notMem_edgeSet hδ hγ.continuousOn hlam'
    obtain ⟨h1, h2⟩ := hl 0 ⟨le_rfl, hδ.le⟩
    obtain ⟨k', hk', hy0⟩ := (faceMap_mem_edgeSet_iff (T := lam')).1 (h2 ▸ h0)
    refine ⟨(f', k'), hk', ?_⟩
    rw [← alongCurve_eq_sideValue hoff hon hγ (hk' ▸ hp) hδ.le hy hl hy0 fun e hC => he e hC ▸
      hlam δ ⟨hδ, le_rfl⟩ e, alongCurve_eq_sideValue h.off h.on hγ hp hδ.le
      (y := fun s => P (projIcc 0 1 zero_le_one s))
      (by fun_prop) (fun s hs => ⟨Subtype.coe_prop _, rfl⟩)
      (by simpa using hP0) fun e _ => hlam δ ⟨hδ, le_rfl⟩ e]
  -- the two sides of an edge are the counterparts of two sides
  have key' (p' : F × Fin 3) (hp' : lam'.side p'.1 p'.2 ∈ C) : ∃ p q : F × Fin 3,
      lam.IsMate p q ∧ lam.side p.1 p.2 = lam'.side p'.1 p'.2 ∧
        lam'.sideValue τ p'.1 p'.2 = lam.sideValue τ p.1 p.2 ∧
        ∀ q', lam'.IsMate p' q' → lam'.sideValue τ q'.1 q'.2 = lam.sideValue τ q.1 q.2 := by
    obtain ⟨f, k, hk⟩ := lam.side_surjective (lam'.side p'.1 p'.2)
    obtain ⟨q, hq⟩ := hm (f, k) (hk ▸ hp')
    obtain ⟨p₁, h1, v1⟩ := key (f, k) (hk ▸ hp')
    obtain ⟨p₂, h2, v2⟩ := key q (hq.2 ▸ hk ▸ hp')
    have hne : p₁ ≠ p₂ := fun e => h.ne _ _ hq (hk ▸ hp') (v1 ▸ v2 ▸ e ▸ rfl)
    have h12 : lam'.IsMate p₁ p₂ := ⟨hne, h1.trans (hq.2.trans h2.symm)⟩
    rcases lam'.side_le_two p' p₁ p₂ (hk.symm.trans h1.symm) h12.2 with rfl | e | rfl
    · exact ⟨_, q, hq, hk, v1, fun q' hq' => h12.unique hq' ▸ v2⟩
    · exact absurd e hne
    · exact ⟨q, _, hq.symm, hq.2.symm.trans hk, v2, fun q' hq' => h12.symm.unique hq' ▸ v1⟩
  refine ⟨hoff, hon, fun f k hk => ?_, fun p' q' hpq hp => ?_⟩
  · obtain ⟨p, q, -, h1, h2, -⟩ := key' (f, k) hk
    rw [h2, ← h1]
    exact h.value _ _ (h1 ▸ hk)
  · obtain ⟨p, q, h1, h2, h3, h4⟩ := key' p' hp
    rw [h3, h4 q' hpq]
    exact h.ne p q h1 (h2 ▸ hp)

end IdealTriangulation

end Surface
