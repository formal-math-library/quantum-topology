import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Models

/-!
# The three pieces fill the result of surgery

The three regions with their handles are carried into the result of surgery along the tubes of a
banded placement. Together they fill it; the first two meet in the cells of the vertices, the last
two in those of the tetrahedra, and the first and the last are apart.

## Main results

* `Canon.ChainMail.exists_pieces`
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Canon.ChainMail

open Link Link.IsOpenTubeFamily

/-- A point of the circle lies on the half circle of a side. -/
theorem exists_halfAngle_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {a : Circle}
    (ha : ε * (a : ℂ).im ≤ 0) : ∃ s : ℝ, |s| ≤ 1 ∧ halfAngle ε s = a := by
  have hn : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (a : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    linarith
  have hs : |(a : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe a)
  refine ⟨_, hs, Circle.ext ?_⟩
  rw [coe_halfAngle hε hs, show (1 : ℝ) - (a : ℂ).re ^ 2 = (a : ℂ).im ^ 2 by linarith,
    Real.sqrt_sq_eq_abs]
  apply Complex.ext
  · rfl
  · rcases hε with rfl | rfl
    · simp [abs_of_nonpos (by linarith : (a : ℂ).im ≤ 0)]
    · simp [abs_of_nonneg (by linarith : 0 ≤ (a : ℂ).im)]

variable {V : Type} [DecidableEq V] [Fintype V] [Nontrivial V] {T : OrientedSingularManifold V}
  {L : SpatialFramedLink} {P : Placement T L}

omit [Nontrivial V] in
/-- Outside the open tubes a handle meets the layer in its cells only. -/
theorem mem_ringCell_of_notMem_openTubes (R : RingCoordinates P) {y : Space T}
    (hy : y ∈ slab T (2 / 5) (1 / 2)) {c : T.Simplex 1 ⊕ T.Simplex 2} (hc : y ∈ ringHandle T c)
    (hout : middleMap P y ∉ openTubes P.tube) : y ∈ ringCell T c := by
  obtain ⟨v, hv, rfl⟩ := R.exists_eq hc
  have hv' := (R.mem_slab_iff c v hv).1 hy
  obtain ⟨a, -, e⟩ := R.middleMap_handle c v hv'
  refine (R.mem_ringCell_iff c v hv).2 ((R.abs_cone_iff c v hv).1 (le_antisymm ?_ (not_lt.1 ?_)))
  · exact (norm_snd_le _).trans ((R.norm_cone c v).trans_le (mem_closedBall_zero_iff.1 hv))
  · intro h
    refine hout (mem_iUnion.2 ⟨_, _, ?_, e.symm⟩)
    show ‖((R.cone c v).2 : ℂ)‖ < 1
    simpa using h

/-- At the ends of the layer the open tubes are met in handles off their cells only. -/
theorem exists_handle_of_mem_openTubes (hB : P.IsBanded) (R : RingCoordinates P) {y : Space T}
    (hy : y ∈ slab T (2 / 5) (1 / 2)) (hend : height y = 1 / 2 ∨ height y = 2 / 5)
    (h : middleMap P y ∈ openTubes P.tube) : ∃ c, y ∈ ringHandle T c ∧ y ∉ ringCell T c := by
  obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
  obtain ⟨c, rfl⟩ := P.comp.surjective i
  have hre : |p.2.re| < 1 := (Complex.abs_re_le_norm _).trans_lt hp
  obtain ⟨x, hx, ex, h1, h2, h3, h4⟩ := exists_height_of_sphereTube (P := P) c p
  obtain rfl : x = levelShift (fun h => 1 - h) y :=
    injOn_sphereMap hx (slab_subset_lowSet (by norm_num) (mapsTo_levelShift_middle hy))
      (ex.trans e)
  rw [height_levelShift (by linarith [hy.1]) (by linarith [hy.2]) (by linarith [hy.2])
    (by linarith [hy.1])] at h1 h2 h3 h4
  have hh : 1 - height y = ringHeight T c := by
    rcases c with c | c <;> simp only [ringHeight, Sum.elim_inl, Sum.elim_inr] at h3 h4 ⊢ <;>
      rcases hend with hend | hend <;> rw [hend] at h3 h4 ⊢ <;> linarith
  have him : p.2.im = 0 := le_antisymm (h1.1 hh.le) (h2.1 hh.ge)
  obtain ⟨y', ⟨hy'c, hy's⟩, e'⟩ := (middleMap_image_side hB c).symm.subset
    ⟨p, ⟨him, hre.le⟩, e⟩
  obtain rfl := injOn_middleMap hy's hy e'
  refine ⟨c, hy'c, fun hcell => ?_⟩
  obtain ⟨v, hv, rfl⟩ := R.exists_eq hy'c
  obtain ⟨a, -, e''⟩ := R.middleMap_handle c v ((R.mem_slab_iff c v hv).1 hy)
  obtain ⟨-, rfl⟩ := sphereTube_eq P.hasTubeFramings.1 (e.trans e'')
  rw [Complex.ofReal_re] at hre
  exact hre.ne ((R.abs_cone_iff c v hv).2 ((R.mem_ringCell_iff c v hv).1 hcell))

variable {M : ClosedOrientedManifold 3} {N : ClosedOrientedManifold 3}
  {ψ : SphereThree → N.carrier} {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}

/-- A map of a region with its handles into the result of surgery, as `HalfModel.exists_map`
gives it. -/
def IsPieceMap {Y : Type*} [TopologicalSpace Y] (H : HalfModel P.tube Y)
    (ψ : SphereThree → N.carrier) (σ : Fin L.numComponents → ℝ × ℂ → N.carrier)
    (f : Y → N.carrier) : Prop :=
  InjOn f H.carrier ∧
    f '' H.carrier = ψ '' (H.map '' H.core \ openTubes P.tube) ∪
      ⋃ i ∈ H.rings, halfHandle σ i (H.side i) '' closedBall 0 1 ∧
    (∀ x ∈ H.core, (∀ i p, |p.2.re| < 1 → |p.2.im| < 2 → sphereTube P.tube i p ≠ H.map x) →
      f x = ψ (H.map x)) ∧
    ∀ i ∈ H.rings, ∀ v ∈ closedBall 0 1,
      f (H.handle i v) = halfHandle σ i (H.side i) (H.cone i v)

/-- The first two pieces meet in the cells of the vertices. -/
theorem eq_iff_first_second (hB : P.IsBanded)
    (g : L.toLink.IsSurgeryGluing N.orientation P.tube ψ σ) (R : RingCoordinates P)
    {f₁ f₂ : Space T → N.carrier} (h₁ : IsPieceMap (firstModel R) ψ σ f₁)
    (h₂ : IsPieceMap (secondModel R) ψ σ f₂) {x y : Space T} (hx : x ∈ firstPiece T)
    (hy : y ∈ secondPiece T) : f₁ x = f₂ y ↔ x = y ∧ ∃ v, x ∈ vertexCell T v := by
  rw [(firstModel R).eq_iff g (secondModel R) (by
    rintro _ ⟨⟨c, rfl⟩, -⟩
    simp [firstModel, secondModel]) h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2 h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2
    ((carrier_firstModel R).symm ▸ hx) ((carrier_secondModel R).symm ▸ hy)]
  constructor
  · rintro (⟨hxc, hyc, e, hout⟩ | ⟨_, ⟨⟨c, rfl⟩, -⟩, v, hv, w, -, rfl, rfl, e, habs⟩)
    · change sphereMap P x = middleMap P y at e
      have hxy := injOn_sphereMap (lowSet_mono (by norm_num) hxc)
        (slab_subset_lowSet (by norm_num) (mapsTo_levelShift_middle hyc)) e
      have hh := mapsTo_levelShift_middle hyc
      rw [← hxy] at hh
      have hxh : height x = 1 / 2 :=
        le_antisymm ((mem_lowSet_iff_cutHeight (by norm_num) x).1 hxc) hh.1
      have hyh : height y = 1 / 2 := by
        have := height_levelShift (φ := fun h => 1 - h) (x := y) (by linarith [hyc.1])
          (by linarith [hyc.2]) (by linarith [hyc.2]) (by linarith [hyc.1])
        rw [← hxy, hxh] at this
        linarith
      obtain rfl : x = y := hxy.trans (levelShift_eq_self (by rw [hyh]; norm_num)
        (by rw [hyh]; norm_num) (by rw [hyh]; norm_num))
      refine ⟨rfl, ?_⟩
      have hhigh : x ∈ highSet T (1 / 2) := (mem_highSet_iff_cutHeight (by norm_num) x).2 hxh.ge
      rw [highSet_eq_union] at hhigh
      rcases hhigh with hv | hc
      · exact mem_iUnion.1 hv
      · obtain ⟨c, hc⟩ := mem_iUnion.1 hc
        exact mem_iUnion.1 (mem_ringCell_of_notMem_openTubes R hyc (c := Sum.inl c) hc
          (middleMap_eq_sphereMap (P := P) hxh ▸ hout))
    · simp only [firstModel, secondModel, Function.comp_apply, Equiv.symm_apply_apply] at e habs ⊢
      obtain rfl := (R.bijective_cone _).1 e
      exact ⟨rfl, mem_iUnion.1
        ((R.mem_ringCell_iff (Sum.inl c) v hv).2 ((R.abs_cone_iff _ v hv).1 habs))⟩
  · rintro ⟨rfl, hv⟩
    by_cases hc : ∃ c, x ∈ ringHandle T (Sum.inl c)
    · obtain ⟨c, hc⟩ := hc
      obtain ⟨v, hvb, rfl⟩ := R.exists_eq hc
      refine Or.inr ⟨P.comp (Sum.inl c), ⟨⟨c, rfl⟩, mem_univ _⟩, v, hvb, v, hvb, ?_, ?_, ?_, ?_⟩
      all_goals simp only [firstModel, secondModel, Equiv.symm_apply_apply]
      exact (R.abs_cone_iff _ v hvb).2 ((R.mem_ringCell_iff (Sum.inl c) v hvb).1 (mem_iUnion.2 hv))
    · have hxc : x ∈ lowSet T (1 / 2) := hx.resolve_right fun h => hc (mem_iUnion.1 h)
      have hhigh := (mem_highSet_iff_cutHeight (T := T) (c := 1 / 2) (by norm_num) x).1
        hv.choose_spec.1
      have hxh : height x = 1 / 2 :=
        le_antisymm ((mem_lowSet_iff_cutHeight (by norm_num) x).1 hxc) hhigh
      have hys : x ∈ slab T (2 / 5) (1 / 2) := ⟨by rw [hxh]; norm_num, hxh.le⟩
      refine Or.inl ⟨hxc, hys, (middleMap_eq_sphereMap hxh).symm, fun hin => ?_⟩
      change sphereMap P x ∈ openTubes P.tube at hin
      obtain ⟨c, hc', -⟩ := exists_handle_of_mem_openTubes hB R hys (Or.inl hxh)
        ((middleMap_eq_sphereMap hxh).symm ▸ hin)
      rcases c with c | c
      · exact hc ⟨c, hc'⟩
      · linarith [height_le_of_mem_triangleBelow hc']

/-- The first and the last piece are apart. -/
theorem ne_first_third {h : Space T → M.carrier} (hh : IsCellChart h)
    (g : L.toLink.IsSurgeryGluing N.orientation P.tube ψ σ) (R : RingCoordinates P)
    {f₁ : Space T → N.carrier} {f₃ : SphereThree → N.carrier}
    (h₁ : IsPieceMap (firstModel R) ψ σ f₁) (h₃ : IsPieceMap (thirdModel hh R) ψ σ f₃)
    {x : Space T} (hx : x ∈ firstPiece T) {q : SphereThree} (hq : q ∈ thirdPiece P) :
    f₁ x ≠ f₃ q := by
  intro e
  have hrings : ∀ i, i ∈ (firstModel R).rings → i ∉ (thirdModel hh R).rings := by
    rintro _ ⟨c, rfl⟩ ⟨c', hc'⟩
    exact Sum.inr_ne_inl (P.comp.injective hc')
  rw [(firstModel R).eq_iff g (thirdModel hh R) (fun i hi => absurd hi.2 (hrings i hi.1)) h₁.1
    h₁.2.1 h₁.2.2.1 h₁.2.2.2 h₃.1 h₃.2.1 h₃.2.2.1 h₃.2.2.2
    ((carrier_firstModel R).symm ▸ hx) ((carrier_thirdModel hh R).symm ▸ hq)] at e
  rcases e with ⟨hxc, hqc, e, -⟩ | ⟨i, hi, -⟩
  · have hm : thirdMap P q ∈ thirdMap P '' (sphereMap P '' {x | height x < 2 / 5})ᶜ :=
      mem_image_of_mem _ hqc
    rw [image_thirdMap] at hm
    exact hm ⟨x, ((mem_lowSet_iff_cutHeight (by norm_num) x).1 hxc).trans_lt (by norm_num), e⟩
  · exact hrings i hi.1 hi.2

/-- The last two pieces meet in the cells of the tetrahedra. -/
theorem eq_iff_second_third (hB : P.IsBanded) {h : Space T → M.carrier} (hh : IsCellChart h)
    (g : L.toLink.IsSurgeryGluing N.orientation P.tube ψ σ) (R : RingCoordinates P)
    {f₂ : Space T → N.carrier} {f₃ : SphereThree → N.carrier}
    (h₂ : IsPieceMap (secondModel R) ψ σ f₂) (h₃ : IsPieceMap (thirdModel hh R) ψ σ f₃)
    {y : Space T} (hy : y ∈ secondPiece T) {q : SphereThree} (hq : q ∈ thirdPiece P) :
    f₂ y = f₃ q ↔ q = sphereMap P y ∧ ∃ t, y ∈ tetCell T t := by
  rw [(secondModel R).eq_iff g (thirdModel hh R) (by
    rintro _ ⟨-, c, rfl⟩
    simp [secondModel, thirdModel]) h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2 h₃.1 h₃.2.1 h₃.2.2.1 h₃.2.2.2
    ((carrier_secondModel R).symm ▸ hy) ((carrier_thirdModel hh R).symm ▸ hq)]
  constructor
  · rintro (⟨hyc, hqc, e, hout⟩ | ⟨_, ⟨-, c, rfl⟩, v, hv, w, -, rfl, rfl, e, habs⟩)
    · change middleMap P y = thirdMap P q at e
      change middleMap P y ∉ openTubes P.tube at hout
      have hh := height_levelShift (φ := fun h => 1 - h) (x := y) (by linarith [hyc.1])
        (by linarith [hyc.2]) (by linarith [hyc.2]) (by linarith [hyc.1])
      have hm : thirdMap P q ∈ thirdMap P '' (sphereMap P '' {x | height x < 2 / 5})ᶜ :=
        mem_image_of_mem _ hqc
      rw [image_thirdMap] at hm
      have hyh : height y = 2 / 5 := by
        refine le_antisymm ?_ hyc.1
        by_contra hlt
        refine hm ⟨_, show height (levelShift (fun h => 1 - h) y) < 3 / 5 from ?_, e⟩
        rw [hh]
        linarith
      have hcore : sphereMap P y ∈ (sphereMap P '' {x | height x < 2 / 5})ᶜ := fun ⟨z, hz, ez⟩ => by
        obtain rfl := injOn_sphereMap (mem_lowSet_of_height_lt (by norm_num) hz)
          (slab_subset_lowSet (by norm_num) hyc) ez
        exact (not_lt.2 hyc.1) hz
      refine ⟨injOn_thirdMap hqc hcore (e.symm.trans (thirdMap_sphereMap_of_eq hyh).symm), ?_⟩
      have hlow : y ∈ lowSet T (2 / 5) := (mem_lowSet_iff_cutHeight (by norm_num) y).2 hyh.le
      rw [lowSet_eq_union (δ := 3 / 32) (by norm_num) (by norm_num)] at hlow
      rcases hlow with ht | hs
      · exact mem_iUnion.1 ht
      · obtain ⟨s, hs⟩ := mem_iUnion.1 hs
        exact mem_iUnion.1 (mem_ringCell_of_notMem_openTubes R hyc (c := Sum.inr s) hs hout)
    · simp only [secondModel, thirdModel, Function.comp_apply, Equiv.symm_apply_apply] at e habs ⊢
      obtain rfl := (R.bijective_cone _).1 e
      exact ⟨rfl, mem_iUnion.1
        ((R.mem_ringCell_iff (Sum.inr c) v hv).2 ((R.abs_cone_iff _ v hv).1 habs))⟩
  · rintro ⟨rfl, ht⟩
    by_cases hc : ∃ c, y ∈ ringHandle T (Sum.inr c)
    · obtain ⟨c, hc⟩ := hc
      obtain ⟨v, hvb, rfl⟩ := R.exists_eq hc
      refine Or.inr ⟨P.comp (Sum.inr c), ⟨mem_univ _, c, rfl⟩, v, hvb, v, hvb, ?_, ?_, ?_, ?_⟩
      all_goals simp only [secondModel, thirdModel, Function.comp_apply, Equiv.symm_apply_apply]
      exact (R.abs_cone_iff _ v hvb).2 ((R.mem_ringCell_iff (Sum.inr c) v hvb).1 (mem_iUnion.2 ht))
    · have hle : height y ≤ 2 / 5 :=
        (mem_lowSet_iff_cutHeight (by norm_num) y).1 ht.choose_spec.1
      have hyc : y ∈ slab T (2 / 5) (1 / 2) := hy.resolve_right fun h => by
        obtain ⟨c | c, hc'⟩ := mem_iUnion.1 h
        · linarith [le_height_of_mem_edgeHandle hc']
        · exact hc ⟨c, hc'⟩
      have hyh : height y = 2 / 5 := le_antisymm hle hyc.1
      refine Or.inl ⟨hyc, ?_, (thirdMap_sphereMap_of_eq hyh).symm, fun hin => ?_⟩
      · rintro ⟨z, hz, ez⟩
        obtain rfl := injOn_sphereMap (mem_lowSet_of_height_lt (by norm_num) hz)
          (slab_subset_lowSet (by norm_num) hyc) ez
        exact (not_lt.2 hyc.1) hz
      · obtain ⟨c | c, hc', -⟩ := exists_handle_of_mem_openTubes hB R hyc (Or.inr hyh) hin
        · linarith [le_height_of_mem_edgeHandle hc']
        · exact hc ⟨c, hc'⟩

/-- Where the images of the three regions cover the sphere, the pieces fill the result of
surgery. -/
theorem union_image_pieces {h : Space T → M.carrier} (hh : IsCellChart h)
    (g : L.toLink.IsSurgeryGluing N.orientation P.tube ψ σ) (R : RingCoordinates P)
    {f₁ f₂ : Space T → N.carrier} {f₃ : SphereThree → N.carrier}
    (h₁ : IsPieceMap (firstModel R) ψ σ f₁) (h₂ : IsPieceMap (secondModel R) ψ σ f₂)
    (h₃ : IsPieceMap (thirdModel hh R) ψ σ f₃) :
    f₁ '' firstPiece T ∪ f₂ '' secondPiece T ∪ f₃ '' thirdPiece P = univ := by
  rw [← carrier_firstModel R, ← carrier_secondModel R, ← carrier_thirdModel hh R, h₁.2.1, h₂.2.1,
    h₃.2.1]
  have hhalf : ∀ i (a : Circle) (z : ℂ), ‖z‖ ≤ 1 → onSolidTorus (σ i) (a, z) ∈
      (⋃ j ∈ (firstModel R).rings, halfHandle σ j ((firstModel R).side j) '' closedBall 0 1) ∪
      (⋃ j ∈ (secondModel R).rings, halfHandle σ j ((secondModel R).side j) '' closedBall 0 1) ∪
      ⋃ j ∈ (thirdModel hh R).rings,
        halfHandle σ j ((thirdModel hh R).side j) '' closedBall 0 1 := by
    intro i a z hz
    obtain ⟨c, rfl⟩ := P.comp.surjective i
    have hmem : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → ε * (a : ℂ).im ≤ 0 →
        onSolidTorus (σ (P.comp c)) (a, z) ∈ halfHandle σ (P.comp c) ε '' closedBall 0 1 := by
      intro ε hε ha
      obtain ⟨s, hs, rfl⟩ := exists_halfAngle_eq hε ha
      exact ⟨(z, s), mem_closedBall_zero_iff.2 (by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact max_le hz hs), rfl⟩
    rcases le_total (a : ℂ).im 0 with ha | ha <;> rcases c with c | c
    · exact Or.inl (Or.inl (mem_iUnion₂.2
        ⟨P.comp (Sum.inl c), ⟨c, rfl⟩, (hmem (Or.inl rfl) (by linarith) :
          _ ∈ halfHandle σ (P.comp (Sum.inl c)) 1 '' _)⟩))
    · refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨P.comp (Sum.inr c), mem_univ _, ?_⟩))
      simp only [secondModel, Equiv.symm_apply_apply, Sum.elim_inr]
      exact hmem (Or.inl rfl) (by linarith)
    · refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨P.comp (Sum.inl c), mem_univ _, ?_⟩))
      simp only [secondModel, Equiv.symm_apply_apply, Sum.elim_inl]
      exact hmem (Or.inr rfl) (by linarith)
    · exact Or.inr (mem_iUnion₂.2 ⟨P.comp (Sum.inr c), ⟨c, rfl⟩,
        (hmem (Or.inr rfl) (by linarith) : _ ∈ halfHandle σ (P.comp (Sum.inr c)) (-1) '' _)⟩)
  set A₁ := ψ '' ((firstModel R).map '' (firstModel R).core \ openTubes P.tube)
  set A₂ := ψ '' ((secondModel R).map '' (secondModel R).core \ openTubes P.tube)
  set A₃ := ψ '' ((thirdModel hh R).map '' (thirdModel hh R).core \ openTubes P.tube)
  set B₁ := ⋃ j ∈ (firstModel R).rings, halfHandle σ j ((firstModel R).side j) '' closedBall 0 1
  set B₂ := ⋃ j ∈ (secondModel R).rings, halfHandle σ j ((secondModel R).side j) '' closedBall 0 1
  set B₃ := ⋃ j ∈ (thirdModel hh R).rings,
    halfHandle σ j ((thirdModel hh R).side j) '' closedBall 0 1
  refine eq_univ_of_forall fun n => ?_
  have htorus : ∀ i (a : Circle) (z : ℂ), ‖z‖ ≤ 1 → onSolidTorus (σ i) (a, z) = n →
      n ∈ A₁ ∪ B₁ ∪ (A₂ ∪ B₂) ∪ (A₃ ∪ B₃) := fun i a z hz e =>
    e ▸ ((hhalf i a z hz : _ ∈ B₁ ∪ B₂ ∪ B₃).imp (Or.imp Or.inr Or.inr) Or.inr)
  rcases g.cover n with ⟨q, hqL, rfl⟩ | ⟨i, t, rfl⟩
  · by_cases hin : q ∈ openTubes P.tube
    · obtain ⟨i, ⟨a, w⟩, hw, rfl⟩ := mem_iUnion.1 hin
      have hw0 : w ≠ 0 := fun h0 => hqL (g.tubes.mem_sphereImage_iff.2 ⟨i, a, by rw [h0]⟩)
      obtain ⟨r, b, hr, rfl⟩ := Link.IsSurgeryGluing.exists_polar hw0
      refine htorus i b (r * a) ?_ (g.onSolidTorus_eq i b a hr)
      simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one] at hw ⊢
      exact hw.le
    · by_cases hlow : q ∈ sphereMap P '' {x | height x < 3 / 5}
      · obtain ⟨x, hx, rfl⟩ := hlow
        by_cases hx1 : height x ≤ 1 / 2
        · exact Or.inl (Or.inl (Or.inl ⟨_, ⟨⟨x, (mem_lowSet_iff_cutHeight (by norm_num) x).2 hx1,
            rfl⟩, hin⟩, rfl⟩))
        · simp only [mem_ofPred_eq] at hx
          have hh := height_levelShift (φ := fun h => 1 - h) (x := x) (by linarith)
            (by linarith) (by linarith) (by linarith)
          refine Or.inl (Or.inr (Or.inl ⟨_, ⟨⟨levelShift (fun h => 1 - h) x,
            ⟨by rw [hh]; linarith, by rw [hh]; linarith⟩, ?_⟩, hin⟩, rfl⟩))
          show middleMap P _ = _
          rw [middleMap, levelShift_levelShift (by linarith) (by linarith) (by linarith)
            (by linarith) (sub_sub_cancel 1 (height x))]
      · refine Or.inr (Or.inl ⟨q, ⟨?_, hin⟩, rfl⟩)
        show q ∈ thirdMap P '' (sphereMap P '' {x | height x < 2 / 5})ᶜ
        rw [image_thirdMap]
        exact hlow
  · refine htorus i (tubeCover (t, 0)).1 0 (by simp) ?_
    exact onSolidTorus_tubeCover (g.solid_periodic i) (t, 0)

/-- A banded placement carries three pieces into the result of surgery on its link, filling it and
meeting in the cells only; on open parts the maps are the placement followed by the gluing. -/
theorem exists_pieces (hB : P.IsBanded) {h : Space T → M.carrier} (hh : IsCellChart h)
    (g : L.toLink.IsSurgeryGluing N.orientation P.tube ψ σ) :
    ∃ (f₁ f₂ : Space T → N.carrier) (f₃ : SphereThree → N.carrier),
      (ContinuousOn f₁ (firstPiece T) ∧ InjOn f₁ (firstPiece T)) ∧
      (ContinuousOn f₂ (secondPiece T) ∧ InjOn f₂ (secondPiece T)) ∧
      (ContinuousOn f₃ (thirdPiece P) ∧ InjOn f₃ (thirdPiece P)) ∧
      f₁ '' firstPiece T ∪ f₂ '' secondPiece T ∪ f₃ '' thirdPiece P = univ ∧
      (∀ x ∈ firstPiece T, ∀ y ∈ secondPiece T,
        f₁ x = f₂ y ↔ x = y ∧ ∃ v, x ∈ vertexCell T v) ∧
      (∀ x ∈ firstPiece T, ∀ q ∈ thirdPiece P, f₁ x ≠ f₃ q) ∧
      (∀ y ∈ secondPiece T, ∀ q ∈ thirdPiece P,
        f₂ y = f₃ q ↔ q = sphereMap P y ∧ ∃ t, y ∈ tetCell T t) ∧
      (∀ x, height x < 23 / 50 → f₁ x = ψ (sphereMap P x)) ∧
      (∀ x, 11 / 25 < height x → height x < 23 / 50 → f₂ x = ψ (middleMap P x)) ∧
      ∀ q ∉ sphereMap P '' lowSet T (2 / 3), f₃ q = ψ q := by
  obtain ⟨R⟩ := nonempty_ringCoordinates hB
  obtain ⟨f₁, hc₁, hi₁, hm₁, hf₁, hh₁⟩ := (firstModel R).exists_map g
  obtain ⟨f₂, hc₂, hi₂, hm₂, hf₂, hh₂⟩ := (secondModel R).exists_map g
  obtain ⟨f₃, hc₃, hi₃, hm₃, hf₃, hh₃⟩ := (thirdModel hh R).exists_map g
  have h₁ : IsPieceMap (firstModel R) ψ σ f₁ := ⟨hi₁, hm₁, hf₁, hh₁⟩
  have h₂ : IsPieceMap (secondModel R) ψ σ f₂ := ⟨hi₂, hm₂, hf₂, hh₂⟩
  have h₃ : IsPieceMap (thirdModel hh R) ψ σ f₃ := ⟨hi₃, hm₃, hf₃, hh₃⟩
  rw [carrier_firstModel] at hc₁ hi₁
  rw [carrier_secondModel] at hc₂ hi₂
  rw [carrier_thirdModel] at hc₃ hi₃
  have hfar : ∀ y ∈ lowSet T (2 / 3), (height y < 23 / 50 ∨ 27 / 50 < height y ∧
      height y < 14 / 25) → ∀ i p, sphereTube P.tube i p ≠ sphereMap P y := by
    intro y hy hh i p e
    obtain ⟨c, rfl⟩ := P.comp.surjective i
    obtain ⟨x, hx, ex, -, -, h3, h4⟩ := exists_height_of_sphereTube (P := P) c p
    obtain rfl := injOn_sphereMap hx hy (ex.trans e)
    rcases c with c | c <;> simp only [ringHeight, Sum.elim_inl, Sum.elim_inr] at h3 h4 <;>
      rcases hh with hh | hh <;> linarith
  refine ⟨f₁, f₂, f₃, ⟨hc₁, hi₁⟩, ⟨hc₂, hi₂⟩, ⟨hc₃, hi₃⟩, union_image_pieces hh g R h₁ h₂ h₃,
    fun x hx y hy => eq_iff_first_second hB g R h₁ h₂ hx hy,
    fun x hx q hq => ne_first_third hh g R h₁ h₃ hx hq,
    fun y hy q hq => eq_iff_second_third hB hh g R h₂ h₃ hy hq,
    fun x hx => ?_, fun x hx hx' => ?_, fun q hq => ?_⟩
  · refine hf₁ x ((mem_lowSet_iff_cutHeight (by norm_num) x).2 (by linarith : height x ≤ 1 / 2))
      fun i p _ _ => hfar x (mem_lowSet_of_height_lt (by norm_num : (23 : ℝ) / 50 ≤ 2 / 3) hx)
        (Or.inl hx) i p
  · have hxs : x ∈ slab T (2 / 5) (1 / 2) := ⟨by linarith, by linarith⟩
    have hh := height_levelShift (φ := fun h => 1 - h) (x := x) (by linarith) (by linarith)
      (by linarith) (by linarith)
    exact hf₂ x hxs fun i p _ _ => hfar _
      (slab_subset_lowSet (by norm_num) (mapsTo_levelShift_middle hxs))
      (Or.inr ⟨by rw [hh]; linarith, by rw [hh]; linarith⟩) i p
  · have hq' : q ∉ sphereMap P '' {x | height x < 2 / 3} :=
      fun ⟨x, hx, e⟩ => hq ⟨x, mem_lowSet_of_height_lt le_rfl hx, e⟩
    have e := thirdMap_of_notMem (P := P) hq'
    refine (hf₃ q ((compl_image_eq_union (P := P)).symm.subset (Or.inl hq'))
      fun i p _ _ he => hq ?_).trans (congrArg ψ e)
    obtain ⟨c, rfl⟩ := P.comp.surjective i
    obtain ⟨x, hx, ex, -⟩ := exists_sphereMap_eq (P := P) c p
    exact ⟨x, hx, ex.trans (he.trans e)⟩

end Canon.ChainMail

end
