import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Cylinders
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Placement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling

/-!
# The handles over the bands of a banded placement

The middle layer, between the heights `2/5` and `1/2`, goes into space upside down, so that the
bands of the edges at height `1/2` and the bands of the triangles at height `2/5` both become the
middle segments of the real axes of the tubes. The coordinates so given to the side of each handle
are coned over it, the ends going to the ends.

## Main definitions

* `Canon.ChainMail.sphereMap`: the placement with values in the sphere;
* `Canon.ChainMail.middleMap`: the middle layer upside down;
* `Canon.ChainMail.ringHandle`, `ringCell`: the handle of a ring and the cells at its ends.

## Main results

* `Canon.ChainMail.exists_ringModel`
-/

open Set Metric

noncomputable section

namespace Canon.ChainMail

open Link Link.IsOpenTubeFamily

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}
  {L : SpatialFramedLink} (P : Placement T L)

/-- The placement with values in the sphere, junk above height `2/3`. -/
def sphereMap (x : Space T) : SphereThree :=
  open Classical in
  if h : x ∈ lowSet T (2 / 3) then toSphereThree (P.map ⟨x, h⟩) else toSphereThree 0

/-- The middle layer in the sphere, upside down. -/
def middleMap (x : Space T) : SphereThree := sphereMap P (levelShift (fun h => 1 - h) x)

/-- The handle of an edge, or the side of a triangle below height `2/5`. -/
def ringHandle (T : OrientedSingularManifold V) : T.Simplex 1 ⊕ T.Simplex 2 → Set (Space T) :=
  Sum.elim (fun e => handle T (Sum.inl e)) (triangleBelow T)

/-- The cells at the ends of the handle of a ring. -/
def ringCell (T : OrientedSingularManifold V) : T.Simplex 1 ⊕ T.Simplex 2 → Set (Space T) :=
  Sum.elim (fun _ => ⋃ v, vertexCell T v) fun _ => ⋃ t, tetCell T t

variable {P}

/-- The value in the sphere at a point of height at most `2/3`. -/
theorem sphereMap_of_mem {x : Space T} (h : x ∈ lowSet T (2 / 3)) :
    sphereMap P x = toSphereThree (P.map ⟨x, h⟩) := by
  classical exact dif_pos h

/-- The placement in the sphere is continuous. -/
theorem continuousOn_sphereMap : ContinuousOn (sphereMap P) (lowSet T (2 / 3)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_toSphereThree.comp P.map.continuous).congr fun x => (sphereMap_of_mem x.2).symm

/-- The placement in the sphere is injective. -/
theorem injOn_sphereMap : InjOn (sphereMap P) (lowSet T (2 / 3)) := fun x hx y hy h => by
  rw [sphereMap_of_mem hx, sphereMap_of_mem hy] at h
  exact congrArg Subtype.val (P.injective (toSphereThree_injective h))

/-- Points of a tube are images of points near the height of its ring. -/
theorem exists_sphereMap_eq (c : T.Simplex 1 ⊕ T.Simplex 2) (p : Circle × ℂ) :
    ∃ x ∈ lowSet T (2 / 3), sphereMap P x = sphereTube P.tube (P.comp c) p ∧
      x ∈ lowSet T (ringHeight T c + 1 / 25) ∧ x ∈ highSet T (ringHeight T c - 1 / 25) := by
  obtain ⟨x, ⟨h1, h2⟩, e⟩ := P.tube_height c (mem_range_self
    (Complex.arg p.1 / (2 * Real.pi), p.2))
  exact ⟨x.1, x.2, (sphereMap_of_mem x.2).trans (congrArg toSphereThree e), h1, h2⟩

/-- The height of a point of a tube is above, at or below that of the ring with the imaginary
part. -/
theorem height_sphereTube [Nontrivial V] {c : T.Simplex 1 ⊕ T.Simplex 2} {p : Circle × ℂ}
    {x : Space T} (hx : x ∈ lowSet T (2 / 3))
    (h : sphereMap P x = sphereTube P.tube (P.comp c) p) :
    (height x ≤ ringHeight T c ↔ p.2.im ≤ 0) ∧ (ringHeight T c ≤ height x ↔ 0 ≤ p.2.im) ∧
      |height x - ringHeight T c| ≤ 1 / 25 := by
  rw [sphereMap_of_mem hx] at h
  have e : P.map ⟨x, hx⟩ = P.tube (P.comp c) (Complex.arg p.1 / (2 * Real.pi), p.2) :=
    toSphereThree_injective h
  have hc : ringHeight T c = 1 / 2 ∨ ringHeight T c = 3 / 5 := by
    rcases c with c | c
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hc1 : ringHeight T c < 1 := by rcases hc with hc | hc <;> rw [hc] <;> norm_num
  have hc2 : ringHeight T c + 1 / 25 < 1 := by rcases hc with hc | hc <;> rw [hc] <;> norm_num
  refine ⟨(mem_lowSet_iff_cutHeight hc1 x).symm.trans (P.mem_lowSet_iff c _ _ e),
    (mem_highSet_iff_cutHeight hc1.le x).symm.trans (P.mem_highSet_iff c _ _ e), ?_⟩
  obtain ⟨y, hy, hyx, hl, hh⟩ := exists_sphereMap_eq (P := P) c p
  obtain rfl : x = y := injOn_sphereMap hx hy
    ((sphereMap_of_mem hx).trans (h.trans hyx.symm))
  have h1 := (mem_lowSet_iff_cutHeight hc2 x).1 hl
  have h2 := (mem_highSet_iff_cutHeight (by linarith : ringHeight T c - 1 / 25 ≤ 1) x).1 hh
  exact abs_le.2 ⟨by rw [height] at *; linarith, by rw [height] at *; linarith⟩

/-- The band of a ring becomes the middle segment of the real axis of its tube. -/
theorem sphereMap_image_band (hB : P.IsBanded) (c : T.Simplex 1 ⊕ T.Simplex 2) :
    sphereMap P '' band T c =
      sphereTube P.tube (P.comp c) '' {p | p.2.im = 0 ∧ |p.2.re| ≤ 1} := by
  have hsub : ∀ x ∈ band T c, x ∈ lowSet T (2 / 3) := fun x hx => by
    rcases c with c | c
    · exact lowSet_mono (by norm_num) hx.1.1
    · exact lowSet_mono (by norm_num) hx.1.1
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, hp, e⟩ := (hB c).subset ⟨⟨x, hsub x hx⟩, hx, rfl⟩
    refine ⟨tubeCover p, hp, ?_⟩
    rw [sphereMap_of_mem (hsub x hx), ← e]
    exact congrArg toSphereThree (onSolidTorus_tubeCover (P.hasTubeFramings.1.periodic _) p)
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, hx, e⟩ := (hB c).symm.subset
      ⟨(Complex.arg p.1 / (2 * Real.pi), p.2), hp, rfl⟩
    exact ⟨x.1, hx, (sphereMap_of_mem x.2).trans (congrArg toSphereThree e)⟩

/-- A point of the band of a ring in a tube lies in the tube of that ring, on the segment. -/
theorem eq_of_mem_band (hB : P.IsBanded) {c c' : T.Simplex 1 ⊕ T.Simplex 2} {p : Circle × ℂ}
    {x : Space T} (hx : x ∈ band T c')
    (h : sphereMap P x = sphereTube P.tube (P.comp c) p) :
    c' = c ∧ p.2.im = 0 ∧ |p.2.re| ≤ 1 := by
  obtain ⟨p', hp', e⟩ := (sphereMap_image_band hB c').subset ⟨x, hx, rfl⟩
  obtain ⟨h1, rfl⟩ := sphereTube_eq P.hasTubeFramings.1 (e.trans h)
  exact ⟨P.comp.injective h1, hp'⟩

/-- The middle layer is carried into the slab between the heights `1/2` and `3/5`. -/
theorem mapsTo_levelShift_middle :
    MapsTo (levelShift fun h => 1 - h) (slab T (2 / 5) (1 / 2)) (slab T (1 / 2) (3 / 5)) :=
  fun x hx => by
    have h := height_levelShift (φ := fun h => 1 - h) (x := x) (by linarith [hx.1])
      (by linarith [hx.2]) (by linarith [hx.2]) (by linarith [hx.1])
    exact ⟨by rw [h]; linarith [hx.2], by rw [h]; linarith [hx.1]⟩

/-- A slab below height `2/3` lies in the domain of the placement. -/
theorem slab_subset_lowSet [Nontrivial V] {a b : ℝ} (hb : b ≤ 2 / 3) :
    slab T a b ⊆ lowSet T (2 / 3) := fun x hx =>
  (mem_lowSet_iff_cutHeight (by norm_num) x).2 (hx.2.trans hb)

/-- The middle layer is carried continuously. -/
theorem continuousOn_middleMap [Nontrivial V] :
    ContinuousOn (middleMap P) (slab T (2 / 5) (1 / 2)) :=
  continuousOn_sphereMap.comp (continuousOn_levelShift (by norm_num) (by norm_num)
    (continuousOn_const.sub continuousOn_id) fun h hh => ⟨by linarith [hh.2], by linarith [hh.1]⟩)
    fun _ hx => slab_subset_lowSet (by norm_num) (mapsTo_levelShift_middle hx)

/-- The middle layer is carried injectively. -/
theorem injOn_middleMap [Nontrivial V] : InjOn (middleMap P) (slab T (2 / 5) (1 / 2)) := by
  intro x hx y hy h
  have h' := injOn_sphereMap (slab_subset_lowSet (by norm_num) (mapsTo_levelShift_middle hx))
    (slab_subset_lowSet (by norm_num) (mapsTo_levelShift_middle hy)) h
  have hback : ∀ z ∈ slab T (2 / 5) (1 / 2),
      levelShift (fun h => 1 - h) (levelShift (fun h => 1 - h) z) = z := fun z hz =>
    levelShift_levelShift (by linarith [hz.1]) (by linarith [hz.2]) (by linarith [hz.2])
      (by linarith [hz.1]) (sub_sub_cancel 1 (height z))
  rw [← hback x hx, h', hback y hy]

/-- At height `1/2` the middle layer is the placement. -/
theorem middleMap_eq_sphereMap {x : Space T} (hx : height x = 1 / 2) :
    middleMap P x = sphereMap P x := by
  rw [middleMap, levelShift_eq_self (by rw [hx]; norm_num) (by rw [hx]; norm_num)
    (by rw [hx]; norm_num)]

/-- The side of the handle of a ring becomes the middle segment of the tube. -/
theorem middleMap_image_side [Nontrivial V] (hB : P.IsBanded)
    (c : T.Simplex 1 ⊕ T.Simplex 2) :
    middleMap P '' (ringHandle T c ∩ slab T (2 / 5) (1 / 2)) =
      sphereTube P.tube (P.comp c) '' {p | p.2.im = 0 ∧ |p.2.re| ≤ 1} := by
  rw [← sphereMap_image_band hB]
  rcases c with e | s
  · have hside : ringHandle T (Sum.inl e) ∩ slab T (2 / 5) (1 / 2) = band T (Sum.inl e) := by
      rw [← handle_inl_inter_lowSet e]
      ext x
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1, (mem_lowSet_iff_cutHeight (by norm_num) x).2 h2.2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, ?_, (mem_lowSet_iff_cutHeight (by norm_num) x).1 h2⟩⟩
      exact le_trans (by norm_num) ((mem_highSet_iff_cutHeight (by norm_num) x).1 h1.1)
    rw [hside]
    refine image_congr fun x hx => middleMap_eq_sphereMap ?_
    exact le_antisymm ((mem_lowSet_iff_cutHeight (by norm_num) x).1 hx.1.1)
      ((mem_highSet_iff_cutHeight (by norm_num) x).1 hx.1.2)
  · have hside : ringHandle T (Sum.inr s) ∩ slab T (2 / 5) (1 / 2) =
        triangleBelow T s ∩ highSet T (2 / 5) := by
      ext x
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1, (mem_highSet_iff_cutHeight (by norm_num) x).2 h2.1⟩,
        fun ⟨h1, h2⟩ => ⟨h1, (mem_highSet_iff_cutHeight (by norm_num) x).1 h2, ?_⟩⟩
      exact ((mem_lowSet_iff_cutHeight (by norm_num) x).1 h1.1).trans (by norm_num)
    rw [hside, ← levelShift_image_triangleBelow s (φ := fun h => 1 - h) (by norm_num),
      image_image]
    rfl

/-- A point of a tube at the height of its ring beyond the band comes from a cell. -/
theorem exists_ringCell_of_one_lt [Nontrivial V] (hB : P.IsBanded)
    (c : T.Simplex 1 ⊕ T.Simplex 2) (a : Circle) {t : ℝ} (ht : 1 < |t|) :
    ∃ y ∈ ringCell T c ∩ slab T (2 / 5) (1 / 2),
      middleMap P y = sphereTube P.tube (P.comp c) (a, (t : ℂ)) := by
  obtain ⟨x, hx, e, -, -⟩ := exists_sphereMap_eq (P := P) c (a, (t : ℂ))
  obtain ⟨h1, h2, -⟩ := height_sphereTube hx e
  have hh : height x = ringHeight T c := le_antisymm (h1.2 (by simp)) (h2.2 (by simp))
  have hne : ∀ c', x ∉ band T c' := fun c' hc' => by
    obtain ⟨-, -, h⟩ := eq_of_mem_band hB hc' e
    simp only [Complex.ofReal_re] at h
    linarith
  rcases c with e' | s
  · simp only [ringHeight, Sum.elim_inl] at hh
    refine ⟨x, ⟨?_, by rw [hh]; norm_num, hh.le⟩, (middleMap_eq_sphereMap hh).trans e⟩
    have hhigh : x ∈ highSet T (1 / 2) := (mem_highSet_iff_cutHeight (by norm_num) x).2 hh.ge
    rw [highSet_eq_union] at hhigh
    rcases hhigh with h | h
    · exact h
    · obtain ⟨e'', he⟩ := mem_iUnion.1 h
      exact absurd (handle_inl_inter_lowSet e'' ▸
        ⟨he, (mem_lowSet_iff_cutHeight (by norm_num) x).2 hh.le⟩) (hne (Sum.inl e''))
  · simp only [ringHeight, Sum.elim_inr] at hh
    have hlow : x ∈ lowSet T (3 / 5) := (mem_lowSet_iff_cutHeight (by norm_num) x).2 hh.le
    rw [lowSet_eq_union (δ := 1 / 16) (by norm_num) (by norm_num)] at hlow
    rcases hlow with h | h
    · obtain ⟨t', ht'⟩ := mem_iUnion.1 h
      have hy := height_levelShift (φ := fun _ => 2 / 5) (x := x) (by rw [hh]; norm_num)
        (by rw [hh]; norm_num) (by norm_num) (by norm_num)
      refine ⟨levelShift (fun _ => 2 / 5) x, ⟨mem_iUnion.2 ⟨t', ?_, fun i => ?_⟩, hy.ge,
        by rw [hy]; norm_num⟩, ?_⟩
      · exact (mem_lowSet_iff_cutHeight (by norm_num) _).2 hy.le
      · rw [levelShift_val (by rw [hh]; norm_num) (by rw [hh]; norm_num) (by norm_num)
          (by norm_num), hh]
        have h16 : 1 / 16 ≤ kth 3 x.1 := by
          refine le_trans ?_ (kth_anti (k := 3) (j := 4) (f := x.1) (by norm_num))
          exact (le_kth_four_iff (by norm_num) x).2 ⟨t', ht'.2⟩
        refine le_trans ?_ (monotone_scale (by norm_num) (by norm_num) (kth 3 x.1) (ht'.2 i))
        beta_reduce
        rw [max_eq_right (sub_nonpos.2 h16), min_eq_left h16]
        norm_num
      · rw [middleMap, levelShift_levelShift (by rw [hh]; norm_num) (by rw [hh]; norm_num)
          (by norm_num) (by norm_num) (by rw [hh]; norm_num)]
        exact e
    · obtain ⟨s', hs'⟩ := mem_iUnion.1 h
      exact absurd (show x ∈ band T (Sum.inr s') from
        ⟨⟨hs'.1, (mem_highSet_iff_cutHeight (by norm_num) x).2 hh.ge⟩, hs'.2⟩) (hne _)

/-- The cells at the ends of a handle form a closed set. -/
theorem isClosed_ringCell (c : T.Simplex 1 ⊕ T.Simplex 2) : IsClosed (ringCell T c) := by
  rcases c with c | c
  · exact isClosed_iUnion_of_finite isClosed_vertexCell
  · exact isClosed_iUnion_of_finite isClosed_tetCell

/-- The boundary of the middle segment comes from the cells. -/
theorem exists_ringCell_of_eq_one [Nontrivial V] (hB : P.IsBanded)
    (c : T.Simplex 1 ⊕ T.Simplex 2) (a : Circle) {t : ℝ} (ht : |t| = 1) :
    ∃ y ∈ ringCell T c ∩ slab T (2 / 5) (1 / 2),
      middleMap P y = sphereTube P.tube (P.comp c) (a, (t : ℂ)) := by
  have hK : IsClosed (middleMap P '' (ringCell T c ∩ slab T (2 / 5) (1 / 2))) :=
    ((isCompact_slab _ _).inter_left (isClosed_ringCell c)).image_of_continuousOn
      (continuousOn_middleMap.mono inter_subset_right) |>.isClosed
  have hcont : Continuous fun ε : ℝ => sphereTube P.tube (P.comp c) (a, ((t * (1 + ε) : ℝ) : ℂ)) :=
    (isOpenEmbedding_sphereTube P.hasTubeFramings.1 (P.comp c)).continuous.comp
      (continuous_const.prodMk (Complex.continuous_ofReal.comp (by fun_prop)))
  have hsub : Ioi (0 : ℝ) ⊆ (fun ε : ℝ => sphereTube P.tube (P.comp c)
      (a, ((t * (1 + ε) : ℝ) : ℂ))) ⁻¹' (middleMap P '' (ringCell T c ∩ slab T (2 / 5) (1 / 2))) :=
    fun ε hε => exists_ringCell_of_one_lt hB c a (t := t * (1 + ε)) (by
      rw [abs_mul, ht, one_mul]
      exact lt_of_lt_of_le (by linarith [mem_Ioi.1 hε]) (le_abs_self _))
  have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact self_mem_Ici
  have h := (hK.preimage hcont).closure_subset_iff.2 hsub h0
  rw [mem_preimage, add_zero, mul_one] at h
  exact h

/-- The handle of a ring as a cylinder, with the tube's coordinates on its side coned over it. -/
theorem exists_ringModel [Nontrivial V] (hB : P.IsBanded) (c : T.Simplex 1 ⊕ T.Simplex 2) :
    ∃ (S : ℂ × ℝ → Space T) (G : C(ℂ × ℝ, ℂ × ℝ)),
      ContinuousOn S (closedBall 0 1) ∧ InjOn S (closedBall 0 1) ∧
      S '' closedBall 0 1 = ringHandle T c ∧
      (∀ v ∈ closedBall 0 1, S v ∈ slab T (2 / 5) (1 / 2) ↔ v ∈ cylinderSide) ∧
      (∀ v ∈ closedBall 0 1, S v ∈ ringCell T c ↔ |v.2| = 1) ∧
      Function.Bijective G ∧ (∀ v, ‖G v‖ = ‖v‖) ∧
      (∀ v, G v ∈ cylinderSide → v ∈ cylinderSide) ∧
      (∀ v ∈ closedBall 0 1, |(G v).2| = 1 ↔ |v.2| = 1) ∧
      ∀ v ∈ cylinderSide, ∃ a : Circle, (a : ℂ) = (G v).1 ∧
        middleMap P (S v) = sphereTube P.tube (P.comp c) (a, ((G v).2 : ℂ)) := by
  obtain ⟨φ, hφc, hφi, hφr⟩ := P.exists_ringParam c
  obtain ⟨S, hS, hSi, hSim, hside, hcell⟩ :
      ∃ S : ℂ × ℝ → Space T, ContinuousOn S (closedBall 0 1) ∧ InjOn S (closedBall 0 1) ∧
        S '' closedBall 0 1 = ringHandle T c ∧
        (∀ v ∈ closedBall 0 1, S v ∈ slab T (2 / 5) (1 / 2) ↔ v ∈ cylinderSide) ∧
        ∀ v ∈ closedBall 0 1, S v ∈ ringCell T c ↔ |v.2| = 1 := by
    rcases c with e | s
    · obtain ⟨S, hS, hSi, hSim, hside, hcell⟩ := exists_edgeCylinder e hφc hφi hφr
      refine ⟨S, hS, hSi, hSim, fun v hv => ?_, fun v hv => mem_iUnion.trans (hcell v hv)⟩
      rw [← hside v hv, mem_lowSet_iff_cutHeight (by norm_num)]
      have hh : (1 : ℝ) / 2 ≤ height (S v) := (mem_highSet_iff_cutHeight (by norm_num) _).1
        ((hSim ▸ mem_image_of_mem S hv : S v ∈ handle T (Sum.inl e)).1)
      exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
    · obtain ⟨S, hS, hSi, hSim, hside, hcell⟩ := exists_triangleCylinder s hφc hφi hφr
      refine ⟨S, hS, hSi, hSim, fun v hv => ?_, fun v hv => mem_iUnion.trans (hcell v hv)⟩
      rw [← hside v hv, mem_highSet_iff_cutHeight (by norm_num)]
      have hh : height (S v) ≤ 2 / 5 := (mem_lowSet_iff_cutHeight (by norm_num) _).1
        ((hSim ▸ mem_image_of_mem S hv : S v ∈ triangleBelow T s).1)
      exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩
  have hball : cylinderSide ⊆ closedBall (0 : ℂ × ℝ) 1 := fun v hv =>
    mem_closedBall_zero_iff.2 (by
      rw [Prod.norm_def, Real.norm_eq_abs]; exact max_le hv.1.le hv.2)
  have hSside : S '' cylinderSide = ringHandle T c ∩ slab T (2 / 5) (1 / 2) := by
    rw [← hSim]
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨mem_image_of_mem S (hball hv), (hside v (hball hv)).2 hv⟩
    · rintro ⟨⟨v, hv, rfl⟩, hs⟩
      exact ⟨v, (hside v hv).1 hs, rfl⟩
  set e := (isOpenEmbedding_sphereTube P.hasTubeFramings.1 (P.comp c)).toOpenPartialHomeomorph
    (sphereTube P.tube (P.comp c))
  let f : ℂ × ℝ → ℂ × ℝ := fun v =>
    (((e.symm (middleMap P (S v))).1 : ℂ), (e.symm (middleMap P (S v))).2.re)
  have hseg : ∀ v ∈ cylinderSide, ∃ p : Circle × ℂ, p.2.im = 0 ∧ |p.2.re| ≤ 1 ∧
      sphereTube P.tube (P.comp c) p = middleMap P (S v) ∧
      f v = ((p.1 : ℂ), p.2.re) := fun v hv => by
    obtain ⟨p, hp, hpe⟩ := (middleMap_image_side hB c).subset
      ⟨S v, hSside ▸ mem_image_of_mem S hv, rfl⟩
    refine ⟨p, hp.1, hp.2, hpe, ?_⟩
    have : e.symm (middleMap P (S v)) = p := by
      rw [← hpe]
      exact e.left_inv (mem_univ p)
    simp only [f, this]
  have hcomp : ContinuousOn (fun v => middleMap P (S v)) cylinderSide :=
    continuousOn_middleMap.comp (hS.mono hball) fun v hv => (hside v (hball hv)).2 hv
  have hfc : ContinuousOn f cylinderSide := by
    have h1 : ContinuousOn (fun v => e.symm (middleMap P (S v))) cylinderSide :=
      e.continuousOn_symm.comp hcomp fun v hv => by
        obtain ⟨p, -, -, hp, -⟩ := hseg v hv
        exact ⟨p, mem_univ p, hp⟩
    exact ((continuous_subtype_val.comp continuous_fst).comp_continuousOn h1).prodMk
      ((Complex.continuous_re.comp continuous_snd).comp_continuousOn h1)
  have hfb : BijOn f cylinderSide cylinderSide := by
    refine ⟨fun v hv => ?_, fun v hv w hw h => ?_, fun w hw => ?_⟩
    · obtain ⟨p, -, h2, -, h4⟩ := hseg v hv
      rw [h4]
      exact ⟨Circle.norm_coe _, h2⟩
    · obtain ⟨p, hp1, -, hp3, hp4⟩ := hseg v hv
      obtain ⟨q, hq1, -, hq3, hq4⟩ := hseg w hw
      rw [hp4, hq4, Prod.mk.injEq] at h
      have hpq : p = q := Prod.ext (Circle.ext h.1) (Complex.ext h.2 (hp1.trans hq1.symm))
      exact hSi (hball hv) (hball hw) (injOn_middleMap ((hside v (hball hv)).2 hv)
        ((hside w (hball hw)).2 hw) (hp3.symm.trans (hpq ▸ hq3)))
    · let a : Circle := ⟨w.1, mem_sphere_zero_iff_norm.2 hw.1⟩
      obtain ⟨x, hx, hxe⟩ := (middleMap_image_side hB c).symm.subset
        ⟨(a, (w.2 : ℂ)), ⟨by simp, by simpa using hw.2⟩, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hSside.symm.subset hx
      obtain ⟨p, -, -, hp3, hp4⟩ := hseg v hv
      obtain ⟨-, rfl⟩ := sphereTube_eq P.hasTubeFramings.1 (hp3.trans hxe)
      exact ⟨v, hv, by rw [hp4]; simp [a]⟩
  have hrims : ∀ v ∈ cylinderSide, |(f v).2| = 1 → |v.2| = 1 := fun v hv h => by
    obtain ⟨p, hp1, -, hp3, hp4⟩ := hseg v hv
    rw [hp4] at h
    obtain ⟨y, hy, hye⟩ := exists_ringCell_of_eq_one hB c p.1 h
    have hp : p = (p.1, (p.2.re : ℂ)) := Prod.ext rfl (Complex.ext (by simp) (by simp [hp1]))
    have hSy : S v = y := injOn_middleMap ((hside v (hball hv)).2 hv) hy.2
      (hp3.symm.trans ((congrArg _ hp).trans hye.symm))
    exact (hcell v (hball hv)).1 (hSy ▸ hy.1)
  obtain ⟨G, hGb, hGn, hGf, hGe⟩ :=
    exists_cylinderExtension hfc hfb fun v hv => abs_snd_eq_one_iff hfc hfb hrims hv
  refine ⟨S, G, hS, hSi, hSim, hside, hcell, hGb, hGn, fun v hv => ?_,
    fun v hv => hGe v (mem_closedBall_zero_iff.1 hv), fun v hv => ?_⟩
  · obtain ⟨u, hu, hfu⟩ := hfb.surjOn hv
    exact hGb.1 ((hGf hu).trans hfu) ▸ hu
  · obtain ⟨p, hp1, -, hp3, hp4⟩ := hseg v hv
    refine ⟨p.1, by rw [hGf hv, hp4], ?_⟩
    rw [hGf hv, hp4, ← hp3]
    exact congrArg _ (Prod.ext rfl (Complex.ext (by simp) (by simp [hp1])))

end Canon.ChainMail

end
