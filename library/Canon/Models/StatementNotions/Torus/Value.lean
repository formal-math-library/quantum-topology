/-
The value of a torus in `gl₂` homology.
-/
import Canon.Lemmas.Lasagna.Twist.Base.FlatCylinder
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Models.StatementNotions.Neck.Removal
import Canon.Models.StatementNotions.Torus.AddClosed
import Canon.Models.StatementNotions.Torus.Band

/-!
# The value of a torus

The round torus of a thick torus off a diagram multiplies its value in `gl₂` homology by two:
cutting the neck leaves a sphere with one dot, twice.

## Main definitions and results

* `StatementNotions.IsWithTorus`: a surface with a further round torus.
* `StatementNotions.of_evaluate_torus`: the value.
-/

open scoped Manifold ContDiff Topology DirectSum RealInnerProductSpace
open Lasagna Lasagna.TubeNeck Set Metric Function Filter

noncomputable section

namespace StatementNotions

open FoldModel (fieldLength fieldLength_pos)

/-- The points of the round tube about the axis. -/
def roundTube : Set Space := {x | x 3 = 0 ∧ x 1 ^ 2 + x 2 ^ 2 = 9 / 25}

/-- The vectors `u`, `v` are a positive basis of the round tube at `x`. -/
def IsTubeBasis (x u v : Space) : Prop := IsBarrelBasis 0 (x - x 0 • axis) u v

/-- The image of two tangent vectors at one point. -/
def pushBasis (q : Space → Space) (x : Space) (p : Space × Space) :
    TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space :=
  (⟨q x, fderiv ℝ q x p.1⟩, ⟨q x, fderiv ℝ q x p.2⟩)

/-- The image of the framing of the round tube. -/
def pushNormal (q : Space → Space) (x : Space) : TangentBundle (𝓡 4) Space :=
  ⟨q x, fderiv ℝ q x (fieldLength • EuclideanSpace.single 3 1)⟩

/-- The surface `S` is the surface `S₁` with the round torus of the thick torus `q`. -/
structure IsWithTorus (q : Space → Space) (S₁ S : Surface (𝓡 4) Space) : Prop where
  /-- The points. -/
  carrier_eq : S.carrier = S₁.carrier ∪ {y | ∃ x, ∃ _ : Unit, x ∈ roundTube ∧ q x = y}
  /-- The positive bases. -/
  frames_eq : S.frames = S₁.frames ∪
    {y | ∃ x p, (x ∈ roundTube ∧ IsTubeBasis x p.1 p.2) ∧ pushBasis q x p = y}
  /-- The framing. -/
  normal_eq : S.normal = S₁.normal ∪ {y | ∃ x, ∃ _ : Unit, x ∈ roundTube ∧ pushNormal q x = y}

/-- In the middle the long barrel is the round tube, with the same positive bases. -/
theorem long_iff_round {x : Space} (h₁ : 4 / 5 ≤ x 0) (h₂ : x 0 ≤ 2 * Real.pi - 4 / 5) :
    (x - Real.pi • axis ∈ barrel longHalf ↔ x ∈ roundTube) ∧
      ∀ u v, IsBarrelBasis longHalf (x - Real.pi • axis) u v ↔ IsTubeBasis x u v := by
  obtain ⟨a0, a1, a2, a3⟩ := axis_apply
  have h : |x 0 - Real.pi| ≤ longHalf := by
    rw [longHalf, abs_le]
    constructor <;> linarith
  refine ⟨?_, fun u v => isBarrelBasis_congr (by simp [a1]) (by simp [a2]) ?_⟩
  · simp only [barrel, roundTube, mem_ofPred_eq, PiLp.sub_apply, PiLp.smul_apply, a0, a1, a2, a3,
      smul_eq_mul, mul_zero, sub_zero, mul_one, profile_of_abs_le longHalf_nonneg h]
  · rw [deriv_profile_eq_zero longHalf_nonneg (by simpa [a0] using h),
      deriv_profile_eq_zero le_rfl (by simp [a0])]

/-- Two vectors at one point in a set of bases of barrels. -/
theorem mem_barrelFrames_iff {l : ℝ} {c x u v : Space} :
    ((⟨x, u⟩ : TangentBundle (𝓡 4) Space), (⟨x, v⟩ : TangentBundle (𝓡 4) Space)) ∈
      barrelFrames l c 1 ↔ x - c ∈ barrel l ∧ IsBarrelBasis l (x - c) u v := by
  constructor
  · rintro ⟨-, y, hy, e, h⟩
    obtain rfl : y = x - c := by
      rw [one_smul] at e
      exact (sub_eq_iff_eq_add'.2 e).symm
    exact ⟨hy, h⟩
  · rintro ⟨hy, h⟩
    exact ⟨rfl, _, hy, by rw [one_smul, add_sub_cancel], h⟩

/-- The image of a set of bases. -/
theorem image_bases (q : Space → Space)
    {P : Set (TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space)}
    (hP : ∀ p ∈ P, p.2.proj = p.1.proj) :
    Prod.map (tangentMap (𝓡 4) (𝓡 4) q) (tangentMap (𝓡 4) (𝓡 4) q) '' P =
      {y | ∃ x p, ((⟨x, p.1⟩ : TangentBundle (𝓡 4) Space), (⟨x, p.2⟩ : TangentBundle (𝓡 4) Space)) ∈
        P ∧ pushBasis q x p = y} := by
  ext y
  constructor
  · rintro ⟨⟨⟨x, u⟩, ⟨x', v⟩⟩, h, rfl⟩
    obtain rfl : x' = x := hP _ h
    exact ⟨_, (u, v), h, by simp only [pushBasis, Prod.map_apply, tangentMap_euclidean_apply]⟩
  · rintro ⟨x, p, h, rfl⟩
    exact ⟨_, h, by simp only [pushBasis, Prod.map_apply, tangentMap_euclidean_apply]⟩

namespace IsThickTorus

variable {q : Space → Space} (hq : IsThickTorus q)
include hq

theorem injective_mfderiv {x : Space} (hx : x ∈ thick) :
    Injective (mfderiv (𝓡 4) (𝓡 4) q x) := by
  obtain ⟨A, hA, -⟩ := hq.preservesAt x hx
  intro u v h
  exact A.injective ((hA u).trans (h.trans (hA v).symm))

theorem periodic_push (w : Space) :
    Periodic (fun x => (⟨q x, fderiv ℝ q x w⟩ : TangentBundle (𝓡 4) Space)) turn := fun x => by
  have h : fderiv ℝ q (x + turn) = fderiv ℝ q x := by
    rw [← fderiv_comp_add_right]
    exact congrArg (fderiv ℝ · x) (funext hq.periodic)
  dsimp only
  rw [h]
  exact congrArg (fun z => (⟨z, fderiv ℝ q x w⟩ : TangentBundle (𝓡 4) Space)) (hq.periodic x)

/-- **The long barrel in a thick torus.** -/
theorem exists_longSurface :
    ∃ Z : Surface (𝓡 4) Space,
      Z.carrier = {y | ∃ x, ∃ _ : Unit, x - Real.pi • axis ∈ barrel longHalf ∧ q x = y} ∧
      Z.boundary = ∅ ∧
      Z.frames = {y | ∃ x p, (x - Real.pi • axis ∈ barrel longHalf ∧
        IsBarrelBasis longHalf (x - Real.pi • axis) p.1 p.2) ∧ pushBasis q x p = y} ∧
      Z.normal = {y | ∃ x, ∃ _ : Unit, x - Real.pi • axis ∈ barrel longHalf ∧
        pushNormal q x = y} := by
  obtain ⟨S, hSc, hSb, hSn, hSf⟩ := exists_barrelSurface longHalf_nonneg (Real.pi • axis) one_pos
    fieldLength_pos.ne'
  have hmem : ∀ x, x ∈ S.carrier ↔ x - Real.pi • axis ∈ barrel longHalf := fun x => by
    rw [hSc]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · exact fun h => ⟨_, h, by simp⟩
  have hwin : S.carrier ⊆ window Real.pi := fun x hx => by
    obtain ⟨h1, h2, h3, -⟩ := long_bounds ((hmem x).1 hx)
    exact ⟨h1, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨Z, hZc, hZb, hZf, hZn⟩ := S.exists_image (f := q) (s := univ) uniqueMDiffOn_univ
    (subset_univ _) hq.contDiff.contMDiff.contMDiffOn ((hq.injOn_window _).mono hwin)
    (fun x hx => by rw [mfderivWithin_univ]; exact hq.injective_mfderiv (hwin hx).1)
  rw [tangentMapWithin_univ] at hZf hZn
  refine ⟨Z, ?_, by rw [hZb, hSb, image_empty], ?_, ?_⟩
  · rw [hZc]
    exact subset_antisymm (fun y ⟨x, hx, e⟩ => ⟨x, (), (hmem x).1 hx, e⟩)
      fun y ⟨x, _, hx, e⟩ => ⟨x, (hmem x).2 hx, e⟩
  · rw [hZf, hSf, image_bases q fun p hp => hp.1]
    simp only [mem_barrelFrames_iff]
  · rw [hZn, hSn, image_image]
    have e : ∀ x, tangentMap (𝓡 4) (𝓡 4) q (⟨x, fieldLength • EuclideanSpace.single 3 1⟩ :
        TangentBundle (𝓡 4) Space) = pushNormal q x := fun x => tangentMap_euclidean_apply _ _
    exact subset_antisymm (fun y ⟨x, hx, h⟩ => ⟨x, (), (hmem x).1 hx, (e x).symm.trans h⟩)
      fun y ⟨x, _, hx, h⟩ => ⟨x, (hmem x).2 hx, (e x).trans h⟩

end IsThickTorus

/-- The model tube is the short part of the round tube. -/
theorem mem_tube_iff {x : Space} :
    (x ∈ tubeSet ↔ x ∈ roundTube ∧ |x 0| ≤ 4 / 5) ∧
      ∀ u v : Space,
        ((⟨x, u⟩ : TangentBundle (𝓡 4) Space), (⟨x, v⟩ : TangentBundle (𝓡 4) Space)) ∈
        tubeFrames ↔ (x ∈ roundTube ∧ IsTubeBasis x u v) ∧ |x 0| ≤ 4 / 5 := by
  obtain ⟨a0, a1, a2, a3⟩ := axis_apply
  have h : |x 0| ≤ 4 / 5 → (x ∈ barrel (4 / 5) ↔ x ∈ roundTube) := fun h => by
    simp only [barrel, roundTube, mem_ofPred_eq, profile_of_abs_le (by norm_num) h]
  refine ⟨and_congr_left h, fun u v => ?_⟩
  show _ ∧ |x 0| ≤ 4 / 5 ↔ _
  rw [mem_barrelFrames_iff, sub_zero]
  refine and_congr_left fun h' => and_congr (h h') (isBarrelBasis_congr (by simp [a1])
    (by simp [a2]) ?_)
  rw [deriv_profile_eq_zero (by norm_num) h', deriv_profile_eq_zero le_rfl (by simp [a0])]

/-- The model discs are the ends of the long barrel. -/
theorem mem_discs_iff {x : Space} :
    (x ∈ discsSet ↔ (x - Real.pi • axis ∈ barrel longHalf ∨
      x + turn - Real.pi • axis ∈ barrel longHalf) ∧ |x 0| ≤ 4 / 5) ∧
      ∀ u v : Space,
        ((⟨x, u⟩ : TangentBundle (𝓡 4) Space), (⟨x, v⟩ : TangentBundle (𝓡 4) Space)) ∈
        discsFrames ↔ ((x - Real.pi • axis ∈ barrel longHalf ∧
            IsBarrelBasis longHalf (x - Real.pi • axis) u v) ∨
          x + turn - Real.pi • axis ∈ barrel longHalf ∧
            IsBarrelBasis longHalf (x + turn - Real.pi • axis) u v) ∧ |x 0| ≤ 4 / 5 := by
  have e₁ : x - Real.pi • axis = x - (sideSign true * Real.pi) • axis := by simp [sideSign]
  have e₂ : x + turn - Real.pi • axis = x - (sideSign false * Real.pi) • axis := by
    rw [turn, show sideSign false = -1 by simp [sideSign]]
    module
  have h : ∀ b, |x 0| ≤ 4 / 5 → sideSign b * x 0 ≤ 4 / 5 := fun b h => by
    have := abs_le.1 h
    rcases sideSign_cases b with hb | hb <;> rw [hb] <;> linarith
  rw [e₁, e₂]
  refine ⟨and_congr_left fun h' => ?_, fun u v => and_congr_left fun h' => ?_⟩
  · rw [(long_iff (h _ h')).1, (long_iff (h _ h')).1, Bool.exists_bool, or_comm]
  · rw [(long_iff (h _ h')).1, (long_iff (h _ h')).1, (long_iff (h _ h')).2, (long_iff (h _ h')).2,
      Bool.exists_bool, or_comm, mem_barrelFrames_iff, mem_barrelFrames_iff, mem_sideBarrel_iff,
      mem_sideBarrel_iff]

/-- The image of the framing of a model. -/
theorem image_neckNormal (q : Space → Space) (S : Set Space) :
    tangentMap (𝓡 4) (𝓡 4) q '' neckNormal S =
      {y | ∃ x, ∃ _ : Unit, x ∈ S ∧ pushNormal q x = y} := by
  have e : ∀ x, tangentMap (𝓡 4) (𝓡 4) q (⟨x, fieldLength • EuclideanSpace.single 3 1⟩ :
      TangentBundle (𝓡 4) Space) = pushNormal q x := fun x => tangentMap_euclidean_apply _ _
  rw [neckNormal, image_image]
  exact subset_antisymm (fun y ⟨x, hx, h⟩ => ⟨x, (), hx, (e x).symm.trans h⟩)
    fun y ⟨x, _, hx, h⟩ => ⟨x, hx, (e x).trans h⟩

variable {k : Type} [Field k] {A : Theory.{0} k 2} {ι : Type} [Fintype ι]
  [LinearOrder ι] {L : ι → SphereLink} {K : SphereLink}

/-- **A torus has the value two.** -/
theorem of_evaluate_torus (hA : A.HasUnlinkValues) {q : Space → Space} (hq : IsThickTorus q)
    {D₁ D : Diagram L K} (hqb : q '' thick ⊆ ball 0 1)
    (hqD : Disjoint D₁.surface.carrier (q '' thick))
    (hqi : ∀ i, Disjoint (D₁.ball i).image (q '' thick))
    (hball : ∀ i, EqOn (D.ball i).toFun (D₁.ball i).toFun (closedBall 0 1))
    (hD : IsWithTorus q D₁.surface D.surface) (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun p => A.space K p) (D.surface.degree 2 d) (A.evaluate D d v) =
      (2 : k) • DirectSum.of (fun p => A.space K p) (D₁.surface.degree 2 d)
        (A.evaluate D₁ d v) := by
  have hπ := Real.pi_gt_three
  obtain ⟨x, hx⟩ := hA.exists_isDot
  obtain ⟨Z, hZc, hZb, hZf, hZn⟩ := hq.exists_longSurface
  have hZsub : Z.carrier ⊆ q '' thick := by
    rw [hZc]
    rintro _ ⟨x, -, hx, rfl⟩
    exact mem_image_of_mem q (long_bounds hx).1
  obtain ⟨D₀, h₀b, h₀c, h₀bd, h₀f, h₀n⟩ := exists_addClosed D₁ Z hZb (hZsub.trans hqb)
    (fun i => (hqi i).symm.mono_left hZsub) (hqD.mono_right hZsub)
  -- the ball of the neck
  have hst : Ball.standard.image = closedBall (0 : Space) 1 := image_id _
  obtain ⟨b, hb⟩ := hq.exists_ball 0 Ball.standard (by
    rw [hst]
    intro y hy
    refine ⟨closedBall_subset_thick hy, ?_⟩
    have h1 := norm_sq_space y
    have h2 := mem_closedBall_zero_iff.1 hy
    rw [sub_zero]
    refine (abs_le_of_sq_le_sq ?_ zero_le_one).trans_lt (by linarith)
    nlinarith [norm_nonneg y, sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)])
  replace hb : b.toFun = q := hb
  have hbi : b.image = q '' closedBall 0 1 := by rw [Ball.image, hb]
  have hbt : b.image ⊆ q '' thick := hbi ▸ image_mono closedBall_subset_thick
  -- the torus and the barrel inside and outside of it
  have hturn : ∀ y : Space, (y + turn) 1 = y 1 ∧ (y + turn) 2 = y 2 ∧ (y + turn) 3 = y 3 ∧
      y + turn - (y + turn) 0 • axis = y - y 0 • axis := fun y => by
    obtain ⟨t0, t1, t2, t3⟩ := turn_apply
    refine ⟨by simp [t1], by simp [t2], by simp [t3], ?_⟩
    rw [PiLp.add_apply, t0, turn]
    module
  have hround : Periodic (· ∈ roundTube) turn := fun y => by
    obtain ⟨t1, t2, t3, -⟩ := hturn y
    simp only [roundTube, mem_ofPred_eq, t1, t2, t3]
  obtain ⟨fc₁, fc₂, fc₃⟩ := hq.fold (V := Unit) (F := fun x _ => q x) (pr := id)
    (S₁ := D₁.surface.carrier) (R := fun x _ => x ∈ roundTube)
    (B := fun x _ => x - Real.pi • axis ∈ barrel longHalf) (fun _ _ => rfl)
    (fun _ => hq.periodic) (fun y hy h => disjoint_left.1 hqD hy h) (fun _ _ h => h)
    (fun _ => hround) (fun _ _ h => h) fun _ _ h1 h2 => (long_iff_round h1 h2).1
  obtain ⟨ff₁, ff₂, ff₃⟩ := hq.fold (V := Space × Space) (F := pushBasis q)
    (pr := fun y => y.1.proj)
    (S₁ := D₁.surface.frames) (R := fun x p => x ∈ roundTube ∧ IsTubeBasis x p.1 p.2)
    (B := fun x p => x - Real.pi • axis ∈ barrel longHalf ∧
      IsBarrelBasis longHalf (x - Real.pi • axis) p.1 p.2) (fun _ _ => rfl)
    (fun p y => Prod.ext (hq.periodic_push p.1 y) (hq.periodic_push p.2 y))
    (fun y hy h => disjoint_left.1 hqD (D₁.surface.proj_mem_carrier_of_mem_frames hy).1 h)
    (fun _ _ h => h.1)
    (fun p y => by simp only [IsTubeBasis, (hturn y).2.2.2, hround y]) (fun _ _ h => h.1)
    fun _ _ h1 h2 => and_congr (long_iff_round h1 h2).1 ((long_iff_round h1 h2).2 _ _)
  obtain ⟨fn₁, fn₂, fn₃⟩ := hq.fold (V := Unit) (F := fun x _ => pushNormal q x)
    (pr := fun y => y.proj)
    (S₁ := D₁.surface.normal) (R := fun x _ => x ∈ roundTube)
    (B := fun x _ => x - Real.pi • axis ∈ barrel longHalf) (fun _ _ => rfl)
    (fun _ => hq.periodic_push _)
    (fun y hy h => disjoint_left.1 hqD (D₁.surface.proj_mem_carrier_of_mem_normal hy) h)
    (fun _ _ h => h) (fun _ => hround) (fun _ _ h => h) fun _ _ h1 h2 => (long_iff_round h1 h2).1
  have hball' : ∀ i, (D.ball i).image = (D₁.ball i).image := fun i => (hball i).image_eq
  obtain ⟨W, S, O, hW, hS, hinsW, hinsS, hOb⟩ := exists_insertions_of_ball D D₀ b (hbt.trans hqb)
    (fun i => hball' i ▸ (hqi i).mono_right hbt) (fun i => h₀b ▸ (hball i).symm)
    (by
      rw [hD.carrier_eq, hbi, hb]
      refine fc₁.trans (subset_antisymm ?_ ?_)
      · rintro _ ⟨x, -, h1, h2, rfl⟩
        exact mem_image_of_mem q (mem_tube_iff.1.2 ⟨h1, h2⟩)
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨h1, h2⟩ := mem_tube_iff.1.1 hx
        exact ⟨x, (), h1, h2, rfl⟩)
    (by
      rw [hD.frames_eq, hbi, hb, image_bases q fun p hp => hp.1.1]
      refine ff₁.trans (subset_antisymm ?_ ?_)
      · rintro _ ⟨x, p, h1, h2, rfl⟩
        exact ⟨x, p, (mem_tube_iff.2 _ _).2 ⟨h1, h2⟩, rfl⟩
      · rintro _ ⟨x, p, hx, rfl⟩
        obtain ⟨h1, h2⟩ := (mem_tube_iff.2 _ _).1 hx
        exact ⟨x, p, h1, h2, rfl⟩)
    (by
      rw [hD.normal_eq, hbi, hb, image_neckNormal]
      refine fn₁.trans (subset_antisymm ?_ ?_)
      · rintro _ ⟨x, -, h1, h2, rfl⟩
        exact ⟨x, (), mem_tube_iff.1.2 ⟨h1, h2⟩, rfl⟩
      · rintro _ ⟨x, -, hx, rfl⟩
        obtain ⟨h1, h2⟩ := mem_tube_iff.1.1 hx
        exact ⟨x, (), h1, h2, rfl⟩)
    (by
      rw [h₀c, hZc, hbi, hb]
      refine fc₂.trans (subset_antisymm ?_ ?_)
      · rintro _ ⟨x, -, h1, h2, rfl⟩
        exact mem_image_of_mem q (mem_discs_iff.1.2 ⟨h1, h2⟩)
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨h1, h2⟩ := mem_discs_iff.1.1 hx
        exact ⟨x, (), h1, h2, rfl⟩)
    (by
      rw [h₀f, hZf, hbi, hb, image_bases q fun p hp => hp.1.elim fun _ h => h.1]
      refine ff₂.trans (subset_antisymm ?_ ?_)
      · rintro _ ⟨x, p, h1, h2, rfl⟩
        exact ⟨x, p, (mem_discs_iff.2 _ _).2 ⟨h1, h2⟩, rfl⟩
      · rintro _ ⟨x, p, hx, rfl⟩
        obtain ⟨h1, h2⟩ := (mem_discs_iff.2 _ _).1 hx
        exact ⟨x, p, h1, h2, rfl⟩)
    (by
      rw [h₀n, hZn, hbi, hb, image_neckNormal]
      refine fn₂.trans (subset_antisymm ?_ ?_)
      · rintro _ ⟨x, -, h1, h2, rfl⟩
        exact ⟨x, (), mem_discs_iff.1.2 ⟨h1, h2⟩, rfl⟩
      · rintro _ ⟨x, -, hx, rfl⟩
        obtain ⟨h1, h2⟩ := mem_discs_iff.1.1 hx
        exact ⟨x, (), h1, h2, rfl⟩)
    (by rw [hD.carrier_eq, h₀c, hZc, hb]; exact fc₃)
    (by rw [hD.frames_eq, h₀f, hZf, hb]; exact ff₃)
    (by rw [hD.normal_eq, h₀n, hZn, hb]; exact fn₃)
  -- the ball of the barrel
  have hl := longHalf_nonneg
  have hlπ : longHalf = Real.pi - 4 / 5 := rfl
  set R := Real.pi - 1 / 5 with hR
  have hR0 : 0 < R := by linarith
  have hB : (Ball.affine (Real.pi • axis) R hR0).image ⊆ window Real.pi := by
    rw [Ball.image_affine]
    intro y hy
    have h1 := norm_sq_space (y - Real.pi • axis)
    have h2 := mem_closedBall_iff_norm.1 hy
    obtain ⟨a0, a1, a2, a3⟩ := axis_apply
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, a0, a1, a2, a3, mul_zero, sub_zero,
      mul_one] at h1
    have h4 := Real.pi_lt_d2
    have h5 : ‖y - Real.pi • axis‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    refine ⟨?_, ?_⟩
    · show y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 < 9
      nlinarith [sq_nonneg (y 0 - Real.pi)]
    · refine (abs_le_of_sq_le_sq ?_ hR0.le).trans_lt (by linarith)
      nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  obtain ⟨β, hβ⟩ := hq.exists_ball Real.pi _ hB
  have hβt : β.image ⊆ q '' thick := by
    rw [Ball.image, hβ, image_comp]
    exact image_mono fun y hy => (hB hy).1
  replace hβ : ∀ y, β.toFun (R⁻¹ • y) = q (Real.pi • axis + y) := fun y =>
    (congrFun hβ _).trans (congrArg (fun z => q (Real.pi • axis + z)) (smul_inv_smul₀ hR0.ne' y))
  have hsmall : R⁻¹ ^ 2 * ((longHalf + 1 / 2) ^ 2 + 9 / 25) < 1 := by
    rw [inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one, hlπ]
    nlinarith
  have hZβ : Z.carrier = β.toFun '' ((fun x => R⁻¹ • x) '' barrel longHalf) := by
    rw [hZc, image_image]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨y, -, hy, rfl⟩
      exact ⟨_, hy, (hβ _).trans (by rw [add_sub_cancel])⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨Real.pi • axis + y, (), by simpa using hy, (hβ y).symm⟩
  have hZin : Z.carrier ⊆ β.toFun '' ball 0 1 := by
    rw [hZβ]
    refine image_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    have h := norm_sq_le_of_mem_hyperBarrel hl ((barrel_eq longHalf).subset hy).1
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (pow_lt_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_lt hsmall
  have hβ₁ : Disjoint D₁.surface.carrier (β.toFun '' ball 0 1) :=
    hqD.mono_right ((image_mono ball_subset_closedBall).trans hβt)
  -- the meridian of the barrel
  set μ : ℝ → Space := fun t => !₂[t, √(profile longHalf (t - Real.pi)), 0, 0] with hμ
  have hμc : Continuous μ := by
    have h := (contDiff_profile longHalf).continuous
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hμm : ∀ t ∈ Icc (3 / 10) (2 * Real.pi - 3 / 10), μ t - Real.pi • axis ∈ barrel longHalf := by
    intro t ht
    obtain ⟨a0, a1, a2, a3⟩ := axis_apply
    have h : 0 ≤ profile longHalf (t - Real.pi) := by
      have h1 : |t - Real.pi| ≤ longHalf + 1 / 2 := by
        rw [hlπ, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      rcases h1.lt_or_eq with h1 | h1
      exacts [(profile_pos hl h1).le, (profile_end hl h1).ge]
    refine ⟨by simp [hμ, a3], ?_⟩
    simp [hμ, a0, a1, a2, Real.sq_sqrt h]
  have hμZ : ∀ t ∈ Icc (3 / 10) (2 * Real.pi - 3 / 10), q (μ t) ∈ Z.carrier := fun t ht => by
    rw [hZc]
    exact ⟨_, (), hμm t ht, rfl⟩
  have hμt : μ (3 / 10) = tipPoint true ∧ μ (2 * Real.pi - 3 / 10) = tipPoint false + turn := by
    obtain ⟨a0, a1, a2, a3⟩ := axis_apply
    obtain ⟨t0, t1, t2, t3⟩ := turn_apply
    have h1 : profile longHalf (3 / 10 - Real.pi) = 0 := profile_end hl (by
      rw [abs_of_neg (by linarith), hlπ]; ring)
    have h2 : profile longHalf (2 * Real.pi - 3 / 10 - Real.pi) = 0 := profile_end hl (by
      rw [abs_of_pos (by linarith), hlπ]; ring)
    constructor <;> ext i <;>
      fin_cases i <;> simp [hμ, tipPoint, sideSign, a0, a1, a2, a3, t0, t1, t2, t3, h1, h2]
    ring
  have hbd : ∀ y ∈ Z.carrier, y ∉ D₀.surface.boundary := fun y hy h => by
    rw [h₀bd] at h
    exact disjoint_left.1 hqD (D₁.surface.isClosed_carrier_and_boundary_subset.2 h) (hZsub hy)
  have hI : (3 / 10 : ℝ) ≤ 2 * Real.pi - 3 / 10 := by linarith
  have htip : q (tipPoint true) ∈ Z.carrier := hμt.1 ▸ hμZ _ ⟨le_rfl, hI⟩
  obtain ⟨G, hG, hGO, hG0, -⟩ := D₀.exists_isDottedOn (h₀c ▸ .inr htip) (hbd _ htip)
    β.isOpen_image_ball (hZin htip)
  have h2 := of_evaluate_tube_of_isPreconnected hA hx hW hS hinsW hinsS hG
    (isPreconnected_Icc.image _ (hq.contDiff.continuous.comp hμc).continuousOn)
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨h₀c ▸ .inr (hμZ t ht), hbd _ (hμZ t ht)⟩)
    ⟨_, ⟨le_rfl, hI⟩, (congrArg q hμt.1).trans hG0.symm⟩
    (fun b' => by
      rw [hOb, hb]
      cases b'
      · exact ⟨_, ⟨hI, le_rfl⟩, (congrArg q hμt.2).trans (hq.periodic _)⟩
      · exact ⟨_, ⟨le_rfl, hI⟩, congrArg q hμt.1⟩) d v
  refine h2.trans (congrArg ((2 : k) • ·) (of_evaluate_dotted_barrel hA hx hl (inv_pos.2 hR0) hsmall
    (hβt.trans hqb) (fun i _ _ => by rw [h₀b]) (fun i => (hqi i).mono_right hβt) ?_ ?_ ?_ ?_ hG hGO
    d v))
  · rw [← hZβ, h₀c, union_inter_distrib_right, (hqD.mono_right hβt).inter_eq, empty_union]
    exact inter_eq_left.2 (hZin.trans (image_mono ball_subset_closedBall))
  · rw [h₀c, union_sdiff_distrib, hβ₁.sdiff_eq_left, sdiff_eq_empty.2 hZin, union_empty]
  · rw [h₀f]
    refine subset_antisymm (fun p hp => ⟨.inl hp, fun h => disjoint_left.1 hβ₁
      (D₁.surface.proj_mem_carrier_of_mem_frames hp).1 h⟩) ?_
    rintro p ⟨hp | hp, h⟩
    exacts [hp, absurd (hZin (Z.proj_mem_carrier_of_mem_frames hp).1) h]
  · rw [h₀n]
    refine subset_antisymm (fun p hp => ⟨.inl hp, fun h => disjoint_left.1 hβ₁
      (D₁.surface.proj_mem_carrier_of_mem_normal hp) h⟩) ?_
    rintro p ⟨hp | hp, h⟩
    exacts [hp, absurd (hZin (Z.proj_mem_carrier_of_mem_normal hp)) h]

end StatementNotions

end
