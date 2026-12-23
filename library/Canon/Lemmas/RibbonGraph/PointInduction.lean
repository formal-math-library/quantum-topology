/-
Every object of the category of ribbon diagrams over the square is isomorphic to a juxtaposition
of single points at the centre of the square (Cooke, Excision of skein categories and
factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.MonoidalStructure
import Canon.Lemmas.RibbonGraph.MovingIso

/-!
# Induction on the points of an object

An object of the category of ribbon diagrams over the square is a finite set of framed points.
Moving a lowest point straight to the centre of the lower half of the square, with its framing
turned to the first coordinate direction, and the other points into the upper half, gives an
isomorphism from the object to the juxtaposition of a single point at the centre and the object
without that point. Hence a property of objects that holds for the empty object, passes to
isomorphic objects and passes from `B` to the juxtaposition of a centre point and `B`, holds for
all objects.

## Main results

* `RibbonGraphB.RibbonCat.exists_movingPoints_point_tensor_erase`,
  `RibbonGraphB.RibbonCat.exists_iso_point_tensor_erase`: the isomorphism that splits off a
  lowest point, given by moving points.
* `RibbonGraphB.RibbonCat.induction_points`: the induction principle.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace RibbonGraphB

namespace MovingPoints

variable {C : Type u} {ι : Type w}

/-- Running a family of moving points backwards twice gives the family back. -/
theorem rev_rev (W : MovingPoints ι C) : W.rev.rev = W := by
  obtain ⟨pos, frame, colour, dir, h1, h2, h3, h4, h5, h6⟩ := W
  simp only [rev, sub_sub_cancel]

end MovingPoints

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A boundary without one of its points. -/
def Boundary.erase (A : Boundary C) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : Boundary C where
  pts := A.pts \ {a}
  finite := A.finite.subset sdiff_subset
  mem_openSquare b hb := A.mem_openSquare b hb.1
  framing_ne_zero b hb := A.framing_ne_zero b hb.1
  position_injective b hb b' hb' h := A.position_injective b hb.1 b' hb'.1 h

/-! ### The data of the splitting -/

open Classical in
/-- The place to which a point `a` of an object is moved when the point `a₀` is split off: the
centre of the lower half of the square for `a₀` itself, and the image of `a` in the upper half
otherwise. -/
def splitTarget (a₀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : ℝ × ℝ :=
  if a = a₀ then (1 / 2, 1 / 4) else (a.1.1, 1 / 2 + a.1.2 / 2)

open Classical in
/-- The framing vector through which the framing of a point `a` passes when the point `a₀` is
split off: for `a₀` itself the first coordinate direction, or the second one when the framing
of `a₀` is opposite to the first; the framing of `a` otherwise. -/
def splitMid (a₀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : ℝ × ℝ :=
  if a = a₀ then (if a.2.1.2 = 0 ∧ a.2.1.1 < 0 then (0, 1) else (1, 0)) else a.2.1

open Classical in
/-- The framing vector of a point `a` after the point `a₀` is split off: the first coordinate
direction for `a₀` itself, and the framing of `a` moved into the upper half otherwise. -/
def splitFrame (a₀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : ℝ × ℝ :=
  if a = a₀ then (1, 0) else (a.2.1.1, a.2.1.2 / 2)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of the points after the splitting lie in the open square. -/
theorem splitTarget_mem {a₀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a.1 ∈ openSquare) :
    splitTarget a₀ a ∈ openSquare := by
  unfold splitTarget
  simp only [openSquare, mem_prod, mem_Ioo] at ha
  split_ifs
  · simp only [openSquare, mem_prod, mem_Ioo]
    norm_num
  · simp only [openSquare, mem_prod, mem_Ioo]
    exact ⟨ha.1, by linarith [ha.2.1], by linarith [ha.2.2]⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of an object do not meet while a lowest point is split off. -/
theorem splitTarget_injective (A : Boundary C) {a₀ : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (hmin : ∀ b ∈ A.pts, a₀.1.2 ≤ b.1.2) {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts)
    (hb : b ∈ A.pts) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (1 - t) • a.1 + t • splitTarget a₀ a = (1 - t) • b.1 + t • splitTarget a₀ b) :
    a = b := by
  have key : ∀ {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}, a ∈ A.pts → b ∈ A.pts → a = a₀ → b ≠ a₀ →
      (1 - t) • a.1 + t • splitTarget a₀ a = (1 - t) • b.1 + t • splitTarget a₀ b → a = b := by
    intro a b ha hb haa hba h
    have h2 := congrArg Prod.snd h
    simp only [splitTarget, if_pos haa, if_neg hba, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at h2
    have hy := (A.mem_openSquare b hb).2.1
    have hle := hmin b hb
    rw [← haa] at hle
    have h3 : t * (1 / 4 + b.1.2 / 2) ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hle)]
    have ht0 : t = 0 := by
      by_contra hne
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
      nlinarith [mul_pos htpos (by linarith : (0 : ℝ) < 1 / 4 + b.1.2 / 2)]
    subst ht0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h
    exact A.position_injective a ha b hb h
  by_cases haa : a = a₀
  · by_cases hba : b = a₀
    · rw [haa, hba]
    · exact key ha hb haa hba h
  · by_cases hba : b = a₀
    · exact (key hb ha hba haa h.symm).symm
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [splitTarget, if_neg haa, if_neg hba, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul] at h1 h2
      have hx : a.1.1 = b.1.1 := by linear_combination h1
      have hy' : (a.1.2 - b.1.2) * (1 - t / 2) = 0 := by linear_combination h2
      have hy : a.1.2 = b.1.2 :=
        sub_eq_zero.1 ((mul_eq_zero.1 hy').resolve_right (by linarith [ht.2]))
      exact A.position_injective a ha b hb (Prod.ext hx hy)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The first segment of framing vectors of the splitting avoids the zero vector. -/
theorem splitMid_ne_zero {a₀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a.2.1 ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • a.2.1 + t • splitMid a₀ a ≠ 0 := by
  unfold splitMid
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  split_ifs at h1 h2 with haa hv
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero,
      add_zero, mul_one, Prod.fst_zero, Prod.snd_zero, hv.1] at h1 h2
    have ht0 : t = 0 := by linarith
    subst ht0
    linarith [hv.2]
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero,
      add_zero, mul_one, Prod.fst_zero, Prod.snd_zero] at h1 h2
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · norm_num at h1
    · have hv2 : a.2.1.2 = 0 := (mul_eq_zero.1 h2).resolve_left (by linarith)
      refine hv ⟨hv2, ?_⟩
      by_contra hneg
      have hv1 : 0 ≤ a.2.1.1 := not_lt.1 hneg
      have hp := mul_nonneg (sub_nonneg.2 ht.2) hv1
      have ht0 : t = 0 := by linarith [ht.1]
      subst ht0
      exact ha (Prod.ext (by simpa using h1) hv2)
  · rw [if_neg haa, ← add_smul] at h
    simp only [sub_add_cancel, one_smul] at h
    exact ha h

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The second segment of framing vectors of the splitting avoids the zero vector. -/
theorem splitFrame_ne_zero {a₀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a.2.1 ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • splitMid a₀ a + t • splitFrame a₀ a ≠ 0 := by
  unfold splitMid splitFrame
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  split_ifs at h1 h2 with haa hv
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero,
      add_zero, mul_one, zero_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
    linarith
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero,
      add_zero, mul_one, Prod.fst_zero, Prod.snd_zero] at h1 h2
    linarith
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hv1 : a.2.1.1 = 0 := by linear_combination h1
    have hv2' : a.2.1.2 * (1 - t / 2) = 0 := by linear_combination h2
    have hv2 : a.2.1.2 = 0 := (mul_eq_zero.1 hv2').resolve_right (by linarith [ht.2])
    exact ha (Prod.ext hv1 hv2)

namespace RibbonCat

variable (k : Type w) [CommRing k]

/-- **Splitting off a lowest point, by moving points.** Let `a₀` be a point of the object `A`
whose second coordinate is the least, and let `P` be the object with the single point at the
centre of the square, framed by the first coordinate direction, with the colour and the
direction of `a₀`. Then there are a family of moving points and two diagrams, from `A` to the
juxtaposition of `P` and of `A` without `a₀` and back, whose figures are swept out by the
family and by the family run backwards, and the two composites of their morphisms are
identities. -/
theorem exists_movingPoints_point_tensor_erase (A : Boundary C)
    {a₀ : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha₀ : a₀ ∈ A.pts) (hmin : ∀ b ∈ A.pts, a₀.1.2 ≤ b.1.2)
    {P : Boundary C} (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), a₀.2.2.1, a₀.2.2.2)}) :
    ∃ (W : MovingPoints ↥A.pts C) (E : Diagram A (P.tensor (A.erase a₀)))
      (E' : Diagram (P.tensor (A.erase a₀)) A), E.figure = W.figure ∧ E'.figure = W.rev.figure ∧
      stackHom k (E.toHom k) (E'.toHom k) = idHom k A ∧
      stackHom k (E'.toHom k) (E.toHom k) = idHom k (P.tensor (A.erase a₀)) := by
  have : Finite ↥A.pts := A.finite.to_subtype
  let W : MovingPoints ↥A.pts C := MovingPoints.ofSegments
    (fun i => i.1.1) (fun i => splitTarget a₀ i.1) (fun i => i.1.2.1) (fun i => splitMid a₀ i.1)
    (fun i => splitFrame a₀ i.1) (fun i => i.1.2.2.1) (fun i => i.1.2.2.2)
    (fun i => A.mem_openSquare i.1 i.2) (fun i => splitTarget_mem (A.mem_openSquare i.1 i.2))
    (fun i j t ht h => Subtype.ext (splitTarget_injective A hmin i.2 j.2 ht h))
    (fun i t ht => splitMid_ne_zero (A.framing_ne_zero i.1 i.2) ht)
    (fun i t ht => splitFrame_ne_zero (A.framing_ne_zero i.1 i.2) ht)
  have hX : A.pts = (W.boundary 0).pts := by
    rw [MovingPoints.boundary_ofSegments_zero]
    exact Subtype.range_coe.symm
  have hY : (P.tensor (A.erase a₀)).pts = (W.boundary 1).pts := by
    rw [MovingPoints.boundary_ofSegments_one]
    ext z
    simp only [Boundary.tensor, Boundary.erase, hP, image_singleton, mem_union,
      mem_singleton_iff, mem_image, mem_sdiff, mem_range, Subtype.exists, exists_prop]
    constructor
    · rintro (rfl | ⟨a, ⟨ha, hne⟩, rfl⟩)
      · refine ⟨a₀, ha₀, ?_⟩
        simp only [splitTarget, splitFrame, if_true, Boundary.movePt, Block.lHalf,
          Block.app_rect, Block.lin_rect]
        norm_num
      · refine ⟨a, ha, ?_⟩
        simp only [splitTarget, splitFrame, if_neg hne, Boundary.movePt, Block.rHalf,
          Block.app_rect, Block.lin_rect]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl) <;> simp <;> ring
    · rintro ⟨a, ha, rfl⟩
      by_cases hne : a = a₀
      · left
        subst hne
        simp only [splitTarget, splitFrame, if_true, Boundary.movePt, Block.lHalf,
          Block.app_rect, Block.lin_rect]
        norm_num
      · right
        refine ⟨a, ⟨ha, hne⟩, ?_⟩
        simp only [splitTarget, splitFrame, if_neg hne, Boundary.movePt, Block.rHalf,
          Block.app_rect, Block.lin_rect]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl) <;> simp <;> ring
  have hY' : (P.tensor (A.erase a₀)).pts = (W.rev.boundary 0).pts :=
    hY.trans W.boundary_rev_zero.symm
  have hX' : A.pts = (W.rev.boundary 1).pts := hX.trans W.boundary_rev_one.symm
  obtain ⟨E, hE⟩ := W.exists_diagram A (P.tensor (A.erase a₀)) hX hY
  obtain ⟨E', hE'⟩ := W.rev.exists_diagram (P.tensor (A.erase a₀)) A hY' hX'
  refine ⟨W, E, E', hE, hE', W.stackHom_toHom_rev k hX hE hE',
    W.rev.stackHom_toHom_rev k hY' hE' ?_⟩
  rw [W.rev_rev]
  exact hE

/-- **Splitting off a lowest point.** Let `a₀` be a point of the object `A` whose second
coordinate is the least, and let `P` be the object with the single point at the centre of the
square, framed by the first coordinate direction, with the colour and the direction of `a₀`.
Then `A` is isomorphic to the juxtaposition of `P` and of `A` without `a₀`: there are
morphisms in both directions whose two composites are identities. -/
theorem exists_iso_point_tensor_erase (A : Boundary C) {a₀ : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha₀ : a₀ ∈ A.pts) (hmin : ∀ b ∈ A.pts, a₀.1.2 ≤ b.1.2) {P : Boundary C}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), a₀.2.2.1, a₀.2.2.2)}) :
    ∃ (f : RibbonCat.Hom k A (P.tensor (A.erase a₀)))
      (g : RibbonCat.Hom k (P.tensor (A.erase a₀)) A),
      stackHom k f g = idHom k A ∧ stackHom k g f = idHom k (P.tensor (A.erase a₀)) := by
  obtain ⟨-, E, E', -, -, h, h'⟩ := exists_movingPoints_point_tensor_erase k A ha₀ hmin hP
  exact ⟨E.toHom k, E'.toHom k, h, h'⟩

/-- **Induction on the points of an object.** A property of the objects of the category of
ribbon diagrams over the square holds for every object as soon as it holds for the empty
object, passes from an object `B` to the juxtaposition of `B` with an object that has a single
point, at the centre of the square and framed by the first coordinate direction, on its left,
and passes to isomorphic objects. -/
theorem induction_points {motive : RibbonCat k C → Prop}
    (empty : motive (Boundary.empty : Boundary C))
    (tensor : ∀ (P B : Boundary C) (X : C) (d : Bool),
      P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)} → motive B → motive (P.tensor B))
    (iso : ∀ A B : RibbonCat k C, Nonempty (A ≅ B) → motive A → motive B)
    (A : RibbonCat k C) : motive A := by
  suffices h : ∀ (n : ℕ) (A : Boundary C), A.pts.ncard = n → motive A from h _ A rfl
  intro n
  induction n with
  | zero =>
    intro A hA
    have h0 : A = Boundary.empty :=
      Boundary.eq_of_pts_eq ((Set.ncard_eq_zero A.finite).1 hA)
    rw [h0]
    exact empty
  | succ n ih =>
    intro A hA
    have hne : A.pts.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨a₀, ha₀, hmin⟩ := Set.exists_min_image A.pts (fun a => a.1.2) A.finite hne
    obtain ⟨f, g, hfg, hgf⟩ := exists_iso_point_tensor_erase k A ha₀ hmin
      (P := Boundary.point (1 / 2, 1 / 2) (by simp only [openSquare, mem_prod, mem_Ioo]; norm_num)
        a₀.2.2.1 a₀.2.2.2) rfl
    have hB : motive (A.erase a₀) := ih _ (by
      show (A.pts \ {a₀}).ncard = n
      rw [Set.ncard_sdiff_singleton_of_mem ha₀, hA]
      rfl)
    exact iso _ A ⟨⟨g, f, hgf, hfg⟩⟩ (tensor _ _ _ _ rfl hB)

end RibbonCat

end RibbonGraphB

end
