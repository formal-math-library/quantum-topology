/-
The classes of the loops at the top end of a slit of a middle level.
-/
import Canon.Lemmas.FundamentalGroup.CutCocycle
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StripChange
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.TwistWord
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwistValue

/-!
# Loops at the top end of a slit

The points of the edges of the strips at the heights `a - 1/4` lie over one point of the middle
level, the top end of the slits. A cocycle gives a homomorphism on the fundamental group of the
quarters, and after one conjugation the value of the segment of a strip between two such points is
the image of the word of the piece, with the passage `U N⁻¹ U⁻¹` from the even sides to the odd
ones added at its odd ends.

## Main definitions

* `Manifold3.SeifertBlocks.stripValue`: the value of a segment of a strip.

## Main results

* `VanKampen.IsCocycleOn.exists_classHom`
* `Manifold3.SeifertBlocks.exists_cornerHom`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace VanKampen

open Manifold3.SeifertIsotopy

variable {X H : Type*} [TopologicalSpace X] [Group H] {Ψ : ∀ a b : X, Path a b → H}

/-- Homotopic paths have one value. -/
theorem IsCocycleOn.congr_homotopic (hΨ : IsCocycleOn univ Ψ) {a b : X} {p q : Path a b}
    (h : p.Homotopic q) : Ψ _ _ p = Ψ _ _ q :=
  hΨ.2 p q (fun _ => mem_univ _) (fun _ => mem_univ _)
    (Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
      (h.map ⟨fun x => (⟨x, mem_univ x⟩ : (univ : Set X)), by fun_prop⟩))

/-- A cocycle read through a map is one. -/
theorem IsCocycleOn.pullback (hΨ : IsCocycleOn univ Ψ) {Y : Type*} [TopologicalSpace Y]
    (f : C(Y, X)) : IsCocycleOn univ fun a b (p : Path a b) => Ψ _ _ (p.map f.continuous) := by
  refine ⟨fun p q _ _ => ?_, fun p q _ _ h => ?_⟩
  · simp only [Path.map_trans]
    exact hΨ.1 _ _ (fun _ => mem_univ _) (fun _ => mem_univ _)
  · exact hΨ.congr_homotopic
      ((Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
        (h.map ⟨Subtype.val, continuous_subtype_val⟩)).map f)

/-- The reversed path has the inverse value. -/
theorem IsCocycleOn.value_symm (hΨ : IsCocycleOn univ Ψ) {a b : X} (p : Path a b) :
    Ψ _ _ p.symm = (Ψ _ _ p)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← hΨ.1 p p.symm (fun _ => mem_univ _) (fun _ => mem_univ _),
    hΨ.congr_homotopic (Path.Homotopic.trans_symm p), hΨ.refl (mem_univ _)]

/-- **The homomorphism of a cocycle on the classes of the quarters.** -/
theorem IsCocycleOn.exists_classHom (hΨ : IsCocycleOn univ Ψ) (Q : Quarters X) :
    ∃ χ : FundamentalGroup X (Q.corner 0) →* H,
      ∀ p : Path (Q.corner 0) (Q.corner 0),
        χ (Q.classOf (Q.corner_mem _ _ 0) (Q.corner_mem _ _ 0) p) = Ψ _ _ p := by
  have hmul : ∀ (p q : Path (Q.corner 0) (Q.corner 0)),
      Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q :=
    fun p q => hΨ.1 p q (fun _ => mem_univ _) (fun _ => mem_univ _)
  let v : Path.Homotopic.Quotient (Q.corner 0) (Q.corner 0) → H :=
    Quotient.lift (fun p => Ψ _ _ p) fun p q h => hΨ.congr_homotopic h
  let χ : FundamentalGroup X (Q.corner 0) →* H :=
    { toFun := fun w => (v (FundamentalGroup.toPath w))⁻¹
      map_one' := by
        show (Ψ _ _ (Path.refl _))⁻¹ = 1
        rw [hΨ.refl (mem_univ _), inv_one]
      map_mul' := fun w w' => by
        induction w using Path.Homotopic.Quotient.ind with | mk p =>
        induction w' using Path.Homotopic.Quotient.ind with | mk q =>
        show (Ψ _ _ (q.trans p))⁻¹ = (Ψ _ _ p)⁻¹ * (Ψ _ _ q)⁻¹
        rw [hmul, mul_inv_rev] }
  refine ⟨χ, fun p => ?_⟩
  rw [Q.classOf_self]
  show (Ψ _ _ p.symm)⁻¹ = _
  rw [hΨ.value_symm, inv_inv]

end VanKampen

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup VanKampen

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
  (hg : IsSaddleProfile (Sweep.profile ε))

/-- The side `m` up to a quarter about a whole height is one for its two strips. -/
theorem stripMap_side_of_le {k m a : ℤ} (hm : m = k ∨ m = k + 1) {y : ℝ} (hy : |y| ≤ 1 / 4) :
    B.stripMap hε hε' hg k ((m : ℝ) / 2, a + y) =
      B.stripMap hε hε' hg 0 (((m % 2 : ℤ) : ℝ) / 2, y) := by
  have h : y ∈ closure (Ioo (-(1 / 4) : ℝ) (1 / 4)) := by
    rw [closure_Ioo (by norm_num)]
    exact abs_le.1 hy
  exact Set.EqOn.closure (f := fun y : ℝ => B.stripMap hε hε' hg k ((m : ℝ) / 2, a + y))
    (g := fun y : ℝ => B.stripMap hε hε' hg 0 (((m % 2 : ℤ) : ℝ) / 2, y))
    (fun y hy => B.stripMap_side hε hε' hg hm (abs_lt.2 hy)) (by fun_prop) (by fun_prop) h

variable {Q : Quarters ↥(B.height ε ⁻¹' {midValue})} {H : Type*} [Group H]
  {Ψ : ∀ a b : ↥(B.height ε ⁻¹' {midValue}), Path a b → H}

variable (Ψ) in
/-- The value of a segment of a strip. -/
def stripValue (k : ℤ) (p q : ℝ × ℝ) : H :=
  Ψ _ _ ((Path.segment p q).map (B.stripMap hε hε' hg k).continuous)

omit [T2Space M] in
/-- The values of segments of a strip follow each other. -/
theorem value_segment_mul (hΨ : IsCocycleOn univ Ψ) (k : ℤ) (p q r : ℝ × ℝ) :
    B.stripValue hε hε' hg Ψ k p q * B.stripValue hε hε' hg Ψ k q r =
      B.stripValue hε hε' hg Ψ k p r :=
  (hΨ.map_trans _ (fun _ => mem_univ _) _ _).symm.trans
    (hΨ.map_eq _ (fun _ => mem_univ _) _ _)

omit [T2Space M] [Group H] in
/-- The value of a named segment. -/
theorem value_segPath {k : ℤ} {p q : ℝ × ℝ} {x y : ↥(B.height ε ⁻¹' {midValue})}
    (hx : B.stripMap hε hε' hg k p = x) (hy : B.stripMap hε hε' hg k q = y) :
    Ψ _ _ (segPath (B.stripMap hε hε' hg k) p q hx hy) = (B.stripValue hε hε' hg Ψ k p q) :=
  VanKampen.congr_of_forall_eq Ψ _ _ fun _ => rfl

omit [T2Space M] [Group H] in
/-- Short segments in the two edges of the strip `0` on one slit have one value. -/
theorem value_slit :
    B.stripValue hε hε' hg Ψ 0 (((0 : ℤ) : ℝ) / 2, (-1 : ℝ) / 2)
        (((0 : ℤ) : ℝ) / 2, (-1 : ℝ) / 4) =
      B.stripValue hε hε' hg Ψ 0 (((1 : ℤ) : ℝ) / 2, (-1 : ℝ) / 2)
        (((1 : ℤ) : ℝ) / 2, (-1 : ℝ) / 4) := by
  simp only [stripValue]
  refine VanKampen.congr_of_forall_eq Ψ _ _ fun r => ?_
  set w : ℝ := AffineMap.lineMap ((-1 : ℝ) / 2) ((-1 : ℝ) / 4) (r : ℝ)
  have e : ∀ x : ℝ, AffineMap.lineMap (x, (-1 : ℝ) / 2) (x, (-1 : ℝ) / 4) (r : ℝ) = (x, w) :=
    fun x => LevelFrame.lineMap_edge x _ _ _
  show B.stripMap hε hε' hg 0 (AffineMap.lineMap _ _ (r : ℝ)) =
    B.stripMap hε hε' hg 0 (AffineMap.lineMap _ _ (r : ℝ))
  rw [e, e]
  have hw : w ∈ Icc ((-1 : ℝ) / 2) ((-1 : ℝ) / 4) :=
    (convex_Icc _ _).lineMap_mem (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)) r.2
  have hcos : Real.cos (2 * π * w) ≤ 0 := by
    rw [← Real.cos_neg]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos, hw.2])
      (by nlinarith [Real.pi_pos, hw.1])
  refine Subtype.ext ?_
  rw [B.stripMap_of_mem hε hε' hg (q := (((0 : ℤ) : ℝ) / 2, w)) (by norm_num),
    B.stripMap_of_mem hε hε' hg (q := (((1 : ℤ) : ℝ) / 2, w)) (by norm_num)]
  have hσ := stripSheet_spec 0
  generalize stripSheet 0 = σ at hσ ⊢
  have hsin : 0 ≤ σ * Real.sin (2 * π * (((0 : ℤ) : ℝ) / 2)) := by simp
  have hslit : ((((0 : ℤ) : ℝ) / 2, w) : ℝ × ℝ) ∈ slits :=
    ⟨show Real.sin (2 * π * (((0 : ℤ) : ℝ) / 2)) = 0 by simp, hcos⟩
  have him : (hg.sheet σ (((0 : ℤ) : ℝ) / 2, w)).im = 0 :=
    ((hg.mem_slits_iff hσ (q := (((0 : ℤ) : ℝ) / 2, w)) hsin).2 hslit).1
  have h := hg.sheet_add_half σ (((0 : ℤ) : ℝ) / 2, w) 1 0
  rw [show (((0 : ℤ) : ℝ) / 2, w).1 + ((1 : ℤ) : ℝ) / 2 = ((1 : ℤ) : ℝ) / 2 by norm_num,
    show (((0 : ℤ) : ℝ) / 2, w).2 + ((0 : ℤ) : ℝ) = w by norm_num, zpow_one] at h
  rw [sheetPoint, sheetPoint, h]
  congr 1
  refine Complex.ext ?_ ?_
  · simp [IsSaddleProfile.sheet]
  · rw [Complex.im_ofReal_mul, show (hg.sheet (-1 * σ) (((0 : ℤ) : ℝ) / 2, w)).im =
      (hg.sheet σ (((0 : ℤ) : ℝ) / 2, w)).im from rfl, him, mul_zero]

include hε hε' in
/-- **The loops at the top end of a slit.** -/
theorem exists_cornerHom (hQ : B.IsLevelQuarters hg Q) (hΨ : IsCocycleOn univ Ψ) :
    ∃ ρ : FundamentalGroup _ (Q.corner 0) →* H,
      (∃ z : H, ∀ p : Path (Q.corner 0) (Q.corner 0),
        ρ (Q.classOf (Q.corner_mem _ _ 0) (Q.corner_mem _ _ 0) p) = z * Ψ _ _ p * z⁻¹) ∧
      ∀ (k m m' a a' : ℤ),
      (m = k ∨ m = k + 1) → (m' = k ∨ m' = k + 1) →
      B.stripValue hε hε' hg Ψ k (((m : ℤ) : ℝ) / 2, (a : ℝ) - 1 / 4)
          (((m' : ℤ) : ℝ) / 2, (a' : ℝ) - 1 / 4) =
        ρ ((if Even m then 1 else Q.letters.U * Q.letters.N⁻¹ * Q.letters.U⁻¹) *
          Q.pieceWord k m m' (a' - a) *
          (if Even m' then 1 else Q.letters.U * Q.letters.N⁻¹ * Q.letters.U⁻¹)⁻¹) := by
  obtain ⟨χ, hχ⟩ := hΨ.exists_classHom Q
  have hmul : ∀ {x y z : ↥(B.height ε ⁻¹' {midValue})} (p : Path x y) (q : Path y z),
      Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q :=
    fun p q => hΨ.1 p q (fun _ => mem_univ _) (fun _ => mem_univ _)
  -- the way from the first corner to the top end of a slit by a side
  set z : ℤ → H := fun p => B.stripValue hε hε' hg Ψ 0 (((0 : ℤ) : ℝ) / 2 + 1 / 4, (0 : ℝ))
    ((p : ℝ) / 2, -(1 / 4 : ℝ)) with hz
  have hpiece : ∀ (k m m' a a' : ℤ), (m = k ∨ m = k + 1) → (m' = k ∨ m' = k + 1) →
      z (m % 2) * B.stripValue hε hε' hg Ψ k ((m : ℝ) / 2, (a : ℝ) - 1 / 4)
          ((m' : ℝ) / 2, (a' : ℝ) - 1 / 4) *
        (z (m' % 2))⁻¹ = χ (Q.pieceWord k m m' (a' - a)) := by
    intro k m m' a a' hm hm'
    have hy : |(0 : ℝ)| < 1 / 4 := by norm_num
    have hside : ∀ {m : ℤ}, (m = k ∨ m = k + 1) → ∀ (b : ℤ) {y : ℝ}, |y| ≤ 1 / 4 →
        B.stripMap hε hε' hg 0 (((m % 2 : ℤ) : ℝ) / 2, y) =
          B.stripMap hε hε' hg k ((m : ℝ) / 2, b + y) :=
      fun hm b _ hy => (B.stripMap_side_of_le hε hε' hg hm hy).symm
    have hshort : ∀ {m : ℤ}, (m = k ∨ m = k + 1) → ∀ b : ℤ,
        B.stripValue hε hε' hg Ψ 0 (((m % 2 : ℤ) : ℝ) / 2, (0 : ℝ))
            (((m % 2 : ℤ) : ℝ) / 2, -(1 / 4 : ℝ)) =
          (B.stripValue hε hε' hg Ψ k ((m : ℝ) / 2, (b : ℝ)) ((m : ℝ) / 2, (b : ℝ) - 1 / 4)) := by
      intro m hm b
      simp only [stripValue]
      refine VanKampen.congr_of_forall_eq Ψ _ _ fun r => ?_
      show B.stripMap hε hε' hg 0 (AffineMap.lineMap _ _ (r : ℝ)) =
        B.stripMap hε hε' hg k (AffineMap.lineMap _ _ (r : ℝ))
      rw [LevelFrame.lineMap_edge, LevelFrame.lineMap_edge]
      have hw : AffineMap.lineMap (0 : ℝ) (-(1 / 4 : ℝ)) (r : ℝ) = -((r : ℝ) / 4) := by
        simp [AffineMap.lineMap_apply_module]; ring
      have hw' : AffineMap.lineMap (b : ℝ) ((b : ℝ) - 1 / 4) (r : ℝ) = b + -((r : ℝ) / 4) := by
        simp [AffineMap.lineMap_apply_module]; ring
      rw [hw, hw']
      exact hside hm b (by rw [abs_le]; constructor <;> linarith [r.2.1, r.2.2])
    have key := B.classOf_piece hε hε' hg hQ hm hm' hy hy
      (x := B.stripMap hε hε' hg k ((m : ℝ) / 2, (a : ℝ) + 0))
      (x' := B.stripMap hε hε' hg k ((m' : ℝ) / 2, (a' : ℝ) + 0)) rfl rfl
      (hside hm a hy.le) (hside hm' a' hy.le)
    rw [← key, hχ, hmul, hmul, hΨ.value_symm]
    simp only [sidePath, B.value_segPath hε hε' hg, add_zero, hz]
    rw [← B.value_segment_mul hε hε' hg hΨ 0 (((0 : ℤ) : ℝ) / 2 + 1 / 4, (0 : ℝ))
        (((m % 2 : ℤ) : ℝ) / 2, (0 : ℝ)) (((m % 2 : ℤ) : ℝ) / 2, -(1 / 4 : ℝ)),
      ← B.value_segment_mul hε hε' hg hΨ 0 (((0 : ℤ) : ℝ) / 2 + 1 / 4, (0 : ℝ))
        (((m' % 2 : ℤ) : ℝ) / 2, (0 : ℝ)) (((m' % 2 : ℤ) : ℝ) / 2, -(1 / 4 : ℝ)),
      hshort hm a, hshort hm' a',
      ← B.value_segment_mul hε hε' hg hΨ k ((m : ℝ) / 2, (a : ℝ))
        ((m : ℝ) / 2, (a : ℝ) - 1 / 4) ((m' : ℝ) / 2, (a' : ℝ)),
      ← B.value_segment_mul hε hε' hg hΨ k ((m : ℝ) / 2, (a : ℝ) - 1 / 4)
        ((m' : ℝ) / 2, (a' : ℝ) - 1 / 4) ((m' : ℝ) / 2, (a' : ℝ))]
    have e0 : ((0 : ℤ) : ℝ) / 2 + 1 / 4 = 1 / 4 := by norm_num
    have hinv : B.stripValue hε hε' hg Ψ k ((m' : ℝ) / 2, (a' : ℝ) - 1 / 4)
          ((m' : ℝ) / 2, (a' : ℝ)) =
        (B.stripValue hε hε' hg Ψ k ((m' : ℝ) / 2, (a' : ℝ))
          ((m' : ℝ) / 2, (a' : ℝ) - 1 / 4))⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [B.value_segment_mul hε hε' hg hΨ]
      exact hΨ.of_forall_eq_const (mem_univ (B.stripMap hε hε' hg k ((m' : ℝ) / 2, (a' : ℝ)))) _
        fun r => by simp
    rw [hinv, e0]
    group
  -- the two sides differ by the passage through a slit
  have hΔ : z 0 * (z 1)⁻¹ = χ (Q.letters.U * Q.letters.N⁻¹ * Q.letters.U⁻¹) := by
    have hP0 := (B.stripMap_middle hε hε' hg hQ 0 0).1
    have hP5 := (B.stripMap_middle hε hε' hg hQ 0 (-1)).2
    have hslot : ∀ {j : ℤ}, (j = 0 ∨ j = 1) →
        B.stripMap hε hε' hg 0 ((j : ℝ) / 2, ((-1 : ℤ) : ℝ) + 1 / 2) = Q.corner 4 :=
      fun hj => B.stripMap_slot hε hε' hg hQ hj (-1)
    have hc0 : Q.corner 0 ∈ Q.base := Q.corner_mem _ _ _
    have hc5 : Q.corner 5 ∈ Q.base := Q.corner_mem _ _ _
    have hc4 : Q.corner 4 ∈ Q.base := Q.corner_mem _ _ _
    simp only [Quarters.stripCorner, Quarters.stripTop, if_pos Even.zero] at hP0 hP5
    have hturn := B.classOf_middle hε hε' hg hQ 0 0 (-1) (by norm_num; simpa using hP0)
      (by norm_num; norm_num at hP5; exact hP5) hc0 hc5
    have hleg : ∀ {j : ℤ} (hj : j = 0 ∨ j = 1),
        Q.classOf hc5 hc4 (segPath (B.stripMap hε hε' hg 0) _ _ hP5 (hslot hj)) =
          Q.coef true (decide (j = 0)) 4 := fun hj =>
      B.classOf_slot hε hε' hg hQ hj (-1) hP5 (hslot hj) hc5 hc4
    -- the loop to the slit by one side and back by the other
    set T := segPath (B.stripMap hε hε' hg 0) (((0 : ℤ) : ℝ) / 2 + 1 / 4, ((0 : ℤ) : ℝ) / 2)
      (((0 : ℤ) : ℝ) / 2 + 1 / 4, ((-1 : ℤ) : ℝ) / 2) (by norm_num; simpa using hP0)
      (by norm_num; norm_num at hP5; exact hP5)
    set S₀ := segPath (B.stripMap hε hε' hg 0) _ _ hP5 (hslot (j := 0) (Or.inl rfl))
    set S₁ := segPath (B.stripMap hε hε' hg 0) _ _ hP5 (hslot (j := 1) (Or.inr rfl))
    have hloop : Q.classOf hc0 hc0 (T.trans (S₀.trans (T.trans S₁).symm)) =
        Q.letters.U * Q.letters.N⁻¹ * Q.letters.U⁻¹ := by
      have hrev : Q.classOf hc4 hc0 (T.trans S₁).symm = (Q.classOf hc0 hc4 (T.trans S₁))⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [← Q.classOf_trans]
        refine (Q.classOf_congr (q := Path.refl _) (Path.Homotopic.Quotient.eq.2
          (Path.Homotopic.trans_symm _))).trans (Q.classOf_base _ _ fun _ => hc0)
      rw [Q.classOf_trans _ hc5, Q.classOf_trans _ hc4, hrev, Q.classOf_trans _ hc5,
        hleg (j := 0) (Or.inl rfl), hleg (j := 1) (Or.inr rfl)]
      erw [hturn]
      rw [show decide ((0 : ℤ) = 0) = true from rfl, show decide ((1 : ℤ) = 0) = false from rfl,
        Q.coef_base]
      simp only [Quarters.turnClass, Quarters.stripTop, if_pos Even.zero, Quarters.letters,
        show (-1 : ℤ) / 2 - 0 / 2 = -1 from rfl]
      group
    have hval : z 0 * (z 1)⁻¹ = Ψ _ _ (T.trans (S₀.trans (T.trans S₁).symm)) := by
      have hhalf : ((-1 : ℤ) : ℝ) + 1 / 2 = -1 / 2 := by norm_num
      have hhalf' : ((-1 : ℤ) : ℝ) / 2 = -1 / 2 := by norm_num
      have hq : -(1 / 4 : ℝ) = -1 / 4 := by norm_num
      rw [hmul, hmul, hΨ.value_symm, hmul]
      simp only [T, S₀, S₁, value_segPath, hhalf, hhalf']
      have hzp : ∀ p : ℤ, z p = B.stripValue hε hε' hg Ψ 0
            (((0 : ℤ) : ℝ) / 2 + 1 / 4, ((0 : ℤ) : ℝ) / 2)
            (((0 : ℤ) : ℝ) / 2 + 1 / 4, (-1 : ℝ) / 2) *
          B.stripValue hε hε' hg Ψ 0 (((0 : ℤ) : ℝ) / 2 + 1 / 4, (-1 : ℝ) / 2)
            ((p : ℝ) / 2, (-1 : ℝ) / 2) *
          B.stripValue hε hε' hg Ψ 0 ((p : ℝ) / 2, (-1 : ℝ) / 2)
            ((p : ℝ) / 2, (-1 : ℝ) / 4) := fun p => by
        rw [B.value_segment_mul hε hε' hg hΨ, B.value_segment_mul hε hε' hg hΨ]
        simp only [hz, hq, Int.cast_zero, zero_div]
      rw [hzp 0, hzp 1, B.value_slit hε hε' hg]
      group
    rw [hval, ← hχ, hloop]
  refine ⟨(MulAut.conj (z 0)⁻¹).toMonoidHom.comp χ, ⟨(z 0)⁻¹, fun p => by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hχ]⟩,
    fun k m m' a a' hm hm' => ?_⟩
  have hside : ∀ m : ℤ, z (m % 2) = (χ (if Even m then 1
      else Q.letters.U * Q.letters.N⁻¹ * Q.letters.U⁻¹))⁻¹ * z 0 := fun m => by
    rcases Int.emod_two_eq_zero_or_one m with h | h
    · rw [h, if_pos (Int.even_iff.2 h), map_one, inv_one, one_mul]
    · rw [h, if_neg (by rw [Int.even_iff]; omega), ← hΔ]
      group
  have h := hpiece k m m' a a' hm hm'
  rw [hside m, hside m'] at h
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_mul,
    _root_.map_inv, ← h]
  group

end Manifold3.SeifertBlocks

end
