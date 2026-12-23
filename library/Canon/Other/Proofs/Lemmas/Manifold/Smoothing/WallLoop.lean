import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ShellLevel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Loops on the bounded part of a wall

Where the zeros of a function in the image of a shell are round at the ends and carry the
fundamental group of the image, every loop of their bounded part is homotopic there to a loop on a
round circle near its rim: in the shell it moves straight to the circle, and the homotopy in the
zeros that follows from this is pushed into the bounded part along the round ends.

## Main results

* `Canon.Smoothing.exists_homotopic_meridian_loop`
* `Canon.Smoothing.isConnected_shellZeros_bounded`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] {e : E3 → N}
  (he : IsOpenEmbedding (shellCylinder.domRestrict e)) {H : N → ℝ}
include he

/-- The point with given height and radius at the angle of a point of the image of the shell. -/
private def shellMove (e : E3 → N) (t r : ℝ) (y : N) : N :=
  e (shellPoint t r (shellAngle (shellInverse e y)))

/-- The height of a point of the image of the shell. -/
private def imageHeight (e : E3 → N) (y : N) : ℝ := shellInverse e y 0

/-- The radius of a point of the image of the shell. -/
private def imageRadius (e : E3 → N) (y : N) : ℝ := cylinderRadius (shellInverse e y)

omit [TopologicalSpace N] he in
private theorem imageRadius_mem {y : N} (hy : y ∈ e '' shellCylinder) :
    1 < imageRadius e y ∧ imageRadius e y < 2 :=
  (shellInverse_mem hy).1

omit [TopologicalSpace N] he in
private theorem shellMove_mem {t r : ℝ} (y : N) (h : 1 < r ∧ r < 2) :
    shellMove e t r y ∈ e '' shellCylinder :=
  mem_image_of_mem e (shellPoint_mem _ h.1 h.2)

private theorem continuous_imageHeight :
    Continuous fun y : e '' shellCylinder => imageHeight e y :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
    ((continuousOn_shellInverse he).comp_continuous continuous_subtype_val fun y => y.2):)

private theorem continuous_imageRadius :
    Continuous fun y : e '' shellCylinder => imageRadius e y :=
  continuous_cylinderRadius.comp
    ((continuousOn_shellInverse he).comp_continuous continuous_subtype_val fun y => y.2)

/-- Moving heights and radii continuously is continuous in the image of the shell. -/
private theorem continuous_shellMove {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    {c : X → N} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hcs : ∀ x, c x ∈ e '' shellCylinder) (hmem : ∀ x, 1 < b x ∧ b x < 2) :
    Continuous fun x => shellMove e (a x) (b x) (c x) := by
  refine (continuousOn_shell he).comp_continuous (continuous_shellPoint.comp (ha.prodMk
    (hb.prodMk (continuousOn_shellAngle.comp_continuous
      ((continuousOn_shellInverse he).comp_continuous hc hcs) fun x => ?_)))) fun x => ?_
  · exact pos_of_mem_shellCylinder (shellInverse_mem (hcs x)).1
  · exact shellPoint_mem _ (hmem x).1 (hmem x).2

omit [TopologicalSpace N] he in
/-- A point keeping its height and radius is itself. -/
private theorem shellMove_self {y : N} (hy : y ∈ e '' shellCylinder) :
    shellMove e (imageHeight e y) (imageRadius e y) y = y := by
  rw [shellMove, imageHeight, imageRadius,
    shellPoint_coords (pos_of_mem_shellCylinder (shellInverse_mem hy).1)]
  exact (shellInverse_mem hy).2

/-- The base point has height `43/20`, radius `3/2` and angle `1`. -/
private theorem shellMove_base {t r : ℝ} {p : N}
    (hp : p = e (shellPoint (43 / 20) (3 / 2) 1)) :
    imageHeight e p = 43 / 20 ∧ imageRadius e p = 3 / 2 ∧
      shellMove e t r p = e (shellPoint t r 1) := by
  have h : shellInverse e p = shellPoint (43 / 20) (3 / 2) 1 := by
    rw [hp, shellInverse_apply he (shellPoint_mem _ (by norm_num) (by norm_num))]
  rw [imageHeight, imageRadius, shellMove, h, shellPoint_apply_zero,
    cylinderRadius_shellPoint (by norm_num), shellAngle_shellPoint (by norm_num)]
  exact ⟨rfl, rfl, rfl⟩

/-- The image of the shell moves straight onto the round circle at height `43/20`, keeping its
base point. -/
private theorem exists_round (p : e '' shellCylinder)
    (hp : (p : N) = e (shellPoint (43 / 20) (3 / 2) 1)) :
    ∃ rd : C(e '' shellCylinder, e '' shellCylinder),
      (∀ y, (rd y : N) = shellMove e (43 / 20) (3 / 2) y) ∧
      (ContinuousMap.id _).HomotopicRel rd {p} := by
  let a : ↥I × ↥(e '' shellCylinder) → ℝ := fun q =>
    (1 - (q.1 : ℝ)) * imageHeight e q.2 + q.1 * (43 / 20)
  let b : ↥I × ↥(e '' shellCylinder) → ℝ := fun q =>
    (1 - (q.1 : ℝ)) * imageRadius e q.2 + q.1 * (3 / 2)
  have hb : ∀ q, 1 < b q ∧ b q < 2 := fun q =>
    mem_shellCylinder_of_convexComb (imageRadius_mem q.2.2) (by norm_num) q.1.2
  have hc1 := continuous_subtype_val.comp (continuous_fst (X := ↥I) (Y := ↥(e '' shellCylinder)))
  have hac : Continuous a := ((continuous_const.sub hc1).mul
    ((continuous_imageHeight he).comp continuous_snd)).add (hc1.mul continuous_const)
  have hbc : Continuous b := ((continuous_const.sub hc1).mul
    ((continuous_imageRadius he).comp continuous_snd)).add (hc1.mul continuous_const)
  let rd : C(e '' shellCylinder, e '' shellCylinder) :=
    ⟨fun y => ⟨shellMove e (43 / 20) (3 / 2) y, shellMove_mem _ (by norm_num)⟩,
      (continuous_shellMove he continuous_const continuous_const continuous_subtype_val
        (fun y => y.2) fun _ => by norm_num).subtype_mk _⟩
  refine ⟨rd, fun y => rfl, ⟨{
    toFun := fun q => ⟨shellMove e (a q) (b q) q.2, shellMove_mem _ (hb q)⟩
    continuous_toFun := (continuous_shellMove he hac hbc
      (continuous_subtype_val.comp continuous_snd) (fun q => q.2.2) hb).subtype_mk _
    map_zero_left := fun y => Subtype.ext (by
      simp only [a, b, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      exact shellMove_self y.2)
    map_one_left := fun y => Subtype.ext (by simp [a, b, rd])
    prop' := fun s y hy => Subtype.ext ?_ }⟩⟩
  obtain rfl : y = p := hy
  show shellMove e (a (s, y)) (b (s, y)) y = y
  simp only [a, b, (shellMove_base he (t := (0 : ℝ)) (r := (0 : ℝ)) hp).1,
    (shellMove_base he (t := (0 : ℝ)) (r := (0 : ℝ)) hp).2.1]
  rw [(shellMove_base he hp).2.2, hp]
  ring_nf

/-- The zeros are pushed into their bounded part along the round ends, and the bounded part
moves there within itself, keeping the part of height at most `43/20`. -/
private theorem exists_push
    (hend : ∀ x ∈ shellCylinder, 2 ≤ |x 0| → H (e x) = cylinderRadius x - 3 / 2) :
    ∃ push : C(shellZeros e H, ↥(shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5})),
      (ContinuousMap.id _).HomotopicRel
        (push.comp ⟨inclusion fun _ hy => hy.1, continuous_inclusion _⟩)
        {y | |imageHeight e y| ≤ 43 / 20} := by
  let cl : ℝ → ℝ := fun t => max (-(43 / 20)) (min (43 / 20) t)
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl : ∀ t, |cl t| ≤ 43 / 20 := fun t =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hmove : ∀ y ∈ shellZeros e H, ∀ t : ℝ, |t| < 11 / 5 →
      (t = imageHeight e y ∨ 2 ≤ |imageHeight e y| ∧ 2 ≤ |t|) →
      shellMove e t (imageRadius e y) y ∈
        shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5} := fun y hy t ht h => by
    obtain ⟨hx, hxe⟩ := shellInverse_mem hy.1
    rcases h with rfl | ⟨h2, ht2⟩
    · rw [shellMove_self hy.1]
      exact ⟨hy, _, ⟨hx, ht⟩, hxe⟩
    · have hr : imageRadius e y = 3 / 2 := by
        have := hend _ hx h2
        rw [hxe, hy.2] at this
        show cylinderRadius (shellInverse e y) = 3 / 2
        linarith
      rw [hr, shellMove]
      have hp := shellPoint_mem (t := t) (shellAngle (shellInverse e y))
        (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num)
      refine ⟨⟨mem_image_of_mem e hp, ?_⟩, _, ⟨hp, by rwa [shellPoint_apply_zero]⟩, rfl⟩
      rw [hend _ hp (by rwa [shellPoint_apply_zero]), cylinderRadius_shellPoint (by norm_num),
        sub_self]
  have hclmem : ∀ x : ℝ, cl x = x ∨ 2 ≤ |x| ∧ 2 ≤ |cl x| := fun x => by
    simp only [cl]
    rcases le_or_gt x (-(43 / 20)) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h]
      exact Or.inr ⟨le_trans (by linarith) (neg_le_abs _), by norm_num⟩
    rcases le_or_gt (43 / 20) x with h' | h'
    · rw [min_eq_left h', max_eq_right (by norm_num)]
      exact Or.inr ⟨le_trans (by linarith) (le_abs_self _), by norm_num⟩
    · exact Or.inl (by rw [min_eq_right h'.le, max_eq_right h.le])
  have hj : Continuous (inclusion fun y (hy : y ∈ shellZeros e H) => hy.1) := continuous_inclusion _
  let push : C(shellZeros e H, ↥(shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5})) :=
    ⟨fun y => ⟨shellMove e (cl (imageHeight e y)) (imageRadius e y) y,
        hmove y y.2 _ ((hcl _).trans_lt (by norm_num)) (hclmem _)⟩,
      (continuous_shellMove he (hclc.comp ((continuous_imageHeight he).comp hj))
        ((continuous_imageRadius he).comp hj) continuous_subtype_val (fun y => y.2.1)
        fun y => imageRadius_mem y.2.1).subtype_mk _⟩
  let F : ↥I × ↥(shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5}) → ℝ := fun q =>
    (1 - (q.1 : ℝ)) * imageHeight e q.2 + q.1 * cl (imageHeight e q.2)
  have hF : ∀ q, |F q| < 11 / 5 ∧
      (F q = imageHeight e q.2 ∨ 2 ≤ |imageHeight e q.2| ∧ 2 ≤ |F q|) := fun q => by
    obtain ⟨x, ⟨hx, hx0⟩, hxe⟩ := q.2.2.2
    have hh : imageHeight e q.2 = x 0 := by
      rw [imageHeight, ← hxe, shellInverse_apply he hx]
    simp only [F, cl, hh]
    obtain ⟨u1, u2⟩ := abs_lt.1 hx0
    have s0 := q.1.2.1
    have s1 := sub_nonneg.2 q.1.2.2
    rcases le_or_gt (x 0) (-(43 / 20)) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h]
      exact ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, Or.inr
        ⟨le_trans (by linarith) (neg_le_abs _), le_trans (by nlinarith) (neg_le_abs _)⟩⟩
    rcases le_or_gt (43 / 20) (x 0) with h' | h'
    · rw [min_eq_left h', max_eq_right (by norm_num)]
      exact ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, Or.inr
        ⟨le_trans (by linarith) (le_abs_self _), le_trans (by nlinarith) (le_abs_self _)⟩⟩
    · rw [min_eq_right h'.le, max_eq_right h.le]
      exact ⟨by ring_nf; exact hx0, Or.inl (by ring)⟩
  have hk : Continuous fun q : ↥I × ↥(shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5}) =>
      (⟨q.2, q.2.2.1.1⟩ : e '' shellCylinder) :=
    (continuous_subtype_val.comp continuous_snd).subtype_mk _
  have hhc := (continuous_imageHeight he).comp hk
  have hsc := continuous_subtype_val.comp (continuous_fst (X := ↥I)
    (Y := ↥(shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5})))
  have hFc : Continuous F :=
    ((continuous_const.sub hsc).mul hhc).add (hsc.mul (hclc.comp hhc))
  refine ⟨push, ⟨{
    toFun := fun q => ⟨shellMove e (F q) (imageRadius e q.2) q.2,
      hmove q.2 q.2.2.1 (F q) (hF q).1 (hF q).2⟩
    continuous_toFun := (continuous_shellMove he hFc ((continuous_imageRadius he).comp hk)
      (continuous_subtype_val.comp continuous_snd) (fun q => q.2.2.1.1)
      fun q => imageRadius_mem q.2.2.1.1).subtype_mk _
    map_zero_left := fun y => Subtype.ext (by
      simp only [F, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      exact shellMove_self y.2.1.1)
    map_one_left := fun y => Subtype.ext (by simp [F, push])
    prop' := fun s y hy => Subtype.ext ?_ }⟩⟩
  obtain ⟨h1, h2⟩ := abs_le.1 (show |imageHeight e y| ≤ 43 / 20 from hy)
  have h3 : F (s, y) = imageHeight e y := by
    simp only [F, cl, min_eq_right h2, max_eq_right h1]
    ring
  show shellMove e (F (s, y)) (imageRadius e y) y = y
  rw [h3]
  exact shellMove_self y.2.1.1

/-- A loop of the bounded part of a wall is homotopic there to one on the circle at height
`43/20`, where the wall is injective on fundamental groups. -/
theorem exists_homotopic_meridian_loop
    (hend : ∀ x ∈ shellCylinder, 2 ≤ |x 0| → H (e x) = cylinderRadius x - 3 / 2)
    (hπ : ∀ s, Injective (FundamentalGroup.map (⟨inclusion fun _ hy => hy.1,
      continuous_inclusion _⟩ : C(shellZeros e H, e '' shellCylinder)) s))
    (y₀ : ↥(shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5}))
    (hy₀ : (y₀ : N) = e (shellPoint (43 / 20) (3 / 2) 1)) (γ : Path y₀ y₀) :
    ∃ δ : Path y₀ y₀, (∀ t, ∃ z : Circle, (δ t : N) = e (shellPoint (43 / 20) (3 / 2) z)) ∧
      γ.Homotopic δ := by
  let j : C(↥(shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5}), shellZeros e H) :=
    ⟨inclusion fun _ hy => hy.1, continuous_inclusion _⟩
  let i : C(shellZeros e H, e '' shellCylinder) :=
    ⟨inclusion fun _ hy => hy.1, continuous_inclusion _⟩
  obtain ⟨rd, hrd, ⟨R⟩⟩ := exists_round he (i (j y₀)) hy₀
  obtain ⟨push, ⟨G⟩⟩ := exists_push he hend
  have hmem : ∀ z : Circle, e (shellPoint (43 / 20) (3 / 2) z) ∈
      shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5} := fun z => by
    have hp := shellPoint_mem (t := 43 / 20) z (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num)
    refine ⟨⟨mem_image_of_mem e hp, ?_⟩, _, ⟨hp, by rw [shellPoint_apply_zero]; norm_num⟩, rfl⟩
    rw [hend _ hp (by rw [shellPoint_apply_zero]; norm_num),
      cylinderRadius_shellPoint (by norm_num), sub_self]
  have hrd₀ : rd (i (j y₀)) = i (j y₀) :=
    (R.apply_one _).symm.trans (R.eq_fst 1 rfl)
  let δ : Path y₀ y₀ :=
    { toFun := fun t => ⟨rd (i (j (γ t))), hrd (i (j (γ t))) ▸ hmem _⟩
      continuous_toFun := (continuous_subtype_val.comp (rd.continuous.comp (i.continuous.comp
        (j.continuous.comp γ.continuous)))).subtype_mk _
      source' := Subtype.ext (by simp only [Path.source, hrd₀]; rfl)
      target' := Subtype.ext (by simp only [Path.target, hrd₀]; rfl) }
  refine ⟨δ, fun t => ⟨_, hrd _⟩, ?_⟩
  have hend' : ∀ {t : I}, t ∈ ({0, 1} : Set I) → γ t = y₀ := fun ht => by
    rcases ht with rfl | rfl <;> simp
  have hW : ((γ.map j.continuous).map i.continuous).Homotopic
      ((δ.map j.continuous).map i.continuous) := ⟨{
    toFun := fun q => R (q.1, i (j (γ q.2)))
    continuous_toFun := R.continuous.comp (continuous_fst.prodMk
      (i.continuous.comp (j.continuous.comp (γ.continuous.comp continuous_snd))))
    map_zero_left := fun t => R.apply_zero _
    map_one_left := fun t => (R.apply_one _).trans (Subtype.ext rfl)
    prop' := fun s t ht => R.eq_fst s (by simp [hend' ht]) }⟩
  have hA : (γ.map j.continuous).Homotopic (δ.map j.continuous) :=
    Path.Homotopic.Quotient.eq.1 (hπ (j y₀) (Path.Homotopic.Quotient.eq.2 hW))
  have hfix : ∀ t, push (j (δ t)) = δ t := fun t => by
    refine (G.apply_one _).symm.trans (G.eq_fst 1 (?_ : |imageHeight e _| ≤ 43 / 20))
    show |imageHeight e (rd (i (j (γ t))) : N)| ≤ _
    rw [hrd, imageHeight, shellMove,
      shellInverse_apply he (shellPoint_mem _ (by norm_num) (by norm_num)),
      shellPoint_apply_zero]
    norm_num
  have hfix₀ : push (j y₀) = y₀ := by simpa using hfix 0
  have h1 : γ.Homotopic (((γ.map j.continuous).map push.continuous).cast hfix₀.symm hfix₀.symm) :=
    ⟨{toFun := fun q => G (q.1, γ q.2)
      continuous_toFun := G.continuous.comp
        (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
      map_zero_left := fun t => G.apply_zero _
      map_one_left := fun t => G.apply_one _
      prop' := fun s t ht => G.eq_fst s (by
        show |imageHeight e (γ t)| ≤ _
        rw [hend' ht, (shellMove_base he (t := (0 : ℝ)) (r := (0 : ℝ)) hy₀).1]
        norm_num) }⟩
  have h2 : ((δ.map j.continuous).map push.continuous).cast hfix₀.symm hfix₀.symm = δ :=
    Path.ext (funext hfix)
  exact h1.trans (h2 ▸ (hA.map push).pathCast hfix₀.symm hfix₀.symm)

/-- The bounded part of a connected wall is connected. -/
theorem isConnected_shellZeros_bounded
    (hend : ∀ x ∈ shellCylinder, 2 ≤ |x 0| → H (e x) = cylinderRadius x - 3 / 2)
    (hconn : IsConnected (shellZeros e H)) :
    IsConnected (shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5}) := by
  obtain ⟨push, ⟨G⟩⟩ := exists_push he hend
  have : ConnectedSpace (shellZeros e H) := isConnected_iff_connectedSpace.1 hconn
  have hp : IsConnected (range push) := isConnected_range push.continuous
  obtain ⟨y₁, hy₁⟩ := hp.nonempty
  refine isConnected_iff_connectedSpace.2
    (connectedSpace_iff_connectedComponent.2 ⟨y₁, eq_univ_of_forall fun y => ?_⟩)
  let π : C(I, ↥(shellZeros e H ∩ e '' {x ∈ shellCylinder | |x 0| < 11 / 5})) :=
    ⟨fun s => G (s, y), G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hπ : IsPreconnected (range π) := (isConnected_range π.continuous).isPreconnected
  refine (hπ.union (π 1) (mem_range_self _) ?_ hp.isPreconnected).subset_connectedComponent
    (Or.inr hy₁) (Or.inl ⟨0, G.apply_zero y⟩)
  exact ⟨_, (G.apply_one y).symm⟩

end Canon.Smoothing
