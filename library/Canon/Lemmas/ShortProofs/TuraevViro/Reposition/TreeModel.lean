/-
Models of the two trees of pairs of pants, glued with a cylinder at the seam.
-/
import Canon.Lemmas.Bordism.ProductChart
import Canon.Lemmas.BordismPresentation.Model.CircleClasses
import Canon.Lemmas.BordismPresentation.Model.Hexagon
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamedModel

/-!
# Models of the seamed trees

The models of the two trees of standard pants, read on the trees with a cylinder at the seam, are
discs with three holes on the axis.  Each pair of pants keeps the sign of the height there, so its
inner points of the closed lower half stay in it, and the cylinders over the marks lie on the axis.
The regrouping of the seamed trees keeps the closed lower half.

## Main definitions

* `seamedLeft m`, `seamedRight m`: the trees with a cylinder at the seam.
* `regroupSeamed P`: an isomorphism of the trees read on the seamed trees.

## Main results

* `isAxialModel_seamedLeft`, `isHoledDisc_seamedLeft`, `mem_rimPoints_seamedLeft_iff`, and the
  same on the right: the models.
* `seamedLeft_outer`, `seamedLeft_pants`, `seamedLeft_outer_lower`, `seamedLeft_pants_lower`,
  `seamedLeft_cylinder`, `seamedLeft_seam`, and the same on the right: the parts.
* `regroupSeamed_apply`, `regroupSeamed_lower`: the regrouping keeps the lower half.
-/

open Set Function Manifold CategoryTheory BordismB Oriented Oriented.CobBicat
open BordismPresentation.Model PlanarDomain
open scoped ComplexConjugate

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Ends

/-- The three circles of the left tree are met in every direction. -/
theorem exists_leftIndex_dir (i : Fin 3) (z : Circle) :
    ∃ y, leftIndex y = i ∧ (Sum.elim (Sum.elim id id) id) y = z := by
  fin_cases i
  exacts [⟨.inl (.inl z), rfl, rfl⟩, ⟨.inl (.inr z), rfl, rfl⟩, ⟨.inr z, rfl, rfl⟩]

/-- The three circles of the right tree are met in every direction. -/
theorem exists_rightIndex_dir (i : Fin 3) (z : Circle) :
    ∃ y, rightIndex y = i ∧ (Sum.elim id (Sum.elim id id)) y = z := by
  fin_cases i
  exacts [⟨.inl z, rfl, rfl⟩, ⟨.inr (.inl z), rfl, rfl⟩, ⟨.inr (.inr z), rfl, rfl⟩]

/-- The holes of the left tree are apart. -/
theorem leftCentres_apart (i j : Fin 3) (h : i ≠ j) :
    (1 / 144 : ℝ) + 1 / 144 ≤ |leftCentres i - leftCentres j| := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl h | norm_num [leftCentres]

/-- The holes of the right tree are apart. -/
theorem rightCentres_apart (i j : Fin 3) (h : i ≠ j) :
    (1 / 144 : ℝ) + 1 / 144 ≤ |rightCentres i - rightCentres j| := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl h | norm_num [rightCentres]

end Ends

variable {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}

/-- The left tree with a cylinder at the seam. -/
abbrev seamedLeft (m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle) :
    BordismB ((circle.sum circle).sum circle) circle :=
  glue (glue (homSum m (𝟙 (CobBicat.of circle))) (cylinder (circle.sum circle))) m

/-- The right tree with a cylinder at the seam, read at the ends of the left tree. -/
abbrev seamedRight (m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle) :
    BordismB ((circle.sum circle).sum circle) circle :=
  BordismB.readIn (glue (glue (homSum (𝟙 (CobBicat.of circle)) m) (cylinder (circle.sum circle))) m)
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))

/-- The squeeze of the seamed left tree. -/
abbrev seamedLeftMap (m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle) :
    CollarDiffeo (seamedLeft m) (leftTree m) :=
  seamedDiffeo (homSum m (𝟙 (CobBicat.of circle))) m

/-- The squeeze of the seamed right tree. -/
abbrev seamedRightMap (m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle) :
    CollarDiffeo (seamedRight m) (BordismB.readIn (rightTree m)
      (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))) :=
  (seamedDiffeo (homSum (𝟙 (CobBicat.of circle)) m) m).relabelIn
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))

variable {ι : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}

section Model

variable (hM : IsTreeModels m ι ιC ιL ιR)
include hM

/-- The model of the seamed left tree. -/
theorem isAxialModel_seamedLeft :
    IsAxialModel (seamedLeft m) (ιL ∘ seamedLeftMap m)
      (fun y => (leftCentres (leftIndex y) : ℂ)) (Sum.elim (Sum.elim id id) id) (1 / 144) :=
  isAxialModel_comp hM.left _

/-- The model of the seamed right tree. -/
theorem isAxialModel_seamedRight :
    IsAxialModel (seamedRight m) (ιR ∘ seamedRightMap m)
      (fun y => (rightCentres (leftIndex y) : ℂ)) (Sum.elim (Sum.elim id id) id) (1 / 144) := by
  refine isAxialModel_comp ?_ _
  refine (congrArg₂ (fun c d => IsAxialModel (BordismB.readIn (rightTree m)
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))) ιR c d
      (1 / 144)) ?_ ?_).mpr (isAxialModel_readIn hM.right _)
  · funext y
    rcases y with (y | y) | y <;> rfl
  · funext y
    rcases y with (y | y) | y <;> rfl

/-- The seamed left tree is a disc with three holes. -/
theorem isHoledDisc_seamedLeft :
    IsHoledDisc (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144 :=
  isHoledDisc_of_isAxialModel (isAxialModel_seamedLeft hM) (fun _ => rfl)
    (fun i => (exists_leftIndex_dir i 1).imp fun _ h => h.1) (by norm_num) leftCentres_apart

/-- The seamed right tree is a disc with three holes. -/
theorem isHoledDisc_seamedRight :
    IsHoledDisc (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144 :=
  isHoledDisc_of_isAxialModel (isAxialModel_seamedRight hM) (fun _ => rfl)
    (fun i => (exists_leftIndex_dir i 1).imp fun _ h => h.1) (by norm_num) rightCentres_apart

/-- The circles of the seamed left tree are its ends. -/
theorem mem_rimPoints_seamedLeft_iff (x : (seamedLeft m).carrier) :
    x ∈ rimPoints (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144) ↔
      (∃ y, x = (seamedLeft m).inCollar (halfLineMk 0, y)) ∨
        ∃ w, x = (seamedLeft m).outCollar (halfLineMk 0, w) :=
  mem_rimPoints_iff_of_isAxialModel (isAxialModel_seamedLeft hM) (fun _ => rfl) (by norm_num)
    exists_leftIndex_dir x

/-- The circles of the seamed right tree are its ends. -/
theorem mem_rimPoints_seamedRight_iff (x : (seamedRight m).carrier) :
    x ∈ rimPoints (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144) ↔
      (∃ y, x = (seamedRight m).inCollar (halfLineMk 0, y)) ∨
        ∃ w, x = (seamedRight m).outCollar (halfLineMk 0, w) :=
  mem_rimPoints_iff_of_isAxialModel (isAxialModel_seamedRight hM) (fun _ => rfl) (by norm_num)
    exists_leftIndex_dir x

/-- The identity is on the axis over the mark. -/
private theorem im_identity {c : (cylinder circle).carrier}
    (hc : (cylinderDiffeomorph circle c).2 = (1 : Circle)) : (ιC c).im = 0 := by
  obtain ⟨τ, hτf, hτ⟩ := hM.exists_cylinderReflection
  obtain ⟨ρ, hρ⟩ := hτf.exists_apply_eq (isProduct_cylinder circle)
  have hinj : Injective ιC := fun a b e => Sum.inr_injective
    ((isGluing_glueL_glueR (homSum m (𝟙 (CobBicat.of circle))) m).injective_left
      (hM.left.isPlanarEmbedding.1 (by rw [hM.left_cylinder, hM.left_cylinder, e])))
  let c₀ := (cylinder circle).inCollar (halfLineMk 0, (1 : Circle))
  have h₀ : ιC c₀ = 1 / 12 := by
    have e : (1 / 4 : ℂ) + ιC c₀ / 12 =
        ((leftCentres 2 : ℝ) : ℂ) + ((1 / 144 : ℝ) : ℂ) * ((1 : Circle) : ℂ) :=
      (hM.left_cylinder c₀).symm.trans (hM.left.inCollar_zero (.inr (1 : Circle)))
    simp [leftCentres] at e
    linear_combination 12 * e
  have hmark : ∀ a : (cylinder circle).carrier,
      (cylinderDiffeomorph circle a).2 = (1 : Circle) →
        τ a = (cylinderDiffeomorph circle).symm
          ((cylinderDiffeomorph circle a).1, ρ (1 : Circle)) := fun a ha => by
    refine ((congrArg τ ((cylinderDiffeomorph circle).symm_apply_apply a)).symm.trans
      (hρ _ _)).trans ?_
    exact congrArg (fun y => (cylinderDiffeomorph circle).symm
      ((cylinderDiffeomorph circle a).1, ρ y)) ha
  have hρ1 : ρ (1 : Circle) = (1 : Circle) := by
    have hfix : τ c₀ = c₀ := hinj (by rw [hτ, h₀]; simp [Complex.conj_ofNat])
    exact congrArg Prod.snd ((cylinderDiffeomorph circle).symm.injective
      ((hmark c₀ rfl).symm.trans (hfix.trans
        ((cylinderDiffeomorph circle).symm_apply_apply c₀).symm)))
  have hfix : τ c = c := (hmark c hc).trans
    ((congrArg (fun y => (cylinderDiffeomorph circle).symm ((cylinderDiffeomorph circle c).1, y))
      (hρ1.trans hc.symm)).trans ((cylinderDiffeomorph circle).symm_apply_apply c))
  exact Complex.conj_eq_iff_im.1 ((hτ c).symm.trans (congrArg ιC hfix))

end Model

/-- The height along an outgoing collar of a pair of pants has one sign. -/
private theorem exists_im_outCollar (hs : IsStandardPants m ι) (s s' : EuclideanHalfSpace 1)
    (z : Circle) : ∃ a, 0 < a ∧
      (ι (m.outCollar (s', z)) / 12).im = a * (ι (m.outCollar (s, z))).im := by
  refine ⟨kappa (-halfLineCoord s') / (12 * kappa (-halfLineCoord s)),
    div_pos (kappa_pos _) (mul_pos (by norm_num) (kappa_pos _)), ?_⟩
  have e : ∀ t, (ι (m.outCollar (t, z))).im = kappa (-halfLineCoord t) * (z : ℂ).im := fun t =>
    (congrArg Complex.im (hs.outCollar_eq_polar (t, z))).trans (by simp [polar])
  have := (kappa_pos (-halfLineCoord s)).ne'
  rw [Complex.div_ofNat_im, e, e]
  field_simp

/-- The outgoing collar of a pair of pants over the mark is on the axis. -/
private theorem im_outCollar_mark (hs : IsStandardPants m ι) (s : EuclideanHalfSpace 1) :
    (ι (m.outCollar (s, (1 : Circle)))).im = 0 := by
  refine (congrArg Complex.im (hs.outCollar_eq_polar (s, (1 : Circle)))).trans ?_
  simp [polar]

section Left

variable (hM : IsTreeModels m ι ιC ιL ιR)
include hM

/-- The outer pants of the seamed left tree. -/
theorem seamedLeft_outer (w : m.carrier) :
    (ιL ∘ seamedLeftMap m) (glueR _ m w) = ι w :=
  (congrArg ιL (seamedDiffeo_glueR _ m w)).trans (hM.left_outer w)

/-- The inner pants of the seamed left tree: the height keeps its sign. -/
theorem seamedLeft_pants (hs : IsStandardPants m ι) (w : m.carrier) :
    ∃ a, 0 < a ∧ ((ιL ∘ seamedLeftMap m) (glueL _ m
      (glueL (homSum m (𝟙 (CobBicat.of circle))) _ (Sum.inl w)))).im = a * (ι w).im := by
  rcases seamedDiffeo_glueL (homSum m (𝟙 (CobBicat.of circle))) m (Sum.inl w) with
    e | ⟨s, s', z | z, hw, e⟩
  · refine ⟨1 / 12, by norm_num, ?_⟩
    rw [comp_apply, e, hM.left_pants]
    simp
    ring
  · obtain rfl : w = m.outCollar (s, z) := Sum.inl.inj hw
    obtain ⟨a, ha, hae⟩ := exists_im_outCollar hs s s' z
    refine ⟨a, ha, (congrArg Complex.im ((congrArg ιL e).trans (hM.left_pants (m.outCollar (s', z))))).trans ?_⟩
    simpa using hae
  · exact (Sum.inl_ne_inr hw).elim

/-- The outer pants off its outgoing end keeps its closed lower half. -/
theorem seamedLeft_outer_lower {w : m.carrier}
    (hw : ∀ z, w ≠ m.outCollar (halfLineMk 0, z)) (him : (ι w).im ≤ 0) :
    (glueR _ m w : (seamedLeft m).carrier) ∉
        rimPoints (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144) ∧
      ((ιL ∘ seamedLeftMap m) (glueR _ m w)).im ≤ 0 := by
  refine ⟨fun h => ?_, (seamedLeft_outer hM w).symm ▸ him⟩
  obtain ⟨z, hz⟩ := glueR_eq_end _ m ((mem_rimPoints_seamedLeft_iff hM _).1 h)
  exact hw z hz

/-- The inner pants off its incoming end keeps its closed lower half. -/
theorem seamedLeft_pants_lower (hs : IsStandardPants m ι) {w : m.carrier}
    (hw : ∀ y, w ≠ m.inCollar (halfLineMk 0, y)) (him : (ι w).im ≤ 0) :
    (glueL _ m (glueL (homSum m (𝟙 (CobBicat.of circle))) _ (Sum.inl w)) :
        (seamedLeft m).carrier) ∉
        rimPoints (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144) ∧
      ((ιL ∘ seamedLeftMap m) (glueL _ m
        (glueL (homSum m (𝟙 (CobBicat.of circle))) _ (Sum.inl w)))).im ≤ 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y | y, hy⟩ := glueL_glueL_eq_end _ m ((mem_rimPoints_seamedLeft_iff hM _).1 h)
    · exact hw y (Sum.inl.inj hy)
    · exact Sum.inl_ne_inr hy
  · obtain ⟨a, ha, e⟩ := seamedLeft_pants hM hs w
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le him

/-- The identity over the mark is on the axis, and only its start is on a circle. -/
theorem seamedLeft_cylinder {c : (cylinder circle).carrier}
    (hc : (cylinderDiffeomorph circle c).2 = (1 : Circle)) :
    ((ιL ∘ seamedLeftMap m) (glueL _ m
        (glueL (homSum m (𝟙 (CobBicat.of circle))) _ (Sum.inr c)))).im = 0 ∧
      ((glueL _ m (glueL (homSum m (𝟙 (CobBicat.of circle))) _ (Sum.inr c)) :
          (seamedLeft m).carrier) ∈
          rimPoints (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144) →
        c = (cylinder circle).inCollar (halfLineMk 0, (1 : Circle))) := by
  refine ⟨?_, fun h => ?_⟩
  · rcases seamedDiffeo_glueL (homSum m (𝟙 (CobBicat.of circle))) m (Sum.inr c) with
      e | ⟨s, s', z | z, hw, e⟩
    · rw [comp_apply, e, hM.left_cylinder]
      simp [im_identity hM hc]
    · exact (Sum.inr_ne_inl hw).elim
    · obtain rfl : c = (cylinder circle).outCollar (s, z) := Sum.inr.inj hw
      have hz : (cylinderDiffeomorph circle ((cylinder circle).outCollar (s', z))).2 =
          (1 : Circle) := hc
      refine (congrArg Complex.im ((congrArg ιL e).trans
        (hM.left_cylinder ((cylinder circle).outCollar (s', z))))).trans ?_
      simpa using im_identity hM hz
  · obtain ⟨y | y, hy⟩ := glueL_glueL_eq_end _ m ((mem_rimPoints_seamedLeft_iff hM _).1 h)
    · exact absurd hy Sum.inr_ne_inl
    · obtain rfl : c = (cylinder circle).inCollar (halfLineMk 0, y) := Sum.inr.inj hy
      exact congrArg (fun z => (cylinder circle).inCollar (halfLineMk 0, z)) hc

/-- The seam over the marks is on the axis, off the circles. -/
theorem seamedLeft_seam (hs : IsStandardPants m ι) {c : (cylinder (circle.sum circle)).carrier}
    (hc : Sum.elim id id (cylinderDiffeomorph (circle.sum circle) c).2 = (1 : Circle)) :
    ((ιL ∘ seamedLeftMap m) (glueL _ m
        (glueR (homSum m (𝟙 (CobBicat.of circle))) _ c))).im = 0 ∧
      (glueL _ m (glueR (homSum m (𝟙 (CobBicat.of circle))) _ c) : (seamedLeft m).carrier) ∉
        rimPoints (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144) := by
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨s, e⟩ := seamedDiffeo_seam (homSum m (𝟙 (CobBicat.of circle))) m c
    rw [comp_apply, e]
    obtain ⟨y | y, hy⟩ : ∃ y, (cylinderDiffeomorph (circle.sum circle) c).2 = y := ⟨_, rfl⟩ <;>
      rw [hy] at hc ⊢ <;> change y = (1 : Circle) at hc <;> subst hc
    · refine (congrArg Complex.im (hM.left_pants (m.outCollar (s, (1 : Circle))))).trans ?_
      simp [im_outCollar_mark hs]
    · refine (congrArg Complex.im
        (hM.left_cylinder ((cylinder circle).outCollar (s, (1 : Circle))))).trans ?_
      simp [im_identity hM (c := (cylinder circle).outCollar (s, (1 : Circle))) rfl]
  · rcases (mem_rimPoints_seamedLeft_iff hM _).1 h with ⟨y, hy⟩ | ⟨w, hw⟩
    · exact (glueL_glueR_ne_end _ m c).1 y hy
    · exact (glueL_glueR_ne_end _ m c).2 w hw

end Left

section Right

variable (hM : IsTreeModels m ι ιC ιL ιR)
include hM

/-- The outer pants of the seamed right tree. -/
theorem seamedRight_outer (w : m.carrier) :
    (ιR ∘ seamedRightMap m) (glueR _ m w) = ι w :=
  (congrArg ιR (seamedDiffeo_glueR _ m w)).trans (hM.right_outer w)

/-- The inner pants of the seamed right tree: the height keeps its sign. -/
theorem seamedRight_pants (hs : IsStandardPants m ι) (w : m.carrier) :
    ∃ a, 0 < a ∧ ((ιR ∘ seamedRightMap m) (glueL _ m
      (glueL (homSum (𝟙 (CobBicat.of circle)) m) _ (Sum.inr w)))).im = a * (ι w).im := by
  rcases seamedDiffeo_glueL (homSum (𝟙 (CobBicat.of circle)) m) m (Sum.inr w) with
    e | ⟨s, s', z | z, hw, e⟩
  · refine ⟨1 / 12, by norm_num, ?_⟩
    refine (congrArg Complex.im ((congrArg ιR e).trans (hM.right_pants _))).trans ?_
    simp
    ring
  · exact (Sum.inr_ne_inl hw).elim
  · obtain rfl : w = m.outCollar (s, z) := Sum.inr.inj hw
    obtain ⟨a, ha, hae⟩ := exists_im_outCollar hs s s' z
    refine ⟨a, ha, (congrArg Complex.im ((congrArg ιR e).trans (hM.right_pants (m.outCollar (s', z))))).trans ?_⟩
    simpa using hae

/-- The ends of the seamed right tree are those of the unread one. -/
private theorem end_of_mem_rimPoints {x : (seamedRight m).carrier}
    (h : x ∈ rimPoints (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)) :
    (∃ y, x = (glue (glue (homSum (𝟙 (CobBicat.of circle)) m) (cylinder (circle.sum circle)))
        m).inCollar (halfLineMk 0, y)) ∨
      ∃ w, x = (glue (glue (homSum (𝟙 (CobBicat.of circle)) m) (cylinder (circle.sum circle)))
        m).outCollar (halfLineMk 0, w) :=
  ((mem_rimPoints_seamedRight_iff hM x).1 h).imp (fun ⟨_, hy⟩ => ⟨_, hy⟩) id

/-- The outer pants off its outgoing end keeps its closed lower half. -/
theorem seamedRight_outer_lower {w : m.carrier}
    (hw : ∀ z, w ≠ m.outCollar (halfLineMk 0, z)) (him : (ι w).im ≤ 0) :
    (glueR _ m w : (seamedRight m).carrier) ∉
        rimPoints (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144) ∧
      ((ιR ∘ seamedRightMap m) (glueR _ m w)).im ≤ 0 := by
  refine ⟨fun h => ?_, (seamedRight_outer hM w).symm ▸ him⟩
  obtain ⟨z, hz⟩ := glueR_eq_end _ m (end_of_mem_rimPoints hM h)
  exact hw z hz

/-- The inner pants off its incoming end keeps its closed lower half. -/
theorem seamedRight_pants_lower (hs : IsStandardPants m ι) {w : m.carrier}
    (hw : ∀ y, w ≠ m.inCollar (halfLineMk 0, y)) (him : (ι w).im ≤ 0) :
    (glueL _ m (glueL (homSum (𝟙 (CobBicat.of circle)) m) _ (Sum.inr w)) :
        (seamedRight m).carrier) ∉
        rimPoints (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144) ∧
      ((ιR ∘ seamedRightMap m) (glueL _ m
        (glueL (homSum (𝟙 (CobBicat.of circle)) m) _ (Sum.inr w)))).im ≤ 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y | y, hy⟩ := glueL_glueL_eq_end _ m (end_of_mem_rimPoints hM h)
    · exact Sum.inr_ne_inl hy
    · exact hw y (Sum.inr.inj hy)
  · obtain ⟨a, ha, e⟩ := seamedRight_pants hM hs w
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le him

/-- The identity over the mark is on the axis, and only its start is on a circle. -/
theorem seamedRight_cylinder {c : (cylinder circle).carrier}
    (hc : (cylinderDiffeomorph circle c).2 = (1 : Circle)) :
    ((ιR ∘ seamedRightMap m) (glueL _ m
        (glueL (homSum (𝟙 (CobBicat.of circle)) m) _ (Sum.inl c)))).im = 0 ∧
      ((glueL _ m (glueL (homSum (𝟙 (CobBicat.of circle)) m) _ (Sum.inl c)) :
          (seamedRight m).carrier) ∈
          rimPoints (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144) →
        c = (cylinder circle).inCollar (halfLineMk 0, (1 : Circle))) := by
  refine ⟨?_, fun h => ?_⟩
  · rcases seamedDiffeo_glueL (homSum (𝟙 (CobBicat.of circle)) m) m (Sum.inl c) with
      e | ⟨s, s', z | z, hw, e⟩
    · refine (congrArg Complex.im ((congrArg ιR e).trans (hM.right_cylinder _))).trans ?_
      simp [im_identity hM hc]
    · obtain rfl : c = (cylinder circle).outCollar (s, z) := Sum.inl.inj hw
      have hz : (cylinderDiffeomorph circle ((cylinder circle).outCollar (s', z))).2 =
          (1 : Circle) := hc
      refine (congrArg Complex.im ((congrArg ιR e).trans
        (hM.right_cylinder ((cylinder circle).outCollar (s', z))))).trans ?_
      simpa using im_identity hM hz
    · exact (Sum.inl_ne_inr hw).elim
  · obtain ⟨y | y, hy⟩ := glueL_glueL_eq_end _ m (end_of_mem_rimPoints hM h)
    · obtain rfl : c = (cylinder circle).inCollar (halfLineMk 0, y) := Sum.inl.inj hy
      exact congrArg (fun z => (cylinder circle).inCollar (halfLineMk 0, z)) hc
    · exact absurd hy Sum.inl_ne_inr

/-- The seam over the marks is on the axis, off the circles. -/
theorem seamedRight_seam (hs : IsStandardPants m ι) {c : (cylinder (circle.sum circle)).carrier}
    (hc : Sum.elim id id (cylinderDiffeomorph (circle.sum circle) c).2 = (1 : Circle)) :
    ((ιR ∘ seamedRightMap m) (glueL _ m
        (glueR (homSum (𝟙 (CobBicat.of circle)) m) _ c))).im = 0 ∧
      (glueL _ m (glueR (homSum (𝟙 (CobBicat.of circle)) m) _ c) : (seamedRight m).carrier) ∉
        rimPoints (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144) := by
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨s, e⟩ := seamedDiffeo_seam (homSum (𝟙 (CobBicat.of circle)) m) m c
    refine (congrArg (fun z => (ιR z).im) e).trans ?_
    obtain ⟨y | y, hy⟩ : ∃ y, (cylinderDiffeomorph (circle.sum circle) c).2 = y := ⟨_, rfl⟩ <;>
      rw [hy] at hc ⊢ <;> change y = (1 : Circle) at hc <;> subst hc
    · refine (congrArg Complex.im
        (hM.right_cylinder ((cylinder circle).outCollar (s, (1 : Circle))))).trans ?_
      simp [im_identity hM (c := (cylinder circle).outCollar (s, (1 : Circle))) rfl]
    · refine (congrArg Complex.im (hM.right_pants (m.outCollar (s, (1 : Circle))))).trans ?_
      simp [im_outCollar_mark hs]
  · rcases end_of_mem_rimPoints hM h with ⟨y, hy⟩ | ⟨w, hw⟩
    · exact (glueL_glueR_ne_end _ m c).1 y hy
    · exact (glueL_glueR_ne_end _ m c).2 w hw

end Right

section Regroup

variable (P : CollarDiffeo (leftTree m) (BordismB.readIn (rightTree m)
  (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))))

/-- An isomorphism of the trees, read on the seamed trees. -/
def regroupSeamed : CollarDiffeo (seamedLeft m) (seamedRight m) :=
  ((seamedLeftMap m).trans P).trans (seamedRightMap m).symm

variable {P} {F : ℂ → ℂ}

/-- It is the same map of the plane. -/
theorem regroupSeamed_apply (hP : ∀ x, ιR (P x) = F (ιL x)) (x : (seamedLeft m).carrier) :
    (ιR ∘ seamedRightMap m) (regroupSeamed P x) = F ((ιL ∘ seamedLeftMap m) x) :=
  (congrArg ιR ((seamedRightMap m).toDiffeomorph.apply_symm_apply (P (seamedLeftMap m x)))).trans
    (hP _)

/-- The regrouping keeps the inner points of the closed lower half. -/
theorem regroupSeamed_lower (hM : IsTreeModels m ι ιC ιL ιR)
    (hF : ∀ z, F (conj z) = conj (F z)) (hP : ∀ x, ιR (P x) = F (ιL x))
    {x : (seamedLeft m).carrier}
    (hx : x ∉ rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144)
    (him : ((ιL ∘ seamedLeftMap m) x).im ≤ 0) :
    regroupSeamed P x ∉ rimPoints (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144) ∧
      ((ιR ∘ seamedRightMap m) (regroupSeamed P x)).im ≤ 0 :=
  let w : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩
  have hw : (w : ℂ).im < 0 := show (-Complex.I).im < 0 by norm_num
  lower_of_reflected (isAxialModel_seamedLeft hM) (isAxialModel_seamedRight hM)
    (fun _ => rfl) (fun _ => rfl) (fun i => (exists_leftIndex_dir i 1).imp fun _ h => h.1)
    (by norm_num) (by norm_num) leftCentres_apart exists_leftIndex_dir exists_leftIndex_dir
    (y := .inl (.inl w)) hw hw (regroupSeamed P) hF (regroupSeamed_apply hP) hx him

end Regroup

end ShortProofs.TuraevViroExtended

end
