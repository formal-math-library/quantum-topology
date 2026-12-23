import Canon.Models.InvarianceOfDomain.Header
import Mathlib.Topology.UnitInterval

noncomputable section

open Set Metric
open scoped unitInterval

namespace InvarianceOfDomain

/-- Local separation for a flat box, from invariance of domain in dimension `n + 1` (Hatcher,
Theorem 2B.3): the image of the open cube is open, and the image of the wall `u₀ = 0` splits it
into the images of the two open half-cubes, which are open, path-connected and disjoint. -/
theorem boxSeparates_of_invarianceOfDomainIn (n : ℕ) :
    InvarianceOfDomainIn (n + 1) → BoxSeparates n := by
  intro hIoD E _ _ _ hE κ hc hi W Wp Wm
  have hdim : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := Module.finrank_fin_fun ℝ
  have hopen : ∀ U ⊆ ball (0 : Fin (n + 1) → ℝ) 1, IsOpen U → IsOpen (κ '' U) := by
    intro U hU hUo
    exact hIoD _ E hdim hE U κ hUo (hc.mono (hU.trans ball_subset_closedBall))
      (hi.mono (hU.trans ball_subset_closedBall))
  have hlin : IsLinearMap ℝ (fun u : Fin (n + 1) → ℝ => u 0) := (LinearMap.proj 0).isLinear
  have hcont : Continuous (fun u : Fin (n + 1) → ℝ => u 0) := continuous_apply 0
  have hball : ∀ c : ℝ, |c| < 1 → (fun _ => c : Fin (n + 1) → ℝ) ∈ ball 0 1 := by
    intro c hc'
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    exact fun _ => (Real.norm_eq_abs c).symm ▸ hc'
  have hconn : ∀ U ⊆ ball (0 : Fin (n + 1) → ℝ) 1, Convex ℝ U → U.Nonempty →
      IsPathConnected (κ '' U) := fun U hU hUc hUn =>
    (hUc.isPathConnected hUn).image' (hc.mono (hU.trans ball_subset_closedBall))
  have hsame : ∀ a ∈ ball (0 : Fin (n + 1) → ℝ) 1, ∀ b ∈ ball (0 : Fin (n + 1) → ℝ) 1,
      κ a = κ b → a 0 = b 0 := fun a ha b hb hab =>
    congrFun (hi (ball_subset_closedBall ha) (ball_subset_closedBall hb) hab) 0
  refine ⟨hopen _ subset_rfl isOpen_ball,
    hopen _ inter_subset_left (isOpen_ball.inter (isOpen_lt continuous_const hcont)),
    hopen _ inter_subset_left (isOpen_ball.inter (isOpen_lt hcont continuous_const)),
    hconn _ inter_subset_left ((convex_ball 0 1).inter (convex_halfSpace_gt hlin 0))
      ⟨_, hball (1 / 2) (by norm_num), show (0 : ℝ) < 1 / 2 by norm_num⟩,
    hconn _ inter_subset_left ((convex_ball 0 1).inter (convex_halfSpace_lt hlin 0))
      ⟨_, hball (-1 / 2) (by norm_num), show (-1 / 2 : ℝ) < 0 by norm_num⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, ⟨ha, ha0⟩, rfl⟩ ⟨b, ⟨hb, hb0⟩, hab⟩
    have h := hsame b hb a ha hab
    have ha0' : 0 < a 0 := ha0
    have hb0' : b 0 < 0 := hb0
    linarith
  · ext y
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hwall⟩
      rcases lt_trichotomy (a 0) 0 with h | h | h
      · exact Or.inr ⟨a, ⟨ha, h⟩, rfl⟩
      · exact absurd ⟨a, ⟨ha, h⟩, rfl⟩ hwall
      · exact Or.inl ⟨a, ⟨ha, h⟩, rfl⟩
    · have hwall : ∀ a ∈ ball (0 : Fin (n + 1) → ℝ) 1, a 0 ≠ 0 →
          κ a ∉ κ '' (ball 0 1 ∩ {u | u 0 = 0}) := fun a ha h0 ⟨b, ⟨hb, hb0⟩, hab⟩ =>
        h0 ((hsame b hb a ha hab).symm.trans hb0)
      rintro (⟨a, ⟨ha, h⟩, rfl⟩ | ⟨a, ⟨ha, h⟩, rfl⟩)
      · exact ⟨⟨a, ha, rfl⟩, hwall a ha (ne_of_gt h)⟩
      · exact ⟨⟨a, ha, rfl⟩, hwall a ha (ne_of_lt h)⟩

/-- The open box `(-1, 1) × (-1, 1) × (0, 1)` inside the closed box `[-1, 1] × [-1, 1] × I` of
`RibbonDiagram.IsLocallyFlat` (coordinates `(u, v, s)`). -/
def openBox : Set (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 × I) :=
  {q | (q.1 : ℝ) ∈ Ioo (-1) 1 ∧ (q.2.1 : ℝ) ∈ Ioo (-1) 1 ∧ (q.2.2 : ℝ) ∈ Ioo 0 1}

/-- The cube `[-1, 1]³` onto the closed box, `(u, v, t) ↦ (u, v, (t + 1) / 2)`, clamped
outside the cube. -/
def boxOfCube (u : Fin 3 → ℝ) : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 × I :=
  (projIcc (-1) 1 (by norm_num) (u 0), projIcc (-1) 1 (by norm_num) (u 1),
    projIcc 0 1 zero_le_one ((u 2 + 1) / 2))

/-- The closed box back into the cube, `(u, v, s) ↦ (u, v, 2s - 1)`. -/
def cubeOfBox (q : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 × I) : Fin 3 → ℝ :=
  ![(q.1 : ℝ), (q.2.1 : ℝ), 2 * (q.2.2 : ℝ) - 1]

/-- The open square times `I`, as a subset of `ℝ³`: `((x, y), s) ↦ (x, y, s)`. -/
def squareToR3 (x : (Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1) × I) : Fin 3 → ℝ :=
  ![(x.1.1 : ℝ), (x.1.2 : ℝ), (x.2 : ℝ)]

/-- `boxOfCube` is continuous. -/
theorem continuous_boxOfCube : Continuous boxOfCube :=
  (continuous_projIcc.comp (continuous_apply 0)).prodMk
    ((continuous_projIcc.comp (continuous_apply 1)).prodMk
      (continuous_projIcc.comp (((continuous_apply 2).add continuous_const).div_const 2)))

/-- `squareToR3` is continuous. -/
theorem continuous_squareToR3 : Continuous squareToR3 :=
  (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).matrixVecCons
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).matrixVecCons
      ((continuous_subtype_val.comp continuous_snd).matrixVecCons continuous_const))

/-- `squareToR3` is injective. -/
theorem squareToR3_injective : Function.Injective squareToR3 := fun _ _ h =>
  Prod.ext (Prod.ext (Subtype.ext (congrFun h 0)) (Subtype.ext (congrFun h 1)))
    (Subtype.ext (congrFun h 2))

/-- `cubeOfBox` is a section of `boxOfCube`. -/
theorem boxOfCube_cubeOfBox (q : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 × I) :
    boxOfCube (cubeOfBox q) = q := by
  have h : (2 * (q.2.2 : ℝ) - 1 + 1) / 2 = q.2.2 := by ring
  refine Prod.ext (projIcc_val (by norm_num) _)
    (Prod.ext (projIcc_val (by norm_num) _) (Subtype.ext ?_))
  show (projIcc (0 : ℝ) 1 zero_le_one ((2 * (q.2.2 : ℝ) - 1 + 1) / 2) : ℝ) = q.2.2
  rw [h, projIcc_val zero_le_one]

/-- A point of the closed unit ball of `Fin 3 → ℝ` has its coordinates in `[-1, 1]`. -/
theorem mem_Icc_of_mem_closedBall {u : Fin 3 → ℝ} (hu : u ∈ closedBall 0 1) (i : Fin 3) :
    u i ∈ Icc (-1) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hu
  exact abs_le.1 ((Real.norm_eq_abs (u i)) ▸ hu i)

/-- `boxOfCube` on the closed cube, coordinate by coordinate. -/
theorem boxOfCube_coe {u : Fin 3 → ℝ} (hu : u ∈ closedBall 0 1) :
    ((boxOfCube u).1 : ℝ) = u 0 ∧ ((boxOfCube u).2.1 : ℝ) = u 1 ∧
      ((boxOfCube u).2.2 : ℝ) = (u 2 + 1) / 2 := by
  have h2 := mem_Icc_of_mem_closedBall hu 2
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  refine ⟨congrArg Subtype.val (projIcc_of_mem hle (mem_Icc_of_mem_closedBall hu 0)),
    congrArg Subtype.val (projIcc_of_mem hle (mem_Icc_of_mem_closedBall hu 1)),
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨?_, ?_⟩)⟩
  · linarith [h2.1]
  · linarith [h2.2]

/-- `cubeOfBox` is a retraction of `boxOfCube` on the closed cube. -/
theorem cubeOfBox_boxOfCube {u : Fin 3 → ℝ} (hu : u ∈ closedBall 0 1) :
    cubeOfBox (boxOfCube u) = u := by
  obtain ⟨h0, h1, h2⟩ := boxOfCube_coe hu
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · show 2 * ((boxOfCube u).2.2 : ℝ) - 1 = u 2
    rw [h2]
    ring

/-- `boxOfCube` carries the open cube cut by a condition on `u₀` onto the open box cut by the same
condition on `u`. -/
theorem boxOfCube_image (c : ℝ → Prop) :
    boxOfCube '' (ball 0 1 ∩ {u | c (u 0)}) = openBox ∩ {q | c q.1} := by
  ext q
  constructor
  · rintro ⟨u, ⟨hu, hc⟩, rfl⟩
    obtain ⟨h0, h1, h2⟩ := boxOfCube_coe (ball_subset_closedBall hu)
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at hu
    have hu' : ∀ i, -1 < u i ∧ u i < 1 := fun i => abs_lt.1 ((Real.norm_eq_abs (u i)) ▸ hu i)
    refine ⟨⟨h0 ▸ hu' 0, h1 ▸ hu' 1, ?_, ?_⟩,
      show c ((boxOfCube u).1 : ℝ) from h0 ▸ hc⟩
    · rw [h2]
      linarith [(hu' 2).1]
    · rw [h2]
      linarith [(hu' 2).2]
  · rintro ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨hs1, hs2⟩⟩, hc⟩
    refine ⟨cubeOfBox q, ⟨?_, hc⟩, boxOfCube_cubeOfBox q⟩
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    fin_cases i
    · exact ⟨hu1, hu2⟩
    · exact ⟨hv1, hv2⟩
    · show -1 < 2 * (q.2.2 : ℝ) - 1 ∧ 2 * (q.2.2 : ℝ) - 1 < 1
      exact ⟨by linarith [hs1], by linarith [hs2]⟩

/-- Local separation for the boxes of `RibbonDiagram.IsLocallyFlat` over the open square
`S = (0, 1) × (0, 1)`, from invariance of domain in dimension 3 (Hatcher, Theorem 2B.3). For
`κ : [-1, 1] × [-1, 1] × I → S × I` continuous and injective, the image `W` of the open box
`(-1, 1) × (-1, 1) × (0, 1)` is open in `S × I`; the images of its halves `u > 0` and `u < 0` are
open, path-connected and disjoint, and their union is `W` minus the image of the wall `u = 0`. -/
theorem boxSeparates_square_of_invarianceOfDomainIn (h : InvarianceOfDomainIn 3)
    (κ : C(Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 × unitInterval,
      (Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1) × unitInterval))
    (hκ : Function.Injective κ) :
    let W := κ '' openBox
    let Wpos := κ '' (openBox ∩ {p | 0 < (p.1 : ℝ)})
    let Wneg := κ '' (openBox ∩ {p | (p.1 : ℝ) < 0})
    IsOpen W ∧ IsOpen Wpos ∧ IsOpen Wneg ∧ IsPathConnected Wpos ∧ IsPathConnected Wneg ∧
      Disjoint Wpos Wneg ∧ W \ κ '' (openBox ∩ {q | (q.1 : ℝ) = 0}) = Wpos ∪ Wneg := by
  intro W Wp Wm
  have hg : Continuous (squareToR3 ∘ κ ∘ boxOfCube) :=
    continuous_squareToR3.comp (κ.continuous.comp continuous_boxOfCube)
  have hgi : InjOn (squareToR3 ∘ κ ∘ boxOfCube) (closedBall 0 1) := fun a ha b hb hab => by
    rw [← cubeOfBox_boxOfCube ha, ← cubeOfBox_boxOfCube hb, hκ (squareToR3_injective hab)]
  obtain ⟨hW, hWp, hWm, -, -, -, -⟩ :=
    boxSeparates_of_invarianceOfDomainIn 2 h (Fin 3 → ℝ) (Module.finrank_fin_fun ℝ) _
      hg.continuousOn hgi
  have key : ∀ c : ℝ → Prop, κ '' (openBox ∩ {q | c q.1}) =
      squareToR3 ⁻¹' ((squareToR3 ∘ κ ∘ boxOfCube) '' (ball 0 1 ∩ {u | c (u 0)})) := by
    intro c
    rw [image_comp, image_comp, boxOfCube_image, squareToR3_injective.preimage_image]
  have keyW := key (fun _ => True)
  simp only [ofPred_true, inter_univ] at keyW
  have hpc : ∀ c : ℝ → Prop, Convex ℝ {u : Fin 3 → ℝ | c (u 0)} →
      (ball (0 : Fin 3 → ℝ) 1 ∩ {u | c (u 0)}).Nonempty →
      IsPathConnected (κ '' (openBox ∩ {q | c q.1})) := fun c hcc hne => by
    rw [← boxOfCube_image, ← image_comp]
    exact ((convex_ball 0 1).inter hcc).isPathConnected hne |>.image
      (κ.continuous.comp continuous_boxOfCube)
  have hlin : IsLinearMap ℝ (fun u : Fin 3 → ℝ => u 0) := (LinearMap.proj 0).isLinear
  have hball : ∀ c : ℝ, |c| < 1 → (fun _ => c : Fin 3 → ℝ) ∈ ball 0 1 := fun c hc' => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    exact fun _ => (Real.norm_eq_abs c).symm ▸ hc'
  refine ⟨(congrArg IsOpen keyW).mpr (hW.preimage continuous_squareToR3),
    (congrArg IsOpen (key fun x => 0 < x)).mpr (hWp.preimage continuous_squareToR3),
    (congrArg IsOpen (key fun x => x < 0)).mpr (hWm.preimage continuous_squareToR3),
    hpc (fun x => 0 < x) (convex_halfSpace_gt hlin 0)
      ⟨_, hball (1 / 2) (by norm_num), show (0 : ℝ) < 1 / 2 by norm_num⟩,
    hpc (fun x => x < 0) (convex_halfSpace_lt hlin 0)
      ⟨_, hball (-1 / 2) (by norm_num), show (-1 / 2 : ℝ) < 0 by norm_num⟩, ?_, ?_⟩
  · rw [disjoint_image_iff hκ, Set.disjoint_left]
    rintro q ⟨-, h1⟩ ⟨-, h2⟩
    rw [mem_ofPred_eq] at h1 h2
    exact lt_asymm h1 h2
  · show κ '' openBox \ κ '' _ = κ '' _ ∪ κ '' _
    rw [← image_sdiff hκ, ← image_union]
    congr 1
    ext q
    constructor
    · rintro ⟨hq, hwall⟩
      rcases lt_trichotomy (q.1 : ℝ) 0 with h' | h' | h'
      · exact Or.inr ⟨hq, h'⟩
      · exact absurd ⟨hq, h'⟩ hwall
      · exact Or.inl ⟨hq, h'⟩
    · rintro (⟨hq, h'⟩ | ⟨hq, h'⟩)
      · exact ⟨hq, fun hw => (ne_of_gt h') hw.2⟩
      · exact ⟨hq, fun hw => (ne_of_lt h') hw.2⟩

end InvarianceOfDomain
