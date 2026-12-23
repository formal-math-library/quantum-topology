import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.AxisCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SheetLift
import Canon.Other.Proofs.Manifold.Hyperbolic.Deformation

/-!
# Sheets in the ends of developed structures

Near a tube about the axis or high in a horoball the developing map of an end has sheets whose
images are convex cones of forms that contain the direction of `∞`. So a straight simplex with a
vertex at `∞` and the others developed from such a sheet lifts to it, and as deep points of the end
leave every compact set, the translates of the lift are locally finite.

## Main results

* `Canon.UpperHalfSpace3.exists_dist_smul_notMem`: short paths to translates avoid compact sets.
* `Canon.UpperHalfSpace3.exists_tubeSheet`, `Canon.UpperHalfSpace3.exists_horoballSheet`
-/

noncomputable section

open Set Matrix Topology Metric
open scoped MatrixGroups

namespace Canon

/-- A continuous lift of an open map through a local homeomorphism is an open map. -/
theorem isOpen_image_of_comp {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) {ψ : P → X} {U : Set P}
    (hU : IsOpen U) (hψ : ContinuousOn ψ U)
    (himg : ∀ V, IsOpen V → V ⊆ U → IsOpen (f ∘ ψ '' V)) : IsOpen (ψ '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he, hfe⟩ := hf (ψ x)
  set V := U ∩ ψ ⁻¹' e.source
  have hV : IsOpen V := hψ.isOpen_inter_preimage hU e.open_source
  have heq : ψ '' V = e.symm '' (f ∘ ψ '' V) := by
    rw [image_image]
    refine image_congr fun y hy => ?_
    rw [Function.comp_apply, hfe, e.left_inv hy.2]
  have ht : f ∘ ψ '' V ⊆ e.target := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Function.comp_apply, hfe]
    exact e.map_source hy.2
  refine Filter.mem_of_superset (IsOpen.mem_nhds (s := ψ '' V) ?_ ⟨x, ⟨hx, he⟩, rfl⟩)
    (image_mono inter_subset_left)
  rw [heq]
  exact e.symm.isOpen_image_of_subset_source (himg V hV inter_subset_left) ht

namespace UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {D : HyperbolicDevelopingPair Γ}

/-- A path that develops close to the image of its first point and ends at a translate of it
starts outside the translates of a given compact set. -/
theorem exists_dist_smul_notMem (D : HyperbolicDevelopingPair Γ) {K : Set UpperHalfSpace3}
    (hK : IsCompact K) : ∃ δ > 0, ∀ c : ℝ → UpperHalfSpace3, ContinuousOn c (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, dist (D.developingMap (c t)) (D.developingMap (c 0)) < δ) →
      ∀ γ' : Γ, γ' ≠ 1 → c 1 = γ' • c 0 → ∀ γ : Γ, γ • c 0 ∉ K := by
  choose e he hfe using D.isLocalHomeomorph
  choose U hUo hU hUd using D.isUniformizingGroup.exists_nhds_disjoint_smul
  have hO : ∀ p, IsOpen ((e p).source ∩ U p) := fun p => (e p).open_source.inter (hUo p)
  have hball : ∀ p, ∃ d > 0,
      ball (D.developingMap p) (2 * d) ⊆ D.developingMap '' ((e p).source ∩ U p) := fun p => by
    obtain ⟨d, hd, hsub⟩ := isOpen_iff.1 (D.isLocalHomeomorph.isOpenMap _ (hO p)) _
      (mem_image_of_mem _ ⟨he p, hU p⟩)
    exact ⟨d / 2, half_pos hd, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  choose d hd hsub using hball
  set N : UpperHalfSpace3 → Set UpperHalfSpace3 := fun p =>
    ((e p).source ∩ U p) ∩ D.developingMap ⁻¹' ball (D.developingMap p) (d p)
  have hNo : ∀ p, IsOpen (N p) := fun p =>
    (hO p).inter (isOpen_ball.preimage D.isLocalHomeomorph.continuous)
  have hNmem : ∀ p, p ∈ N p := fun p => by
    simp only [N, mem_inter_iff, mem_preimage, mem_ball, dist_self]
    exact ⟨⟨he p, hU p⟩, hd p⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover N hNo fun p _ => mem_iUnion.2 ⟨p, hNmem p⟩
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ p ∈ F, δ ≤ d p := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨q, hq, hmin⟩ := F.exists_min_image d hne
      exact ⟨d q, hd q, hmin⟩
  refine ⟨δ, hδ, fun c hc hdist γ' hγ' hend γ hγ => ?_⟩
  -- move the path by the translation
  set b : ℝ → UpperHalfSpace3 := fun t => γ • c t
  have hb : ContinuousOn b (Icc 0 1) := (continuous_const_smul γ).comp_continuousOn hc
  obtain ⟨p, hp, hbp⟩ := mem_iUnion₂.1 (hF hγ)
  have hbD : ∀ t ∈ Icc (0 : ℝ) 1,
      D.developingMap (b t) ∈ ball (D.developingMap p) (2 * d p) := fun t ht => by
    refine mem_ball.2 ((dist_triangle _ (D.developingMap (b 0)) _).trans_lt ?_)
    have h2 : dist (D.developingMap (b t)) (D.developingMap (b 0)) < δ := by
      simp only [b, D.map_smul, (D.holonomy γ).dist_eq]
      exact hdist t ht
    have h3 : dist (D.developingMap (b 0)) (D.developingMap p) < d p := mem_ball.1 hbp.2
    linarith [hδle p hp]
  set S : Set (Icc (0 : ℝ) 1) := {t | b t ∈ (e p).source ∩ U p}
  have hbc : Continuous fun t : Icc (0 : ℝ) 1 => b t :=
    continuousOn_iff_continuous_domRestrict.1 hb
  have hS : S = {t : Icc (0 : ℝ) 1 | (e p).symm (D.developingMap (b t)) = b t} := by
    ext t
    obtain ⟨o, ho, hot⟩ := hsub p (hbD t t.2)
    constructor
    · intro h
      show (e p).symm (D.developingMap (b t)) = b t
      rw [hfe p]
      exact (e p).left_inv h.1
    · intro h
      show b t ∈ (e p).source ∩ U p
      rw [← h, ← hot, hfe p, (e p).left_inv ho.1]
      exact ho
  have hclopen : IsClopen S := by
    refine ⟨?_, (hO p).preimage hbc⟩
    rw [hS]
    refine isClosed_eq ((e p).continuousOn_symm.comp_continuous
      (D.isLocalHomeomorph.continuous.comp hbc) fun t => ?_) hbc
    obtain ⟨o, ho, hot⟩ := hsub p (hbD t t.2)
    show D.developingMap (b t) ∈ (e p).target
    rw [← hot, hfe p]
    exact (e p).map_source ho.1
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hall := hclopen.eq_univ ⟨⟨0, by simp⟩, show b 0 ∈ (e p).source ∩ U p from hbp.1⟩
  have h1 : b 1 ∈ (e p).source ∩ U p := eq_univ_iff_forall.1 hall ⟨1, by simp⟩
  refine hγ' ?_
  have h := hUd p (γ * γ' * γ⁻¹) (b 0) hbp.1.2 (by
    rw [mul_smul, mul_smul, inv_smul_smul, ← hend]
    exact h1.2)
  rwa [mul_inv_eq_one, mul_eq_left] at h

/-- The form of `∞`. -/
def infinityForm : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- High up there are sheets around all points that avoid the translates of a given compact set
and have, with finitely many of their points, the lifts of the join of the images of these with
`∞`, which the compact sets meet finitely often. -/
def HasEndSheets (D : HyperbolicDevelopingPair Γ) : Prop :=
  ∀ K₀, IsCompact K₀ → ∃ H : ℝ, 0 < H ∧ ∀ q : UpperHalfSpace3, H < q.height →
    ∃ W, IsOpen W ∧ q ∈ W ∧ InjOn D.developingMap W ∧ (∀ y ∈ W, ∀ γ : Γ, γ • y ∉ K₀) ∧
    ∀ (n : ℕ) (p : Fin n → UpperHalfSpace3), (∀ j, p j ∈ W) →
      coneRegion (spanCone (Fin.cons infinityForm fun j => lorentzPoint (D.developingMap (p j))))
          ⊆ D.developingMap '' W ∧
        ∀ K, IsCompact K → {γ : Γ | ∃ y ∈ W, D.developingMap y ∈ coneRegion (spanCone
          (Fin.cons infinityForm fun j => lorentzPoint (D.developingMap (p j)))) ∧
            γ • y ∈ K}.Finite

/-- The entries of the forms of a point. -/
theorem lorentzPoint_apply (z : UpperHalfSpace3) :
    lorentzPoint z 0 = z.height⁻¹ * (‖z.base‖ ^ 2 + z.height ^ 2) ∧
      lorentzPoint z 1 = z.height⁻¹ ∧ lorentzPoint z 2 = z.height⁻¹ * z.base.re ∧
        lorentzPoint z 3 = z.height⁻¹ * z.base.im := by
  simp [lorentzPoint_eq, Complex.sq_norm]

/-- A sheet with the image of a cone containing the direction of `∞`, in which bounded parts are
met finitely often, has the joins. -/
theorem endSheet_spec {W : Set UpperHalfSpace3} {G : SL(2, ℂ)} (hG : G 1 0 = 0)
    {C : Set (Fin 4 → ℝ)} (hC : Convex ℝ C) (hsmul : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C)
    (hξ : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → x + t • infinityForm ∈ C)
    (himg : D.developingMap '' W = (G • ·) '' coneRegion C)
    (hbox : ∀ K, IsCompact K → ∀ B : ℝ, 0 < B → ∃ L, IsCompact L ∧ ∀ y ∈ W, ∀ z,
      D.developingMap y = G • z → ‖z.base‖ ≤ B → 1 ≤ B * (‖z.base‖ ^ 2 + z.height ^ 2) →
        (∃ γ : Γ, γ • y ∈ K) → y ∈ L)
    {n : ℕ} (p : Fin n → UpperHalfSpace3) (hp : ∀ j, p j ∈ W) :
    coneRegion (spanCone (Fin.cons infinityForm fun j => lorentzPoint (D.developingMap (p j))))
        ⊆ D.developingMap '' W ∧
      ∀ K, IsCompact K → {γ : Γ | ∃ y ∈ W, D.developingMap y ∈ coneRegion (spanCone
        (Fin.cons infinityForm fun j => lorentzPoint (D.developingMap (p j)))) ∧
          γ • y ∈ K}.Finite := by
  have hz : ∀ j, ∃ z, lorentzPoint z ∈ C ∧ D.developingMap (p j) = G • z := fun j => by
    obtain ⟨z, hz, he⟩ := himg ▸ mem_image_of_mem D.developingMap (hp j)
    exact ⟨z, hz, he.symm⟩
  choose z hzC hzD using hz
  set a : ℝ := Complex.normSq ((G⁻¹ : SL(2, ℂ)) 0 0)
  have hfix : congrMatrix (G⁻¹ : SL(2, ℂ)) *ᵥ infinityForm = a • infinityForm := by
    rw [congrMatrix_mulVec]
    funext k
    fin_cases k <;>
      simp [formCoords, coordForm, infinityForm, a, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hG, Complex.normSq_apply]
  have key : ∀ y ∈ coneRegion (spanCone
      (Fin.cons infinityForm fun j => lorentzPoint (D.developingMap (p j)))),
      ∃ (t₀ : ℝ) (t : Fin n → ℝ), 0 ≤ t₀ ∧ (∀ j, 0 ≤ t j) ∧ 0 < ∑ j, t j ∧
        lorentzPoint (G⁻¹ • y) = ∑ j, t j • lorentzPoint (z j) + t₀ • infinityForm := by
    rintro y ⟨t, ht, hty⟩
    have h : lorentzPoint (G⁻¹ • y) =
        ∑ j : Fin n, t j.succ • lorentzPoint (z j) + (t 0 * a) • infinityForm := by
      rw [lorentzPoint_smul, ← hty, Fin.sum_univ_succ, Matrix.mulVec_add, Matrix.mulVec_sum]
      simp only [Fin.cons_zero, Fin.cons_succ, Matrix.mulVec_smul, hfix, hzD, smul_smul,
        ← lorentzPoint_smul, inv_mul_cancel, one_smul]
      rw [add_comm]
    refine ⟨t 0 * a, fun j => t j.succ, mul_nonneg (ht 0) (Complex.normSq_nonneg _),
      fun j => ht _, (Finset.sum_nonneg fun j _ => ht _).lt_of_ne fun h0 => ?_, h⟩
    have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ht _).1 h0.symm
    have h1 := congrFun h 1
    rw [(lorentzPoint_apply _).2.1] at h1
    simp [infinityForm, fun j : Fin n => ht0 j (Finset.mem_univ _),
      (G⁻¹ • y).height_pos.ne'] at h1
  have hmem : ∀ y ∈ coneRegion (spanCone
      (Fin.cons infinityForm fun j => lorentzPoint (D.developingMap (p j)))),
      G⁻¹ • y ∈ coneRegion C := by
    intro y hy
    obtain ⟨t₀, t, ht₀, ht, hS, h⟩ := key y hy
    show lorentzPoint _ ∈ C
    rw [h]
    refine hξ _ ?_ t₀ ht₀
    convert hsmul _ (hC.sum_mem (t := Finset.univ) (w := fun j => t j / ∑ i, t i)
      (fun j _ => div_nonneg (ht j) hS.le) (by rw [← Finset.sum_div, div_self hS.ne'])
      fun j _ => hzC j) _ hS using 1
    simp only [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hS.ne']
  refine ⟨fun y hy => himg ▸ ⟨G⁻¹ • y, hmem y hy, smul_inv_smul G y⟩, fun K hK => ?_⟩
  set B := 1 + ∑ j, (‖(z j).base‖ + 1 / (‖(z j).base‖ ^ 2 + (z j).height ^ 2))
  have hpos : ∀ j, 0 < ‖(z j).base‖ ^ 2 + (z j).height ^ 2 := fun j =>
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (z j).height_pos 2)
  have hB : ∀ j, ‖(z j).base‖ ≤ B ∧ 1 ≤ B * (‖(z j).base‖ ^ 2 + (z j).height ^ 2) := fun j => by
    have hle := Finset.single_le_sum (f := fun i =>
      ‖(z i).base‖ + 1 / (‖(z i).base‖ ^ 2 + (z i).height ^ 2))
      (fun i _ => add_nonneg (norm_nonneg _) (one_div_pos.2 (hpos i)).le) (Finset.mem_univ j)
    refine ⟨?_, ?_⟩
    · linarith [one_div_pos.2 (hpos j)]
    · rw [← div_le_iff₀ (hpos j)]
      linarith [norm_nonneg (z j).base]
  have hB0 : 0 < B := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ =>
    add_nonneg (norm_nonneg _) (one_div_pos.2 (hpos i)).le)
  obtain ⟨L, hL, hLbox⟩ := hbox K hK B hB0
  have := D.isUniformizingGroup.properlyDiscontinuous
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hL hK).subset ?_
  rintro γ ⟨y, hy, hyc, hγ⟩
  obtain ⟨t₀, t, ht₀, ht, hS, h⟩ := key _ hyc
  set x := G⁻¹ • D.developingMap y
  set c : Fin n → ℝ := fun j => t j * (z j).height⁻¹
  have hc : ∀ j, 0 ≤ c j := fun j => mul_nonneg (ht j) (inv_pos.2 (z j).height_pos).le
  have e : ∀ k, lorentzPoint x k = ∑ j, t j * lorentzPoint (z j) k + t₀ * infinityForm k :=
    fun k => by rw [h]; simp [Finset.sum_apply]
  have e1 : x.height⁻¹ = ∑ j, c j := by
    rw [← (lorentzPoint_apply x).2.1, e]
    simp [infinityForm, (lorentzPoint_apply _).2.1, c]
  have e23 : ((x.height⁻¹ : ℝ) : ℂ) * x.base = ∑ j, (c j : ℂ) * (z j).base := by
    apply Complex.ext <;>
      simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    · rw [← (lorentzPoint_apply x).2.2.1, e]
      simp [infinityForm, (lorentzPoint_apply _).2.2.1, c, mul_assoc]
    · rw [← (lorentzPoint_apply x).2.2.2, e]
      simp [infinityForm, (lorentzPoint_apply _).2.2.2, c, mul_assoc]
  refine ⟨γ • y, ⟨⟨y, hLbox y hy x (smul_inv_smul G _).symm ?_ ?_ ⟨γ, hγ⟩, rfl⟩, hγ⟩⟩
  · refine le_of_mul_le_mul_left ?_ (inv_pos.2 x.height_pos)
    calc x.height⁻¹ * ‖x.base‖ = ‖∑ j, (c j : ℂ) * (z j).base‖ := by
          rw [← e23, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 x.height_pos)]
      _ ≤ ∑ j, c j * B := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc j)]
          exact mul_le_mul_of_nonneg_left (hB j).1 (hc j))
      _ = x.height⁻¹ * B := by rw [e1, Finset.sum_mul]
  · refine le_of_mul_le_mul_left ?_ (inv_pos.2 x.height_pos)
    rw [mul_one, mul_left_comm, ← (lorentzPoint_apply x).1, e, e1]
    calc ∑ j, c j ≤ ∑ j, B * (t j * lorentzPoint (z j) 0) := Finset.sum_le_sum fun j _ => by
          rw [(lorentzPoint_apply _).1, show B * (t j * ((z j).height⁻¹ *
            (‖(z j).base‖ ^ 2 + (z j).height ^ 2))) =
              c j * (B * (‖(z j).base‖ ^ 2 + (z j).height ^ 2)) by ring]
          exact le_mul_of_one_le_right (hc j) (hB j).2
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (by simp [infinityForm, ht₀])) hB0.le

/-- A tube about the axis has sheets around its points. -/
theorem exists_tubeSheet {G : SL(2, ℂ)} (hG : G 1 0 = 0) {R : ℝ} {ψ : ℝ × ℂ → UpperHalfSpace3}
    (hψ : ContinuousOn ψ (Ioo 0 R ×ˢ univ))
    (hD : ∀ r ∈ Ioo 0 R, ∀ w, D.developingMap (ψ (r, w)) = G • axisCoordinates r w)
    (hdeep : ∀ K, IsCompact K → ∃ ε > 0,
      ∀ r ∈ Ioo 0 ε, r < R → ∀ w, ∀ γ : Γ, γ • ψ (r, w) ∉ K)
    {q : UpperHalfSpace3} (hq : q ∈ ψ '' (Ioo 0 R ×ˢ univ)) :
    ∃ W, IsOpen W ∧ q ∈ W ∧ InjOn D.developingMap W ∧ W ⊆ ψ '' (Ioo 0 R ×ˢ univ) ∧
      ∀ (n : ℕ) (p : Fin n → UpperHalfSpace3), (∀ j, p j ∈ W) →
        coneRegion (spanCone (Fin.cons infinityForm fun j => lorentzPoint (D.developingMap (p j))))
            ⊆ D.developingMap '' W ∧
          ∀ K, IsCompact K → {γ : Γ | ∃ y ∈ W, D.developingMap y ∈ coneRegion (spanCone
            (Fin.cons infinityForm fun j => lorentzPoint (D.developingMap (p j)))) ∧
              γ • y ∈ K}.Finite := by
  obtain ⟨⟨r₀, w₀⟩, ⟨⟨hr₀, hr₀R⟩, -⟩, rfl⟩ := hq
  set R' := (r₀ + R) / 2 with hR'
  have hR'R : R' < R := by rw [hR']; simp only at hr₀R; linarith
  have hR'0 : r₀ < R' := by rw [hR']; simp only at hr₀R; linarith
  have hR'pos : 0 < R' := lt_trans hr₀ hR'0
  set u : ℂ := (w₀.im : ℂ) * Complex.I
  set d := dilationMatrix (Units.mk0 (Complex.exp (u / 2)) (Complex.exp_ne_zero _))
  set φ : ℝ × ℂ → UpperHalfSpace3 := fun x => ψ (x.1, x.2 + u) with hφdef
  set S : Set (ℝ × ℂ) := Ioo 0 R' ×ˢ (Complex.im ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2)) with hSdef
  have hφ : ContinuousOn φ (Ioo 0 R ×ˢ univ) := hψ.comp (by fun_prop) fun x hx => ⟨hx.1, trivial⟩
  have hSR : S ⊆ Ioo 0 R ×ˢ univ := fun x hx => ⟨⟨hx.1.1, hx.1.2.trans hR'R⟩, trivial⟩
  have hDφ : ∀ x ∈ S,
      D.developingMap (φ x) = (G * d) • axisCoordinates x.1 x.2 := fun x hx => by
    rw [mul_smul, dilationMatrix_smul_axisCoordinates]
    exact hD _ (hSR hx).1 _
  have hSo : IsOpen S := isOpen_Ioo.prod (isOpen_Ioo.preimage Complex.continuous_im)
  have him : ∀ x ∈ S, x.2.im ∈ Ioc (-Real.pi) Real.pi := fun x hx => by
    have h1 := hx.2.1; have h2 := hx.2.2
    constructor <;> linarith [Real.pi_pos]
  refine ⟨φ '' S, isOpen_image_of_comp D.isLocalHomeomorph hSo (hφ.mono hSR) (fun V hV hVS => ?_),
    ⟨(r₀, (w₀.re : ℂ)), ⟨⟨hr₀, hR'0⟩, by simp [Real.pi_pos]⟩, by
      simp only [hφdef, u, Complex.re_add_im]⟩, ?_, ?_, fun n p hp => ?_⟩
  · rw [show D.developingMap ∘ φ '' V =
      ((G * d) • ·) '' ((fun x => axisCoordinates x.1 x.2) '' V) by
        rw [image_image]; exact image_congr fun x hx => hDφ x (hVS hx)]
    exact (toIsometryEquiv (G * d)).toHomeomorph.isOpenMap _
      (isOpen_image_axisCoordinates hV fun x hx => (hVS hx).1.1)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hDφ x hx, hDφ y hy] at h
    have h' := congrArg axisInverse (MulAction.injective (G * d) h)
    rw [axisInverse_axisCoordinates hx.1.1 (him x hx),
      axisInverse_axisCoordinates hy.1.1 (him y hy)] at h'
    rw [show x = y from h']
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(x.1, x.2 + u), ⟨(hSR hx).1, trivial⟩, rfl⟩
  set T := Real.tanh R'
  have hT : 0 < T := by
    simp only [T, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hR'pos) (Real.cosh_pos R')
  have hlt : ∀ r, 0 < r → (Real.tanh r < T ↔ r < R') := fun r hr => by
    simp only [T, Real.tanh_eq_sinh_div_cosh]
    rw [div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _), ← sub_pos (a := Real.sinh R' * _),
      show Real.sinh R' * Real.cosh r - Real.sinh r * Real.cosh R' = Real.sinh (R' - r) by
        rw [Real.sinh_sub]; ring, Real.sinh_pos_iff, sub_pos]
  set C : Set (Fin 4 → ℝ) := {x | ![x 0, x 1, x 2 / T, x 3 / T] ∈ timelike ∧ 0 < x 2}
  let L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
    { toFun := fun x => ![x 0, x 1, x 2 / T, x 3 / T]
      map_add' := fun x y => by funext k; fin_cases k <;> simp [add_div]
      map_smul' := fun c x => by funext k; fin_cases k <;> simp [mul_div_assoc] }
  have hmemC : ∀ z : UpperHalfSpace3, z ∈ coneRegion C ↔
      0 < z.base.re ∧ ‖z.base‖ ^ 2 < T ^ 2 * (‖z.base‖ ^ 2 + z.height ^ 2) := fun z => by
    obtain ⟨e0, e1, e2, e3⟩ := lorentzPoint_apply z
    have hh := inv_pos.2 z.height_pos
    simp only [coneRegion, C, timelike, mem_ofPred_eq, e0, e1, e2, e3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_pos_iff_of_pos_left hh]
    rw [Complex.sq_norm, Complex.normSq_apply]
    field_simp
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h', (div_lt_div_iff_of_pos_right (pow_pos z.height_pos 2)).1 h.2⟩
    · rintro ⟨h', h⟩
      exact ⟨⟨one_div_pos.2 z.height_pos,
        (div_lt_div_iff_of_pos_right (pow_pos z.height_pos 2)).2 h⟩, h'⟩
  refine endSheet_spec (G := G * d) ?_ (C := C) ?_ ?_ ?_ ?_ ?_ p hp
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hG]
    simp [d, dilationMatrix]
  · exact (convex_timelike.linear_preimage L).inter
      (convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).isLinear 0)
  · rintro x ⟨⟨h1, h2⟩, h3⟩ c hc
    simp only [C, timelike, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    refine ⟨⟨mul_pos hc h1, ?_⟩, mul_pos hc h3⟩
    calc (c * x 2 / T) ^ 2 + (c * x 3 / T) ^ 2 = c ^ 2 * ((x 2 / T) ^ 2 + (x 3 / T) ^ 2) := by ring
      _ < c ^ 2 * (x 0 * x 1) := mul_lt_mul_of_pos_left h2 (pow_pos hc 2)
      _ = _ := by ring
  · rintro x ⟨⟨h1, h2⟩, h3⟩ t ht
    simp only [C, timelike, infinityForm, mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
      add_zero, mul_one] at h1 h2 ⊢
    exact ⟨⟨h1, h2.trans_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht) h1.le)⟩, h3⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨axisCoordinates x.1 x.2, (hmemC _).2 ?_, (hDφ x hx).symm⟩
      obtain ⟨h1, h2⟩ := norm_base_axisCoordinates x.1 x.2
      have ht := (hlt x.1 hx.1.1).2 hx.1.2
      have ht0 : 0 < Real.tanh x.1 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.2 hx.1.1) (Real.cosh_pos _)
      refine ⟨?_, ?_⟩
      · show 0 < (Complex.exp x.2 * (Real.tanh x.1 : ℂ)).re
        rw [Complex.re_mul_ofReal, Complex.exp_re]
        exact mul_pos (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hx.2)) ht0
      · rw [h2, h1, abs_of_pos ht0, mul_pow, mul_comm]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ht ht0.le two_ne_zero)
          (pow_pos (Real.exp_pos _) 2)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hre, hlt'⟩ := (hmemC z).1 hz
      have hb : z.base ≠ 0 := fun h => by simp [h] at hre
      have he := axisCoordinates_axisInverse hb
      set x := axisInverse z with hx
      have hx1 : 0 < x.1 := Real.arsinh_pos_iff.2 (div_pos (norm_pos_iff.2 hb) z.height_pos)
      have hmem : x ∈ S := by
        refine ⟨⟨hx1, (hlt _ hx1).1 ?_⟩, ?_⟩
        · obtain ⟨h1, h2⟩ := norm_base_axisCoordinates x.1 x.2
          rw [he] at h1 h2
          have ht0 : 0 < Real.tanh x.1 := by
            rw [Real.tanh_eq_sinh_div_cosh]
            exact div_pos (Real.sinh_pos_iff.2 hx1) (Real.cosh_pos _)
          rw [h2, h1, abs_of_pos ht0, mul_pow, mul_comm (T ^ 2)] at hlt'
          exact (pow_lt_pow_iff_left₀ ht0.le hT.le two_ne_zero).1
            (lt_of_mul_lt_mul_left hlt' (sq_nonneg _))
        · have := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
          simpa [x, axisInverse] using this
      exact ⟨φ x, ⟨x, hmem, rfl⟩, by rw [hDφ x hmem, he]⟩
  · intro K hK B hB
    obtain ⟨ε, hε, hdeep⟩ := hdeep K hK
    have ht : ∀ r, ε ≤ r → Real.tanh ε ≤ Real.tanh r := fun r hr => by
      simp only [Real.tanh_eq_sinh_div_cosh]
      rw [div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _), ← sub_nonneg,
        show Real.sinh r * Real.cosh ε - Real.sinh ε * Real.cosh r = Real.sinh (r - ε) by
          rw [Real.sinh_sub]; ring]
      exact Real.sinh_nonneg_iff.2 (sub_nonneg.2 hr)
    have htε : 0 < Real.tanh ε := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 hε) (Real.cosh_pos _)
    set box : Set (ℝ × ℂ) := Icc ε R' ×ˢ ((fun v : ℝ × ℝ => (v.1 : ℂ) + v.2 * Complex.I) ''
      (Icc (-Real.log B / 2) (Real.log (B / Real.tanh ε)) ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)))
    have hbox : box ⊆ Ioo 0 R ×ˢ univ := fun x hx =>
      ⟨⟨hε.trans_le hx.1.1, hx.1.2.trans_lt hR'R⟩, trivial⟩
    refine ⟨φ '' box, (isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop))
      ).image_of_continuousOn (hφ.mono hbox), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ z hz hzB hzN ⟨γ, hγ⟩
    have hzx : z = axisCoordinates x.1 x.2 := by
      rw [hDφ x hx] at hz
      exact (MulAction.injective (G * d) hz).symm
    have hε' : ε ≤ x.1 := not_lt.1 fun h => hdeep x.1 ⟨hx.1.1, h⟩ (hSR hx).1.2 (x.2 + u) γ hγ
    obtain ⟨h1, h2⟩ := norm_base_axisCoordinates x.1 x.2
    refine ⟨x, ⟨⟨hε', hx.1.2.le⟩, ⟨(x.2.re, x.2.im), ⟨⟨?_, ?_⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩,
      Complex.re_add_im x.2⟩⟩, rfl⟩
    · rw [hzx, h2, ← Real.exp_nat_mul] at hzN
      have h := Real.log_le_log one_pos hzN
      rw [Real.log_one, Real.log_mul hB.ne' (Real.exp_pos _).ne', Real.log_exp] at h
      push_cast at h
      linarith
    · rw [Real.le_log_iff_exp_le (div_pos hB htε), le_div_iff₀ htε]
      rw [hzx, h1, abs_of_pos (htε.trans_le (ht _ hε'))] at hzB
      exact (mul_le_mul_of_nonneg_left (ht _ hε') (Real.exp_pos _).le).trans hzB

/-- A horoball has sheets around its points. -/
theorem exists_horoballSheet {G : SL(2, ℂ)} (hG : G 1 0 = 0) {h : ℝ}
    {ψ : UpperHalfSpace3 → UpperHalfSpace3} (hψ : ContinuousOn ψ {p | h < p.height})
    (hD : ∀ p, h < p.height → D.developingMap (ψ p) = G • p)
    (hdeep : ∀ K, IsCompact K → ∃ T, ∀ p, h < p.height → T < p.height → ∀ γ : Γ, γ • ψ p ∉ K)
    (h0 : 0 ≤ h) {q : UpperHalfSpace3} (hq : q ∈ ψ '' {p | h < p.height}) :
    ∃ W, IsOpen W ∧ q ∈ W ∧ InjOn D.developingMap W ∧ W ⊆ ψ '' {p | h < p.height} ∧
      ∀ (n : ℕ) (p : Fin n → UpperHalfSpace3), (∀ j, p j ∈ W) →
        coneRegion (spanCone (Fin.cons infinityForm fun j => lorentzPoint (D.developingMap (p j))))
            ⊆ D.developingMap '' W ∧
          ∀ K, IsCompact K → {γ : Γ | ∃ y ∈ W, D.developingMap y ∈ coneRegion (spanCone
            (Fin.cons infinityForm fun j => lorentzPoint (D.developingMap (p j)))) ∧
              γ • y ∈ K}.Finite := by
  obtain ⟨q₀, hq₀, rfl⟩ := hq
  set h' := (h + q₀.height) / 2 with hh'
  have hhh : h < h' := by rw [hh']; linarith [show h < q₀.height from hq₀]
  have hq' : h' < q₀.height := by rw [hh']; linarith [show h < q₀.height from hq₀]
  have hS : {p : UpperHalfSpace3 | h' < p.height} ⊆ {p | h < p.height} := fun p hp => hhh.trans hp
  have hSo : IsOpen {p : UpperHalfSpace3 | h' < p.height} :=
    isOpen_lt continuous_const continuous_height
  refine ⟨ψ '' {p | h' < p.height},
    isOpen_image_of_comp D.isLocalHomeomorph hSo (hψ.mono hS) (fun V hV hVS => ?_),
    ⟨q₀, hq', rfl⟩, ?_, image_mono hS, fun n p hp => ?_⟩
  · rw [show D.developingMap ∘ ψ '' V = (G • ·) '' V from
      image_congr fun x hx => hD x (hS (hVS hx))]
    exact (toIsometryEquiv G).toHomeomorph.isOpenMap _ hV
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    rw [hD x (hS hx), hD y (hS hy)] at he
    rw [MulAction.injective G he]
  set C : Set (Fin 4 → ℝ) := {x | ![x 0 - h' ^ 2 * x 1, x 1, x 2, x 3] ∈ timelike}
  let L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
    { toFun := fun x => ![x 0 - h' ^ 2 * x 1, x 1, x 2, x 3]
      map_add' := fun x y => by funext k; fin_cases k <;> simp; ring
      map_smul' := fun c x => by funext k; fin_cases k <;> simp; ring }
  have hmemC : ∀ z : UpperHalfSpace3, z ∈ coneRegion C ↔ h' < z.height := fun z => by
    obtain ⟨e0, e1, e2, e3⟩ := lorentzPoint_apply z
    have hh := inv_pos.2 z.height_pos
    simp only [coneRegion, C, timelike, mem_ofPred_eq, e0, e1, e2, e3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hh, true_and]
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq_lt_sq₀ (h0.trans hhh.le) z.height_pos.le]
    field_simp
    rw [div_lt_div_iff_of_pos_right (pow_pos z.height_pos 2)]
    constructor <;> intro <;> linarith
  refine endSheet_spec (G := G) hG (C := C) (convex_timelike.linear_preimage L) ?_ ?_ ?_ ?_ p hp
  · rintro x ⟨h1, h2⟩ c hc
    simp only [C, timelike, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    refine ⟨mul_pos hc h1, ?_⟩
    calc (c * x 2) ^ 2 + (c * x 3) ^ 2 = c ^ 2 * (x 2 ^ 2 + x 3 ^ 2) := by ring
      _ < c ^ 2 * ((x 0 - h' ^ 2 * x 1) * x 1) := mul_lt_mul_of_pos_left h2 (pow_pos hc 2)
      _ = _ := by ring
  · rintro x ⟨h1, h2⟩ t ht
    simp only [C, timelike, infinityForm, mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
      add_zero, mul_one] at h1 h2 ⊢
    exact ⟨h1, h2.trans_le (mul_le_mul_of_nonneg_right (by linarith) h1.le)⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, (hmemC x).2 hx, (hD x (hS hx)).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨ψ z, ⟨z, (hmemC z).1 hz, rfl⟩, hD z (hS ((hmemC z).1 hz))⟩
  · intro K hK B hB
    obtain ⟨T, hT⟩ := hdeep K hK
    have hh0 : 0 < h' := h0.trans_lt hhh
    set M := max T h'
    let mk : ℂ × ℝ → UpperHalfSpace3 := fun v => ⟨v.1, max v.2 h', lt_max_of_lt_right hh0⟩
    have hmk : Continuous mk := continuous_mk continuous_fst
      (continuous_snd.max continuous_const) _
    set box : Set UpperHalfSpace3 := mk '' (closedBall 0 B ×ˢ Icc h' M)
    refine ⟨ψ '' box, (((isCompact_closedBall _ _).prod isCompact_Icc).image hmk
      ).image_of_continuousOn (hψ.mono ?_), ?_⟩
    · rintro _ ⟨v, -, rfl⟩
      exact hhh.trans_le (le_max_right _ _)
    rintro _ ⟨x, hx, rfl⟩ z hz hzB - ⟨γ, hγ⟩
    have hzx : x = z := MulAction.injective G ((hD x (hS hx)).symm.trans hz)
    refine ⟨x, ⟨(x.base, x.height), ⟨by simpa [hzx] using hzB, (show h' < x.height from hx).le,
      (not_lt.1 fun h => hT x (hS hx) h γ hγ).trans (le_max_left _ _)⟩, ?_⟩, rfl⟩
    ext1 <;> simp [mk, (show h' < x.height from hx).le]

end UpperHalfSpace3

end Canon

end
