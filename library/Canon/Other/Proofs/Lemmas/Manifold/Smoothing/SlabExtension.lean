import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Canon.Other.Proofs.Lemmas.Topology.Schoenflies
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Extending an embedded slab to a homeomorphism of space

An embedding of a horizontal slab of `ℂ × ℝ` in space that is the identity outside a vertical
cylinder and keeps the inside of it in a box agrees near the horizontal plane with a homeomorphism
of space of compact support: what is left of a bigger box above and below the slab are two balls,
by Brown's theorem, and the boundary values are extended along rays.

## Main results

* `Canon.isPreconnected_setOf_lt_norm`: the outside of a ball is connected.
* `Canon.Smoothing.exists_homeomorph_of_slab`
-/

noncomputable section

open Set Metric Filter Topology Function

namespace Canon

/-- In dimension at least two the outside of a ball is connected. -/
theorem isPreconnected_setOf_lt_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrank : 1 < Module.rank ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {x : E | R < ‖x‖} := by
  have h := ((isConnected_sphere hrank (0 : E) zero_le_one).isPreconnected.prod
    (isPreconnected_Ioi (a := R))).image (fun p : E × ℝ => p.2 • p.1)
    (continuous_snd.smul continuous_fst).continuousOn
  refine (congrArg IsPreconnected (Set.ext fun x => ?_)).mp h
  constructor
  · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    show R < ‖s • u‖
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_of_nonneg (hR.trans hs.le)]
    exact hs
  · intro hx
    have h0 : 0 < ‖x‖ := hR.trans_lt hx
    exact ⟨(‖x‖⁻¹ • x, ‖x‖),
      ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (norm_pos_iff.1 h0)), hx⟩,
      smul_inv_smul₀ h0.ne' x⟩

namespace Smoothing

/-- The space `ℂ × ℝ` has dimension more than one. -/
theorem one_lt_rank_complex_prod_real : 1 < Module.rank ℝ (ℂ × ℝ) := by
  rw [rank_prod', Complex.rank_real_complex, Module.rank_self]
  norm_num

/-- The box above the slab of half height `η / 2`, inside the box of radius two. -/
private def upperBox (η : ℝ) : Set (ℂ × ℝ) :=
  {x | ‖x‖ ≤ 2 ∧ η / 2 ≤ x.2}

/-- The affine map of the unit box onto the upper box. -/
private def boxMap (η : ℝ) (x : ℂ × ℝ) : ℂ × ℝ :=
  ((2 : ℝ) • x.1, 1 + η / 4 + (1 - η / 4) * x.2)

/-- The inverse of `boxMap`. -/
private def boxInv (η : ℝ) (x : ℂ × ℝ) : ℂ × ℝ :=
  ((2 : ℝ)⁻¹ • x.1, (1 - η / 4)⁻¹ * (x.2 - (1 + η / 4)))

private lemma boxInv_boxMap {η : ℝ} (hη : η ≤ 1) (x : ℂ × ℝ) : boxInv η (boxMap η x) = x := by
  have h : 1 - η / 4 ≠ 0 := by linarith
  ext1
  · simp [boxInv, boxMap]
  · simp [boxInv, boxMap, h]

private lemma boxMap_boxInv {η : ℝ} (hη : η ≤ 1) (x : ℂ × ℝ) : boxMap η (boxInv η x) = x := by
  have h : 1 - η / 4 ≠ 0 := by linarith
  ext1
  · simp [boxInv, boxMap]
  · simp [boxInv, boxMap, h]

private lemma continuous_boxMap (η : ℝ) : Continuous (boxMap η) := by
  unfold boxMap
  fun_prop

private lemma continuous_boxInv (η : ℝ) : Continuous (boxInv η) := by
  unfold boxInv
  fun_prop

private lemma norm_boxMap_fst (η : ℝ) (x : ℂ × ℝ) : ‖(boxMap η x).1‖ = 2 * ‖x.1‖ := by
  simp [boxMap]

private lemma boxMap_mem {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {x : ℂ × ℝ} (hx : ‖x‖ ≤ 1) :
    boxMap η x ∈ upperBox η := by
  obtain ⟨h1, h2⟩ := norm_prod_le_iff.1 hx
  obtain ⟨h3, h4⟩ := abs_le.1 (Real.norm_eq_abs x.2 ▸ h2)
  refine ⟨norm_prod_le_iff.2 ⟨by rw [norm_boxMap_fst]; linarith, ?_⟩, ?_⟩
  · rw [Real.norm_eq_abs, boxMap, abs_le]
    constructor <;> nlinarith
  · show η / 2 ≤ 1 + η / 4 + (1 - η / 4) * x.2
    nlinarith

private lemma norm_boxInv_le {η : ℝ} (hη1 : η ≤ 1) {x : ℂ × ℝ}
    (hx : x ∈ upperBox η) : ‖boxInv η x‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := norm_prod_le_iff.1 hx.1
  obtain ⟨-, h4⟩ := abs_le.1 (Real.norm_eq_abs x.2 ▸ h2)
  have h3 : η / 2 ≤ x.2 := hx.2
  have h : (0 : ℝ) < 1 - η / 4 := by linarith
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · rw [boxInv, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  · rw [Real.norm_eq_abs, boxInv, abs_le]
    constructor
    · rw [le_inv_mul_iff₀ h]
      linarith
    · rw [inv_mul_le_iff₀ h]
      linarith

/-- A connected set with points in and out of `B` meets the frontier of `B`. -/
private lemma exists_mem_frontier {X : Type*} [TopologicalSpace X] {S B : Set X}
    (hS : IsPreconnected S) {a b : X} (ha : a ∈ S) (haB : a ∈ B) (hb : b ∈ S) (hbB : b ∉ B) :
    ∃ z ∈ S, z ∈ frontier B := by
  by_contra! h
  rcases hS.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset_closure)
    (fun x hx => or_iff_not_imp_left.2 fun hi hc => h x hx ⟨hc, hi⟩) with h' | h'
  · exact hbB (interior_subset (h' hb))
  · exact h' ha (subset_closure haB)

variable {j : ℂ × ℝ → ℂ × ℝ} {η : ℝ}

/-- Where a closed ball has a parametrised boundary sphere, the parametrisation extends along
rays to a parametrisation of the ball. -/
private theorem exists_ray_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {B : Set E} (hB : IsClosed B) (φ : B ≃ₜ closedBall (0 : E) 1)
    (hφ : ∀ x : B, ‖(φ x : E)‖ = 1 ↔ (x : E) ∈ frontier B) {b : sphere (0 : E) 1 → E}
    (hbc : Continuous b) (hbi : Injective b) (hbr : range b = frontier B) :
    ∃ F : E → E, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      MapsTo F (closedBall 0 1) B ∧ ∀ u : sphere (0 : E) 1, F u = b u := by
  classical
  have hfr : ∀ u, b u ∈ frontier B := fun u => hbr.subset ⟨u, rfl⟩
  have hmem : ∀ u, b u ∈ B := fun u => hB.frontier_subset (hfr u)
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := fun u =>
    ⟨φ ⟨b u, hmem u⟩, mem_sphere_zero_iff_norm.2 ((hφ _).2 (hfr u))⟩
  have hgc : Continuous g := by fun_prop
  have hgb : Bijective g := by
    refine ⟨fun u v he => hbi ?_, fun w => ?_⟩
    · have h' : (φ ⟨b u, hmem u⟩ : E) = φ ⟨b v, hmem v⟩ :=
        congrArg (Subtype.val : sphere (0 : E) 1 → E) he
      exact congrArg Subtype.val (φ.injective (Subtype.ext h'))
    · let q := φ.symm ⟨w, sphere_subset_closedBall w.2⟩
      have hq : (q : E) ∈ frontier B := (hφ q).1 (by
        simp only [q, φ.apply_symm_apply]
        exact mem_sphere_zero_iff_norm.1 w.2)
      obtain ⟨u, hu⟩ := hbr.symm.subset hq
      refine ⟨u, Subtype.ext ?_⟩
      show (φ ⟨b u, _⟩ : E) = _
      rw [show (⟨b u, _⟩ : B) = q from Subtype.ext hu]
      simp [q]
  let e : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb)
  let F : E → E := fun x =>
    if h : ‖radialHomeomorph e x‖ ≤ 1 then φ.symm ⟨_, mem_closedBall_zero_iff.2 h⟩ else x
  have hrad : ∀ x ∈ closedBall (0 : E) 1, ‖radialHomeomorph e x‖ ≤ 1 := fun x hx =>
    (norm_radialHomeomorph e x).trans_le (mem_closedBall_zero_iff.1 hx)
  have hF : ∀ (x : E) (hx : x ∈ closedBall (0 : E) 1),
      F x = φ.symm ⟨_, mem_closedBall_zero_iff.2 (hrad x hx)⟩ := fun x hx => dif_pos (hrad x hx)
  refine ⟨F, ?_, fun x hx y hy h => ?_, fun x hx => (hF x hx).symm ▸ Subtype.prop _, fun u => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (?_ : Continuous fun x : closedBall (0 : E) 1 =>
      (φ.symm ⟨radialHomeomorph e x, mem_closedBall_zero_iff.2 (hrad x x.2)⟩ : E))
      fun x => (hF x x.2).symm
    exact continuous_subtype_val.comp (φ.symm.continuous.comp
      (((radialHomeomorph e).continuous.comp continuous_subtype_val).subtype_mk _))
  · rw [hF x hx, hF y hy] at h
    exact (radialHomeomorph e).injective
      (congrArg Subtype.val (φ.symm.injective (Subtype.ext h)))
  · rw [hF u (sphere_subset_closedBall u.2)]
    have h : (⟨radialHomeomorph e u, mem_closedBall_zero_iff.2
        (hrad u (sphere_subset_closedBall u.2))⟩ :
        closedBall (0 : E) 1) = φ ⟨b u, hmem u⟩ := Subtype.ext (radialHomeomorph_coe e u)
    rw [h, φ.symm_apply_apply]

open Classical in
/-- The embedded slab inside the unit cylinder, the identity elsewhere. -/
private def cutSlab (j : ℂ × ℝ → ℂ × ℝ) (η : ℝ) (x : ℂ × ℝ) : ℂ × ℝ :=
  if |x.2| < η ∧ ‖x.1‖ < 1 then j x else x

/-- Where `cutSlab` is an embedding. -/
private def cutDomain (η : ℝ) : Set (ℂ × ℝ) :=
  {x | |x.2| < η} ∪ ({x | 1 < ‖x.1‖} ∪ {x | 1 < |x.2|})

private lemma cutSlab_eq_self {x : ℂ × ℝ}
    (hη1 : η ≤ 1) (hx : x ∈ ({x : ℂ × ℝ | 1 < ‖x.1‖} ∪ {x | 1 < |x.2|})) : cutSlab j η x = x :=
  if_neg fun hc => by
    rcases hx with h | h <;> simp only [mem_ofPred_eq] at h <;> linarith [hc.1, hc.2]

private lemma cutSlab_eq {x : ℂ × ℝ}
    (hfix : ∀ x : ℂ × ℝ, |x.2| < η → 1 ≤ ‖x.1‖ → j x = x) (hx : |x.2| < η) :
    cutSlab j η x = j x := by
  by_cases h : ‖x.1‖ < 1
  · exact if_pos ⟨hx, h⟩
  · exact (if_neg fun hc => h hc.2).trans (hfix x hx (not_lt.1 h)).symm

private lemma continuousOn_cutSlab (hη1 : η ≤ 1) (hj : ContinuousOn j {x | |x.2| < η})
    (hfix : ∀ x : ℂ × ℝ, |x.2| < η → 1 ≤ ‖x.1‖ → j x = x) :
    ContinuousOn (cutSlab j η) (cutDomain η) :=
  (hj.congr fun _ hx => cutSlab_eq hfix hx).union_of_isOpen
    (continuousOn_id.congr fun _ hx => cutSlab_eq_self hη1 hx)
    (isOpen_lt continuous_snd.abs continuous_const)
    ((isOpen_lt continuous_const continuous_fst.norm).union
      (isOpen_lt continuous_const continuous_snd.abs))

private lemma injOn_cutSlab (hji : InjOn j {x | |x.2| < η})
    (hmaps : ∀ x : ℂ × ℝ, |x.2| < η → ‖x.1‖ < 1 → ‖(j x).1‖ < 1 ∧ |(j x).2| < 1) :
    InjOn (cutSlab j η) (cutDomain η) := fun x hx y hy he => by
  by_cases hx' : |x.2| < η ∧ ‖x.1‖ < 1 <;> by_cases hy' : |y.2| < η ∧ ‖y.1‖ < 1
  · exact hji hx'.1 hy'.1 (by simpa [cutSlab, hx', hy'] using he)
  · obtain ⟨h1, h2⟩ := hmaps x hx'.1 hx'.2
    rw [show cutSlab j η x = j x from if_pos hx', show cutSlab j η y = y from if_neg hy'] at he
    rw [he] at h1 h2
    rcases hy with h | h | h
    · exact absurd ⟨h, h1⟩ hy'
    · linarith [show (1 : ℝ) < ‖y.1‖ from h]
    · linarith [show (1 : ℝ) < |y.2| from h]
  · obtain ⟨h1, h2⟩ := hmaps y hy'.1 hy'.2
    rw [show cutSlab j η y = j y from if_pos hy', show cutSlab j η x = x from if_neg hx'] at he
    rw [← he] at h1 h2
    rcases hx with h | h | h
    · exact absurd ⟨h, h1⟩ hx'
    · linarith [show (1 : ℝ) < ‖x.1‖ from h]
    · linarith [show (1 : ℝ) < |x.2| from h]
  · rwa [show cutSlab j η x = x from if_neg hx', show cutSlab j η y = y from if_neg hy'] at he

/-- The boundary of the upper box, cut along the slab, bounds a ball. -/
private theorem exists_upper_ball (hη : 0 < η) (hη1 : η ≤ 1)
    (hj : ContinuousOn j {x | |x.2| < η}) (hji : InjOn j {x | |x.2| < η})
    (hfix : ∀ x : ℂ × ℝ, |x.2| < η → 1 ≤ ‖x.1‖ → j x = x)
    (hmaps : ∀ x : ℂ × ℝ, |x.2| < η → ‖x.1‖ < 1 → ‖(j x).1‖ < 1 ∧ |(j x).2| < 1) :
    ∃ B : Set (ℂ × ℝ), IsCompact B ∧
      (frontier B = range fun u : sphere (0 : ℂ × ℝ) 1 => cutSlab j η (boxMap η u)) ∧
      (∀ u : sphere (0 : ℂ × ℝ) 1, boxMap η u ∈ cutDomain η) ∧
      IsPreconnected (interior B) ∧ closure (interior B) = B ∧
      ∃ φ : B ≃ₜ closedBall (0 : ℂ × ℝ) 1, ∀ x : B,
        ‖(φ x : ℂ × ℝ)‖ = 1 ↔ (x : ℂ × ℝ) ∈ frontier B := by
  have hJc := continuousOn_cutSlab hη1 hj hfix
  have hJi := injOn_cutSlab hji hmaps
  -- the thickened boundary of the upper box
  let thick : sphere (0 : ℂ × ℝ) 1 × Ioo (-1 : ℝ) 1 → ℂ × ℝ := fun p =>
    (1 + η / 4 * (p.2 : ℝ)) • (p.1 : ℂ × ℝ)
  have hfac : ∀ p : sphere (0 : ℂ × ℝ) 1 × Ioo (-1 : ℝ) 1,
      1 / 2 < 1 + η / 4 * (p.2 : ℝ) ∧ 1 + η / 4 * (p.2 : ℝ) < 2 := fun p => by
    obtain ⟨h1, h2⟩ := p.2.2
    constructor <;> nlinarith
  have hthΩ : ∀ p, boxMap η (thick p) ∈ cutDomain η := fun p => by
    obtain ⟨hs1, hs2⟩ := hfac p
    obtain ⟨h1, h2⟩ := p.2.2
    rcases max_choice ‖(p.1 : ℂ × ℝ).1‖ ‖(p.1 : ℂ × ℝ).2‖ with h | h <;>
      rw [← Prod.norm_def, mem_sphere_zero_iff_norm.1 p.1.2] at h
    · refine .inr (.inl ?_)
      show 1 < ‖(boxMap η (thick p)).1‖
      rw [norm_boxMap_fst]
      simp only [thick, Prod.smul_fst, norm_smul, ← h]
      rw [Real.norm_of_nonneg (by linarith)]
      linarith
    · rcases (abs_eq zero_le_one).1 ((Real.norm_eq_abs _).symm.trans h.symm) with h' | h'
      · refine .inr (.inr ?_)
        show 1 < |1 + η / 4 + (1 - η / 4) * ((1 + η / 4 * (p.2 : ℝ)) * (p.1 : ℂ × ℝ).2)|
        rw [h']
        exact lt_of_lt_of_le (by nlinarith) (le_abs_self _)
      · refine .inl ?_
        show |1 + η / 4 + (1 - η / 4) * ((1 + η / 4 * (p.2 : ℝ)) * (p.1 : ℂ × ℝ).2)| < η
        rw [h', abs_lt]
        constructor <;> nlinarith
  have hthick : IsOpenEmbedding thick := by
    let U : Set ℝ := Ioo (1 - η / 4) (1 + η / 4)
    have hU : ∀ s : Ioo (-1 : ℝ) 1, (1 + η / 4 * (s : ℝ)) ∈ U := fun s =>
      ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
    let r : Ioo (-1 : ℝ) 1 → Ioi (0 : ℝ) := fun s =>
      ⟨1 + η / 4 * (s : ℝ), show (0 : ℝ) < _ by nlinarith [(hU s).1]⟩
    have hr : IsOpenEmbedding r := by
      refine IsOpenEmbedding.of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal ?_
      have h := ((Homeomorph.mulLeft₀ (η / 4) (by positivity)).trans
        (Homeomorph.addLeft (1 : ℝ))).isOpenEmbedding.comp
          (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal
      exact h
    exact (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp
      ((homeomorphUnitSphereProd (ℂ × ℝ)).symm.isOpenEmbedding.comp
        (IsOpenEmbedding.id.prodMap hr))
  have hc : IsOpenEmbedding fun p => cutSlab j η (boxMap η (thick p)) := by
    have hA : IsOpenEmbedding (boxMap η) :=
      (⟨⟨boxMap η, boxInv η, boxInv_boxMap hη1, boxMap_boxInv hη1⟩, continuous_boxMap η,
        continuous_boxInv η⟩ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)).isOpenEmbedding
    refine .of_continuous_injective_isOpenMap
      (hJc.comp_continuous ((continuous_boxMap η).comp hthick.continuous) hthΩ)
      (fun p q he => hthick.injective (hA.injective (hJi (hthΩ p) (hthΩ q) he))) fun V hV => ?_
    show IsOpen ((cutSlab j η ∘ (boxMap η ∘ thick)) '' V)
    rw [image_comp]
    exact isOpen_image_of_continuousOn_injOn ((hA.comp hthick).isOpenMap V hV)
      (hJc.mono (image_subset_iff.2 fun p _ => hthΩ p))
      (hJi.mono (image_subset_iff.2 fun p _ => hthΩ p))
  obtain ⟨B, hB, hfr, hBi, -, hBcl, φ, hφ⟩ :=
    exists_ball_of_collar one_lt_rank_complex_prod_real hc
  have hthick0 : ∀ u : sphere (0 : ℂ × ℝ) 1, thick (u, ⟨0, by simp⟩) = u := fun u => by
    simp [thick]
  refine ⟨B, hB, hfr.trans (congrArg range (funext fun u => ?_)), fun u => ?_, hBi, hBcl, φ, hφ⟩
  · show cutSlab j η (boxMap η (thick _)) = _
    rw [hthick0]
  · simpa [hthick0] using hthΩ (u, ⟨0, by simp⟩)

/-- The part of space above the slab in the box of radius two is a ball on which the boundary
values extend; it misses the image of what is below in the slab. -/
private theorem exists_upper (hη : 0 < η) (hη1 : η ≤ 1)
    (hj : ContinuousOn j {x | |x.2| < η}) (hji : InjOn j {x | |x.2| < η})
    (hfix : ∀ x : ℂ × ℝ, |x.2| < η → 1 ≤ ‖x.1‖ → j x = x)
    (hmaps : ∀ x : ℂ × ℝ, |x.2| < η → ‖x.1‖ < 1 → ‖(j x).1‖ < 1 ∧ |(j x).2| < 1) :
    ∃ (B : Set (ℂ × ℝ)) (F : ℂ × ℝ → ℂ × ℝ), IsCompact B ∧ IsPreconnected (interior B) ∧
      closure (interior B) = B ∧ B ⊆ closedBall 0 2 ∧ ((0, 2) : ℂ × ℝ) ∈ B ∧
      (∀ y ∈ B, ‖y‖ = 2 → η / 2 ≤ y.2) ∧
      (∀ y ∈ frontier B, ‖y‖ = 2 ∨ ∃ x : ℂ × ℝ, x.2 = η / 2 ∧ ‖x.1‖ ≤ 2 ∧ j x = y) ∧
      (∀ x : ℂ × ℝ, ‖x.1‖ ≤ 2 → -(η / 2) ≤ x.2 → x.2 < η / 2 → j x ∉ B) ∧
      ContinuousOn F (upperBox η) ∧ InjOn F (upperBox η) ∧ MapsTo F (upperBox η) B ∧
      (∀ x ∈ upperBox η, x.2 = η / 2 → F x = j x) ∧
      ∀ x ∈ upperBox η, ‖x‖ = 2 → F x = x := by
  classical
  obtain ⟨B, hB, hfr', hbΩ, hBi, hBcl, φ, hφ⟩ := exists_upper_ball hη hη1 hj hji hfix hmaps
  set J := cutSlab j η
  have hJslab : EqOn J j {x | |x.2| < η} := fun _ hx => cutSlab_eq hfix hx
  have hJfar : EqOn J id ({x : ℂ × ℝ | 1 < ‖x.1‖} ∪ {x | 1 < |x.2|}) := fun _ hx =>
    cutSlab_eq_self hη1 hx
  have hJi : InjOn J (cutDomain η) := injOn_cutSlab hji hmaps
  let b : sphere (0 : ℂ × ℝ) 1 → ℂ × ℝ := fun u => J (boxMap η u)
  have hbc : Continuous b :=
    (continuousOn_cutSlab hη1 hj hfix).comp_continuous
      ((continuous_boxMap η).comp continuous_subtype_val) hbΩ
  replace hfr' : frontier B = range b := hfr'
  have hbi : Injective b := fun u v he => Subtype.ext (by
    simpa [boxInv_boxMap hη1] using congrArg (boxInv η) (hJi (hbΩ u) (hbΩ v) he))
  -- where the boundary goes
  have hbcases : ∀ u : sphere (0 : ℂ × ℝ) 1,
      (‖boxMap η u‖ = 2 ∧ b u = boxMap η u) ∨ (boxMap η u).2 = η / 2 := fun u => by
    obtain ⟨hm1, hm2⟩ := boxMap_mem hη hη1 (mem_sphere_zero_iff_norm.1 u.2).le
    rcases max_choice ‖(u : ℂ × ℝ).1‖ ‖(u : ℂ × ℝ).2‖ with h | h <;>
      rw [← Prod.norm_def, mem_sphere_zero_iff_norm.1 u.2] at h
    · have h' : ‖(boxMap η u).1‖ = 2 := by rw [norm_boxMap_fst, ← h, mul_one]
      refine .inl ⟨le_antisymm hm1 (h'.symm.le.trans (norm_fst_le _)), hJfar (.inl ?_)⟩
      show 1 < ‖(boxMap η u).1‖
      linarith
    · rcases (abs_eq zero_le_one).1 ((Real.norm_eq_abs _).symm.trans h.symm) with h' | h'
      · have h2 : (boxMap η u).2 = 2 := by simp [boxMap, h']; ring
        refine .inl ⟨le_antisymm hm1 ?_, hJfar (.inr ?_)⟩
        · refine le_trans ?_ (norm_snd_le _)
          rw [h2]
          norm_num
        · show 1 < |(boxMap η u).2|
          rw [h2]
          norm_num
      · refine .inr ?_
        simp [boxMap, h']
        ring
  have hbtop : ∀ x : ℂ × ℝ, x.2 = η / 2 → |x.2| < η := fun x hx => by
    rw [hx, abs_of_pos (half_pos hη)]
    linarith
  have hbbox : ∀ u : sphere (0 : ℂ × ℝ) 1,
      ‖b u‖ = 2 ∨ ∃ x : ℂ × ℝ, x.2 = η / 2 ∧ ‖x.1‖ ≤ 2 ∧ j x = b u := fun u => by
    rcases hbcases u with ⟨h1, h2⟩ | h
    · exact .inl (h2.symm ▸ h1)
    · exact .inr ⟨_, h,
        (norm_fst_le _).trans (boxMap_mem hη hη1 (mem_sphere_zero_iff_norm.1 u.2).le).1,
        (hJslab (hbtop _ h)).symm⟩
  have hjbig : ∀ x : ℂ × ℝ, |x.2| < η → ‖x.1‖ ≤ 2 → ‖j x‖ ≤ 2 := fun x hx hx2 => by
    rcases lt_or_ge ‖x.1‖ 1 with h | h
    · obtain ⟨h1, h2⟩ := hmaps x hx h
      exact norm_prod_le_iff.2 ⟨h1.le.trans one_le_two,
        (Real.norm_eq_abs _).trans_le (h2.le.trans one_le_two)⟩
    · rw [hfix x hx h]
      exact norm_prod_le_iff.2 ⟨hx2, (Real.norm_eq_abs _).trans_le (by linarith)⟩
  have hfrbig : frontier B ⊆ closedBall 0 2 := by
    rw [hfr']
    rintro _ ⟨u, rfl⟩
    refine mem_closedBall_zero_iff.2 ?_
    rcases hbbox u with h | ⟨x, hx, hx2, he⟩
    · exact h.le
    · exact he ▸ hjbig x (hbtop x hx) hx2
  have hBsub : B ⊆ closedBall 0 2 := by
    intro y hy
    by_contra hy'
    rw [mem_closedBall_zero_iff, not_le] at hy'
    obtain ⟨R, hR⟩ := hB.isBounded.subset_closedBall 0
    have hcon := isPreconnected_setOf_lt_norm one_lt_rank_complex_prod_real (zero_le_two (α := ℝ))
    obtain ⟨q, hq, hq'⟩ : ∃ q : ℂ × ℝ, 2 < ‖q‖ ∧ q ∉ B := by
      refine ⟨(0, |R| + 3), ?_, fun h => ?_⟩
      · refine lt_of_lt_of_le ?_ (norm_snd_le _)
        rw [Real.norm_of_nonneg (by positivity)]
        linarith [abs_nonneg R]
      · have := (norm_snd_le _).trans (mem_closedBall_zero_iff.1 (hR h))
        rw [Real.norm_of_nonneg (by positivity)] at this
        linarith [le_abs_self R]
    obtain ⟨z, hz, hzB⟩ := exists_mem_frontier hcon hy' hy hq hq'
    exact not_lt.2 (mem_closedBall_zero_iff.1 (hfrbig hzB)) hz
  have hint : ∀ y ∈ B, ‖y‖ = 2 → y ∈ frontier B := fun y hy hn =>
    ⟨subset_closure hy, fun h => by
      have := interior_mono hBsub h
      rw [interior_closedBall _ two_ne_zero, mem_ball_zero_iff] at this
      exact this.ne hn⟩
  have hBtop : ∀ y ∈ B, ‖y‖ = 2 → η / 2 ≤ y.2 := fun y hy hn => by
    obtain ⟨u, rfl⟩ := hfr'.subset (hint y hy hn)
    have hm := boxMap_mem hη hη1 (mem_sphere_zero_iff_norm.1 u.2).le
    rcases hbcases u with ⟨-, h⟩ | h
    · rw [h]
      exact hm.2
    · have he : b u = j (boxMap η u) := hJslab (hbtop _ h)
      rw [he] at hn ⊢
      rcases lt_or_ge ‖(boxMap η u).1‖ 1 with h' | h'
      · obtain ⟨h1, h2⟩ := hmaps _ (hbtop _ h) h'
        rw [Prod.norm_def, Real.norm_eq_abs] at hn
        linarith [max_le h1.le h2.le]
      · rw [hfix _ (hbtop _ h) h']
        exact hm.2
  have htopB : ((0, 2) : ℂ × ℝ) ∈ B := by
    have hu : ‖((0, 1) : ℂ × ℝ)‖ = 1 := by simp [Prod.norm_def]
    refine hB.isClosed.frontier_subset (hfr'.symm.subset ⟨⟨_, mem_sphere_zero_iff_norm.2 hu⟩, ?_⟩)
    show J (boxMap η (0, 1)) = _
    have h2 : boxMap η ((0, 1) : ℂ × ℝ) = (0, 2) := by simp [boxMap]; ring
    rw [h2]
    exact hJfar (.inr (show (1 : ℝ) < |(2 : ℝ)| by norm_num))
  have hlow : ∀ x : ℂ × ℝ, ‖x.1‖ ≤ 2 → -(η / 2) ≤ x.2 → x.2 < η / 2 → j x ∉ B := by
    set M : Set (ℂ × ℝ) := closedBall (0 : ℂ) 2 ×ˢ Ico (-(η / 2)) (η / 2)
    have hMs : M ⊆ {x | |x.2| < η} := by
      rintro x ⟨-, h1, h2⟩
      show |x.2| < η
      rw [abs_lt]
      constructor <;> linarith
    have hM : IsPreconnected M :=
      (convex_closedBall (0 : ℂ) 2).isPreconnected.prod isPreconnected_Ico
    have hMc : IsPreconnected (j '' M) := hM.image j (hj.mono hMs)
    have hMf : ∀ y ∈ j '' M, y ∉ frontier B := by
      rintro _ ⟨x, hx, rfl⟩ h
      obtain ⟨u, hu⟩ := hfr'.subset h
      have hm := boxMap_mem hη hη1 (mem_sphere_zero_iff_norm.1 u.2).le
      have h1 := hJi (hbΩ u) (.inl (hMs hx)) (hu.trans (hJslab (hMs hx)).symm)
      rw [h1] at hm
      linarith [hm.2, hx.2.2]
    have h2 : ((2, 0) : ℂ × ℝ) ∈ j '' M :=
      ⟨(2, 0), ⟨by simp, by linarith, half_pos hη⟩,
        hfix _ (by simpa using hη) (by simp)⟩
    have h2B : ((2, 0) : ℂ × ℝ) ∉ B := fun h => by
      have := hBtop _ h (by simp [Prod.norm_def])
      simp only at this
      linarith
    intro x hx2 hxl hxu hxB
    obtain ⟨z, hz, hzf⟩ := exists_mem_frontier hMc
      (mem_image_of_mem j ⟨mem_closedBall_zero_iff.2 hx2, hxl, hxu⟩) hxB h2 h2B
    exact hMf z hz hzf
  obtain ⟨F₀, hF₀c, hF₀i, hF₀m, hF₀b⟩ :=
    exists_ray_extension hB.isClosed φ hφ hbc hbi hfr'.symm
  have hin : MapsTo (boxInv η) (upperBox η) (closedBall 0 1) := fun x hx =>
    mem_closedBall_zero_iff.2 (norm_boxInv_le hη1 hx)
  let F : ℂ × ℝ → ℂ × ℝ := F₀ ∘ boxInv η
  have hFbd : ∀ x ∈ upperBox η, ‖boxInv η x‖ = 1 → F x = J x := fun x _ h1 => by
    refine (hF₀b ⟨_, mem_sphere_zero_iff_norm.2 h1⟩).trans ?_
    show J (boxMap η (boxInv η x)) = J x
    rw [boxMap_boxInv hη1]
  refine ⟨B, F, hB, hBi, hBcl, hBsub, htopB, hBtop, ?_, hlow, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr']
    rintro _ ⟨u, rfl⟩
    exact hbbox u
  · exact hF₀c.comp (continuous_boxInv η).continuousOn hin
  · intro x hx y hy h
    exact (boxMap_boxInv hη1 x).symm.trans
      ((congrArg (boxMap η) (hF₀i (hin hx) (hin hy) h)).trans (boxMap_boxInv hη1 y))
  · exact hF₀m.comp hin
  · intro x hx hx2
    rw [hFbd x hx ?_, hJslab (hbtop x hx2)]
    refine le_antisymm (norm_boxInv_le hη1 hx) (le_trans ?_ (norm_snd_le _))
    have h : (0 : ℝ) < 1 - η / 4 := by linarith
    show 1 ≤ ‖(1 - η / 4)⁻¹ * (x.2 - (1 + η / 4))‖
    rw [hx2, show η / 2 - (1 + η / 4) = -(1 - η / 4) by ring, mul_neg, inv_mul_cancel₀ h.ne']
    simp
  · intro x hx hx2
    have h : (0 : ℝ) < 1 - η / 4 := by linarith
    rcases max_choice ‖x.1‖ ‖x.2‖ with h' | h' <;> rw [← Prod.norm_def, hx2] at h'
    · rw [hFbd x hx ?_, hJfar (.inl (show (1 : ℝ) < ‖x.1‖ by linarith))]
      · rfl
      refine le_antisymm (norm_boxInv_le hη1 hx) (le_trans ?_ (norm_fst_le _))
      show 1 ≤ ‖(2 : ℝ)⁻¹ • x.1‖
      rw [norm_smul, ← h']
      norm_num
    · rw [Real.norm_eq_abs] at h'
      rw [abs_of_nonneg ((half_pos hη).le.trans hx.2)] at h'
      rw [hFbd x hx ?_, hJfar (.inr (show (1 : ℝ) < |x.2| by rw [← h']; norm_num))]
      · rfl
      refine le_antisymm (norm_boxInv_le hη1 hx) (le_trans ?_ (norm_snd_le _))
      show 1 ≤ ‖(1 - η / 4)⁻¹ * (x.2 - (1 + η / 4))‖
      rw [← h', show 2 - (1 + η / 4) = 1 - η / 4 by ring, inv_mul_cancel₀ h.ne']
      simp

/-- An embedding of a slab that is the identity outside a cylinder and keeps its inside in a box
agrees near the plane with a homeomorphism of space of compact support. -/
theorem exists_homeomorph_of_slab (hη : 0 < η) (hη1 : η ≤ 1)
    (hj : ContinuousOn j {x | |x.2| < η}) (hji : InjOn j {x | |x.2| < η})
    (hfix : ∀ x : ℂ × ℝ, |x.2| < η → 1 ≤ ‖x.1‖ → j x = x)
    (hmaps : ∀ x : ℂ × ℝ, |x.2| < η → ‖x.1‖ < 1 → ‖(j x).1‖ < 1 ∧ |(j x).2| < 1) :
    ∃ Φ : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), (∀ᶠ x in 𝓝ˢ {x : ℂ × ℝ | x.2 = 0}, Φ x = j x) ∧
      ∀ x, 2 ≤ ‖x‖ → Φ x = x := by
  classical
  obtain ⟨B, F, hB, hBi, hBcl, hBsub, hBmem, hBtop, hBfr, hBlow, hFc, hFi, hFm, hFj, hFid⟩ :=
    exists_upper hη hη1 hj hji hfix hmaps
  let R : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)
  have hRR : ∀ x, R (R x) = x := fun x => Prod.ext rfl (neg_neg x.2)
  have hR1 : ∀ x, (R x).1 = x.1 := fun x => rfl
  have hR2 : ∀ x, (R x).2 = -x.2 := fun x => rfl
  have hRn : ∀ x, ‖R x‖ = ‖x‖ := fun x => by simp [Prod.norm_def, hR1, hR2]
  obtain ⟨B', G, hB'c, -, -, hB'sub, -, hB'top, hB'fr, hB'low, hGc, hGi, hGm, hGj, hGid⟩ :=
    exists_upper (j := R ∘ j ∘ R) hη hη1
      (R.continuous.comp_continuousOn (hj.comp R.continuous.continuousOn
        fun x (hx : |x.2| < η) => show |(R x).2| < η by rwa [hR2, abs_neg]))
      (fun x hx y hy h => R.injective (hji (show |(R x).2| < η by rwa [hR2, abs_neg])
        (show |(R y).2| < η by rwa [hR2, abs_neg]) (R.injective h)))
      (fun x hx h1 => by
        show R (j (R x)) = x
        rw [hfix (R x) (by rwa [hR2, abs_neg]) (by rwa [hR1]), hRR])
      (fun x hx h1 => by
        have h := hmaps (R x) (by rwa [hR2, abs_neg]) (by rwa [hR1])
        exact ⟨h.1, by simpa [hR2] using h.2⟩)
  -- the two balls are disjoint
  set B₂ : Set (ℂ × ℝ) := R ⁻¹' B'
  have hB₂low : ∀ x : ℂ × ℝ, ‖x.1‖ ≤ 2 → -(η / 2) < x.2 → x.2 ≤ η / 2 → j x ∉ B₂ :=
    fun x hx hl hu h => hB'low (R x) hx (by rw [hR2]; linarith) (by rw [hR2]; linarith) (by
      show R (j (R (R x))) ∈ B'
      rwa [hRR])
  have hB₂top : ∀ y ∈ B₂, ‖y‖ = 2 → y.2 ≤ -(η / 2) := fun y hy hn => by
    have := hB'top (R y) hy (by rwa [hRn])
    rw [hR2] at this
    linarith
  have hB₂fr : ∀ y ∈ frontier B₂, ‖y‖ = 2 ∨ ∃ x : ℂ × ℝ, x.2 = -(η / 2) ∧ ‖x.1‖ ≤ 2 ∧ j x = y :=
    fun y hy => by
      rw [← R.preimage_frontier] at hy
      rcases hB'fr _ hy with h | ⟨x, h1, h2, h3⟩
      · exact .inl (by rwa [hRn] at h)
      · exact .inr ⟨R x, by rw [hR2, h1], h2, R.injective h3⟩
  have hball : ∀ y ∈ interior B, ‖y‖ < 2 := fun y hy => by
    have := interior_mono hBsub hy
    rwa [interior_closedBall _ two_ne_zero, mem_ball_zero_iff] at this
  have hdisj : ∀ y ∈ B, y ∉ B₂ := by
    intro y hy hy'
    have hno : ∀ z ∈ interior B, z ∉ frontier B₂ := fun z hz h => by
      rcases hB₂fr z h with h | ⟨x, h1, h2, h3⟩
      · exact (hball z hz).ne h
      · exact hBlow x h2 h1.ge (by linarith) (h3.symm ▸ interior_subset hz)
    have hside : ∀ z ∈ interior B, z ∉ B₂ := by
      intro z hz hz'
      have hsub : interior B ⊆ B₂ := fun w hw => by
        by_contra hw'
        obtain ⟨v, hv, hvf⟩ := exists_mem_frontier hBi hz hz' hw hw'
        exact hno v hv hvf
      have hcl : IsClosed B₂ := hB'c.isClosed.preimage R.continuous
      have := hB₂top _ (closure_minimal hsub hcl (hBcl.symm ▸ hBmem)) (by simp [Prod.norm_def])
      simp only at this
      linarith
    have hyf : y ∈ frontier B := ⟨subset_closure hy, fun h => hside y h hy'⟩
    rcases hBfr y hyf with h | ⟨x, h1, h2, h3⟩
    · linarith [hBtop y hy h, hB₂top y hy' h]
    · exact hB₂low x h2 (by linarith) h1.le (h3.symm ▸ hy')
  -- the map
  set Gl : ℂ × ℝ → ℂ × ℝ := R ∘ G ∘ R
  set low : Set (ℂ × ℝ) := {x | ‖x‖ ≤ 2 ∧ x.2 ≤ -(η / 2)}
  have hlowR : ∀ x ∈ low, R x ∈ upperBox η := fun x hx =>
    ⟨(hRn x).trans_le hx.1, by rw [hR2]; linarith [hx.2]⟩
  have hGm' : ∀ x ∈ low, Gl x ∈ B₂ := fun x hx => by
    show R (R (G (R x))) ∈ B'
    rw [hRR]
    exact hGm (hlowR x hx)
  have hGid' : ∀ x ∈ low, ‖x‖ = 2 → Gl x = x := fun x hx h => by
    show R (G (R x)) = x
    rw [hGid _ (hlowR x hx) (by rwa [hRn]), hRR]
  have hGj' : ∀ x ∈ low, x.2 = -(η / 2) → Gl x = j x := fun x hx h => by
    show R (G (R x)) = j x
    rw [hGj _ (hlowR x hx) (by rw [hR2, h, neg_neg]), comp_apply, comp_apply, hRR, hRR]
  let Φ : ℂ × ℝ → ℂ × ℝ := fun x =>
    if |x.2| ≤ η / 2 then j x else if 2 ≤ ‖x‖ then x else if 0 < x.2 then F x else Gl x
  have hΦmid : ∀ x : ℂ × ℝ, |x.2| ≤ η / 2 → Φ x = j x := fun x hx => if_pos hx
  have hΦfar : ∀ x, 2 ≤ ‖x‖ → Φ x = x := fun x hx => by
    by_cases h : |x.2| ≤ η / 2
    · rw [hΦmid x h, hfix x (by linarith) ?_]
      rcases max_choice ‖x.1‖ ‖x.2‖ with h' | h' <;> rw [← Prod.norm_def] at h'
      · linarith
      · rw [Real.norm_eq_abs] at h'
        linarith
    · simp only [Φ, if_neg h, if_pos hx]
  have hΦup : ∀ x ∈ upperBox η, Φ x = F x := fun x hx => by
    rcases hx.2.eq_or_lt with h | h
    · rw [hΦmid x (by rw [← h, abs_of_pos (half_pos hη)]), hFj x hx h.symm]
    · have h0 : ¬ |x.2| ≤ η / 2 := not_le.2 (h.trans_le (le_abs_self _))
      rcases hx.1.eq_or_lt with h' | h'
      · rw [hΦfar x h'.ge, hFid x hx h']
      · simp only [Φ, if_neg h0, if_neg (not_le.2 h'), if_pos (show 0 < x.2 by linarith)]
  have hΦlow : ∀ x ∈ low, Φ x = Gl x := fun x hx => by
    rcases hx.2.eq_or_lt with h | h
    · rw [hΦmid x (by rw [h, abs_neg, abs_of_pos (half_pos hη)]), hGj' x hx h]
    · have h0 : ¬ |x.2| ≤ η / 2 := not_le.2 (lt_of_lt_of_le (by linarith) (neg_le_abs _))
      rcases hx.1.eq_or_lt with h' | h'
      · rw [hΦfar x h'.ge, hGid' x hx h']
      · simp only [Φ, if_neg h0, if_neg (not_le.2 h'), if_neg (show ¬ 0 < x.2 by linarith)]
  set mid : Set (ℂ × ℝ) := {x | |x.2| ≤ η / 2}
  set far : Set (ℂ × ℝ) := {x | 2 ≤ ‖x‖}
  have hcov : ∀ x, x ∈ (mid ∪ far) ∪ (upperBox η ∪ low) := fun x => by
    by_cases h : |x.2| ≤ η / 2
    · exact .inl (.inl h)
    rcases le_or_gt 2 ‖x‖ with h' | h'
    · exact .inl (.inr h')
    rcases lt_abs.1 (not_le.1 h) with h'' | h''
    · exact .inr (.inl ⟨h'.le, h''.le⟩)
    · exact .inr (.inr ⟨h'.le, by linarith⟩)
  have hupc : IsClosed (upperBox η) :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const continuous_snd)
  have hlowc : IsClosed low :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_snd continuous_const)
  have hΦc : Continuous Φ := by
    rw [← continuousOn_univ, ← eq_univ_of_forall hcov]
    have hmidc : IsClosed mid := isClosed_le continuous_snd.abs continuous_const
    have hfarc : IsClosed far := isClosed_le continuous_const continuous_norm
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hmidc.union hfarc) (hupc.union hlowc)
    · exact ((hj.mono fun x (hx : |x.2| ≤ η / 2) => show |x.2| < η by linarith).congr
        hΦmid).union_of_isClosed (continuousOn_id.congr hΦfar) hmidc hfarc
    · refine (hFc.congr hΦup).union_of_isClosed ?_ hupc hlowc
      exact (R.continuous.comp_continuousOn (hGc.comp R.continuous.continuousOn hlowR)).congr hΦlow
  -- injectivity, piece against piece
  have hmid2 : ∀ x ∈ mid, ‖x.1‖ ≤ 2 ∨ x ∈ far := fun x _ =>
    (le_or_gt ‖x.1‖ 2).imp_right fun h => h.le.trans (norm_fst_le x)
  have hmid_up : ∀ x ∈ mid, ∀ y ∈ upperBox η, ‖x.1‖ ≤ 2 → Φ x = Φ y → x = y := by
    intro x hx y hy h2 he
    have hx' : x ∈ upperBox η ↔ x.2 = η / 2 := by
      refine ⟨fun h => le_antisymm ((le_abs_self _).trans hx) h.2, fun h => ⟨?_, h.ge⟩⟩
      exact norm_prod_le_iff.2 ⟨h2, (Real.norm_eq_abs _).trans_le 
        (by linarith [show |x.2| ≤ η / 2 from hx])⟩
    by_cases h : x.2 = η / 2
    · exact hFi (hx'.2 h) hy (by rw [← hΦup x (hx'.2 h), ← hΦup y hy, he])
    · refine absurd ?_ (hBlow x h2 (neg_le_of_abs_le hx) (((le_abs_self _).trans hx).lt_of_ne h))
      rw [← hΦmid x hx, he, hΦup y hy]
      exact hFm hy
  have hmid_low : ∀ x ∈ mid, ∀ y ∈ low, ‖x.1‖ ≤ 2 → Φ x = Φ y → x = y := by
    intro x hx y hy h2 he
    by_cases h : x.2 = -(η / 2)
    · have hx' : x ∈ low := ⟨norm_prod_le_iff.2 ⟨h2, (Real.norm_eq_abs _).trans_le
        (by linarith [show |x.2| ≤ η / 2 from hx])⟩, h.le⟩
      rw [hΦlow x hx', hΦlow y hy] at he
      exact R.injective (hGi (hlowR x hx') (hlowR y hy) (R.injective he))
    · refine absurd ?_ (hB₂low x h2 ((neg_le_of_abs_le hx).lt_of_ne (Ne.symm h))
        ((le_abs_self _).trans hx))
      rw [← hΦmid x hx, he, hΦlow y hy]
      exact hGm' y hy
  have hfar_in : ∀ x ∈ far, ∀ y, y ∉ far → Φ x ≠ Φ y := by
    intro x hx y hy he
    rw [hΦfar x hx] at he
    have hy' : ‖y‖ < 2 := not_le.1 hy
    by_cases hym : y ∈ mid
    · rw [hΦmid y hym] at he
      have hys : |y.2| < η := by linarith [show |y.2| ≤ η / 2 from hym]
      rcases lt_or_ge ‖y.1‖ 1 with h | h
      · obtain ⟨h1, h2⟩ := hmaps y hys h
        rw [← he] at h1 h2
        refine absurd (show 2 ≤ ‖x‖ from hx) (not_le.2 ?_)
        exact lt_of_le_of_lt (max_le h1.le ((Real.norm_eq_abs _).trans_le h2.le)) one_lt_two
      · rw [hfix y hys h] at he
        exact hy (he ▸ hx)
    rcases hcov y with (h | h) | h
    · exact hym h
    · exact hy h
    rcases h with h | h
    · rw [hΦup y h] at he
      have hxB : x ∈ B := he ▸ hFm h
      have hn : ‖x‖ = 2 := le_antisymm (mem_closedBall_zero_iff.1 (hBsub hxB)) hx
      have hxu : x ∈ upperBox η := ⟨hn.le, hBtop x hxB hn⟩
      exact hy ((hFi hxu h ((hFid x hxu hn).trans he)) ▸ hx)
    · rw [hΦlow y h] at he
      have hxB : x ∈ B₂ := he ▸ hGm' y h
      have hn : ‖x‖ = 2 := le_antisymm
        ((hRn x).symm.trans_le (mem_closedBall_zero_iff.1 (hB'sub hxB))) hx
      have hxl : x ∈ low := ⟨hn.le, hB₂top x hxB hn⟩
      have h' := (hGid' x hxl hn).trans he
      exact hy ((R.injective (hGi (hlowR x hxl) (hlowR y h) (R.injective h'))) ▸ hx)
  have hΦi : Injective Φ := by
    intro x y he
    by_cases hxf : x ∈ far <;> by_cases hyf : y ∈ far
    · rwa [hΦfar x hxf, hΦfar y hyf] at he
    · exact absurd he (hfar_in x hxf y hyf)
    · exact absurd he.symm (hfar_in y hyf x hxf)
    have hx2 : ‖x.1‖ ≤ 2 := (norm_fst_le x).trans (not_le.1 hxf).le
    have hy2 : ‖y.1‖ ≤ 2 := (norm_fst_le y).trans (not_le.1 hyf).le
    rcases (hcov x) with (hx | hx) | (hx | hx)
    · rcases (hcov y) with (hy | hy) | (hy | hy)
      · rw [hΦmid x hx, hΦmid y hy] at he
        exact hji (show |x.2| < η by linarith [show |x.2| ≤ η / 2 from hx])
          (show |y.2| < η by linarith [show |y.2| ≤ η / 2 from hy]) he
      · exact absurd hy hyf
      · exact hmid_up x hx y hy hx2 he
      · exact hmid_low x hx y hy hx2 he
    · exact absurd hx hxf
    · rcases (hcov y) with (hy | hy) | (hy | hy)
      · exact (hmid_up y hy x hx hy2 he.symm).symm
      · exact absurd hy hyf
      · rw [hΦup x hx, hΦup y hy] at he
        exact hFi hx hy he
      · rw [hΦup x hx, hΦlow y hy] at he
        exact absurd (hGm' y hy) (he ▸ hdisj _ (hFm hx))
    · rcases (hcov y) with (hy | hy) | (hy | hy)
      · exact (hmid_low y hy x hx hy2 he.symm).symm
      · exact absurd hy hyf
      · rw [hΦlow x hx, hΦup y hy] at he
        exact absurd (hGm' x hx) (he.symm ▸ hdisj _ (hFm hy))
      · rw [hΦlow x hx, hΦlow y hy] at he
        exact R.injective (hGi (hlowR x hx) (hlowR y hy) (R.injective he))
  -- surjectivity
  have hopen : IsOpenMap Φ := fun U hU =>
    isOpen_image_of_continuousOn_injOn hU hΦc.continuousOn hΦi.injOn
  have hrange : range Φ = Φ '' closedBall 0 2 ∪ far := by
    refine Subset.antisymm ?_ (union_subset (image_subset_range _ _) fun y hy => ⟨y, hΦfar y hy⟩)
    rintro _ ⟨x, rfl⟩
    rcases le_or_gt 2 ‖x‖ with h | h
    · exact .inr ((hΦfar x h).symm ▸ h)
    · exact .inl ⟨x, mem_closedBall_zero_iff.2 h.le, rfl⟩
  have hclosed : IsClosed (range Φ) := hrange ▸
    ((isCompact_closedBall _ _).image hΦc).isClosed.union
      (isClosed_le continuous_const continuous_norm)
  have hsurj : Surjective Φ := range_eq_univ.1
    (IsClopen.eq_univ ⟨hclosed, hopen.isOpen_range⟩ (range_nonempty Φ))
  refine ⟨(Equiv.ofBijective Φ ⟨hΦi, hsurj⟩).toHomeomorphOfContinuousOpen hΦc hopen, ?_, hΦfar⟩
  refine eventually_nhdsSet_iff_exists.2
    ⟨{x | |x.2| < η / 2}, isOpen_lt continuous_snd.abs continuous_const,
      fun x (hx : x.2 = 0) => show |x.2| < η / 2 by rw [hx, abs_zero]; exact half_pos hη,
      fun x hx => hΦmid x (le_of_lt hx)⟩

end Smoothing

end Canon

end
