/-
The complement in the three-sphere of a planar wedge of circles.
-/
import Canon.Knot.Stereographic
import Canon.Lemmas.Jacobi.AttachingPoints
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Manifold3.PlanarWedgeFunction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# The complement of a planar wedge of circles in the three-sphere

An inversion about the common point `p` of the circles carries the three-sphere without `p` onto
three-space and the other points of the circles onto parallel lines of the plane `z = 0`.  So the
complement of a wedge of `g` circles is homotopy equivalent to the plane without `g` points.

## Main results

* `PlanarWedge.nonempty_homotopyEquiv_compl`.
-/

open Set Topology Metric

noncomputable section

namespace PlanarWedge

/-- The reflection of the three-sphere in the equator. -/
def equatorFlip : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere
    (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun y := ⟨!₂[y.1 0, y.1 1, y.1 2, -y.1 3], by
    have h := mem_sphere_zero_iff_norm.1 y.2
    rw [mem_sphere_zero_iff_norm]
    refine Eq.trans ?_ h
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_four]⟩
  invFun y := ⟨!₂[y.1 0, y.1 1, y.1 2, -y.1 3], by
    have h := mem_sphere_zero_iff_norm.1 y.2
    rw [mem_sphere_zero_iff_norm]
    refine Eq.trans ?_ h
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_four]⟩
  left_inv y := by ext j; fin_cases j <;> simp
  right_inv y := by ext j; fin_cases j <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    refine continuous_pi fun j => ?_
    fin_cases j <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    refine continuous_pi fun j => ?_
    fin_cases j <;> simp <;> fun_prop

/-- The reflection in the equator is the inversion in the unit sphere. -/
theorem equatorFlip_stereoInv {z : (EuclideanSpace ℝ (Fin 3))} (hz : z ≠ 0) :
    equatorFlip (Knot.stereoInv z) = Knot.stereoInv ((‖z‖ ^ 2)⁻¹ • z) := by
  have hn : ‖(‖z‖ ^ 2)⁻¹ • z‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := by
    have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  have h1 : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  have h2 : (‖z‖ ^ 2)⁻¹ + 1 ≠ 0 := by positivity
  have h0 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  refine Subtype.ext ?_
  ext j
  simp only [equatorFlip, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Knot.stereoInv_coe,
    Knot.stereoVec, hn]
  fin_cases j <;> simp <;> field_simp <;> ring

/-- The pole that inverse stereographic projection misses. -/
def pole : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨EuclideanSpace.single 3 1, by simp⟩

/-- Inverse stereographic projection misses exactly the pole. -/
theorem range_stereoInv_eq : range Knot.stereoInv = {pole}ᶜ := by
  rw [Knot.range_stereoInv]
  ext y
  simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
  refine not_congr ⟨fun h3 => ?_, fun h => by simp [h, pole]⟩
  have h1 : ∑ i, y.1 i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.1 y.2, one_pow]
  rw [Fin.sum_univ_four, h3] at h1
  refine Subtype.ext ?_
  ext j
  fin_cases j <;> simp [pole, h3] <;> nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1),
    sq_nonneg (y.1 2)]

/-- The sphere as the one-point compactification of space moved by `v`. -/
def compactification (v : (EuclideanSpace ℝ (Fin 3))) : OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  OnePoint.equivOfIsEmbeddingOfRangeEq pole (fun x => Knot.stereoInv (x + v))
    (Knot.isOpenEmbedding_stereoInv.comp (Homeomorph.addRight v).isOpenEmbedding).isEmbedding
    (by
      rw [← range_stereoInv_eq]
      exact (Homeomorph.addRight v).surjective.range_comp Knot.stereoInv)

/-- The inversion about `p`, read on the sphere. -/
def inversionAt (p : (EuclideanSpace ℝ (Fin 3))) (z : (EuclideanSpace ℝ (Fin 3))) : (sphere
    (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  compactification p ((compactification 0).symm (equatorFlip (Knot.stereoInv z)))

/-- The value of the compactification at a point of space. -/
theorem compactification_coe (v x : (EuclideanSpace ℝ (Fin 3))) :
    compactification v (x : OnePoint (EuclideanSpace ℝ (Fin 3))) = Knot.stereoInv (x + v) :=
  OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe ..

/-- The compactification sends infinity to the pole. -/
theorem compactification_infty (v : (EuclideanSpace ℝ (Fin 3))) : compactification v
    OnePoint.infty = pole :=
  OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty ..

/-- The inversion off its centre. -/
theorem inversionAt_of_ne {p z : (EuclideanSpace ℝ (Fin 3))} (hz : z ≠ 0) :
    inversionAt p z = Knot.stereoInv (p + (‖z‖ ^ 2)⁻¹ • z) := by
  rw [inversionAt, equatorFlip_stereoInv hz]
  have : (compactification 0).symm (Knot.stereoInv ((‖z‖ ^ 2)⁻¹ • z)) =
      (((‖z‖ ^ 2)⁻¹ • z : (EuclideanSpace ℝ (Fin 3))) : OnePoint (EuclideanSpace ℝ (Fin 3))) := by
    rw [Homeomorph.symm_apply_eq, compactification_coe, add_zero]
  rw [this, compactification_coe, add_comm]

/-- The inversion sends its centre to the pole. -/
theorem inversionAt_zero (p : (EuclideanSpace ℝ (Fin 3))) : inversionAt p 0 = pole := by
  have hflip : equatorFlip (Knot.stereoInv 0) = pole := by
    refine Subtype.ext ?_
    ext j
    simp only [equatorFlip, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Knot.stereoInv_coe,
      Knot.stereoVec, pole]
    fin_cases j <;> simp
  have : (compactification 0).symm pole = OnePoint.infty := by
    rw [Homeomorph.symm_apply_eq, compactification_infty]
  rw [inversionAt, hflip, this, compactification_infty]

/-- The inversion about `p` is an open embedding. -/
theorem isOpenEmbedding_inversionAt (p : (EuclideanSpace ℝ (Fin 3))) : IsOpenEmbedding
    (inversionAt p) :=
  (equatorFlip.trans ((compactification 0).symm.trans (compactification p))).isOpenEmbedding.comp
    Knot.isOpenEmbedding_stereoInv

/-- The inversion about `p` misses exactly the image of `p`. -/
theorem range_inversionAt (p : (EuclideanSpace ℝ (Fin 3))) : range (inversionAt p) =
    {Knot.stereoInv p}ᶜ := by
  let e := equatorFlip.trans ((compactification 0).symm.trans (compactification p))
  have hflip : equatorFlip pole = Knot.stereoInv 0 := by
    refine Subtype.ext ?_
    ext j
    simp only [equatorFlip, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Knot.stereoInv_coe,
      Knot.stereoVec, pole]
    fin_cases j <;> simp
  have he : e pole = Knot.stereoInv p := by
    have : (compactification 0).symm (Knot.stereoInv 0) = ((0 : (EuclideanSpace ℝ (Fin 3))) :
        OnePoint (EuclideanSpace ℝ (Fin 3))) := by
      rw [Homeomorph.symm_apply_eq, compactification_coe, add_zero]
    simp [e, hflip, this, compactification_coe]
  rw [show inversionAt p = e ∘ Knot.stereoInv from rfl, range_comp, range_stereoInv_eq,
    image_compl_eq e.bijective, image_singleton, he]

variable {g : ℕ}

/-- The complement of the lines that the inversion makes of the circles. -/
def lineCompl (b : Fin g → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {w | ∀ i, ¬(w 2 = 0 ∧ w 0 = b i)}

/-- In the adapted frame the inversion carries the complement of lines onto that of the wedge. -/
theorem inversionAt_mem_image_iff {p : (EuclideanSpace ℝ (Fin 3))} {c : Fin g →
    (EuclideanSpace ℝ (Fin 3))} {u₀ u₁ : ℝ} {a : Fin g → ℝ}
    (hp : p 2 = 0) (hu : u₀ ^ 2 + u₁ ^ 2 = 1) (ha0 : ∀ i, a i ≠ 0)
    (ha : ∀ i, c i 0 - p 0 = a i * u₀ ∧ c i 1 - p 1 = a i * u₁) (w : (EuclideanSpace ℝ (Fin 3))) :
    inversionAt p (planeFrame u₀ (-u₁) w) ∈ Knot.stereoInv '' insert p (⋃ i, circle p (c i)) ↔
      ∃ i, w 2 = 0 ∧ w 0 = 1 / (2 * a i) := by
  set z := planeFrame u₀ (-u₁) w with hz_def
  have hw : planeFrame u₀ u₁ z = w := planeFrame_comp hu w
  have hw0 : w 0 = u₀ * z 0 + u₁ * z 1 := (congrArg (fun y : (EuclideanSpace ℝ (Fin 3)) => y 0)
      hw).symm
  have hw2 : w 2 = z 2 := (congrArg (fun y : (EuclideanSpace ℝ (Fin 3)) => y 2) hw).symm
  rcases eq_or_ne z 0 with hz | hz
  · have hpole : pole ∉ range Knot.stereoInv := by simp [range_stereoInv_eq]
    have h1 : inversionAt p z ∉ Knot.stereoInv '' insert p (⋃ i, circle p (c i)) := by
      rw [hz, inversionAt_zero]
      exact fun h => hpole (image_subset_range _ _ h)
    have h2 : ¬∃ i, w 2 = 0 ∧ w 0 = 1 / (2 * a i) := by
      rintro ⟨i, -, hi⟩
      rw [hw0, hz] at hi
      simp at hi
      exact ha0 i hi
    exact iff_of_false h1 h2
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have hne : p + (‖z‖ ^ 2)⁻¹ • z ≠ p := by simp [hz]
  rw [inversionAt_of_ne hz, Knot.stereoInv_injective.mem_set_image, mem_insert_iff,
    or_iff_right hne, mem_iUnion]
  refine exists_congr fun i => ?_
  obtain ⟨h0, h1⟩ := ha i
  have hs : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  rw [mem_circle_iff hp, hw2, hw0]
  simp only [planeSq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp, zero_add,
    add_sub_cancel_left, h0, h1, mul_eq_zero, inv_eq_zero, hn, false_or]
  refine and_congr_right fun h2 => ?_
  rw [h2] at hs
  have : a i ≠ 0 := ha0 i
  field_simp
  constructor <;> intro h
  · refine mul_left_cancel₀ hn ?_
    linear_combination -h - hs
  · linear_combination -hs - ‖z‖ ^ 2 * h

/-- **The complement of the wedge.**  In the three-sphere the complement of a planar wedge of `g`
circles is homotopy equivalent to the plane without `g` points. -/
theorem nonempty_homotopyEquiv_compl {p : (EuclideanSpace ℝ (Fin 3))} {c : Fin g →
    (EuclideanSpace ℝ (Fin 3))} (hp : p 2 = 0)
    (hc : ∀ i, c i 2 = 0 ∧ c i ≠ p)
    (hcc : ∀ i j, i ≠ j → circle p (c i) ∩ circle p (c j) = {p}) :
    Nonempty (ContinuousMap.HomotopyEquiv
      ↥((Knot.stereoInv '' insert p (⋃ i, circle p (c i)))ᶜ)
      ↥{z : ℂ | ∀ k : Fin g, z ≠ ((k : ℕ) : ℂ)}) := by
  classical
  obtain ⟨u₀, u₁, a, hu, ha0, ha⟩ : ∃ (u₀ u₁ : ℝ) (a : Fin g → ℝ), u₀ ^ 2 + u₁ ^ 2 = 1 ∧
      (∀ i, a i ≠ 0) ∧ ∀ i, c i 0 - p 0 = a i * u₀ ∧ c i 1 - p 1 = a i * u₁ := by
    rcases eq_or_ne g 0 with rfl | hg
    · exact ⟨1, 0, Fin.elim0, by norm_num, fun i => i.elim0, fun i => i.elim0⟩
    · exact exists_axis hg hp hc hcc
  have hainj : Function.Injective a := fun i j hij => by
    by_contra hne
    have hcij : c i = c j := by
      obtain ⟨h0, h1⟩ := ha i
      obtain ⟨k0, k1⟩ := ha j
      ext l
      fin_cases l <;> simp <;> first | linarith [(hc i).1, (hc j).1] | (rw [hij] at h0 h1; linarith)
    have hmem : (2 : ℝ) • c i - p ∈ circle p (c i) ∩ circle p (c j) := by
      rw [← hcij, inter_self]
      refine ⟨by simp [(hc i).1, hp], ?_⟩
      rw [dist_eq_norm, dist_eq_norm, show (2 : ℝ) • c i - p - c i = -(p - c i) by module,
        norm_neg]
    rw [hcc i j hne, mem_singleton_iff] at hmem
    have : (2 : ℝ) • c i = (2 : ℝ) • p := by rw [two_smul ℝ p, ← sub_eq_iff_eq_add]; exact hmem
    exact (hc i).2 ((smul_right_injective (EuclideanSpace ℝ (Fin 3)) two_ne_zero) this)
  let b : Fin g → ℝ := fun i => 1 / (2 * a i)
  have hbinj : Function.Injective b := fun i j h => hainj (by simpa [b] using h)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ ≃o ℝ, Finset.image (fun i => ψ (b i)) Finset.univ =
      Finset.univ.image fun k : Fin g => ((k : ℕ) : ℝ) := by
    set s := Finset.univ.image b
    have hs : s.card = g := by simp [s, Finset.card_image_of_injective _ hbinj]
    obtain ⟨ψ, hψ⟩ := Jacobi.TangleDiagram.exists_orderIso_map_eq
      (u := List.ofFn (s.orderEmbOfFin hs)) (v := List.ofFn fun k : Fin g => ((k : ℕ) : ℝ))
      (List.pairwise_ofFn.2 fun i j h => (s.orderEmbOfFin hs).strictMono h)
      (List.pairwise_ofFn.2 fun i j h => Nat.cast_lt.2 h) (by simp)
    refine ⟨ψ, ?_⟩
    show Finset.univ.image (ψ ∘ b) = _
    rw [← Finset.image_image, show Finset.univ.image b = s from rfl,
      ← Finset.image_orderEmbOfFin_univ s hs, Finset.image_image]
    rw [List.map_ofFn] at hψ
    rw [List.ofFn_inj] at hψ
    rw [hψ]
  let G : (EuclideanSpace ℝ (Fin 3)) → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := inversionAt p
      ∘ planeFrame u₀ (-u₁)
  have hFinv : ∀ x, planeFrame u₀ (-u₁) (planeFrame u₀ u₁ x) = x := fun x => by
    simpa using planeFrame_comp (u₁ := -u₁) (by rw [neg_sq]; exact hu) x
  let F : (EuclideanSpace ℝ (Fin 3)) ≃ₜ (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := planeFrame u₀ (-u₁)
      invFun := planeFrame u₀ u₁
      left_inv := planeFrame_comp hu
      right_inv := hFinv
      continuous_toFun := (planeFrame u₀ (-u₁)).continuous
      continuous_invFun := (planeFrame u₀ u₁).continuous }
  have hG : IsOpenEmbedding G := (isOpenEmbedding_inversionAt p).comp F.isOpenEmbedding
  have hrange : range G = {Knot.stereoInv p}ᶜ := by
    rw [show G = inversionAt p ∘ F from rfl, F.surjective.range_comp, range_inversionAt]
  set W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := (Knot.stereoInv '' insert p
      (⋃ i, circle p (c i)))ᶜ with hW
  have hWsub : W ⊆ range G := by
    rw [hrange]
    exact fun y hy hyp => hy (hyp ▸ mem_image_of_mem _ (mem_insert _ _))
  have hpre : G ⁻¹' W = lineCompl b := by
    ext w
    simp only [hW, mem_preimage, mem_compl_iff, G, Function.comp_apply,
      inversionAt_mem_image_iff hp hu ha0 ha, lineCompl, mem_ofPred_eq, not_exists, b]
  -- the sphere without the wedge, space without lines
  have e₁ : ↥W ≃ₜ ↥(lineCompl b) :=
    ((Homeomorph.setCongr hpre).symm.trans
      (IsHomeomorph.homeomorph (W.restrictPreimage G)
        ⟨(hG.continuous.restrictPreimage), (Set.restrictPreimage_isOpenEmbedding W hG).isOpenMap,
          hG.injective.restrictPreimage W, fun y => by
            obtain ⟨x, hx⟩ := hWsub y.2
            exact ⟨⟨x, by simp [hx]⟩, Subtype.ext hx⟩⟩)).symm
  -- split off the direction of the lines
  set Q : Set ℂ := {z | ∀ k : Fin g, z ≠ ((k : ℕ) : ℂ)}
  have hQ : ∀ w : (EuclideanSpace ℝ (Fin 3)), w ∈ lineCompl b ↔ (⟨ψ (w 0), w 2⟩ : ℂ) ∈ Q := fun w
      => by
    simp only [lineCompl, mem_ofPred_eq, Q]
    constructor
    · intro h k hk
      have hre : ψ (w 0) = ((k : ℕ) : ℝ) := by simpa using congrArg Complex.re hk
      have him : w 2 = 0 := by simpa using congrArg Complex.im hk
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (show ((k : ℕ) : ℝ) ∈
        Finset.image (fun i => ψ (b i)) Finset.univ by rw [hψ]; simp)
      exact h i ⟨him, ψ.injective (by rw [hi, ← hre])⟩
    · rintro h i ⟨h2, h0⟩
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (show ψ (b i) ∈
        Finset.univ.image fun k : Fin g => ((k : ℕ) : ℝ) by rw [← hψ]; simp)
      refine h k (Complex.ext ?_ ?_)
      · simp [h0, hk]
      · simp [h2]
  let e₂ : ↥(lineCompl b) ≃ₜ ↥Q × ℝ :=
    { toFun := fun w => (⟨⟨ψ (w.1 0), w.1 2⟩, (hQ w.1).1 w.2⟩, w.1 1)
      invFun := fun q => ⟨!₂[ψ.symm q.1.1.re, q.2, q.1.1.im], (hQ _).2 (by simp)⟩
      left_inv := fun w => by ext j; fin_cases j <;> simp
      right_inv := fun q => by simp
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
        exact Complex.equivRealProdCLM.symm.continuous.comp
          ((ψ.continuous.comp (by fun_prop)).prodMk (by fun_prop))
      continuous_invFun := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
        fin_cases j <;> simp
        · exact ψ.symm.continuous.comp (by fun_prop)
        all_goals fun_prop }
  obtain ⟨u⟩ := ContractibleSpace.hequiv_unit' (X := ℝ)
  exact ⟨((e₁.trans e₂).toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.refl _).prodCongr u)).trans
    (Homeomorph.prodPUnit _).toHomotopyEquiv⟩

end PlanarWedge
