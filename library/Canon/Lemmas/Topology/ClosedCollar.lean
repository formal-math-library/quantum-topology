/-
Straightening a homeomorphism in collars over bottoms that need not be compact.
-/
import Canon.Lemmas.Topology.CollarRetraction
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Topology.UnitInterval

/-!
# Homeomorphisms in collars over bottoms that need not be compact

Let the parts of bounded height of an open collar be closed.  Then maps can be changed inside the
collar also if its bottom is not compact: a homeomorphism that carries bottom onto bottom is
straightened to a product in the unit collars, and a motion of the bottom is spread over the collar.

## Main results

* `Manifold.exists_equiv_collarPush`: the straightening.
* `Manifold.exists_equiv_collarShift`: the motion of the bottom.
-/

open Set Filter Function Topology

namespace Manifold

variable {B X Z : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Z]
  {c : EuclideanHalfSpace 1 × B → X}

/-- A map that is continuous on a collar and agrees with a continuous map off a closed part of it is
continuous. -/
theorem continuous_of_closedCollar (hc : IsOpenEmbedding c) {r : ℝ}
    (hr : IsClosed (c '' {p | halfLineCoord p.1 ≤ r})) {f g : X → Z} (hg : Continuous g)
    (hfc : Continuous (f ∘ c)) (hout : ∀ x ∉ c '' {p | halfLineCoord p.1 ≤ r}, f x = g x) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    exact hc.continuousAt_iff.1 hfc.continuousAt
  · refine hg.continuousAt.congr ?_
    filter_upwards [hr.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with z hz
    exact (hout z hz).symm

variable (hc : IsOpenEmbedding c) (hcl : ∀ r, IsClosed (c '' {p | halfLineCoord p.1 ≤ r}))

include hc hcl

/-- A continuous change of the heights of a collar that is the identity from some height on extends
continuously by the identity. -/
theorem continuous_extend_collar {φ : ℝ → ℝ} (hφ : Continuous φ) {r : ℝ}
    (hr : ∀ s, r ≤ s → φ s = s) :
    Continuous (extend c (fun p => c (halfLineMk (φ (halfLineCoord p.1)), p.2)) id) := by
  refine continuous_of_closedCollar hc (hcl r) continuous_id
    (((hc.continuous.comp (((continuous_halfLineMk.comp (hφ.comp (continuous_halfLineCoord.comp
      continuous_fst)))).prodMk continuous_snd))).congr fun p =>
        (hc.injective.extend_apply _ _ p).symm) fun x hx => ?_
  by_cases h : x ∈ range c
  · obtain ⟨p, rfl⟩ := h
    rw [hc.injective.extend_apply, hr _ (le_of_not_ge fun h => hx ⟨p, h, rfl⟩), halfLineMk_coord]
    rfl
  · exact extend_apply' _ _ _ h

/-- The retraction of a collar has a continuous section with values beyond height one. -/
theorem exists_collarRetract_section :
    ∃ P : X → X, Continuous P ∧ ∀ x, collarRetract c (P x) = x ∧ collarDepth c (P x) = 1 := by
  refine ⟨_, continuous_extend_collar hc hcl (φ := fun s => max s (1 + 2 / 3 * s)) (by fun_prop)
    (r := 3) fun s hs => max_eq_left (by linarith), fun x => ?_⟩
  by_cases h : x ∈ range c
  · obtain ⟨p, rfl⟩ := h
    have h0 := halfLineCoord_nonneg p.1
    have h1 : 1 ≤ max (halfLineCoord p.1) (1 + 2 / 3 * halfLineCoord p.1) :=
      le_max_of_le_right (by linarith)
    rw [hc.injective.extend_apply, collarRetract_apply hc.injective, collarDepth_apply hc.injective,
      halfLineCoord_mk_of_nonneg (by linarith), min_eq_right h1]
    refine ⟨congrArg c (Prod.ext (halfLine_ext ?_) rfl), rfl⟩
    rw [halfLineCoord_mk_of_nonneg (collarSlide_nonneg _)]
    rcases le_total 3 (halfLineCoord p.1) with h | h
    · rw [max_eq_left (by linarith), collarSlide_of_three_le h]
    · rw [max_eq_right (by linarith), collarSlide, min_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
  · rw [extend_apply' _ _ _ h]
    exact ⟨collarRetract_of_notMem h, collarDepth_of_notMem h⟩

/-- **Straightening a homeomorphism in collars.**  A homeomorphism that carries the bottom of a
collar onto that of another gives a continuous bijection that is a product in the unit collars. -/
theorem exists_equiv_collarPush {B' Y : Type*} [TopologicalSpace B'] [TopologicalSpace Y]
    {c' : EuclideanHalfSpace 1 × B' → Y} (hc' : IsOpenEmbedding c')
    (hcl' : ∀ r, IsClosed (c' '' {p | halfLineCoord p.1 ≤ r})) (e : X ≃ₜ Y) (e' : B ≃ₜ B')
    (hbot : ∀ b, e (c (halfLineMk 0, b)) = c' (halfLineMk 0, e' b)) :
    ∃ e₁ : X ≃ Y, Continuous e₁ ∧ ∀ r b, halfLineCoord r ≤ 1 → e₁ (c (r, b)) = c' (r, e' b) := by
  have hex : ∀ x, ∃ y, collarRetract c' y = e (collarRetract c x) ∧
      collarDepth c' y = collarDepth c x := fun x => by
    obtain ⟨hmem, hor⟩ := collarDepth_mem hc.injective x
    exact exists_collarRetract_eq hc'.injective hmem
      (hor.imp id fun ⟨b, hb⟩ => ⟨e' b, by rw [hb, hbot]⟩)
  choose e₁ hr hd using hex
  have hbij : Bijective e₁ := by
    refine ⟨fun x x' h => eq_of_collarRetract_eq hc.injective (e.injective ?_) ?_, fun y => ?_⟩
    · rw [← hr, ← hr, h]
    · rw [← hd, ← hd, h]
    · obtain ⟨hmem, hor⟩ := collarDepth_mem hc'.injective y
      obtain ⟨x, hx1, hx2⟩ := exists_collarRetract_eq (y := e.symm (collarRetract c' y))
        hc.injective hmem (hor.imp id fun ⟨b, hb⟩ => ⟨e'.symm b, e.injective (by
          rw [e.apply_symm_apply, hbot, e'.apply_symm_apply, hb])⟩)
      exact ⟨x, eq_of_collarRetract_eq hc'.injective (by rw [hr, hx1, e.apply_symm_apply])
        (by rw [hd, hx2])⟩
  have hprod : ∀ r b, halfLineCoord r ≤ 1 → e₁ (c (r, b)) = c' (r, e' b) := fun r b h =>
    eq_of_collarRetract_eq hc'.injective
      (by rw [hr, collarRetract_of_le_one hc.injective b h,
        collarRetract_of_le_one hc'.injective _ h, hbot])
      (by rw [hd, collarDepth_apply hc.injective, collarDepth_apply hc'.injective])
  refine ⟨.ofBijective e₁ hbij, ?_, hprod⟩
  obtain ⟨P, hP, hPr⟩ := exists_collarRetract_section hc' hcl'
  have hfar : ∀ x, collarDepth c x = 1 → e₁ x = P (e (collarRetract c x)) := fun x hx =>
    eq_of_collarRetract_eq hc'.injective (by rw [hr, (hPr _).1]) (by rw [hd, hx, (hPr _).2])
  have hR : Continuous (collarRetract c) := continuous_extend_collar hc hcl continuous_collarSlide
    fun s hs => collarSlide_of_three_le hs
  refine continuous_of_closedCollar (f := e₁) hc (hcl 1) (hP.comp (e.continuous.comp hR)) ?_
    fun x hx => hfar x ?_
  · refine (Continuous.if_le (hc'.continuous.comp
      (continuous_fst.prodMk (e'.continuous.comp continuous_snd)))
      (hP.comp (e.continuous.comp (hR.comp hc.continuous)))
      (continuous_halfLineCoord.comp continuous_fst) (continuous_const (y := (1 : ℝ)))
      fun p hp => ?_).congr fun p => ?_
    · exact (hprod p.1 p.2 (le_of_eq hp)).symm.trans (hfar _ (by
        rw [collarDepth_apply hc.injective]
        exact min_eq_right (ge_of_eq hp)))
    · split_ifs with h
      · exact (hprod p.1 p.2 h).symm
      · exact (hfar _ (by
          rw [collarDepth_apply hc.injective]
          exact min_eq_right (le_of_not_ge h))).symm
  · by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      rw [collarDepth_apply hc.injective, min_eq_right (le_of_not_ge fun h => hx ⟨p, h, rfl⟩)]
    · exact collarDepth_of_notMem h

/-- **Moving the bottom of a collar.**  A motion of the bottom of a collar through bijections is
spread over the collar: some continuous bijection of the space is the end of the motion in the unit
collar. -/
theorem exists_equiv_collarShift {H : unitInterval → B → B}
    (hH : Continuous fun p : unitInterval × B => H p.1 p.2) (hb : ∀ s, Bijective (H s))
    (h0 : ∀ y, H 0 y = y) :
    ∃ G : X ≃ X, Continuous G ∧ ∀ r b, halfLineCoord r ≤ 1 → G (c (r, b)) = c (r, H 1 b) := by
  let κ : EuclideanHalfSpace 1 → unitInterval := fun r =>
    projIcc 0 1 zero_le_one (2 - halfLineCoord r)
  have hκ : Continuous κ := continuous_projIcc.comp (continuous_const.sub continuous_halfLineCoord)
  let G : X ≃ X := Equiv.Perm.viaEmbedding ((Equiv.refl (EuclideanHalfSpace 1)).prodShear
    fun r => .ofBijective _ (hb (κ r))) ⟨c, hc.injective⟩
  have hG : ∀ p, G (c p) = c (p.1, H (κ p.1) p.2) := fun p =>
    Equiv.Perm.viaEmbedding_apply _ ⟨c, hc.injective⟩ p
  refine ⟨G, continuous_of_closedCollar (f := G) hc (hcl 2) continuous_id ?_ fun x hx => ?_,
    fun r b hr => ?_⟩
  · exact (hc.continuous.comp (continuous_fst.prodMk (hH.comp ((hκ.comp continuous_fst).prodMk
      continuous_snd)))).congr fun p => (hG p).symm
  · by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      have hp : κ p.1 = 0 := projIcc_of_le_left _ (sub_nonpos.2
        (le_of_not_ge fun h => hx ⟨p, h, rfl⟩))
      rw [hG, hp, h0]
      rfl
    · exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h
  · have hr1 : κ r = 1 := projIcc_of_right_le _ (by linarith)
    rw [hG, hr1]

end Manifold
