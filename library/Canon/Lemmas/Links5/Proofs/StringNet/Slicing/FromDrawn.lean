/-
A graph drawn in a plate with free positions on the horizontal lines is pictured there.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Plane.OrientationFamily

/-!
# From drawn graphs to pictures

A move of the points of every horizontal line of the square is a homeomorphism of the square that
preserves the orientation. So a part of a graph that is drawn as a sliced picture up to such a move
is pictured.

## Main results

* `Links5.StringNet.isPlateMap_of_lines`: moves of the points of the horizontal lines are maps of
  plates.
* `Links5.StringNet.IsDrawn.isPictured`: what is drawn is pictured.
-/

open CategoryTheory MonoidalCategory Set Function Topology
open scoped unitInterval

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (Leg legsObj GraphData castLine lineObj)
open Canon.StringNet (SlicedNet unitSquare)
open Canon.StringNet.SlicedNet (bottomPoint)

universe s v u

/-! ### Moves of the horizontal lines -/

/-- A move of the points of every horizontal line of the square is a map of plates. -/
theorem isPlateMap_of_lines {K : ℂ → ℂ} (hc : ContinuousOn K unitSquare)
    (him : ∀ z ∈ unitSquare, (K z).im = z.im)
    (hre : ∀ y ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun x : ℝ => (K ⟨x, y⟩).re) (Icc 0 1) ∧
      (K ⟨0, y⟩).re = 0 ∧ (K ⟨1, y⟩).re = 1) : IsPlateMap K unitSquare unitSquare := by
  have hlt : ∀ z ∈ unitSquare, ∀ w ∈ unitSquare, z.im = w.im → z.re < w.re →
      (K z).re < (K w).re := by
    rintro ⟨x, y⟩ hz ⟨x', y'⟩ hw (rfl : y = y') h
    exact (hre y hz.2).1 hz.1 hw.1 h
  refine ⟨hc, fun z hz w hw e => ?_, ?_, fun p hp => ?_⟩
  · have hi : z.im = w.im := by rw [← him z hz, ← him w hw, e]
    rcases lt_trichotomy z.re w.re with h | h | h
    · exact absurd (congrArg Complex.re e) (hlt z hz w hw hi h).ne
    · exact Complex.ext h hi
    · exact absurd (congrArg Complex.re e) (hlt w hw z hz hi.symm h).ne'
  · refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨⟨x, y⟩, hz, rfl⟩
      obtain ⟨hm, h0, h1⟩ := hre y hz.2
      refine ⟨⟨?_, ?_⟩, by rw [mem_preimage, him _ hz]; exact hz.2⟩
      · exact h0.symm.trans_le (hm.monotoneOn (left_mem_Icc.2 zero_le_one) hz.1 hz.1.1)
      · exact (hm.monotoneOn hz.1 (right_mem_Icc.2 zero_le_one) hz.1.2).trans_eq h1
    · obtain ⟨-, h0, h1⟩ := hre w.im hw.2
      have hm : ContinuousOn (fun x : ℝ => (K ⟨x, w.im⟩).re) (Icc 0 1) :=
        Complex.continuous_re.comp_continuousOn (hc.comp
          (Complex.equivRealProdCLM.symm.continuous.comp
            (Continuous.prodMk_left w.im)).continuousOn fun x hx => ⟨hx, hw.2⟩)
      obtain ⟨x, hx, hxw⟩ := intermediate_value_Icc zero_le_one hm
        (show w.re ∈ Icc _ _ by rw [h0, h1]; exact hw.1)
      exact ⟨⟨x, w.im⟩, ⟨hx, hw.2⟩, Complex.ext hxw (him _ ⟨hx, hw.2⟩)⟩
  · obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hp)
    have := Canon.isPlaneOrientationPreservingAt_of_family (H := fun (t : I) (z : ℂ) =>
      (1 - t : ℝ) * z + (t : ℝ) * K z) (p := p) hR ?_ ?_ (a := 0) (b := 1) ?_
    · simpa using this
    · refine ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop) ?_)
      exact hc.comp continuous_snd.continuousOn fun x hx => hb hx.2
    · intro t z hz w hw e
      have hcomb : ∀ z ∈ unitSquare, ∀ w ∈ unitSquare, z.im = w.im → z.re < w.re →
          (1 - t : ℝ) * z.re + (t : ℝ) * (K z).re < (1 - t : ℝ) * w.re + (t : ℝ) * (K w).re := by
        intro z hz w hw hi h
        have := convex_Ioi (0 : ℝ) (sub_pos.2 h) (sub_pos.2 (hlt z hz w hw hi h))
          (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
        simp only [smul_eq_mul, mem_Ioi] at this
        linarith
      replace hz := hb hz
      replace hw := hb hw
      obtain ⟨e1, e2⟩ := Complex.ext_iff.1 e
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul,
        him z hz, him w hw] at e1 e2
      have hi : z.im = w.im := by linarith
      rcases lt_trichotomy z.re w.re with h | h | h
      · exact absurd e1 (hcomb z hz w hw hi h).ne
      · exact Complex.ext h hi
      · exact absurd e1 (hcomb w hw z hz hi.symm h).ne'
    · exact (Canon.isPlaneOrientationPreservingAt_id p).congr (.of_forall fun z => by simp)

/-- The evenly spaced points go to the given positions. -/
theorem bottomChange_node {n : ℕ} {b : ℕ → ℝ} {i : ℕ} (hi : i < n) :
    bottomChange n b ((i + 1 : ℝ) / (n + 1)) = b i := by
  have h := Canon.nodeInterp_node (L := fun j : ℕ => (j : ℝ) / (n + 1)) (m := n + 1)
    (Nat.succ_pos n) (fun j _ => div_lt_div_of_pos_right (by push_cast; linarith) (by positivity))
    (fun j => if j = 0 then 0 else if j = n + 1 then 1 else b (j - 1)) (i := i + 1)
    (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [bottomChange, h, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

/-! ### Pictures -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]

attribute [local instance] PivotalCategoryB.toOther

/-- A part of a graph that is drawn in a plate, with the legs at the points of the bottom side, is
pictured. -/
theorem IsDrawn.isPictured {D : GraphData C S} {h : ℂ → S} {F : ℂ → ℂ} {Q : Set ℂ}
    (hF : IsPlateMap F unitSquare Q) {M : List (C × Bool)} {N : SlicedNet C M} {b : ℕ → ℝ}
    (hN : IsDrawn (topData D) (h ∘ F) N b) {L : List (Leg C)} (e : M = L.map Leg.colour)
    (hL : ∀ (i : ℕ) x, L[i]? = some x → F ⟨b i, 0⟩ = x.point) {f : 𝟙_ C ⟶ lineObj M}
    (hv : N.value = f ≫ toEnds M) : IsPictured D h Q L (f ≫ castLine e) := by
  subst e
  obtain ⟨K, hc, him, hre, hb, hp⟩ := hN
  refine ⟨F ∘ K, N, hF.comp (isPlateMap_of_lines hc him hre), fun i x hx => ?_, hp,
    hv.trans (congrArg (· ≫ _) (Category.comp_id f).symm)⟩
  have hi : i < L.length := (List.getElem?_eq_some_iff.1 hx).1
  have hx' : (i + 1 : ℝ) / (L.length + 1) ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
    div_le_one_of_le₀ (by have : (i : ℝ) < L.length := by exact_mod_cast hi
                          linarith) (by positivity)⟩
  rw [← hL i x hx, ← bottomChange_node (b := b) hi]
  exact congrArg F ((hb _ hx').trans (by rw [List.length_map]))

end Links5.StringNet

end
