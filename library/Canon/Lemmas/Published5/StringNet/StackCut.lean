import Canon.Lemmas.FurtherTheorems.AnnularNets.Replace
import Canon.Lemmas.Published5.StringNet.AnnulusCut
import Canon.Lemmas.Published5.StringNet.StackNear
import Canon.Published5.StringNet.StackSpace

/-!
# Stacks of graphs on the annulus, cut along a radius

The isomorphism from string nets on the annulus to cut nets carries stacks to composites.

## Main results

* `Published5.StringNet.cutEquiv_stackSpace`: stacks and composites.
-/

open CategoryTheory MonoidalCategory Autonomous Set Topology TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe w v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W X : CircleValue C} {δ : ℝ} (hV : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1)
  (hW : ∀ x ∈ W.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) (hX : ∀ x ∈ X.points, x.1 + δ ∈ Ioo (0 : ℝ) 1)
  (G₁ : AnnulusGraph V W) (G₂ : AnnulusGraph W X)

/-- Above the middle height the rotated stack is the first graph. -/
theorem stack_upper : (netEquiv δ hV hX (stackGraph G₁ G₂)).AgreeOutside
    (mapData (heightMap squeezeUp) (netEquiv δ hV hW G₁).toGraphData) {x | height x ≤ 1 / 2} := by
  refine agreeOutside_mono ?_ (AgreeOutside.mapData (φ := rotation δ)
    (meetAtLegs G₁ G₂).join_agreeOutside_left)
  rintro _ ⟨x, hx, rfl⟩
  exact (height_of_mem_lowerGraph G₂ hx).1

/-- Below the middle height the rotated stack is the second graph. -/
theorem stack_lower : (netEquiv δ hV hX (stackGraph G₁ G₂)).AgreeOutside
    (mapData (heightMap squeezeDown) (netEquiv δ hW hX G₂).toGraphData) {x | 1 / 2 ≤ height x} := by
  refine agreeOutside_mono ?_ (AgreeOutside.mapData (φ := rotation δ)
    (meetAtLegs G₁ G₂).join_agreeOutside_right)
  rintro _ ⟨x, hx, rfl⟩
  exact (height_of_mem_upperGraph G₁ hx).1

/-- Around the middle height the rotated stack consists of vertical strands. -/
theorem stack_middle {s t : ℝ} (hs : 1 / 4 < s) (hst : s < t) (ht : t < 3 / 4) :
    IsStraight (netEquiv δ hV hX (stackGraph G₁ G₂)).toGraphData (W.shift δ hW).points s t := by
  obtain ⟨R, hR⟩ := exists_vertical (W.shift δ hW).pairwise fun x hx y hy => by
    linarith [((W.shift δ hW).mem x hx).1, ((W.shift δ hW).mem y hy).2]
  obtain ⟨ε₁, h₁, -, s₁⟩ := (netEquiv δ hV hW G₁).exists_isStraight
  obtain ⟨ε₂, h₂, s₂, -⟩ := (netEquiv δ hW hX G₂).exists_isStraight
  have key := agreeOutside_of_joint (J := (netEquiv δ hV hX (stackGraph G₁ G₂)).toColouredGraph)
    (S₁ := mapGraph isSurfaceAut_squeezeUp (mapsTo_univ _ univ)
      (netEquiv δ hV hW G₁).toColouredGraph)
    (S₂ := mapGraph isSurfaceAut_squeezeDown (mapsTo_univ _ univ)
      (netEquiv δ hW hX G₂).toColouredGraph) (R := R) (P := (W.shift δ hW).points)
    (a := 1 / 4) (m := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num)
    (stack_upper hV hW hX G₁ G₂) (stack_lower hV hW hX G₁ G₂)
    (fun s t hs hst ht => isStraight_mapData squeezeUp s₁ ?_ hst ?_)
    (fun s t hs hst ht => isStraight_mapData squeezeDown s₂ ?_ hst ?_)
    (fun s t hs hst ht => isStraight_vertical hR (by linarith) hst (by linarith))
    (stackGraph_vertex_ne G₁ G₂) ?_
  · have hcl : IsClosed {x : Cylinder | height x ∉ Ioo (1 / 4 : ℝ) (3 / 4)} :=
      (isOpen_Ioo.preimage continuous_snd).isClosed_compl
    exact (isStraight_vertical hR (by linarith) hst (by linarith)).of_agreeOutside hst.le
      ⟨key.2, key.1⟩ (support_sdiff_subset hcl key.1)
      fun x hx => not_not_intro ⟨hs.trans_le hx.1, hx.2.trans_lt ht⟩
  · rw [squeezeUp_apply]
    exact max_lt (by linarith) (by linarith)
  · rw [squeezeUp_apply]
    exact lt_max_of_lt_right (by linarith)
  · rw [squeezeDown_apply]
    exact min_lt_of_right_lt (by linarith)
  · rw [squeezeDown_apply]
    exact lt_min (by linarith) (by linarith)
  · intro x hx
    obtain ⟨y, hy, e⟩ : proj ⟨x, 1 / 2⟩ ∈ rotation δ '' (stackGraph G₁ G₂).support := by
      rwa [← support_mapData]
    obtain ⟨p, hp, rfl⟩ := exists_of_mem_stackGraph G₁ G₂ hy (congrArg height e)
    rw [rotation_proj] at e
    obtain ⟨⟨n, hn⟩, -⟩ := proj_eq_iff.1 e
    refine ⟨_, List.mem_map_of_mem hp, -n, ?_⟩
    simp only [Complex.add_re, Complex.ofReal_re] at hn
    push_cast
    linarith

variable [PivotalCategoryB C]

/-- **The upper half of a stack** has the values of the first graph. -/
theorem stack_row_upper (hC : IsUnitCentral C) {a b : ℝ} (hab : a < b) (hb : b < a + 1)
    (hQ : ∃ Q, IsPart (V.shift δ hV).points a b Q) (hQ' : ∃ Q, IsPart (W.shift δ hW).points a b Q)
    {w r t l : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (t ++ l)))}
    (H : IsSquareValue (netEquiv δ hV hW G₁).toGraphData (patch a b 0 1) w r t l c) :
    IsSquareValue (netEquiv δ hV hX (stackGraph G₁ G₂)).toGraphData (patch a b (1 / 2) 1)
      w r t l c := by
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨Q', hQ'⟩ := hQ'
  obtain ⟨ε, hε, h⟩ := (netEquiv δ hV hW G₁).exists_heights hC
  have H₁ := h hab hb hQ hQ' (s := 0) (t := 1) (s' := -1 / 2) (t' := 1) ⟨by norm_num, hε⟩
    ⟨by linarith, by norm_num⟩ ⟨by norm_num, by linarith⟩ ⟨by linarith, by norm_num⟩ H
  have H₂ := isSquareValue_of_mapData isSurfaceAut_squeezeUp _
    (netEquiv δ hV hX (stackGraph G₁ G₂)).toColouredGraph (isClosed_Iic.preimage continuous_snd)
    (stack_upper hV hW hX G₁ G₂) (h' := patch a b (5 / 8) 1) (fun z hz => ?_)
    (disjoint_left.2 ?_) H₁
  · exact (stack_middle hV hW hX G₁ G₂ (s := 1 / 2) (t := 5 / 8) (by norm_num) (by norm_num)
      (by norm_num)).extend_down _ (by norm_num) (by norm_num) hab hb hQ' H₂
  · rw [Function.comp_apply, patch_apply, patch_apply]
    refine Prod.ext rfl ?_
    change max (-1 / 2 + (1 - -1 / 2) * z.im) ((-1 / 2 + (1 - -1 / 2) * z.im + 3) / 4) =
      5 / 8 + (1 - 5 / 8) * z.im
    rw [max_eq_right (by linarith [hz.2.2])]
    ring
  · rintro _ ⟨z, hz, rfl⟩ h
    have h' := (rectMap_mem hab.le (by norm_num : (5 / 8 : ℝ) ≤ 1) hz).2.1
    exact absurd (h'.trans h) (by norm_num)

/-- **The lower half of a stack** has the values of the second graph. -/
theorem stack_row_lower (hC : IsUnitCentral C) {a b : ℝ} (hab : a < b) (hb : b < a + 1)
    (hQ : ∃ Q, IsPart (W.shift δ hW).points a b Q) (hQ' : ∃ Q, IsPart (X.shift δ hX).points a b Q)
    {w r t l : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (t ++ l)))}
    (H : IsSquareValue (netEquiv δ hW hX G₂).toGraphData (patch a b 0 1) w r t l c) :
    IsSquareValue (netEquiv δ hV hX (stackGraph G₁ G₂)).toGraphData (patch a b 0 (1 / 2))
      w r t l c := by
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨Q', hQ'⟩ := hQ'
  obtain ⟨ε, hε, h⟩ := (netEquiv δ hW hX G₂).exists_heights hC
  have H₁ := h hab hb hQ hQ' (s := 0) (t := 1) (s' := 0) (t' := 3 / 2) ⟨by norm_num, hε⟩
    ⟨by linarith, by norm_num⟩ ⟨by norm_num, by linarith⟩ ⟨by linarith, by norm_num⟩ H
  have H₂ := isSquareValue_of_mapData isSurfaceAut_squeezeDown _
    (netEquiv δ hV hX (stackGraph G₁ G₂)).toColouredGraph (isClosed_Ici.preimage continuous_snd)
    (stack_lower hV hW hX G₁ G₂) (h' := patch a b 0 (3 / 8)) (fun z hz => ?_)
    (disjoint_left.2 ?_) H₁
  · exact (stack_middle hV hW hX G₁ G₂ (s := 3 / 8) (t := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)).extend_up _ (by norm_num) (by norm_num) hab hb hQ H₂
  · rw [Function.comp_apply, patch_apply, patch_apply]
    refine Prod.ext rfl ?_
    change min (0 + (3 / 2 - 0) * z.im) ((0 + (3 / 2 - 0) * z.im) / 4) = 0 + (3 / 8 - 0) * z.im
    rw [min_eq_right (by linarith [hz.2.1])]
    ring
  · rintro _ ⟨z, hz, rfl⟩ h
    have h' := (rectMap_mem hab.le (by norm_num : (0 : ℝ) ≤ 3 / 8) hz).2.2
    exact absurd (h.trans h') (by norm_num)

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (hC : IsUnitCentral C)

/-- **Stacks go to composites**: cutting string nets on the annulus along a radius is compatible
with the compositions. -/
theorem cutEquiv_stackSpace (x : AnnulusSpace k V W) (y : AnnulusSpace k W X) :
    cutEquiv k hC hV hX (stackSpace k x y) =
      Tube.comp k _ _ _ (cutEquiv k hC hV hW x) (cutEquiv k hC hW hX y) := by
  have key : ∀ (G₁ : AnnulusGraph V W) (G₂ : AnnulusGraph W X),
      cutEquiv k hC hV hX (SpaceWithLegs.mk k (stackGraph G₁ G₂)) =
        Tube.comp k _ _ _ (cutEquiv k hC hV hW (SpaceWithLegs.mk k G₁))
          (cutEquiv k hC hW hX (SpaceWithLegs.mk k G₂)) := fun G₁ G₂ => by
      rw [cutEquiv_mk' k hC hV hX, cutEquiv_mk' k hC hV hW, cutEquiv_mk' k hC hW hX,
        ← homCast_comp k _ (lineObj_shift W hW) _]
      exact congrArg _ (toTube_eq_of_rows k hC (stack_row_upper hV hW hX G₁ G₂ hC)
        (stack_row_lower hV hW hX G₁ G₂ hC))
  obtain ⟨n, a, G, rfl⟩ := x.exists_sum
  obtain ⟨m, b, H, rfl⟩ := y.exists_sum
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, stackSpace_mk, key]

end Published5.StringNet
