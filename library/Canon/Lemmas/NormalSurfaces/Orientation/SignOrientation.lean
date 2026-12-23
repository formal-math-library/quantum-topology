/-
Coherent signs of the tetrahedra give an orientation of the glued space.
-/
import Canon.Lemmas.NormalSurfaces.Orientation.ClassAt

/-!
# An orientation from signs

Near a point a class along a chart ball has one sign against the sign of each tetrahedron corner
there.  Two corners glued across a face agree, as the chart of that face shows, so all corners at
the point agree, and the class, or its negative, continues the classes of the open tetrahedra.

## Main results

* `NormalSurfaces.nonempty_orientation_of_isSigning`: signs give an orientation.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Equiv Module Filter Topology AlgebraicTopology

noncomputable section

namespace NormalSurfaces

variable {τ : Type} (g : TetrahedralGluing τ)

section Closed

variable (ε : τ → ZMod 2) {V : Set g.space} (z : homologyAlong ℤ V 3)

/-- The class `z` has the sign `ε t + d` on the tetrahedron `t` near the point read as `u₀`. -/
def SignAt (t : τ) (u₀ : Coords) (d : ZMod 2) : Prop :=
  ∃ r : ℝ, 0 < r ∧ MapsTo (cornerChart g t 1) (ball u₀ r ∩ cornerSimplex) V ∧
    ∀ v ∈ openCornerSimplex, v ∈ ball u₀ r → ∀ h : cornerChart g t 1 v ∈ V,
      HasSimplexClass ((continuousOn_cornerChart g t 1).mono openCornerSimplex_subset)
        (cornerChart g t 1 v) (signOrientation (ε t + d)) (classAt z h)

variable {g ε z} (hM : TopManifold.IsClosedManifold 3 g.space)
  (hgen : ∀ y (hy : y ∈ V), Submodule.span ℤ {classAt z hy} = ⊤)
include hM hgen

/-- The sign at a point is unique. -/
theorem SignAt.unique {t : τ} {u₀ : Coords} (hu₀ : u₀ ∈ cornerSimplex) {d d' : ZMod 2}
    (h : SignAt g ε z t u₀ d) (h' : SignAt g ε z t u₀ d') : d = d' := by
  have := hM.t2Space
  obtain ⟨r, hr, hmaps, hc⟩ := h
  obtain ⟨r', hr', -, hc'⟩ := h'
  obtain ⟨l, hl, hl1, hl2⟩ :=
    exists_lineMap_mem_ball u₀ (fun _ => 1 / 4) (lt_min hr hr')
  have hv := lineMap_mem_openCornerSimplex hu₀ centre_mem_openCornerSimplex hl hl1
  have hvV := hmaps ⟨ball_subset_ball (min_le_left _ _) hl2, openCornerSimplex_subset hv⟩
  have h1 := hc _ hv (ball_subset_ball (min_le_left _ _) hl2) hvV
  have h2 := hc' _ hv (ball_subset_ball (min_le_right _ _) hl2) hvV
  by_contra hne
  rw [(by decide : ∀ a b : ZMod 2, a ≠ b → b = a + 1) _ _ hne, ← add_assoc,
    signOrientation_add_one] at h2
  have h3 := h1.neg (by simp) (by norm_num) isOpen_openCornerSimplex (injOn_cornerChart g t 1)
  exact ne_neg_of_span_eq_top hM.exists_chart (hgen _ hvV)
    (h2.unique h3 isOpen_openCornerSimplex (injOn_cornerChart g t 1))

/-- A class has some sign at each corner over its points. -/
theorem exists_signAt (hV : IsOpen V) {t : τ} {u₀ : Coords} (hu₀ : u₀ ∈ cornerSimplex)
    (hx : cornerChart g t 1 u₀ ∈ V) : ∃ d, SignAt g ε z t u₀ d := by
  have := hM.t2Space
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    ((continuousOn_cornerChart g t 1 u₀ hu₀).preimage_mem_nhdsWithin (hV.mem_nhds hx))
  obtain ⟨s, hs⟩ := exists_sign_classAt hM.exists_chart
    (hf := ((continuousOn_cornerChart g t 1).mono
      (inter_subset_right.trans openCornerSimplex_subset :
        ball u₀ r ∩ openCornerSimplex ⊆ cornerSimplex)))
    (isOpen_ball.inter isOpen_openCornerSimplex)
    ((convex_ball u₀ r).inter convex_openCornerSimplex).isPreconnected
    ((injOn_cornerChart g t 1).mono inter_subset_right)
    (isOpen_image_of_chart hM ((continuousOn_cornerChart g t 1).mono
      (inter_subset_right.trans openCornerSimplex_subset))
      ((injOn_cornerChart g t 1).mono inter_subset_right))
    hV (fun v hv => hsub ⟨hv.1, openCornerSimplex_subset hv.2⟩) z hgen
  refine ⟨ε t + s, r, hr, hsub, fun v hv hvr h => ?_⟩
  rw [show ε t + (ε t + s) = s from (by decide : ∀ a b : ZMod 2, a + (a + b) = b) _ _]
  have h2 := hasSimplexClass_comp
    (hg := (continuousOn_cornerChart g t 1).mono openCornerSimplex_subset)
    (LinearEquiv.refl ℝ Coords) 0 (fun w hw => by simpa using hw.2) (fun w _ => by simp)
    (hs v ⟨hvr, hv⟩)
  rwa [Orientation.map_refl] at h2

/-- Reading a class at a point of a chart in another order. -/
theorem sign_add_eq {t : τ} {u₀ : Coords} {d s : ZMod 2} {r : ℝ}
    (hr : ∀ v ∈ openCornerSimplex, v ∈ ball u₀ r → ∀ hv : cornerChart g t 1 v ∈ V,
      HasSimplexClass ((continuousOn_cornerChart g t 1).mono openCornerSimplex_subset)
        (cornerChart g t 1 v) (signOrientation (ε t + d)) (classAt z hv))
    {E : Set Coords} {f : Coords → g.space} {hf : ContinuousOn f E} {π : Perm (Fin 4)}
    (hE : E ⊆ openCornerSimplex) (hfe : ∀ u ∈ E, f u = cornerChart g t π u) {u : Coords}
    (hu : u ∈ E) (hur : cornerRead 1 (cornerCoords π u) ∈ ball u₀ r) (hV : f u ∈ V)
    (hs : HasSimplexClass hf (f u) (signOrientation s) (classAt z hV)) :
    ε t + d = s + signBit π := by
  have := hM.t2Space
  have h' := hasSimplexClass_change g (π' := 1) hE hfe hs
  rw [mul_one, signBit_inv] at h'
  have hv : cornerRead 1 (cornerCoords π u) ∈ openCornerSimplex :=
    ⟨fun j => cornerCoords_pos (hE hu) _, by
      have h1 := sum_cornerCoords π u
      rw [Fin.sum_univ_succ] at h1
      have := cornerCoords_pos (π := π) (hE hu) 0
      show ∑ j : Fin 3, cornerRead 1 (cornerCoords π u) j < 1
      simp only [cornerRead, Perm.coe_one, id_eq]
      linarith⟩
  have hfu : cornerChart g t 1 (cornerRead 1 (cornerCoords π u)) = f u := by
    rw [hfe u hu, cornerChart_eq_one g t π (openCornerSimplex_subset (hE hu))]
  have key : ∀ (x : g.space) (hx : x ∈ V), x = f u →
      HasSimplexClass ((continuousOn_cornerChart g t 1).mono openCornerSimplex_subset) x
        (signOrientation (ε t + d)) (classAt z hx) →
      HasSimplexClass ((continuousOn_cornerChart g t 1).mono openCornerSimplex_subset) (f u)
        (signOrientation (ε t + d)) (classAt z hV) := by
    rintro _ hx rfl hh
    exact hh
  have h2 := key _ (hfu.symm ▸ hV) hfu (hr _ hv hur (hfu.symm ▸ hV))
  by_contra hne
  rw [(by decide : ∀ a b : ZMod 2, a ≠ b → a = b + 1) _ _ hne, signOrientation_add_one] at h2
  exact ne_neg_of_span_eq_top hM.exists_chart (hgen _ hV) (h2.unique
    (h'.neg (by simp) (by norm_num) isOpen_openCornerSimplex (injOn_cornerChart g t 1))
    isOpen_openCornerSimplex (injOn_cornerChart g t 1))

/-- The sign on the near half of a chart of a face. -/
private theorem sign_eq_near {t : τ} {π : Perm (Fin 4)} {c u₁ : Coords} {r : ℝ} {d s : ZMod 2}
    (hc : ∀ v ∈ openCornerSimplex, v ∈ ball c r → ∀ hv : cornerChart g t 1 v ∈ V,
      HasSimplexClass ((continuousOn_cornerChart g t 1).mono openCornerSimplex_subset)
        (cornerChart g t 1 v) (signOrientation (ε t + d)) (classAt z hv))
    {W : Set Coords} (hW : IsOpen W) (hGV : MapsTo (faceChart g t π) (bipyramid ∩ W) V)
    (hs : ∀ u (hu : u ∈ bipyramid ∩ W),
      HasSimplexClass ((continuousOn_faceChart g t π).mono
          (inter_subset_left : bipyramid ∩ W ⊆ bipyramid))
        (faceChart g t π u) (signOrientation s) (classAt z (hGV hu)))
    (hu₁ : u₁ ∈ bipyramid ∩ W) (hu1' : ∑ j, u₁ j < 1)
    (hur : cornerRead 1 (cornerCoords π u₁) ∈ ball c r) : ε t + d = s + signBit π := by
  have := hM.t2Space
  have hF : finrank ℝ Coords = 3 := by simp
  let G : Set Coords := bipyramid ∩ W
  let N : Set Coords := G ∩ {w | ∑ j, w j < 1}
  have hNsub : N ⊆ openCornerSimplex := fun w hw => ⟨pos_of_mem_bipyramid hw.1.1, hw.2⟩
  obtain ⟨κ, hκ, hcl⟩ := exists_hasSimplexClass
    (hg := (continuousOn_faceChart g t π).mono (fun w (hw : w ∈ N) => hw.1.1)) hF (by norm_num)
    ((isOpen_bipyramid.inter hW).inter (isOpen_lt (by fun_prop) continuous_const))
    ((injOn_faceChart g t π).mono fun w hw => hw.1.1)
    (fun U hU => isOpen_image_of_chart hM (continuousOn_faceChart g t π)
      (injOn_faceChart g t π) U fun w hw => (hU hw).1.1)
    (⟨hu₁, hu1'⟩ : u₁ ∈ N) (signOrientation s)
  have h2 := hasSimplexClass_comp
    (hg := (continuousOn_faceChart g t π).mono (inter_subset_left : G ⊆ bipyramid))
    (LinearEquiv.refl ℝ Coords) 0 (fun w hw => by
      simp only [LinearEquiv.refl_apply, add_zero]
      exact hw.1) (fun w _ => by simp) hcl
  rw [Orientation.map_refl] at h2
  rw [h2.unique (hs u₁ hu₁) (isOpen_bipyramid.inter hW)
    ((injOn_faceChart g t π).mono inter_subset_left)] at hcl
  exact sign_add_eq hM hgen hc hNsub (fun w hw => by rw [faceChart, if_pos (le_of_lt hw.2)])
    ⟨hu₁, hu1'⟩ hur (hGV hu₁) hcl

/-- The sign on the far half of a chart of a face. -/
private theorem sign_eq_far {t : τ} {π : Perm (Fin 4)} {c v₁ : Coords} {r : ℝ} {d' s : ZMod 2}
    {t' : τ} {σ : Perm (Fin 4)}
    (hc' : ∀ v ∈ openCornerSimplex, v ∈ ball c r → ∀ hv : cornerChart g t' 1 v ∈ V,
      HasSimplexClass ((continuousOn_cornerChart g t' 1).mono openCornerSimplex_subset)
        (cornerChart g t' 1 v) (signOrientation (ε t' + d')) (classAt z hv))
    {W : Set Coords} (hW : IsOpen W) (hGV : MapsTo (faceChart g t π) (bipyramid ∩ W) V)
    (hfar : ∀ v ∈ bipyramid ∩ W, ¬∑ j, v j ≤ 1 →
      faceChart g t π v = cornerChart g t' (σ * π) (faceFlip v))
    (hs : ∀ u (hu : u ∈ bipyramid ∩ W),
      HasSimplexClass ((continuousOn_faceChart g t π).mono
          (inter_subset_left : bipyramid ∩ W ⊆ bipyramid))
        (faceChart g t π u) (signOrientation s) (classAt z (hGV hu)))
    (hv₁ : v₁ ∈ bipyramid ∩ W) (hv1' : 1 < ∑ j, v₁ j)
    (hur : cornerRead 1 (cornerCoords (σ * π) (faceFlip v₁)) ∈ ball c r) :
    ε t' + d' = s + 1 + signBit (σ * π) := by
  have := hM.t2Space
  have hF : finrank ℝ Coords = 3 := by simp
  let G : Set Coords := bipyramid ∩ W
  let E : Set Coords := openCornerSimplex ∩ faceFlip ⁻¹' (G ∩ {w | 1 < ∑ j, w j})
  have hvE : faceFlip v₁ ∈ E := by
    refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
    · have := (hv₁.1 j).2
      simp only [faceFlip]
      linarith
    · show ∑ j, faceFlip v₁ j < 1
      rw [sum_faceFlip]; linarith
    · simp only [mem_preimage, faceFlip_faceFlip]
      exact ⟨hv₁, hv1'⟩
  have hfE : ∀ w ∈ E,
      faceChart g t π (faceFlip w) = cornerChart g t' (σ * π) w := fun w hw => by
    rw [hfar _ hw.2.1 (not_le.2 hw.2.2), faceFlip_faceFlip]
  have hcE : ContinuousOn (fun w => faceChart g t π (faceFlip w)) E :=
    (continuousOn_faceChart g t π).comp continuous_faceFlip.continuousOn fun w hw => hw.2.1.1
  have hiE : InjOn (fun w => faceChart g t π (faceFlip w)) E := fun a ha b hb e => by
    have := injOn_faceChart g t π ha.2.1.1 hb.2.1.1 e
    rw [← faceFlip_faceFlip a, ← faceFlip_faceFlip b, this]
  obtain ⟨κ, hκ, hcl⟩ := exists_hasSimplexClass (hg := hcE) hF (by norm_num)
    (isOpen_openCornerSimplex.inter (continuous_faceFlip.isOpen_preimage _
      ((isOpen_bipyramid.inter hW).inter (isOpen_lt continuous_const (by fun_prop)))))
    hiE (isOpen_image_of_chart hM hcE hiE) hvE (signOrientation (s + 1))
  have hflip : ∀ w, faceFlipEquiv w + faceFlip 0 = faceFlip w := fun w => by
    rw [faceFlip_eq w]; simp [faceFlipEquiv]
  have h2 := hasSimplexClass_comp
    (hg := (continuousOn_faceChart g t π).mono (inter_subset_left : G ⊆ bipyramid))
    faceFlipEquiv (faceFlip 0) (fun w hw => by rw [hflip]; exact hw.2.1)
    (fun w hw => by simp only [hflip]) hcl
  rw [map_signOrientation _ 1 _ (by
      rw [show (faceFlipEquiv : Coords →ₗ[ℝ] Coords) = faceFlipLinear by
        ext1; simp [faceFlipEquiv], det_faceFlipLinear, if_neg one_ne_zero]),
    show s + 1 + 1 = s by rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]] at h2
  have hG : faceFlip (faceFlip v₁) ∈ G := by rw [faceFlip_faceFlip]; exact hv₁
  rw [h2.unique (hs _ hG) (isOpen_bipyramid.inter hW)
    ((injOn_faceChart g t π).mono inter_subset_left)] at hcl
  exact sign_add_eq hM hgen hc' inter_subset_left hfE hvE hur (hGV hG) hcl

/-- **Two corners glued across a face have the same sign.** -/
theorem SignAt.eq_of_glued (hε : IsSigning g ε) (hV : IsOpen V) {t : τ} {a : Fin 4}
    {y y' : stdSimplex ℝ (Fin 4)} (ha : (y : Fin 4 → ℝ) a = 0)
    (hy' : ∀ c, (y' : Fin 4 → ℝ) (g.vertexMap (t, a) c) = (y : Fin 4 → ℝ) c) {d d' : ZMod 2}
    (h : SignAt g ε z t (cornerRead 1 (y : Fin 4 → ℝ)) d)
    (h' : SignAt g ε z (g.partner (t, a)).1 (cornerRead 1 (y' : Fin 4 → ℝ)) d') : d = d' := by
  have := hM.t2Space
  obtain ⟨r, hr, hmaps, hc⟩ := h
  obtain ⟨r', hr', hmaps', hc'⟩ := h'
  set π : Perm (Fin 4) := swap 0 a with hπdef
  have hπ : π 0 = a := swap_apply_left 0 a
  set t' := (g.partner (t, π 0)).1 with ht'
  set σ := g.vertexMap (t, π 0) with hσ
  set w₀ : Coords := cornerRead π (y : Fin 4 → ℝ)
  have hw0 : ∀ j, 0 ≤ w₀ j := fun j => y.2.1 _
  have hw1 : ∑ j, w₀ j = 1 := by
    have h1 : ∑ i, (y : Fin 4 → ℝ) i = 1 := y.2.2
    rw [← Equiv.sum_comp π, Fin.sum_univ_succ, hπ, ha, zero_add] at h1
    exact h1
  let φ : Coords → Coords := fun v => cornerRead 1 (cornerCoords π v)
  let ψ : Coords → Coords := fun v => cornerRead 1 (cornerCoords (σ * π) (faceFlip v))
  have hcr : ∀ ρ : Perm (Fin 4), Continuous fun v => cornerRead 1 (cornerCoords ρ v) := fun ρ =>
    (show Continuous (cornerRead (1 : Perm (Fin 4))) from
      continuous_pi fun j => continuous_apply _).comp (continuous_cornerCoords ρ)
  have hψc : Continuous ψ := (hcr (σ * π)).comp continuous_faceFlip
  have hφ0 : φ w₀ = cornerRead 1 (y : Fin 4 → ℝ) :=
    congrArg (cornerRead 1) (cornerCoords_cornerRead π y.2.2)
  have hψ0 : ψ w₀ = cornerRead 1 (y' : Fin 4 → ℝ) := by
    refine congrArg (cornerRead 1) ?_
    rw [faceFlip_of_sum_eq hw1,
      ← cornerCoords_cornerRead (σ * π) (show ∑ i, (y' : Fin 4 → ℝ) i = 1 from y'.2.2)]
    congr 1
    funext j
    simp only [cornerRead, Perm.mul_apply, hσ, hπ, w₀, hy']
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    ((hcr π).continuousAt.preimage_mem_nhds (t := ball (cornerRead 1 (y : Fin 4 → ℝ)) r)
      (x := w₀) (hφ0 ▸ ball_mem_nhds _ hr))
    (hψc.continuousAt.preimage_mem_nhds (t := ball (cornerRead 1 (y' : Fin 4 → ℝ)) r')
      (x := w₀) (hψ0 ▸ ball_mem_nhds _ hr')))
  let G : Set Coords := bipyramid ∩ ball w₀ δ
  have hfar : ∀ v ∈ G, ¬∑ j, v j ≤ 1 →
      faceChart g t π v = cornerChart g t' (σ * π) (faceFlip v) := fun v _ hs => by
    rw [faceChart, if_neg hs]
  have hGV : MapsTo (faceChart g t π) G V := by
    intro v hv
    by_cases hs : ∑ j, v j ≤ 1
    · have hm := mem_cornerSimplex_of_le hv.1 hs
      rw [faceChart, if_pos hs, cornerChart_eq_one g t π hm]
      exact hmaps ⟨(hsub hv.2).1, cornerRead_mem_cornerSimplex π 1 hm⟩
    · have hm := faceFlip_mem_cornerSimplex hv.1 (not_le.1 hs).le
      rw [hfar v hv hs, cornerChart_eq_one g t' _ hm]
      have := hmaps' (x := ψ v) ⟨(hsub hv.2).2, cornerRead_mem_cornerSimplex _ 1 hm⟩
      rwa [← hπ] at this
  obtain ⟨s, hs⟩ := exists_sign_classAt hM.exists_chart
    (hf := (continuousOn_faceChart g t π).mono inter_subset_left)
    (isOpen_bipyramid.inter isOpen_ball)
    (convex_bipyramid.inter (convex_ball w₀ δ)).isPreconnected
    ((injOn_faceChart g t π).mono inter_subset_left)
    (isOpen_image_of_chart hM ((continuousOn_faceChart g t π).mono inter_subset_left)
      ((injOn_faceChart g t π).mono inter_subset_left)) hV hGV z hgen
  obtain ⟨⟨u, hu, hu1⟩, v, hv, hv1⟩ := exists_mem_bipyramid_near_far
  obtain ⟨l, hl, hl1, hl2⟩ := exists_lineMap_mem_ball w₀ u hδ
  obtain ⟨m, hm, hm1, hm2⟩ := exists_lineMap_mem_ball w₀ v hδ
  obtain ⟨hub, hus⟩ := lineMap_mem_bipyramid hw0 hw1 hu hl hl1
  obtain ⟨hvb, hvs⟩ := lineMap_mem_bipyramid hw0 hw1 hv hm hm1
  set u₁ := AffineMap.lineMap w₀ u l
  set v₁ := AffineMap.lineMap w₀ v m
  have hu1' : ∑ j, u₁ j < 1 := by nlinarith
  have hv1' : 1 < ∑ j, v₁ j := by nlinarith
  have hN : ε t + d = s + signBit π :=
    sign_eq_near hM hgen hc isOpen_ball hGV hs ⟨hub, hl2⟩ hu1' (hsub hl2).1
  have hF' : ε t' + d' = s + 1 + signBit (σ * π) := by
    rw [← hπ] at hc'
    exact sign_eq_far hM hgen hc' isOpen_ball hGV hfar hs ⟨hvb, hm2⟩ hv1' (hsub hm2).2
  have hsig := hε (t, π 0)
  rw [← ht', ← hσ] at hsig
  rw [signBit_mul, hsig] at hF'
  have key : ∀ e d d' b c : ZMod 2, ∀ s, e + d = s + c → (e + (b + 1)) + d' = s + 1 + (b + c) →
      d = d' := by decide
  refine key _ d d' (signBit σ) (signBit π) s hN ?_
  rw [← hF']
  simp only [signBit]
  split_ifs <;> rfl

end Closed

variable {g}

/-- About every point of a closed manifold a class along a neighbourhood generates at each of its
points. -/
theorem exists_generating_class {X : Type} [TopologicalSpace X]
    (hX : TopManifold.IsClosedManifold 3 X) (x : X) :
    ∃ (B : Set X) (z : homologyAlong ℤ B 3), IsOpen B ∧ x ∈ B ∧
      ∀ y (hy : y ∈ B), Submodule.span ℤ {classAt z hy} = ⊤ := by
  have := hX.t2Space
  obtain ⟨e₀, he₀⟩ := hX.exists_chart x
  obtain ⟨e, hxe, het⟩ := exists_chart_target_eq_univ e₀ he₀
  set B := e.symm '' ball (e x) 1
  have hB : IsOpen B :=
    e.isOpen_image_symm_of_subset_target isOpen_ball (het ▸ subset_univ _)
  have hxB : x ∈ B := ⟨e x, mem_ball_self one_pos, e.left_inv hxe⟩
  have hiso : ∀ y (hy : y ∈ B),
      CategoryTheory.IsIso (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 3) :=
    fun y hy => homologyAlong.isIso_restrict_singleton_of_mem_symm_image ℤ e
      (isCompact_closedBall (e x) 1) (het ▸ subset_univ _) (convex_ball (e x) 1)
      ball_subset_closedBall hy 3
  obtain ⟨μ₀, hμ₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e hxe
    finrank_euclideanSpace_fin
  have hbij : ∀ y (hy : y ∈ B), Function.Bijective
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 3).hom := fun y hy =>
    have := hiso y hy
    CategoryTheory.ConcreteCategory.bijective_of_isIso _
  obtain ⟨z₀, hz₀⟩ := (hbij x hxB).2 μ₀
  have hz₀top : Submodule.span ℤ {z₀} = ⊤ := by
    refine eq_top_iff.2 fun α _ => ?_
    obtain ⟨c, hc⟩ := hμ₀.2 ((homologyAlong.restrict ℤ (singleton_subset_iff.2 hxB) 3).hom α)
    refine Submodule.mem_span_singleton.2 ⟨c, (hbij x hxB).1 ?_⟩
    refine ((homologyAlong.restrict ℤ (singleton_subset_iff.2 hxB) 3).hom.map_smul c z₀).trans ?_
    rw [hz₀]
    exact hc
  have hgen : ∀ y (hy : y ∈ B), Submodule.span ℤ {classAt z₀ hy} = ⊤ := fun y hy => by
    refine eq_top_iff.2 fun α _ => ?_
    obtain ⟨β, rfl⟩ := (hbij y hy).2 α
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hz₀top.symm ▸ Submodule.mem_top :
      β ∈ Submodule.span ℤ {z₀})
    exact Submodule.mem_span_singleton.2 ⟨c,
      ((homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 3).hom.map_smul c z₀).symm⟩
  exact ⟨B, z₀, hB, hxB, hgen⟩

/-- **All corners at a point have one sign.** -/
theorem exists_forall_signAt (hM : TopManifold.IsClosedManifold 3 g.space) {ε : τ → ZMod 2}
    (hε : IsSigning g ε) {x : g.space} {B : Set g.space} {z₀ : homologyAlong ℤ B 3}
    (hB : IsOpen B) (hxB : x ∈ B) (hgen : ∀ y (hy : y ∈ B), Submodule.span ℤ {classAt z₀ hy} = ⊤) :
    ∃ d, ∀ t u, u ∈ cornerSimplex → cornerChart g t 1 u = x → SignAt g ε z₀ t u d := by
  have := hM.t2Space
  have hsame : ∀ p q : Σ _ : τ, stdSimplex ℝ (Fin 4), Relation.EqvGen g.Glued p q →
      Quot.mk g.Glued p = x → ∀ d d',
        SignAt g ε z₀ p.1 (cornerRead 1 (p.2 : Fin 4 → ℝ)) d →
        SignAt g ε z₀ q.1 (cornerRead 1 (q.2 : Fin 4 → ℝ)) d' → d = d' := by
    intro p q hpq
    induction hpq with
    | rel p q h =>
      intro hp d d' hd hd'
      obtain ⟨t, y⟩ := p
      obtain ⟨t', y'⟩ := q
      obtain ⟨a, ha, ht, hy⟩ := h
      obtain rfl : (g.partner (t, a)).1 = t' := ht
      exact hd.eq_of_glued hM hgen hε hB ha hy hd'
    | refl p => exact fun hp d d' hd hd' => hd.unique hM hgen (cornerRead_one_mem p.2) hd'
    | symm p q h ih =>
      exact fun hq d d' hd hd' => (ih ((Quot.eqvGen_sound h).trans hq) d' d hd' hd).symm
    | trans p q r h _ ih ih' =>
      intro hp d d' hd hd'
      have hq : Quot.mk g.Glued q = x := (Quot.eqvGen_sound h).symm.trans hp
      obtain ⟨d₁, hd₁⟩ := exists_signAt (ε := ε) hM hgen hB (cornerRead_one_mem q.2)
        ((cornerChart_cornerRead_one g q).symm ▸ hq.symm ▸ hxB)
      exact (ih hp d d₁ hd hd₁).trans (ih' hq d₁ d' hd₁ hd')
  obtain ⟨t₀, u₀, hu₀, hux₀⟩ : ∃ t, ∃ u ∈ cornerSimplex, cornerChart g t 1 u = x := by
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    exact ⟨p.1, _, cornerRead_one_mem p.2, cornerChart_cornerRead_one g p⟩
  obtain ⟨d₀, hd₀⟩ := exists_signAt (ε := ε) hM hgen hB hu₀ (hux₀.symm ▸ hxB)
  refine ⟨d₀, fun t u hu hux => ?_⟩
  obtain ⟨d, hd⟩ := exists_signAt (ε := ε) hM hgen hB hu (hux.symm ▸ hxB)
  have hread : ∀ v : Coords, cornerRead 1 (cornerCoords 1 v) = v := cornerRead_cornerCoords 1
  rw [cornerChart_eq g t₀ 1 hu₀] at hux₀
  rw [cornerChart_eq g t 1 hu] at hux
  have := hsame ⟨t₀, cornerPointOf 1 hu₀⟩ ⟨t, cornerPointOf 1 hu⟩
    (Quot.eqvGen_exact (hux₀.trans hux.symm)) hux₀ d₀ d
    (show SignAt g ε z₀ t₀ (cornerRead 1 (cornerCoords 1 u₀)) d₀ by rwa [hread])
    (show SignAt g ε z₀ t (cornerRead 1 (cornerCoords 1 u)) d by rwa [hread])
  rwa [this]

/-- **Coherent signs give an orientation.** -/
theorem nonempty_orientation_of_isSigning [Finite τ]
    (hM : TopManifold.IsClosedManifold 3 g.space) {ε : τ → ZMod 2}
    (hε : IsSigning g ε) : Nonempty (TopManifold.Orientation 3 g.space) := by
  classical
  have := hM.t2Space
  let Good : ∀ x : g.space, homologyAlong ℤ ({x} : Set g.space) 3 → Prop := fun x κ =>
    ∃ (U : Set g.space) (z : homologyAlong ℤ U 3), IsOpen U ∧
      (∀ y (hy : y ∈ U), Submodule.span ℤ {classAt z hy} = ⊤) ∧
      (∃ hx : x ∈ U, classAt z hx = κ) ∧
      ∀ (t : τ) (v : Coords), v ∈ openCornerSimplex → ∀ h : cornerChart g t 1 v ∈ U,
        HasSimplexClass ((continuousOn_cornerChart g t 1).mono openCornerSimplex_subset)
          (cornerChart g t 1 v) (signOrientation (ε t)) (classAt z h)
  have hrep : ∀ x : g.space, ∃ t, ∃ u ∈ cornerSimplex, cornerChart g t 1 u = x := by
    intro x
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    exact ⟨p.1, _, cornerRead_one_mem p.2, cornerChart_cornerRead_one g p⟩
  have huniq : ∀ x κ κ', Good x κ → Good x κ' → κ = κ' := by
    intro x κ κ'
    obtain ⟨t, u, hu, rfl⟩ := hrep x
    rintro ⟨U, z, hU, -, ⟨hxU, rfl⟩, hz⟩ ⟨U', z', hU', -, ⟨hxU', rfl⟩, hz'⟩
    obtain ⟨e, he⟩ := hM.exists_chart (cornerChart g t 1 u)
    have hev := (homologyAlong.eventually_restrict_eq_iff ℤ e he (hU.mem_nhds hxU)
      (hU'.mem_nhds hxU') z z').and ((hU.eventually_mem hxU).and (hU'.eventually_mem hxU'))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      ((continuousOn_cornerChart g t 1 u hu).preimage_mem_nhdsWithin hev)
    obtain ⟨l, hl, hl1, hl2⟩ := exists_lineMap_mem_ball u (fun _ => 1 / 4) hδ
    have hv := lineMap_mem_openCornerSimplex hu centre_mem_openCornerSimplex hl hl1
    obtain ⟨h, h1, h2⟩ := hsub ⟨hl2, openCornerSimplex_subset hv⟩
    exact (h h1 h2).1 ((hz t _ hv h1).unique (hz' t _ hv h2) isOpen_openCornerSimplex
      (injOn_cornerChart g t 1))
  have hexists : ∀ x, ∃ κ, Good x κ := by
    intro x
    obtain ⟨B, z₀, hB, hxB, hgen⟩ := exists_generating_class hM x
    obtain ⟨d₀, hall⟩ := exists_forall_signAt hM hε hB hxB hgen
    -- the neighbourhood where only these corners are seen
    choose r hr hmaps hc using fun (p : {p : τ × Coords // p.2 ∈ cornerSimplex ∧
      cornerChart g p.1 1 p.2 = x}) => hall p.1.1 p.1.2 p.2.1 p.2.2
    let O : τ → Set Coords := fun t => ⋃ p, ⋃ (_ : p.1.1 = t), ball p.1.2 (r p)
    let K : Set g.space := ⋃ t, cornerChart g t 1 '' (cornerSimplex \ O t)
    have hKc : IsClosed K := isClosed_iUnion_of_finite fun t => by
      refine (IsCompact.image_of_continuousOn ?_
        ((continuousOn_cornerChart g t 1).mono sdiff_subset)).isClosed
      refine IsCompact.diff ?_ (isOpen_iUnion fun p => isOpen_iUnion fun _ => isOpen_ball)
      have hc : IsCompact (cornerRead (1 : Perm (Fin 4)) '' stdSimplex ℝ (Fin 4)) :=
        (isCompact_stdSimplex ℝ (Fin 4)).image (continuous_pi fun j => continuous_apply _)
      refine hc.of_isClosed_subset ?_ fun v hv => ⟨_, (cornerPointOf 1 hv).2,
        cornerRead_cornerCoords 1 v⟩
      simp only [cornerSimplex, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (by fun_prop) continuous_const)
    have hxK : x ∉ K := fun h => by
      obtain ⟨t, u, ⟨hu, hO⟩, hux⟩ := mem_iUnion.1 h
      exact hO (mem_iUnion₂.2 ⟨⟨(t, u), hu, hux⟩, rfl, mem_ball_self (hr _)⟩)
    set U := B \ K
    have hU : IsOpen U := hB.sdiff hKc
    let sgn : ℤ := if d₀ = 0 then 1 else -1
    let z : homologyAlong ℤ U 3 :=
      sgn • (homologyAlong.restrict ℤ (sdiff_subset : U ⊆ B) 3).hom z₀
    have hz : ∀ y (hy : y ∈ U), classAt z hy = sgn • classAt z₀ hy.1 := fun y hy => by
      simp only [classAt, z, map_zsmul, homologyAlong.restrict_restrict]
    refine ⟨classAt z ⟨hxB, hxK⟩, U, z, hU, fun y hy => ?_, ⟨⟨hxB, hxK⟩, rfl⟩,
      fun t v hv h => ?_⟩
    · rw [hz y hy]
      simp only [sgn]
      split_ifs
      · simpa using hgen y hy.1
      · simpa [← Set.neg_singleton, Submodule.span_neg] using hgen y hy.1
    · have hvO : v ∈ O t := by_contra fun hvO =>
        h.2 (mem_iUnion.2 ⟨t, v, ⟨openCornerSimplex_subset hv, hvO⟩, rfl⟩)
      obtain ⟨⟨⟨t', u⟩, hu, hux⟩, ht', hvb⟩ := mem_iUnion₂.1 hvO
      obtain rfl : t' = t := ht'
      have h2 := hc ⟨(t', u), hu, hux⟩ v hv hvb h.1
      rw [hz _ h]
      simp only [sgn]
      obtain rfl | rfl : d₀ = 0 ∨ d₀ = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) d₀
      · simpa using h2
      · rw [if_neg one_ne_zero, neg_one_zsmul]
        have h3 := h2.neg (by simp) (by norm_num) isOpen_openCornerSimplex
          (injOn_cornerChart g t' 1)
        rwa [← signOrientation_add_one, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl,
          add_zero] at h3
  choose μ hμ using hexists
  refine (nonempty_orientation_iff hM).2 ⟨μ, fun x => ?_, fun x => ?_⟩
  · obtain ⟨U, z, -, hg, ⟨hx, hκ⟩, -⟩ := hμ x
    rw [← hκ]
    exact hg x hx
  · obtain ⟨U, z, hU, hg, ⟨hx, -⟩, hz⟩ := hμ x
    exact ⟨U, hU, hx, z, fun y hy => huniq y _ _ ⟨U, z, hU, hg, ⟨hy, rfl⟩, hz⟩ (hμ y)⟩

end NormalSurfaces
