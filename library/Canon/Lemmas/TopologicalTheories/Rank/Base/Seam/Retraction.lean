/-
The neighbourhood of the seam and its retraction to the solid times the circle.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Setting
import Canon.Lemmas.TopologicalTheories.Rho.Glue.ExtendCochain
import Canon.Lemmas.TopologicalFour.LTwoSignature.Gauge
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains

/-!
# The retraction near the seam

The solid times the circle together with the cone over the open band retracts onto the solid times
the circle along the radii.  A coefficient system that is trivial on the ball pulls back to itself
along this retraction, as the tracks lie in the ball.

## Main definitions and results

* `FarTopology.Rank.Base.seamNhd β j j₂`: the neighbourhood.
* `FarTopology.Rank.Base.IsSeamGlued.exists_retraction`: the retraction.
-/

open Set Metric Topology AlgebraicTopology SingularSimplex Function
open TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

open Knot.CappedTube (Sphere₃)
open Surface (StandardCut.carrier)

/-- Two maps on the sets of a closed cover that agree on the common points give one map. -/
theorem exists_map_of_closedCover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) (f : C(A, Y))
    (g : C(B, Y)) (h : ∀ x (ha : x ∈ A) (hb : x ∈ B), f ⟨x, ha⟩ = g ⟨x, hb⟩) :
    ∃ F : C(X, Y), (∀ a : A, F a = f a) ∧ ∀ b : B, F b = g b := by
  classical
  set F : X → Y := fun x =>
    if ha : x ∈ A then f ⟨x, ha⟩ else g ⟨x, (hAB.symm.subset (mem_univ x)).resolve_left ha⟩
  have h₁ : ∀ a : A, F a = f a := fun a => dif_pos a.2
  have h₂ : ∀ b : B, F b = g b := fun b => by
    by_cases hb : (b : X) ∈ A
    · exact (dif_pos hb).trans (h _ hb b.2)
    · exact dif_neg hb
  refine ⟨⟨F, continuousOn_univ.1 ?_⟩, h₁, h₂⟩
  rw [← hAB]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · exact continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun a => (h₁ a).symm)
  · exact continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun b => (h₂ b).symm)

/-- A cocycle that is trivial on the source of an embedding is trivial on the edges in its
range. -/
theorem eq_one_of_forall_mem_range {X V Γ : Type} [TopologicalSpace X] [TopologicalSpace V]
    [Group Γ] {e : C(V, X)} (he : IsEmbedding e) {a : singularCochain X Γ 1}
    (ha : pullCochain e a = fun _ => 1) {σ : Twisted.Simplex X 1}
    (hσ : ∀ t, toMap σ t ∈ range e) : a σ = 1 := by
  have h := congrFun ha (ofMap (Rho.liftThrough he (toMap σ) hσ))
  refine Eq.trans (congrArg a (ext_toMap fun t => ?_)) h
  show toMap σ t = e (toMap (ofMap (Rho.liftThrough he (toMap σ) hσ)) t)
  rw [toMap_ofMap]
  exact (Rho.apply_liftThrough he _ hσ t).symm

variable {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L} {g : ℕ}
  {β : C(StandardCut.carrier g × ℝ, T.exterior)} {W : Type} [TopologicalSpace W]
  {j : C(Ball₄, W)} {j₂ : C(Manifold3.smoothHandlebody g × Circle, W)}

/-- The values of a cocycle on a homotopy whose tracks have value one. -/
theorem eq_of_homotopy_of_track {X Y Γ : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group Γ]
    {a : singularCochain X Γ 1} (ha : Twisted.IsCocycle a) {f₀ f₁ : C(Y, X)}
    (H : f₀.Homotopy f₁) (htrack : ∀ y, a (ofPath (H.evalAt y)) = 1) {y₀ y₁ : Y}
    (γ : Path y₀ y₁) : a (ofPath (γ.map f₀.continuous)) = a (ofPath (γ.map f₁.continuous)) := by
  let unit : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  let F : C(unitInterval × unitInterval, X) :=
    H.toContinuousMap.comp ((ContinuousMap.id _).prodMap γ.toContinuousMap)
  have : ContractibleSpace unitInterval :=
    (convex_Icc _ _).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  let P := (Path.refl (0 : unitInterval)).prod unit
  let Q := unit.prod (Path.refl (1 : unitInterval))
  let R := unit.prod (Path.refl (0 : unitInterval))
  let S := (Path.refl (1 : unitInterval)).prod unit
  have h := ha.ofPath_eq_of_homotopic
    ((SimplyConnectedSpace.paths_homotopic (P.trans Q) (R.trans S)).map F)
  rw [Path.map_trans, Path.map_trans, ha.ofPath_trans, ha.ofPath_trans] at h
  have eP : ofPath (P.map F.continuous) = ofPath (γ.map f₀.continuous) := ext_toMap fun t => by
    simp only [toMap_ofPath]
    exact H.apply_zero _
  have eS : ofPath (S.map F.continuous) = ofPath (γ.map f₁.continuous) := ext_toMap fun t => by
    simp only [toMap_ofPath]
    exact H.apply_one _
  have eQ : ofPath (Q.map F.continuous) = ofPath (H.evalAt y₁) := ext_toMap fun t => by
    simp only [toMap_ofPath]
    exact congrArg (fun y => H (_, y)) γ.target
  have eR : ofPath (R.map F.continuous) = ofPath (H.evalAt y₀) := ext_toMap fun t => by
    simp only [toMap_ofPath]
    exact congrArg (fun y => H (_, y)) γ.source
  rwa [eP, eQ, eR, eS, htrack, htrack, one_mul, mul_one] at h

/-- The solid times the circle with the cone over the open band. -/
def seamNhd (β : C(StandardCut.carrier g × ℝ, T.exterior)) (j : C(Ball₄, W))
    (j₂ : C(Manifold3.smoothHandlebody g × Circle, W)) : Set W :=
  range j₂ ∪ j '' coneOver (bandSphere β '' seamInterior g)

/-- The segment from a point of the ball to its direction. -/
def radialSegment : C(unitInterval × punctured, Ball₄) :=
  ⟨fun p => ⟨(1 - (p.1 : ℝ)) • (p.2.1 : EuclideanSpace ℝ (Fin 4)) +
      (p.1 : ℝ) • (direction p.2).1,
      convex_closedBall _ _ p.2.1.2 (sphere_subset_closedBall (direction p.2).2)
        (by linarith [p.1.2.2]) p.1.2.1 (sub_add_cancel 1 _)⟩,
    Continuous.subtype_mk ((((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (direction.continuous.comp continuous_snd)))) _⟩

/-- A point of the seam neighbourhood in the ball lies over the band. -/
theorem IsSeamGlued.exists_band_of_mem_seamNhd (h : IsSeamGlued β j j₂) {b : Ball₄}
    (hb : j b ∈ seamNhd β j j₂) :
    ∃ (hb₀ : b ∈ punctured) (q : StandardCut.carrier g × ℝ), q.2 ∈ Icc (-1 : ℝ) 1 ∧
      direction ⟨b, hb₀⟩ = bandSphere β q := by
  rcases hb with ⟨y, hy⟩ | ⟨b', hb', he⟩
  · obtain ⟨q, hq, rfl, -⟩ := h.meet b y hy.symm
    exact ⟨ballPoint_mem_punctured _, q, hq, direction_ballPoint _⟩
  · obtain rfl := h.isClosedEmbedding_ball.injective he
    obtain ⟨q, hq, hqe⟩ := direction_mem_of_mem_coneOver hb'
    exact ⟨coneOver_subset_punctured hb', q, Ioo_subset_Icc_self hq.2, hqe.symm⟩

/-- **The retraction**, with a deformation to it whose tracks are constant or lie in the ball. -/
theorem IsSeamGlued.exists_retraction (h : IsSeamGlued β j j₂) :
    ∃ (r : C(seamNhd β j j₂, Manifold3.smoothHandlebody g × Circle))
      (G : C(unitInterval × seamNhd β j j₂, W)),
      (∀ x, G (0, x) = x) ∧ (∀ x, G (1, x) = j₂ (r x)) ∧
      (∀ x : seamNhd β j j₂, (∀ t, G (t, x) = x) ∨ ∀ t, G (t, x) ∈ range j) ∧
      (∀ y (hy : j₂ y ∈ seamNhd β j j₂), r ⟨j₂ y, hy⟩ = y) ∧
      ∀ b q (hb : j b ∈ seamNhd β j j₂) (hb₀ : b ∈ punctured),
        direction ⟨b, hb₀⟩ = bandSphere β q → r ⟨j b, hb⟩ = bandSolid g q := by
  have hj := h.isClosedEmbedding_ball
  have hj₂ := h.isClosedEmbedding_solid
  have hbe := isEmbedding_bandSphere h.isOpenEmbedding_band
  let A : Set (seamNhd β j j₂) := Subtype.val ⁻¹' range j
  let B : Set (seamNhd β j j₂) := Subtype.val ⁻¹' range j₂
  have hA : IsClosed A := hj.isClosed_range.preimage continuous_subtype_val
  have hB : IsClosed B := hj₂.isClosed_range.preimage continuous_subtype_val
  have hAB : A ∪ B = univ := by rw [← preimage_union, h.union_range, preimage_univ]
  let back : C(A, Ball₄) := Rho.liftThrough hj.isEmbedding
    ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩ fun x => x.2
  have hback : ∀ x : A, j (back x) = x.1.1 := fun x => Rho.apply_liftThrough _ _ _ x
  have hband : ∀ x : A, ∃ (hb₀ : back x ∈ punctured) (q : StandardCut.carrier g × ℝ),
      q.2 ∈ Icc (-1 : ℝ) 1 ∧ direction ⟨back x, hb₀⟩ = bandSphere β q := fun x =>
    h.exists_band_of_mem_seamNhd ((hback x).symm ▸ x.1.2)
  let back₀ : C(A, punctured) :=
    ⟨fun x => ⟨back x, (hband x).1⟩, back.continuous.subtype_mk _⟩
  let ρ : C(A, StandardCut.carrier g × ℝ) := Rho.liftThrough hbe (direction.comp back₀)
    fun x => by
      obtain ⟨_, q, -, hq⟩ := hband x
      exact ⟨q, hq.symm⟩
  have hρ : ∀ x : A, bandSphere β (ρ x) = direction (back₀ x) := fun x =>
    Rho.apply_liftThrough _ _ _ x
  have hρI : ∀ x : A, (ρ x).2 ∈ Icc (-1 : ℝ) 1 := fun x => by
    obtain ⟨_, q, hq, hqe⟩ := hband x
    rwa [hbe.injective ((hρ x).trans hqe)]
  let back₂ : C(B, Manifold3.smoothHandlebody g × Circle) := Rho.liftThrough hj₂.isEmbedding
    ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩ fun x => x.2
  have hback₂ : ∀ x : B, j₂ (back₂ x) = x.1.1 := fun x => Rho.apply_liftThrough _ _ _ x
  have hmeet : ∀ x (ha : x ∈ A) (hb : x ∈ B), bandSolid g (ρ ⟨x, ha⟩) = back₂ ⟨x, hb⟩ ∧
      back ⟨x, ha⟩ = ballPoint (direction (back₀ ⟨x, ha⟩)) := fun x ha hb => by
    obtain ⟨q, -, hb₁, hy⟩ := h.meet (back ⟨x, ha⟩) (back₂ ⟨x, hb⟩)
      ((hback ⟨x, ha⟩).trans (hback₂ ⟨x, hb⟩).symm)
    have hd : direction (back₀ ⟨x, ha⟩) = bandSphere β q := by
      rw [← direction_ballPoint (bandSphere β q)]
      exact congrArg direction (Subtype.ext hb₁)
    exact ⟨(congrArg (bandSolid g) (hbe.injective ((hρ _).trans hd))).trans hy.symm,
      hb₁.trans (congrArg ballPoint hd.symm)⟩
  obtain ⟨r, hrA, hrB⟩ := exists_map_of_closedCover hA hB hAB ((bandSolid g).comp ρ) back₂
    fun x ha hb => (hmeet x ha hb).1
  let GA : C((Prod.snd ⁻¹' A : Set (unitInterval × seamNhd β j j₂)), W) :=
    ⟨fun p => j (radialSegment (p.1.1, back₀ ⟨p.1.2, p.2⟩)), by fun_prop⟩
  let GB : C((Prod.snd ⁻¹' B : Set (unitInterval × seamNhd β j j₂)), W) :=
    ⟨fun p => p.1.2.1, by fun_prop⟩
  obtain ⟨G, hGA, hGB⟩ := exists_map_of_closedCover (hA.preimage continuous_snd)
    (hB.preimage continuous_snd) (by rw [← preimage_union, hAB, preimage_univ]) GA GB
    fun p ha hb => by
      show j (radialSegment (p.1, back₀ ⟨p.2, ha⟩)) = p.2.1
      rw [← hback ⟨p.2, ha⟩]
      refine congrArg j (Subtype.ext ?_)
      have he := congrArg Subtype.val (hmeet p.2 ha hb).2
      show (1 - (p.1 : ℝ)) • ((back ⟨p.2, ha⟩ : Ball₄) : EuclideanSpace ℝ (Fin 4)) +
        (p.1 : ℝ) • (direction (back₀ ⟨p.2, ha⟩)).1 = _
      rw [show (direction (back₀ ⟨p.2, ha⟩)).1 = (back ⟨p.2, ha⟩).1 from he.symm, ← add_smul,
        sub_add_cancel, one_smul]
  have hcase : ∀ x, x ∈ A ∨ x ∈ B := fun x => hAB.symm.subset (mem_univ x)
  refine ⟨r, G, fun x => ?_, fun x => ?_, fun x => ?_, fun y hy => ?_, fun b q hb hb₀ hq => ?_⟩
  · rcases hcase x with hx | hx
    · rw [hGA ⟨(0, x), hx⟩, ← hback ⟨x, hx⟩]
      exact congrArg j (Subtype.ext (by simp [radialSegment, back₀]))
    · exact hGB ⟨(0, x), hx⟩
  · rcases hcase x with hx | hx
    · rw [hGA ⟨(1, x), hx⟩, hrA ⟨x, hx⟩, ContinuousMap.comp_apply, ← h.seam _ (hρI _)]
      refine congrArg j (Subtype.ext ?_)
      show (1 - ((1 : unitInterval) : ℝ)) • _ +
        ((1 : unitInterval) : ℝ) • (direction (back₀ ⟨x, hx⟩)).1 = _
      rw [hρ]
      simp [ballPoint]
    · rw [hGB ⟨(1, x), hx⟩, hrB ⟨x, hx⟩, hback₂]
      rfl
  · rcases hcase x with hx | hx
    · exact Or.inr fun t => ⟨_, (hGA ⟨(t, x), hx⟩).symm⟩
    · exact Or.inl fun t => hGB ⟨(t, x), hx⟩
  · rw [hrB ⟨⟨j₂ y, hy⟩, mem_range_self y⟩]
    exact hj₂.injective (hback₂ _)
  · rw [hrA ⟨⟨j b, hb⟩, mem_range_self b⟩, ContinuousMap.comp_apply]
    refine congrArg (bandSolid g) (hbe.injective ((hρ _).trans ?_))
    rw [← hq]
    exact congrArg direction (Subtype.ext (hj.injective (hback _)))

/-- **The coefficient system along the retraction**: one that is trivial on the ball is, near the
seam, pulled back from the solid times the circle. -/
theorem IsSeamGlued.exists_retraction_cocycle (h : IsSeamGlued β j j₂) {Γ : Type} [Group Γ]
    {a : singularCochain W Γ 1} (ha : IsGroupCocycle a) (haj : pullCochain j a = fun _ => 1) :
    ∃ r : C(seamNhd β j j₂, Manifold3.smoothHandlebody g × Circle),
      pullCochain ((ContinuousMap.id W).restrict (seamNhd β j j₂)) a =
        pullCochain r (pullCochain j₂ a) ∧
      (∀ y (hy : j₂ y ∈ seamNhd β j j₂), r ⟨j₂ y, hy⟩ = y) ∧
      ∀ b q (hb : j b ∈ seamNhd β j j₂) (hb₀ : b ∈ punctured),
        direction ⟨b, hb₀⟩ = bandSphere β q → r ⟨j b, hb⟩ = bandSolid g q := by
  obtain ⟨r, G, hG0, hG1, htrack, hr₂, hr₁⟩ := h.exists_retraction
  have ha' := isCocycle_of_isGroupCocycle ha
  let f : C(seamNhd β j j₂, W) := (ContinuousMap.id W).restrict (seamNhd β j j₂)
  let H : f.Homotopy (j₂.comp r) := ⟨G, hG0, hG1⟩
  have htriv : ∀ x, a (ofPath (H.evalAt x)) = 1 := fun x => by
    rcases htrack x with hc | hc
    · rw [show ofPath (H.evalAt x) = ofPath (Path.refl (f x)) from ext_toMap fun t => by
        simp only [toMap_ofPath]
        exact hc _]
      exact ha'.ofPath_refl _
    · exact eq_one_of_forall_mem_range h.isClosedEmbedding_ball.isEmbedding haj fun t => by
        rw [toMap_ofPath]
        exact hc _
  refine ⟨r, funext fun σ => ?_, hr₂, hr₁⟩
  have h1 := eq_of_homotopy_of_track ha' H htriv (edgePath σ)
  show a _ = a _
  convert h1 using 2
  · exact ext_toMap fun t => by
      conv_lhs => rw [← ofPath_edgePath σ]
      simp [toMap_ofPath, toMap_singularSimplexMap]
      rfl
  · exact ext_toMap fun t => by
      conv_lhs => rw [← ofPath_edgePath σ]
      simp [toMap_ofPath, toMap_singularSimplexMap]

end FarTopology.Rank.Base

end
