/-
Stars at a wall whose edges run at different heights.
-/
import Canon.Lemmas.Skein.SLnCut.VertexStar
import Canon.Lemmas.Skein.SLnWeb.LooseWebs

/-!
# Stars at a wall whose edges run at different heights

The edges of a star go straight from a vertex to a wall.  If they run at different heights all the
way from the vertex, then they are disjoint whatever their directions are, and the star is a loose
web.  So its edges can pass over each other.

## Main definitions

* `Skein.WallTangle.liftedCurve`, `Skein.WallTangle.liftedEdge`: the edges of such a star.

## Main results

* `Skein.WallTangle.isLooseWebParam_liftedEdge`: the star is a loose web.
* `Skein.WallTangle.contMDiffOn_liftedEdge`: it depends smoothly on the directions.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {n : ℕ}

/-- The edge `a` of a star at a wall: it leaves the vertex in the direction `D a` and reaches the
wall at the height `(1 + w) * h a`; for `w = 0` it is level next to the vertex. -/
def liftedCurve (D h : Fin n → ℝ) (w : ℝ) (a : Fin n) : ℝ → ModelVec :=
  rayCurve 1 0 (D a) (fun u => fan (2 * u)) fun u => h a * (spreadProfile u + w * u)

/-- The edge `a` of a star at the wall of a surface `S`, in the half-disc `ψ`, with the vertex at
its end `b`. -/
def liftedEdge {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (ψ : EuclideanHalfSpace 2 → S) (b : Bool) (D h : Fin n → ℝ) (w : ℝ) (a : Fin n) :
    ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  pieceCurve ψ id (bandTangle (n := n) b (liftedCurve D h w) id id) (.inr a)

/-- One edge of a star is a fan of one edge. -/
theorem isFan_liftedCurve {D h : Fin n → ℝ} {w : ℝ} (hD : ∀ a, |D a| ≤ 1) (hh : ∀ a, |h a| ≤ 1)
    (hw : w ∈ Icc (0 : ℝ) 1) (a : Fin n) :
    IsFan (fun _ : Fin 1 => liftedCurve D h w a) fun _ u =>
      ((!₂[-1, D a * deriv (fun u => fan (2 * u)) u],
        deriv (fun u => h a * (spreadProfile u + w * u)) u) : ModelVec) := by
  refine isFan_ray ⟨one_pos, by norm_num⟩ (Function.injective_of_subsingleton _)
    (contDiff_fan_mul 2) (by simp [fan_zero]) (fun u hu => fan_pos (by linarith [hu.1]))
    (by rw [deriv_fan_mul]; norm_num)
    (fun _ => contDiff_const.mul (contDiff_spreadProfile.add (contDiff_const.mul contDiff_id)))
    (fun _ _ => rfl) (Function.injective_of_subsingleton _) (fun _ u hu => ?_) fun _ u hu => ?_
  · obtain ⟨f0, f1⟩ := fan_mem (show 0 ≤ 2 * u by linarith [hu.1])
    rw [zero_add, abs_mul, abs_of_nonneg f0]
    exact (mul_le_one₀ (hD a) f0 f1).trans (by norm_num)
  · obtain ⟨p0, p1⟩ := spreadProfile_mem u
    have h1 : w * u ≤ 1 := mul_le_one₀ hw.2 hu.1 hu.2
    have h0 : 0 ≤ w * u := mul_nonneg hw.1 hu.1
    rw [abs_mul, abs_of_nonneg (add_nonneg p0 h0)]
    exact (mul_le_of_le_one_left (add_nonneg p0 h0) (hh a)).trans (by linarith)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}

/-- **A star at a wall is a loose web** if its edges run at different heights or in different
directions. -/
theorem isLooseWebParam_liftedEdge (hψ : IsOrientedHalfDisc o ψ) {b : Bool} {D h : Fin n → ℝ}
    {w : ℝ} (hD : ∀ a, |D a| ≤ 1) (hh : ∀ a, |h a| ≤ 1) (hinj : Function.Injective h)
    (hw : w ∈ Icc (0 : ℝ) 1) (hsep : 0 < w ∨ Function.Injective D) :
    IsLooseWebParam n
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (liftedEdge ψ b D h w) := by
  have hf : IsHeightChange id := ⟨contDiff_id, fun t => by rw [deriv_id]; exact one_pos⟩
  have hF := isFan_liftedCurve hD hh hw
  have hproj : ∀ a t, (liftedEdge ψ b D h w a t).proj =
      Prod.map ψ id (modelPoint (liftedCurve D h w a (depth b t))) := fun _ _ => rfl
  have hbox : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, liftedCurve D h w a (depth b t) ∈ box := fun a t ht =>
    (hF a).mem_box 0 _ (depth_mem ht)
  have hbd : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
      ((liftedEdge ψ b D h w a t).proj.1 ∈ (𝓡∂ 2).boundary S ↔ depth b t = 1) := fun a t ht => by
    rw [hproj, wallChart_mem_boundary_iff hψ (hbox a t ht).1]
    show 1 * (1 - depth b t) = 0 ↔ _
    constructor <;> intro h <;> linarith
  have hint : ∀ {y : S}, y ∈ (𝓡∂ 2).interior S ↔ y ∉ (𝓡∂ 2).boundary S := fun {y} => by
    rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff]
  have heq : ∀ a a', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (liftedEdge ψ b D h w a t).proj = (liftedEdge ψ b D h w a' t').proj →
        t = t' ∧ (a = a' ∨ depth b t = 0) := by
    intro a a' t ht t' ht' he
    have h1 := wallChart_injOn hψ hf (hbox a t ht) (hbox a' t' ht') he
    have h2 : 1 * (1 - depth b t) = 1 * (1 - depth b t') := congrArg (fun z => z.1 0) h1
    have h3 : depth b t = depth b t' := by linarith
    refine ⟨depth_injective b h3, or_iff_not_imp_right.2 fun h0 => ?_⟩
    have hpos : 0 < depth b t := lt_of_le_of_ne (depth_mem ht).1 (Ne.symm h0)
    rcases hsep with hw0 | hDi
    · have h4 : h a * (spreadProfile (depth b t) + w * depth b t) =
          h a' * (spreadProfile (depth b t') + w * depth b t') := congrArg (fun z => z.2) h1
      rw [← h3] at h4
      exact hinj (mul_right_cancel₀ (add_pos_of_nonneg_of_pos (spreadProfile_mem _).1
        (mul_pos hw0 hpos)).ne' h4)
    · have h4 : 0 + D a * fan (2 * depth b t) = 0 + D a' * fan (2 * depth b t') :=
        congrArg (fun z => z.1 1) h1
      rw [← h3, zero_add, zero_add] at h4
      exact hDi (mul_right_cancel₀ (fan_pos (by linarith)).ne' h4)
  have hends : ∀ e : Bool, depth b (endTime e) = bif e == b then 0 else 1 := fun e => by
    cases b <;> cases e <;> simp [depth, endTime]
  have hframe : ∀ x : Fin n × Bool, endFraming (liftedEdge ψ b D h w) x = (0, 1) := fun x => by
    show mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ id)
      (modelPoint (liftedCurve D h w x.1 (depth b (endTime x.2))))
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = _
    rw [mfderiv_prodMap (hψ.1.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact Prod.ext (map_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ _)) rfl
  refine ⟨fun i => i.elim0, fun a => ⟨?_, fun t ht => ?_⟩, fun i => i.elim0, fun i => i.elim0,
    fun a a' t ht t' ht' he => ?_, fun x _ => ⟨1, one_pos, hframe x⟩, fun x y hx hy _ he => ?_,
    fun x hx => ?_⟩
  · exact (((hF a).isTangle (side := Fin.elim0) (line := Fin.elim0) (b := b) (sA := id)
      (sB := id)).isFramedCurve (.inr 0)).mapCurve (contMDiff_wallChart hψ hf)
        (fun _ _ => injective_mfderiv_wallChart hψ hf _) (uniqueMDiffOn_Icc one_pos)
  · rw [hint, hbd a t (Ioo_subset_Icc_self ht)]
    cases b <;> simp only [depth, cond_true, cond_false] <;> intro h <;> linarith [ht.1, ht.2]
  · obtain ⟨rfl, h1⟩ := heq a a' t ht t' ht' he
    refine h1.imp (fun h => ⟨h, rfl⟩) fun h0 => ?_
    have h01 : t = 0 ∨ t = 1 := by
      cases b
      · exact .inl h0
      · exact .inr (by simp only [depth, cond_true] at h0; linarith)
    exact ⟨h01, h01, hint.2 fun h => by
      rw [hbd a t ht, h0] at h
      exact zero_ne_one h⟩
  · rw [endFrame, hbd x.1 _ (endTime_mem _)] at hx
    rw [endFrame, hbd y.1 _ (endTime_mem _)] at hy
    have h1 : h x.1 * (spreadProfile (depth b (endTime x.2)) + w * depth b (endTime x.2)) =
      h y.1 * (spreadProfile (depth b (endTime y.2)) + w * depth b (endTime y.2)) := he
    rw [hx, hy, spreadProfile_one] at h1
    refine Prod.ext (hinj (mul_right_cancel₀ (show (1 : ℝ) + w * 1 ≠ 0 by linarith [hw.1]) h1)) ?_
    rw [hends] at hx hy
    revert hx hy
    cases x.2 <;> cases y.2 <;> cases b <;> simp
  · have h0 : ∀ {y}, (endFrame (liftedEdge ψ b D h w) y).proj.1 ∈ (𝓡∂ 2).interior S → y.2 = b :=
      fun {y} hy => by
        by_contra hne
        refine hint.1 hy ((hbd y.1 _ (endTime_mem _)).2 ?_)
        rw [hends, beq_eq_false_iff_ne.2 hne]
        rfl
    have hv : ∀ {y}, y.2 = b →
        endFrame (liftedEdge ψ b D h w) y = endFrame (liftedEdge ψ b D h w) x := fun {y} hy => by
      have h1 : ∀ a, liftedEdge ψ b D h w a (endTime b) =
          tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ id)
            ⟨modelPoint (!₂[1, 0], 0), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ := fun a => by
        rw [← show liftedCurve D h w a (depth b (endTime b)) = (!₂[1, 0], 0) by
          rw [depth_endTime]
          simp [liftedCurve, rayCurve, fan_zero, spreadProfile_zero]]
        rfl
      rw [endFrame, endFrame, hy, h0 hx, h1, h1]
    refine ⟨?_, fun y hy => ⟨(h0 (hy ▸ hx)).trans (h0 hx).symm, hv (h0 (hy ▸ hx))⟩⟩
    rw [show {y | (endFrame (liftedEdge ψ b D h w) y).proj =
        (endFrame (liftedEdge ψ b D h w) x).proj} = range fun a : Fin n => (a, b) from ?_,
      ← image_univ, ncard_image_of_injective _ (Prod.mk_left_injective b), ncard_univ, Nat.card_fin]
    ext y
    exact ⟨fun hy => ⟨y.1, Prod.ext rfl (h0 (hy ▸ hx)).symm⟩, by
      rintro ⟨a, rfl⟩
      exact congrArg Bundle.TotalSpace.proj (hv rfl)⟩

/-- **The star depends smoothly on the directions of its edges** and on how far they are apart. -/
theorem contMDiffOn_liftedEdge (hψ : IsOrientedHalfDisc o ψ) (b : Bool) {D : ℝ → Fin n → ℝ}
    (h : Fin n → ℝ) {w : ℝ → ℝ} (hD : ∀ a, ContDiff ℝ ∞ fun r => D r a) (hw : ContDiff ℝ ∞ w)
    (a : Fin n) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (liftedEdge ψ b (D p.1) h (w p.1) a p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => liftedEdge ψ b (D p.1) h (w p.1) a p.2)
        (univ ×ˢ Icc 0 1) := by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => depth b p.2 := by
    cases b
    exacts [contDiff_snd, contDiff_const.sub contDiff_snd]
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => liftedCurve (D p.1) h (w p.1) a (depth b p.2) :=
    contDiff_ray contDiff_const contDiff_const ((hD a).comp contDiff_fst)
      ((contDiff_fan_mul 2).comp hd) (contDiff_const.mul ((contDiff_spreadProfile.comp hd).add
        ((hw.comp contDiff_fst).mul hd))) hd
  have hΦ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map ψ id : EuclideanHalfSpace 2 × ℝ → S × ℝ) := hψ.1.prodMap contMDiff_id
  exact ⟨hΦ.comp_contMDiffOn (contMDiffOn_modelPoint_comp hg.contDiffOn fun p hp =>
      show 0 ≤ 1 * (1 - depth b p.2) by linarith [(depth_mem (b := b) hp.2).2]),
    (hΦ.continuous_tangentMap (by simp)).comp_continuousOn
      (continuousOn_modelCurve hg.continuous.continuousOn continuousOn_const)⟩

end WallTangle

end Skein
