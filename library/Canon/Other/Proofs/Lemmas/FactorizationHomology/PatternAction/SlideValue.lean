import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.JoinUpright
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.PathValue

/-!
# The value of the slide at the marked interval

Beside upright discs left of the marked interval the motion at the interval, followed by the first
deformation to an appended marked point, does nothing to the value: the whole slide is homotopic to
a straight path of one order, and the second deformation does nothing.

## Main results

* `Canon.GluingPattern.IsLeftUpright.patternValue_map_slidePath`: the whole slide.
* `Canon.GluingPattern.IsLeftUpright.exists_patternValue_map_motion`: its first two steps.
-/

open CategoryTheory MonoidalCategory Function Set Complex
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

open ListedMove

universe v u

variable {n : ℕ} {P : GluingPattern n} {r : ℕ}

/-- Families of one order compare their points alike. -/
theorem key_lt_key_of_order_eq {c c' : P.PointFamily r} (h : P.order c' = P.order c) {i j : Fin r}
    (hij : P.key c i < P.key c j) : P.key c' i < P.key c' j := by
  obtain ⟨k, rfl⟩ := (P.order c).surjective i
  obtain ⟨l, rfl⟩ := (P.order c).surjective j
  have hkl : k < l := (P.strictMono_key_order c).lt_iff_lt.1 hij
  have := P.strictMono_key_order c' hkl
  rwa [Function.comp_apply, Function.comp_apply, h] at this

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {J : Fin n → (freeModule a ≅ freeModule a)} (hJ : P.JumpsExchange J)

/-- A straight path with framings to the right at its ends does nothing to the value. -/
theorem exists_patternValue_map_straightPath {c c' : P.PointFamily r} (hc : P.InHalfPlane c)
    (hc' : P.InHalfPlane c') (h : P.order c = P.order c') (hf : ∀ i, 0 < (c.framing i).re)
    (hf' : ∀ i, 0 < (c'.framing i).re) :
    ∃ e : (patternValue J hJ r).obj ⟨c⟩ = (patternValue J hJ r).obj ⟨c'⟩,
      (patternValue J hJ r).map (pathHom (P.straightPath c c' hc hc' h)) = eqToHom e := by
  have hpos : ∀ (t : I) i, P.position ((P.straightPath c c' hc hc' h t).point i) =
      lineMapPoint (P.position (c.point i)) (P.position (c'.point i)) t := fun t i =>
    P.position_unfold_of_im_pos (im_lineMapPoint_pos (hc i) (hc' i) t)
  refine ⟨_, patternValue_map_of_order_eq hJ _ (fun t i a => ?_) (fun t i => .inl ?_)
    fun t i j hij => ?_⟩
  · refine P.notMem_cocore_of_inHalfPlane (fun i => ?_) i a
    rw [hpos]
    exact im_lineMapPoint_pos (hc i) (hc' i) t
  · show 0 < (exp (lineMapPoint (log (c.framing i)) (log (c'.framing i)) t)).re
    rw [exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have hI : (lineMapPoint (log (c.framing i)) (log (c'.framing i)) t).im =
        (1 - (t : ℝ)) * arg (c.framing i) + (t : ℝ) * arg (c'.framing i) := by
      simp [lineMapPoint, log_im]
    have ha := abs_arg_lt_pi_div_two_iff.2 (.inl (hf i))
    have ha' := abs_arg_lt_pi_div_two_iff.2 (.inl (hf' i))
    rw [hI]
    exact (convex_Ioo _ _) (abs_lt.1 ha) (abs_lt.1 ha') (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  · simp only [key, hpos]
    exact lexKey_lineMapPoint_lt hij (key_lt_key_of_order_eq h.symm hij) t

variable {e : DiscEmbeddings P.orientation r}

/-- The slide does nothing to the value. -/
theorem IsLeftUpright.patternValue_map_slidePath (he : P.IsLeftUpright e) :
    ∃ h, (patternValue J hJ (r + 2)).map (pathHom (P.slidePath e)) = eqToHom h := by
  have h₀ := P.isSlideStage_slidePath he.upright he.re_le he.im_pos 0
  have h₁ := P.isSlideStage_slidePath he.upright he.re_le he.im_pos 1
  rw [Path.source] at h₀
  rw [Path.target] at h₁
  obtain ⟨h, hh⟩ := exists_patternValue_map_straightPath hJ h₀.1 h₁.1
    (P.order_slidePath_ends he.upright he.re_le he.im_pos).symm h₀.2.1 h₁.2.1
  exact ⟨h, (congrArg _ (pathHom_eq (P.slidePath_homotopic_straightPath he.upright he.re_le
    he.im_pos))).trans hh⟩

/-- The second deformation, renumbered, does nothing to the value. -/
theorem IsLeftUpright.exists_patternValue_map_deformation (he : P.IsLeftUpright e) :
    ∃ h, (patternValue J hJ (r + 2)).map
      (pathHom ((((P.joinShadow r).evalAt e).map (P.appendLast (r + 1)).continuous).map
        (P.subfamily (swapFirst r) (swapFirst r).injective).continuous)) = eqToHom h := by
  let p := (((P.joinShadow r).evalAt e).map (P.appendLast (r + 1)).continuous).map
    (P.subfamily (swapFirst r) (swapFirst r).injective).continuous
  have hp : ∀ t i, (p t).point i = (p 1).point i ∧ 0 < ((p t).framing i).re := by
    intro t i
    have key : ∀ j : Fin (r + 2),
        (P.appendLast (r + 1) ((P.joinShadow r).evalAt e t)).point j =
          (P.appendLast (r + 1) (P.appendLast r (P.shadow r e))).point j ∧
        0 < ((P.appendLast (r + 1) ((P.joinShadow r).evalAt e t)).framing j).re := by
      refine Fin.cases ⟨rfl, ?_⟩ fun j => ⟨congrArg (fun x => P.squeezeBy (1, x))
        (P.injective_position (he.joinShadow_point t j).1), (he.joinShadow_point t j).2⟩
      obtain ⟨c, hc, h⟩ := P.exists_markedPoint_framing
      show 0 < P.markedPoint.2.re
      rwa [h, ofReal_re]
    refine ⟨(key (swapFirst r i)).1.trans ?_, (key _).2⟩
    rw [p.target]
    rfl
  have hord : ∀ t s, P.order (p t) = P.order (p s) := fun t s =>
    P.order_eq_order fun i j h => by
      simpa only [key, (hp t i).1, (hp t j).1, (hp s i).1, (hp s j).1] using h
  refine ⟨_, patternValue_map_of_continuous hJ p ⟨fun i => ?_, fun i t _ => ?_⟩
    (fun t => (hord t 0).trans (congrArg P.order p.source))
    ((congrArg P.order p.source).symm.trans ((hord 0 1).trans (congrArg P.order p.target)))⟩
  · simp only [(hp _ i).1]
    exact continuousOn_const
  · exact ((continuousAt_arg (.inl (hp t i).2)).comp (f := fun s => (p s).framing i)
      ((PointFamily.continuous_framing i).comp p.continuous).continuousAt).continuousWithinAt

/-- The motion at the interval and the first deformation do nothing to the value. -/
theorem IsLeftUpright.exists_patternValue_map_motion (he : P.IsLeftUpright e) :
    ∃ h, (patternValue J hJ (r + 2)).map (pathHom
      ((((P.markedInterval.motionAt e).map (P.shadow (r + 2)).continuous).cast rfl
        (P.shadow_relabel_precomp _ _).symm).trans
      (((P.joinShadow (r + 1)).evalAt (P.markedPush.join r e)).map
        (P.subfamily (swapFirst r) (swapFirst r).injective).continuous))) = eqToHom h := by
  obtain ⟨h₁, e₁⟩ := he.patternValue_map_slidePath hJ
  obtain ⟨h₂, e₂⟩ := he.exists_patternValue_map_deformation hJ
  refine ⟨h₁.trans h₂.symm, ?_⟩
  let m := ((P.markedInterval.motionAt e).map (P.shadow (r + 2)).continuous).cast rfl
    (P.shadow_relabel_precomp (swapFirst r) _).symm
  let τ := (P.subfamily (swapFirst r) (swapFirst r).injective).continuous
  let j := (P.joinShadow (r + 1)).evalAt (P.markedPush.join r e)
  let j' := ((P.joinShadow r).evalAt e).map (P.appendLast (r + 1)).continuous
  let F := patternValue J hJ (r + 2)
  have hs : F.map (pathHom (P.slidePath e)) =
      F.map (pathHom (m.trans (j.map τ))) ≫ F.map (pathHom (j'.map τ)) := by
    rw [← F.map_comp]
    refine congrArg F.map ?_
    refine ((pathHom_trans m ((j.trans j').map τ)).trans (congrArg (pathHom m ≫ ·)
      ((congrArg pathHom (Path.map_trans j j' τ)).trans (pathHom_trans _ _)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pathHom_trans _ _).symm)
  have hcancel : ∀ {X Y Z : (Fin (r + 2) → A) ⥤ (actionMonad a A).Algebra} {f : X ⟶ Y}
      {g : Y ⟶ Z} (u : X = Z) (v : Y = Z), f ≫ g = eqToHom u → g = eqToHom v →
        f = eqToHom (u.trans v.symm) := by
    rintro X Y Z f g rfl rfl h rfl
    simpa using h
  exact hcancel h₁ h₂ (hs.symm.trans e₁) e₂

end Canon.GluingPattern

end
