import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family

/-!
# Links cutting a surface at one time

Two links that cut an oriented surface at one time differ by a numbering and by changes of
parameter, and a moving link can be renumbered and reparametrised so.

## Main results

* `LinkCobordism.IsSliceAt.exists_reparam`, `LinkCobordism.IsSliceAt.of_reparam`;
* `CurveFamily.reparam`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

namespace LinkCobordism.IsSliceAt

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {t : ℝ}

/-- Two links that cut a surface at one time differ by a numbering and changes of parameter. -/
theorem exists_reparam (h : T.IsSliceAt t L) (h' : T.IsSliceAt t L') :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents)
      (g : Fin L.numComponents → CircleReparam),
      ∀ i u, L.curve i u = L'.curve (e i) ((g i).toFun u) := by
  have himg : L.image = L'.image := h.1.symm.trans h'.1
  refine Link.exists_reparam_of_image_eq_of_direction himg fun i => ?_
  obtain ⟨j, hj⟩ := Link.exists_range_subset_of_image_subset himg.subset i
  obtain ⟨r, g, hg⟩ := exists_circleReparam (L.smooth i) (L'.smooth j) (L.periodic i)
    (L'.periodic j) (L.deriv_ne_zero i) (L'.deriv_ne_zero j)
    (fun s u h => (L.eq_imp i i s u h).2) (fun s u h => (L'.eq_imp j j s u h).2) hj
  set σ : ℝ → ℝ := fun u => g.toFun (if r then -u else u) with hσ
  have heq : ∀ u, L.curve i u = L'.curve j (σ u) := fun u => by
    cases r <;> simp [σ, ← hg]
  have hσd : Differentiable ℝ σ := by
    cases r <;> simp only [hσ, Bool.false_eq_true, if_false, if_true]
    exacts [g.differentiable, g.differentiable.comp differentiable_neg]
  have hd : deriv (L.curve i) 0 = deriv σ 0 • deriv (L'.curve j) (σ 0) := by
    rw [funext heq]
    exact (((L'.smooth j).differentiable (by simp) _).hasDerivAt.scomp 0
      (hσd 0).hasDerivAt).deriv
  exact ⟨0, j, σ 0, heq 0, _, T.pos_of_isSliceAt h' h (heq 0) hd, hd⟩

/-- A renumbered and reparametrised slice is a slice. -/
theorem of_reparam (h : T.IsSliceAt t L') (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (g : Fin L.numComponents → CircleReparam)
    (heq : ∀ i u, L.curve i u = L'.curve (e i) ((g i).toFun u)) : T.IsSliceAt t L := by
  refine ⟨h.1.trans (Subset.antisymm ?_ ?_), fun i u => ?_⟩
  · refine iUnion_subset fun j => ?_
    rintro x ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := (g (e.symm j)).surjective v
    exact mem_iUnion.2 ⟨e.symm j, u, by rw [heq, hu, e.apply_symm_apply]⟩
  · exact iUnion_subset fun i => range_subset_iff.2 fun u => mem_iUnion.2 ⟨e i, _, (heq i u).symm⟩
  · obtain ⟨w, hw, hpos⟩ := h.2 (e i) ((g i).toFun u)
    refine ⟨w, hw, ?_⟩
    obtain ⟨form, -, -, -, hiff⟩ := T.exists_form
    obtain ⟨hp, hwS, hvS, hf⟩ := (hiff _ _ _).1 hpos
    have hd : ((deriv (L.curve i) u, (0 : ℝ)) : EuclideanSpace ℝ (Fin 3) × ℝ) =
        deriv (g i).toFun u • (deriv (L'.curve (e i)) ((g i).toFun u), (0 : ℝ)) := by
      rw [Prod.smul_mk, smul_zero, funext (heq i)]
      exact congrArg (·, (0 : ℝ)) ((((L'.smooth (e i)).differentiable (by simp) _).hasDerivAt.scomp
        u ((g i).differentiable u).hasDerivAt).deriv)
    rw [hd, heq]
    refine (hiff _ _ _).2 ⟨hp, hwS, Submodule.smul_mem _ _ hvS, ?_⟩
    rw [map_smul, smul_eq_mul]
    exact mul_pos ((g i).deriv_pos u) hf

end LinkCobordism.IsSliceAt

namespace CurveFamily

/-- A moving link with its components renumbered and reparametrised, the same at all times. -/
def reparam (F : CurveFamily) {n : ℕ} (e : Fin n ≃ Fin F.numComponents)
    (g : Fin n → CircleReparam) : CurveFamily where
  numComponents := n
  plane i q := F.plane (e i) (q.1, (g i).toFun q.2)
  height i q := F.height (e i) (q.1, (g i).toFun q.2)
  contDiff_plane i := (F.contDiff_plane _).comp
    (contDiff_fst.prodMk ((g i).smooth.comp contDiff_snd))
  contDiff_height i := (F.contDiff_height _).comp
    (contDiff_fst.prodMk ((g i).smooth.comp contDiff_snd))
  periodic_plane i τ t := by simp [(g i).map_add_one, F.periodic_plane]
  periodic_height i τ t := by simp [(g i).map_add_one, F.periodic_height]
  injective τ hτ i j s t h₁ h₂ := by
    obtain ⟨hij, k, hk⟩ := F.injective τ hτ _ _ _ _ h₁ h₂
    obtain rfl := e.injective hij
    exact ⟨rfl, k, (g i).strictMono.injective (by simp [hk, CircleReparam.map_add_int])⟩
  immersed τ hτ i t := by
    have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E},
        ContDiff ℝ ∞ f → partialParam (fun q : ℝ × ℝ => f (q.1, (g i).toFun q.2)) (τ, t) =
          deriv (g i).toFun t • partialParam f (τ, (g i).toFun t) := fun {E} _ _ f hf => by
      have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => f (q.1, (g i).toFun q.2) :=
        hf.comp (contDiff_fst.prodMk ((g i).smooth.comp contDiff_snd))
      exact (hasDerivAt_param (hc.differentiable (by simp) _)).unique
        ((hasDerivAt_param (hf.differentiable (by simp) _)).scomp t
          ((g i).differentiable t).hasDerivAt)
    rw [key (F.contDiff_plane _), key (F.contDiff_height _)]
    simpa [((g i).deriv_pos t).ne'] using F.immersed τ hτ (e i) ((g i).toFun t)

end CurveFamily

end Canon
