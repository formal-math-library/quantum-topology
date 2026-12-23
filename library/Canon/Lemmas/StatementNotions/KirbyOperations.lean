/-
Reversed and sheared Kirby tangles, and the disks of composites.
-/
import Canon.Lemmas.StatementNotions.EvenEnds
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnExists
import Canon.Lemmas.Tangle.MatchingDirections
import Canon.Lemmas.Tangle.XShearDiagram

/-!
# Operations on Kirby tangles

The components of a Kirby tangle can be reversed, and the box can be sheared.  The disks of a
rescaled Kirby tangle and of a composite are listed as sets.

## Main definitions

* `StatementNotions.KirbyTangle.reverse`: some components are reversed.
* `StatementNotions.KirbyTangle.xShear`: the image under a horizontal shear.

## Main results

* `StatementNotions.KirbyTangle.isPlanarIsotopic_xShear`: a shear is a planar isotopy.
-/

open Function Metric Set TangleB StatementNotions.KirbyDrawing
open scoped ContDiff

noncomputable section

namespace StatementNotions

variable {a c m a₁ c₁ m₁ a₂ c₂ m₂ : ℕ}

theorem AreSpanningDisks.reverse {T : TangleB a c} {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}
    (h : AreSpanningDisks T Δ) (s : Fin a → Bool) (r : Fin c → Bool) :
    AreSpanningDisks (T.reverse s r) Δ := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i w hw v hv => ?_⟩
  obtain hv | hv := mem_orientedCarrier_of_reverse hv
  · exact h.2.2.2 i w hw v hv
  · obtain ⟨h1, h2⟩ := h.2.2.2 i w hw _ hv
    exact ⟨h1, fun ⟨u, e⟩ => h2 ⟨-u, by rw [map_neg, e]⟩⟩

namespace KirbyTangle

/-- A Kirby tangle with some components reversed. -/
def reverse (K : KirbyTangle a c m) (s : Fin a → Bool) (r : Fin c → Bool) : KirbyTangle a c m :=
  .ofDisks (K.toFramedTangleB.reverse s r) K.disk (K.isBlackboard.reverse s r)
    (K.areSpanningDisks.reverse s r)

theorem range_image_disk_rescale (K : KirbyTangle a c m) {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (range fun i => (K.rescale hf hg hf0 hg0).disk i '' closedBall 0 1) =
      ((fun q => (f q.1, q.2.1, g q.2.2)) '' ·) '' range fun i => K.disk i '' closedBall 0 1 := by
  rw [← range_comp]
  exact congrArg range (funext fun i =>
    (image_image (fun q : ℝ × ℝ × ℝ => (f q.1, q.2.1, g q.2.2)) _ _).symm)

theorem range_image_disk_stack {K₁ : KirbyTangle a₁ c₁ m₁} {K₂ : KirbyTangle a₂ c₂ m₂}
    {T : FramedTangleB a c} (h : K₂.toFramedTangleB.IsProduct K₁.toFramedTangleB T) :
    (range fun i => (stack h).disk i '' closedBall 0 1) =
      (range fun i => K₁.disk i '' closedBall 0 1) ∪
        ((fun q => q + (0, 0, K₁.height)) '' ·) '' range fun i => K₂.disk i '' closedBall 0 1 := by
  refine (range_comp (· '' closedBall 0 1) _).trans ?_
  rw [range_disk_stack, image_union, ← range_comp, image_image, ← range_comp, ← range_comp]
  exact congrArg _ (congrArg range (funext fun i => (image_image (· + _) _ _).symm))

theorem range_image_disk_juxtapose {K₁ : KirbyTangle a₁ c₁ m₁} {K₂ : KirbyTangle a₂ c₂ m₂}
    {T : FramedTangleB a c} (h : K₁.toFramedTangleB.IsTensor K₂.toFramedTangleB T) :
    (range fun i => (juxtapose h).disk i '' closedBall 0 1) =
      (range fun i => K₁.disk i '' closedBall 0 1) ∪
        ((fun q => q + (K₁.width, 0, 0)) '' ·) '' range fun i => K₂.disk i '' closedBall 0 1 := by
  refine (range_comp (· '' closedBall 0 1) _).trans ?_
  rw [range_disk_juxtapose, image_union, ← range_comp, image_image, ← range_comp, ← range_comp]
  exact congrArg _ (congrArg range (funext fun i => (image_image (· + _) _ _).symm))

/-- The image of a Kirby tangle under a horizontal shear. -/
def xShear (K : KirbyTangle a c m) {χ : ℝ × ℝ → ℝ} (hχ : IsXShear χ K.width) : KirbyTangle a c m :=
  .ofDisks (K.toFramedTangleB.xShear χ hχ) (fun i => xShearMap χ ∘ K.disk i)
    ⟨fun i t ht => (congrArg (xShearVec χ _) (K.isBlackboard.1 i t ht)).trans
        (xShearVec_zero_neg_one_zero _ _),
      fun j t => (congrArg (xShearVec χ _) (K.isBlackboard.2 j t)).trans
        (xShearVec_zero_neg_one_zero _ _)⟩
    (by
      have h : ContDiff ℝ ∞ (xShearMap χ) := contDiff_xShearMap hχ.contDiff contDiff_id
      refine K.areSpanningDisks.map h hχ.xShearMap_injective (fun p => ?_) (fun p hp => ?_)
        (fun _ => rfl) fun _ => rfl
      · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
        have h2 := ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h1).unique
          (hasDerivAt_xShearMap hχ.contDiff h1)
        rw [zero_smul, add_zero, hv] at h2
        exact hχ.xShearVec_eq_zero h2.symm
      · exact hχ.xShearMap_mem_openBox hp)

section Shear

variable {K : KirbyTangle a c m} {χ : ℝ × ℝ → ℝ}

theorem carrier_xShear (K : KirbyTangle a c m) (h : IsXShear χ K.width) :
    (K.xShear h).carrier = xShearMap χ '' K.carrier := by
  rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier]
  exact (congrArg (Prod.fst '' ·) (K.toTangleB.orientedCarrier_xShear h)).trans
    (by rw [image_image, image_image])

/-- A horizontal shear moves the planar diagram by a map of the plane. -/
theorem hasRegularProjection_xShear (hK : K.HasRegularProjection) (h : IsXShear χ K.width) :
    (K.xShear h).HasRegularProjection := by
  have hm := isPlaneMove_xShear K.eraseDots.toTangleB h
  have hm' : K.eraseDots.toTangleB.IsPlaneMove (K.xShear h).eraseDots.toTangleB
      fun p => (χ p, p.2) := by
    refine ⟨fun _ _ _ => rfl, fun j t => ?_, hm.2.2⟩
    induction j using Fin.addCases with
    | left j => simp [eraseDots, withBoundaries, planeMove, proj, xShear, ofDisks,
        FramedTangleB.xShear, xShearMap, TangleB.xShear]
    | right j => simp [eraseDots, withBoundaries, planeMove, proj, xShear, ofDisks, xShearMap]
  refine ⟨hm'.hasGenericProjection hK.1, fun i j w hw w' hw' e => ?_⟩
  obtain ⟨h1, h2⟩ : χ ((K.disk i w).1, (K.disk i w).2.2) = χ ((K.disk j w').1, (K.disk j w').2.2) ∧
    (K.disk i w).2.2 = (K.disk j w').2.2 := Prod.ext_iff.1 e
  rw [h2] at h1
  exact hK.2 i j w hw w' hw' (Prod.ext ((h.isIncrDiffeo _).strictMono.injective h1) h2)

/-- **A horizontal shear** of the box moves a Kirby tangle by a planar isotopy. -/
theorem isPlanarIsotopic_xShear (hK : K.HasRegularProjection) (h : IsXShear χ K.width) :
    K.IsPlanarIsotopic (K.xShear h) := by
  have hl : ∀ s : ℝ, IsXShear (fun p => p.1 + s.smoothTransition * (χ p - p.1)) K.width :=
    fun s => h.lerp_id (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
  have hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      q.2.1 + q.1.smoothTransition * (χ q.2 - q.2.1) :=
    contDiff_snd.fst.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((h.contDiff.comp contDiff_snd).sub contDiff_snd.fst))
  refine ⟨K, fun s => K.xShear (hl s), isRescaling_refl K,
    (FramedTangleB.isSmoothFamily_const _).xShear hX hl, fun i => ?_,
    fun s => hasRegularProjection_xShear hK (hl s), ?_, ?_, ?_, ?_⟩
  · have hd := (K.areSpanningDisks.1 i).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))
    exact (hX.comp (contDiff_fst.prodMk (hd.fst.prodMk hd.snd.snd))).prodMk
      (hd.snd.fst.prodMk hd.snd.snd)
  · have h0 : ∀ {χ : ℝ × ℝ → ℝ} (h : IsXShear χ K.width), χ = Prod.fst →
        K.toFramedTangleB.IsReparam (K.xShear h).toFramedTangleB := by
      rintro _ h rfl
      exact FramedTangleB.isReparam_of_eqOn rfl rfl (fun i t _ => rfl) (fun j t => rfl)
        (fun i t _ => xShearVec_fst _ _) fun j t => xShearVec_fst _ _
    exact h0 _ (funext fun p => by simp)
  · exact congrArg range (funext fun i => funext fun w => by simp [xShear, ofDisks, xShearMap])
  · have h1 : ∀ {χ' : ℝ × ℝ → ℝ} (h' : IsXShear χ' K.width), χ' = χ →
        (K.xShear h').toFramedTangleB.IsReparam (K.xShear h).toFramedTangleB := by
      rintro _ h' rfl
      exact .refl _
    exact h1 _ (funext fun p => by simp)
  · exact congrArg range (funext fun i => funext fun w => by simp [xShear, ofDisks, xShearMap])

end Shear

end KirbyTangle

end StatementNotions

end
