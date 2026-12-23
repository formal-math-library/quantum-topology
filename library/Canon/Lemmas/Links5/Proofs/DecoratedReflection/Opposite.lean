import Canon.Bridge.Proofs.CGP.State.Followed
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.Bordism.Oriented.OrientationReversal
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.Checks.CGPState.DecoratedSurfaces
import Canon.Published5.DecoratedReflection

/-!
# Reflections between the opposite surfaces

A decorated cobordism from `S'` to `S` can be read as one from the opposite of `S` to the opposite
of `S'`.  The manifold, its orientation, the parametrisation of its boundary, the class and the
weight stay, and the ribbon graph is seen from behind.  A reflection that is read in this way has
the same direction as the decorated cobordism that it reflects.

A coupon seen from behind runs between products in the opposite order, and so its new colour is a
datum here.

## Main definitions

* `Links5.turnedFigure F g`: the figure `F` with all its edges run backwards, seen from behind.
* `Links5.IsReadBetweenOpposites M g N`: the decorated cobordism `N` is `M` read between the
  opposite surfaces.
* `Links5.IsOppositeReflection M g N`: the decorated cobordism `N` between the opposite surfaces is
  `M` with the opposite orientation and all edges run backwards.

## Main results

* `Links5.exists_isOppositeReflection`: a reflection that is read between the opposite surfaces is
  the old decorated cobordism with the opposite orientation and all edges run backwards.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory Checks.CGPState QuantumGroup.UnrolledSl2
  RibbonGraphB Set
open Published5.DecoratedCobordism (IsReflection exchangeBases reversedFigure)
open CGP

noncomputable section

namespace Links5

variable {r : ℕ}

/-- The half turn of the unit square about its centre. -/
def halfTurn (q : unitSquare) : unitSquare :=
  ⟨1 - (q : ℝ × ℝ), ⟨sub_nonneg.2 q.2.1.2, sub_le_self _ q.2.1.1⟩,
    ⟨sub_nonneg.2 q.2.2.2, sub_le_self _ q.2.2.1⟩⟩

/-- The reflection of the unit square in its vertical middle line. -/
def exchangeSides (q : unitSquare) : unitSquare :=
  ⟨(1 - (q : ℝ × ℝ).1, (q : ℝ × ℝ).2), ⟨sub_nonneg.2 q.2.1.2, sub_le_self _ q.2.1.1⟩, q.2.2⟩

theorem exchangeSides_exchangeSides (q : unitSquare) : exchangeSides (exchangeSides q) = q :=
  Subtype.ext (Prod.ext (sub_sub_cancel _ _) rfl)

/-- Coupons seen from behind are the same when the coupons are. -/
theorem isSameCoupon_comp_exchangeSides {X : Type*} {w w' : unitSquare → X}
    (h : IsSameCoupon w w') : IsSameCoupon (w ∘ exchangeSides) (w' ∘ exchangeSides) := by
  obtain ⟨ρ, hρ, hb, hm⟩ := h
  have hc : Continuous exchangeSides := by
    unfold exchangeSides
    fun_prop
  let σ : unitSquare ≃ₜ unitSquare :=
    { toFun := exchangeSides
      invFun := exchangeSides
      left_inv := exchangeSides_exchangeSides
      right_inv := exchangeSides_exchangeSides }
  refine ⟨(σ.trans ρ).trans σ,
    fun q => (hρ _).trans (congrArg w (exchangeSides_exchangeSides _).symm),
    fun q => hb (exchangeSides q), fun q q' hqq hq hle => ?_⟩
  exact sub_le_sub_left (hm (exchangeSides q') (exchangeSides q) hqq.symm (hqq ▸ hq)
    (sub_le_sub_left hle 1)) 1

/-- The figure `F` of a ribbon graph in a 3-manifold with all its edges run backwards, seen from
behind: the tangent and framing vectors are replaced by the opposite vectors, and the coupon with
the square `w` is turned by a half turn and gets the colour `g w`. -/
def turnedFigure {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (F : ManifoldFigure r X)
    (g : (unitSquare → X) → Arrow (WeightModuleB r)) : ManifoldFigure r X :=
  ((fun z => ⟨z.1, -z.2.1, -z.2.2.1, z.2.2.2⟩) '' F.1, (fun w => (w.1 ∘ halfTurn, g w.1)) '' F.2)

variable [NeZero r] {S S' : DecoratedSurface r}

/-- A bordism read between the opposites of its ends keeps its orientation: it is reversed once to
exchange the ends and once more to reverse them. -/
theorem orientation_reverse_reversed {m : ℕ} {A B : ClosedOrientedManifold m} (W : BordismB A B) :
    W.reverse.reversed.orientation = W.orientation :=
  W.orientation.neg_neg

/-- The decorated cobordism `N` between the opposite surfaces is the decorated cobordism `M` with
the opposite orientation and all edges of the ribbon graph run backwards, with the new colours `g`
of the coupons. -/
def IsOppositeReflection (M : DecoratedCobordism S S')
    (g : (unitSquare → M.toBordismB.carrier) → Arrow (WeightModuleB r))
    (N : DecoratedCobordism (opposite S) (opposite S')) : Prop :=
  ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ N.toBordismB.carrier,
    IsBordismEquiv M.toBordismB.reversed N.toBordismB ψ ∧
    ((turnedFigure M.graph.figure g).map ψ).IsSame N.graph.figure ∧
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ψ
      M.cohomologyClass N.cohomologyClass ∧
    N.weight = -M.weight

/-- The decorated cobordism `N` is the decorated cobordism `M` from `S'` to `S`, read as one from
the opposite of `S` to the opposite of `S'`.  The manifold keeps its orientation, by
`orientation_reverse_reversed`, and so its weight.  Its ribbon graph is that of `M` seen from
behind: the framing vectors are replaced by the opposite vectors, the sides of the coupons are
exchanged, and the coupon with the square `w` has the colour `g w`. -/
def IsReadBetweenOpposites (M : DecoratedCobordism S' S)
    (g : (unitSquare → M.toBordismB.carrier) → Arrow (WeightModuleB r))
    (N : DecoratedCobordism (opposite S) (opposite S')) : Prop :=
  ∃ χ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ N.toBordismB.carrier,
    IsBordismEquiv M.toBordismB.reverse.reversed N.toBordismB χ ∧
    (ManifoldFigure.map χ ((fun z => ⟨z.1, z.2.1, -z.2.2.1, z.2.2.2⟩) '' M.graph.figure.1,
      (fun w => (w.1 ∘ exchangeSides, g w.1)) '' M.graph.figure.2)).IsSame N.graph.figure ∧
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 χ
      M.cohomologyClass N.cohomologyClass ∧
    N.weight = M.weight

/-- **A reflection that is read between the opposite surfaces** is the old decorated cobordism with
the opposite orientation and all edges run backwards.  The new colours `g` of the coupons are
prescribed. -/
theorem exists_isOppositeReflection {M : DecoratedCobordism S S'} {M' : DecoratedCobordism S' S}
    (h : IsReflection M M')
    (g : (unitSquare → M.toBordismB.carrier) → Arrow (WeightModuleB r)) :
    ∃ g' : (unitSquare → M'.toBordismB.carrier) → Arrow (WeightModuleB r),
      ∀ N : DecoratedCobordism (opposite S) (opposite S'), IsReadBetweenOpposites M' g' N →
        IsOppositeReflection M g N := by
  obtain ⟨hM, ψ, hψ, hfig, hcl, hw⟩ := h
  -- the coupons of `M` and `M'` correspond
  have hx : ∀ v : unitSquare → M'.toBordismB.carrier, ∃ a : Arrow (WeightModuleB r),
      ∀ w ∈ M.graph.figure.2, IsSameCoupon (ψ ∘ w.1 ∘ exchangeBases) v → a = g w.1 := fun v => by
    by_cases hv : ∃ w ∈ M.graph.figure.2, IsSameCoupon (ψ ∘ w.1 ∘ exchangeBases) v
    · obtain ⟨w₀, hw₀, h₀⟩ := hv
      refine ⟨g w₀.1, fun w hw h => ?_⟩
      let c : unitSquare := ⟨0, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      obtain ⟨q, hq⟩ := h₀.range_eq.subset (mem_range_self c)
      obtain ⟨q', hq'⟩ := h.range_eq.subset (mem_range_self c)
      rw [M.graph.figure_snd_eq hw₀ hw (ψ.injective (hq.trans hq'.symm))]
    · exact ⟨g (ψ.symm ∘ v), fun w hw h => (hv ⟨w, hw, h⟩).elim⟩
  choose g' hg' using hx
  refine ⟨g', fun N hN => ?_⟩
  obtain ⟨χ, hχ, hfig', hcl', hw'⟩ := hN
  have hψ' : IsBordismEquiv M.toBordismB.reversed M'.toBordismB.reverse.reversed ψ :=
    ⟨(orientation_reverse_reversed M'.toBordismB).symm ▸ hψ.1, hψ.2.2, hψ.2.1⟩
  have hturn : ∀ q : unitSquare → M.toBordismB.carrier,
      (ψ ∘ q ∘ exchangeBases) ∘ exchangeSides = ψ ∘ q ∘ halfTurn := fun q => rfl
  refine ⟨ψ.trans χ, hψ'.trans hχ, ⟨Eq.trans ?_ hfig'.1, ?_, fun w'' hw'' => ?_⟩, hcl.trans hcl',
    hw'.trans hw⟩
  · change (fun z => _) '' ((fun z => _) '' M.graph.figure.1) =
      (fun z => _) '' ((fun z => _) '' M'.graph.figure.1)
    rw [← hfig.1]
    change _ = (fun z => _) ''
      ((fun z => _) '' ((fun z => _) '' ((fun z => _) '' M.graph.figure.1)))
    simp only [image_image]
    refine image_congr fun z _ => Sigma.ext rfl (heq_of_eq ?_)
    have hd : mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (χ ∘ ψ) z.1 =
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) χ (ψ z.1)).comp
          (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1) :=
      mfderiv_comp z.1 (χ.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) _)
    refine Prod.ext (DFunLike.congr_fun hd _) (Prod.ext ((DFunLike.congr_fun hd _).trans ?_) rfl)
    exact congrArg (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) χ (ψ z.1)) (map_neg _ _)
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have := hM w hw
    obtain ⟨w', hw', -, hs⟩ := hfig.2.1 _ ⟨_, ⟨w.1, _, _, asIso w.2.hom, hw, rfl⟩, rfl⟩
    obtain ⟨w'', hw'', hc', hs'⟩ := hfig'.2.1 _ ⟨_, ⟨w', hw', rfl⟩, rfl⟩
    exact ⟨w'', hw'', hc'.trans (hg' w'.1 w hw hs),
      ((hturn w.1 ▸ isSameCoupon_comp_exchangeSides hs).comp_left χ).trans hs'⟩
  · obtain ⟨_, ⟨_, ⟨w', hw', rfl⟩, rfl⟩, hc', hs'⟩ := hfig'.2.2 w'' hw''
    obtain ⟨_, ⟨_, ⟨q, V, W, e, hq, rfl⟩, rfl⟩, -, hs⟩ := hfig.2.2 w' hw'
    exact ⟨_, ⟨_, ⟨_, hq, rfl⟩, rfl⟩, hc'.trans (hg' w'.1 _ hq hs),
      ((hturn q ▸ isSameCoupon_comp_exchangeSides hs).comp_left χ).trans hs'⟩

end Links5

end
