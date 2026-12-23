/-
Skein triples and trivial loops of boundary tangles are carried along by stacking.
-/
import Canon.Skein.TangleRelations
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.HeightOrientation
import Canon.Lemmas.Skein.RelatorAlgebra

/-!
# Stacking and the skein relations of boundary tangles

If three stated boundary tangles form a skein triple, so do their stacks with a fourth tangle,
above or below; the same holds for the union with a trivial loop.  Hence the submodule spanned by
the skein relators of tangles is stable under left and right translation by isotopy classes of
tangles, which is what makes the stacking product descend to skein modules of tangles.

## Main statements

* `Skein.TangleStack.isOrientedBall_push`: an oriented coordinate ball of `S × ℝ` pushed along a
  height change with positive derivative is an oriented coordinate ball.
* `Skein.TangleStack.isSkeinTriple_stack_left`, `isSkeinTriple_stack_right`: stacks of a skein
  triple with a tangle form a skein triple.
* `Skein.TangleStack.isTrivialLoopUnion_stack_left`, `isTrivialLoopUnion_stack_right`: the same for
  the union with a trivial loop.
* `Skein.TangleStack.mapDomain_mul_left_mem_relators`, `mapDomain_mul_right_mem_relators`:
  translation by the class of a tangle sends skein relators of tangles to skein relators.
* `Skein.TangleStack.mapDomain_mul_left_mem`, `mapDomain_mul_right_mem`: the submodule of skein
  relations of tangles is stable under translation by classes of tangles.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Skein.TangleStack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {L : Type*}

/-- An oriented coordinate ball of the thickened surface, pushed along a height change with
positive derivative, is an oriented coordinate ball. -/
theorem isOrientedBall_push {o : Manifold.Orientation I S} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) :
    IsOrientedBall (thickenedOrientation o) (Prod.map (id : S → S) h ∘ φ) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  refine ⟨(Height.contMDiff_prodMap_id hh).comp h1, fun p => ?_,
    (Function.injective_id.prodMap (Height.injective_of_deriv_pos hd)).comp_injOn h3⟩
  exact Height.preservesAt_prodMap_id_comp o _ hdiff hd (h2 p) (h1.mdifferentiableAt (by simp))

/-! ### Cross strips -/

section CrossStrip

variable {M M' : Type*} {n n' m m' : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (G : M → M')

/-- A lengthwise piece of a closed band stays one when the bands and the chart are pushed along a
map and further closed bands are added. -/
theorem isCrossStrip_append_comp {c : Fin n → ℝ × ℝ → M} (c' : Fin n' → ℝ × ℝ → M')
    (h : IsCrossStrip c φ σ) : IsCrossStrip (Fin.append (fun i => G ∘ c i) c') (G ∘ φ) σ := by
  obtain ⟨i, t₀, v, e, hv, he, h⟩ := h
  refine ⟨Fin.castAdd n' i, t₀, v, e, hv, he, fun t ht s hs => ?_⟩
  rw [Fin.append_left]
  exact congrArg G (h t ht s hs)

/-- A lengthwise piece of a band with ends stays one when the bands and the chart are pushed along
a map and further bands with ends are added. -/
theorem isArcCrossStrip_append_comp {a : Fin m → ℝ × ℝ → M} (a' : Fin m' → ℝ × ℝ → M')
    (h : IsArcCrossStrip a φ σ) :
    IsArcCrossStrip (Fin.append (fun j => G ∘ a j) a') (G ∘ φ) σ := by
  obtain ⟨j, t₀, v, e, hv, he, h⟩ := h
  refine ⟨Fin.castAdd m' j, t₀, v, e, hv, he, fun t ht s hs =>
    ⟨(h t ht s hs).1, (h t ht s hs).2.1, ?_⟩⟩
  rw [Fin.append_left]
  exact congrArg G (h t ht s hs).2.2

end CrossStrip

/-! ### Skein triples and trivial loops in layers -/

section Layers

variable {o : Manifold.Orientation I S} {g g' : ℝ → ℝ}

/-- A skein triple pushed along a height change with positive derivative, each of its tangles
together with one and the same tangle pushed along a second height change with no common value,
is a skein triple. -/
theorem isSkeinTriple_layers {Tp T0 Ti U Vp V0 Vi : StatedTangle I X L}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t)
    (hg' : ContDiff ℝ ∞ g') (hd' : ∀ t, 0 < deriv g' t) (hsep : ∀ s t, g s ≠ g' t)
    (hp : Vp.1.1 = Prod.map (id : S → S) g '' Tp.1.1 ∪ Prod.map (id : S → S) g' '' U.1.1)
    (h0 : V0.1.1 = Prod.map (id : S → S) g '' T0.1.1 ∪ Prod.map (id : S → S) g' '' U.1.1)
    (hi : Vi.1.1 = Prod.map (id : S → S) g '' Ti.1.1 ∪ Prod.map (id : S → S) g' '' U.1.1)
    (hs0 : Vp.1.2 = V0.1.2) (hsi : Vp.1.2 = Vi.1.2) :
    StatedTangle.IsSkeinTriple o Vp V0 Vi := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hca, hTp, hover, hunder⟩, e1, e2, e3, e4, e5, -, -⟩ := h
  obtain ⟨n', m', c', a', σ', hca', hU, -⟩ := U.2
  have hinj : Function.Injective g := Height.injective_of_deriv_pos hd
  refine ⟨Prod.map (id : S → S) g ∘ φ, isOrientedBall_push hφ hg hd,
    ⟨n + n', m + m', _, _, isTangleParam_layers hca hca' hg hd hg' hd' fun p _ q _ => hsep p.2 q.2,
      ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hs0, hsi⟩
  · rw [hp, bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp, hTp, hU]
  · exact hover.imp (isCrossStrip_append_comp _ _) (isArcCrossStrip_append_comp _ _)
  · exact hunder.imp (isCrossStrip_append_comp _ _) (isArcCrossStrip_append_comp _ _)
  · rw [hp, image_comp, Height.union_inter_image hinj hsep, e1, image_comp]
  · rw [h0, image_comp, Height.union_inter_image hinj hsep, e2, image_comp]
  · rw [hi, image_comp, Height.union_inter_image hinj hsep, e3, image_comp]
  · rw [hp, h0, image_comp, Height.union_diff_image hinj hsep, Height.union_diff_image hinj hsep,
      e4]
  · rw [hp, hi, image_comp, Height.union_diff_image hinj hsep, Height.union_diff_image hinj hsep,
      e5]

/-- The union of a tangle with a trivial loop, pushed along a height change with positive
derivative, both tangles together with one and the same tangle pushed along a second height
change with no common value, is again the union of a tangle with a trivial loop. -/
theorem isTrivialLoopUnion_layers {T T' U V V' : StatedTangle I X L}
    (h : StatedTangle.IsTrivialLoopUnion o T T') (hg : ContDiff ℝ ∞ g)
    (hd : ∀ t, 0 < deriv g t) (hsep : ∀ s t, g s ≠ g' t)
    (hV : V.1.1 = Prod.map (id : S → S) g '' T.1.1 ∪ Prod.map (id : S → S) g' '' U.1.1)
    (hV' : V'.1.1 = Prod.map (id : S → S) g '' T'.1.1 ∪ Prod.map (id : S → S) g' '' U.1.1)
    (hs : V'.1.2 = V.1.2) : StatedTangle.IsTrivialLoopUnion o V V' := by
  obtain ⟨φ, hφ, hdisj, hT', -⟩ := h
  have hinj : Function.Injective (Prod.map (id : S → S) g) :=
    Function.injective_id.prodMap (Height.injective_of_deriv_pos hd)
  refine ⟨Prod.map (id : S → S) g ∘ φ, isOrientedBall_push hφ hg hd, ?_, ?_, hs⟩
  · rw [hV, image_comp, disjoint_union_right]
    exact ⟨(disjoint_image_iff hinj).2 hdisj, Height.disjoint_image_of_forall_ne hsep _ _⟩
  · rw [hV', hV, hT', image_union, image_comp, union_right_comm]

end Layers

/-! ### Stacks -/

section Stack

variable {o : Manifold.Orientation I S}

/-- A skein triple stacked above a tangle is a skein triple. -/
theorem isSkeinTriple_stack_left {Tp T0 Ti : StatedTangle I X L}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) (U : StatedTangle I X L) :
    StatedTangle.IsSkeinTriple o (Tp.stack U) (T0.stack U) (Ti.stack U) := by
  have ⟨_, _, _, _, _, _, _, _, h0, hi⟩ := h
  refine isSkeinTriple_layers (U := U) h Height.contDiff_up Height.deriv_up_pos
    Height.contDiff_down Height.deriv_down_pos Height.up_ne_down rfl rfl rfl ?_ ?_
  · simp only [StatedTangle.stack, h0]
  · simp only [StatedTangle.stack, hi]

/-- A skein triple stacked below a tangle is a skein triple. -/
theorem isSkeinTriple_stack_right {Tp T0 Ti : StatedTangle I X L}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) (U : StatedTangle I X L) :
    StatedTangle.IsSkeinTriple o (U.stack Tp) (U.stack T0) (U.stack Ti) := by
  have ⟨_, _, _, _, _, _, _, _, h0, hi⟩ := h
  refine isSkeinTriple_layers (U := U) h Height.contDiff_down Height.deriv_down_pos
    Height.contDiff_up Height.deriv_up_pos (fun s t => (Height.up_ne_down t s).symm)
    (union_comm _ _) (union_comm _ _) (union_comm _ _) ?_ ?_
  · simp only [StatedTangle.stack, h0]
  · simp only [StatedTangle.stack, hi]

/-- The union of a tangle with a trivial loop, stacked above a tangle, is the union of the stack
with a trivial loop. -/
theorem isTrivialLoopUnion_stack_left {T T' : StatedTangle I X L}
    (h : StatedTangle.IsTrivialLoopUnion o T T') (U : StatedTangle I X L) :
    StatedTangle.IsTrivialLoopUnion o (T.stack U) (T'.stack U) := by
  have hs : T'.1.2 = T.1.2 := h.choose_spec.2.2.2
  refine isTrivialLoopUnion_layers (U := U) h Height.contDiff_up Height.deriv_up_pos
    Height.up_ne_down rfl rfl ?_
  simp only [StatedTangle.stack, hs]

/-- The union of a tangle with a trivial loop, stacked below a tangle, is the union of the stack
with a trivial loop. -/
theorem isTrivialLoopUnion_stack_right {T T' : StatedTangle I X L}
    (h : StatedTangle.IsTrivialLoopUnion o T T') (U : StatedTangle I X L) :
    StatedTangle.IsTrivialLoopUnion o (U.stack T) (U.stack T') := by
  have hs : T'.1.2 = T.1.2 := h.choose_spec.2.2.2
  refine isTrivialLoopUnion_layers (U := U) h Height.contDiff_down Height.deriv_down_pos
    (fun s t => (Height.up_ne_down t s).symm) (union_comm _ _) (union_comm _ _) ?_
  simp only [StatedTangle.stack, hs]

variable (o) (R : Type*) [CommRing R] (A : Rˣ)

private theorem mapDomain_triple {Q : Type*} (f : Q → Q) (a b c : Q) (r r' : R) :
    Finsupp.mapDomain f
        (Finsupp.single a 1 - r • Finsupp.single b 1 - r' • Finsupp.single c (1 : R)) =
      Finsupp.single (f a) 1 - r • Finsupp.single (f b) 1 - r' • Finsupp.single (f c) 1 := by
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_sub, Finsupp.mapDomain_smul,
    Finsupp.mapDomain_smul, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]

private theorem mapDomain_pair {Q : Type*} (f : Q → Q) (a b : Q) (r : R) :
    Finsupp.mapDomain f (Finsupp.single a 1 + r • Finsupp.single b (1 : R)) =
      Finsupp.single (f a) 1 + r • Finsupp.single (f b) 1 := by
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]

/-- Stacking a tangle on top sends skein relators of tangles to skein relators. -/
theorem mapDomain_mul_left_mem_relators (q : StatedTangle.Class I X L)
    {ρ : StatedTangle.Class I X L →₀ R} (hρ : ρ ∈ tangleSkeinRelators o X L R A) :
    Finsupp.mapDomain (q * ·) ρ ∈ tangleSkeinRelators o X L R A := by
  induction q using Quot.ind with | _ U =>
  let f : StatedTangle.Class I X L → StatedTangle.Class I X L :=
    fun y => (show StatedTangle.Class I X L from Quot.mk _ U) * y
  rcases hρ with ⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩
  · exact Or.inl ⟨U.stack Tp, U.stack T0, U.stack Ti, isSkeinTriple_stack_right h U,
      mapDomain_triple R f (Quot.mk _ Tp) (Quot.mk _ T0) (Quot.mk _ Ti) _ _⟩
  · exact Or.inr ⟨U.stack T, U.stack T', isTrivialLoopUnion_stack_right h U,
      mapDomain_pair R f (Quot.mk _ T') (Quot.mk _ T) _⟩

/-- Stacking a tangle below sends skein relators of tangles to skein relators. -/
theorem mapDomain_mul_right_mem_relators (q : StatedTangle.Class I X L)
    {ρ : StatedTangle.Class I X L →₀ R} (hρ : ρ ∈ tangleSkeinRelators o X L R A) :
    Finsupp.mapDomain (· * q) ρ ∈ tangleSkeinRelators o X L R A := by
  induction q using Quot.ind with | _ U =>
  let f : StatedTangle.Class I X L → StatedTangle.Class I X L :=
    fun y => y * (show StatedTangle.Class I X L from Quot.mk _ U)
  rcases hρ with ⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩
  · exact Or.inl ⟨Tp.stack U, T0.stack U, Ti.stack U, isSkeinTriple_stack_left h U,
      mapDomain_triple R f (Quot.mk _ Tp) (Quot.mk _ T0) (Quot.mk _ Ti) _ _⟩
  · exact Or.inr ⟨T.stack U, T'.stack U, isTrivialLoopUnion_stack_left h U,
      mapDomain_pair R f (Quot.mk _ T') (Quot.mk _ T) _⟩

/-- The submodule of skein relations of tangles is stable under stacking a tangle on top. -/
theorem mapDomain_mul_left_mem (q : StatedTangle.Class I X L)
    (x : StatedTangle.Class I X L →₀ R) (hx : x ∈ TangleSkein.relSubmodule o X L R A) :
    Finsupp.mapDomain (q * ·) x ∈ TangleSkein.relSubmodule o X L R A :=
  RelatorAlgebra.mapDomain_mem_span _ _
    (fun _ hρ => Submodule.subset_span (mapDomain_mul_left_mem_relators o R A q hρ)) x hx

/-- The submodule of skein relations of tangles is stable under stacking a tangle below. -/
theorem mapDomain_mul_right_mem (q : StatedTangle.Class I X L)
    (x : StatedTangle.Class I X L →₀ R) (hx : x ∈ TangleSkein.relSubmodule o X L R A) :
    Finsupp.mapDomain (· * q) x ∈ TangleSkein.relSubmodule o X L R A :=
  RelatorAlgebra.mapDomain_mem_span _ _
    (fun _ hρ => Submodule.subset_span (mapDomain_mul_right_mem_relators o R A q hρ)) x hx

end Stack

end Skein.TangleStack
