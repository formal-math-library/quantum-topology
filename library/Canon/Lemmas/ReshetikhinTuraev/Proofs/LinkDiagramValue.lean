/-
The evaluations of coloured framed links are read from every diagram.
-/
import Canon.Lemmas.Dichromatic.Proofs.DiagramValue
import Canon.Published3.ReshetikhinTuraev.ColouredLink

/-!
# Evaluations of coloured links and diagrams

The evaluations of a framed link whose components carry combinations of objects of a ribbon category
are defined through closed braids.  They are the values of every diagram of the link.

A closed braid is read against its strands, so the diagram is one of the link with all components
reversed.

## Main results

* `ReshetikhinTuraev.isValue_iff_eq_colourEvaluation`: combinations of any objects.
* `ReshetikhinTuraev.isColourEvaluation_iff_eq_colourEvaluation`: combinations of simple objects.
* `ReshetikhinTuraev.isGradedEvaluation_iff_eq_colourEvaluation`: parts of the Kirby colour.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory CategoryTheory.Limits TensorCat HandleCalculus
open Canon.SlicedTangle (NoCoupon)
open Published3.Links (CouponName slicedTangleEquiv)
open scoped Manifold ContDiff

namespace ReshetikhinTuraev

/-- A link diagram has no coupons. -/
local instance {κ : Type*} : IsEmpty (CouponName (NoCoupon κ)) := ⟨fun k => k.2.2.elim⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {G : Canon.SpatialFramedLink} {a : Fin m ≃ Fin G.numComponents}
  {T : Canon.SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []}

/-- **The value of a framed link coloured by combinations of objects** is the value of every diagram
of the link with all components reversed. -/
theorem isValue_iff_eq_colourEvaluation (hθ : IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hG : SpatialModel L G a)
    (hT : @Canon.SlicedTangle.IsNumberedDiagram (G.reverseComponents fun _ => true) T)
    {J : Type*} [Fintype J] (V : J → C) [HasBiproduct V] (c : Fin m → J → k) (z : k) :
    Published2.LinkCombination.IsValue k θ V L c z ↔
      z = endScalar k ((slicedTangleEquiv T).colourEvaluation θ V fun i => c (a.symm i)) := by
  let _ := toOtherRibbonCategory θ hθ
  have : Canon.HasScalarEnd_o k (𝟙_ C) := hasScalarEnd_other k h1
  refine (Published3.Links.ColourEvaluation.isValue_iff hG hT V c z).trans
    (Eq.congr_right ?_)
  rw [Published3.SlicedTangle.colourEvaluation, endScalar_sum h1]
  refine Fintype.sum_equiv (a.arrowCongr (Equiv.refl _)) _ _ fun f => ?_
  rw [endScalar_smul h1]
  refine congrArg₂ (· * ·) (Fintype.prod_equiv a _ _ fun i => ?_) ?_
  · simp only [Equiv.arrowCongr_apply, Function.comp_apply, a.symm_apply_apply, Equiv.refl_apply]
  · refine (otherEndScalar_eq k _).trans (congrArg _ ?_)
    refine (Published3.Links.Evaluation.eval_eq _ _ T).trans
      ((Category.id_comp _).trans ((Category.comp_id _).trans ?_))
    exact congrArg (fun G => (slicedTangleEquiv T).evaluation θ _ G) (Subsingleton.elim _ _)

variable [i₀ : Fintype (SimpleClass C)] [HasBiproduct fun s : SimpleClass C => s.out]

/-- A combination of simple objects is one of the members of the family of all of them. -/
theorem isValue_iff_isColourEvaluation (hθ : IsRibbon θ) (x : Fin m → SimpleClass C → k) (z : k) :
    Published2.LinkCombination.IsValue k θ (fun s : SimpleClass C => s.out) L x z ↔
      Published3.ReshetikhinTuraev.IsColourEvaluation k θ L x z := by
  constructor
  · rintro ⟨-, n, w, e, h, rfl⟩
    refine ⟨n, w, .ofBijective e h.bijective, inferInstance, inferInstance, h,
      (Fintype.sum_equiv (Equiv.arrowCongr (.ofBijective e h.bijective) (Equiv.refl _)) _ _
        fun c => ?_).symm⟩
    simp [Equiv.arrowCongr]
  · rintro ⟨n, w, e, i, _, h, rfl⟩
    obtain rfl : i = i₀ := Subsingleton.elim _ _
    refine ⟨hθ, n, w, e, h, Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun c => ?_⟩
    simp [Equiv.arrowCongr]

open Classical in
/-- Parts of the Kirby colour are combinations of simple objects. -/
theorem isValue_iff_isGradedEvaluation (hθ : IsRibbon θ) {D : Type*} (deg : SimpleClass C → D)
    (d : Fin m → D) (z : k) :
    Published2.LinkCombination.IsValue k θ (fun s : SimpleClass C => s.out) L
        (fun i s => if deg s = d i then ribbonScalarDim k θ s.out else 0) z ↔
      IsGradedEvaluation k θ deg L d z := by
  have key {n : ℕ} {w : List (Fin (n - 1) × Bool)} (e : Fin m ≃ Component w) {d' : Component w → D}
      (hd : ∀ i, d' (e i) = d i) :
      ∑ c : Component w → SimpleClass C,
          (∏ i, if deg (c (e i)) = d i then ribbonScalarDim k θ (c (e i)).out else 0) *
            endScalar k (braidClosureValue.colouredTrace θ (fun s : SimpleClass C => s.out) w c) =
        braidClosureValue.gradedKirbySum k θ (fun s : SimpleClass C => s.out) deg w d' := by
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [← hd]
    rw [e.prod_comp fun x => if deg (c x) = d' x then ribbonScalarDim k θ (c x).out else 0,
      Finset.prod_ite_zero, ite_mul, zero_mul]
    simp
  constructor
  · rintro ⟨-, n, w, e, h, rfl⟩
    exact ⟨n, w, e, d ∘ (Equiv.ofBijective e h.bijective).symm, h, fun i => by simp, _, _,
      key (.ofBijective e h.bijective) fun i => by simp⟩
  · rintro ⟨n, w, e, d', h, hd, i, _, rfl⟩
    obtain rfl : i = i₀ := Subsingleton.elim _ _
    exact ⟨hθ, n, w, e, h, (key (.ofBijective e h.bijective) hd).symm⟩

/-- **The evaluation of a framed link coloured by combinations of simple objects** is the value of
every diagram of the link with all components reversed. -/
theorem isColourEvaluation_iff_eq_colourEvaluation (hθ : IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hG : SpatialModel L G a)
    (hT : @Canon.SlicedTangle.IsNumberedDiagram (G.reverseComponents fun _ => true) T)
    (x : Fin m → SimpleClass C → k) (z : k) :
    Published3.ReshetikhinTuraev.IsColourEvaluation k θ L x z ↔
      z = endScalar k ((slicedTangleEquiv T).colourEvaluation θ (fun s : SimpleClass C => s.out)
        fun i => x (a.symm i)) :=
  (isValue_iff_isColourEvaluation hθ x z).symm.trans
    (isValue_iff_eq_colourEvaluation hθ h1 hG hT _ x z)

open Classical in
/-- **The evaluation of a framed link coloured by the parts of the Kirby colour** of the degrees `d`
is the value of every diagram of the link with all components reversed. -/
theorem isGradedEvaluation_iff_eq_colourEvaluation (hθ : IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hG : SpatialModel L G a)
    (hT : @Canon.SlicedTangle.IsNumberedDiagram (G.reverseComponents fun _ => true) T)
    {D : Type*} (deg : SimpleClass C → D) (d : Fin m → D) (z : k) :
    IsGradedEvaluation k θ deg L d z ↔
      z = endScalar k ((slicedTangleEquiv T).colourEvaluation θ (fun s : SimpleClass C => s.out)
        fun i s => if deg s = d (a.symm i) then ribbonScalarDim k θ s.out else 0) :=
  (isValue_iff_isGradedEvaluation hθ deg d z).symm.trans
    (isValue_iff_eq_colourEvaluation hθ h1 hG hT _ _ z)

end ReshetikhinTuraev

end
