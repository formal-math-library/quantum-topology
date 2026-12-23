/-
Additivity of the boundary operator of the BF-like models over unions of components.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.StateMembers
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionImage
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionRegular
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductState
import Canon.Lemmas.QuantisationTheory.BVBFV.DenseTensor
import Canon.Lemmas.FieldTheoryResults.BVBFV.TensorDifferential

/-!
# The boundary operator is additive over unions of components

For both BF-like models the image of a product of states of two complementary unions is the sum of
the parts of their images seen on each union, the second after changing the sign of the first
factor on lists of odd degree; these parts are states of the unions, and square to zero, as soon as
the operator is a coboundary operator on states.

## Main results

* `QuantisationTheory.BVBFV.Union.isTensorProductDifferential_omega`
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {ι : Type} {P : PolarisedManifold n} [hι : Fintype ι] [hι' : DecidableEq ι]
  {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}

omit hι hι' in
/-- Taking the part on `s` keeps the degree. -/
theorem hasDegree_comap_partMap (s : TopologicalSpace.Clopens P.N) {m : ℤ}
    {F : List (boundarySpace n P.N ι P.aPart).Point → LaurentSeries ℂ} (hF : HasDegree m F) :
    HasDegree m (comap (partMap s) F) := by
  intro l hl
  rw [comap_partMap]
  refine hF _ fun h => hl ?_
  rw [← h]
  simp only [GradedSpace.listDegree, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  obtain ⟨⟨_, _, r⟩ | _, _⟩ := x
  · exact r.elim
  · rfl

/-- The first part of a division of a list consists of its entries. -/
theorem mem_of_mem_splits {G : GradedSpace.{0}} {R : Type} [Ring R] (l : List G.Point)
    {p : List G.Point × List G.Point × R} (hp : p ∈ splits R l) {y : G.Point}
    (hy : y ∈ p.1) : y ∈ l := by
  induction l generalizing p with
  | nil =>
    rw [splits, List.mem_singleton] at hp
    subst hp
    exact absurd hy List.not_mem_nil
  | cons x l ih =>
    rw [splits, List.mem_flatMap] at hp
    obtain ⟨r, hr, hp⟩ := hp
    rw [List.mem_cons, List.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr hy)
    · exact List.mem_cons_of_mem _ (ih hr hy)

omit hι hι' in
/-- A product with a functional of the other part without constant term vanishes on parts. -/
theorem mul_map_fieldPart_eq_zero (t : TopologicalSpace.Clopens P.N)
    {f : List (boundarySpace n P.N ι P.aPart).Point → LaurentSeries ℂ}
    (hf : IsSeenOn f (t : Set P.N)ᶜ) (hf₀ : f [] = 0)
    (g : List (boundarySpace n P.N ι P.aPart).Point → LaurentSeries ℂ)
    (l : List (boundarySpace n P.N ι P.aPart).Point) : mul f g (l.map (fieldPart t)) = 0 := by
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  suffices f p.1 = 0 by rw [this, zero_mul, mul_zero]
  rcases h : p.1 with _ | ⟨y, r⟩
  · exact hf₀
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 (mem_of_mem_splits _ hp (y := y) (by simp [h]))
  obtain ⟨⟨_, _, e⟩ | ⟨b, I, q⟩, α⟩ := x
  · exact e.elim
  · exact hf [] r b I q _ fun z hz => formPart_apply_of_notMem t _ _ α hz

omit hι' in
/-- **The image of a product of states of two parts** under an operator that acts on states as
`L`. -/
theorem image_mul (h : IsBFOrSplitChernSimons V S Z) (W : ResidualSpace P)
    {L : stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation →ₗ[LaurentSeries ℂ]
      stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation}
    (hL : ∀ F, IsFormalImage (W.omega (V P)) F.1 (L F).1) (t : TopologicalSpace.Clopens P.N)
    {f g : List (boundarySpace n P.N ι P.aPart).Point → LaurentSeries ℂ}
    (hf : f ∈ stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation)
    (hg : g ∈ stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation)
    (hft : IsSeenOn f (t : Set P.N)) (hgt : IsSeenOn g (t : Set P.N)ᶜ)
    (hfg : mul f g ∈ stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation) :
    (L ⟨mul f g, hfg⟩).1 = mul (comap (partMap t) (L ⟨f, hf⟩).1) g +
      mul (twist 1 f) (comap (partMap tᶜ) (L ⟨g, hg⟩).1) := by
  classical
  have hn : n ≠ 0 := by cases h <;> omega
  exact formalImage_mul (V P) W.gaugeData W.propagator P.boundaryOrientation hn
    (three_le_arity_of_isBFOrSplitChernSimons h P)
    (hasBoundedWords_of_isBFOrSplitChernSimons h P _)
    P.isClopen_aPart (boundaryFacesAreSmooth_of_isSmoothOnTwoPoints (V P) rfl
      W.smooth_propagator P.isClopen_aPart _) t hf.1 hg.1
    (hasLowerOrders_of_mem_stateSpace (G := W.gaugeData) (η := W.propagator) hf)
    (hasLowerOrders_of_mem_stateSpace (G := W.gaugeData) (η := W.propagator) hg)
    hft hgt (hL ⟨f, hf⟩) (hL ⟨g, hg⟩) (hL ⟨_, hfg⟩)

omit hι' in
/-- **The part of a coboundary operator on one union squares to zero.** -/
theorem part_part_eq_zero (h : IsBFOrSplitChernSimons V S Z) (W : ResidualSpace P)
    {L : stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation →ₗ[LaurentSeries ℂ]
      stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation}
    (hL : ∀ F, IsFormalImage (W.omega (V P)) F.1 (L F).1) (hsq : L ∘ₗ L = 0)
    (hdeg : ∀ (m : ℤ) F, HasDegree m F.1 → HasDegree (m + 1) (L F).1)
    (t : TopologicalSpace.Clopens P.N)
    {f : List (boundarySpace n P.N ι P.aPart).Point → LaurentSeries ℂ}
    (hf : f ∈ stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation)
    (hft : IsSeenOn f (t : Set P.N))
    (hf' : comap (partMap t) (L ⟨f, hf⟩).1 ∈
      stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation) :
    comap (partMap t) (L ⟨_, hf'⟩).1 = 0 := by
  classical
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by cases h <;> omega)
  have ho := one_mem_stateSpace (n := n) (ι := ι) (aPart := P.aPart) (oN := P.boundaryOrientation)
  have ho' : IsSeenOn (one : List (boundarySpace n P.N ι P.aPart).Point → LaurentSeries ℂ)
      (t : Set P.N)ᶜ := fun pre post _ _ _ _ _ => by simp [one]
  have ho₀ : HasDegree 0 (one : List (boundarySpace n P.N ι P.aPart).Point → LaurentSeries ℂ) :=
    fun l hl => if_neg fun e => hl (by
      simp [List.length_eq_zero_iff.1 e, GradedSpace.listDegree])
  have ht : IsSeenOn f (((tᶜ : TopologicalSpace.Clopens P.N) : Set P.N))ᶜ := by simpa using hft
  set c := comap (partMap tᶜ) (L ⟨one, ho⟩).1
  have hcm := comap_partMap_mem_stateSpace tᶜ P.isClopen_aPart (L ⟨one, ho⟩).2
  have hct : IsSeenOn c (t : Set P.N)ᶜ := isSeenOn_comap_partMap tᶜ (L ⟨one, ho⟩).2.1
  have hcd : HasDegree 1 c := hasDegree_comap_partMap tᶜ (hdeg 0 ⟨one, ho⟩ ho₀)
  have hc₀ : c [] = 0 := hcd [] (by simp [GradedSpace.listDegree])
  set c' := comap (partMap tᶜ) (L ⟨c, hcm⟩).1
  have hc't : IsSeenOn c' (t : Set P.N)ᶜ := isSeenOn_comap_partMap tᶜ (L ⟨c, hcm⟩).2.1
  have hc'd : HasDegree 2 c' := hasDegree_comap_partMap tᶜ (hdeg 1 ⟨c, hcm⟩ hcd)
  have hcf := mul_mem_stateSpace hn P.isClopen_aPart hcm hf
  have hone : L ⟨f, hf⟩ = ⟨_, hcf⟩ + ⟨_, hf'⟩ := by
    have h1 := image_mul h W hL tᶜ ho hf ho' ht (mul_mem_stateSpace hn P.isClopen_aPart ho hf)
    have ho₁ : twist 1 (one : List (boundarySpace n P.N ι P.aPart).Point → LaurentSeries ℂ) =
        one := by
      rw [twist_of_hasDegree ho₀ 1]
      simp [koszulSign]
    simp only [compl_compl, ho₁, one_mul'] at h1
    exact Subtype.ext h1
  have h0 := congrArg L hone
  rw [show L (L ⟨f, hf⟩) = 0 from LinearMap.congr_fun hsq _, map_add] at h0
  funext l
  have h1 := congrFun (congrArg Subtype.val h0) (l.map (fieldPart t))
  have h2 : (L ⟨_, hcf⟩).1 (l.map (fieldPart t)) = 0 := by
    rw [image_mul h W hL tᶜ hcm hf hct ht hcf, Pi.add_apply,
      mul_map_fieldPart_eq_zero t hc't (hc'd [] (by simp [GradedSpace.listDegree])),
      mul_map_fieldPart_eq_zero t (fun pre post b I q α hα =>
        mul_eq_zero_of_right _ (hct pre post b I q α hα)) (mul_eq_zero_of_right _ hc₀), add_zero]
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, Submodule.coe_add, Pi.add_apply, h2,
    zero_add] at h1
  rw [comap_partMap, ← h1]
  rfl

omit hι' in
/-- **The boundary operator of a BF-like model is additive over unions of components**, if it is a
coboundary operator on states: on the products of states of two complementary unions it is the
differential of a tensor product. -/
theorem isTensorProductDifferential_omega (h : IsBFOrSplitChernSimons V S Z) (W : ResidualSpace P)
    (hΩ : IsCoboundaryOperator (W.omega (V P))
      (stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation)) :
    let H := supportedStates ι Empty P.aPart Empty.elim P.boundaryOrientation
    ∀ s, IsClopen s → ∃ (T₁ : Module.End _ (H s)) (T₂ : Module.End _ (H sᶜ)),
      IsTensorProductDifferential (W.omega (V P)) T₁ T₂ := by
  intro H u hu
  classical
  have hn : n ≠ 0 := by cases h <;> omega
  obtain ⟨L, hL, hsq, hdeg⟩ := hΩ
  set s : TopologicalSpace.Clopens P.N := ⟨u, hu⟩
  let part : ∀ t : TopologicalSpace.Clopens P.N,
      H (t : Set P.N) →ₗ[LaurentSeries ℂ] H (t : Set P.N) := fun t =>
    { toFun := fun f => ⟨comap (partMap t) (L ⟨f.1, f.2.1⟩).1,
        ⟨comap_partMap_mem_stateSpace t P.isClopen_aPart (L ⟨f.1, f.2.1⟩).2,
          isSeenOn_comap_partMap t (L ⟨f.1, f.2.1⟩).2.1⟩⟩
      map_add' := fun f g => Subtype.ext (funext fun l => by
        show comap (partMap t) (L (⟨f.1, f.2.1⟩ + ⟨g.1, g.2.1⟩)).1 l = _
        rw [map_add]
        simp [comap_partMap])
      map_smul' := fun c f => Subtype.ext (funext fun l => by
        show comap (partMap t) (L (c • ⟨f.1, f.2.1⟩)).1 l = _
        rw [map_smul]
        simp [comap_partMap]) }
  refine ⟨part s, part sᶜ, isTensorProductDifferential_of
    (LinearMap.ext fun f => Subtype.ext (part_part_eq_zero h W hL hsq hdeg s f.2.1 f.2.2 _))
    (LinearMap.ext fun g => Subtype.ext (part_part_eq_zero h W hL hsq hdeg sᶜ g.2.1 g.2.2 _))
    (fun m f hf => hasDegree_comap_partMap s (hdeg m ⟨f.1, f.2.1⟩ hf))
    (fun m g hg => hasDegree_comap_partMap sᶜ (hdeg m ⟨g.1, g.2.1⟩ hg)) hL
    (fun f hf g hg => mul_mem_stateSpace (Nat.one_le_iff_ne_zero.2 hn) P.isClopen_aPart hf.1 hg.1)
    fun p f g hf => ?_⟩
  rw [image_mul h W hL s f.2.1 g.2.1 f.2.2 g.2.2, twist_of_hasDegree hf, BVBFV.smul_mul',
    koszulSign, one_mul, Int.cast_smul_eq_zsmul]
  rfl

end QuantisationTheory.BVBFV.Union
