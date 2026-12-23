/-
Homology of a complement that is carried by the punctured neighbourhoods of a point.
-/
import Canon.TopManifold.Submanifold
import Canon.Lemmas.TopManifold.SubtypeChart
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris

/-!
# Homology carried by the punctured neighbourhoods of a point

Let `Z` and `V` be subsets of a space `X`, with `V` disjoint from `Z` in the applications, and
let `z` be a point of `X`.  The homology of `V` in degree `n` is *carried near `z` off `Z`* when
every subset of `V` that contains a punctured neighbourhood `N \ Z` of `z` maps onto the
homology of `V`.  For a locally flat submanifold `Z` of codimension two and `V` its complement
this says that the meridians of `Z` at `z` generate the first homology of the complement.

The main result is that this property does not depend on the point: if `Z` has flat charts and
is connected, and the homology of `V` is carried near one point of `Z`, then it is carried near
every point of `Z`.  The reason is that in a flat chart all the points of the model plane in a
ball are equivalent: scaling the ball towards one of them is a deformation of the complement of
the plane in the ball into any given neighbourhood of that point.

## Main definitions

* `SingularHomology.IsCarriedNear M n Z V z`: every subset of `V` that contains a punctured
  neighbourhood of `z` off `Z` maps onto the homology of `V` in degree `n`.

## Main results

* `SingularHomology.surjective_subspaceHomologyIncl_ball_diff`: in a normed space, every
  punctured neighbourhood of a point of a linear subspace `P` in a ball carries the homology of
  the complement of `P` in the ball.
* `SingularHomology.exists_isOpen_forall_isCarriedNear`: near a point with a flat chart, the
  property holds at all points of `Z` or at none.
* `SingularHomology.isCarriedNear_of_isPreconnected`: propagation along a connected flat subset.
* `SingularHomology.IsCarriedNear.map`: transport along a continuous map.
-/

open Set Topology CategoryTheory AlgebraicTopology

namespace SingularHomology

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R)

section Maps

/-- The map induced on homology by a composite is surjective when the maps induced by the two
factors are. -/
theorem surjective_homology_comp {A B C : TopCat.{0}} (f : A ⟶ B) (g : B ⟶ C) (n : ℕ)
    (hf : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map f).hom)
    (hg : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map g).hom) :
    Function.Surjective
      (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map (f ≫ g)).hom := by
  rw [Functor.map_comp, ModuleCat.hom_comp]
  exact hg.comp hf

/-- In a commutative square of spaces `i ≫ v = j ≫ i'`, the map `i` is surjective on homology
when `j` and `i'` are and `v` is injective on homology. -/
theorem surjective_homology_of_comp_eq {A A' B B' : TopCat.{0}} (i : A ⟶ B) (j : A ⟶ A')
    (i' : A' ⟶ B') (v : B ⟶ B') (w : i ≫ v = j ≫ i') (n : ℕ)
    (hj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map j).hom)
    (hi' : Function.Surjective
      (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map i').hom)
    (hv : Function.Injective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map v).hom) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map i).hom := by
  intro x
  obtain ⟨a, ha⟩ := surjective_homology_comp M j i' n hj hi'
    ((((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map v).hom x)
  refine ⟨a, hv ?_⟩
  rw [← ha, ← w, Functor.map_comp, ModuleCat.hom_comp]
  rfl

/-- In a commutative square of spaces `u ≫ i = i' ≫ v`, the map `i` is surjective on homology
when `i'` and `v` are. -/
theorem surjective_homology_of_eq_comp {A A' B B' : TopCat.{0}} (i : A ⟶ B) (i' : A' ⟶ B')
    (u : A' ⟶ A) (v : B' ⟶ B) (w : u ≫ i = i' ≫ v) (n : ℕ)
    (hi' : Function.Surjective
      (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map i').hom)
    (hv : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map v).hom) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map i).hom := by
  intro x
  obtain ⟨a, ha⟩ := surjective_homology_comp M i' v n hi' hv x
  refine ⟨(((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map u).hom a, ?_⟩
  rw [← ha, ← w, Functor.map_comp, ModuleCat.hom_comp]
  rfl

/-- A homeomorphism induces a bijection on homology. -/
theorem bijective_homology_of_homeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (n : ℕ) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map
      (TopCat.ofHom (e : C(A, B)))).hom :=
  (singularHomologyLinearEquivOfHomeomorph M n e).bijective

/-- A map with a left inverse up to homotopy induces a surjection on homology: if `i ∘ ρ` is
homotopic to the identity, then `i` is surjective on homology. -/
theorem surjective_homology_of_homotopic {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (i : C(A, B)) (ρ : C(B, A)) (h : (i.comp ρ).Homotopic (ContinuousMap.id B)) (n : ℕ) :
    Function.Surjective
      (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map (TopCat.ofHom i)).hom := by
  intro x
  refine ⟨(((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map (TopCat.ofHom ρ)).hom x, ?_⟩
  have e : ((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map (TopCat.ofHom ρ) ≫
      ((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map (TopCat.ofHom i) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact singularHomologyFunctor_map_eq_of_homotopic M n h
  have h' := congrArg (fun φ => ModuleCat.Hom.hom φ x) e
  simpa using h'

end Maps

section Incl

variable {X : Type} [TopologicalSpace X]

/-- If the homology of `A` maps onto that of `C`, so does the homology of every subset between
`A` and `C`. -/
theorem surjective_subspaceHomologyIncl_of_subset {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (n : ℕ) (h : Function.Surjective (subspaceHomologyIncl M (hAB.trans hBC) n)) :
    Function.Surjective (subspaceHomologyIncl M hBC n) := fun x => by
  obtain ⟨a, rfl⟩ := h x
  exact ⟨subspaceHomologyIncl M hAB n a, subspaceHomologyIncl_incl M hAB hBC n a⟩

/-- If the homology of `A` maps onto that of `B` and the homology of `B` onto that of `C`, then
the homology of `A` maps onto that of `C`. -/
theorem surjective_subspaceHomologyIncl_trans {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (n : ℕ) (h₁ : Function.Surjective (subspaceHomologyIncl M hAB n))
    (h₂ : Function.Surjective (subspaceHomologyIncl M hBC n)) :
    Function.Surjective (subspaceHomologyIncl M (hAB.trans hBC) n) := fun x => by
  obtain ⟨b, rfl⟩ := h₂ x
  obtain ⟨a, rfl⟩ := h₁ b
  exact ⟨a, (subspaceHomologyIncl_incl M hAB hBC n a).symm⟩

/-- A chart carries surjectivity on the homology of subsets of its domain back from its image:
if the homology of `Φ '' A` maps onto that of `Φ '' B`, then the homology of `A` maps onto that
of `B`. -/
theorem surjective_subspaceHomologyIncl_of_image {Y : Type} [TopologicalSpace Y]
    (Φ : OpenPartialHomeomorph X Y) {A B : Set X} (hAB : A ⊆ B) (hB : B ⊆ Φ.source) (n : ℕ)
    (h : Function.Surjective (subspaceHomologyIncl M (image_mono hAB : Φ '' A ⊆ Φ '' B) n)) :
    Function.Surjective (subspaceHomologyIncl M hAB n) := by
  let eA : ↥A ≃ₜ ↥(Φ '' A) := Φ.homeomorphOfImageSubsetSource (hAB.trans hB) rfl
  let eB : ↥B ≃ₜ ↥(Φ '' B) := Φ.homeomorphOfImageSubsetSource hB rfl
  rw [subspaceHomologyIncl_eq] at h ⊢
  refine surjective_homology_of_eq_comp M (subspaceInclusion hAB)
    (subspaceInclusion (image_mono hAB : Φ '' A ⊆ Φ '' B))
    (TopCat.ofHom (eA.symm : C(↥(Φ '' A), ↥A)))
    (TopCat.ofHom (eB.symm : C(↥(Φ '' B), ↥B))) ?_ n h
    (bijective_homology_of_homeomorph M eB.symm n).2
  ext y
  obtain ⟨x, hx, hxy⟩ := y.2
  have h1 : ((eA.symm y : ↥A) : X) = x := by
    have : eA ⟨x, hx⟩ = y := Subtype.ext hxy
    rw [← this, Homeomorph.symm_apply_apply]
  have h2 : ((eB.symm ⟨(y : Y), image_mono hAB y.2⟩ : ↥B) : X) = x := by
    have : eB ⟨x, hAB hx⟩ = ⟨(y : Y), image_mono hAB y.2⟩ := Subtype.ext hxy
    rw [← this, Homeomorph.symm_apply_apply]
  exact h1.trans h2.symm

end Incl

section Model

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Punctured neighbourhoods in a ball.**  Let `P` be a subset of a normed space that is
invariant under the scalings centred at its points, for instance a linear subspace, and let `p'`
be a point of `P` in a ball.  Every subset of the complement of `P` in the ball that contains
the trace of a neighbourhood of `p'` maps onto the homology of the complement of `P` in the
ball: scaling the ball towards `p'` deforms it into the neighbourhood. -/
theorem surjective_subspaceHomologyIncl_ball_diff {P : Set F}
    (hP : ∀ p ∈ P, ∀ (y : F) (c : ℝ), c ≠ 0 → (p + c • (y - p) ∈ P ↔ y ∈ P))
    {p p' : F} {ε : ℝ} (hp' : p' ∈ Metric.ball p ε) (hp'P : p' ∈ P) {A B : Set F}
    (hB : B = Metric.ball p ε \ P) (hAB : A ⊆ B) (hN : ∃ N ∈ 𝓝 p', N ∩ B ⊆ A) (n : ℕ) :
    Function.Surjective (subspaceHomologyIncl M hAB n) := by
  subst hB
  obtain ⟨N, hN, hNA⟩ := hN
  obtain ⟨ε', hε', hball⟩ := Metric.mem_nhds_iff.1 hN
  have hε : 0 < ε := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hp')
  -- the scaling factor
  set μ : ℝ := min ε' ε / (2 * ε) with hμ
  have hμ0 : 0 < μ := div_pos (lt_min hε' hε) (by positivity)
  have hμ1 : μ ≤ 1 / 2 := by
    rw [hμ, div_le_iff₀ (by positivity)]
    have := min_le_right ε' ε
    linarith
  have hμε : μ * (2 * ε) ≤ ε' := by
    rw [hμ, div_mul_cancel₀ _ (by positivity : (2 * ε) ≠ 0)]
    exact min_le_left _ _
  -- the scaled points stay in the punctured ball
  have hmem : ∀ y ∈ Metric.ball p ε \ P, ∀ c : ℝ, 0 < c → c ≤ 1 →
      p' + c • (y - p') ∈ Metric.ball p ε \ P := by
    rintro y ⟨hy, hyP⟩ c hc hc1
    refine ⟨?_, fun h => hyP ((hP p' hp'P y c hc.ne').1 h)⟩
    have e : p' + c • (y - p') = (1 - c) • p' + c • y := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [e]
    exact (convex_ball p ε) hp' hy (by linarith) hc.le (by ring)
  have hρ : ∀ y ∈ Metric.ball p ε \ P, p' + μ • (y - p') ∈ A := by
    intro y hy
    refine hNA ⟨hball ?_, hmem y hy μ hμ0 (by linarith)⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hμ0]
    have h1 : ‖y - p'‖ < 2 * ε := by
      have h2 : dist y p' ≤ dist y p + dist p p' := dist_triangle _ _ _
      have h3 : dist y p < ε := Metric.mem_ball.1 hy.1
      have h4 : dist p p' < ε := by
        rw [dist_comm]
        exact Metric.mem_ball.1 hp'
      rw [← dist_eq_norm]
      linarith
    calc μ * ‖y - p'‖ < μ * (2 * ε) := mul_lt_mul_of_pos_left h1 hμ0
      _ ≤ ε' := hμε
  let ρ : C(↥(Metric.ball p ε \ P), ↥A) :=
    ⟨fun y => ⟨p' + μ • ((y : F) - p'), hρ y y.2⟩, by fun_prop⟩
  have hc01 : ∀ t : unitInterval, 0 < 1 - (t : ℝ) * (1 - μ) ∧ 1 - (t : ℝ) * (1 - μ) ≤ 1 := by
    intro t
    have h0 := t.2.1
    have h1 := t.2.2
    constructor <;> nlinarith
  rw [subspaceHomologyIncl_eq]
  refine surjective_homology_of_homotopic M (ContinuousMap.inclusion hAB) ρ
    (ContinuousMap.Homotopic.symm ⟨?_⟩) n
  exact
    { toFun := fun q => ⟨p' + (1 - (q.1 : ℝ) * (1 - μ)) • ((q.2 : F) - p'),
        hmem q.2 q.2.2 _ (hc01 q.1).1 (hc01 q.1).2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun y => Subtype.ext (by simp)
      map_one_left := fun y => Subtype.ext
        (show p' + (1 - ((1 : unitInterval) : ℝ) * (1 - μ)) • ((y : F) - p') =
          p' + μ • ((y : F) - p') by simp) }

end Model

section CarriedNear

variable {X : Type} [TopologicalSpace X]

/-- The homology of `V` in degree `n` is carried near `z` off `Z`: every subset of `V` that
contains a punctured neighbourhood `N \ Z` of `z` maps onto the homology of `V`. -/
def IsCarriedNear (n : ℕ) (Z V : Set X) (z : X) : Prop :=
  ∀ A : Set X, (∃ N ∈ 𝓝 z, N \ Z ⊆ A) → ∀ h : A ⊆ V,
    Function.Surjective (subspaceHomologyIncl M h n)

variable {M}

/-- **Transport along a continuous map.**  Let `f : X' → X` be a continuous map that carries
`V'` into `V`, surjectively on homology, and the complement of `Z'` into the complement of `Z`.
If the homology of `V'` is carried near `x` off `Z'` and `V'` contains a punctured neighbourhood
of `x`, then the homology of `V` is carried near `f x` off `Z`. -/
theorem IsCarriedNear.map {X' : Type} [TopologicalSpace X'] {n : ℕ} (f : C(X', X))
    {Z' V' : Set X'} {Z V : Set X} {x : X'} (h : IsCarriedNear M n Z' V' x)
    (hN : ∃ N ∈ 𝓝 x, N \ Z' ⊆ V') (hZ : f ⁻¹' Z ⊆ Z') (hV : Set.MapsTo f V' V)
    (hs : Function.Surjective (subspaceHomologyMap M f hV n)) :
    IsCarriedNear M n Z V (f x) := by
  rintro A ⟨N, hN', hNA⟩ hAV
  obtain ⟨N₀, hN₀, hN₀V⟩ := hN
  have hA' : V' ∩ f ⁻¹' A ⊆ V' := inter_subset_left
  have h1 : Function.Surjective (subspaceHomologyIncl M hA' n) :=
    h (V' ∩ f ⁻¹' A) ⟨N₀ ∩ f ⁻¹' N, Filter.inter_mem hN₀ (f.continuous.continuousAt hN'),
      fun y hy => ⟨hN₀V ⟨hy.1.1, hy.2⟩, hNA ⟨hy.1.2, fun hZ' => hy.2 (hZ hZ')⟩⟩⟩ hA'
  have hfA : Set.MapsTo f (V' ∩ f ⁻¹' A) A := fun y hy => hy.2
  intro v
  obtain ⟨v', rfl⟩ := hs v
  obtain ⟨a, rfl⟩ := h1 v'
  exact ⟨subspaceHomologyMap M f hfA n a, (subspaceHomologyMap_incl M f hA' hAV hfA hV n a).symm⟩

/-- The coordinate plane is invariant under the scalings centred at its points. -/
theorem add_smul_sub_mem_coordPlane_iff {m k : ℕ} {p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ TopManifold.coordPlane m k) (y : EuclideanSpace ℝ (Fin m)) {c : ℝ} (hc : c ≠ 0) :
    p + c • (y - p) ∈ TopManifold.coordPlane m k ↔ y ∈ TopManifold.coordPlane m k := by
  have key : ∀ i : Fin m, k ≤ (i : ℕ) → (p + c • (y - p)) i = c * y i := by
    intro i hi
    simp [hp i hi]
  constructor
  · intro h i hi
    have := h i hi
    rw [key i hi] at this
    exact (mul_eq_zero.1 this).resolve_left hc
  · intro h i hi
    rw [key i hi, h i hi, mul_zero]

/-- **Near a point with a flat chart the property holds at all points or at none.**  Let `z` be
a point with a flat chart for `Z`, and let `W` be an open neighbourhood of `z` with
`W \ Z ⊆ V`.  Then `z` has an open neighbourhood `O` such that, if the homology of `V` is
carried near one point of `O ∩ Z`, it is carried near every point of `O ∩ Z`. -/
theorem exists_isOpen_forall_isCarriedNear {m k : ℕ} {Z V W : Set X} {z : X}
    (hflat : TopManifold.HasFlatChartAt m k Z z) (hW : IsOpen W) (hzW : z ∈ W)
    (hWV : W \ Z ⊆ V) (n : ℕ) :
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ ∀ z₁ ∈ O ∩ Z, ∀ z₂ ∈ O ∩ Z,
      IsCarriedNear M n Z V z₁ → IsCarriedNear M n Z V z₂ := by
  obtain ⟨Φ, hzΦ, hΦ⟩ := hflat
  have hopen : IsOpen (Φ.target ∩ Φ.symm ⁻¹' W) := Φ.isOpen_inter_preimage_symm hW
  have hmem : Φ z ∈ Φ.target ∩ Φ.symm ⁻¹' W :=
    ⟨Φ.map_source hzΦ, by rwa [mem_preimage, Φ.left_inv hzΦ]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  have hO : IsOpen (Φ.source ∩ Φ ⁻¹' Metric.ball (Φ z) ε) :=
    Φ.isOpen_inter_preimage Metric.isOpen_ball
  have hBV : (Φ.source ∩ Φ ⁻¹' Metric.ball (Φ z) ε) \ Z ⊆ V := by
    rintro x ⟨⟨hx, hxT⟩, hxZ⟩
    refine hWV ⟨?_, hxZ⟩
    have := (hball hxT).2
    rwa [mem_preimage, Φ.left_inv hx] at this
  have hBsrc : (Φ.source ∩ Φ ⁻¹' Metric.ball (Φ z) ε) \ Z ⊆ Φ.source := fun x hx => hx.1.1
  have hΦB : Φ '' ((Φ.source ∩ Φ ⁻¹' Metric.ball (Φ z) ε) \ Z) =
      Metric.ball (Φ z) ε \ TopManifold.coordPlane m k := by
    ext y
    constructor
    · rintro ⟨x, ⟨⟨hx, hxT⟩, hxZ⟩, rfl⟩
      exact ⟨hxT, fun h => hxZ ((TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ hx).2 h)⟩
    · rintro ⟨hyT, hyP⟩
      have hy : y ∈ Φ.target := (hball hyT).1
      refine ⟨Φ.symm y, ⟨⟨Φ.map_target hy, ?_⟩, fun h => hyP ?_⟩, Φ.right_inv hy⟩
      · rwa [mem_preimage, Φ.right_inv hy]
      · have := (TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target hy)).1 h
        rwa [Φ.right_inv hy] at this
  refine ⟨Φ.source ∩ Φ ⁻¹' Metric.ball (Φ z) ε, hO, ⟨hzΦ, Metric.mem_ball_self hε⟩, ?_⟩
  rintro z₁ ⟨hz₁O, -⟩ z₂ ⟨hz₂O, hz₂Z⟩ h₁
  -- the punctured chart ball carries the homology of `V`
  have hB : Function.Surjective (subspaceHomologyIncl M hBV n) :=
    h₁ _ ⟨_, hO.mem_nhds hz₁O, subset_rfl⟩ hBV
  -- and every punctured neighbourhood of `z₂` carries the homology of the punctured chart ball
  rintro A ⟨N, hN, hNA⟩ hAV
  have hAB : A ∩ ((Φ.source ∩ Φ ⁻¹' Metric.ball (Φ z) ε) \ Z) ⊆
      (Φ.source ∩ Φ ⁻¹' Metric.ball (Φ z) ε) \ Z := inter_subset_right
  have key : Function.Surjective (subspaceHomologyIncl M hAB n) := by
    refine surjective_subspaceHomologyIncl_of_image M Φ hAB hBsrc n ?_
    refine surjective_subspaceHomologyIncl_ball_diff M
      (fun p hp y c hc => add_smul_sub_mem_coordPlane_iff hp y hc) hz₂O.2
      ((TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ hz₂O.1).1 hz₂Z) hΦB (image_mono hAB)
      ⟨Φ.symm ⁻¹' N, ?_, ?_⟩ n
    · have hc : ContinuousAt Φ.symm (Φ z₂) := Φ.continuousAt_symm (Φ.map_source hz₂O.1)
      refine hc.preimage_mem_nhds ?_
      rwa [Φ.left_inv hz₂O.1]
    · rintro y ⟨hyN, x, hx, rfl⟩
      have hxN : x ∈ N := by
        rwa [mem_preimage, Φ.left_inv hx.1.1] at hyN
      exact ⟨x, ⟨hNA ⟨hxN, hx.2⟩, hx⟩, rfl⟩
  exact surjective_subspaceHomologyIncl_of_subset M inter_subset_left hAV n
    (surjective_subspaceHomologyIncl_trans M hAB hBV n key hB)

/-- **Propagation along a connected flat subset.**  Let `W` be an open set with `W \ Z ⊆ V`
such that `Z ∩ W` is connected and `Z` has a flat chart at each of its points in `W`.  If the
homology of `V` is carried near one point of `Z ∩ W`, it is carried near every point of
`Z ∩ W`. -/
theorem isCarriedNear_of_isPreconnected {m k : ℕ} {Z V W : Set X}
    (hconn : IsPreconnected (Z ∩ W)) (hW : IsOpen W) (hWV : W \ Z ⊆ V)
    (hflat : ∀ z ∈ Z ∩ W, TopManifold.HasFlatChartAt m k Z z) {n : ℕ} {z₀ : X}
    (hz₀ : z₀ ∈ Z ∩ W) (h₀ : IsCarriedNear M n Z V z₀) {z : X} (hz : z ∈ Z ∩ W) :
    IsCarriedNear M n Z V z := by
  by_contra hnot
  choose! O hO hzO hOO using fun z (hz : z ∈ Z ∩ W) =>
    exists_isOpen_forall_isCarriedNear (M := M) (hflat z hz) hW hz.2 hWV n
  have hu : IsOpen (⋃ x ∈ {x | x ∈ Z ∩ W ∧ IsCarriedNear M n Z V x}, O x) :=
    isOpen_biUnion fun x hx => hO x hx.1
  have hv : IsOpen (⋃ x ∈ {x | x ∈ Z ∩ W ∧ ¬IsCarriedNear M n Z V x}, O x) :=
    isOpen_biUnion fun x hx => hO x hx.1
  have hcov : Z ∩ W ⊆ (⋃ x ∈ {x | x ∈ Z ∩ W ∧ IsCarriedNear M n Z V x}, O x) ∪
      ⋃ x ∈ {x | x ∈ Z ∩ W ∧ ¬IsCarriedNear M n Z V x}, O x := by
    intro x hx
    by_cases hc : IsCarriedNear M n Z V x
    · exact Or.inl (mem_biUnion (show x ∈ {x | x ∈ Z ∩ W ∧ IsCarriedNear M n Z V x} from
        ⟨hx, hc⟩) (hzO x hx))
    · exact Or.inr (mem_biUnion (show x ∈ {x | x ∈ Z ∩ W ∧ ¬IsCarriedNear M n Z V x} from
        ⟨hx, hc⟩) (hzO x hx))
  obtain ⟨y, hy, hyu, hyv⟩ := hconn _ _ hu hv hcov
    ⟨z₀, hz₀, mem_biUnion (show z₀ ∈ {x | x ∈ Z ∩ W ∧ IsCarriedNear M n Z V x} from
      ⟨hz₀, h₀⟩) (hzO z₀ hz₀)⟩
    ⟨z, hz, mem_biUnion (show z ∈ {x | x ∈ Z ∩ W ∧ ¬IsCarriedNear M n Z V x} from
      ⟨hz, hnot⟩) (hzO z hz)⟩
  obtain ⟨x₁, ⟨hx₁, hc₁⟩, hy₁⟩ := mem_iUnion₂.1 hyu
  obtain ⟨x₂, ⟨hx₂, hc₂⟩, hy₂⟩ := mem_iUnion₂.1 hyv
  have hyc : IsCarriedNear M n Z V y :=
    hOO x₁ hx₁ x₁ ⟨hzO x₁ hx₁, hx₁.1⟩ y ⟨hy₁, hy.1⟩ hc₁
  exact hc₂ (hOO x₂ hx₂ y ⟨hy₂, hy.1⟩ x₂ ⟨hzO x₂ hx₂, hx₂.1⟩ hyc)

end CarriedNear

end SingularHomology
