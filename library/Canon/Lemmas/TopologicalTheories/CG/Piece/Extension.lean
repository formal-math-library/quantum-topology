/-
Character sums on the cycles of a branched piece.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CharacterValues
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.PlaneSequence
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.TraceComplement
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# Character sums on the cycles of a branched piece

Let a finite commutative group act on a space, let `U` be an invariant open set and let `t` fix
finitely many flat planes and points of `U`.  A closed cochain on `U` defines at each character `χ`
a functional on `H₂(U)` on which `t` acts by `χ(t)⁻¹`.  A point can be left out, a plane costs a
factor `t² - 1`, and a factor `(t - 1)²` brings the rest into a smaller set `V`; so if `χ(t)² ≠ 1`
the character sums vanish on the cycles of `U` as soon as they vanish on those of `V`.

## Main results

* `FarTopology.CG.sum_character_eq_zero_of_sheets`: the character sums.
* `FarTopology.CG.exists_sub_one_sub_one_mem_range_trace`: the factor `(t - 1)²` over a trace.
-/

open CategoryTheory AlgebraicTopology SingularHomology Set Topology Metric TopManifold
open Finsupp (linearCombination)
open scoped unitInterval

noncomputable section

namespace FarTopology.CG

section Point

variable {Y : Type} [TopologicalSpace Y]

/-- **A point can be left out.**  At a point with a chart in `ℝ⁴` the complement of the point
carries the homology of degree two of an open set. -/
theorem surjective_incl_sdiff_point [T2Space Y] {A : Set Y} (hA : IsOpen A) {x : Y} (hx : x ∈ A)
    (e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 4))) (hxe : x ∈ e.source) :
    Function.Surjective (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) (sdiff_subset : A \ {x} ⊆ A) 2)
        := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hA) (e x)
    ⟨e.map_source hxe, show e.symm (e x) ∈ A by rwa [e.left_inv hxe]⟩
  have hsub : ball (e x) r ⊆ e.symm.source := fun v hv => (hball hv).1
  set B : Set Y := e.symm '' ball (e x) r with hB
  have hxB : x ∈ B := ⟨e x, mem_ball_self hr, e.left_inv hxe⟩
  have hBA : B ⊆ A := image_subset_iff.2 fun v hv => (hball hv).2
  have sq : IsCoverSquare (B \ {x}) (A \ {x}) B A := by
    refine ⟨hA.sdiff isClosed_singleton, e.symm.isOpen_image_of_subset_source isOpen_ball hsub,
        ?_, ?_⟩
    · ext y
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hBA h.1, h.2⟩, h.1⟩⟩
    · ext y
      refine ⟨fun h => h.elim (·.1) (hBA ·), fun h => ?_⟩
      by_cases hy : y = x
      · exact Or.inr (hy ▸ hxB)
      · exact Or.inl ⟨h, hy⟩
  have : ContractibleSpace ↥(ball (e x) r) :=
    (convex_ball _ _).contractibleSpace ⟨e x, mem_ball_self hr⟩
  have : ContractibleSpace ↥B :=
    (e.symm.homeomorphOfImageSubsetSource hsub rfl).symm.contractibleSpace
  have hB₂ : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ) B 2) :=
    subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ ℤ) two_ne_zero ↥B
  let c : EuclideanSpace ℝ (Fin 4) → Y := fun v => e.symm (OpenPartialHomeomorph.univBall (e x) r v)
  have hc : IsOpenEmbedding c := by
    refine (e.symm.isOpenEmbedding_restrict.comp ?_ : IsOpenEmbedding
      ((e.symm.source.domRestrict e.symm) ∘ fun v => ⟨OpenPartialHomeomorph.univBall (e x) r v, hsub
        ((OpenPartialHomeomorph.univBall_target (e x) hr).subset
          ((OpenPartialHomeomorph.univBall (e x) r).map_source (by simp)))⟩))
    refine IsOpenEmbedding.of_comp _ e.symm.open_source.isOpenEmbedding_subtypeVal ?_
    exact (OpenPartialHomeomorph.univBall (e x) r).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ _)
  have hc0 : c 0 = x := by
    show e.symm _ = x
    rw [OpenPartialHomeomorph.univBall_apply_zero, e.left_inv hxe]
  have hcB : range c = B := by
    rw [show c = e.symm ∘ OpenPartialHomeomorph.univBall (e x) r from rfl, range_comp,
      ← image_univ, ← OpenPartialHomeomorph.univBall_source (e x) r,
      (OpenPartialHomeomorph.univBall (e x) r).image_source_eq_target,
      OpenPartialHomeomorph.univBall_target (e x) hr]
  have hB₁ : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ) (B \ {x}) 1) := by
    obtain ⟨h⟩ := Metric.nonempty_homotopyEquiv_compl_zero_sphere
      (F := EuclideanSpace ℝ (Fin 4))
    have := subsingleton_singularHomology_sphere (M := (ModuleCat.of ℤ ℤ)) (d := 3) one_ne_zero
        (by norm_num)
    have := (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) 1 h).toEquiv.subsingleton
    have hset : c '' ({0}ᶜ : Set _) = B \ {x} := by
      rw [image_compl_eq_range_sdiff_image hc.injective, hcB, image_singleton, hc0]
    exact (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ ℤ) 1
      ((hc.isEmbedding.homeomorphImage _).trans
        (Homeomorph.setCongr hset))).symm.toEquiv.subsingleton
  intro z
  obtain ⟨u, v, huv⟩ := (sq.bd_eq_zero_iff (ModuleCat.of ℤ ℤ) 1 z).1 (Subsingleton.elim _ _)
  exact ⟨u, by rw [← huv, Subsingleton.elim v 0, map_zero, sub_zero]⟩

end Point

section Plane

variable {X : Type} [TopologicalSpace X] {f : ℝ × ℝ → X}

/-- **A plane costs a factor.**  If a homeomorphism keeps a flat plane, its square minus one
moves every class of degree two into the image of the complement of the plane. -/
theorem exists_sq_sub_one_mem_range (hf : IsClosedEmbedding f)
    (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q)) (τ : X ≃ₜ X)
    (hτ : ∀ x, τ x ∈ range f ↔ x ∈ range f)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :
    let T := shiftHom (τ : C(X, X)) 2
    ∃ u, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (complIncl f))).hom u = T (T x) - x := by
  intro T
  obtain ⟨-, -, ⟨φ, hφ⟩, -⟩ := exists_meridian_sequence hf hflat
  let T' := shiftHom (τ.symm : C(X, X)) 2
  have hcancel : ∀ (ψ : X ≃ₜ X) y,
      shiftHom (ψ.symm : C(X, X)) 2 (shiftHom (ψ : C(X, X)) 2 y) = y := fun ψ y => by
    have h := congrArg (fun g => (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of
        ℤ ℤ)).map g).hom y)
      (show TopCat.ofHom (ψ : C(X, X)) ≫ TopCat.ofHom (ψ.symm : C(X, X)) = 𝟙 (TopCat.of X) from
        TopCat.hom_ext (ContinuousMap.ext ψ.symm_apply_apply))
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h
    exact h
  have hker : ∀ (ψ : X ≃ₜ X), (∀ y, ψ y ∈ range f ↔ y ∈ range f) →
      ∀ y, φ y = 0 → φ (shiftHom (ψ : C(X, X)) 2 y) = 0 := fun ψ hψ y hy => by
    obtain ⟨u, rfl⟩ := (hφ y).1 hy
    let ψ' : C(↥(range f)ᶜ, ↥(range f)ᶜ) :=
      ⟨fun p => ⟨ψ p, fun h => p.2 ((hψ p).1 h)⟩, by fun_prop⟩
    refine (hφ _).2 ⟨(((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ψ')).hom u, ?_⟩
    have h := congrArg (fun g => (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of
        ℤ ℤ)).map g).hom u)
      (show TopCat.ofHom ψ' ≫ TopCat.ofHom (complIncl f) =
        TopCat.ofHom (complIncl f) ≫ TopCat.ofHom (ψ : C(X, X)) from rfl)
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic φ.range
  by_cases ha0 : a = 0
  · refine (hφ _).1 ?_
    have h : φ (T (T x) - x) ∈ φ.range := ⟨_, rfl⟩
    rw [ha, ha0, AddSubgroup.mem_closure_singleton] at h
    obtain ⟨n, hn⟩ := h
    rw [← hn, zsmul_zero]
  obtain ⟨x₀, hx₀⟩ : a ∈ φ.range := ha ▸ AddSubgroup.mem_closure_singleton_self a
  have hscale : ∀ (ψ : X ≃ₜ X), (∀ y, ψ y ∈ range f ↔ y ∈ range f) →
      ∃ l : ℤ, ∀ y, φ (shiftHom (ψ : C(X, X)) 2 y) = l * φ y := fun ψ hψ => by
    obtain ⟨l, hl⟩ : ∃ l : ℤ, l • a = φ (shiftHom (ψ : C(X, X)) 2 x₀) :=
      AddSubgroup.mem_closure_singleton.1 (ha ▸ ⟨_, rfl⟩)
    refine ⟨l, fun y => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i : ℤ, i • a = φ y := AddSubgroup.mem_closure_singleton.1 (ha ▸ ⟨_, rfl⟩)
    have h := hker ψ hψ (y - i • x₀) (by rw [map_sub, map_zsmul, hx₀, hi, sub_self])
    rw [map_sub, map_zsmul, map_sub, map_zsmul, sub_eq_zero, ← hl] at h
    rw [h, ← hi, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨l, hl⟩ := hscale τ hτ
  obtain ⟨l', hl'⟩ := hscale τ.symm fun y => by rw [← hτ, τ.apply_symm_apply]
  have hll : l' * l = 1 := mul_right_cancel₀ ha0 (by
    have h := hl' (T x₀)
    rw [hcancel, hl, hx₀] at h
    linear_combination -h)
  refine (hφ _).1 ?_
  rw [map_sub, hl, hl]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hll with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> ring

end Plane

section Sums

variable {Y : Type} [TopologicalSpace Y] {H : Type} [CommGroup H] [Fintype H] [MulAction H Y]
  [ContinuousConstSMul H Y]

/-- The image of a chain under an element of the group. -/
local notation:max "translate" g:max k:max =>
  singularChainPush k ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y))

/-- The map of a group element on the homology of degree two of a subset that it keeps. -/
abbrev smulHom (g : H) {A : Set Y} (h : MapsTo (g • ·) A A) :
    subspaceHomology (ModuleCat.of ℤ ℤ) A 2 →ₗ[ℤ] subspaceHomology (ModuleCat.of ℤ ℤ) A 2 :=
  subspaceHomologyMap (ModuleCat.of ℤ ℤ) ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y)) h 2

/-- The finitely supported chain on the space of a chain of a subset. -/
abbrev chainsOn (A : Set Y) (k : ℕ) :
    (singularChainComplexB ℤ ↥A).X k →+ singularChain Y k :=
  (singularChainPush k (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, Y))).toAddMonoidHom.comp
    (finiteChain ↥A k)

/-- The chains of a subset are natural. -/
theorem chainsOn_chainPush {A B : Set Y} (φ : C(Y, Y)) (h : MapsTo φ A B) (k : ℕ)
    (x : (singularChainComplexB ℤ ↥A).X k) :
    chainsOn B k (chainPush (restrictPair φ h) k x) =
      singularChainPush k φ (chainsOn A k x) := by
  show singularChainPush k _ (finiteChain ↥B k (chainPush (restrictPair φ h) k x)) =
    singularChainPush k φ (singularChainPush k _ (finiteChain ↥A k x))
  rw [← singularChainPush_finiteChain, ← singularChainPush_comp, ← singularChainPush_comp]
  rfl

/-- The chains of a subset of a subset. -/
theorem chainsOn_incl {A B : Set Y} (h : A ⊆ B) (k : ℕ)
    (x : (singularChainComplexB ℤ ↥A).X k) :
    chainsOn B k (chainPush (restrictPair (ContinuousMap.id Y) h) k x) = chainsOn A k x := by
  show singularChainPush k _ (finiteChain ↥B k (chainPush _ k x)) =
    singularChainPush k _ (finiteChain ↥A k x)
  rw [← singularChainPush_finiteChain, ← singularChainPush_comp]
  rfl

/-- The chains on a part lie in the part. -/
theorem chainsOn_mem (A : Set Y) (k : ℕ) (x : (singularChainComplexB ℤ ↥A).X k) :
    chainsOn A k x ∈ singularChainsIn Y A k := by
  rw [singularChainsIn_eq_range_singularChainPush]
  exact ⟨finiteChain ↥A k x, rfl⟩

/-- Reading chains of a part in the space commutes with the boundary. -/
theorem singularChainBoundary_chainsOn (A : Set Y) (k : ℕ)
    (x : (singularChainComplexB ℤ ↥A).X (k + 1)) :
    singularChainBoundary Y (k + 1) (chainsOn A (k + 1) x) = chainsOn A k (chainD ↥A k x) := by
  exact (singularChainBoundary_singularChainPush (k + 1) _ _).trans
    (congrArg (singularChainPush k _) (singularChainBoundary_finiteChain k x))

/-- A cycle carried by a part comes from a cycle of the part. -/
theorem exists_chainsOn_eq {A : Set Y} {z : singularChain Y 2}
    (hz : z ∈ singularChainsIn Y A 2) (hzb : singularChainBoundary Y 2 z = 0) :
    ∃ c : (chainD ↥A 1).ker, chainsOn A 2 c.1 = z := by
  rw [singularChainsIn_eq_range_singularChainPush] at hz
  obtain ⟨c₁, rfl⟩ := hz
  obtain ⟨c₀, rfl⟩ : ∃ c₀, finiteChain ↥A 2 c₀ = c₁ :=
    (singularChainLinearEquivFinsupp ℤ ↥A 2).surjective c₁
  refine ⟨⟨c₀, AddMonoidHom.mem_ker.2 ?_⟩, rfl⟩
  refine (singularChainLinearEquivFinsupp ℤ ↥A 1).map_eq_zero_iff.1
    (singularChainPush_injective 1 (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, Y)))
      Subtype.val_injective ?_)
  rw [map_zero]
  exact (singularChainBoundary_chainsOn A 1 c₀).symm.trans hzb

/-- **Character sums on a branched piece.**  Let `t` fix finitely many points of `U` with charts
and keep finitely many disjoint flat planes, closed in `U` without the points, and let a factor
`(t - 1)²` move the homology of what remains into the image of an invariant subset `V`.  At a
character with `χ(t)² ≠ 1` a cochain closed on `U` whose character sums vanish on the cycles of
`V` has vanishing sums on the cycles of `U`. -/
theorem sum_character_eq_zero_of_sheets [T2Space Y] {U V : Set Y} (hU : IsOpen U)
    (hinv : ∀ g : H, ∀ y ∈ U, g • y ∈ U) (hinvV : ∀ g : H, ∀ y ∈ V, g • y ∈ V) (t : H)
    (pts : Finset Y) (hpts : ↑pts ⊆ U) (hfix : ∀ x ∈ pts, t • x = x)
    (hchart : ∀ x ∈ pts, ∃ e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 4)), x ∈ e.source)
    {ι : Type} [Fintype ι] (f : ι → ℝ × ℝ → Y) (hf : ∀ i, IsEmbedding (f i))
    (hfU : ∀ i q, f i q ∈ U \ ↑pts)
    (hclosed : ∀ i, closure (range (f i)) ∩ (U \ ↑pts) ⊆ range (f i))
    (hflat : ∀ i q, HasFlatChartAt 4 2 (range (f i)) (f i q))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (f i)))
    (hkeep : ∀ i y, t • y ∈ range (f i) ↔ y ∈ range (f i))
    (hV : V ⊆ (U \ ↑pts) \ ⋃ i, range (f i))
    (hmaps : MapsTo (t • ·) ((U \ ↑pts) \ ⋃ i, range (f i)) ((U \ ↑pts) \ ⋃ i, range (f i)))
    (hstep : ∀ x, ∃ v, subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hV 2 v =
      smulHom t hmaps (smulHom t hmaps x - x) - (smulHom t hmaps x - x))
    (χ : H →* Circle) (hχ : (χ t : ℂ) ^ 2 ≠ 1) (c : singularCochain Y ℝ 2)
    (hc : IsVanishingOn (singularCoboundary ℝ Y ℝ 2 c) U)
    (hvan : ∀ z ∈ singularChainsIn Y V 2, singularChainBoundary Y 2 z = 0 →
      ∑ g, (χ g : ℂ).re * linearCombination ℤ c (translate g 2 z) = 0) :
    ∀ z ∈ singularChainsIn Y U 2, singularChainBoundary Y 2 z = 0 →
      ∑ g, (χ g : ℂ).re * linearCombination ℤ c (translate g 2 z) = 0 := by
  classical
  let val : singularChain Y 2 →+ ℂ := ∑ g, (AddMonoidHom.mulLeft (χ g : ℂ)).comp
    ((algebraMap ℝ ℂ).toAddMonoidHom.comp ((linearCombination ℤ c).toAddMonoidHom.comp
      (translate g 2).toAddMonoidHom))
  have hval : ∀ z, val z = ∑ g, (χ g : ℂ) * (linearCombination ℤ c (translate g 2 z) : ℝ) :=
    fun z => by
      show (∑ g, _ : singularChain Y 2 →+ ℂ) z = _
      rw [AddMonoidHom.finsetSum_apply]
      rfl
  have hre : ∀ z, (val z).re = ∑ g, (χ g : ℂ).re * linearCombination ℤ c (translate g 2 z) :=
    fun z => by
      rw [hval, Complex.re_sum]
      exact Finset.sum_congr rfl fun g _ => by simp
  have hvalt : ∀ z, val (translate t 2 z) = (χ t : ℂ)⁻¹ * val z := fun z => by
    rw [hval, hval, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun g => ?_
    have htr : translate g 2 (translate t 2 z) = translate (g * t) 2 z := by
      rw [← singularChainPush_comp]
      congr 2
      ext y
      exact (mul_smul g t y).symm
    rw [htr, Equiv.coe_mulRight, map_mul, Circle.coe_mul]
    field_simp [Circle.coe_ne_zero]
  -- the functional on the homology of `U`
  have hbd : (classHom ↥U 1).ker ≤ (val.comp ((chainsOn U 2).comp (chainD ↥U 1).ker.subtype)).ker
      := by
    intro x hx
    obtain ⟨w, hw⟩ := exists_chainD_eq_of_classHom_eq_zero hx
    show val (chainsOn U 2 x.1) = 0
    rw [hval]
    refine Finset.sum_eq_zero fun g _ => ?_
    have hmem : translate g 3 (chainsOn U 3 w) ∈ singularChainsIn Y U 3 := by
      show singularChainPush 3 _ (chainsOn U 3 w) ∈ _
      rw [← chainsOn_chainPush ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y))
        (fun y hy => hinv g y hy : MapsTo (g • ·) U U)]
      exact chainsOn_mem U 3 _
    have he : translate g 2 (chainsOn U 2 x.1) =
        singularChainBoundary Y 3 (translate g 3 (chainsOn U 3 w)) := by
      rw [← hw]
      exact ((singularChainBoundary_singularChainPush 3 _ _).trans
        (congrArg (translate g 2) (singularChainBoundary_chainsOn U 2 w))).symm
    rw [he, ← linearCombination_singularCoboundary_eq (R := ℝ), hc.linearCombination_eq_zero hmem]
    simp
  let Λ : subspaceHomology (ModuleCat.of ℤ ℤ) U 2 →+ ℂ :=
    (classHom ↥U 1).liftOfSurjective (classHom_surjective 1) ⟨_, hbd⟩
  have hΛ : ∀ x, Λ (classHom ↥U 1 x) = val (chainsOn U 2 x.1) := fun x =>
    (classHom ↥U 1).liftOfRightInverse_comp_apply _ _ ⟨_, hbd⟩ x
  let ΛA : ∀ {A : Set Y}, A ⊆ U → (subspaceHomology (ModuleCat.of ℤ ℤ) A 2 →+ ℂ) := fun h =>
    Λ.comp (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) h 2).toAddMonoidHom
  have hΛA : ∀ {A : Set Y} (h : A ⊆ U) (x : (chainD ↥A 1).ker),
      ΛA h (classHom ↥A 1 x) = val (chainsOn A 2 x.1) := fun {A} h x => by
    show Λ (subspaceHomologyMap (ModuleCat.of ℤ ℤ) (ContinuousMap.id Y) h 2 (classHom ↥A 1 x)) = _
    refine (congrArg Λ (classHom_chainPush (restrictPair (ContinuousMap.id Y) h) 1 x
      (chainPush_mem_ker _ x.2))).trans ((hΛ _).trans ?_)
    exact congrArg val (chainsOn_incl h 2 x.1)
  have hΛt : ∀ {A : Set Y} (h : A ⊆ U) (hm : MapsTo (t • ·) A A) (x : subspaceHomology
      (ModuleCat.of ℤ ℤ) A 2),
      ΛA h (smulHom t hm x) = (χ t : ℂ)⁻¹ * ΛA h x := fun {A} h hm x => by
    obtain ⟨x, rfl⟩ := classHom_surjective 1 x
    refine (congrArg (ΛA h) (classHom_chainPush (restrictPair
      ((Homeomorph.smul t : Y ≃ₜ Y) : C(Y, Y)) hm) 1 x (chainPush_mem_ker _ x.2))).trans ?_
    rw [hΛA, hΛA]
    exact (congrArg val (chainsOn_chainPush _ hm 2 x.1)).trans (hvalt _)
  have hw : (χ t : ℂ)⁻¹ ^ 2 ≠ 1 := by rwa [inv_pow, ne_eq, inv_eq_one]
  -- the cycles of `V`
  have hVU : V ⊆ U := fun y hy => (hV hy).1.1
  have hzV : ∀ x : subspaceHomology (ModuleCat.of ℤ ℤ) V 2, ΛA hVU x = 0 := fun x => by
    obtain ⟨x, rfl⟩ := classHom_surjective 1 x
    rw [hΛA]
    have hcyc : singularChainBoundary Y 2 (chainsOn V 2 x.1) = 0 := by
      rw [singularChainBoundary_chainsOn, AddMonoidHom.mem_ker.1 x.2, map_zero]
    have h1 : (val (chainsOn V 2 x.1)).re = 0 := (hre _).trans (hvan _ (chainsOn_mem V 2 _) hcyc)
    have h2 : ((χ t : ℂ)⁻¹ * val (chainsOn V 2 x.1)).re = 0 := by
      rw [← hvalt, hre]
      refine hvan _ ?_ ?_
      · show singularChainPush 2 _ (chainsOn V 2 x.1) ∈ _
        rw [← chainsOn_chainPush ((Homeomorph.smul t : Y ≃ₜ Y) : C(Y, Y))
          (fun y hy => hinvV t y hy : MapsTo (t • ·) V V)]
        exact chainsOn_mem V 2 _
      · rw [singularChainBoundary_singularChainPush, hcyc, map_zero]
    have him : (χ t : ℂ)⁻¹.im ≠ 0 := fun h0 => hw <| by
      have hn : Complex.normSq ((χ t : ℂ)⁻¹) = 1 := by
        rw [map_inv₀, Complex.normSq_eq_norm_sq, Circle.norm_coe]
        norm_num
      generalize ((χ t : ℂ)⁻¹) = w at hn h0 ⊢
      rw [Complex.normSq_apply, h0, mul_zero, add_zero] at hn
      apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, h0, hn]
    rw [Complex.mul_re, h1, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h2
    exact Complex.ext h1 (h2.resolve_left him)
  -- without the points and the planes
  let S : Finset ι → Set Y := fun s => (U \ ↑pts) \ ⋃ i ∈ s, range (f i)
  have hSU : ∀ s, S s ⊆ U := fun s y hy => hy.1.1
  have hrest : ∀ x, ΛA (fun y hy => hy.1.1 : (U \ ↑pts) \ ⋃ i, range (f i) ⊆ U) x = 0 := fun x => by
    obtain ⟨v, hv⟩ := hstep x
    have h := congrArg (ΛA (fun y hy => hy.1.1 : (U \ ↑pts) \ ⋃ i, range (f i) ⊆ U)) hv
    have hsub : ∀ y, ΛA (fun y hy => hy.1.1 : (U \ ↑pts) \ ⋃ i, range (f i) ⊆ U)
        (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hV 2 y) = ΛA hVU y := fun y =>
      congrArg Λ (subspaceHomologyIncl_incl (ModuleCat.of ℤ ℤ) hV _ 2 y)
    rw [hsub, hzV] at h
    have e₁ := hΛt (fun y hy => hy.1.1 : (U \ ↑pts) \ ⋃ i, range (f i) ⊆ U) hmaps x
    have e₂ := hΛt (fun y hy => hy.1.1 : (U \ ↑pts) \ ⋃ i, range (f i) ⊆ U) hmaps (smulHom t hmaps
        x)
    simp only [map_sub] at h
    have h' : ((χ t : ℂ)⁻¹ - 1) ^ 2 *
        ΛA (fun y hy => hy.1.1 : (U \ ↑pts) \ ⋃ i, range (f i) ⊆ U) x = 0 := by
      linear_combination -h - e₂ - ((χ t : ℂ)⁻¹ - 2) * e₁
    exact (mul_eq_zero.1 h').resolve_left fun h0 => hw <| by
      rw [sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0), one_pow]
  have hSuniv : S Finset.univ = (U \ ↑pts) \ ⋃ i, range (f i) := by simp [S]
  have hplanes : ∀ s : Finset ι, (∀ x, ΛA (hSU s) x = 0) → ∀ x, ΛA (hSU ∅) x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact id
    | @insert i s his ih =>
      intro hs
      refine ih fun x => ?_
      have hSs : IsOpen (U \ ↑pts) := hU.sdiff pts.finite_toSet.isClosed
      -- the planes of `s` are closed in the set
      have hcl : IsClosed (⋃ j ∈ s, closure (range (f j))) :=
        isClosed_biUnion_finset fun j _ => isClosed_closure
      have hSopen : IsOpen (S s) := by
        have he : S s = (U \ ↑pts) \ ⋃ j ∈ s, closure (range (f j)) := by
          ext y
          simp only [S, mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and]
          refine and_congr_right fun hy => forall₂_congr fun j _ => not_congr ?_
          exact ⟨fun h => subset_closure h, fun h => hclosed j ⟨h, hy⟩⟩
        rw [he]
        exact hSs.sdiff hcl
      have hfS : ∀ q, f i q ∈ S s := fun q => ⟨hfU i q, by
        simp only [mem_iUnion, not_exists]
        exact fun j hj hq => disjoint_left.1 (hdisj (ne_of_mem_of_not_mem hj his)) hq
          (mem_range_self q)⟩
      let f' : ℝ × ℝ → ↥(S s) := fun q => ⟨f i q, hfS q⟩
      have hrange : range f' = Subtype.val ⁻¹' range (f i) := by
        ext y
        exact ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩, fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
      have hf' : IsClosedEmbedding f' := by
        refine ⟨(hf i).codRestrict _ _, ?_⟩
        rw [hrange, show (Subtype.val ⁻¹' range (f i) : Set ↥(S s)) =
          Subtype.val ⁻¹' closure (range (f i)) from Set.ext fun y =>
            ⟨fun h => subset_closure h, fun h => hclosed i ⟨h, y.2.1⟩⟩]
        exact isClosed_closure.preimage continuous_subtype_val
      have hflat' : ∀ q, HasFlatChartAt 4 2 (range f') (f' q) := fun q => by
        refine HasFlatChartAt.of_image_of_isOpenEmbedding hSopen.isOpenEmbedding_subtypeVal ?_
        rw [← range_comp]
        exact hflat i q
      have hmem : ∀ y, t • y ∈ S s ↔ y ∈ S s := fun y => by
        have hU' : t • y ∈ U ↔ y ∈ U := ⟨fun h => by simpa using hinv t⁻¹ _ h, hinv t y⟩
        have hp : t • y ∈ (↑pts : Set Y) ↔ y ∈ (↑pts : Set Y) :=
          ⟨fun h => by rwa [← MulAction.injective t (hfix _ h)] , fun h => by rwa [hfix y h]⟩
        simp only [S, mem_sdiff, mem_iUnion, hU', hp, hkeep]
      let τ : ↥(S s) ≃ₜ ↥(S s) := (Homeomorph.smul t).subtype fun y => (hmem y).symm
      obtain ⟨u, hu⟩ := exists_sq_sub_one_mem_range hf' hflat' τ
        (fun y => by rw [hrange]; exact hkeep i y.1) x
      have hsub : S (insert i s) ⊆ S s := sdiff_subset_sdiff_right
        (biUnion_subset_biUnion_left fun j hj => Finset.mem_insert_of_mem hj)
      let j : C(↥(range f')ᶜ, ↥(S (insert i s))) := ⟨fun y => ⟨y.1.1, y.1.2.1, by
          simp only [mem_iUnion, Finset.mem_insert, not_exists]
          rintro k (rfl | hk) hy
          · exact y.2 ((Set.ext_iff.1 hrange y.1).2 hy)
          · exact y.1.2.2 (mem_iUnion₂.2 ⟨k, hk, hy⟩)⟩, by fun_prop⟩
      have hu' : subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hsub 2
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
              (TopCat.ofHom j)).hom u) =
          smulHom t (fun y hy => (hmem y).2 hy) (smulHom t (fun y hy => (hmem y).2 hy) x) - x := by
        refine Eq.trans ?_ hu
        have h := congrArg (fun g =>
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map g).hom u)
          (show TopCat.ofHom j ≫ subspaceInclusion hsub = TopCat.ofHom (complIncl f') from rfl)
        simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
        exact h
      have h := congrArg (ΛA (hSU s)) hu'
      rw [show ∀ y, ΛA (hSU s) (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hsub 2 y) = ΛA (hSU
          (insert i s)) y from
        fun y => congrArg Λ (subspaceHomologyIncl_incl (ModuleCat.of ℤ ℤ) hsub (hSU s) 2 y), hs]
            at h
      have e₁ := hΛt (hSU s) (fun y hy => (hmem y).2 hy) x
      have e₂ := hΛt (hSU s) (fun y hy => (hmem y).2 hy)
        (smulHom t (fun y hy => (hmem y).2 hy) x)
      simp only [map_sub] at h
      have h' : ((χ t : ℂ)⁻¹ ^ 2 - 1) * ΛA (hSU s) x = 0 := by
        linear_combination -h - e₂ - (χ t : ℂ)⁻¹ * e₁
      exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hw)
  have hcast : ∀ {A B : Set Y}, A = B → ∀ (hA : A ⊆ U) (hB : B ⊆ U),
      (∀ x, ΛA hA x = 0) → ∀ x, ΛA hB x = 0 := by
    rintro A B rfl hA hB h
    exact h
  have hpoints : ∀ s : Finset Y, s ⊆ pts →
      (∀ x, ΛA (sdiff_subset : U \ ↑s ⊆ U) x = 0) → ∀ x, ΛA (subset_refl U) x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => hcast (by simp) _ _
    | @insert a s has ih =>
      intro hs hzero
      obtain ⟨ha, hs⟩ := Finset.insert_subset_iff.1 hs
      refine ih hs fun x => ?_
      obtain ⟨e, he⟩ := hchart a ha
      obtain ⟨u, rfl⟩ := surjective_incl_sdiff_point (hU.sdiff s.finite_toSet.isClosed)
        (x := a) ⟨hpts ha, has⟩ e he x
      refine (congrArg Λ (subspaceHomologyIncl_incl (ModuleCat.of ℤ ℤ) _ _ 2 u)).trans ?_
      exact hcast (by rw [Finset.coe_insert, ← union_singleton, sdiff_sdiff_left]; rfl)
          sdiff_subset _
        hzero u
  have hid : ∀ x, ΛA (subset_refl U) x = Λ x := fun x =>
    congrArg Λ (LinearMap.congr_fun (subspaceHomologyMap_id (ModuleCat.of ℤ ℤ) U 2) x)
  intro z hz hzb
  obtain ⟨x, rfl⟩ := exists_chainsOn_eq hz hzb
  rw [← hre, ← hΛ, ← hid, hpoints pts subset_rfl (hcast (by simp [S]) (hSU ∅) _
    (hplanes Finset.univ (hcast hSuniv.symm _ _ hrest))), Complex.zero_re]

end Sums

section Trace

open Knot
open Knot.CappedTube (Sphere₃)
open TopManifold.SolidTorusGluing
open scoped Manifold

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q} {k : Fin 1 × Circle → Sphere₃}

/-- **The factor over a trace.**  If `t` acts on an invariant set `W` covering the interior of a
trace without the surface, and the lifts of `d` turns of the meridian end at the translates by
`t` of their starts, then `(t - 1)²` moves the classes of `W` into any set `V` that contains the
part over the interior of the filling without the disc. -/
theorem exists_sub_one_sub_one_mem_range_trace (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' range k))
    (hk : ∀ i t, k (i, Circle.exp t) = L i t) {Y : Type} [TopologicalSpace Y] {H : Type}
    [CommGroup H] [MulAction H Y] [ContinuousConstSMul H Y] {W V : Set Y} (hVW : V ⊆ W)
    {π : ↥W → ↥(traceInterior T e D)} (hπ : IsCoveringMap π) (t : H)
    (hmaps : MapsTo (t • ·) W W) (hπt : ∀ u : ↥W, π ⟨t • (u : Y), hmaps u.2⟩ = π u) (d : ℤ)
    (p₀ : PuncturedHandle)
    (hmer : ∀ γ : C(I, ↥W), (∀ s, (π (γ s) : Glued (e ∘ T.circleTubeMap) handleTorus) =
      inrMap _ _ (handleTurn d (s, p₀)).1) → (γ 1 : Y) = t • (γ 0 : Y))
    (hV : ∀ u : ↥W, π u ∈ traceDiscPart T e D → (u : Y) ∈ V)
    (x : subspaceHomology (ModuleCat.of ℤ ℤ) W 2) :
    ∃ v, subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hVW 2 v =
      smulHom t hmaps (smulHom t hmaps x - x) - (smulHom t hmaps x - x) := by
  obtain ⟨v, hv⟩ := exists_sub_one_sub_one_eq_trace hQ he heb hD hk hπ
    (restrictPair ((Homeomorph.smul t : Y ≃ₜ Y) : C(Y, Y)) hmaps) hπt d p₀
    (fun γ hγ => Subtype.ext (hmer γ hγ)) 1 x
  let j : C(↥(π ⁻¹' traceDiscPart T e D), ↥V) := ⟨fun u => ⟨u.1.1, hV u.1 u.2⟩, by fun_prop⟩
  refine ⟨(((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom j)).hom v,
    Eq.trans ?_ hv⟩
  have h := congrArg (fun g => (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ
      ℤ)).map g).hom v)
    (show TopCat.ofHom j ≫ subspaceInclusion hVW = subspaceι (π ⁻¹' traceDiscPart T e D) from rfl)
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

end Trace

end FarTopology.CG

end
