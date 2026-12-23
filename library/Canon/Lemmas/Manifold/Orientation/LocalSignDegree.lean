/-
The local sign of a map is its local degree in homology.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Links3.Manifold.LocalCycleClass
import Canon.Lemmas.LocalDegree.TranslationInvariant
import Canon.Lemmas.Manifold.LocalSignCycle
import Canon.Lemmas.Manifold.Orientation.LinearSign

/-!
# The local sign and the local degree

A map `f` of `ℝⁿ` to an oriented `n`-manifold `M` has the local sign `s` at `y` if near `y` it can
be deformed to a linear isomorphism which carries the standard orientation to `s` times that of `M`.
Equivalently `s = ±1` and `f` acts on local homology by `s`: it takes the class of the standard
orientation at `y` to `s` times the class of the orientation of `M` at `f y`.

## Main results

* `Manifold.Orientation.exists_rOrientation`: the classes of an orientation in local homology.
* `Manifold.Orientation.hasLocalSign_iff_hasLocalDegree`: the local sign is the local degree.
-/

open AlgebraicTopology CategoryTheory Module Set Filter TopManifold
open Published3 (HasLocalDegree)
open scoped Manifold Topology

noncomputable section

namespace Manifold.Orientation

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- **The degree on one neighbourhood.**  Let `g` be continuous on an open set `W` and take the
value `g x` there only at `x`, and let `α` be the class of the orientation at `x` in `W`.  The local
degree of `g` at `x` is `d` exactly when `g` carries `α` to `d` times the orientation at `g x`. -/
theorem _root_.ComparisonTheorems.LocalDegree.hasLocalDegree_iff_map_eq {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] {μ : ROrientation ℤ n X}
    {ν : ROrientation ℤ n Y} {g : X → Y} {W : Set X} (hW : IsOpen W) {x : W} {f : C(W, Y)}
    (hfg : ∀ y, f y = g y) (hf : MapsTo f {x}ᶜ {g x}ᶜ) {α : homologyAlong ℤ {x} n}
    (hα : (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x n).hom α =
      (μ.toFun x).val) {d : ℤ} :
    HasLocalDegree μ ν g x d ↔
      (relativeHomology.map ℤ f (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) hf n).hom
        α = d • (ν.toFun (g x)).val := by
  refine ⟨fun ⟨U, ⟨p, hp⟩, hcU, hpU, β, hU, hpx, hβ, hβ'⟩ => ?_, fun h => ?_⟩
  · dsimp only at hpx
    subst hpx
    let i : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hi : MapsTo i {x}ᶜ {(x : X)}ᶜ := fun y hy h => hy (Subtype.ext h)
    have hO : IsOpen (Subtype.val ⁻¹' U : Set W) := hU.preimage continuous_subtype_val
    let q : (Subtype.val ⁻¹' U : Set W) := ⟨x, hp⟩
    let j : C((Subtype.val ⁻¹' U : Set W), W) := ⟨Subtype.val, continuous_subtype_val⟩
    let k : C((Subtype.val ⁻¹' U : Set W), U) := ⟨fun w => ⟨w.1, w.2⟩, by fun_prop⟩
    let l : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hj : MapsTo j {q}ᶜ {x}ᶜ := fun y hy h => hy (Subtype.ext h)
    have hk : MapsTo k {q}ᶜ {⟨x, hp⟩}ᶜ := fun y hy h =>
      hy (Subtype.ext (Subtype.ext (congrArg (fun z : U => (z : X)) h)))
    have hl : MapsTo l {⟨x, hp⟩}ᶜ {(x : X)}ᶜ := fun y hy h => hy (Subtype.ext h)
    obtain ⟨γ, rfl⟩ := (homologyAlong.bijective_map ℤ _ hO.isOpenEmbedding_subtypeVal q n).2 α
    have hγ : (relativeHomology.map ℤ k (subset_univ {q}ᶜ) (subset_univ {⟨x, hp⟩}ᶜ)
        (mapsTo_univ _ _) hk n).hom γ = β :=
      (homologyAlong.bijective_map ℤ _ hU.isOpenEmbedding_subtypeVal ⟨x, hp⟩ n).1
        (((ComparisonTheorems.LocalDegree.map_map_apply ℤ (h := i.comp j) (fun _ => rfl) hk hl
          (hi.comp hj) n γ).trans (ComparisonTheorems.LocalDegree.map_map_apply ℤ (fun _ => rfl) hj hi
          (hi.comp hj) n γ).symm).trans (hα.trans hβ.symm))
    exact (ComparisonTheorems.LocalDegree.map_map_apply ℤ (h := f.comp j) (fun _ => rfl) hj hf
      (hf.comp hj) n γ).trans ((ComparisonTheorems.LocalDegree.map_map_apply ℤ
        (g := ⟨U.domRestrict g, hcU⟩) (fun w => hfg w.1) hk hpU (hf.comp hj) n γ).symm.trans
          ((congrArg _ hγ).trans hβ'))
  · obtain ⟨f, hc⟩ := f
    obtain rfl : f = W.domRestrict g := funext hfg
    exact ⟨W, x, hc, hf, α, hW, rfl, hα, h⟩

/-- **Small simplices.**  Around every point of an open set of `ℝⁿ` there is an affine simplex in
the set with a positive frame. -/
private theorem exists_frame {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ W) :
    ∃ (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (t₀ : stdSimplex ℝ (Fin (n + 1)))
      (w : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))), (∀ t, SingularSimplex.affine a t ∈ W) ∧
        (∀ k, 0 < t₀ k) ∧ SingularSimplex.affine a t₀ = p ∧ (∀ i, w i = a i.succ - a 0) ∧
        w.orientation = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW p hp
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hδ : 0 < r / (n + 1) := by positivity
  let w : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := e.isUnitSMul fun _ => hδ.ne'.isUnit
  have hw : ∀ i, w i = (r / (n + 1)) • e i := fun i => Basis.isUnitSMul_apply _ _
  have hsum : ∑ i, ‖w i‖ < r := by
    simp only [hw, norm_smul, e, OrthonormalBasis.coe_toBasis, OrthonormalBasis.norm_eq_one,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.norm_of_nonneg hδ.le]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hω : w.orientation = e.orientation := by
    refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
    rw [show (w : Fin n → EuclideanSpace ℝ (Fin n)) = fun i => (r / (n + 1)) • e i from funext hw]
    refine lt_of_lt_of_eq ?_ (e.det.toMultilinearMap.map_smul_univ _ _).symm
    show 0 < (∏ _i : Fin n, r / (n + 1)) • e.det e
    rw [Basis.det_self, smul_eq_mul, mul_one]
    exact Finset.prod_pos fun _ _ => hδ
  obtain ⟨t₀, ht₀, h₀⟩ := exists_pos_affine_frameSimplex_eq w (p := p) (q := p) fun i => by
    rw [sub_self, map_zero]
    simpa using pow_pos (inv_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)) 2
  exact ⟨frameSimplex w p, t₀, w, fun t => hball (mem_ball_iff_norm.2
    ((norm_affine_frameSimplex_sub_le w _ t).trans_lt hsum)), ht₀, h₀,
    fun i => (frameSimplex_succ_sub_zero w _ i).symm, hω⟩

/-- **The classes of an orientation.**  In positive dimension the chains which represent an
orientation of a manifold at its points have classes which form an orientation in local homology. -/
theorem exists_rOrientation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
    [BoundarylessManifold I M] (hn : finrank ℝ E = n) (h0 : n ≠ 0) (o : Orientation I M) :
    ∃ ν : ROrientation ℤ n M, ∀ x z, IsLocalCycleAt o z x →
      relChainClass {x}ᶜ n z = (ν.toFun x).val := by
  subst hn
  obtain ⟨ν, hν, -⟩ := SharedLemmasB.existsUnique_isHomologicalForm h0 o
  refine ⟨ν, fun x z hz => ?_⟩
  obtain ⟨z', hz', h⟩ := Published3.exists_isLocalCycleAt_of_hasSimplexClass (hν x)
  exact (Published3.relChainClass_eq_of_isLocalCycleAt rfl BoundarylessManifold.isInteriorPoint hz
    hz').trans h

variable [BoundarylessManifold I M] {o : Orientation I M}
  {μ : ROrientation ℤ n (EuclideanSpace ℝ (Fin n))} {ν : ROrientation ℤ n M}

/-- **The class of a chart.**  Let a linear automorphism `A` of `ℝⁿ` carry the standard orientation
to `s` times that of `M` at `x`.  The inverse of the chart at `x`, after `A`, takes the class of the
standard orientation to `s` times the class of the orientation of `M` at `x`. -/
private theorem exists_chartClass
    (hμ : ∀ x z, IsLocalCycleAt (euclidean n) z x → relChainClass {x}ᶜ n z = (μ.toFun x).val)
    (hν : ∀ x z, IsLocalCycleAt o z x → relChainClass {x}ᶜ n z = (ν.toFun x).val) (x : M)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) {s : ℤ}
    (hA : s = 1 ∧ _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
          ((euclidean n).toFun 0) = o.toFun x ∨
      s = -1 ∧ _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
          ((euclidean n).toFun 0) = -o.toFun x) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (Ψ : C(W, M)) (p : W) (hp : MapsTo Ψ {p}ᶜ {x}ᶜ)
      (β : homologyAlong ℤ {p} n), IsOpen W ∧ Topology.IsOpenEmbedding Ψ ∧ Ψ p = x ∧
        (∀ w, A.symm (extChartAt I x (Ψ w)) = w) ∧
        (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective p n).hom β =
          (μ.toFun p).val ∧
        (relativeHomology.map ℤ Ψ (subset_univ {p}ᶜ) (subset_univ {x}ᶜ) (mapsTo_univ _ _) hp n).hom
          β = s • (ν.toFun x).val := by
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := A.toContinuousLinearEquiv
  let φ := extChartAt I x
  let W : Set (EuclideanSpace ℝ (Fin n)) := L ⁻¹' interior φ.target
  have hW : IsOpen W := isOpen_interior.preimage L.continuous
  let ψ : EuclideanSpace ℝ (Fin n) → M := fun v => φ.symm (L v)
  have hψ : ContinuousOn ψ W :=
    (continuousOn_extChartAt_symm_interior x).comp L.continuous.continuousOn fun _ h => h
  have hψi : InjOn ψ W := fun v hv v' hv' h =>
    L.injective (injOn_extChartAt_symm_interior x hv hv' h)
  have hφψ : ∀ v ∈ W, φ (ψ v) = L v := fun v hv => φ.right_inv (interior_subset hv)
  let q : EuclideanSpace ℝ (Fin n) := L.symm (φ x)
  have hLq : L q = φ x := L.apply_symm_apply _
  have hqW : q ∈ W := by
    rw [mem_preimage, hLq]
    exact extChartAt_mem_interior_target (mem_extChartAt_source x)
      BoundarylessManifold.isInteriorPoint
  have hψq : ψ q = x := (congrArg φ.symm hLq).trans (φ.left_inv (mem_extChartAt_source x))
  let Ψ : C(W, M) := ⟨W.domRestrict ψ, hψ.domRestrict⟩
  have hΨi : Function.Injective Ψ := injOn_iff_injective.1 hψi
  have hΨ : Topology.IsOpenEmbedding Ψ := by
    refine .of_continuous_injective_isOpenMap Ψ.continuous hΨi fun V hV => ?_
    have e : Ψ '' V = φ.symm '' (L '' (Subtype.val '' V)) := by
      rw [image_image, image_image]
      rfl
    rw [e]
    refine isOpen_extChartAt_symm_image x ?_
      (L.toHomeomorph.isOpenMap _ (hW.isOpenMap_subtype_val V hV))
    rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
    exact v.2
  obtain ⟨a, t₀, w, ha, ht₀, h₀, hw, hω⟩ := exists_frame hW hqW
  let p : W := ⟨q, hqW⟩
  let i : C(W, EuclideanSpace ℝ (Fin n)) := ⟨Subtype.val, continuous_subtype_val⟩
  let σ : C(stdSimplex ℝ (Fin (n + 1)), W) :=
    ⟨fun t => ⟨SingularSimplex.affine a t, ha t⟩, by fun_prop⟩
  let z : singularChain W n := Finsupp.single (SingularSimplex.ofMap σ) 1
  have hz : singularChainBoundary W n z ∈ singularChainsIn W {p}ᶜ (n - 1) := by
    refine singularChainsIn_mono ?_ _ (singularChainBoundary_single_mem (SingularSimplex.ofMap σ) 1)
    rintro _ ⟨t, ⟨k, hk⟩, rfl⟩ h
    rw [SingularSimplex.toMap_ofMap] at h
    have h1 : SingularSimplex.affine a t = SingularSimplex.affine a t₀ :=
      (congrArg Subtype.val h).trans h₀.symm
    rw [affine_injective_of_basis a w hw h1] at hk
    exact (ht₀ k).ne' hk
  have hp : MapsTo Ψ {p}ᶜ {x}ᶜ := fun y hy h => hy (hΨi (h.trans hψq.symm))
  have hi : MapsTo i {p}ᶜ {q}ᶜ := fun y hy h => hy (Subtype.ext h)
  refine ⟨W, Ψ, p, hp, relChainClass {p}ᶜ n z, hW, hΨ, hψq,
    fun v => (congrArg A.symm (hφψ v v.2)).trans (A.symm_apply_apply v.1), ?_, ?_⟩
  · refine (map_relChainClass i hi hz).trans ?_
    rw [singularChainPush_single_ofMap]
    exact hμ q _ ((hasLocalSign_of_det_pos (LinearEquiv.refl ℝ _) q (by simp)).isLocalCycleAt hW
      continuousOn_id (injOn_id W) a ha t₀ ht₀ h₀ w hw hω)
  · have hs : o.HasLocalSign ψ q s := by
      have h : ∀ y, y = x → (s = 1 ∧ _root_.Orientation.map
            (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A ((euclidean n).toFun q) = o.toFun y ∨
          s = -1 ∧ _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
            ((euclidean n).toFun q) = -o.toFun y) ∧
          IsOrientationPreservingAt (fun z => A.symm (extChartAt I y (ψ z))) q := by
        rintro _ rfl
        refine ⟨hA, (isOrientationPreservingAt_id q).congr ?_⟩
        filter_upwards [hW.mem_nhds hqW] with v hv
        exact ((congrArg A.symm (hφψ v hv)).trans (A.symm_apply_apply v)).symm
      exact ⟨A, h _ hψq⟩
    have h1 := hs.isLocalCycleAt hW hψ hψi a ha t₀ ht₀ h₀ w hw hω
    rw [hψq] at h1
    have hss : s * s = 1 := by rcases hA with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    have hz' : singularChainBoundary W n (s • z) ∈ singularChainsIn W {p}ᶜ (n - 1) := by
      rw [map_zsmul]
      exact Submodule.smul_mem _ s hz
    have h2 := map_relChainClass Ψ hp hz'
    rw [relChainClass_zsmul hz, map_zsmul, map_zsmul, singularChainPush_single_ofMap,
      Finsupp.smul_single, smul_eq_mul, mul_one] at h2
    rw [← h2.trans (hν x _ h1), smul_smul, hss, one_smul]

open ComparisonTheorems.LocalDegree in
/-- The orientations of `ℝⁿ` in local homology are translation-invariant. -/
private theorem val_eq_translationMap (μ : ROrientation ℤ n (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    (μ.toFun z).val = (translationMap ℤ z n).hom (μ.toFun 0).val := by
  have h : translationMap ℤ (0 : EuclideanSpace ℝ (Fin n)) n = 𝟙 _ :=
    (relativeHomology.map_congr ℤ (g := ContinuousMap.id _) (ContinuousMap.ext add_zero) _ _ _ _
      (mapsTo_univ _ _) (mapsTo_id _) n).trans (relativeHomology.map_id ℤ _ _ _ n)
  refine IsLocallyConsistent.eq_of_eq (x₀ := 0) (μ := fun x => (μ.toFun x).val)
    (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩) (fun x => ?_)
    (isLocallyConsistent_translationMap ℤ n _) (congrArg (fun φ => φ.hom (μ.toFun 0).val) h).symm z
  obtain ⟨U, hU, hx, ζ, -, hζ⟩ := μ.locally_consistent x
  exact ⟨U, hU, hx, ζ, hζ⟩

/-- Some linear automorphism carries one orientation of `ℝⁿ` to another. -/
private theorem exists_map_eq [NeZero n] (u v : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      _root_.Orientation.map _ A u = v := by
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
    ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
  have hc := Fintype.card_fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))
  let A := (u.someBasis hc).equiv (v.someBasis hc) (Equiv.refl _)
  have h := (u.someBasis hc).orientation_map A
  rw [Basis.map_equiv, Equiv.refl_symm, Basis.reindex_refl,
    _root_.Orientation.someBasis_orientation, _root_.Orientation.someBasis_orientation] at h
  exact ⟨A, h.symm⟩

open ComparisonTheorems.LocalDegree in
/-- **The local sign is the local degree.**  Let `μ` be the standard orientation of `ℝⁿ` and `ν`
that of `M`, in local homology.  A map of `ℝⁿ` to `M` which is continuous at `y` has the local sign
`s` there exactly when `s` is `1` or `-1` and is its local degree at `y`. -/
theorem hasLocalSign_iff_hasLocalDegree [NeZero n] [T2Space M]
    (hμ : ∀ x z, IsLocalCycleAt (euclidean n) z x → relChainClass {x}ᶜ n z = (μ.toFun x).val)
    (hν : ∀ x z, IsLocalCycleAt o z x → relChainClass {x}ᶜ n z = (ν.toFun x).val)
    {f : EuclideanSpace ℝ (Fin n) → M} {y : EuclideanSpace ℝ (Fin n)} (hf : ContinuousAt f y)
    {s : ℤ} : o.HasLocalSign f y s ↔ (s = 1 ∨ s = -1) ∧ HasLocalDegree μ ν f y s := by
  have key (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (hA : s = 1 ∧ _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
            ((euclidean n).toFun 0) = o.toFun (f y) ∨
          s = -1 ∧ _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
            ((euclidean n).toFun 0) = -o.toFun (f y)) :
      IsOrientationPreservingAt (fun z => A.symm (extChartAt I (f y) (f z))) y ↔
        HasLocalDegree μ ν f y s := by
    obtain ⟨W, Ψ, p, hp, β, hW, hΨ, hΨp, hAΨ, hβ, hβ'⟩ := exists_chartClass hμ hν (f y) A hA
    set G := fun z => A.symm (extChartAt I (f y) (f z))
    have hinj : Function.Injective (relativeHomology.map ℤ Ψ (subset_univ {p}ᶜ)
        (subset_univ {f y}ᶜ) (mapsTo_univ _ _) hp n).hom := by
      have h : ∀ x (hx : MapsTo Ψ {p}ᶜ {x}ᶜ), Ψ p = x → Function.Injective (relativeHomology.map ℤ Ψ
          (subset_univ {p}ᶜ) (subset_univ {x}ᶜ) (mapsTo_univ _ _) hx n).hom := by
        rintro _ hx rfl
        exact (homologyAlong.bijective_map ℤ _ hΨ p n).1
      exact h _ hp hΨp
    -- the comparison on one neighbourhood of `y`
    have step {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hy : y ∈ V)
        (hc : ContinuousOn f V) (hr : ∀ z ∈ V, f z ∈ range Ψ) (hi : ∀ z ∈ V, f z = f y → z = y) :
        HasLocalDegree μ μ G y 1 ↔ HasLocalDegree μ ν f y s := by
      have hG (z : V) : ∃ w : W, Ψ w = f z ∧ w.1 = G z := by
        obtain ⟨w, hw⟩ := hr z z.2
        exact ⟨w, hw, by rw [← hAΨ w, hw]⟩
      choose k hk hkG using hG
      have hkc : Continuous k := hΨ.isInducing.continuous_iff.2
        ((continuousOn_iff_continuous_domRestrict.1 hc).congr fun z => (hk z).symm)
      let y' : V := ⟨y, hy⟩
      have hky : k y' = p := hΨ.injective ((hk y').trans hΨp.symm)
      let K : C(V, W) := ⟨k, hkc⟩
      let F : C(V, M) := ⟨V.domRestrict f, hc.domRestrict⟩
      let i : C(W, EuclideanSpace ℝ (Fin n)) := ⟨Subtype.val, continuous_subtype_val⟩
      have hK : MapsTo K {y'}ᶜ {p}ᶜ := fun z hz h =>
        hz (Subtype.ext (hi z z.2 ((hk z).symm.trans ((congrArg Ψ h).trans hΨp))))
      have hF : MapsTo F {y'}ᶜ {f y}ᶜ := fun z hz h => hz (Subtype.ext (hi z z.2 h))
      have hi' : MapsTo i {p}ᶜ {p.1}ᶜ := fun z hz h => hz (Subtype.ext h)
      obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ hV.isOpenEmbedding_subtypeVal y' n).2
        (μ.toFun y).val
      have h2 : HasLocalDegree μ μ G y 1 ↔ (relativeHomology.map ℤ K (subset_univ {y'}ᶜ)
          (subset_univ {p}ᶜ) (mapsTo_univ _ _) hK n).hom α = β := by
        have h : ∀ q (hq : MapsTo (i.comp K) {y'}ᶜ {q}ᶜ), q = p.1 →
            ((relativeHomology.map ℤ (i.comp K) (subset_univ {y'}ᶜ) (subset_univ {q}ᶜ)
              (mapsTo_univ _ _) hq n).hom α = (1 : ℤ) • (μ.toFun q).val ↔
              (relativeHomology.map ℤ K (subset_univ {y'}ᶜ) (subset_univ {p}ᶜ) (mapsTo_univ _ _) hK
                n).hom α = β) := by
          rintro _ hq rfl
          rw [one_smul, ← hβ, ← map_map_apply ℤ (fun _ => rfl) hK hi' hq n α]
          exact (homologyAlong.bijective_map ℤ _ hW.isOpenEmbedding_subtypeVal p n).1.eq_iff
        have hGy : G y = p := (hkG y').symm.trans (congrArg Subtype.val hky)
        have hm : MapsTo (i.comp K) {y'}ᶜ {G y}ᶜ := fun z hz h =>
          hK hz (Subtype.ext (h.trans hGy))
        exact (hasLocalDegree_iff_map_eq hV (x := y') (f := i.comp K) hkG hm hα).trans (h _ hm hGy)
      rw [h2, hasLocalDegree_iff_map_eq hV (x := y') (f := F) (fun _ => rfl) hF hα, ← hβ',
        ← map_map_apply ℤ (fun z => (hk z).symm) hK hp hF n α]
      exact hinj.eq_iff.symm
    have hdeg := isOrientationPreservingAt_iff_hasLocalDegree finrank_euclideanSpace_fin
      (val_eq_translationMap μ) G y
    obtain ⟨V₀, hr, hV₀, hyV₀⟩ := mem_nhds_iff.1 (hf (hΨ.isOpen_range.mem_nhds ⟨p, hΨp⟩))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨V, hV, hy, hGc, hGi⟩ := exists_isOpen_of_isOrientationPreservingAt h
      have hG (z : ↥(V ∩ V₀)) : ∃ w : W, Ψ w = f z ∧ w.1 = G z := by
        obtain ⟨w, hw⟩ := hr z.2.2
        exact ⟨w, hw, by rw [← hAΨ w, hw]⟩
      choose k hk hkG using hG
      have hkc : Continuous k := continuous_induced_rng.2
        ((continuousOn_iff_continuous_domRestrict.1 (hGc.mono inter_subset_left)).congr
          fun z => (hkG z).symm)
      refine (step (hV.inter hV₀) ⟨hy, hyV₀⟩ (continuousOn_iff_continuous_domRestrict.2
        ((Ψ.continuous.comp hkc).congr hk)) (fun z hz => hr hz.2) fun z hz hz' =>
          hGi z hz.1 ?_).1 (hdeg.1 h)
      exact congrArg (fun x => A.symm (extChartAt I (f y) x)) hz'
    · obtain ⟨U, ⟨y', hy'⟩, hc, hi, -, hU, hyy', -⟩ := id h
      obtain rfl : y' = y := hyy'
      refine hdeg.2 ((step (hU.inter hV₀) ⟨hy', hyV₀⟩
        ((continuousOn_iff_continuous_domRestrict.2 hc).mono inter_subset_left)
        (fun z hz => hr hz.2) fun z hz hz' => ?_).2 h)
      by_contra hne
      exact hi (x := ⟨z, hz.1⟩) (fun h' => hne (congrArg Subtype.val h')) hz'
  constructor
  · rintro ⟨A, hA, h⟩
    exact ⟨hA.imp And.left And.left, (key A hA).1 h⟩
  · rintro ⟨hs, h⟩
    rcases hs with rfl | rfl
    · obtain ⟨A, hA⟩ := exists_map_eq ((euclidean n).toFun 0) (o.toFun (f y))
      exact ⟨A, .inl ⟨rfl, hA⟩, (key A (.inl ⟨rfl, hA⟩)).2 h⟩
    · obtain ⟨A, hA⟩ := exists_map_eq ((euclidean n).toFun 0) (-o.toFun (f y))
      exact ⟨A, .inr ⟨rfl, hA⟩, (key A (.inr ⟨rfl, hA⟩)).2 h⟩

end Manifold.Orientation
