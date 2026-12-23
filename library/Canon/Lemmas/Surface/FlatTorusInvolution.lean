/-
Involutions of the flat torus that are homotopic to the identity.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.ContinuousLog.PeriodicZeros
import Canon.Lemmas.Surface.InvolutionDerivative
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle

/-!
# Involutions of the flat torus homotopic to the identity

A smooth involution of the flat torus `ℝ² / ℤ²` that is homotopic to the identity and has only
finitely many fixed points has no fixed point at all
(`Manifold.FlatTorus.fixedPoints_eq_empty_of_involutive`).  This is the Lefschetz fixed point
theorem in the one case needed here: the Lefschetz number of a map homotopic to the identity of
the torus is zero, and an isolated fixed point of a smooth involution of a surface has index one.

The proof is by hand.  A homotopy from the identity to `τ` lifts the displacement
`q ↦ τ q - q` to a continuous map `D` from the torus to the plane
(`Manifold.FlatTorus.exists_displacement`), which can be normalised so that
`D q + D (τ q) = 0`; then `D` vanishes exactly at the fixed points of `τ`
(`Manifold.FlatTorus.exists_displacement_of_involutive`).  The map `x ↦ x + D [x]` of the plane
is a smooth involution that lifts `τ`, and its derivative at a fixed point is `-1` by Bochner's
linearisation, so `x ↦ D [x]` has derivative `-2` at each of its zeros: read on the complex
plane, it is a doubly periodic continuous function with simple zeros, and such a function has
no zeros (`ContinuousLog.eq_empty_of_periodic_of_simple_zeros`).
-/

open Set Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- The covering projection of the flat torus commutes with subtraction. -/
theorem proj_sub (x y : EuclideanSpace ℝ (Fin d)) : proj (x - y) = proj x - proj y := by
  rw [eq_sub_iff_add_eq, ← proj_add, sub_add_cancel]

/-- The coordinates of a point of the flat torus depend continuously on the point. -/
theorem continuous_apply (k : Fin d) : Continuous fun q : FlatTorus d => q k :=
  _root_.continuous_apply (A := fun _ : Fin d => AddCircle (1 : ℝ)) k

/-- **The displacement of a map homotopic to the identity.** Let `F t` be a family of self-maps
of the flat torus, continuous in `(t, q)`, with `F 1` the identity.  Then the displacement
`q ↦ F 0 q - q` of `F 0` lifts to a continuous map `D` from the torus to `ℝᵈ`. -/
theorem exists_displacement (F : ℝ → FlatTorus d → FlatTorus d)
    (hF : Continuous fun p : ℝ × FlatTorus d => F p.1 p.2) (h1 : ∀ q, F 1 q = q) :
    ∃ D : FlatTorus d → EuclideanSpace ℝ (Fin d), Continuous D ∧
      ∀ q, proj (D q) = F 0 q - q := by
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe (1 : ℝ)
  -- the homotopy from the constant map to the displacement, coordinate by coordinate
  have hHc : ∀ k : Fin d, Continuous fun p : I × FlatTorus d =>
      (F (1 - (p.1 : ℝ)) p.2 - p.2) k := fun k =>
    (continuous_apply k).comp ((hF.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)).sub continuous_snd)
  let H : ∀ k : Fin d, C(I × FlatTorus d, AddCircle (1 : ℝ)) := fun k =>
    ⟨fun p => (F (1 - (p.1 : ℝ)) p.2 - p.2) k, hHc k⟩
  have hH0 : ∀ (k : Fin d) (q : FlatTorus d),
      H k (0, q) = (((ContinuousMap.const (FlatTorus d) (0 : ℝ)) q : ℝ) : AddCircle (1 : ℝ)) := by
    intro k q
    change (F (1 - ((0 : I) : ℝ)) q - q) k = ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [Set.Icc.coe_zero, sub_zero, h1 q, sub_self]
    rfl
  let G : ∀ k : Fin d, C(I × FlatTorus d, ℝ) := fun k =>
    hcov.liftHomotopy (H k) (ContinuousMap.const (FlatTorus d) (0 : ℝ)) (hH0 k)
  have hG : ∀ (k : Fin d) (p : I × FlatTorus d), ((G k p : ℝ) : AddCircle (1 : ℝ)) = H k p :=
    fun k p => congrFun (hcov.liftHomotopy_lifts (H k) _ (hH0 k)) p
  refine ⟨fun q => (EuclideanSpace.equiv (Fin d) ℝ).symm fun k => G k (1, q), ?_, fun q => ?_⟩
  · refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
    exact (G k).continuous.comp (by fun_prop)
  · funext k
    change ((G k (1, q) : ℝ) : AddCircle (1 : ℝ)) = (F 0 q - q) k
    rw [hG k (1, q)]
    change (F (1 - ((1 : I) : ℝ)) q - q) k = (F 0 q - q) k
    rw [Set.Icc.coe_one, sub_self]

/-- A continuous map from the flat torus to `ℝᵈ` whose values project to the neutral element of
the torus is constant. -/
theorem eq_of_proj_eq_zero {S : FlatTorus d → EuclideanSpace ℝ (Fin d)} (hS : Continuous S)
    (h : ∀ q, proj (S q) = 0) (q q' : FlatTorus d) : S q = S q' := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  obtain ⟨x', rfl⟩ := proj_surjective q'
  ext k
  -- the `k`-th coordinate, pulled back to `ℝᵈ`, is continuous with integer values
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) => S (proj y) k :=
    (EuclideanSpace.proj k).continuous.comp (hS.comp continuous_proj)
  have hint : MapsTo (fun y : EuclideanSpace ℝ (Fin d) => S (proj y) k) univ
      (Set.range ((↑) : ℤ → ℝ)) := by
    intro y _
    have h0 := h (proj y)
    rw [← proj_zero, eq_comm] at h0
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h0 k
    exact ⟨n, by rw [← hn]; simp⟩
  exact isPreconnected_univ.constant_of_mapsTo
    Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range hc.continuousOn hint
    (mem_univ x) (mem_univ x')

/-- **The displacement of an involution homotopic to the identity.** Let `τ` be an involution
of the flat torus with a fixed point, whose displacement `q ↦ τ q - q` lifts to a continuous map
to `ℝᵈ`.  Then there is such a lift `D` with `D q + D (τ q) = 0` for all `q`, and it vanishes
exactly at the fixed points of `τ`. -/
theorem exists_displacement_of_involutive {τ : FlatTorus d → FlatTorus d}
    (hτ : Function.Involutive τ) (hτc : Continuous τ)
    {D₀ : FlatTorus d → EuclideanSpace ℝ (Fin d)} (hD₀ : Continuous D₀)
    (hproj₀ : ∀ q, proj (D₀ q) = τ q - q) {q₀ : FlatTorus d} (hq₀ : τ q₀ = q₀) :
    ∃ D : FlatTorus d → EuclideanSpace ℝ (Fin d), Continuous D ∧
      (∀ q, proj (D q) = τ q - q) ∧ (∀ q, D q + D (τ q) = 0) ∧ ∀ q, D q = 0 ↔ τ q = q := by
  have hD₀q₀ : proj (D₀ q₀) = 0 := by rw [hproj₀, hq₀, sub_self]
  set D : FlatTorus d → EuclideanSpace ℝ (Fin d) := fun q => D₀ q - D₀ q₀ with hDdef
  have hDc : Continuous D := hD₀.sub continuous_const
  have hproj : ∀ q, proj (D q) = τ q - q := fun q => by
    rw [hDdef, proj_sub, hproj₀, hD₀q₀, sub_zero]
  have hDq₀ : D q₀ = 0 := sub_self _
  have hsum : ∀ q, D q + D (τ q) = 0 := by
    intro q
    have hconst : D q + D (τ q) = D q₀ + D (τ q₀) :=
      eq_of_proj_eq_zero (S := fun q => D q + D (τ q))
        (hDc.add (hDc.comp hτc)) (fun q => by rw [proj_add, hproj, hproj, hτ q]; abel) q q₀
    rw [hconst, hq₀, hDq₀, add_zero]
  refine ⟨D, hDc, hproj, hsum, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := hproj q
    rw [h, proj_zero] at this
    exact (sub_eq_zero.1 this.symm)
  · have h2 := hsum q
    rw [h, ← two_smul ℝ (D q)] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ### The lifted involution -/

/-- A continuous lift to `ℝᵈ` of a map of class `Cⁿ` of the flat torus is of class `Cⁿ`. -/
theorem contDiffAt_of_proj_comp {n : WithTop ℕ∞} {τ : FlatTorus d → FlatTorus d}
    (hτ : ContMDiff (𝓡 d) (𝓡 d) n τ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : Continuous f)
    (hlift : ∀ x, proj (f x) = τ (proj x)) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ n f x := by
  have hg : ContMDiffAt (𝓡 d) (𝓡 d) n (fun y => τ (proj y)) x :=
    (hτ.comp (contMDiff_proj n)) x
  have hg' : ContDiffAt ℝ n (fun y => extChartAt (𝓡 d) (τ (proj x)) (τ (proj y))) x :=
    contMDiffAt_iff_contDiffAt.1 (contMDiffAt_iff_target.1 hg).2
  have hev := eventually_extChartAt_proj (τ (proj x)) (w₀ := f x)
    (by rw [hlift]; exact mem_extChartAt_source _)
  have hev' : ∀ᶠ y in 𝓝 x, extChartAt (𝓡 d) (τ (proj x)) (proj (f y)) =
      f y + (extChartAt (𝓡 d) (τ (proj x)) (proj (f x)) - f x) := hf.continuousAt.eventually hev
  refine (hg'.sub (contDiffAt_const
    (c := extChartAt (𝓡 d) (τ (proj x)) (proj (f x)) - f x))).congr_of_eventuallyEq ?_
  filter_upwards [hev'] with y hy
  rw [← hlift y, hy, add_sub_cancel_right]

section Lifted

variable {τ : FlatTorus d → FlatTorus d} {D : FlatTorus d → EuclideanSpace ℝ (Fin d)}

/-- The map `x ↦ x + D [x]` of `ℝᵈ` lifts `τ`, when `D` lifts the displacement of `τ`. -/
theorem proj_add_displacement (hproj : ∀ q, proj (D q) = τ q - q)
    (x : EuclideanSpace ℝ (Fin d)) : proj (x + D (proj x)) = τ (proj x) := by
  rw [proj_add, hproj, add_sub_cancel]

/-- The map `x ↦ x + D [x]` of `ℝᵈ` is an involution, when `D` lifts the displacement of the
involution `τ` and `D q + D (τ q) = 0`. -/
theorem involutive_add_displacement (hproj : ∀ q, proj (D q) = τ q - q)
    (hsum : ∀ q, D q + D (τ q) = 0) :
    Function.Involutive fun x : EuclideanSpace ℝ (Fin d) => x + D (proj x) := by
  intro x
  change x + D (proj x) + D (proj (x + D (proj x))) = x
  rw [proj_add_displacement hproj, add_assoc, hsum, add_zero]

/-- The fixed points of the lifted involution `x ↦ x + D [x]` are isolated when `τ` has finitely
many fixed points. -/
theorem eventually_eq_of_add_displacement_eq
    (hfin : (Function.fixedPoints τ).Finite) (hzero : ∀ q, D q = 0 ↔ τ q = q)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ x in 𝓝 x₀, x + D (proj x) = x → x = x₀ := by
  obtain ⟨e, hx₀e, he⟩ := isLocalHomeomorph_proj (d := d) x₀
  set A : Set (EuclideanSpace ℝ (Fin d)) := {x | x ∈ e.source ∧ x + D (proj x) = x} with hA
  have himg : proj '' A ⊆ Function.fixedPoints τ := by
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    exact (hzero _).1 (add_eq_left.1 hx)
  have hinj : InjOn (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) A := by
    intro x hx y hy hxy
    rw [he] at hxy
    exact e.injOn hx.1 hy.1 hxy
  have hAfin : A.Finite := Set.Finite.of_finite_image (hfin.subset himg) hinj
  have hB : (A \ {x₀})ᶜ ∈ 𝓝 x₀ :=
    (hAfin.subset sdiff_subset).isClosed.compl_mem_nhds (by simp)
  filter_upwards [hB, e.open_source.mem_nhds hx₀e] with x hxB hxs hfx
  by_contra hne
  exact hxB ⟨⟨hxs, hfx⟩, hne⟩

/-- **The displacement has derivative `-2` at its zeros.** Let `τ` be a smooth involution of the
flat torus with finitely many fixed points, and `D` a continuous lift of its displacement with
`D q + D (τ q) = 0`, vanishing exactly at the fixed points.  Then `x ↦ D [x]` has derivative
`-2` at each of its zeros: the map `x ↦ x + D [x]` is a smooth involution of `ℝᵈ` with isolated
fixed points. -/
theorem hasFDerivAt_displacement
    (hτs : ContMDiff (𝓡 d) (𝓡 d) ∞ τ) (hfin : (Function.fixedPoints τ).Finite)
    (hD : Continuous D) (hproj : ∀ q, proj (D q) = τ q - q) (hsum : ∀ q, D q + D (τ q) = 0)
    (hzero : ∀ q, D q = 0 ↔ τ q = q) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : D (proj x₀) = 0) :
    HasFDerivAt (fun x => D (proj x))
      ((-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x₀ := by
  set f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => x + D (proj x) with hf
  have hfc : Continuous f := continuous_id.add (hD.comp continuous_proj)
  have hfinv : Function.Involutive f := involutive_add_displacement hproj hsum
  have hfx₀ : f x₀ = x₀ := by rw [hf]; simp [hx₀]
  have hsm : ContDiffAt ℝ ∞ f x₀ :=
    contDiffAt_of_proj_comp hτs hfc (proj_add_displacement hproj) x₀
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f x₀) x₀ := hsm.hasStrictFDerivAt (by simp)
  have h := hfinv.hasFDerivAt_sub_id_of_isolated hfx₀ hstrict
    (eventually_eq_of_add_displacement_eq hfin hzero x₀)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp [hf]

end Lifted

/-! ### The plane as the complex line -/

/-- The identification of `ℂ` with the Euclidean plane, `p ↦ (re p, im p)`. -/
def complexPlane : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The first coordinate of the point of the plane of a complex number is its real part. -/
theorem complexPlane_apply_zero (p : ℂ) : complexPlane p 0 = p.re := rfl

/-- The second coordinate of the point of the plane of a complex number is its imaginary part. -/
theorem complexPlane_apply_one (p : ℂ) : complexPlane p 1 = p.im := rfl

/-- The complex number of the point `x` of the plane is `x 0 + x 1 * Complex.I`. -/
theorem complexPlane_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    complexPlane.symm x = x 0 + x 1 * Complex.I := rfl

/-- Adding `1` to a complex number adds the first basis vector to its point of the plane. -/
theorem complexPlane_add_one (p : ℂ) :
    complexPlane (p + 1) = complexPlane p + EuclideanSpace.single 0 (1 : ℝ) := by
  ext k
  fin_cases k
  · simp [complexPlane_apply_zero]
  · simp [complexPlane_apply_one]

/-- Adding `i` to a complex number adds the second basis vector to its point of the plane. -/
theorem complexPlane_add_I (p : ℂ) :
    complexPlane (p + Complex.I) = complexPlane p + EuclideanSpace.single 1 (1 : ℝ) := by
  ext k
  fin_cases k
  · simp [complexPlane_apply_zero]
  · simp [complexPlane_apply_one]

/-- **A smooth involution of the flat torus that is homotopic to the identity and has finitely
many fixed points has none.** Here `F t` is a family of self-maps of the torus, continuous in
`(t, q)`, from `F 0 = τ` to the identity `F 1`. -/
theorem fixedPoints_eq_empty_of_involutive {τ : FlatTorus 2 → FlatTorus 2}
    (hτ : Function.Involutive τ) (hτs : ContMDiff (𝓡 2) (𝓡 2) ∞ τ)
    (hfin : (Function.fixedPoints τ).Finite) (F : ℝ → FlatTorus 2 → FlatTorus 2)
    (hF : Continuous fun p : ℝ × FlatTorus 2 => F p.1 p.2) (hF0 : ∀ q, F 0 q = τ q)
    (hF1 : ∀ q, F 1 q = q) : Function.fixedPoints τ = ∅ := by
  by_contra hne
  obtain ⟨q₀, hq₀⟩ := Set.nonempty_iff_ne_empty.2 hne
  -- the normalised displacement
  obtain ⟨D₀, hD₀, hproj₀⟩ := exists_displacement F hF hF1
  obtain ⟨D, hD, hproj, hsum, hzero⟩ := exists_displacement_of_involutive hτ hτs.continuous hD₀
    (fun q => by rw [hproj₀, hF0]) hq₀
  -- a base point none of whose coordinates is a coordinate of a fixed point
  have : Infinite (Ico (0 : ℝ) (0 + 1)) :=
    (Set.Ico_infinite (by norm_num : (0 : ℝ) < 0 + 1)).to_subtype
  have : Infinite (AddCircle (1 : ℝ)) :=
    Infinite.of_injective _ (AddCircle.equivIco (1 : ℝ) 0).symm.injective
  have hbase : ∀ k : Fin 2, ∃ r : ℝ,
      (r : AddCircle (1 : ℝ)) ∉ (fun q : FlatTorus 2 => q k) '' Function.fixedPoints τ := by
    intro k
    obtain ⟨θ, hθ⟩ := (hfin.image fun q : FlatTorus 2 => q k).exists_notMem
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨r, hθ⟩
  choose a₀ ha₀ using hbase
  set a : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm a₀ with ha
  have ha_apply : ∀ k, a k = a₀ k := fun k => rfl
  -- the doubly periodic function
  set W : ℂ → ℂ := fun p => complexPlane.symm (D (proj (complexPlane p + a))) with hW
  have hWc : Continuous W :=
    complexPlane.symm.continuous.comp (hD.comp (continuous_proj.comp
      (complexPlane.continuous.add continuous_const)))
  have hW1 : ∀ p, W (p + 1) = W p := fun p => by
    simp only [hW]
    rw [complexPlane_add_one, add_right_comm, proj_add_single_one]
  have hWI : ∀ p, W (p + Complex.I) = W p := fun p => by
    simp only [hW]
    rw [complexPlane_add_I, add_right_comm, proj_add_single_one]
  have hWzero : ∀ p, W p = 0 ↔ τ (proj (complexPlane p + a)) = proj (complexPlane p + a) :=
    fun p => by
      simp only [hW]
      rw [← hzero, EmbeddingLike.map_eq_zero_iff]
  have hcoord : ∀ (p : ℂ) (k : Fin 2), proj (complexPlane p + a) k =
      ((complexPlane p k + a₀ k : ℝ) : AddCircle (1 : ℝ)) := fun p k => rfl
  -- the zeros in the closed unit square lie in the open unit square
  have hopen : ∀ p : ℂ, p.re ∈ Icc (0 : ℝ) 1 → p.im ∈ Icc (0 : ℝ) 1 → W p = 0 →
      0 < p.re ∧ p.re < 1 ∧ 0 < p.im ∧ p.im < 1 := by
    intro p hre him hp
    have hfix := (hWzero p).1 hp
    have key : ∀ k : Fin 2, complexPlane p k ≠ 0 ∧ complexPlane p k ≠ 1 := by
      intro k
      refine ⟨fun h0 => ha₀ k ⟨_, hfix, ?_⟩, fun h1 => ha₀ k ⟨_, hfix, ?_⟩⟩
      · change proj (complexPlane p + a) k = _
        rw [hcoord, h0, zero_add]
      · change proj (complexPlane p + a) k = _
        rw [hcoord, h1, add_comm, AddCircle.coe_add_period]
    have k0 := key 0
    have k1 := key 1
    rw [complexPlane_apply_zero] at k0
    rw [complexPlane_apply_one] at k1
    exact ⟨lt_of_le_of_ne hre.1 (Ne.symm k0.1), lt_of_le_of_ne hre.2 k0.2,
      lt_of_le_of_ne him.1 (Ne.symm k1.1), lt_of_le_of_ne him.2 k1.2⟩
  set Z : Set ℂ := {p | p.re ∈ Icc (0 : ℝ) 1 ∧ p.im ∈ Icc (0 : ℝ) 1 ∧ W p = 0} with hZ
  have hZfin : Z.Finite := by
    refine Set.Finite.of_finite_image (f := fun p : ℂ => proj (complexPlane p + a))
      (hfin.subset ?_) ?_
    · rintro _ ⟨p, ⟨-, -, hp⟩, rfl⟩
      exact (hWzero p).1 hp
    · rintro p ⟨hre, him, hp⟩ p' ⟨hre', him', hp'⟩ hpp'
      obtain ⟨h1, h2, h3, h4⟩ := hopen p hre him hp
      obtain ⟨h1', h2', h3', h4'⟩ := hopen p' hre' him' hp'
      have hint := proj_eq_proj_iff.1 hpp'
      have hk : ∀ (u u' : ℝ), 0 < u → u < 1 → 0 < u' → u' < 1 →
          (∃ n : ℤ, u' - u = n) → u = u' := by
        rintro u u' hu0 hu1 hu0' hu1' ⟨n, hn⟩
        have hn1 : (n : ℝ) < 1 := by rw [← hn]; linarith
        have hn2 : (-1 : ℝ) < n := by rw [← hn]; linarith
        have hn0 : n = 0 := by
          have h1 : n < 1 := by exact_mod_cast hn1
          have h2 : -1 < n := by exact_mod_cast hn2
          omega
        rw [hn0, Int.cast_zero] at hn
        linarith
      refine Complex.ext (hk _ _ h1 h2 h1' h2' ?_) (hk _ _ h3 h4 h3' h4' ?_)
      · obtain ⟨n, hn⟩ := hint 0
        exact ⟨n, by rw [← hn]; simp [complexPlane_apply_zero]⟩
      · obtain ⟨n, hn⟩ := hint 1
        exact ⟨n, by rw [← hn]; simp [complexPlane_apply_one]⟩
  -- the zeros are simple
  have hsimple : ∀ z, W z = 0 →
      Tendsto (fun p => W p / (p - z)) (𝓝[≠] z) (𝓝 (-2)) := by
    intro z hz
    have hx₀ : D (proj (complexPlane z + a)) = 0 := (hzero _).2 ((hWzero z).1 hz)
    have h1 := hasFDerivAt_displacement hτs hfin hD hproj hsum hzero hx₀
    have h2 : HasFDerivAt (fun p : ℂ => complexPlane p + a)
        (complexPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) z :=
      (complexPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.add_const a
    have h12 : HasFDerivAt (fun p : ℂ => D (proj (complexPlane p + a)))
        (((-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
          (complexPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) z :=
      HasFDerivAt.comp (g := fun x => D (proj x)) z h1 h2
    have h3 : HasFDerivAt W ((complexPlane.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
        ((((-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp
          (complexPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))))) z :=
      HasFDerivAt.comp (g := fun x => complexPlane.symm x) z
        (complexPlane.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt h12
    have h4 : HasFDerivAt W ((-2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) z := by
      refine hasFDerivAt_of_restrictScalars ℝ h3 ?_
      ext w
      simp
    have h5 : HasDerivAt W (-2) z := by simpa using h4.hasDerivAt
    refine (hasDerivAt_iff_tendsto_slope.1 h5).congr fun p => ?_
    rw [slope_def_field, hz, sub_zero]
  -- apply the theorem on doubly periodic functions
  have hempty := ContinuousLog.eq_empty_of_periodic_of_simple_zeros hWc hW1 hWI hZfin.toFinset
    (fun z hz => by
      obtain ⟨hre, him, hp⟩ := hZfin.mem_toFinset.1 hz
      exact hopen z hre him hp)
    (fun p hre him hp => hZfin.mem_toFinset.2 ⟨hre, him, hp⟩)
    (fun z hz => by
      obtain ⟨-, -, hp⟩ := hZfin.mem_toFinset.1 hz
      exact ⟨hp, -2, by norm_num, hsimple z hp⟩)
  -- but the fixed point `q₀` gives a zero in the unit square
  set ℓ : EuclideanSpace ℝ (Fin 2) := lift q₀ with hℓ
  set p₀ : ℂ := ⟨Int.fract (ℓ 0 - a₀ 0), Int.fract (ℓ 1 - a₀ 1)⟩ with hp₀
  have hp₀q : proj (complexPlane p₀ + a) = q₀ := by
    rw [← proj_lift q₀]
    refine proj_eq_proj_iff.2 fun k => ?_
    fin_cases k
    · refine ⟨⌊ℓ 0 - a₀ 0⌋, ?_⟩
      change lift q₀ 0 - (complexPlane p₀ 0 + a 0) = _
      rw [complexPlane_apply_zero, ha_apply, ← hℓ]
      simp only [hp₀]
      rw [← Int.self_sub_fract (ℓ 0 - a₀ 0)]
      ring
    · refine ⟨⌊ℓ 1 - a₀ 1⌋, ?_⟩
      change lift q₀ 1 - (complexPlane p₀ 1 + a 1) = _
      rw [complexPlane_apply_one, ha_apply, ← hℓ]
      simp only [hp₀]
      rw [← Int.self_sub_fract (ℓ 1 - a₀ 1)]
      ring
  have hp₀Z : p₀ ∈ hZfin.toFinset := by
    refine hZfin.mem_toFinset.2 ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [hWzero, hp₀q]
    exact hq₀
  rw [hempty] at hp₀Z
  exact absurd hp₀Z (Finset.notMem_empty _)

end Manifold.FlatTorus
