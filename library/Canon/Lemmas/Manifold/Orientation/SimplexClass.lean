/-
The class in local homology of the affine simplices of a chart with frames of a given orientation.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.Manifold.OrientationAtlas

/-!
# The local homology class of the oriented simplices of a chart

Let `g` map an open subset `D` of a normed space `F` of dimension `n ≠ 0` homeomorphically onto
an open subset of a Hausdorff space `X`: a topological chart.  For a point `x` of `g '' D` and
an orientation `ω` of `F`, the affine simplices of `D` around the point over `x` whose frames of
edge vectors have the orientation `ω`, read through `g`, all have the same class in the local
homology `H_n(X | x; ℤ)`.  This class generates the local homology, it changes sign with `ω`,
and the simplex that gives it at `x` gives it at all the points of its open interior.  For the
preferred charts of a `C¹` manifold, the class for `ω` in the chart at `x` is the class in the
chart at `x₀` for the image of `ω` under the derivative of the change of coordinates.

No orientation of the manifold is involved: these are the statements of
`Canon/Lemmas/Manifold/ChartSign.lean` and `Canon/Lemmas/Manifold/OrientationAtlas.lean` with a
class of local homology in the place of the orientation.

## Main definitions

* `AlgebraicTopology.HasSimplexClass hg x ω κ`: the affine simplices around the point over `x`
  with frames of the orientation `ω`, read through `g`, have the class `κ` in `H_n(X | x; ℤ)`.

## Main results

* `AlgebraicTopology.HasSimplexClass.relChainClass_eq`: every such simplex has the class `κ`.
* `AlgebraicTopology.exists_hasSimplexClass`: the class exists and generates the local homology.
* `AlgebraicTopology.HasSimplexClass.neg`: reversing the orientation reverses the class.
* `AlgebraicTopology.HasSimplexClass.exists_nhds`: the classes at the points near `x` are the
  restrictions of one class along a neighbourhood of `x`.
* `Manifold.hasSimplexClass_extChartAt_change`: the class under a change of coordinates.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology Set
open scoped Manifold Topology

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : Set F} {g : F → X} {hg : ContinuousOn g D} {n : ℕ}

/-- For the map `g`, continuous on `D`, the affine simplices around the point over `x` whose
frames have the orientation `ω`, read through `g`, **have the class `κ`** in the local homology
`H_n(X | x; ℤ)`: some affine simplex in `D`, with a point of its open interior over `x` and a
frame of edge vectors of the orientation `ω`, has the class `κ`. -/
def HasSimplexClass (hg : ContinuousOn g D) (x : X) (ω : Orientation ℝ F (Fin n))
    (κ : homologyAlong ℤ ({x} : Set X) n) : Prop :=
  ∃ (a : Fin (n + 1) → F)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (w : Basis (Fin n) ℝ F),
    (∀ k, 0 < t₀ k) ∧ g (SingularSimplex.affine a t₀) = x ∧ (∀ i, w i = a i.succ - a 0) ∧
      w.orientation = ω ∧
      relChainClass ({x}ᶜ : Set X) n (Finsupp.single (affineSimplexOn hg a ha) 1) = κ

/-- The boundary of an affine simplex of a chart misses the images of the points of its open
interior. -/
theorem singularChainBoundary_single_affineSimplexOn_mem_compl (hinj : InjOn g D)
    (a : Fin (n + 1) → F)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (w : Basis (Fin n) ℝ F) (hw : ∀ i, w i = a i.succ - a 0) (c : ℤ) {A : Set X}
    (hA : A ⊆ g '' openSimplex a) :
    singularChainBoundary X n (Finsupp.single (affineSimplexOn hg a ha) c) ∈
      singularChainsIn X Aᶜ (n - 1) := by
  refine singularChainBoundary_single_affineSimplexOn_mem hg a ha c fun t ht hgt => ?_
  obtain ⟨p, hp, hpt⟩ := hA hgt
  have hpD : p ∈ D := by
    obtain ⟨t', -, rfl⟩ := hp
    exact ha t'
  rw [hinj hpD (ha t) hpt] at hp
  exact affine_notMem_openSimplex a w hw ht hp

variable {x : X} {ω : Orientation ℝ F (Fin n)} {κ : homologyAlong ℤ ({x} : Set X) n}

/-- **Every simplex has the class.**  If the simplices around the point over `x` with frames of
the orientation `ω` have the class `κ`, then every one of them does. -/
theorem HasSimplexClass.relChainClass_eq [FiniteDimensional ℝ F] (h : HasSimplexClass hg x ω κ)
    (hD : IsOpen D) (hinj : InjOn g D) (a : Fin (n + 1) → F)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (ht₀ : ∀ k, 0 < t₀ k)
    (h₀ : g (SingularSimplex.affine a t₀) = x) (w : Basis (Fin n) ℝ F)
    (hw : ∀ i, w i = a i.succ - a 0) (hω : w.orientation = ω) :
    relChainClass ({x}ᶜ : Set X) n (Finsupp.single (affineSimplexOn hg a ha) 1) = κ := by
  obtain ⟨a', ha', t₀', w', ht₀', h₀', hw', hω', hκ⟩ := h
  have hpp : SingularSimplex.affine a' t₀' = SingularSimplex.affine a t₀ :=
    hinj (ha' t₀') (ha t₀) (h₀'.trans h₀.symm)
  have key := (homologousRel_affineSimplexOn hg (hD.mem_nhds (ha t₀))
    (fun q hq hqx => hinj hq (ha t₀) (hqx.trans h₀.symm)) a' a ha' ha t₀' t₀ ht₀' ht₀ hpp rfl
    w' w hw' hw).1 (hω'.trans hω.symm)
  rw [← hκ]
  refine (relChainClass_eq_of_homologousRel ?_ key).symm
  refine singularChainBoundary_single_affineSimplexOn_mem_compl hinj a' ha' w' hw' 1 ?_
  rw [singleton_subset_iff]
  exact ⟨_, affine_mem_openSimplex a' ht₀', h₀'⟩

/-- **The class is unique.**  The affine simplices around the point over `x` with frames of the
orientation `ω` have at most one class. -/
theorem HasSimplexClass.unique [FiniteDimensional ℝ F] {κ' : homologyAlong ℤ ({x} : Set X) n}
    (h : HasSimplexClass hg x ω κ) (h' : HasSimplexClass hg x ω κ') (hD : IsOpen D)
    (hinj : InjOn g D) : κ = κ' := by
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hω, hκ⟩ := h'
  exact (h.relChainClass_eq hD hinj a ha t₀ ht₀ h₀ w hw hω).symm.trans hκ

/-- **The class exists and generates.**  Let `g` map an open subset `D` of a normed space of
dimension `n ≠ 0` homeomorphically onto an open subset of a Hausdorff space.  For every point
`q` of `D` and every orientation `ω` of the space, the affine simplices around `q` with frames
of the orientation `ω`, read through `g`, have a class in `H_n(X | g q; ℤ)`, and this class
generates the module. -/
theorem exists_hasSimplexClass [T2Space X] [FiniteDimensional ℝ F] (hF : finrank ℝ F = n)
    (hn : n ≠ 0) (hD : IsOpen D) (hinj : InjOn g D)
    (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U)) {q : F} (hq : q ∈ D)
    (ω : Orientation ℝ F (Fin n)) :
    ∃ κ : homologyAlong ℤ ({g q} : Set X) n,
      Submodule.span ℤ {κ} = ⊤ ∧ HasSimplexClass hg (g q) ω κ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hω, hgen, hbd⟩ :=
    exists_affineSimplexOn_isLocalGenerator hF hD hg hinj hopen hq ω
  have hcl : HasSimplexClass hg (g q) ω
      (relChainClass ({g q}ᶜ : Set X) (d + 1) (Finsupp.single (affineSimplexOn hg a ha) 1)) :=
    ⟨a, ha, t₀, w, ht₀, congrArg g h₀, hw, hω, rfl⟩
  refine ⟨_, ?_, hcl⟩
  rw [eq_top_iff]
  rintro κ -
  obtain ⟨z, hz, rfl⟩ := exists_relChainClass_eq ({g q}ᶜ : Set X) d κ
  obtain ⟨m, hm⟩ := hgen.2 z hz
  have e : Finsupp.single (affineSimplexOn hg a ha) m =
      m • Finsupp.single (affineSimplexOn hg a ha) (1 : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have e2 : relChainClass ({g q}ᶜ : Set X) (d + 1) z =
      m • relChainClass ({g q}ᶜ : Set X) (d + 1) (Finsupp.single (affineSimplexOn hg a ha) 1) := by
    rw [relChainClass_eq_of_homologousRel (n := d + 1) hz hm, e,
      relChainClass_zsmul (n := d + 1) hbd]
  rw [e2]
  exact Submodule.mem_span_singleton.2 ⟨m, int_smul_eq_zsmul _ _ _⟩

/-- **Reversing the orientation reverses the class.** -/
theorem HasSimplexClass.neg [FiniteDimensional ℝ F] (hF : finrank ℝ F = n) (hn : n ≠ 0)
    (h : HasSimplexClass hg x ω κ) (hD : IsOpen D) (hinj : InjOn g D) :
    HasSimplexClass hg x (-ω) (-κ) := by
  obtain ⟨a', ha', t₀', w', ht₀', h₀', hw', hω', hκ⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD _ (ha' t₀')
  obtain ⟨w, hwω, hsub⟩ :=
    exists_basis_simplexAround_subset_ball hF hn (SingularSimplex.affine a' t₀') (-ω) hr t₀'
  have ha : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine (simplexAround (SingularSimplex.affine a' t₀') w t₀') t ∈ D :=
    fun t => hball (hsub t)
  have hw : ∀ i, w i = simplexAround (SingularSimplex.affine a' t₀') w t₀' i.succ -
      simplexAround (SingularSimplex.affine a' t₀') w t₀' 0 := fun i =>
    (simplexAround_succ_sub _ w t₀' i).symm
  have h₀ : SingularSimplex.affine (simplexAround (SingularSimplex.affine a' t₀') w t₀') t₀' =
      SingularSimplex.affine a' t₀' := sum_smul_simplexAround _ w (stdSimplex.sum_eq_one t₀')
  have hne : w'.orientation ≠ w.orientation := by
    rw [hω', hwω]
    exact Module.Ray.ne_neg_self ω
  have key := (homologousRel_affineSimplexOn hg (hD.mem_nhds (ha' t₀'))
    (fun q hq hqx => hinj hq (ha' t₀') (hqx.trans h₀'.symm)) a' _ ha' ha t₀' t₀' ht₀' ht₀' rfl h₀
    w' w hw' hw).2 hne
  have hx' : ({x} : Set X) ⊆ g '' openSimplex a' := by
    rw [singleton_subset_iff]
    exact ⟨_, affine_mem_openSimplex a' ht₀', h₀'⟩
  have hx : ({x} : Set X) ⊆
      g '' openSimplex (simplexAround (SingularSimplex.affine a' t₀') w t₀') := by
    rw [singleton_subset_iff]
    exact ⟨_, affine_mem_openSimplex _ ht₀', (congrArg g h₀).trans h₀'⟩
  have hb' := singularChainBoundary_single_affineSimplexOn_mem_compl (hg := hg) hinj a' ha' w' hw'
    1 hx'
  have hb := singularChainBoundary_single_affineSimplexOn_mem_compl (hg := hg) hinj _ ha w hw 1 hx
  have hsum : singularChainBoundary X n (Finsupp.single (affineSimplexOn hg a' ha') (1 : ℤ) +
      Finsupp.single (affineSimplexOn hg _ ha) 1) ∈ singularChainsIn X ({x}ᶜ : Set X) (n - 1) := by
    rw [map_add]
    exact Submodule.add_mem _ hb' hb
  have e := relChainClass_eq_of_homologousRel hsum key
  rw [relChainClass_add hb' hb, relChainClass_zero, hκ] at e
  exact ⟨_, ha, t₀', w, ht₀', (congrArg g h₀).trans h₀', hw, hwω, eq_neg_of_add_eq_zero_right e⟩

/-- **The class along a neighbourhood.**  If the simplices around the point over `x` with frames
of the orientation `ω` have the class `κ`, then `x` has an open neighbourhood `U` with a class of
`H_n(X | U; ℤ)` whose restriction to each point `y` of `U` is the class of the simplices around
the point over `y` with frames of the orientation `ω`. -/
theorem HasSimplexClass.exists_nhds [FiniteDimensional ℝ F] (h : HasSimplexClass hg x ω κ)
    (hinj : InjOn g D) (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ ζ : homologyAlong ℤ U n,
      ∀ y (hy : y ∈ U), HasSimplexClass hg y ω
        ((homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) n).hom ζ) := by
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hω, -⟩ := h
  have hsub : openSimplex a ⊆ D := by
    rintro _ ⟨t, -, rfl⟩
    exact ha t
  refine ⟨g '' openSimplex a, hopen _ hsub (isOpen_openSimplex a w hw),
    ⟨_, affine_mem_openSimplex a ht₀, h₀⟩,
    relChainClass (g '' openSimplex a)ᶜ n (Finsupp.single (affineSimplexOn hg a ha) 1), ?_⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨a, ha, t, w, ht, rfl, hw, hω, (restrict_relChainClass _
    (singularChainBoundary_single_affineSimplexOn_mem_compl hinj a ha w hw 1 subset_rfl)).symm⟩

end AlgebraicTopology

namespace Manifold

variable {M : Type} [TopologicalSpace M] [T2Space M]
  {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [ChartedSpace H₂ M] [IsManifold I₂ 1 M]

/-- **Affine simplices under a change of coordinates.**  Let `z` be an interior point of a `C¹`
manifold of dimension `n ≠ 0` in the domains of the preferred charts at `x` and `x₀`, and let
`L` be the derivative at `z` of the change of coordinates.  An affine simplex of the chart at
`x` around `z` and an affine simplex of the chart at `x₀` around `z`, read through the charts,
are homologous relative to the complement of `z` when `L` carries the orientation of the frame
of the first to the orientation of the frame of the second. -/
theorem homologousRel_extChartAt_change (hn : finrank ℝ E₂ ≠ 0) {x x₀ z : M}
    (hz : z ∈ (extChartAt I₂ x).source ∩ (extChartAt I₂ x₀).source)
    (hzi : I₂.IsInteriorPoint z) (L : E₂ ≃L[ℝ] E₂)
    (hL : ∀ v, L v = tangentCoordChange I₂ x x₀ z v)
    (a a₀ : Fin (finrank ℝ E₂ + 1) → E₂)
    (ha : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E₂ + 1)),
      SingularSimplex.affine a t ∈ interior (extChartAt I₂ x).target)
    (ha₀ : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E₂ + 1)),
      SingularSimplex.affine a₀ t ∈ interior (extChartAt I₂ x₀).target)
    (t t₀ : stdSimplex ℝ (Fin (finrank ℝ E₂ + 1))) (ht : ∀ k, 0 < t k) (ht₀ : ∀ k, 0 < t₀ k)
    (hp : SingularSimplex.affine a t = extChartAt I₂ x z)
    (hp₀ : SingularSimplex.affine a₀ t₀ = extChartAt I₂ x₀ z)
    (w w₀ : Basis (Fin (finrank ℝ E₂)) ℝ E₂) (hw : ∀ i, w i = a i.succ - a 0)
    (hw₀ : ∀ i, w₀ i = a₀ i.succ - a₀ 0)
    (hω : w₀.orientation =
      _root_.Orientation.map (Fin (finrank ℝ E₂)) L.toLinearEquiv w.orientation) :
    HomologousRel {z}ᶜ
      (Finsupp.single
        (affineSimplexOn (continuousOn_extChartAt_symm_interior (I := I₂) x) a ha) (1 : ℤ))
      (Finsupp.single
        (affineSimplexOn (continuousOn_extChartAt_symm_interior (I := I₂) x₀) a₀ ha₀) 1) := by
  have hq : extChartAt I₂ x z ∈ interior (extChartAt I₂ x).target :=
    extChartAt_mem_interior_target hz.1 hzi
  have hq₀ : extChartAt I₂ x₀ z ∈ interior (extChartAt I₂ x₀).target :=
    extChartAt_mem_interior_target hz.2 hzi
  have hgz : (extChartAt I₂ x).symm (extChartAt I₂ x z) = z := (extChartAt I₂ x).left_inv hz.1
  have hgz₀ : (extChartAt I₂ x₀).symm (extChartAt I₂ x₀ z) = z :=
    (extChartAt I₂ x₀).left_inv hz.2
  -- the open set on which the change of coordinates is defined
  have hO : IsOpen ((extChartAt I₂ x₀).symm '' interior (extChartAt I₂ x₀).target) :=
    isOpen_extChartAt_symm_image x₀ subset_rfl isOpen_interior
  set D' : Set E₂ := interior (extChartAt I₂ x).target ∩
    (extChartAt I₂ x).symm ⁻¹' ((extChartAt I₂ x₀).symm '' interior (extChartAt I₂ x₀).target)
    with hD'def
  have hD' : IsOpen D' :=
    (continuousOn_extChartAt_symm_interior (I := I₂) x).isOpen_inter_preimage isOpen_interior hO
  have hqD' : extChartAt I₂ x z ∈ D' :=
    ⟨hq, by rw [Set.mem_preimage, hgz]; exact ⟨_, hq₀, hgz₀⟩⟩
  -- the change of coordinates
  set τ : E₂ → E₂ := fun p => extChartAt I₂ x₀ ((extChartAt I₂ x).symm p) with hτdef
  have hτD : ∀ p ∈ D', τ p ∈ interior (extChartAt I₂ x₀).target ∧
      (extChartAt I₂ x₀).symm (τ p) = (extChartAt I₂ x).symm p := by
    rintro p ⟨-, p₀, hp₀, hpp₀⟩
    have h1 : τ p = p₀ := by
      rw [hτdef]
      change extChartAt I₂ x₀ ((extChartAt I₂ x).symm p) = p₀
      rw [← hpp₀, (extChartAt I₂ x₀).right_inv (interior_subset hp₀)]
    rw [h1]
    exact ⟨hp₀, hpp₀⟩
  have hτc : ContinuousOn τ D' := by
    refine (continuousOn_extChartAt (I := I₂) x₀).comp
      ((continuousOn_extChartAt_symm (I := I₂) x).mono fun p hp => interior_subset hp.1) ?_
    rintro p ⟨-, p₀, hp₀, hpp₀⟩
    rw [← hpp₀]
    exact (extChartAt I₂ x₀).map_target (interior_subset hp₀)
  have hτq : τ (extChartAt I₂ x z) = extChartAt I₂ x₀ z := by
    rw [hτdef]
    change extChartAt I₂ x₀ ((extChartAt I₂ x).symm (extChartAt I₂ x z)) = _
    rw [hgz]
  have hτinj : ∀ p ∈ D', τ p = τ (extChartAt I₂ x z) → p = extChartAt I₂ x z := by
    intro p hp hpq
    have h1 := (hτD p hp).2
    rw [hpq, (hτD _ hqD').2] at h1
    exact injOn_extChartAt_symm_interior x hp.1 hq h1.symm
  have hτd : HasFDerivAt τ (L : E₂ →L[ℝ] E₂) (extChartAt I₂ x z) := by
    have hLe : (L : E₂ →L[ℝ] E₂) = tangentCoordChange I₂ x x₀ z := ContinuousLinearMap.ext hL
    rw [hLe]
    exact (hasFDerivWithinAt_tangentCoordChange (I := I₂) hz).hasFDerivAt
      (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hq) (extChartAt_target_subset_range x))
  -- a small simplex of the chart at `x` around `z`, in the domain of the change of coordinates
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD' _ hqD'
  obtain ⟨w', hw'ω, hsub⟩ :=
    exists_basis_simplexAround_subset_ball rfl hn (extChartAt I₂ x z) w.orientation hr t
  have ha' : ∀ s : stdSimplex ℝ (Fin (finrank ℝ E₂ + 1)),
      SingularSimplex.affine (simplexAround (extChartAt I₂ x z) w' t) s ∈ D' := fun s =>
    hball (hsub s)
  have hw' : ∀ i, w' i = simplexAround (extChartAt I₂ x z) w' t i.succ -
      simplexAround (extChartAt I₂ x z) w' t 0 := fun i =>
    (simplexAround_succ_sub _ w' t i).symm
  have hp' : SingularSimplex.affine (simplexAround (extChartAt I₂ x z) w' t) t =
      extChartAt I₂ x z := sum_smul_simplexAround _ w' (stdSimplex.sum_eq_one t)
  -- in the chart at `x`, the given simplex is homologous to the small one
  have hsmall := (homologousRel_affineSimplexOn
    (continuousOn_extChartAt_symm_interior (I := I₂) x) (isOpen_interior.mem_nhds hq)
    (fun q' hq' hqz => by
      rw [← (extChartAt I₂ x).right_inv (interior_subset hq'), hqz])
    a _ ha (fun s => (ha' s).1) t t ht ht hp hp' w w' hw hw').1 hw'ω.symm
  -- in the model vector space both simplices represent the image orientation
  have hint : ∀ y : E₂, (𝓘(ℝ, E₂)).IsInteriorPoint y := fun y =>
    BoundarylessManifold.isInteriorPoint
  let b : Basis (Fin (finrank ℝ E₂)) ℝ E₂ := w'.map L.toLinearEquiv
  have hbo : b.orientation =
      _root_.Orientation.map (Fin (finrank ℝ E₂)) L.toLinearEquiv w.orientation :=
    (Basis.orientation_map w' L.toLinearEquiv).trans (congrArg _ hw'ω)
  have hc1 := isLocalCycleAt_single_affineSimplexOn
    (o := Orientation.ofModel 𝓘(ℝ, E₂)
      (_root_.Orientation.map (Fin (finrank ℝ E₂)) L.toLinearEquiv w.orientation)) rfl hτc
    (hD'.mem_nhds hqD') (hint _) hτinj L
    (by simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using hτd)
    _ ha' t ht hp' b
    (fun i k hk => by
      obtain rfl : k = i.succ := Fin.ext (by simpa using hk)
      exact (Basis.map_apply w' L.toLinearEquiv i).trans (congrArg L (hw' i))) 1
    (Or.inl ⟨hbo, rfl⟩)
  have hc2 := isLocalCycleAt_single_affineSimplexOn
    (o := Orientation.ofModel 𝓘(ℝ, E₂)
      (_root_.Orientation.map (Fin (finrank ℝ E₂)) L.toLinearEquiv w.orientation)) rfl
    (g := fun p : E₂ => p) (D := Set.univ) continuousOn_id Filter.univ_mem (hint _)
    (fun p _ hp => hp) (ContinuousLinearEquiv.refl ℝ E₂)
    (by
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      exact hasFDerivAt_id _)
    a₀ (fun _ => Set.mem_univ _) t₀ ht₀ hp₀ w₀
    (fun i k hk => by
      obtain rfl : k = i.succ := Fin.ext (by simpa using hk)
      exact hw₀ i) 1
    (Or.inl ⟨hω, rfl⟩)
  rw [hτq] at hc1
  have hhom := hc1.homologousRel rfl (hint _) hc2
  -- back in the manifold, through the chart at `x₀`
  let σ₁ : C(stdSimplex ℝ (Fin (finrank ℝ E₂ + 1)), E₂) :=
    ⟨fun s => τ (SingularSimplex.affine (simplexAround (extChartAt I₂ x z) w' t) s),
      hτc.comp_continuous (SingularSimplex.affine _).continuous ha'⟩
  have hσ₁ : ∀ s, σ₁ s ∈ interior (extChartAt I₂ x₀).target := fun s => (hτD _ (ha' s)).1
  have hhom' := HomologousRel.comp_chart isOpen_interior
    (continuousOn_extChartAt_symm_interior (I := I₂) x₀) (injOn_extChartAt_symm_interior x₀) hq₀
    σ₁ (SingularSimplex.affine a₀) hσ₁ ha₀ 1 1 hhom
  have hA : affineSimplexOn (continuousOn_extChartAt_symm_interior (I := I₂) x)
      (simplexAround (extChartAt I₂ x z) w' t) (fun s => (ha' s).1) =
      SingularSimplex.ofMap ⟨fun s => (extChartAt I₂ x₀).symm (σ₁ s),
        (continuousOn_extChartAt_symm_interior (I := I₂) x₀).comp_continuous σ₁.continuous hσ₁⟩ :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun s => ((hτD _ (ha' s)).2).symm)
  rw [hgz₀, ← hA] at hhom'
  exact hsmall.trans hhom'

/-- **The class under a change of coordinates.**  Let `z` be an interior point of a `C¹`
manifold of dimension `n ≠ 0` in the domains of the preferred charts at `x` and `x₀`.  If the
affine simplices of the chart at `x` around `z` with frames of the orientation `ω` have the
class `κ` in `H_n(M | z; ℤ)`, then so do the affine simplices of the chart at `x₀` around `z`
whose frames have the image of `ω` under the derivative `L` at `z` of the change of
coordinates. -/
theorem hasSimplexClass_extChartAt_change (hn : finrank ℝ E₂ ≠ 0) {x x₀ z : M}
    (hz : z ∈ (extChartAt I₂ x).source ∩ (extChartAt I₂ x₀).source)
    (hzi : I₂.IsInteriorPoint z) {ω : _root_.Orientation ℝ E₂ (Fin (finrank ℝ E₂))}
    {κ : homologyAlong ℤ ({z} : Set M) (finrank ℝ E₂)}
    (h : HasSimplexClass (continuousOn_extChartAt_symm_interior (I := I₂) x) z ω κ)
    (L : E₂ ≃L[ℝ] E₂) (hL : ∀ v, L v = tangentCoordChange I₂ x x₀ z v) :
    HasSimplexClass (continuousOn_extChartAt_symm_interior (I := I₂) x₀) z
      (_root_.Orientation.map (Fin (finrank ℝ E₂)) L.toLinearEquiv ω) κ := by
  have hq₀ : extChartAt I₂ x₀ z ∈ interior (extChartAt I₂ x₀).target :=
    extChartAt_mem_interior_target hz.2 hzi
  have hgz₀ : (extChartAt I₂ x₀).symm (extChartAt I₂ x₀ z) = z :=
    (extChartAt I₂ x₀).left_inv hz.2
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hwω, hκ⟩ := h
  have hp : SingularSimplex.affine a t₀ = extChartAt I₂ x z := by
    rw [← h₀, (extChartAt I₂ x).right_inv (interior_subset (ha t₀))]
  -- a small simplex of the chart at `x₀` around `z`, with the image orientation
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 isOpen_interior _ hq₀
  obtain ⟨w₀, hw₀ω, hsub₀⟩ := exists_basis_simplexAround_subset_ball rfl hn (extChartAt I₂ x₀ z)
    (_root_.Orientation.map (Fin (finrank ℝ E₂)) L.toLinearEquiv ω) hr₀ t₀
  have ha₀ : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E₂ + 1)),
      SingularSimplex.affine (simplexAround (extChartAt I₂ x₀ z) w₀ t₀) t ∈
        interior (extChartAt I₂ x₀).target := fun t => hball₀ (hsub₀ t)
  have hw₀ : ∀ i, w₀ i = simplexAround (extChartAt I₂ x₀ z) w₀ t₀ i.succ -
      simplexAround (extChartAt I₂ x₀ z) w₀ t₀ 0 := fun i =>
    (simplexAround_succ_sub _ w₀ t₀ i).symm
  have hp₀ : SingularSimplex.affine (simplexAround (extChartAt I₂ x₀ z) w₀ t₀) t₀ =
      extChartAt I₂ x₀ z := sum_smul_simplexAround _ w₀ (stdSimplex.sum_eq_one t₀)
  have hhom := homologousRel_extChartAt_change hn hz hzi L hL a _ ha ha₀ t₀ t₀ ht₀ ht₀ hp hp₀
    w w₀ hw hw₀ (by rw [hw₀ω, hwω])
  refine ⟨_, ha₀, t₀, w₀, ht₀, (congrArg _ hp₀).trans hgz₀, hw₀, hw₀ω, ?_⟩
  rw [← hκ]
  refine (relChainClass_eq_of_homologousRel ?_ hhom).symm
  exact singularChainBoundary_single_affineSimplexOn_mem_compl
    (injOn_extChartAt_symm_interior x) a ha w hw 1
    (Set.singleton_subset_iff.2 ⟨_, affine_mem_openSimplex a ht₀, h₀⟩)

end Manifold
