/-
Tests for the canonical homology orientation of a closed oriented 3-manifold.
-/
import Canon.Manifold.CanonicalHomologyOrientation
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.HomologyOrientation.Degreewise
import Canon.Lemmas.Manifold.RealCapClass
import Canon.Lemmas.Manifold.TorusRealHomology
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Manifold3.SphereRealHomology

/-!
# Tests for `Manifold.IsCanonicalHomologyOrientation`

* The cap product with a cocycle of degree zero: the cap product of the constant cocycle `b`
  with an integral cycle `μ` is `b [μ]`, and on a path-connected space nothing else is a cap
  product of a cocycle of degree zero with `μ`; the fundamental class of a closed oriented
  manifold is not the cap product of the cocycle `1` with `0`.
* Dual families on a closed connected oriented manifold `M`: the family `a⁻¹ [M]` is dual to
  the family `a [pt]`; every family with one member dual to a family of degree zero is of this
  form; `-[M]` is not dual to `[pt]`.  The empty family is dual to the empty family exactly
  when there is a fundamental cycle of the right degree.
* A graded basis with Poincaré dual halves has `b₃ = b₀` and `b₂ = b₁` vectors, the manifold is
  of dimension three, and on a connected manifold it is `(a [pt], …, a⁻¹ [M])`.
* The canonical homology orientation is unique, and its opposite is not canonical; it is the
  orientation of every graded basis with Poincaré dual halves; a manifold that is not compact,
  or not of dimension three, has none.
* The choice of the bases does not matter: on a closed oriented 3-manifold one graded basis with
  Poincaré dual halves already decides which homology orientation is canonical.
* Reversing the orientation of any manifold multiplies the canonical homology orientation by
  `(-1) ^ (b₀ + b₁)`.
* The 3-torus, where `b₁ = b₂ = 3`: the coordinate torus `T²` of two coordinates, taken in the
  cyclic order, is dual to the circle of the third, and its negative is not; the canonical
  homology orientation exists, it is that of the point, the circles, the tori and the fundamental
  class, and it does not change with the orientation of the torus, as `b₀ + b₁ = 4` is even.
* The 3-sphere: a homology orientation is canonical exactly when the class of a point and the
  fundamental class determine it; it exists; and the canonical homology orientation of the
  sphere with the opposite orientation is the opposite one, as `b₀ + b₁ = 1` is odd.
-/

namespace Manifold

open AlgebraicTopology CategoryTheory Module IsCanonicalHomologyOrientation
open scoped Manifold

/-! ### The cap product with a cocycle of degree zero -/

section Cap

universe u

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- Value. The cap product of the constant cocycle `b` with an integral cycle `μ` is `b` times
the real class of `μ`; for `b = 1` it is the class of `μ`. -/
theorem isCapClass_constCocycle {μ : singularChain X (n + 0)}
    (hμ : IsCycle ℝ (singularChainComplexB ℝ X) n (singularChainToReal X n μ)) (b : ℝ) :
    IsCapClass μ (constCocycle X b)
      (b • cycleClass ℝ (singularChainComplexB ℝ X) n (singularChainToReal X n μ)) :=
  exists_cycles_eval_eq_cup_of_const hμ (constCocycle X b : singularCochain X ℝ 0) b fun _ => rfl

/-- Property. On a path-connected space the cap product of a cocycle `β` of degree zero with
an integral cycle `μ` is determined: it is `β(x₀) [μ]`, for any point `x₀`. -/
theorem IsCanonicalHomologyOrientation.IsCapClass.eq_smul
    [PathConnectedSpace X] {μ : singularChain X (n + 0)}
    (hμ : IsCycle ℝ (singularChainComplexB ℝ X) n (singularChainToReal X n μ))
    {β : singularCocyclesB ℝ X ℝ 0} {y : (singularChainComplexB ℝ X).homology n}
    (h : IsCapClass μ β y) (x₀ : X) :
    y = (β : singularCochain X ℝ 0) (SingularSimplex.vertexAt x₀) •
      cycleClass ℝ (singularChainComplexB ℝ X) n (singularChainToReal X n μ) := by
  obtain ⟨c, rfl, hc⟩ := h
  exact homologyπ_eq_smul_cycleClass_of_eval_eq_cup hμ (β : singularCochain X ℝ 0) _
    (fun τ => singularCocycles_zero_apply_eq β τ _) c hc

end Cap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Non-example. On a closed connected oriented manifold the zero class is not the cap product
of the cocycle `1` with the fundamental class: that cap product is the fundamental class, which
is not zero. -/
theorem not_isCapClass_constCocycle_one_zero [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [PathConnectedSpace M] {o : Orientation I M} {d : ℕ}
    {μ : singularChain M (d + 1 + 0)} (hμ : IsFundamentalCycle o μ) :
    ¬ IsCapClass μ (constCocycle M 1) (0 : (singularChainComplexB ℝ M).homology (d + 1)) := by
  intro h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have h1 := h.eq_smul hμ.isCycle_singularChainToReal x₀
  rw [constCocycle_apply, one_smul] at h1
  exact hμ.cycleClass_singularChainToReal_ne_zero h1.symm

/-! ### Dual families -/

/-- Example. On a closed oriented manifold `M` of dimension `d + 1`, the class `b [M]` is
Poincaré dual to the class `a [pt]` of degree zero whenever `a b = 1`: it is the cap product of
the constant cocycle `b`, which takes the value `a b = 1` on `a [pt]`, with the fundamental
class. -/
theorem isDualFamily_point [BoundarylessManifold I M] {o : Orientation I M} {d : ℕ}
    {μ₀ : singularChain M (d + 1)} (hμ₀ : IsFundamentalCycle o μ₀) (x₀ : M) {a b : ℝ}
    (hab : a * b = 1) :
    IsDualFamily o (p := d + 1) (q := 0) (fun _ : Fin 1 => a • pointClass ℝ x₀)
      (fun _ => b • cycleClass ℝ (singularChainComplexB ℝ M) (d + 1)
        (singularChainToReal M (d + 1) μ₀)) := by
  have h := exists_dual_zero_of_apply_eq hμ₀ x₀ (m := 1) rfl (a := a) (b := b)
    (x := fun _ => a • pointClass ℝ x₀)
    (y := fun _ => b • cycleClass ℝ (singularChainComplexB ℝ M) (d + 1)
      (singularChainToReal M (d + 1) μ₀)) (fun _ => rfl) (fun _ => rfl)
  rw [hab] at h
  exact h

/-- Property. On a closed connected oriented manifold `M` of dimension `d + 1` with a
fundamental cycle `μ₀`, a class `y` of degree `d + 1` that is Poincaré dual to a class `x` of
degree zero is `a⁻¹ [M]`, where `x = a [pt]` and `a ≠ 0`: the dual of the class of a point is
the fundamental class. -/
theorem IsCanonicalHomologyOrientation.IsDualFamily.exists_smul
    [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [PathConnectedSpace M] {o : Orientation I M} {d : ℕ}
    {μ₀ : singularChain M (d + 1)} (hμ₀ : IsFundamentalCycle o μ₀) (x₀ : M) {m : ℕ}
    {x : Fin m → (singularChainComplexB ℝ M).homology 0}
    {y : Fin m → (singularChainComplexB ℝ M).homology (d + 1)}
    (h : IsDualFamily o (p := d + 1) (q := 0) x y) (j : Fin m) :
    ∃ a : ℝ, a ≠ 0 ∧ x j = a • pointClass ℝ x₀ ∧
      y j = a⁻¹ • cycleClass ℝ (singularChainComplexB ℝ M) (d + 1)
        (singularChainToReal M (d + 1) μ₀) := by
  obtain ⟨μ, β, hμ, hcap, hkron⟩ := h
  obtain ⟨a, b, hab, hx, hy⟩ := exists_smul_of_dual_zero hμ₀ x₀ hμ (hcap j)
    ((hkron j j).trans (if_pos rfl))
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  refine ⟨a, ha, hx, ?_⟩
  rw [hy, eq_inv_of_mul_eq_one_right hab]

/-- Non-example. On a closed connected oriented manifold the class `-[M]` is not Poincaré dual
to the class of a point: the intersection number of `[pt]` with `-[M]` is `-1`. -/
theorem not_isDualFamily_point_neg [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [PathConnectedSpace M] {o : Orientation I M} {d : ℕ}
    {μ₀ : singularChain M (d + 1)} (hμ₀ : IsFundamentalCycle o μ₀) (x₀ : M) :
    ¬ IsDualFamily o (p := d + 1) (q := 0) (fun _ : Fin 1 => pointClass ℝ x₀)
      (fun _ => -cycleClass ℝ (singularChainComplexB ℝ M) (d + 1)
        (singularChainToReal M (d + 1) μ₀)) := by
  intro h
  obtain ⟨a, ha, hx, hy⟩ := h.exists_smul hμ₀ x₀ 0
  have hpt : pointClass ℝ x₀ ≠ 0 := by
    have := (pointClassBasisOfPathConnected ℝ (Fin 1) x₀).ne_zero 0
    rwa [pointClassBasisOfPathConnected_apply] at this
  have hne := hμ₀.cycleClass_singularChainToReal_ne_zero
  have h1 : ((1 : ℝ) - a) • pointClass ℝ x₀ = 0 := by
    rw [sub_smul, one_smul, ← hx, sub_self]
  have h2 : a = 1 := by
    rcases smul_eq_zero.1 h1 with h3 | h3
    · linarith
    · exact absurd h3 hpt
  subst h2
  have h4 : ((2 : ℝ)) • cycleClass ℝ (singularChainComplexB ℝ M) (d + 1)
      (singularChainToReal M (d + 1) μ₀) = 0 := by
    rw [two_smul]
    have h5 := hy
    rw [inv_one, one_smul] at h5
    exact (add_eq_zero_iff_neg_eq.2 h5)
  rcases smul_eq_zero.1 h4 with h3 | h3
  · norm_num at h3
  · exact hne h3

/-- Property. The empty family is Poincaré dual to the empty family exactly when the manifold
has a fundamental cycle of the dimension `p + q`. -/
theorem isDualFamily_empty_iff {o : Orientation I M} {p q : ℕ}
    (x : Fin 0 → (singularChainComplexB ℝ M).homology q)
    (y : Fin 0 → (singularChainComplexB ℝ M).homology p) :
    IsDualFamily o x y ↔ ∃ μ : singularChain M (p + q), IsFundamentalCycle o μ :=
  ⟨fun ⟨μ, _, hμ, _⟩ => ⟨μ, hμ⟩, fun ⟨μ, hμ⟩ =>
    ⟨μ, fun j => j.elim0, hμ, fun j => j.elim0, fun i => i.elim0⟩⟩

/-! ### Graded bases with Poincaré dual halves -/

/-- Property. A graded basis with Poincaré dual halves has as many vectors in degree `3` as in
degree `0`, and as many in degree `2` as in degree `1`: the Betti numbers of the manifold
satisfy `b₃ = b₀` and `b₂ = b₁`. -/
theorem IsCanonicalHomologyOrientation.IsSelfDualBasis.finrank_eq {o : Orientation I M} {k : ℕ → ℕ}
    {h : ∀ i, Module.Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i)}
    (hh : IsSelfDualBasis o h) :
    finrank ℝ ((singularChainComplexB ℝ M).homology 3) =
        finrank ℝ ((singularChainComplexB ℝ M).homology 0) ∧
      finrank ℝ ((singularChainComplexB ℝ M).homology 2) =
        finrank ℝ ((singularChainComplexB ℝ M).homology 1) := by
  obtain ⟨h₃, h₂, -⟩ := hh
  have e : ∀ i, finrank ℝ ((singularChainComplexB ℝ M).homology i) = k i := fun i => by
    rw [Module.finrank_eq_card_basis (h i), Fintype.card_fin]
  rw [e 3, e 0, e 2, e 1]
  exact ⟨h₃, h₂⟩

/-- Property. A manifold with a graded basis with Poincaré dual halves is of dimension three:
the duality is the cap product with a fundamental cycle, which is a 3-chain. -/
theorem IsCanonicalHomologyOrientation.IsSelfDualBasis.finrank_model_eq
    {o : Orientation I M} {k : ℕ → ℕ}
    {h : ∀ i, Module.Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i)}
    (hh : IsSelfDualBasis o h) : finrank ℝ E = 3 := by
  obtain ⟨-, -, ⟨μ, -, hμ, -⟩, -⟩ := hh
  exact hμ.1

/-- Property. On a closed connected oriented 3-manifold `M` with a fundamental cycle `μ₀`, a
graded basis with Poincaré dual halves has one vector `a [pt]` in degree `0`, with `a ≠ 0`, and
one vector `a⁻¹ [M]` in degree `3`: these are the bases `([pt], h, h^*, [M])` of the source, up
to a factor on `[pt]` and the inverse factor on `[M]`. -/
theorem IsCanonicalHomologyOrientation.IsSelfDualBasis.exists_smul
    [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [PathConnectedSpace M] {o : Orientation I M}
    {μ₀ : singularChain M 3} (hμ₀ : IsFundamentalCycle o μ₀) (x₀ : M) {k : ℕ → ℕ}
    {h : ∀ i, Module.Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i)}
    (hh : IsSelfDualBasis o h) :
    k 0 = 1 ∧ k 3 = 1 ∧ ∃ a : ℝ, a ≠ 0 ∧ (∀ j, h 0 j = a • pointClass ℝ x₀) ∧
      ∀ j, h 3 j = a⁻¹ • cycleClass ℝ (singularChainComplexB ℝ M) 3
        (singularChainToReal M 3 μ₀) := by
  obtain ⟨h₃, -, hd, -⟩ := hh
  have hk0 : k 0 = 1 := by
    have h1 := (Module.finrank_eq_card_basis (h 0)).symm.trans (Module.finrank_eq_card_basis
      (pointClassBasisOfPathConnected ℝ (Fin 1) x₀))
    simpa using h1
  have hk3 : k 3 = 1 := h₃.trans hk0
  have hs0 : Subsingleton (Fin (k 0)) := by rw [hk0]; infer_instance
  have hs3 : Subsingleton (Fin (k 3)) := by rw [hk3]; infer_instance
  obtain ⟨a, ha, hx, hy⟩ := IsDualFamily.exists_smul (d := 2) hμ₀ x₀ hd ⟨0, by omega⟩
  refine ⟨hk0, hk3, a, ha, fun j => ?_, fun j => ?_⟩
  · rw [Subsingleton.elim j ⟨0, by omega⟩]
    exact hx
  · rw [Subsingleton.elim j (Fin.cast h₃.symm ⟨0, by omega⟩)]
    exact hy

/-! ### The canonical homology orientation -/

/-- Property. A closed oriented 3-manifold has at most one canonical homology orientation. -/
theorem IsCanonicalHomologyOrientation.unique {o : Orientation I M} {ω ω' : HomologyOrientation M}
    (hω : IsCanonicalHomologyOrientation o ω) (hω' : IsCanonicalHomologyOrientation o ω') :
    ω = ω' := by
  obtain ⟨k, h, hh⟩ := hω.2.2.2.1
  exact (hω.2.2.2.2 k h hh).unique (hω'.2.2.2.2 k h hh)

/-- Non-example. The opposite of the canonical homology orientation is not canonical. -/
theorem IsCanonicalHomologyOrientation.not_neg {o : Orientation I M} {ω : HomologyOrientation M}
    (hω : IsCanonicalHomologyOrientation o ω) : ¬ IsCanonicalHomologyOrientation o (-ω) :=
  fun hω' => Module.Ray.ne_neg_self ω (hω.unique hω')

/-- Property. A manifold with a canonical homology orientation is of dimension three, and its
Betti numbers satisfy `b₃ = b₀` and `b₂ = b₁`. -/
theorem IsCanonicalHomologyOrientation.finrank_eq {o : Orientation I M}
    {ω : HomologyOrientation M} (hω : IsCanonicalHomologyOrientation o ω) :
    finrank ℝ E = 3 ∧
      finrank ℝ ((singularChainComplexB ℝ M).homology 3) =
        finrank ℝ ((singularChainComplexB ℝ M).homology 0) ∧
      finrank ℝ ((singularChainComplexB ℝ M).homology 2) =
        finrank ℝ ((singularChainComplexB ℝ M).homology 1) := by
  obtain ⟨k, h, hh⟩ := hω.2.2.2.1
  exact ⟨hh.finrank_model_eq, hh.finrank_eq⟩

/-- Non-example. A manifold that is not compact, such as `ℝ³`, has no canonical homology
orientation. -/
theorem not_isCanonicalHomologyOrientation_of_noncompactSpace [NoncompactSpace M]
    (o : Orientation I M) (ω : HomologyOrientation M) : ¬ IsCanonicalHomologyOrientation o ω :=
  fun hω => not_compactSpace_iff.2 ‹NoncompactSpace M› hω.2.1

/-- Non-example. The 2-sphere, which is closed but not of dimension three, has no canonical
homology orientation. -/
theorem not_isCanonicalHomologyOrientation_sphere_two
    (o : Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (ω : HomologyOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ IsCanonicalHomologyOrientation o ω := fun hω => by
  have h := hω.finrank_eq.1
  rw [finrank_euclideanSpace_fin] at h
  norm_num at h

/-! ### Independence of the bases, and the opposite orientation -/

/-- Property. If one graded basis of the homology of a closed oriented 3-manifold has Poincaré
dual halves and there is no homology above degree three, then it decides: a homology orientation
is canonical exactly when that basis determines it.  Another choice of the bases of `H_0` and
`H_1` changes the dual bases contragrediently, so the determinant of the change is one. -/
theorem IsCanonicalHomologyOrientation.IsSelfDualBasis.isCanonical_iff [T2Space M] [CompactSpace M]
    [FiniteDimensional ℝ E] [BoundarylessManifold I M] {o : Orientation I M} {k : ℕ → ℕ}
    {h : ∀ i, Module.Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i)}
    (hh : IsSelfDualBasis o h) (h4 : ∀ i, 4 ≤ i → k i = 0) (ω : HomologyOrientation M) :
    IsCanonicalHomologyOrientation o ω ↔ ω.IsPositive h := by
  refine ⟨fun hc => hc.2.2.2.2 k h hh, fun hω =>
    ⟨inferInstance, inferInstance, inferInstance, ⟨k, h, hh⟩, fun k' h' hh' => ?_⟩⟩
  obtain rfl : k' = k := HomologyOrientation.card_eq_of_bases h' h
  obtain ⟨h₃, h₂, ⟨μ, β, hμ, hy, hδ⟩, ⟨ν, γ, hν, hz, hε⟩⟩ := hh
  obtain ⟨_, _, ⟨μ', β', hμ', hy', hδ'⟩, ⟨ν', γ', hν', hz', hε'⟩⟩ := hh'
  refine hω.of_det_four h4 ?_
  have e₀ : (h 0).det (h' 0) * (h 3).det (h' 3) = 1 := by
    have e := det_mul_det_eq_one_of_dual (p := 2) (h 0) (h' 0)
      ((h 3).reindex (finCongr h₃)) ((h' 3).reindex (finCongr h₃))
      (hμ.exists_boundary_eq_sub hμ') hμ.boundary_eq_zero hδ hδ'
      (fun i => by simpa [IsCapClass, Module.Basis.reindex_apply] using hy i)
      (fun i => by simpa [IsCapClass, Module.Basis.reindex_apply] using hy' i)
    rw [Module.Basis.det_reindex] at e
    simpa [Function.comp_def, Module.Basis.reindex_apply] using e
  have e₁ : (h 1).det (h' 1) * (h 2).det (h' 2) = 1 := by
    have e := det_mul_det_eq_one_of_dual (p := 1) (h 1) (h' 1)
      ((h 2).reindex (finCongr h₂)) ((h' 2).reindex (finCongr h₂))
      (hν.exists_boundary_eq_sub hν') hν.boundary_eq_zero hε hε'
      (fun i => by simpa [IsCapClass, Module.Basis.reindex_apply] using hz i)
      (fun i => by simpa [IsCapClass, Module.Basis.reindex_apply] using hz' i)
    rw [Module.Basis.det_reindex] at e
    simpa [Function.comp_def, Module.Basis.reindex_apply] using e
  have : (h 0).det (h' 0) * (h 1).det (h' 1) * (h 2).det (h' 2) * (h 3).det (h' 3) = 1 := by
    linear_combination ((h 1).det (h' 1) * (h 2).det (h' 2)) * e₀ + e₁
  exact one_pos.trans_eq this.symm

/-- The negative of the cap product with a cycle is the cap product with the negative cycle. -/
theorem IsCanonicalHomologyOrientation.IsCapClass.neg {X : Type} [TopologicalSpace X] {p q : ℕ}
    {μ : singularChain X (p + q)} {β : singularCocyclesB ℝ X ℝ q}
    {y : (singularChainComplexB ℝ X).homology p} (h : IsCapClass μ β y) :
    IsCapClass (-μ) β (-y) := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨-c, map_neg _ c, fun φ => ?_⟩
  rw [map_neg, map_neg, hc, map_neg]

/-- Property. If a graded basis has Poincaré dual halves for `o`, negating its vectors of the
degrees `2` and `3` gives one with Poincaré dual halves for `-o`. -/
theorem IsCanonicalHomologyOrientation.IsSelfDualBasis.neg {o : Orientation I M} {k : ℕ → ℕ}
    {h h' : ∀ i, Module.Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i)}
    (hh : IsSelfDualBasis o h) (hneg : ∀ i, i = 2 ∨ i = 3 → ∀ j, h' i j = -h i j)
    (hkeep : ∀ i, i ≠ 2 → i ≠ 3 → ∀ j, h' i j = h i j) : IsSelfDualBasis (-o) h' := by
  obtain ⟨h₃, h₂, ⟨μ, β, hμ, hy, hδ⟩, ⟨ν, γ, hν, hz, hε⟩⟩ := hh
  refine ⟨h₃, h₂, ⟨-μ, β, hμ.neg, fun j => ?_, fun i j => ?_⟩,
    ⟨-ν, γ, hν.neg, fun j => ?_, fun i j => ?_⟩⟩
  · beta_reduce
    rw [hneg 3 (Or.inr rfl)]
    exact (hy j).neg
  · rw [hkeep 0 (by norm_num) (by norm_num)]
    exact hδ i j
  · beta_reduce
    rw [hneg 2 (Or.inl rfl)]
    exact (hz j).neg
  · rw [hkeep 1 (by norm_num) (by norm_num)]
    exact hε i j

/-- Property. The opposite orientation of `M` has the canonical homology orientation
`(-1) ^ (b₀(M) + b₁(M)) ω_M`. -/
theorem IsCanonicalHomologyOrientation.neg_orientation {o : Orientation I M}
    {ω : HomologyOrientation M} (hω : IsCanonicalHomologyOrientation o ω) :
    IsCanonicalHomologyOrientation (-o)
      ((-1 : ℝˣ) ^ (finrank ℝ ((singularChainComplexB ℝ M).homology 0) +
        finrank ℝ ((singularChainComplexB ℝ M).homology 1)) • ω) := by
  obtain ⟨ht, hc, hb, ⟨k, h, hh⟩, hall⟩ := hω
  have hdual : ∀ {k : ℕ → ℕ}
      (g : ∀ i, Module.Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i)),
      ∃ g' : ∀ i, Module.Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i),
        (∀ i, i = 2 ∨ i = 3 → ∀ j, g' i j = -g i j) ∧
          ∀ i, i ≠ 2 → i ≠ 3 → ∀ j, g' i j = g i j := fun {k} g =>
    ⟨fun i => if i = 2 ∨ i = 3 then (g i).unitsSMul (fun _ => -1) else g i,
      fun i hi j => by simp [hi, Module.Basis.unitsSMul_apply], fun i h2 h3 j => by simp [h2, h3]⟩
  refine ⟨ht, hc, hb, ?_, fun k' g hg => ?_⟩
  · obtain ⟨h', hn, hk⟩ := hdual h
    exact ⟨k, h', hh.neg hn hk⟩
  · obtain ⟨g', hn, hk⟩ := hdual g
    have hoo : -(-o) = o := by
      obtain ⟨f, hf⟩ := o
      show Orientation.neg (Orientation.neg ⟨f, hf⟩) = _
      simp only [Orientation.neg, Orientation.mk.injEq]
      exact funext fun x => neg_neg (f x)
    have hg' : IsSelfDualBasis o g' := hoo ▸ hg.neg hn hk
    have hpos := HomologyOrientation.IsPositive.of_neg_two_degrees (a := 2) (b := 3) (h' := g)
      (hall k' g' hg') (by norm_num) (fun i hi j => (neg_eq_iff_eq_neg.2 (hn i hi j)).symm)
      (fun i h2 h3 j => (hk i h2 h3 j).symm)
    obtain ⟨h₃, h₂, -⟩ := hg
    have e : ∀ i, finrank ℝ ((singularChainComplexB ℝ M).homology i) = k' i := fun i => by
      rw [Module.finrank_eq_card_basis (g i), Fintype.card_fin]
    rwa [e 0, e 1, show k' 0 + k' 1 = k' 2 + k' 3 by omega]

/-! ### The 3-torus -/

section Torus

open FlatTorus

/-- Value. On the 3-torus the tori of two coordinates, in the cyclic order, are Poincaré dual to
the circles of the third: the intersection number of the circle `x` with the torus `y z` is one. -/
theorem isDualFamily_torus :
    IsDualFamily (FlatTorus.orientation 3) (p := 2) (q := 1) coordCircleClass coordTorusClass :=
  ⟨cubeCycle 3, windingCocycle, isFundamentalCycle_cubeCycle 2,
    exists_cycles_eval_eq_cup_coordTorusClass, kronecker_windingCocycle_coordCircleClass⟩

/-- Non-example. The negatives of the coordinate tori are not Poincaré dual to the circles. -/
theorem not_isDualFamily_torus_neg :
    ¬ IsDualFamily (FlatTorus.orientation 3) (p := 2) (q := 1) coordCircleClass
      (fun i => -coordTorusClass i) := by
  rintro ⟨μ, β, hμ, hy, hδ⟩
  have := isPathConnected_torus 3
  obtain ⟨h, -, h1, h2, -⟩ := exists_gradedBasis_three 0
  have h0 := isFundamentalCycle_cubeCycle 2
  have e : -coordTorusClass 0 = coordTorusClass 0 := eq_of_eval_eq_cup (p := 1)
    (h0.exists_boundary_eq_sub hμ) h0.boundary_eq_zero
    (singularCohomologyB.kronecker_injective_of_field ℝ (FlatTorus 3) ℝ 1 ((h 1).ext fun i => by
      erw [h1 i]
      exact (hδ i 0).trans (kronecker_windingCocycle_coordCircleClass i 0).symm))
    (hy 0) (exists_cycles_eval_eq_cup_coordTorusClass 0)
  have ht : coordTorusClass 0 = 0 := by
    have e2 : (2 : ℝ) • coordTorusClass 0 = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.1 e
    exact (smul_eq_zero.1 e2).resolve_left two_ne_zero
  exact (h 2).ne_zero _ ((h2 (0 : Fin 3)).trans ht)

variable {x₀ : FlatTorus 3}
  {h : ∀ i, Module.Basis (Fin (bettiThree i)) ℝ
    ((singularChainComplexB ℝ (FlatTorus 3)).homology i)}

/-- Example. On the 3-torus the point, the circles, the tori and the fundamental class form a
graded basis with Poincaré dual halves. -/
theorem isSelfDualBasis_torus (h0 : ∀ j, h 0 j = pointClass ℝ x₀)
    (h1 : ∀ j, h 1 j = coordCircleClass j) (h2 : ∀ j, h 2 j = coordTorusClass j)
    (h3 : ∀ j, h 3 j = cycleClass ℝ (singularChainComplexB ℝ (FlatTorus 3)) 3
      (singularChainToReal (FlatTorus 3) 3 (cubeCycle 3))) :
    IsSelfDualBasis (FlatTorus.orientation 3) h := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have hd := isDualFamily_point (d := 2) (isFundamentalCycle_cubeCycle 2) x₀
      (a := 1) (b := 1) (mul_one 1)
    simp only [one_smul] at hd
    obtain ⟨μ, β, hμ, hc, hk⟩ := hd
    refine ⟨μ, β, hμ, fun j => ?_, fun i j => ?_⟩
    · rw [show (fun j => h 3 (Fin.cast _ j)) j = _ from h3 _]
      exact hc j
    · rw [h0 i]
      exact hk i j
  · obtain ⟨μ, β, hμ, hc, hk⟩ := isDualFamily_torus
    refine ⟨μ, β, hμ, fun j => ?_, fun i j => ?_⟩
    · rw [show (fun j => h 2 (Fin.cast _ j)) j = _ from h2 _]
      exact hc j
    · rw [h1 i]
      exact hk i j

/-- Value. On the 3-torus a homology orientation is canonical exactly when the point, the three
circles, the three tori and the fundamental class, in this order, determine it. -/
theorem isCanonicalHomologyOrientation_torus_iff (h0 : ∀ j, h 0 j = pointClass ℝ x₀)
    (h1 : ∀ j, h 1 j = coordCircleClass j) (h2 : ∀ j, h 2 j = coordTorusClass j)
    (h3 : ∀ j, h 3 j = cycleClass ℝ (singularChainComplexB ℝ (FlatTorus 3)) 3
      (singularChainToReal (FlatTorus 3) 3 (cubeCycle 3)))
    (ω : HomologyOrientation (FlatTorus 3)) :
    IsCanonicalHomologyOrientation (FlatTorus.orientation 3) ω ↔ ω.IsPositive h :=
  (isSelfDualBasis_torus h0 h1 h2 h3).isCanonical_iff
    (fun _ hi => Nat.choose_eq_zero_of_lt hi) ω

/-- Example. The 3-torus has a canonical homology orientation. -/
theorem exists_isCanonicalHomologyOrientation_torus :
    ∃ ω : HomologyOrientation (FlatTorus 3),
      IsCanonicalHomologyOrientation (FlatTorus.orientation 3) ω := by
  obtain ⟨h, h0, h1, h2, h3⟩ := exists_gradedBasis_three 0
  obtain ⟨ω, hω⟩ := HomologyOrientation.exists_isPositive h ((Set.finite_lt_nat 4).subset
    fun i hi => show i < 4 from not_le.1 fun h4 => hi (Nat.choose_eq_zero_of_lt h4))
  exact ⟨ω, (isCanonicalHomologyOrientation_torus_iff h0 h1 h2 h3 ω).2 hω⟩

/-- Value. The 3-torus with the opposite orientation has the same canonical homology
orientation, as `b₀ + b₁ = 4` is even. -/
theorem IsCanonicalHomologyOrientation.neg_torus {ω : HomologyOrientation (FlatTorus 3)}
    (hω : IsCanonicalHomologyOrientation (FlatTorus.orientation 3) ω) :
    IsCanonicalHomologyOrientation (-FlatTorus.orientation 3) ω := by
  obtain ⟨h, -⟩ := exists_gradedBasis_three 0
  have e : ∀ i, finrank ℝ ((singularChainComplexB ℝ (FlatTorus 3)).homology i) = Nat.choose 3 i :=
    fun i => (Module.finrank_eq_card_basis (h i)).trans (Fintype.card_fin _)
  have h' := hω.neg_orientation
  rw [e 0, e 1] at h'
  simpa [pow_succ] using h'

end Torus

/-! ### The 3-sphere -/

section Sphere

variable {o : Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {μ₀ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
  {k : ℕ → ℕ}

/-- Example. On the 3-sphere with an orientation `o`, a graded basis formed by the class of a
point and the fundamental class has Poincaré dual halves: the fundamental class is the dual of
the class of a point, and the homology of the degrees `1` and `2` vanishes. -/
theorem isSelfDualBasis_sphere (hμ₀ : IsFundamentalCycle o μ₀)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ
      ((singularChainComplexB ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).homology i))
    (h0 : ∀ j, h 0 j = pointClass ℝ x₀)
    (h3 : ∀ j, h 3 j = cycleClass ℝ
      (singularChainComplexB ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) 3
        (singularChainToReal _ 3 μ₀)) : IsSelfDualBasis o h := by
  obtain ⟨hk0, hk1, hk2, hk3, -⟩ := card_basis_sphereThree h
  refine ⟨hk3.trans hk0.symm, hk2.trans hk1.symm, ?_,
    ⟨μ₀, fun j => (Fin.cast hk1 j).elim0, hμ₀, fun j => (Fin.cast hk1 j).elim0,
      fun i => (Fin.cast hk1 i).elim0⟩⟩
  have hd := exists_dual_zero_of_apply_eq (d := 2) hμ₀ x₀ (a := 1) (b := 1) hk0 (x := h 0)
    (y := fun j => h 3 (Fin.cast (hk3.trans hk0.symm).symm j))
    (fun j => by rw [h0, one_smul]) (fun j => by rw [h3, one_smul])
  rw [mul_one] at hd
  exact hd

/-- Value. On the 3-sphere with an orientation `o`, a homology orientation is the canonical one
exactly when it is determined by a graded basis formed by the class of a point and the
fundamental class: `ω_{S³}` is the orientation of the basis `([pt], [S³])`. -/
theorem isCanonicalHomologyOrientation_sphere_iff (hμ₀ : IsFundamentalCycle o μ₀)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ
      ((singularChainComplexB ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).homology i))
    (h0 : ∀ j, h 0 j = pointClass ℝ x₀)
    (h3 : ∀ j, h 3 j = cycleClass ℝ
      (singularChainComplexB ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) 3
        (singularChainToReal _ 3 μ₀))
    (ω : HomologyOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsCanonicalHomologyOrientation o ω ↔ ω.IsPositive h := by
  have hself := isSelfDualBasis_sphere hμ₀ x₀ h h0 h3
  refine ⟨fun hc => hc.2.2.2.2 k h hself, fun hω =>
    ⟨inferInstance, inferInstance, inferInstance, ⟨k, h, hself⟩, fun k' h' hh' => ?_⟩⟩
  obtain ⟨-, -, a, ha, h0', h3'⟩ := hh'.exists_smul hμ₀ x₀
  exact hω.sphereThree_of_smul h0 h3 (by rw [mul_inv_cancel₀ ha]; exact one_pos) h0' h3'

/-- Example. The 3-sphere with its standard orientation has a canonical homology
orientation. -/
theorem exists_isCanonicalHomologyOrientation_sphere :
    ∃ ω : HomologyOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsCanonicalHomologyOrientation (sphereOrientation 3) ω := by
  have hμ₀ := isFundamentalCycle_sphereTriangulation 3
  obtain ⟨k, h, h0, h3, hfin⟩ := exists_gradedBasis_sphereThree
    (⟨EuclideanSpace.single 0 1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    hμ₀.cycleClass_singularChainToReal_ne_zero
  obtain ⟨ω, hω⟩ := HomologyOrientation.exists_isPositive h hfin
  exact ⟨ω, (isCanonicalHomologyOrientation_sphere_iff hμ₀ _ h h0 h3 ω).2 hω⟩

/-- Value. Reversing the orientation of the 3-sphere reverses its canonical homology
orientation: `ω_{-M} = (-1) ^ (b₀(M) + b₁(M)) ω_M`, and `b₀(S³) + b₁(S³) = 1`. -/
theorem IsCanonicalHomologyOrientation.neg_sphere
    {ω : HomologyOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hω : IsCanonicalHomologyOrientation (sphereOrientation 3) ω) :
    IsCanonicalHomologyOrientation (-sphereOrientation 3) (-ω) := by
  have hμ₀ := isFundamentalCycle_sphereTriangulation 3
  have hne := hμ₀.cycleClass_singularChainToReal_ne_zero
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨k, h, h0, h3, -⟩ := exists_gradedBasis_sphereThree x₀ hne
  have hpos := (isCanonicalHomologyOrientation_sphere_iff hμ₀ x₀ h h0 h3 ω).1 hω
  have hμ₁ := hμ₀.neg
  have hne' := hμ₁.cycleClass_singularChainToReal_ne_zero
  obtain ⟨k', h', h0', h3', -⟩ := exists_gradedBasis_sphereThree x₀ hne'
  refine (isCanonicalHomologyOrientation_sphere_iff hμ₁ x₀ h' h0' h3' (-ω)).2 ?_
  refine hpos.sphereThree_neg_of_smul (a := 1) (b := -1) h0 h3 (by norm_num)
    (fun j => by rw [h0', one_smul]) (fun j => ?_)
  have e1 : singularChainToReal (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (2 + 1)
      (-(sphereTriangulationOrientation 3).singularChain) =
      -singularChainToReal (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (2 + 1)
        (sphereTriangulationOrientation 3).singularChain := map_neg _ _
  have e2 := cycleClass_neg ℝ (2 + 1) _ hμ₀.isCycle_singularChainToReal
  exact (h3' j).trans (((congrArg (cycleClass ℝ _ (2 + 1)) e1).trans e2).trans
    (neg_one_smul ℝ _).symm)

end Sphere

end Manifold
