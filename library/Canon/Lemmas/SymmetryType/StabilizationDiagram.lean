/-
The stabilizations of a symmetry type and the diagrams of compact Lie groups that define them.
-/
import Canon.Lemmas.Lie.CompactMatrixGroup
import Canon.Lemmas.SymmetryType.StabilizationSphere

/-!
# Stabilizations and diagrams of compact Lie groups

Freed and Hopkins extend a symmetry type `(H_n, ρ_n)` by compact Lie groups `H_m`, `m > n`, with
homomorphisms `ρ_m : H_m → O(m)` and `i_m : H_m → H_{m+1}`, in a diagram over the sequence of the
orthogonal groups whose squares are pullbacks, and conclude that `H_{m+1}` acts transitively on the
`m`-sphere.  The stabilizations of the library ask that the image of `ρ_m` contains `SO(m)`.  This
is the same condition.

## Main definitions

* `SymmetryType.StabilizationDiagram S`: the diagrams of compact Lie groups that extend `S`.
* `SymmetryType.Stabilization.diagram`: the diagram of a stabilization.

## Main result

* `SymmetryType.Stabilization.bijOn_diagram`: the stabilizations are the diagrams for which the
  groups `H_{m+1}` act transitively on the `m`-spheres.
-/

open Matrix Metric
open scoped Manifold ContDiff

universe u

namespace SymmetryType

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H]

/-- A diagram of compact Lie groups `H_n → H_{n+1} → ⋯` over the orthogonal groups
`O(n) → O(n + 1) → ⋯`, with pullback squares, that begins with the given symmetry type. -/
structure StabilizationDiagram (S : SymmetryType n H) where
  /-- The group `H_{n+k}`. -/
  (group : ℕ → Type u)
  /-- The group structure of `H_{n+k}`. -/
  [instGroup : ∀ k, Group (group k)]
  /-- The topology of `H_{n+k}`. -/
  [instTopologicalSpace : ∀ k, TopologicalSpace (group k)]
  /-- The homomorphism `ρ_{n+k} : H_{n+k} → O(n + k)`. -/
  (ρ : ∀ k, MonoidHom (group k) (orthogonalGroup (Fin (n + k)) ℝ))
  /-- The identification of the given group with `H_n`. -/
  equiv : H ≃* group 0
  /-- The homomorphism `i_{n+k} : H_{n+k} → H_{n+k+1}`. -/
  (incl : ∀ k, MonoidHom (group k) (group (k + 1)))
  /-- The group `H_{n+k}` is compact. -/
  compactSpace : ∀ k, CompactSpace (group k)
  /-- The group `H_{n+k}` is a Lie group. -/
  exists_lieGroup : ∀ k, ∃ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (group k)),
    LieGroup (𝓡 d) ∞ (group k)
  /-- The homomorphisms `ρ_{n+k}` are continuous. -/
  continuous_ρ : ∀ k, Continuous (ρ k)
  /-- The homomorphisms `i_{n+k}` are continuous. -/
  continuous_incl : ∀ k, Continuous (incl k)
  /-- The identification of the given group with `H_n` is continuous. -/
  continuous_equiv : Continuous equiv
  /-- The identification of the given group with `H_n` carries `ρ` to `ρ_n`. -/
  ρ_equiv : ∀ h, ρ 0 (equiv h) = S.ρ h
  /-- The squares commute. -/
  ρ_incl : ∀ k h, ρ (k + 1) (incl k h) = orthogonalGroup.succEmbedding (n + k) (ρ k h)
  /-- The squares are pullbacks. -/
  bijective : ∀ k, Function.Bijective fun h => (⟨(incl k h, ρ k h), ρ_incl k h⟩ :
    {p : group (k + 1) × orthogonalGroup (Fin (n + k)) ℝ //
      ρ (k + 1) p.1 = orthogonalGroup.succEmbedding (n + k) p.2})

namespace StabilizationDiagram

variable {S : SymmetryType n H} (D : S.StabilizationDiagram) (k : ℕ)

instance instGroupGroup : Group (D.group k) :=
  D.instGroup k

instance instTopologicalSpaceGroup : TopologicalSpace (D.group k) :=
  D.instTopologicalSpace k

instance instCompactSpaceGroup : CompactSpace (D.group k) :=
  D.compactSpace k

/-- The groups `H_{m+1}` act transitively on the unit spheres of `ℝ^{m+1}` for `m ≥ 1`. -/
def IsTransitive : Prop :=
  ∀ k, 0 < n + k → ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (n + k + 1))) 1, ∃ g,
    (D.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) *ᵥ Pi.single 0 1 = v.1.ofLp

variable {D}

/-- If the groups act transitively on the spheres, so do their elements of determinant `1`. -/
private theorem IsTransitive.exists_det_eq_one (h : D.IsTransitive) (hk : 0 < n + k)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + k + 1))) 1) :
    ∃ g, (D.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) *ᵥ Pi.single 0 1 =
      v.1.ofLp ∧ (D.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ).det = 1 := by
  let M (g : D.group (k + 1)) : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ := D.ρ (k + 1) g
  have hM (a b : D.group (k + 1)) : M (a * b) = M a * M b := congrArg Subtype.val (map_mul _ a b)
  have hM1 : M 1 = 1 := congrArg Subtype.val (map_one (D.ρ (k + 1)))
  have hcont : Continuous M := continuous_subtype_val.comp (D.continuous_ρ (k + 1))
  have hdet (g : D.group (k + 1)) : (M g).det = 1 ∨ (M g).det = -1 := by
    have := congrArg det ((mem_orthogonalGroup_iff _ _).1 (D.ρ (k + 1) g).2)
    rw [det_mul, det_transpose, det_one] at this
    exact mul_self_eq_one_iff.1 this
  let c (g : D.group (k + 1)) : EuclideanSpace ℝ (Fin (n + k + 1)) :=
    WithLp.toLp 2 (M g *ᵥ Pi.single 0 1)
  have hc : Continuous c := (PiLp.continuous_toLp 2 _).comp
    (hcont.matrix_mulVec continuous_const)
  have hclosed (d : ℝ) : IsClosed (c '' {g | (M g).det = d}) :=
    ((isClosed_eq hcont.matrix_det continuous_const).isCompact.image hc).isClosed
  obtain ⟨g, hg⟩ := h k hk v
  obtain h1 | h1 := hdet g
  · exact ⟨g, hg, h1⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + k + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + k + 1)
  obtain ⟨w, -, ⟨a, ha, haw⟩, b, hb, hbw⟩ := isPreconnected_closed_iff.1
    (isPreconnected_sphere hrank 0 1) _ _ (hclosed 1) (hclosed (-1)) (fun w hw => by
      obtain ⟨g, hg⟩ := h k hk ⟨w, hw⟩
      exact (hdet g).imp (fun h => ⟨g, h, WithLp.ofLp_injective 2 hg⟩)
        fun h => ⟨g, h, WithLp.ofLp_injective 2 hg⟩)
    ⟨c 1, by
      rw [mem_sphere_zero_iff_norm]
      change ‖WithLp.toLp 2 (M 1 *ᵥ Pi.single 0 1)‖ = 1
      rw [hM1, one_mulVec]
      exact (PiLp.norm_single 2 (fun _ => ℝ) 0 1).trans norm_one, 1, by simp [hM1], rfl⟩
    ⟨v, v.2, g, h1, WithLp.ofLp_injective 2 hg⟩
  have hab : M a *ᵥ Pi.single 0 1 = M b *ᵥ Pi.single 0 1 :=
    congrArg WithLp.ofLp (haw.trans hbw.symm)
  refine ⟨g * (a⁻¹ * b), ?_, ?_⟩
  · change M (g * (a⁻¹ * b)) *ᵥ _ = _
    rw [hM, hM, ← mulVec_mulVec, ← mulVec_mulVec, ← hab, mulVec_mulVec _ (M a⁻¹), ← hM,
      inv_mul_cancel, hM1, one_mulVec]
    exact hg
  · change (M (g * (a⁻¹ * b))).det = 1
    have : (M a⁻¹).det * (M a).det = 1 := by rw [← det_mul, ← hM, inv_mul_cancel, hM1, det_one]
    rw [hM, hM, det_mul, det_mul, h1, hb]
    rw [ha, mul_one] at this
    simp [this]

/-- If the groups act transitively on the spheres, then their images contain the special
orthogonal groups. -/
theorem IsTransitive.specialOrthogonal_le (h : D.IsTransitive) (k : ℕ) :
    ∀ A ∈ specialOrthogonalGroup (Fin (n + k)) ℝ,
      ∃ h, (D.ρ k h : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) = A := by
  induction k with
  | zero =>
    intro A hA
    obtain ⟨g, hg⟩ := S.specialOrthogonal_le A hA
    exact ⟨D.equiv g, by rw [D.ρ_equiv, hg]⟩
  | succ k ih =>
    intro A hA
    obtain hk | hk := Nat.eq_zero_or_pos (n + k)
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hk
      refine ⟨1, ?_⟩
      rw [map_one]
      ext i j
      have : A 0 0 = 1 := (det_fin_one A).symm.trans (mem_specialOrthogonalGroup_iff.1 hA).2
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, this]
      rfl
    · have hA' := mem_specialOrthogonalGroup_iff.1 hA
      obtain ⟨g, hg, hdet⟩ := h.exists_det_eq_one k hk ⟨WithLp.toLp 2 (A *ᵥ Pi.single 0 1), by
        rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
          ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial,
          dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
          (mem_orthogonalGroup_iff' _ _).1 hA'.1, one_mulVec, single_dotProduct]
        simp⟩
      replace hg : (D.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) *ᵥ
        Pi.single 0 1 = A *ᵥ Pi.single 0 1 := hg
      let B : orthogonalGroup (Fin (n + k + 1)) ℝ := (D.ρ (k + 1) g)⁻¹ * ⟨A, hA'.1⟩
      have hBA : (B : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) =
          (D.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ)ᵀ * A := rfl
      have hB : (B : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) 0 0 = 1 := by
        have h0 : (B : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) *ᵥ Pi.single 0 1 =
            Pi.single 0 1 := by
          rw [hBA, ← mulVec_mulVec, ← hg, mulVec_mulVec,
            (mem_orthogonalGroup_iff' _ _).1 (D.ρ (k + 1) g).2, one_mulVec]
        simpa using congrFun h0 0
      obtain ⟨A', hA'B⟩ := orthogonalGroup.mem_range_succEmbedding_iff.2 hB
      obtain ⟨x, hx⟩ := ih A' (mem_specialOrthogonalGroup_iff.2 ⟨A'.2, by
        rw [← orthogonalGroup.det_succEmbedding, hA'B, hBA, det_mul, det_transpose, hdet,
          one_mul]
        exact hA'.2⟩)
      refine ⟨g * D.incl k x, ?_⟩
      have hx' : D.ρ k x = A' := Subtype.ext hx
      rw [map_mul, D.ρ_incl, hx', hA'B]
      change ((D.ρ (k + 1) g * ((D.ρ (k + 1) g)⁻¹ * ⟨A, hA'.1⟩) :
        orthogonalGroup (Fin (n + k + 1)) ℝ) : Matrix _ _ ℝ) = A
      rw [mul_inv_cancel_left]

end StabilizationDiagram

namespace Stabilization

variable {S : SymmetryType n H}

/-- The diagram of a stabilization. -/
def diagram (T : S.Stabilization) : S.StabilizationDiagram where
  group := T.group
  instGroup := T.instGroup
  instTopologicalSpace := T.instTopologicalSpace
  ρ := T.ρ
  equiv := T.equiv
  incl := T.incl
  compactSpace := T.compactSpace
  exists_lieGroup k :=
    have := T.isTopologicalGroup k
    have := T.compactSpace k
    LieGroup.exists_lieGroup_iff_exists_injective.2 (T.exists_faithful k)
  continuous_ρ := T.continuous_ρ
  continuous_incl := T.continuous_incl
  continuous_equiv := T.continuous_equiv
  ρ_equiv := T.ρ_equiv
  ρ_incl := T.ρ_incl
  bijective k := by
    refine Function.bijective_iff_existsUnique _ |>.2 fun ⟨⟨g, A⟩, h⟩ => ?_
    simpa only [Subtype.mk.injEq, Prod.mk.injEq] using T.existsUnique_incl_eq k g A h

/-- **The stabilizations of a symmetry type** are the diagrams of compact Lie groups with pullback
squares over the orthogonal groups for which the groups `H_{m+1}` act transitively on the
`m`-spheres, `m ≥ 1`. -/
theorem bijOn_diagram (S : SymmetryType n H) :
    Set.BijOn (diagram : S.Stabilization → S.StabilizationDiagram) Set.univ
      {D | D.IsTransitive} := by
  refine ⟨fun T _ k hk v => ?_, fun T _ T' _ h => ?_, fun D hD => ?_⟩
  · obtain ⟨g, hg⟩ := T.exists_ρ_apply_zero_eq hk (v := v.1.ofLp) (by
      have h := real_inner_self_eq_norm_sq v.1
      rwa [mem_sphere_zero_iff_norm.1 v.2, one_pow, PiLp.inner_apply] at h)
    exact ⟨g, by rw [mulVec_single_one]; exact funext hg⟩
  · cases T
    cases T'
    cases h
    rfl
  · exact ⟨{ group := D.group
             instGroup := D.instGroup
             instTopologicalSpace := D.instTopologicalSpace
             ρ := D.ρ
             equiv := D.equiv
             incl := D.incl
             ρ_equiv := D.ρ_equiv
             ρ_incl := D.ρ_incl
             existsUnique_incl_eq k g A h := by
               simpa only [Subtype.mk.injEq, Prod.mk.injEq] using
                 (D.bijective k).existsUnique ⟨(g, A), h⟩
             isTopologicalGroup k :=
               let ⟨d, _, _⟩ := D.exists_lieGroup k
               topologicalGroup_of_lieGroup (𝓡 d) ∞
             compactSpace := D.compactSpace
             exists_faithful k :=
               have := D.compactSpace k
               LieGroup.exists_lieGroup_iff_exists_injective.1 (D.exists_lieGroup k)
             continuous_ρ := D.continuous_ρ
             specialOrthogonal_le := hD.specialOrthogonal_le
             continuous_equiv := D.continuous_equiv
             continuous_incl := D.continuous_incl }, trivial, rfl⟩

end Stabilization

end SymmetryType
