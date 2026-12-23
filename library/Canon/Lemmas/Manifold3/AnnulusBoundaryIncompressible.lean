/-
An annulus with a product neighbourhood whose spanning arc cannot be pushed into the boundary is
boundary-incompressible.
-/
import Canon.Lemmas.Manifold3.CompressibleAnnulus

/-!
# Boundary-incompressible annuli

Let `c` be an open embedding of `(S¹ × [0, 1]) × ℝ` into a space `M`, and let `S` be the image of
the zero level `S¹ × [0, 1] × {0}`: an annulus in `M` with a product neighbourhood.  Its two
boundary circles are its points on the boundary of `M`.  A path in `S` between two points of the
same boundary circle can always be pushed into that circle, the interval being simply connected.
A path in `S` from one boundary circle to the other differs from the spanning arc
`s ↦ c ((z₀, s), 0)` by paths in the two boundary circles; so if it could be pushed into the
boundary of `M`, the spanning arc could.  Hence the annulus is boundary-incompressible as soon as
one spanning arc cannot be pushed into the boundary of `M`.

## Main definitions

* `Manifold3.annulusArc`: the spanning arc `s ↦ c ((z, s), 0)` of the annulus.

## Main results

* `Manifold3.homotopic_of_map_fst_unitInterval`: two paths in `X × [0, 1]` with the same end
  points are homotopic as soon as their components in `X` are.
* `Manifold3.mem_boundary_annulus_iff`: the point `c ((z, u), 0)` of the annulus lies on the
  boundary of `M` exactly when `u = 0` or `u = 1`.
* `Manifold3.exists_homotopic_boundary_path_range_annulus`: if one spanning arc of an annulus
  with a product neighbourhood is not homotopic, with fixed end points, to a path in the boundary
  of `M`, every path of the annulus between boundary points that can be pushed into the boundary
  of `M` can be pushed into the boundary of the annulus.
* `Manifold3.isBoundaryIncompressible_range_annulus`: such an annulus is boundary-incompressible.
-/

open Set Topology unitInterval

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The arc `s ↦ c ((z, s), 0)` across the annulus `c (S¹ × [0, 1] × {0})`. -/
def annulusArc {c : (Circle × I) × ℝ → M} (hc : Continuous c) (z : Circle) :
    Path (c ((z, 0), 0)) (c ((z, 1), 0)) where
  toFun s := c ((z, s), 0)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- Two paths in a product `X × [0, 1]` with the same end points are homotopic, with fixed end
points, as soon as their components in `X` are: the interval is simply connected. -/
theorem homotopic_of_map_fst_unitInterval {X : Type*} [TopologicalSpace X] {a₁ a₂ : X}
    {u₁ u₂ : I} {p q : Path (a₁, u₁) (a₂, u₂)}
    (h : (p.map continuous_fst).Homotopic (q.map continuous_fst)) : p.Homotopic q := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact h.map2 Path.Homotopic.prodHomotopy
    (SimplyConnectedSpace.paths_homotopic (p.map continuous_snd) (q.map continuous_snd))

/-- A point `c ((z, u), 0)` of an annulus with a product neighbourhood lies on the boundary of
the ambient space exactly when it lies on one of the two boundary circles `u = 0`, `u = 1` of the
annulus. -/
theorem mem_boundary_annulus_iff {c : (Circle × I) × ℝ → M} (hc : IsOpenEmbedding c) (z : Circle)
    (u : I) : c ((z, u), 0) ∈ TopManifold.boundary 3 M ↔ u = 0 ∨ u = 1 := by
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc]
  have h := TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (y := (z, u)) (x := (0 : ℝ))
    (CompressibleAnnulus.exists_chart_circle_prod_unitInterval (z, u))
    ⟨TopManifold.realEuclidean.toOpenPartialHomeomorph, mem_univ _⟩
  change ((z, u), (0 : ℝ)) ∈ TopManifold.boundary 3 ((Circle × I) × ℝ) ↔ _ at h
  rw [h, TopManifold.boundary_circle_prod_unitInterval]
  rfl

/-- **The paths of an annulus whose spanning arc cannot be pushed into the boundary.**  Let `c`
be an open embedding of `(S¹ × [0, 1]) × ℝ` into `M`, and suppose that for one point `z₀` of the
circle the spanning arc `s ↦ c ((z₀, s), 0)` is not homotopic, with fixed end points, to a path in
the boundary of `M`.  Then every path of the zero level `c (S¹ × [0, 1] × {0})` between two of its
boundary points which is homotopic in `M`, with fixed end points, to a path in the boundary of `M`
is homotopic in the annulus, with fixed end points, to a path in the boundary of the annulus. -/
theorem exists_homotopic_boundary_path_range_annulus {c : (Circle × I) × ℝ → M}
    (hc : IsOpenEmbedding c) (z₀ : Circle)
    (H : ∀ β : Path (c ((z₀, 0), 0)) (c ((z₀, 1), 0)),
      range β ⊆ TopManifold.boundary 3 M → ¬ (annulusArc hc.continuous z₀).Homotopic β)
    (x y : ↥(range fun y : Circle × I => c (y, 0))) (α : Path x y)
    (hx : x ∈ TopManifold.boundary 2 ↥(range fun y : Circle × I => c (y, 0)))
    (hy : y ∈ TopManifold.boundary 2 ↥(range fun y : Circle × I => c (y, 0)))
    (hβ : ∃ β : Path (x : M) (y : M), range β ⊆ TopManifold.boundary 3 M ∧
      (α.map continuous_subtype_val).Homotopic β) :
    ∃ β' : Path x y,
      (∀ t, β' t ∈ TopManifold.boundary 2 ↥(range fun y : Circle × I => c (y, 0))) ∧
        α.Homotopic β' := by
  have hcf : Continuous fun y : Circle × I => c (y, 0) :=
    hc.continuous.comp (continuous_id.prodMk continuous_const)
  have hf : IsEmbedding fun y : Circle × I => c (y, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  -- the boundary of the annulus consists of its two boundary circles
  have hS : ∀ a : Circle × I, hf.toHomeomorph a ∈
      TopManifold.boundary 2 ↥(range fun y : Circle × I => c (y, 0)) ↔ a.2 = 0 ∨ a.2 = 1 := by
    intro a
    rw [← mem_preimage, TopManifold.preimage_boundary,
      TopManifold.boundary_circle_prod_unitInterval]
    rfl
  -- a path from the level `0` to the level `1` cannot be pushed into the boundary of `M`: it
  -- differs from the spanning arc over `z₀` by paths `q₀`, `q₁` in the two boundary circles
  have core : ∀ (za zb : Circle) (p : Path (za, (0 : I)) (zb, (1 : I)))
      (β : Path (c ((za, 0), 0)) (c ((zb, 1), 0))), range β ⊆ TopManifold.boundary 3 M →
      ¬ (p.map hcf).Homotopic β := by
    intro za zb p β hβ hpβ
    obtain ⟨δ⟩ : Nonempty (Path z₀ za) := ⟨(PathConnectedSpace.joined z₀ za).somePath⟩
    let q₀ : Path (z₀, (0 : I)) (za, (0 : I)) := δ.prod (Path.refl 0)
    let q₁ : Path (zb, (1 : I)) (z₀, (1 : I)) :=
      (δ.trans (p.map continuous_fst)).symm.prod (Path.refl 1)
    have h1 : ((Path.refl z₀).prod Path.id).Homotopic (q₀.trans (p.trans q₁)) := by
      apply homotopic_of_map_fst_unitInterval
      have h2 : (Path.refl z₀).Homotopic (δ.trans ((p.map continuous_fst).trans
          (δ.trans (p.map continuous_fst)).symm)) :=
        Path.Homotopic.trans ⟨Path.Homotopy.reflTransSymm (δ.trans (p.map continuous_fst))⟩
          ⟨Path.Homotopy.transAssoc _ _ _⟩
      rw [Path.map_trans, Path.map_trans]
      exact h2
    have h3 : (((Path.refl z₀).prod Path.id).map hcf).Homotopic
        ((q₀.trans (p.trans q₁)).map hcf) := h1.map ⟨_, hcf⟩
    rw [Path.map_trans, Path.map_trans] at h3
    refine H ((q₀.map hcf).trans (β.trans (q₁.map hcf))) ?_ ?_
    · rw [Path.trans_range, Path.trans_range]
      refine union_subset ?_ (union_subset hβ ?_)
      · rintro _ ⟨t, rfl⟩
        exact (mem_boundary_annulus_iff hc _ _).2 (Or.inl rfl)
      · rintro _ ⟨t, rfl⟩
        exact (mem_boundary_annulus_iff hc _ _).2 (Or.inr rfl)
    · exact h3.trans (Path.Homotopic.hcomp (Path.Homotopic.refl _)
        (Path.Homotopic.hcomp hpβ (Path.Homotopic.refl _)))
  obtain ⟨β, hβ, hαβ⟩ := hβ
  obtain ⟨a, rfl⟩ := hf.toHomeomorph.surjective x
  obtain ⟨b, rfl⟩ := hf.toHomeomorph.surjective y
  obtain ⟨p, rfl⟩ : ∃ p : Path a b, p.map hf.toHomeomorph.continuous = α :=
    ⟨(α.map hf.toHomeomorph.symm.continuous).cast (hf.toHomeomorph.symm_apply_apply a).symm
      (hf.toHomeomorph.symm_apply_apply b).symm, by ext t; simp⟩
  rw [hS] at hx hy
  obtain ⟨za, ua⟩ := a
  obtain ⟨zb, ub⟩ := b
  -- a path between two points of the same boundary circle can be pushed into that circle
  have same : ua = ub → ∃ β' : Path (hf.toHomeomorph (za, ua)) (hf.toHomeomorph (zb, ub)),
      (∀ t, β' t ∈ TopManifold.boundary 2 ↥(range fun y : Circle × I => c (y, 0))) ∧
        (p.map hf.toHomeomorph.continuous).Homotopic β' := by
    rintro rfl
    refine ⟨((p.map continuous_fst).prod (Path.refl ua)).map hf.toHomeomorph.continuous,
      fun t => (hS _).2 hx, ?_⟩
    exact (homotopic_of_map_fst_unitInterval (p := p)
      (q := (p.map continuous_fst).prod (Path.refl ua)) (Path.Homotopic.refl _)).map
      ⟨_, hf.toHomeomorph.continuous⟩
  simp only at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact same rfl
  · exact absurd hαβ (core za zb p β hβ)
  · exact absurd hαβ.symm₂ (core zb za p.symm β.symm ((Path.symm_range β).trans_subset hβ))
  · exact same rfl

/-- **An annulus whose spanning arc cannot be pushed into the boundary is
boundary-incompressible.**  Let `c` be an open embedding of `(S¹ × [0, 1]) × ℝ` into `M`.  If for
one point `z₀` of the circle the spanning arc `s ↦ c ((z₀, s), 0)` is not homotopic, with fixed
end points, to a path in the boundary of `M`, then the zero level `c (S¹ × [0, 1] × {0})` is
boundary-incompressible. -/
theorem isBoundaryIncompressible_range_annulus {c : (Circle × I) × ℝ → M}
    (hc : IsOpenEmbedding c) (z₀ : Circle)
    (H : ∀ β : Path (c ((z₀, 0), 0)) (c ((z₀, 1), 0)),
      range β ⊆ TopManifold.boundary 3 M → ¬ (annulusArc hc.continuous z₀).Homotopic β) :
    IsBoundaryIncompressible (range fun y : Circle × I => c (y, 0)) :=
  isBoundaryIncompressible_of_forall_path (exists_homotopic_boundary_path_range_annulus hc z₀ H)

end Manifold3
