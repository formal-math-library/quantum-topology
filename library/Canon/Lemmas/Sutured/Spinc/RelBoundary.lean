/-
Homologous fields of a sutured manifold with fixed boundary values.
-/
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Lemmas.Sutured.Spinc.Equivalence
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Fields with given values on the boundary

Without toral sutures the vectors allowed at a boundary point form a convex set without zero.
So a field may be given the boundary values of any other compatible field inside its class, and
two homologous fields with equal boundary values are joined, off every interior point, by
homotopies that fix the boundary values: `Spin^c(M, γ)` is the set of fields that agree with a
fixed one on `∂M`, up to homotopy relative to `∂M` off a point.

## Main results

* `Sutured.SuturedManifold.exists_areHomologousFields_eqOn_boundary`: prescribed boundary values.
* `Sutured.SuturedManifold.AreHomologousFields.exists_homotopy_fixed_boundary`: homotopies
  relative to the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The zero vector does not point outwards. -/
theorem ne_zero_of_outward {x : M} {v : TangentSpace (𝓡∂ 3) x}
    (h : IsOutwardPointing (𝓡∂ 3) x v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨hb, ε, hε, h⟩ := h
  have := h (ε / 2) (by linarith) (by linarith)
  rw [show (ε / 2) • @id (EuclideanSpace ℝ (Fin 3)) (0 : TangentSpace (𝓡∂ 3) x) = 0 from
    smul_zero (ε / 2), sub_zero] at this
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint x).1 hb this

/-- At a boundary point off the tori the segment between a nonzero vector and a vector, both with
the boundary condition, does not meet zero. -/
theorem IsBoundaryVector.segment_ne_zero {x : M} {u v : TangentSpace (𝓡∂ 3) x}
    (hx : x ∈ (𝓡∂ 3).boundary M \ γ.tori) (hu : γ.IsBoundaryVector x u) (hu0 : u ≠ 0)
    (hv : γ.IsBoundaryVector x v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • u + t • v ≠ 0 := by
  by_cases hA : x ∈ γ.annuli
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hA
    obtain ⟨⟨z, s⟩, hs, he⟩ := hi
    obtain ⟨a, ha, hau⟩ := hu.2.2 i z s hs he
    obtain ⟨c, hc, hcw⟩ := (hu.segment hv ht).2.2 i z s hs he
    intro h0
    refine hu0 ?_
    have h1 : c • @id (EuclideanSpace ℝ (Fin 3))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => γ.collar i (z, r)) s (1 : ℝ)) = 0 :=
      hcw.symm.trans h0
    show @id (EuclideanSpace ℝ (Fin 3)) u = 0
    rw [show @id (EuclideanSpace ℝ (Fin 3)) u = _ from hau]
    exact smul_eq_zero.2 (Or.inr ((smul_eq_zero.1 h1).resolve_left hc.ne'))
  · have h := hu.segment hv ht
    have hb : x ∈ γ.rPlus ∪ γ.rMinus := by
      have hb := hx.1
      rw [γ.boundary_eq] at hb
      rcases hb with (h1 | h1) | h1
      · exact h1
      · exact absurd h1 hx.2
      · refine absurd (mem_iUnion.2 ?_) hA
        obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h1
        exact ⟨i, p, ⟨hp.1.le, hp.2.le⟩, he⟩
    rcases hb with hp | hm
    · exact ne_zero_of_outward (h.1 ⟨hp, hA⟩)
    · exact fun h0 => ne_zero_of_outward (h.2.1 ⟨hm, hA⟩) (by rw [h0, neg_zero])

variable {u v : ∀ x : M, TangentSpace (𝓡∂ 3) x}

/-- A manifold with boundary in Lean's sense, compact and Hausdorff, is metrisable. -/
private theorem metrizable (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] [T2Space M] :
    TopologicalSpace.MetrizableSpace M :=
  haveI : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (inferInstance : SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  haveI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  Manifold.metrizableSpace (𝓡∂ 3) M

/-- Without tori, every compatible field is homologous to one with the boundary values of any
other compatible field. -/
theorem exists_areHomologousFields_eqOn_boundary (hT : γ.tori = ∅)
    (hu : γ.IsBoundaryCompatible u) (hv : γ.IsBoundaryCompatible v) :
    ∃ (v' : ∀ x : M, TangentSpace (𝓡∂ 3) x), γ.IsBoundaryCompatible v' ∧
      (∀ x ∈ (𝓡∂ 3).boundary M, v' x = u x) ∧ γ.AreHomologousFields v v' := by
  have := metrizable M
  have hQ : Continuous fun z : ℝ × ℝ × M =>
      (⟨z.2.2, (1 - z.1 * z.2.1) • v z.2.2 + (z.1 * z.2.1) • u z.2.2⟩ :
        TangentBundle (𝓡∂ 3) M) :=
    continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × M => z.2.2)
      (hv.1.comp (by fun_prop)) (hu.1.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  obtain ⟨ρ, hρ, hρI, hρ1, hρ0⟩ := exists_cutoff_tangent_ne_zero (p := id)
    (A := (𝓡∂ 3).boundary M) (ModelWithCorners.isClosed_boundary (n := ∞) (by simp))
    (Q := fun r σ y => (1 - r * σ) • v y + (r * σ) • u y) hQ
    (fun σ _ y => by simpa using hv.2.1 y) fun r hr σ hσ y hy => (hv.2.2.1 y).segment_ne_zero
      ⟨hy, by simp [hT]⟩ (hv.2.1 y) (hu.2.2.1 y)
      ⟨mul_nonneg hr.1 hσ.1, mul_le_one₀ hr.2 hσ.1 hσ.2⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y,
      (1 - ρ y * t) • v y + (ρ y * t) • u y ≠ 0 ∧
        γ.IsBoundaryVector y ((1 - ρ y * t) • v y + (ρ y * t) • u y) := fun t ht y =>
    ⟨hρ0 t ht y, (hv.2.2.1 y).segment (hu.2.2.1 y)
      ⟨mul_nonneg (hρI y).1 ht.1, mul_le_one₀ (hρI y).2 ht.1 ht.2⟩⟩
  have hc : Continuous fun q : ℝ × M =>
      (⟨q.2, (1 - ρ q.2 * q.1) • v q.2 + (ρ q.2 * q.1) • u q.2⟩ : TangentBundle (𝓡∂ 3) M) :=
    hQ.comp (f := fun q : ℝ × M => (ρ q.2, q.1, q.2)) (by fun_prop)
  refine ⟨fun y => (1 - ρ y * 1) • v y + (ρ y * 1) • u y,
    ⟨hc.comp (f := fun y : M => ((1 : ℝ), y)) (by fun_prop),
      fun y => (hseg 1 ⟨zero_le_one, le_rfl⟩ y).1, fun y => (hseg 1 ⟨zero_le_one, le_rfl⟩ y).2, hT⟩,
    fun y hy => by simp [hρ1 y hy], fun x _ =>
    ⟨fun t y => (1 - ρ y * t) • v y + (ρ y * t) • u y, hc.continuousOn,
      fun t ht y _ => hseg t ht y, fun y _ => ⟨by simp, rfl⟩⟩⟩

/-- Without tori, homologous compatible fields with equal boundary values are homotopic off every
interior point by homotopies that keep these values. -/
theorem AreHomologousFields.exists_homotopy_fixed_boundary (hT : γ.tori = ∅)
    (hu : γ.IsBoundaryCompatible u) (hv : γ.IsBoundaryCompatible v)
    (h : γ.AreHomologousFields u v) (huv : ∀ y ∈ (𝓡∂ 3).boundary M, u y = v y) {x : M}
    (hx : x ∈ (𝓡∂ 3).interior M) :
    ∃ F : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
        (Icc 0 1 ×ˢ (connectedComponent x \ {x})) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent x \ {x},
        F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y)) ∧
      (∀ y ∈ connectedComponent x \ {x}, F 0 y = u y ∧ F 1 y = v y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent x \ {x},
        y ∈ (𝓡∂ 3).boundary M → F t y = u y := by
  classical
  have := metrizable M
  obtain ⟨F, hF, hF', hF''⟩ := h x hx
  set D := connectedComponent x \ {x}
  let cl : ℝ → ℝ := fun σ => (projIcc (0 : ℝ) 1 zero_le_one σ : ℝ)
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hclI : ∀ σ, cl σ ∈ Icc (0 : ℝ) 1 := fun σ => (projIcc (0 : ℝ) 1 zero_le_one σ).2
  let L : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y := fun σ y => (1 - σ) • u y + σ • v y
  let Q : ℝ → ℝ → ∀ y : D, TangentSpace (𝓡∂ 3) (y : M) := fun r σ y =>
    (1 - r) • F (cl σ) y + r • L σ y
  have hLc : Continuous fun z : ℝ × ℝ × D =>
      (⟨z.2.2, L z.2.1 z.2.2⟩ : TangentBundle (𝓡∂ 3) M) :=
    continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × D => (z.2.2 : M))
      (hu.1.comp (by fun_prop)) (hv.1.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  have hFc : Continuous fun z : ℝ × ℝ × D =>
      (⟨z.2.2, F (cl z.2.1) z.2.2⟩ : TangentBundle (𝓡∂ 3) M) :=
    hF.comp_continuous (f := fun z : ℝ × ℝ × D => (cl z.2.1, (z.2.2 : M))) (by fun_prop)
      fun z => ⟨hclI _, z.2.2.2⟩
  have hQ : Continuous fun z : ℝ × ℝ × D =>
      (⟨z.2.2, Q z.1 z.2.1 z.2.2⟩ : TangentBundle (𝓡∂ 3) M) :=
    continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × D => (z.2.2 : M)) hFc hLc
      (by fun_prop) (by fun_prop)
  have hcl' : ∀ σ ∈ Icc (0 : ℝ) 1, cl σ = σ := fun σ hσ => by simp [cl, projIcc_of_mem _ hσ]
  obtain ⟨ρ, hρ, hρI, hρ1, hρ0⟩ := exists_cutoff_tangent_ne_zero (p := ((↑) : D → M))
    (A := ((↑) : D → M) ⁻¹' (𝓡∂ 3).boundary M)
    ((ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).preimage continuous_subtype_val)
    (Q := Q) hQ (fun σ hσ y => by
      simpa [Q, hcl' σ hσ] using (hF' σ hσ y y.2).1)
    fun r hr σ hσ y hy => by
      have h1 := hF' σ hσ y y.2
      simp only [Q, hcl' σ hσ]
      exact h1.2.segment_ne_zero ⟨hy, by simp [hT]⟩ h1.1
        ((hu.2.2.1 _).segment (hv.2.2.1 _) hσ) hr
  let G : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y := fun t y =>
    if hy : y ∈ D then Q (ρ ⟨y, hy⟩) t ⟨y, hy⟩ else u y
  have hG : ∀ t y (hy : y ∈ D), G t y = Q (ρ ⟨y, hy⟩) t ⟨y, hy⟩ := fun t y hy => dif_pos hy
  refine ⟨G, ?_, fun t ht y hy => ?_, fun y hy => ?_, fun t ht y hy hyb => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hQ.comp (f := fun q : ↥(Icc (0 : ℝ) 1 ×ˢ D) =>
      (ρ ⟨(q.1).2, q.2.2⟩, (q.1).1, (⟨(q.1).2, q.2.2⟩ : D))) (by fun_prop)).congr fun q => ?_
    show _ = (⟨(q.1).2, G (q.1).1 (q.1).2⟩ : TangentBundle (𝓡∂ 3) M)
    rw [hG _ _ q.2.2]
    rfl
  · rw [hG t y hy]
    refine ⟨hρ0 t ht ⟨y, hy⟩, ?_⟩
    simp only [Q, hcl' t ht]
    exact (hF' t ht y hy).2.segment ((hu.2.2.1 y).segment (hv.2.2.1 y) ht) (hρI _)
  · rw [hG 0 y hy, hG 1 y hy]
    simp only [Q, L, hcl' 0 ⟨le_rfl, zero_le_one⟩, hcl' 1 ⟨zero_le_one, le_rfl⟩, (hF'' y hy).1,
      (hF'' y hy).2]
    constructor <;> module
  · rw [hG t y hy]
    simp only [Q, L, hρ1 ⟨y, hy⟩ hyb, ← huv y hyb]
    module

end Sutured.SuturedManifold
