/-
Boundary incompressibility for paths from injectivity on fundamental groups.
-/
import Canon.Manifold3.BoundaryIncompressible
import Canon.Manifold3.Incompressible
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Boundary incompressibility for paths

A surface `S` of a space `M` meets finitely many disjoint tori, each in the graph of a map of the
circle over a longitude. If `S` is injective on fundamental groups and none of its loops is
homotopic to a power of a meridian other than the zeroth, then `S` is boundary incompressible for
paths relative to the union of the tori.

## Main results

* `SkeinStructure.isBoundaryIncompressibleRel_of_isPi1Injective`
-/

open Set Topology
open scoped unitInterval Real

namespace SkeinStructure

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A map of a connected space into finitely many disjoint tori that meets one of them factors
through it. -/
theorem exists_torus_lift [T2Space M] {ι : Type*} [Finite ι] (T : ι → C(Circle × Circle, M))
    (hT : Function.Injective fun q : ι × Circle × Circle => T q.1 q.2) {Y : Type*}
    [TopologicalSpace Y] [PreconnectedSpace Y] (f : C(Y, M)) (hf : ∀ y, f y ∈ ⋃ i, range (T i))
    {i : ι} (hy : ∃ y p, T i p = f y) :
    ∃ g : C(Y, Circle × Circle), ∀ y, T i (g y) = f y := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let F : ι × Circle × Circle → M := fun q => T q.1 q.2
  have hF : IsEmbedding F := (Continuous.isClosedEmbedding
    (continuous_prod_of_discrete_left.2 fun i => (T i).continuous) hT).isEmbedding
  have hmem : ∀ y, f y ∈ range F := fun y => by
    obtain ⟨i, p, hp⟩ := mem_iUnion.1 (hf y)
    exact ⟨(i, p), hp⟩
  choose G hG using hmem
  have hGc : Continuous G := hF.continuous_iff.2 (by
    rw [show F ∘ G = f from funext hG]
    exact f.continuous)
  obtain ⟨y₀, p, hp⟩ := hy
  have hfst : ∀ y, (G y).1 = i := fun y =>
    (PreconnectedSpace.constant inferInstance hGc.fst).trans
      (congrArg Prod.fst (hT (a₁ := G y₀) (a₂ := (i, p)) ((hG y₀).trans hp.symm)))
  exact ⟨⟨fun y => (G y).2, hGc.snd⟩, fun y => by
    show T i (G y).2 = f y
    rw [← hG y, ← hfst y]⟩

/-- A path of `S` between two points of a graph on a torus that is homotopic into the torus, both
read through lifts to the plane, is homotopic in `S` into the graph. -/
theorem exists_homotopic_graph (hinj : Manifold3.IsPi1Injective S) (T : C(Circle × Circle, M))
    (u : C(Circle, Circle)) (hS : T ⁻¹' S = {p | p.2 = u p.1})
    (hmer : ∀ (j : ℤ) (z : S) (γ : Path z z) (δ : Path (z : M) z) (p : Circle × Circle),
      (∀ t, δ t = T (p.1, p.2 * Circle.exp (2 * π * j * t))) →
      (γ.map continuous_subtype_val).Homotopic δ → j = 0)
    {x y : S} (α : Path x y) (β : Path (x : M) y) (g : C(I, Circle × Circle))
    (hg : ∀ t, T (g t) = β t) (hαβ : (α.map continuous_subtype_val).Homotopic β) :
    ∃ β' : Path x y, (∀ t, (β' t : M) ∈ range T) ∧ α.Homotopic β' := by
  have hgraph : ∀ t, T (g t) ∈ S → (g t).2 = u (g t).1 := fun t h =>
    (show g t ∈ T ⁻¹' S from h) |> fun h' => by rwa [hS] at h'
  have hg0 : (g 0).2 = u (g 0).1 := hgraph 0 (by rw [hg, β.source]; exact x.2)
  have hg1 : (g 1).2 = u (g 1).1 := hgraph 1 (by rw [hg, β.target]; exact y.2)
  have hcov := Circle.isCoveringMap_exp
  obtain ⟨s₀, hs₀⟩ := Circle.exp_surjective (g 0).1
  let g₁ : C(I, Circle) := ⟨fun t => (g t).1, g.continuous.fst⟩
  let g₂ : C(I, Circle) := ⟨fun t => (u (g t).1)⁻¹ * (g t).2, by fun_prop⟩
  have h₁ : g₁ 0 = Circle.exp s₀ := hs₀.symm
  have h₂ : g₂ 0 = Circle.exp 0 := by simp [g₂, hg0]
  let θ := hcov.liftPath g₁ s₀ h₁
  let ω := hcov.liftPath g₂ 0 h₂
  have hθ : ∀ t, Circle.exp (θ t) = (g t).1 := congr_fun (hcov.liftPath_lifts g₁ s₀ h₁)
  have hω : ∀ t, Circle.exp (ω t) = (u (g t).1)⁻¹ * (g t).2 :=
    congr_fun (hcov.liftPath_lifts g₂ 0 h₂)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ω 1 = j * (2 * π) :=
    Circle.exp_eq_one.1 (by rw [hω, hg1, inv_mul_cancel])
  -- the torus seen from the plane, sheared along the graph
  let Ψ : C(ℝ × ℝ, M) :=
    ⟨fun q => T (Circle.exp q.1, u (Circle.exp q.1) * Circle.exp q.2), by fun_prop⟩
  have hgraphΨ : ∀ a : ℝ, Ψ (a, 0) ∈ S := fun a => by
    show (Circle.exp a, u (Circle.exp a) * Circle.exp 0) ∈ T ⁻¹' S
    simp [hS]
  have hper : ∀ (a : ℝ) (k : ℤ), Ψ (a, k * (2 * π)) = Ψ (a, 0) := fun a k => by
    simp [Ψ]
  have hθ0 : θ 0 = s₀ := hcov.liftPath_zero g₁ s₀ h₁
  have hΨβ : ∀ t, Ψ (θ t, ω t) = β t := fun t => by
    simp [Ψ, hθ, hω, hg]
  let β' : Path x y :=
    { toFun := fun t => ⟨Ψ (θ t, 0), hgraphΨ _⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by
        show Ψ (θ 0, 0) = x
        rw [← β.source, ← hΨβ, show ω 0 = 0 from hcov.liftPath_zero g₂ 0 h₂])
      target' := Subtype.ext (by
        show Ψ (θ 1, 0) = y
        rw [← β.target, ← hΨβ, hj, hper]) }
  refine ⟨β', fun t => mem_range_self _, ?_⟩
  have hx : (x : M) = Ψ (s₀, 0) := by
    rw [← congrArg Subtype.val β'.source, ← hθ0]
    rfl
  let μ : Path (x : M) x :=
    ((Path.segment ((s₀, 0) : ℝ × ℝ) (s₀, j * (2 * π))).map Ψ.continuous).cast hx
      (by rw [hx, hper])
  let w₁ : Path ((s₀, 0) : ℝ × ℝ) (θ 1, ω 1) :=
    { toFun := fun t => (θ t, ω t)
      continuous_toFun := by fun_prop
      source' := Prod.ext hθ0 (hcov.liftPath_zero g₂ 0 h₂)
      target' := rfl }
  let w₂ : Path ((s₀, (j : ℝ) * (2 * π)) : ℝ × ℝ) (θ 1, ω 1) :=
    { toFun := fun t => (θ t, j * (2 * π))
      continuous_toFun := by fun_prop
      source' := by simp [hθ0]
      target' := by simp [hj] }
  have hβ : β.Homotopic (μ.trans (β'.map continuous_subtype_val)) := by
    have h : w₁.Homotopic ((Path.segment _ _).trans w₂) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have hend : Ψ (θ 1, ω 1) = y := (hΨβ 1).trans β.target
    have h' := h.map Ψ
    rw [Path.map_trans] at h'
    convert h'.pathCast hx hend.symm using 1
    · ext t
      exact (hΨβ t).symm
    · ext t
      simp only [Path.cast_coe, Path.trans_apply]
      split_ifs with ht
      · rfl
      · exact (hper _ j).symm
  have hloop : ((α.trans β'.symm).map continuous_subtype_val).Homotopic μ := by
    rw [Path.map_trans]
    refine ((hαβ.trans hβ).hcomp (Path.Homotopic.refl _)).trans ?_
    rw [← Path.map_symm]
    exact Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩
      (((Path.Homotopic.refl μ).hcomp
        (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm _⟩)).trans ⟨Path.Homotopy.transRefl μ⟩)
  have hseg : ∀ (v : ℝ) (t : I),
      Path.segment ((s₀, 0) : ℝ × ℝ) (s₀, v) t = (s₀, (t : ℝ) * v) := fun v t => by
    simp [AffineMap.lineMap_apply_module, ← add_mul]
  have hj0 : j = 0 := hmer j x (α.trans β'.symm) μ
    (Circle.exp s₀, u (Circle.exp s₀)) (fun t => by
      show Ψ (Path.segment ((s₀, 0) : ℝ × ℝ) (s₀, j * (2 * π)) t) = _
      rw [hseg]
      simp [Ψ, mul_comm, mul_left_comm]) hloop
  have hμ : μ.Homotopic (Path.refl _) := by
    have h : μ = Path.refl _ := by
      ext t
      subst hj0
      show Ψ (Path.segment ((s₀, 0) : ℝ × ℝ) (s₀, (0 : ℤ) * (2 * π)) t) = x
      simp [hseg, hx]
    rw [h]
  have hnull : (α.trans β'.symm).Homotopic (Path.refl x) :=
    Path.Homotopic.Quotient.eq.1 (@hinj x (Path.Homotopic.Quotient.mk _)
      (Path.Homotopic.Quotient.mk _) (Path.Homotopic.Quotient.eq.2 (hloop.trans hμ)))
  have h₁ : α.Homotopic (α.trans (β'.symm.trans β')) :=
    (Path.Homotopic.symm ⟨Path.Homotopy.transRefl α⟩).trans
      ((Path.Homotopic.refl α).hcomp ⟨Path.Homotopy.reflSymmTrans β'⟩)
  exact h₁.trans ((Path.Homotopic.symm ⟨Path.Homotopy.transAssoc α β'.symm β'⟩).trans
    ((hnull.hcomp (.refl β')).trans ⟨Path.Homotopy.reflTrans β'⟩))

/-- **Boundary incompressibility for paths.** A surface that is injective on fundamental groups,
meets finitely many disjoint tori in graphs over their longitudes, and has no loop homotopic to a
non-zero power of one of their meridians, is boundary incompressible for paths relative to the
union of the tori. -/
theorem isBoundaryIncompressibleRel_of_isPi1Injective [T2Space M] {ι : Type*} [Finite ι]
    (hinj : Manifold3.IsPi1Injective S) (T : ι → C(Circle × Circle, M))
    (hT : Function.Injective fun q : ι × Circle × Circle => T q.1 q.2) (u : ι → C(Circle, Circle))
    (hS : ∀ i, T i ⁻¹' S = {p | p.2 = u i p.1})
    (hmer : ∀ i (j : ℤ) (z : S) (γ : Path z z) (δ : Path (z : M) z) (p : Circle × Circle),
      (∀ t, δ t = T i (p.1, p.2 * Circle.exp (2 * π * j * t))) →
      (γ.map continuous_subtype_val).Homotopic δ → j = 0) :
    Manifold3.IsBoundaryIncompressibleRel (⋃ i, range (T i)) S := by
  intro x y α _ _ ⟨β, hβ, hαβ⟩
  obtain ⟨i, p, hp⟩ := mem_iUnion.1 (hβ (mem_range_self 0))
  obtain ⟨g, hg⟩ :=
    exists_torus_lift T hT β.toContinuousMap (fun t => hβ (mem_range_self t)) ⟨0, p, hp⟩
  obtain ⟨β', hβ', h⟩ := exists_homotopic_graph hinj (T i) (u i) (hS i) (hmer i) α β g hg hαβ
  exact ⟨β', fun t => subset_iUnion (fun i => range (T i)) i (hβ' t), h⟩

end SkeinStructure
