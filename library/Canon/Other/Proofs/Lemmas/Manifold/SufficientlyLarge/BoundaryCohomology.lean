import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.Cup.CocycleClass
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.PushInterior
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Collar
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapPairing
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapTheoryPoint
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FiniteFirstHomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FirstCohomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OrientedFundamentalChain
import Canon.Other.Proofs.Manifold.FirstCohomology
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# First cohomology of a manifold with boundary

Half lives, half dies: when every real class of a compact oriented 3-manifold vanishes on its
boundary, a class of the boundary spread over a collar has a coboundary supported in the interior,
and capping with the fundamental chain takes that coboundary to a cycle of the interior on which
every class vanishes, being a cup product on the boundary; so the class extends and is zero. A
closed orientable surface without first cohomology is a sphere, by duality over the integers, so
unless the boundary consists of spheres an integral class is non-zero on a component.

## Main results

* `Canon.subsingleton_realFirstCohomology_manifoldBoundary`
* `Canon.subsingleton_singularHomology_one_of_firstCohomology`
* `Canon.exists_firstCohomology_ne_zero_on_boundary`
* `Canon.nontrivial_firstCohomology_of_boundary`
-/

noncomputable section

open Finsupp Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- A cochain that vanishes on cycles is a coboundary. -/
theorem exists_coboundary_eq_of_evalChain_eq_zero {a : SingularSimplex X 1 → ℝ}
    (ha : ∀ z ∈ singularCycles X 0, evalChain a z = 0) :
    ∃ g, (EdgeTwist.trivial X ℝ).coboundary 0 g = a := by
  obtain ⟨g, hg⟩ := exists_eq_sub_vertex ha
  refine ⟨g, funext fun σ ↦ ?_⟩
  have hface : ∀ k : Fin 2, σ.face k = σ.vertex (k.succAbove 0) := fun k ↦
    ContinuousMap.ext fun p ↦ congrArg σ (congrArg (fun f ↦ stdSimplex.map f p)
      (funext fun x ↦ congrArg _ (Subsingleton.elim (α := Fin 1) x 0)))
  rw [hg σ]
  simp [EdgeTwist.coboundary_apply, Fin.sum_univ_two, EdgeTwist.height, EdgeTwist.segment,
    EdgeTwist.trivial, sub_eq_add_neg, hface]

/-- An element of a finitely generated group killed by every integral homomorphism is killed by
every real one. -/
theorem addMonoidHom_real_apply_eq_zero {G : Type} [AddCommGroup G] [AddGroup.FG G]
    {a : G} (ha : ∀ φ : G →+ ℤ, φ a = 0) (u : G →+ ℝ) : u a = 0 := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨⟨k, hk⟩, hka⟩ : a ∈ _root_.Submodule.torsion ℤ G := by
    by_contra hna
    set T := _root_.Submodule.torsion ℤ G
    have : Module.Free ℤ (G ⧸ T) := Module.free_of_finite_type_torsion_free'
    let b := Module.Free.chooseBasis ℤ (G ⧸ T)
    refine hna ((Submodule.Quotient.mk_eq_zero T).1 (b.ext_elem fun i ↦ ?_))
    rw [map_zero]
    exact ha ((b.coord i).toAddMonoidHom.comp T.mkQ.toAddMonoidHom)
  have h := congrArg u (show k • a = 0 from hka)
  rw [map_zsmul, map_zero] at h
  exact (smul_eq_zero.1 h).resolve_left (nonZeroDivisors.ne_zero hk)

/-- Every real class of the interior of a compact manifold extends. -/
theorem exists_map_eq_manifoldInterior {n : ℕ} [NeZero n] [CompactSpace X]
    (hX : IsTopologicalManifoldWithBoundary n X)
    (u : RealFirstCohomology (manifoldInterior n X)) :
    ∃ v, RealFirstCohomology.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldInterior n X, X)) v = u := by
  obtain ⟨F, hF0, -, hFW, hF1⟩ :=
    hX.exists_push_into_interior isOpen_univ isCompact_univ subset_rfl
  let ι : C(manifoldInterior n X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let s : C(X, manifoldInterior n X) :=
    ⟨fun x ↦ ⟨F (1, x), hF1 x trivial⟩, (F.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hhom : (ContinuousMap.id (manifoldInterior n X)).Homotopic (s.comp ι) :=
    ⟨{ toFun := fun q ↦ ⟨F (q.1, q.2.1), hFW q.1 q.2.1 q.2.2⟩
       continuous_toFun := (F.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
       map_zero_left := fun q ↦ Subtype.ext (hF0 q.1)
       map_one_left := fun q ↦ rfl }⟩
  refine ⟨RealFirstCohomology.map s u, AddMonoidHom.ext fun h ↦ ?_⟩
  calc RealFirstCohomology.map ι (RealFirstCohomology.map s u) h
      = u (singularHomologyMap 1 (s.comp ι) h) := by rw [singularHomologyMap_comp]; rfl
    _ = u h := by
        rw [← Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic hhom h,
            singularHomologyMap_id]

/-- Half lives, half dies: the boundary of a compact oriented 3-manifold has no real first
cohomology if a neighbourhood retracts to it and every real class of the manifold vanishes on
it. -/
theorem subsingleton_realFirstCohomology_manifoldBoundary [CompactSpace X]
    (hX : IsOrientableManifold 3 X)
    (hres : ∀ v : RealFirstCohomology X, RealFirstCohomology.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) v = 0) {N : Set X}
    (hN : IsOpen N) (hBN : manifoldBoundary 3 X ⊆ N) (r : C(N, manifoldBoundary 3 X))
    (hr : ∀ b : manifoldBoundary 3 X, r ⟨b, hBN b.2⟩ = b) :
    Subsingleton (RealFirstCohomology (manifoldBoundary 3 X)) := by
  classical
  have := hX.1.t2Space
  set W := manifoldInterior 3 X
  have hW : IsOpen W := isOpen_manifoldInterior
  obtain ⟨μ, hμ, hgen⟩ := hX.exists_fundamentalChain (m := 1) ℝ
  have hac := EdgeTwist.capTheory_isAcyclicOn_univ_of_isLocalGenerator
    (EdgeTwist.trivial W ℝ) (m := 1) hX.1 hW hμ fun x _ ↦ hgen x
  refine subsingleton_of_forall_eq 0 fun u ↦ ?_
  obtain ⟨a, hau⟩ := exists_cochain_eq_cycleClass u
  have ha := coboundary_trivial_eq_zero_iff.2 (isRealOneCocycle_of_cycleClass hau)
  let A : SingularSimplex X 1 → ℝ := fun σ ↦ if h : range σ ⊆ N
    then a (r.comp ⟨fun t ↦ ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩) else 0
  let ν : C(N, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hA : ∀ ρ : SingularSimplex N 1, A (ν.comp ρ) = a (r.comp ρ) := fun ρ ↦ by
    have h : range (ν.comp ρ) ⊆ N := range_subset_iff.2 fun t ↦ (ρ t).2
    simp only [A, dif_pos h]
    rfl
  have hdA : ∀ τ : SingularSimplex X 2, range τ ⊆ N →
      (EdgeTwist.trivial X ℝ).coboundary 1 A τ = 0 := fun τ hτ ↦ by
    obtain ⟨ρ, rfl⟩ : ∃ ρ, ν.comp ρ = τ :=
      ⟨⟨fun t ↦ ⟨τ t, hτ ⟨t, rfl⟩⟩, τ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ ↦ rfl⟩
    rw [← coboundary_trivial_comp ν A ρ, funext hA, coboundary_trivial_comp r a, ha]
    rfl
  let ι : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let φ : SingularSimplex W 2 → ℝ :=
    (EdgeTwist.trivial W ℝ).coboundary 1 fun σ ↦ A (ι.comp σ)
  have hφ : φ ∈ (EdgeTwist.trivial W ℝ).supportedCocycles 2 := by
    refine ⟨fun x hx ↦ ⟨N, hN.mem_nhds (hBN hx), fun σ hσ ↦
      (coboundary_trivial_comp ι A σ).trans (hdA _ hσ)⟩, ?_⟩
    show (EdgeTwist.trivial W ℝ).inv.coboundary 2 φ = 0
    rw [EdgeTwist.trivial_inv]
    exact EdgeTwist.coboundary_coboundary _ _
  have hB : (Subtype.val ⁻¹' (manifoldBoundary 3 X) : Set W) = ∅ :=
      eq_empty_of_forall_notMem fun w hw ↦ hw w.2
  obtain ⟨ξ, hξ, hξd⟩ : φ ∈ (EdgeTwist.trivial W ℝ).supportedCoboundaries 2 := by
    refine (Submodule.Quotient.mk_eq_zero _
      (x := (⟨φ, hφ⟩ : (EdgeTwist.trivial W ℝ).supportedCocycles 2))).1
      (((EdgeTwist.trivial W ℝ).capHomology_bijective
      hW hμ hac (show 2 + 1 = 2 + 1 from rfl)).1 (a₁ := Submodule.Quotient.mk ⟨φ, hφ⟩) (a₂ := 0) ?_)
    rw [map_zero]
    show (EdgeTwist.trivial W ℝ).capCocycle hW hμ (show 2 + 1 = 2 + 1 from rfl) ⟨φ, hφ⟩ = 0
    refine ((EdgeTwist.trivial W ℝ).capCocycle_spec hW hμ rfl ⟨φ, hφ⟩).unique _ ?_
    -- a cocycle of the interior is one of the manifold up to a coboundary
    have hext : ∀ b : SingularSimplex W 1 → ℝ, IsRealOneCocycle b →
        ∃ b', IsRealOneCocycle b' ∧ ∃ g, (EdgeTwist.trivial W ℝ).coboundary 0 g =
          fun σ ↦ b σ - b' (ι.comp σ) := fun b hb ↦ by
      obtain ⟨w, hw⟩ := exists_isRepresentedBy_of_isRealOneCocycle hb
      obtain ⟨v, hv⟩ := exists_map_eq_manifoldInterior hX.1 w
      obtain ⟨b', hb'⟩ := exists_cochain_eq_cycleClass v
      refine ⟨b', isRealOneCocycle_of_cycleClass hb',
        exists_coboundary_eq_of_evalChain_eq_zero fun z hz ↦ ?_⟩
      rw [show evalChain (fun σ ↦ b σ - b' (ι.comp σ)) =
          evalChain b - evalChain fun σ ↦ b' (ι.comp σ) from
        singularChains_addHom_ext fun σ ↦ by simp, AddMonoidHom.sub_apply, hw ⟨z, hz⟩,
        (RealFirstCohomology.IsRepresentedBy.map hb' ι) ⟨z, hz⟩,
        show RealFirstCohomology.map ι v = w from hv, sub_self]
    have hWN : ∀ x, x ∈ W ∨ x ∈ N := fun x ↦
      (em (x ∈ W)).imp_right fun h ↦ hBN h
    have hev : ∀ b' : SingularSimplex X 1 → ℝ, IsRealOneCocycle b' →
        linearCombination ℝ (realCupCochain A b')
          ((EdgeTwist.trivial X ℝ).boundary 2 μ) = 0 := fun b' hb' ↦ by
      obtain ⟨v, hv⟩ := exists_isRepresentedBy_of_isRealOneCocycle hb'
      let j : C((manifoldBoundary 3 X), X) := ⟨Subtype.val, continuous_subtype_val⟩
      obtain ⟨g, hg⟩ := exists_eq_sub_vertex (a := fun σ ↦ b' (j.comp σ)) fun z hz ↦ by
        rw [(RealFirstCohomology.IsRepresentedBy.map hv j) ⟨z, hz⟩, hres v]
        rfl
      let G : SingularSimplex X 0 → ℝ := Function.extend (fun σ ↦ j.comp σ) g 0
      let q : SingularSimplex X 1 → ℝ := fun σ ↦ A σ * G (σ.vertex 1)
      have hB : ∀ σ : SingularSimplex X 2, range σ ⊆ manifoldBoundary 3 X →
          realCupCochain A b' σ = -(EdgeTwist.trivial X ℝ).coboundary 1 q σ := fun σ hσ ↦ by
        obtain ⟨τ, rfl⟩ : ∃ τ : SingularSimplex (manifoldBoundary 3 X) 2, j.comp τ = σ :=
          ⟨⟨fun t ↦ ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ ↦ rfl⟩
        have hG : ∀ ρ, G (j.comp ρ) = g ρ := Function.Injective.extend_apply
          (fun _ _ h ↦ ContinuousMap.ext fun t ↦ Subtype.ext (DFunLike.congr_fun h t)) _ _
        have hA0 := hdA (j.comp τ) (hσ.trans hBN)
        rw [coboundary_trivial_one] at hA0
        rw [coboundary_trivial_one]
        simp only [q, realCupCochain, SingularSimplex.face_two_eq_edge,
          SingularSimplex.face_zero_eq_edge]
        simp only [show ∀ i k, SingularSimplex.edge (j.comp τ) i k = j.comp (τ.edge i k) from
          fun _ _ ↦ rfl] at hA0 ⊢
        simp only [show ∀ ρ : SingularSimplex (manifoldBoundary 3 X) 1, ∀ k,
          SingularSimplex.vertex (j.comp ρ) k = j.comp (ρ.vertex k) from fun _ _ ↦ rfl, hG, hg,
          SingularSimplex.vertex_edge, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination g (τ.vertex 2) * hA0
      have hsum : linearCombination ℝ (realCupCochain A b')
          ((EdgeTwist.trivial X ℝ).boundary 2 μ) = -linearCombination ℝ
            ((EdgeTwist.trivial X ℝ).coboundary 1 q) ((EdgeTwist.trivial X ℝ).boundary 2 μ) := by
        simp only [linearCombination_apply, Finsupp.sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun σ hσ ↦ by rw [hB σ (hμ hσ)]; simp
      rw [hsum, ← EdgeTwist.linearCombination_boundary, EdgeTwist.boundary_boundary, map_zero,
        neg_zero]
    -- so every cocycle vanishes on the cap product
    filter_upwards [(EdgeTwist.trivial W ℝ).capCocycle_spec hW hμ rfl ⟨φ, hφ⟩,
      eventually_linearCombination_cap_coboundary hW hN hWN hBN hμ hdA] with r ⟨hz, _⟩ hval
    have hz0 : (EdgeTwist.trivial W ℝ).boundary 0 _ ∈
        twistedWithin ℝ (Subtype.val ⁻¹' (manifoldBoundary 3 X)) 0 := hz.2
    rw [hB, twistedWithin_empty, Submodule.mem_bot] at hz0
    obtain ⟨w, hw⟩ := exists_boundary_eq_of_forall_cocycle (z := _) fun b hb ↦ by
      obtain ⟨b', hb', g, hg⟩ := hext b hb
      rw [show b = (EdgeTwist.trivial W ℝ).coboundary 0 g + fun σ ↦ b' (ι.comp σ) by
        rw [hg]; funext σ; simp]
      rw [show linearCombination ℝ ((EdgeTwist.trivial W ℝ).coboundary 0 g +
          fun σ ↦ b' (ι.comp σ)) = linearCombination ℝ ((EdgeTwist.trivial W ℝ).coboundary 0 g) +
            linearCombination ℝ (fun σ ↦ b' (ι.comp σ)) from lhom_ext fun σ t ↦ by simp [mul_add],
        LinearMap.add_apply, hval b' hb', hev b' hb', ← EdgeTwist.linearCombination_boundary,
        hz0, map_zero, add_zero]
    exact ⟨hz, relClass_eq_zero.2 ⟨w, twistedWithin_univ (R := ℝ).ge trivial, by
      rw [show (EdgeTwist.trivial W ℝ).boundary 1 w = _ from hw, sub_self]; exact zero_mem _⟩⟩
  rw [EdgeTwist.trivial_inv] at hξd
  choose U hU hU' using fun x : (manifoldBoundary 3 X) ↦ hξ x.1 x.2
  let V : Option (manifoldBoundary 3 X) → Set X := fun o ↦ o.elim W fun x ↦ interior (U x) ∩ N
  let e : SingularSimplex X 1 → ℝ := fun σ ↦
    if h : range σ ⊆ W then A σ - ξ ⟨fun t ↦ ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
    else A σ
  have he : ∀ x, ∀ σ : SingularSimplex X 1, range σ ⊆ V (some x) → e σ = A σ := fun x σ hσ ↦ by
    by_cases h : range σ ⊆ W
    · simp only [e, dif_pos h]
      rw [hU' x, sub_zero]
      rintro _ ⟨t, rfl⟩
      exact interior_subset (hσ ⟨t, rfl⟩).1
    · simp only [e, dif_neg h]
  have heW : ∀ σ : SingularSimplex W 1, e (ι.comp σ) = A (ι.comp σ) - ξ σ := fun σ ↦ by
    have h : range (ι.comp σ) ⊆ W := range_subset_iff.2 fun t ↦ (σ t).2
    simp only [e, dif_pos h]
    rfl
  have hVo : ∀ o, IsOpen (V o) := by
    rintro (_ | _)
    exacts [hW, isOpen_interior.inter hN]
  have hVB : ∀ x : (manifoldBoundary 3 X), (x : X) ∈ V (some x) := fun x ↦
    ⟨mem_interior_iff_mem_nhds.2 (hU x), hBN x.2⟩
  obtain ⟨u₀, hu₀, hu₀e⟩ := (EdgeTwist.trivial X ℝ).exists_cocycle_eq_on_small
    (φ := e) hVo (fun x ↦ (em (x ∈ W)).elim (fun h ↦ ⟨none, h⟩) fun h ↦ ⟨some ⟨x, h⟩, hVB ⟨x, h⟩⟩)
    fun σ ↦ by
      rintro ⟨_ | x, hσ⟩
      · obtain ⟨τ, rfl⟩ : ∃ τ : SingularSimplex W 2, ι.comp τ = σ :=
          ⟨⟨fun t ↦ ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ ↦ rfl⟩
        rw [← coboundary_trivial_comp ι e τ, funext heW,
          show (fun σ : SingularSimplex W 1 ↦ A (ι.comp σ) - ξ σ) =
            (fun σ : SingularSimplex W 1 ↦ A (ι.comp σ)) - ξ from rfl, map_sub, hξd]
        exact sub_self _
      · rw [show (EdgeTwist.trivial X ℝ).coboundary 1 e σ =
            (EdgeTwist.trivial X ℝ).coboundary 1 A σ by
          simp only [EdgeTwist.coboundary_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [he x (σ.face i) ((range_comp_subset_range _ σ).trans hσ)]]
        exact hdA σ (hσ.trans inter_subset_right)
  obtain ⟨v, hv⟩ := exists_isRepresentedBy_of_isRealOneCocycle
    (coboundary_trivial_eq_zero_iff.1 hu₀)
  let j : C((manifoldBoundary 3 X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let k : C((manifoldBoundary 3 X), N) := ⟨inclusion hBN, continuous_inclusion hBN⟩
  obtain ⟨g', hg'⟩ := exists_coboundary_eq_of_evalChain_eq_zero
    (a := fun σ ↦ u₀ (j.comp σ)) fun z hz ↦ by
      rw [(RealFirstCohomology.IsRepresentedBy.map hv j) ⟨z, hz⟩, hres v]
      rfl
  have hd : (EdgeTwist.trivial (manifoldBoundary 3 X) ℝ).coboundary 1
      (a - (EdgeTwist.trivial (manifoldBoundary 3 X) ℝ).coboundary 0 g') = 0 := by
    rw [map_sub, ha, EdgeTwist.coboundary_coboundary, sub_zero]
  obtain ⟨ψ, -, hψ⟩ := (EdgeTwist.trivial (manifoldBoundary 3 X) ℝ).exists_small_coboundary_eq
    (U := fun x : (manifoldBoundary 3 X) ↦ j ⁻¹' V (some x)) (fun x ↦ (hVo _).preimage j.continuous)
    (fun x ↦ ⟨x, hVB x⟩) hd fun σ ⟨x, hx⟩ ↦ by
      have h : range (j.comp σ) ⊆ V (some x) := range_subset_iff.2 fun t ↦ hx ⟨t, rfl⟩
      rw [Pi.sub_apply, congrFun hg' σ, hu₀e _ ⟨_, h⟩, he x _ h,
        show j.comp σ = ν.comp (k.comp σ) from rfl, hA,
        show r.comp (k.comp σ) = σ from ContinuousMap.ext fun t ↦ hr (σ t), sub_self]
  refine AddMonoidHom.ext fun h ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective h
  rw [← hau z, ← linearCombination_scalarChain (R := ℝ),
    show a = (EdgeTwist.trivial (manifoldBoundary 3 X) ℝ).coboundary 0 (g' + ψ) by
      rw [map_add, hψ]; abel,
    ← EdgeTwist.linearCombination_boundary, boundary_scalarChain,
    show singularBoundary (manifoldBoundary 3 X) 0 z.1 = 0 from z.2, map_zero, map_zero]
  rfl

/-- Without integral first cohomology every integral one-cocycle of a path connected space is a
coboundary. -/
theorem exists_coboundary_eq_of_subsingleton_firstCohomology [PathConnectedSpace X]
    [Subsingleton (FirstCohomology X)] {c : SingularSimplex X 1 → ℤ}
    (hc : (EdgeTwist.trivial X ℤ).coboundary 1 c = 0) :
    ∃ g, (EdgeTwist.trivial X ℤ).coboundary 0 g = c := by
  refine exists_coboundary_eq_of_forall_cycle fun z hz ↦ ?_
  have hcyc : ofTwistedInt 1 z ∈ singularCycles X 0 := by
    show singularBoundary X 0 _ = 0
    rw [singularBoundary_ofTwistedInt, hz, map_zero]
  have hker : (cycleClass X 0).ker ≤ ((evalChain c).comp (singularCycles X 0).subtype).ker :=
    fun w hw ↦ by
    obtain ⟨v, hv⟩ := (cycleClass_eq_zero_iff w).1 hw
    show evalChain c w.1 = 0
    rw [← hv, ← linearCombination_scalarChain (R := ℤ), ← boundary_scalarChain,
      EdgeTwist.linearCombination_boundary, hc]
    simp
  have h := (cycleClass X 0).liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv cycleClass_surjective) ⟨_, hker⟩ ⟨_, hcyc⟩
  rw [Subsingleton.elim (α := FirstCohomology X) ((cycleClass X 0).liftOfRightInverse _ _ _) 0] at h
  rw [← scalarChain_ofTwistedInt z, linearCombination_scalarChain]
  exact h.symm

/-- A closed orientable surface without first cohomology has no first homology. -/
theorem subsingleton_singularHomology_one_of_firstCohomology [CompactSpace X]
    [PathConnectedSpace X] (hX : IsOrientableManifold 2 X) (hb : manifoldBoundary 2 X = ∅)
    [Subsingleton (FirstCohomology X)] : Subsingleton (singularHomology 1 X) := by
  have := hX.1.t2Space
  obtain ⟨μ, hμ, hgen⟩ := hX.exists_fundamentalChain (m := 0) ℤ
  have hac := EdgeTwist.capTheory_isAcyclicOn_univ_of_isLocalGenerator
    (EdgeTwist.trivial (univ : Set X) ℤ) (m := 0) hX.1 isOpen_univ hμ fun x _ ↦ hgen x
  have hsurj := ((EdgeTwist.trivial (univ : Set X) ℤ).capHomology_bijective isOpen_univ hμ hac
    (show 1 + 1 = 1 + 1 from rfl)).2
  let l : C(X, (univ : Set X)) := ⟨fun x ↦ ⟨x, trivial⟩, by fun_prop⟩
  let v : C((univ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hzero : ∀ q : (EdgeTwist.trivial (univ : Set X) ℤ).SupportedCohomology 1, q = 0 := by
    intro q
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    have hd : (EdgeTwist.trivial (univ : Set X) ℤ).coboundary 1 φ = 0 := by
      rw [← EdgeTwist.trivial_inv]; exact hφ.2
    obtain ⟨g, hg⟩ := exists_coboundary_eq_of_subsingleton_firstCohomology
      (c := fun σ ↦ φ (l.comp σ)) (funext fun σ ↦
        (coboundary_trivial_comp l φ σ).trans (congrFun hd _))
    show φ ∈ (EdgeTwist.trivial (univ : Set X) ℤ).supportedCoboundaries 1
    refine ⟨fun σ ↦ g (v.comp σ), by rw [compl_univ, locallyZero_empty]; trivial, ?_⟩
    rw [EdgeTwist.trivial_inv]
    exact funext fun σ ↦ (coboundary_trivial_comp v g σ).trans (congrFun hg _)
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective x
  have hz : (EdgeTwist.trivial (univ : Set X) ℤ).boundary 0
      (scalarChain ℤ 1 (pushChain l 1 z.1)) = 0 := by
    rw [boundary_scalarChain, ← pushChain_singularBoundary,
      show singularBoundary X 0 z.1 = 0 from z.2, map_zero, map_zero]
  obtain ⟨q, hq⟩ := hsurj (relClass _ _ _ 1 ⟨scalarChain ℤ 1 (pushChain l 1 z.1),
    twistedWithin_univ (R := ℤ).ge trivial, Submodule.mem_comap.2 (by rw [hz]; exact zero_mem _)⟩)
  rw [hzero q, map_zero, eq_comm, relClass_eq_zero] at hq
  obtain ⟨w, -, hw⟩ := hq
  rw [hb, preimage_empty, twistedWithin_empty, Submodule.mem_bot, sub_eq_zero] at hw
  rw [cycleClass_eq_zero_iff]
  refine ⟨pushChain v 2 (ofTwistedInt 2 w), ?_⟩
  rw [← pushChain_singularBoundary, singularBoundary_ofTwistedInt, ← hw, ofTwistedInt_scalarChain,
    ← pushChain_comp, show v.comp l = ContinuousMap.id X from rfl, pushChain_id]

/-- A path connected space without first homology has one homomorphism of its fundamental group to
`ℤ/2`. -/
theorem homTwoCard_eq_one_of_subsingleton_singularHomology [PathConnectedSpace X]
    [Subsingleton (singularHomology 1 X)] : homTwoCard X = 1 := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
  have : Subsingleton ((singularChainComplex X).homology 1) :=
    ‹Subsingleton (singularHomology 1 X)›
  have : Subsingleton (AbelianizedFundamentalGroup X x) :=
    (Hurewicz.hurewiczIso x).toLinearEquiv.injective.subsingleton
  rw [homTwoCard_eq x, Nat.card_eq_one_iff_unique]
  refine ⟨subsingleton_of_forall_eq 1 fun φ ↦ MonoidHom.ext fun γ ↦ ?_, ⟨1⟩⟩
  have h : Abelianization.of γ = 1 := congrArg Additive.toMul
    (Subsingleton.elim (α := AbelianizedFundamentalGroup X x)
      (Additive.ofMul (Abelianization.of γ)) 0)
  rw [← Abelianization.lift_apply_of φ γ, h, map_one, MonoidHom.one_apply]

/-- A real class that vanishes on each component of a set vanishes on the set. -/
theorem realFirstCohomology_map_eq_zero_of_components {B : Set X} {v : RealFirstCohomology X}
    (h : ∀ x ∈ B, RealFirstCohomology.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn B x, X)) v = 0) :
    RealFirstCohomology.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) v = 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_cochain_eq_cycleClass v
  let incl : ∀ C : Set X, C(C, X) := fun _ ↦ ⟨Subtype.val, continuous_subtype_val⟩
  have hC : ∀ C : Set X, ∃ F : SingularSimplex X 0 → ℝ, (∃ x ∈ B, connectedComponentIn B x = C) →
      ∀ σ : SingularSimplex X 1, range σ ⊆ C → b σ = F (σ.vertex 1) - F (σ.vertex 0) := fun C ↦ by
    by_cases hC : ∃ x ∈ B, connectedComponentIn B x = C
    swap
    · exact ⟨0, fun h ↦ absurd h hC⟩
    obtain ⟨x, hx, rfl⟩ := hC
    obtain ⟨g, hg⟩ := exists_eq_sub_vertex
      (a := fun σ ↦ b ((incl (connectedComponentIn B x)).comp σ)) fun z hz ↦ by
        rw [(RealFirstCohomology.IsRepresentedBy.map hb _) ⟨z, hz⟩, h x hx]
        rfl
    refine ⟨Function.extend (fun τ ↦ (incl _).comp τ) g 0, fun _ σ hσ ↦ ?_⟩
    obtain ⟨τ, rfl⟩ : ∃ τ : SingularSimplex (connectedComponentIn B x) 1, (incl _).comp τ = σ :=
      ⟨⟨fun t ↦ ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ ↦ rfl⟩
    have hinj : Function.Injective fun τ : SingularSimplex (connectedComponentIn B x) 0 ↦
        (incl _).comp τ :=
      fun _ _ e ↦ ContinuousMap.ext fun t ↦ Subtype.ext (DFunLike.congr_fun e t)
    rw [show ∀ k, SingularSimplex.vertex ((incl _).comp τ) k = (incl _).comp (τ.vertex k) from
      fun _ ↦ rfl, show ∀ k, SingularSimplex.vertex ((incl _).comp τ) k =
        (incl _).comp (τ.vertex k) from fun _ ↦ rfl, hinj.extend_apply, hinj.extend_apply]
    exact hg τ
  choose F hF using hC
  let q : SingularSimplex B 0 → ℝ := fun p ↦
    F (connectedComponentIn B (p (simplexVertex 0))) ((incl B).comp p)
  have he : evalChain (fun σ ↦ b ((incl B).comp σ)) =
      (evalChain q).comp (singularBoundary B 0) := singularChains_addHom_ext fun σ ↦ by
    rw [evalChain_toChain, AddMonoidHom.comp_apply, σ.singularBoundary_eq_vertex, map_sub,
      evalChain_toChain, evalChain_toChain]
    have hsub : ∀ t, (σ t : X) ∈ connectedComponentIn B (σ (simplexVertex 0) : B) := fun t ↦
      (isPreconnected_range ((incl B).comp σ).continuous).subset_connectedComponentIn
        (mem_range_self (simplexVertex 0)) (range_subset_iff.2 fun t ↦ (σ t).2) (mem_range_self t)
    have hv : ∀ k, connectedComponentIn B ((σ.vertex k) (simplexVertex 0) : B) =
        connectedComponentIn B (σ (simplexVertex 0) : B) := fun k ↦
      (connectedComponentIn_eq (hsub _)).symm
    simp only [q, hv]
    exact hF _ ⟨_, (σ (simplexVertex 0)).2, rfl⟩ ((incl B).comp σ) (range_subset_iff.2 hsub)
  refine AddMonoidHom.ext fun a ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective a
  rw [← (RealFirstCohomology.IsRepresentedBy.map hb (incl B)) z, he, AddMonoidHom.comp_apply,
    show singularBoundary B 0 z.1 = 0 from z.2, map_zero]
  rfl

variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- On the boundary of a compact orientable 3-manifold, if it is not empty and none of its
components is a sphere, some class of the manifold is non-zero on some component. -/
theorem exists_firstCohomology_ne_zero_on_boundary (hor : IsOrientableManifold 3 M)
    (hb : (manifoldBoundary 3 M).Nonempty)
    (hsphere : ∀ x ∈ manifoldBoundary 3 M, IsEmpty (connectedComponentIn (manifoldBoundary 3 M) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ x ∈ manifoldBoundary 3 M, ∃ φ : FirstCohomology M, φ.comp (singularHomologyMap 1
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(connectedComponentIn (manifoldBoundary 3 M) x, M))) ≠ 0 := by
  classical
  by_contra! hall
  have := hor.1.t2Space
  have := addGroup_fg_singularHomology_one (X := M) hor.1.hasConvexNhds
  have hres := fun v : RealFirstCohomology M ↦
    realFirstCohomology_map_eq_zero_of_components (B := manifoldBoundary 3 M) (v := v)
      fun x hx ↦ AddMonoidHom.ext fun a ↦
        addMonoidHom_real_apply_eq_zero (fun φ ↦ DFunLike.congr_fun (hall x hx φ) a) v
  set B := manifoldBoundary 3 M
  obtain ⟨c, ρ, τ, -, hcol, hsub, -⟩ := IsSmoothTwoSidedSurface.exists_boundaryCollar (M := M)
    (S := (∅ : Set M)) (U := ∅) (f := fun _ => 0) isClosed_empty isOpen_empty
    contMDiffOn_const (by simp) (by simp)
  have hc := hcol.isOpenEmbedding
  have := subsingleton_realFirstCohomology_manifoldBoundary hor hres hc.isOpen_range hsub
    ((⟨Prod.fst, continuous_fst⟩ : C(B × Ico (0 : ℝ) 1, B)).comp
      ⟨hc.isEmbedding.toHomeomorph.symm, hc.isEmbedding.toHomeomorph.symm.continuous⟩)
    fun b ↦ congrArg Prod.fst
      ((Homeomorph.symm_apply_eq _).2 (Subtype.ext (hcol.apply_zero b).symm) :
      hc.isEmbedding.toHomeomorph.symm _ = (b, ⟨0, by simp⟩))
  obtain ⟨x, hx⟩ := hb
  have := hor.1.secondCountable
  have hB : IsTopologicalManifoldWithBoundary 2 B :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      hor.1.manifoldInterior_boundary_eq_univ
  have := hB.locallyPathConnectedSpace
  let K : Set B := connectedComponent ⟨x, hx⟩
  have hKo : IsOpen K := isOpen_connectedComponent
  have := isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary (n := 3) (M := M)).isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hKe := hKo.isOpenEmbedding_subtypeVal
  have hK := hB.of_isOpenEmbedding hKe
  have := hK.locallyPathConnectedSpace
  have : PathConnectedSpace K := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hKb : manifoldBoundary 2 K = ∅ := manifoldBoundary_eq_empty_iff.2 <|
    eq_univ_of_forall fun y ↦
      (OpenPartialHomeomorph.mem_manifoldInterior_iff (hKe.toOpenPartialHomeomorph _)
        (by simp)).2 (hor.1.manifoldInterior_boundary_eq_univ ▸ mem_univ _)
  -- a point of the collar over the component and a height
  let j : ℝ → Ico (0 : ℝ) 1 := fun t ↦
    ⟨(1 + ((orderIsoIooNegOneOne ℝ).toHomeomorph t : ℝ)) / 2,
      by linarith [((orderIsoIooNegOneOne ℝ).toHomeomorph t).2.1],
      by linarith [((orderIsoIooNegOneOne ℝ).toHomeomorph t).2.2]⟩
  have hj : IsOpenEmbedding j := by
    have h : IsOpenEmbedding (Subtype.val ∘ j) :=
      (((Homeomorph.addLeft (1 : ℝ)).trans (Homeomorph.mulRight₀ (2⁻¹ : ℝ)
          (by norm_num))).isOpenEmbedding.comp
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
          (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding) :)
    refine .of_continuous_injective_isOpenMap
      (IsInducing.subtypeVal.continuous_iff.2 h.continuous) h.injective.of_comp fun U hU ↦ ?_
    rw [← preimage_image_eq (j '' U) Subtype.val_injective, ← image_comp]
    exact (h.isOpenMap U hU).preimage continuous_subtype_val
  have hKor : IsOrientableManifold 2 K :=
    isOrientableManifold_two_of_prod_real hK (hor.of_isOpenEmbedding (hc.comp (hKe.prodMap hj)))
  have : Subsingleton (FirstCohomology K) := by
    let v : C(K, B) := ⟨Subtype.val, continuous_subtype_val⟩
    let s : C(B, K) := ⟨fun y ↦ if h : y ∈ K then ⟨y, h⟩ else ⟨⟨x, hx⟩, mem_connectedComponent⟩, by
      refine continuous_iff_continuousAt.2 fun y ↦ IsInducing.subtypeVal.continuousAt_iff.2 ?_
      by_cases hy : y ∈ K
      · refine continuousAt_id.congr ?_
        filter_upwards [hKo.mem_nhds hy] with z hz
        simp [hz]
      · refine (continuousAt_const (y := (⟨x, hx⟩ : B))).congr ?_
        filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hy] with z hz
        simp [show z ∉ K from hz]⟩
    refine subsingleton_of_forall_eq 0 fun u ↦ AddMonoidHom.ext fun a ↦ ?_
    have h := DFunLike.congr_fun (Subsingleton.elim
      (RealFirstCohomology.map s ((Int.castAddHom ℝ).comp u)) 0) (singularHomologyMap 1 v a)
    simp only [RealFirstCohomology.map, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.comp_apply,
      AddMonoidHom.zero_apply] at h
    rw [← singularHomologyMap_comp, show s.comp v = ContinuousMap.id K from
      ContinuousMap.ext fun y ↦ dif_pos y.2, singularHomologyMap_id] at h
    exact Int.cast_eq_zero.1 h
  have := subsingleton_singularHomology_one_of_firstCohomology hKor hKb
  obtain ⟨φ⟩ := nonempty_homeomorph_sphere_of_homTwoCard_eq_one hK hKb
    homTwoCard_eq_one_of_subsingleton_singularHomology
  exact (hsphere x hx).false ((((IsEmbedding.subtypeVal.homeomorphImage K).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm)).symm.trans φ))

/-- A compact orientable 3-manifold with non-empty boundary, none of whose components
is a sphere, has non-zero first cohomology. -/
theorem nontrivial_firstCohomology_of_boundary (hor : IsOrientableManifold 3 M)
    (hb : (manifoldBoundary 3 M).Nonempty)
    (hsphere : ∀ x ∈ manifoldBoundary 3 M, IsEmpty (connectedComponentIn (manifoldBoundary 3 M) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Nontrivial (FirstCohomology M) := by
  obtain ⟨x, -, φ, hφ⟩ := exists_firstCohomology_ne_zero_on_boundary hor hb hsphere
  exact ⟨φ, 0, fun h ↦ hφ (by rw [h]; rfl)⟩

end Canon
