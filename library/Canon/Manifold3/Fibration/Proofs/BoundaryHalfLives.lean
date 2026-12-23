/-
At least half of the first classes of the boundary of a compact oriented 3-manifold extend.
-/
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.BoundaryCohomology
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Half lives

On a compact oriented 3-manifold a class of the boundary is spread over a collar; its cup product
with a class of the manifold is evaluated on the boundary of the fundamental chain.  A class of
the boundary orthogonal to all classes of the manifold extends, by duality in the interior, so
the classes that extend fill at least half.

Route: the collar and cup product argument of
`Canon.exists_firstCohomology_ne_zero_on_boundary`, made quantitative.

## Main results

* `Canon.exists_pairing_restriction`
* `Canon.finrank_realFirstCohomology_boundary_le`
-/

noncomputable section

open Finsupp Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- A linear choice of representing cochains of the real classes. -/
theorem exists_linearMap_isRepresentedBy (X : Type) [TopologicalSpace X] :
    ∃ s : RealFirstCohomology X →ₗ[ℝ] (SingularSimplex X 1 → ℝ),
      ∀ u, RealFirstCohomology.IsRepresentedBy u (s u) := by
  let B := Module.Basis.ofVectorSpace ℝ (RealFirstCohomology X)
  choose a ha using fun u : RealFirstCohomology X ↦ exists_cochain_eq_cycleClass u
  refine ⟨B.constr ℝ fun i ↦ a (B i), fun u z ↦ ?_⟩
  let L : (SingularSimplex X 1 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ evalChain f z.1
      map_add' := fun f g ↦ by
        rw [show evalChain (f + g) = evalChain f + evalChain g from
          singularChains_addHom_ext fun σ ↦ by simp, AddMonoidHom.add_apply]
      map_smul' := fun c f ↦ by
        rw [show evalChain (c • f) = (AddMonoidHom.mulLeft c).comp (evalChain f) from
          singularChains_addHom_ext fun σ ↦ by simp]
        rfl }
  let e : RealFirstCohomology X →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ u (cycleClass X 0 z)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h : L.comp (B.constr ℝ fun i ↦ a (B i)) = e := B.ext fun i ↦ by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis]
    exact ha (B i) z
  exact LinearMap.congr_fun h u

/-- The value of the cup product on a chain, as a bilinear map. -/
theorem exists_bilinear_realCupCochain (c : SingularSimplex X 2 →₀ ℝ) :
    ∃ V : (SingularSimplex X 1 → ℝ) →ₗ[ℝ] (SingularSimplex X 1 → ℝ) →ₗ[ℝ] ℝ,
      ∀ a b, V a b = linearCombination ℝ (realCupCochain a b) c := by
  refine ⟨LinearMap.mk₂ ℝ (fun a b ↦ linearCombination ℝ (realCupCochain a b) c) ?_ ?_ ?_ ?_,
    fun _ _ ↦ rfl⟩
  all_goals intros
  all_goals simp only [linearCombination_apply, Finsupp.sum, realCupCochain, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  all_goals exact Finset.sum_congr rfl fun σ _ ↦ by ring

/-- Half lives: the boundary of a compact oriented 3-manifold pairs linearly with the classes of
the manifold, those which vanish on it giving zero, and a class of the boundary orthogonal to all
of them extends. -/
theorem exists_pairing_restriction [CompactSpace X] (hX : IsOrientableManifold 3 X) {N : Set X}
    (hN : IsOpen N) (hBN : manifoldBoundary 3 X ⊆ N) (r : C(N, manifoldBoundary 3 X))
    (hr : ∀ b : manifoldBoundary 3 X, r ⟨b, hBN b.2⟩ = b) :
    ∃ Φ : RealFirstCohomology (manifoldBoundary 3 X) →ₗ[ℝ]
        Module.Dual ℝ (RealFirstCohomology X),
      (∀ u v, RealFirstCohomology.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) v = 0 → Φ u v = 0) ∧
      ∀ u, Φ u = 0 → u ∈ LinearMap.range (RealFirstCohomology.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X))) := by
  classical
  have := hX.1.t2Space
  set W := manifoldInterior 3 X
  have hW : IsOpen W := isOpen_manifoldInterior
  obtain ⟨μ, hμ, hgen⟩ := hX.exists_fundamentalChain (m := 1) ℝ
  have hac := EdgeTwist.capTheory_isAcyclicOn_univ_of_isLocalGenerator
    (EdgeTwist.trivial W ℝ) (m := 1) hX.1 hW hμ fun x _ ↦ hgen x
  obtain ⟨s, hs⟩ := exists_linearMap_isRepresentedBy (manifoldBoundary 3 X)
  obtain ⟨t, ht⟩ := exists_linearMap_isRepresentedBy X
  let ext : (SingularSimplex (manifoldBoundary 3 X) 1 → ℝ) →ₗ[ℝ] (SingularSimplex X 1 → ℝ) :=
    { toFun := fun a σ ↦ if h : range σ ⊆ N
        then a (r.comp ⟨fun t ↦ ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩) else 0
      map_add' := fun a a' ↦ funext fun σ ↦ by by_cases h : range σ ⊆ N <;> simp [h]
      map_smul' := fun c a ↦ funext fun σ ↦ by by_cases h : range σ ⊆ N <;> simp [h] }
  obtain ⟨V, hV⟩ := exists_bilinear_realCupCochain ((EdgeTwist.trivial X ℝ).boundary 2 μ)
  let ν : C(N, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hA : ∀ a (ρ : SingularSimplex N 1), ext a (ν.comp ρ) = a (r.comp ρ) := fun a ρ ↦ by
    have h : range (ν.comp ρ) ⊆ N := range_subset_iff.2 fun t ↦ (ρ t).2
    simp only [ext, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h]
    rfl
  have hdA : ∀ a, (EdgeTwist.trivial (manifoldBoundary 3 X) ℝ).coboundary 1 a = 0 →
      ∀ τ : SingularSimplex X 2, range τ ⊆ N →
      (EdgeTwist.trivial X ℝ).coboundary 1 (ext a) τ = 0 := fun a ha τ hτ ↦ by
    obtain ⟨ρ, rfl⟩ : ∃ ρ, ν.comp ρ = τ :=
      ⟨⟨fun t ↦ ⟨τ t, hτ ⟨t, rfl⟩⟩, τ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ ↦ rfl⟩
    rw [← coboundary_trivial_comp ν (ext a) ρ, funext (hA a), coboundary_trivial_comp r a, ha]
    rfl
  let j : C((manifoldBoundary 3 X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the value depends only on the restriction of the class to the boundary
  have hzero : ∀ a, (EdgeTwist.trivial (manifoldBoundary 3 X) ℝ).coboundary 1 a = 0 →
      ∀ (b' : SingularSimplex X 1 → ℝ) (v : RealFirstCohomology X),
        RealFirstCohomology.IsRepresentedBy v b' →
        RealFirstCohomology.map j v = 0 → V (ext a) b' = 0 := fun a ha b' v hv hres ↦ by
    obtain ⟨g, hg⟩ := exists_eq_sub_vertex (a := fun σ ↦ b' (j.comp σ)) fun z hz ↦ by
      rw [(RealFirstCohomology.IsRepresentedBy.map hv j) ⟨z, hz⟩, hres]
      rfl
    let G : SingularSimplex X 0 → ℝ := Function.extend (fun σ ↦ j.comp σ) g 0
    let q : SingularSimplex X 1 → ℝ := fun σ ↦ ext a σ * G (σ.vertex 1)
    have hB : ∀ σ : SingularSimplex X 2, range σ ⊆ manifoldBoundary 3 X →
        realCupCochain (ext a) b' σ = -(EdgeTwist.trivial X ℝ).coboundary 1 q σ := fun σ hσ ↦ by
      obtain ⟨τ, rfl⟩ : ∃ τ : SingularSimplex (manifoldBoundary 3 X) 2, j.comp τ = σ :=
        ⟨⟨fun t ↦ ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ ↦ rfl⟩
      have hG : ∀ ρ, G (j.comp ρ) = g ρ := Function.Injective.extend_apply
        (fun _ _ h ↦ ContinuousMap.ext fun t ↦ Subtype.ext (DFunLike.congr_fun h t)) _ _
      have hA0 := hdA a ha (j.comp τ) (hσ.trans hBN)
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
    have hsum : linearCombination ℝ (realCupCochain (ext a) b')
        ((EdgeTwist.trivial X ℝ).boundary 2 μ) = -linearCombination ℝ
          ((EdgeTwist.trivial X ℝ).coboundary 1 q) ((EdgeTwist.trivial X ℝ).boundary 2 μ) := by
      simp only [linearCombination_apply, Finsupp.sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun σ hσ ↦ by rw [hB σ (hμ hσ)]; simp
    rw [hV, hsum, ← EdgeTwist.linearCombination_boundary, EdgeTwist.boundary_boundary, map_zero,
      neg_zero]
  have hcoc : ∀ u, (EdgeTwist.trivial (manifoldBoundary 3 X) ℝ).coboundary 1 (s u) = 0 := fun u ↦
    coboundary_trivial_eq_zero_iff.2 (isRealOneCocycle_of_cycleClass (hs u))
  refine ⟨(V.comp (ext.comp s)).compl₂ t, fun u v hv ↦ hzero _ (hcoc u) _ v (ht v) hv,
    fun u hu ↦ ?_⟩
  let A := ext (s u)
  have ha := hcoc u
  have hau := hs u
  replace hdA : ∀ τ : SingularSimplex X 2, range τ ⊆ N →
      (EdgeTwist.trivial X ℝ).coboundary 1 A τ = 0 := hdA (s u) ha
  replace hA : ∀ ρ : SingularSimplex N 1, A (ν.comp ρ) = s u (r.comp ρ) := hA (s u)
  have hev : ∀ b' : SingularSimplex X 1 → ℝ, IsRealOneCocycle b' →
      linearCombination ℝ (realCupCochain A b')
        ((EdgeTwist.trivial X ℝ).boundary 2 μ) = 0 := fun b' hb' ↦ by
    obtain ⟨v, hv⟩ := exists_isRepresentedBy_of_isRealOneCocycle hb'
    have h0 : RealFirstCohomology.IsRepresentedBy 0 (b' - t v) := fun z ↦ by
      rw [show evalChain (b' - t v) = evalChain b' - evalChain (t v) from
        singularChains_addHom_ext fun σ ↦ by simp, AddMonoidHom.sub_apply, hv z, ht v z, sub_self]
      rfl
    rw [← hV]
    rw [← sub_add_cancel b' (t v), map_add, hzero _ ha _ 0 h0 (map_zero _)]
    exact (zero_add _).trans (LinearMap.congr_fun hu v)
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
  let V' : Option (manifoldBoundary 3 X) → Set X := fun o ↦ o.elim W fun x ↦ interior (U x) ∩ N
  let e : SingularSimplex X 1 → ℝ := fun σ ↦
    if h : range σ ⊆ W then A σ - ξ ⟨fun t ↦ ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
    else A σ
  have he : ∀ x, ∀ σ : SingularSimplex X 1, range σ ⊆ V' (some x) → e σ = A σ := fun x σ hσ ↦ by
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
  have hVo : ∀ o, IsOpen (V' o) := by
    rintro (_ | _)
    exacts [hW, isOpen_interior.inter hN]
  have hVB : ∀ x : (manifoldBoundary 3 X), (x : X) ∈ V' (some x) := fun x ↦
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
  let k : C((manifoldBoundary 3 X), N) := ⟨inclusion hBN, continuous_inclusion hBN⟩
  have hw₀ : (EdgeTwist.trivial (manifoldBoundary 3 X) ℝ).coboundary 1
      (fun σ ↦ u₀ (j.comp σ)) = 0 := funext fun σ ↦ by
    rw [coboundary_trivial_comp, hu₀]
    rfl
  have hd : (EdgeTwist.trivial (manifoldBoundary 3 X) ℝ).coboundary 1
      (s u - fun σ ↦ u₀ (j.comp σ)) = 0 := by
    rw [map_sub, ha, hw₀, sub_zero]
  obtain ⟨ψ, -, hψ⟩ := (EdgeTwist.trivial (manifoldBoundary 3 X) ℝ).exists_small_coboundary_eq
    (U := fun x : (manifoldBoundary 3 X) ↦ j ⁻¹' V' (some x)) (fun x ↦ (hVo _).preimage j.continuous)
    (fun x ↦ ⟨x, hVB x⟩) hd fun σ ⟨x, hx⟩ ↦ by
      have h : range (j.comp σ) ⊆ V' (some x) := range_subset_iff.2 fun t ↦ hx ⟨t, rfl⟩
      rw [Pi.sub_apply, hu₀e _ ⟨_, h⟩, he x _ h, show j.comp σ = ν.comp (k.comp σ) from rfl, hA,
        show r.comp (k.comp σ) = σ from ContinuousMap.ext fun t ↦ hr (σ t), sub_self]
  refine ⟨v, AddMonoidHom.ext fun h ↦ ?_⟩
  obtain ⟨z, rfl⟩ := cycleClass_surjective h
  rw [← (RealFirstCohomology.IsRepresentedBy.map hv j) z, ← hau z, ← sub_eq_zero,
    ← AddMonoidHom.sub_apply, show evalChain (fun σ ↦ u₀ (j.comp σ)) - evalChain (s u) =
      -evalChain (s u - fun σ ↦ u₀ (j.comp σ)) from singularChains_addHom_ext fun σ ↦ by simp,
    ← hψ, AddMonoidHom.neg_apply, neg_eq_zero, ← linearCombination_scalarChain (R := ℝ),
    ← EdgeTwist.linearCombination_boundary, boundary_scalarChain,
    show singularBoundary (manifoldBoundary 3 X) 0 z.1 = 0 from z.2, map_zero, map_zero]

variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **Half lives.**  The boundary of a compact orientable 3-manifold has at most twice as many
real classes as the manifold. -/
theorem finrank_realFirstCohomology_boundary_le (hor : IsOrientableManifold 3 M) :
    FiniteDimensional ℝ (RealFirstCohomology (manifoldBoundary 3 M)) ∧
      Module.finrank ℝ (RealFirstCohomology (manifoldBoundary 3 M)) ≤
        2 * Module.finrank ℝ (RealFirstCohomology M) := by
  have := hor.1.t2Space
  have := hor.1.secondCountable
  have hB : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M) :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      hor.1.manifoldInterior_boundary_eq_univ
  have := addGroup_fg_singularHomology_one (X := M) hor.1.hasConvexNhds
  have := RealFirstCohomology.finiteDimensional M
  have : CompactSpace (manifoldBoundary 3 M) :=
    isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  have := addGroup_fg_singularHomology_one (X := manifoldBoundary 3 M) hB.hasConvexNhds
  have := RealFirstCohomology.finiteDimensional (manifoldBoundary 3 M)
  refine ⟨this, ?_⟩
  obtain ⟨c, ρ, τ, -, hcol, hsub, -⟩ := IsSmoothTwoSidedSurface.exists_boundaryCollar (M := M)
    (S := (∅ : Set M)) (U := ∅) (f := fun _ => 0) isClosed_empty isOpen_empty
    contMDiffOn_const (by simp) (by simp)
  have hc := hcol.isOpenEmbedding
  obtain ⟨Φ, hΦ, hker⟩ := exists_pairing_restriction hor hc.isOpen_range hsub
    ((⟨Prod.fst, continuous_fst⟩ :
      C(manifoldBoundary 3 M × Ico (0 : ℝ) 1, manifoldBoundary 3 M)).comp
      ⟨hc.isEmbedding.toHomeomorph.symm, hc.isEmbedding.toHomeomorph.symm.continuous⟩)
    fun b ↦ congrArg Prod.fst
      ((Homeomorph.symm_apply_eq _).2 (Subtype.ext (hcol.apply_zero b).symm) :
      hc.isEmbedding.toHomeomorph.symm _ = (b, ⟨0, by simp⟩))
  set j := RealFirstCohomology.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 M, M))
  have h1 := Φ.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_mono (s := LinearMap.ker Φ) (t := LinearMap.range j)
    fun u hu ↦ hker u (LinearMap.mem_ker.1 hu)
  have h3 := Submodule.finrank_mono (s := LinearMap.range Φ)
    (t := (LinearMap.ker j).dualAnnihilator) (by
      rintro _ ⟨u, rfl⟩
      exact (Submodule.mem_dualAnnihilator _).2 fun v hv ↦ hΦ u v (LinearMap.mem_ker.1 hv))
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq (W := LinearMap.ker j)
  have h5 := j.finrank_range_add_finrank_ker
  omega

end Canon
