/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SplittingRetract
import Canon.Lemmas.Surface.PuncturePush.Gluing
import Canon.Lemmas.Surface.PuncturedBorderedClopen
import Canon.Lemmas.Surface.PuncturedBorderedComponents

/-!
# Free interior punctures behind the two glued edges

Let `pr : S₀ → S` glue the boundary edges `a` and `b` of a punctured bordered surface `S₀`.
Behind each of the two edges the surface `S₀` can be pushed off an interior point, towards a
puncture of the boundary circle of the edge, by a family of embeddings which descends to `S`
(`Surface.IsEdgeGluing.exists_puncture_push`).  The composite of the two pushes misses a set `Q`
of two interior points, one in the connected component of `a` and one in that of `b`, so the
stated skein modules of `S₀` and `S` are retracts of those of `S₀ ∖ Q` and `S ∖ pr '' Q`,
compatibly with the splitting homomorphisms (`Skein.IsSplittingHom.exists_retract_of_push`).

## Main statements

* `Surface.mem_connectedComponent_of_apply_mem_connectedComponent`: removing finitely many
  points does not cut a connected component of a surface.
* `Surface.IsEdgeGluing.exists_push_of_edge`: the push behind a boundary edge, without the
  compactification of the surface.
* `Skein.IsSplittingHom.exists_finite_retract`: the retraction onto the surfaces with one more
  interior puncture in the component of each glued edge.
-/

open scoped Manifold ContDiff
open Skein TopologicalSpace Set

universe u v

namespace Surface

/-- **Components of a punctured surface.**  Let the surface `S` be the surface `K` minus the
finite set `P`, through the homeomorphism `e` of `S` onto the open subset `U = K ∖ P`.  Two points
of `S` whose images lie in one connected component of `K` lie in one connected component of `S`:
removing finitely many points does not cut a component of a surface. -/
theorem mem_connectedComponent_of_apply_mem_connectedComponent {K : Type*} [TopologicalSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K] [T1Space K] {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {P : Set K} (hP : P.Finite) {U : Opens K}
    (hU : (U : Set K) = Pᶜ) (e : S ≃ₜ U) {x q : S}
    (h : (e q : K) ∈ connectedComponent (e x : K)) : q ∈ connectedComponent x := by
  let j₀ : S → K := fun x => (e x : K)
  have hj₀ind : Topology.IsInducing j₀ := Topology.IsInducing.subtypeVal.comp e.isInducing
  have hj₀open : IsOpenMap j₀ := U.isOpen.isOpenMap_subtype_val.comp e.isOpenMap
  have hj₀inj : Function.Injective j₀ := Subtype.val_injective.comp e.injective
  have hj₀P : ∀ x, j₀ x ∉ P := fun x hx => by
    have h1 : j₀ x ∈ (U : Set K) := (e x).2
    rw [hU] at h1
    exact h1 hx
  have hC := isClopen_connectedComponent x
  have hZo : IsOpen (j₀ '' connectedComponent x) := hj₀open _ hC.isOpen
  have hcl : closure (j₀ '' connectedComponent x) ⊆ j₀ '' connectedComponent x ∪ P := by
    intro y hy
    by_cases hyP : y ∈ P
    · exact Or.inr hyP
    have h1 : y ∈ (U : Set K) := by rw [hU]; exact hyP
    have hy' : j₀ (e.symm ⟨y, h1⟩) = y := by simp [j₀]
    have hx : e.symm ⟨y, h1⟩ ∈ closure (connectedComponent x) := by
      rw [hj₀ind.closure_eq_preimage_closure_image, mem_preimage, hy']
      exact hy
    rw [hC.isClosed.closure_eq] at hx
    exact Or.inl ⟨_, hx, hy'⟩
  have hclopen : IsClopen (closure (j₀ '' connectedComponent x)) :=
    isClopen_closure_of_closure_subset_union hP hZo hcl
  have h1 : connectedComponent (j₀ x) ⊆ closure (j₀ '' connectedComponent x) :=
    hclopen.connectedComponent_subset (subset_closure ⟨x, mem_connectedComponent, rfl⟩)
  rcases hcl (h1 h) with ⟨z, hz, hzq⟩ | hqP
  · exact hj₀inj hzq ▸ hz
  · exact absurd hqP (hj₀P q)

end Surface


variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}

/-- **A push off a free puncture behind a boundary edge.**  Let `pr : S₀ → S` glue the boundary
edges `a` and `b` of the punctured bordered surface `S₀`, and let `c` be a boundary edge of `S₀`.
Then there are an interior point `q₀` of `S₀` in the connected component of `c` and two families
of maps `Ψ₀ t : S₀ → S₀` and `Ψ t : S → S`, smooth in `(t, z)`, injective and orientation
preserving for `0 ≤ t ≤ 1`, with `pr ∘ Ψ₀ t = Ψ t ∘ pr`, which are the identity near the seam
and the boundary and for `t = 0`, and which at the time `1` miss the points `q₀` and `pr q₀`. -/
theorem Surface.IsEdgeGluing.exists_push_of_edge (hS₀ : Surface.IsPuncturedBordered o₀)
    (hpr : Surface.IsEdgeGluing o₀ o a b pr) {c : Set S₀}
    (hc : ∃ x ∈ (𝓡∂ 2).boundary S₀, c = connectedComponentIn ((𝓡∂ 2).boundary S₀) x) :
    ∃ (q₀ : S₀) (Ψ₀ : ℝ → S₀ → S₀) (Ψ : ℝ → S → S) (N : Set S),
      q₀ ∈ (𝓡∂ 2).interior S₀ ∧ (∀ x ∈ c, q₀ ∈ connectedComponent x) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S₀ => Ψ₀ z.1 z.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S => Ψ z.1 z.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (Ψ₀ t) ∧ o₀.Preserves o₀ (Ψ₀ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (Ψ t) ∧ o.Preserves o (Ψ t)) ∧
      IsOpen N ∧ pr '' a ⊆ N ∧ (𝓡∂ 2).boundary S ⊆ N ∧ (∀ t, ∀ x ∈ N, Ψ t x = x) ∧
      (∀ t z, pr z ∈ N → Ψ₀ t z = z) ∧ (∀ x, Ψ 0 x = x) ∧ (∀ z, Ψ₀ 1 z ≠ q₀) ∧
      (∀ x, Ψ 1 x ≠ pr q₀) ∧ ∀ t z, pr (Ψ₀ t z) = Ψ t (pr z) := by
  obtain ⟨x₀, hx₀, rfl⟩ := hc
  obtain ⟨K, tK, cK, mK, -, P, U, e, -, hK2, hP, -, hcirc, hU, -⟩ := hS₀
  let j₀ : S₀ → K := fun x => (e x : K)
  have hj₀ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j₀ := fun x =>
    (e.isLocalDiffeomorph x).comp (𝓡∂ 2) K (Manifold.isLocalDiffeomorph_subtype_val U (e x))
  have hbdK : j₀ ⁻¹' (𝓡∂ 2).boundary K = (𝓡∂ 2).boundary S₀ :=
    hj₀.preimage_boundary (by simp)
  have hx₀K : j₀ x₀ ∈ (𝓡∂ 2).boundary K := by
    rw [← hbdK] at hx₀
    exact hx₀
  obtain ⟨p, hpc, hpP⟩ := hcirc _ hx₀K
  obtain ⟨q₀, Ψ₀, Ψ, N, hq₀b, hq₀c, rest⟩ := hpr.exists_puncture_push hP hU e hpP
  refine ⟨q₀, Ψ₀, Ψ, N, ?_, fun x hx => ?_, rest⟩
  · rw [← ModelWithCorners.compl_boundary]
    intro hq
    rw [← hbdK] at hq
    exact hq₀b hq
  · have hxx₀ : x ∈ connectedComponent x₀ :=
      isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hx₀) hx
    rw [← connectedComponent_eq hxx₀]
    refine Surface.mem_connectedComponent_of_apply_mem_connectedComponent hP hU
      e.toHomeomorph ?_
    have hp0 : p ∈ connectedComponent (j₀ x₀) :=
      isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hx₀K) hpc
    change j₀ q₀ ∈ connectedComponent (j₀ x₀)
    rw [connectedComponent_eq hp0]
    exact hq₀c

variable {R : Type v} [CommRing R] {r : Rˣ}

/-- **(SEC)** free interior punctures: a retraction of the splitting homomorphism of `S₀` onto
the one of `S₀` minus a finite set `Q` of interior points. -/
theorem Skein.IsSplittingHom.exists_finite_retract (hS₀ : Surface.IsPuncturedBordered o₀)
    (h : Surface.IsEdgeGluing o₀ o a b pr) :
    ∃ Q : Set S₀, Q.Finite ∧ Q ⊆ (𝓡∂ 2).interior S₀ ∧
      (∀ x ∈ a ∪ b, (Q ∩ connectedComponent x).Nonempty) ∧
      ∀ (V₀ : Opens S₀) (V : Opens S) (prV : V₀ → V), (V₀ : Set S₀) = Qᶜ →
        (V : Set S) = (pr '' Q)ᶜ → (∀ x, (prV x : S) = pr x) →
        Surface.IsEdgeGluing (o₀.restrictOpens V₀) (o.restrictOpens V)
          (Subtype.val ⁻¹' a) (Subtype.val ⁻¹' b) prV ∧
        ∀ (θV : StatedSkein (o.restrictOpens V) R r →ₐ[R] StatedSkein (o₀.restrictOpens V₀) R r)
          (θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r),
          IsSplittingHom (Subtype.val ⁻¹' a) (Subtype.val ⁻¹' b) prV θV →
          IsSplittingHom a b pr θ →
          ∃ (s : StatedSkein o R r →ₗ[R] StatedSkein (o.restrictOpens V) R r)
            (s₀ : StatedSkein o₀ R r →ₗ[R] StatedSkein (o₀.restrictOpens V₀) R r)
            (ι : StatedSkein (o.restrictOpens V) R r →ₗ[R] StatedSkein o R r),
            ι ∘ₗ s = LinearMap.id ∧ θV.toLinearMap ∘ₗ s = s₀ ∘ₗ θ.toLinearMap := by
  obtain ⟨q₁, Ψ₀₁, Ψ₁, N₁, hq₁, hq₁c, hs₀1, hs1, hi₀1, hi1, hN1, haN1, hbN1, hfix1, hfix₀1,
    h01, hne₀1, hne1, hcomm1⟩ := h.exists_push_of_edge hS₀ h.1
  obtain ⟨q₂, Ψ₀₂, Ψ₂, N₂, hq₂, hq₂c, hs₀2, hs2, hi₀2, hi2, hN2, haN2, hbN2, hfix2, hfix₀2,
    h02, hne₀2, hne2, hcomm2⟩ := h.exists_push_of_edge hS₀ h.2.1
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the first push of `S₀` starts at the identity
  have hid₀1 : ∀ z, Ψ₀₁ 0 z = z := fun z => by
    have e1 : pr (Ψ₀₁ 0 z) = pr z := by rw [hcomm1, h01]
    rcases h.eq_or_mem_of_eq e1 with h' | ⟨-, hzb⟩ | ⟨-, hza⟩
    · exact h'
    · exact hfix₀1 0 z (haN1 (h.image_eq ▸ mem_image_of_mem pr hzb))
    · exact hfix₀1 0 z (haN1 (mem_image_of_mem pr hza))
  -- so it moves the second puncture inside its connected component
  have hq₂' : Ψ₀₁ 1 q₂ ∈ connectedComponent q₂ := by
    have hcont : Continuous fun t : ℝ => Ψ₀₁ t q₂ :=
      hs₀1.continuous.comp (continuous_id.prodMk continuous_const)
    have hpc : IsPreconnected ((fun t : ℝ => Ψ₀₁ t q₂) '' Icc 0 1) :=
      isPreconnected_Icc.image _ hcont.continuousOn
    exact hpc.subset_connectedComponent ⟨0, ⟨le_rfl, zero_le_one⟩, hid₀1 q₂⟩ ⟨1, h1mem, rfl⟩
  have hslice₀ : ∀ (Φ : ℝ → S₀ → S₀),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S₀ => Φ z.1 z.2) →
      ∀ t, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Φ t) := fun Φ hΦ t =>
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hslice : ∀ (Φ : ℝ → S → S),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S => Φ z.1 z.2) →
      ∀ t, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Φ t) := fun Φ hΦ t =>
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hQfin : ({q₁, Ψ₀₁ 1 q₂} : Set S₀).Finite := (Set.finite_singleton _).insert _
  have hQint : ({q₁, Ψ₀₁ 1 q₂} : Set S₀) ⊆ (𝓡∂ 2).interior S₀ := by
    rintro x (rfl | rfl)
    · exact hq₁
    · exact isInteriorPoint_of_preserves (hslice₀ _ hs₀1 1) (hi₀1 1 h1mem).2 hq₂
  refine ⟨{q₁, Ψ₀₁ 1 q₂}, hQfin, hQint, ?_, fun V₀ V prV hV₀ hV hprV => ?_⟩
  · rintro x (hx | hx)
    · exact ⟨q₁, Or.inl rfl, hq₁c x hx⟩
    · refine ⟨Ψ₀₁ 1 q₂, Or.inr rfl, ?_⟩
      rw [connectedComponent_eq (hq₂c x hx)]
      exact hq₂'
  · refine IsSplittingHom.exists_retract_of_push h hQfin hQint
      (Ψ₀ := fun t => Ψ₀₁ t ∘ Ψ₀₂ t) (Ψ := fun t => Ψ₁ t ∘ Ψ₂ t) (N := N₁ ∩ N₂)
      (hs₀1.comp (contMDiff_fst.prodMk hs₀2)) (hs1.comp (contMDiff_fst.prodMk hs2))
      (fun t ht => ⟨(hi₀1 t ht).1.comp (hi₀2 t ht).1, (hi₀1 t ht).2.comp (hi₀2 t ht).2
        ((hslice₀ _ hs₀1 t).mdifferentiable (by simp))
        ((hslice₀ _ hs₀2 t).mdifferentiable (by simp))⟩)
      (fun t ht => ⟨(hi1 t ht).1.comp (hi2 t ht).1, (hi1 t ht).2.comp (hi2 t ht).2
        ((hslice _ hs1 t).mdifferentiable (by simp))
        ((hslice _ hs2 t).mdifferentiable (by simp))⟩)
      (hN1.inter hN2) (subset_inter haN1 haN2) (subset_inter hbN1 hbN2)
      (fun t x hx => ?_) (fun t z hz => ?_) (fun x => ?_) ?_ ?_ (fun t z => ?_) hV₀ hV hprV
    · rw [Function.comp_apply, hfix2 t x hx.2, hfix1 t x hx.1]
    · rw [Function.comp_apply, hfix₀2 t z hz.2, hfix₀1 t z hz.1]
    · rw [Function.comp_apply, h02, h01]
    · rintro z (h' | h')
      · exact hne₀1 _ h'
      · exact hne₀2 z ((hi₀1 1 h1mem).1 h')
    · rintro x ⟨q, (rfl | rfl), hq⟩
      · exact hne1 _ hq.symm
      · rw [hcomm1] at hq
        exact hne2 x ((hi1 1 h1mem).1 hq).symm
    · rw [Function.comp_apply, Function.comp_apply, hcomm1, hcomm2]

