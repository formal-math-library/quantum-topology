import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Inward.Push
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeRepresentatives
import Canon.Other.Proofs.Lemmas.Manifold.Link.MeridianClasses
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Tubes in the interior of a bordism along a loop

In a bordism of surfaces a loop in an open set is homologous there to the core of an oriented tube
that lies in the interior and in that set, in the component of the loop.

## Main results

* `Canon.Bordism.exists_isOrientedTube_loopHomologyClass`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

/-- The class in homology does not see the change of base point. -/
theorem AbelianizedFundamentalGroup.hurewiczHom_conj_apply {X : Type} [TopologicalSpace X]
    {x y : X} (q : Path x y) (a : AbelianizedFundamentalGroup X x) :
    hurewiczHom y (conj q a) = hurewiczHom x a := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul a)
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, FundamentalGroup.fromPath (.mk p) = g :=
    Quotient.inductionOn g fun p => ⟨p, rfl⟩
  rw [conj_homologyClass, ← Canon.hurewiczHom_conj q.symm p, Path.symm_symm]
  refine congrArg (fun c => hurewiczHom y (abelianizedClass c)) ?_
  show FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk q).symm.trans
    ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q))) = _
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

namespace Bordism

variable {X Y : ClosedOrientedManifold 2} (W : Bordism X Y)

/-- A loop in an open set is homologous there to the core of an oriented tube inside the set and
the interior, which starts in the component of the loop. -/
theorem exists_isOrientedTube_loopHomologyClass {A : Set W.carrier} (hA : IsOpen A)
    (γ : C(Circle, ↥A)) :
    ∃ τ : Circle × ℂ → W.carrier, IsOrientedTube W.orientation (coreCircle τ) τ ∧
      range τ ⊆ (collarModel 2).interior W.carrier ∩ A ∧
      τ (1, 0) ∈ connectedComponent (γ 1 : W.carrier) ∧
      ∃ δ : C(Circle, ↥A), (∀ w, (δ w : W.carrier) = τ (w, 0)) ∧
        loopHomologyClass δ = loopHomologyClass γ := by
  classical
  have hγc : Continuous fun w => (γ w : W.carrier) := continuous_subtype_val.comp γ.continuous
  obtain ⟨g, hg, hgi⟩ := exists_inward_family (I := collarModel 2) (isCompact_range hγc)
  -- a small push stays in the set
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w : Circle, g s (γ w) ∈ A := by
    refine (isCompact_univ.eventually_forall_of_forall_eventually (fun w _ => ?_)).mono
      fun s hs w => hs w (mem_univ w)
    refine ((hg.contMDiff.continuous.comp (continuous_fst.prodMk
      (hγc.comp continuous_snd))).tendsto ((0 : ℝ), w)).eventually (hA.mem_nhds ?_)
    show g 0 (γ w) ∈ A
    rw [hg.map_zero]
    exact (γ w).2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  set s₀ := ε / 2
  have hmem : ∀ (u : unitInterval) (w : Circle), g ((u : ℝ) * s₀) (γ w) ∈ A := fun u w =>
    hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg u.2.1 (half_pos hε).le)]
      exact (mul_le_of_le_one_left (half_pos hε).le u.2.2).trans_lt (half_lt_self hε)) w
  let G : C(unitInterval × Circle, ↥A) := ⟨fun p => ⟨g ((p.1 : ℝ) * s₀) (γ p.2), hmem p.1 p.2⟩,
    (hg.contMDiff.continuous.comp (((continuous_subtype_val.comp continuous_fst).mul
      continuous_const).prodMk (hγc.comp continuous_snd))).subtype_mk _⟩
  let γ₁ : C(Circle, ↥A) := G.comp ⟨fun w => (1, w), by fun_prop⟩
  have hγ₁ : loopHomologyClass γ₁ = loopHomologyClass γ := by
    refine (loopHomologyClass_eq_of_homotopic ⟨{
      toContinuousMap := G
      map_zero_left := fun w => Subtype.ext ?_
      map_one_left := fun w => rfl }⟩).symm
    show g ((0 : ℝ) * s₀) (γ w) = _
    rw [zero_mul, hg.map_zero]
  have hint : ∀ w, (γ₁ w : W.carrier) ∈ (collarModel 2).interior W.carrier := fun w =>
    hgi _ (mul_ne_zero one_ne_zero (half_pos hε).ne') _ (mem_range_self w)
  have hcomp : (γ₁ 1 : W.carrier) ∈ connectedComponent (γ 1 : W.carrier) := by
    have hc : Continuous fun u : unitInterval => (G (u, 1) : W.carrier) :=
      continuous_subtype_val.comp (G.continuous.comp (by fun_prop))
    refine (isPreconnected_range hc).subset_connectedComponent ⟨0, ?_⟩ ⟨1, rfl⟩
    show g ((0 : ℝ) * s₀) (γ 1) = _
    rw [zero_mul, hg.map_zero]
  -- the interior as a manifold without boundary
  obtain ⟨X₀, _, _, _, _, o₀, ι, hι, he, hr, -⟩ :=
    exists_interiorModel_of_equiv (I := collarModel 2) (F := W.carrier)
      (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
        (F := EuclideanSpace ℝ (Fin 3)) (by simp)) W.orientation
  let U : Opens X₀ := ⟨ι ⁻¹' A, hA.preimage he.continuous⟩
  choose f hf using fun w => hr.ge (hint w)
  have hfc : Continuous f := he.isInducing.continuous_iff.2
    ((continuous_subtype_val.comp γ₁.continuous).congr fun w => (hf w).symm)
  let γ₂ : C(Circle, U) := ⟨fun w => ⟨f w, show ι (f w) ∈ A by rw [hf]; exact (γ₁ w).2⟩,
    hfc.subtype_mk _⟩
  let oU : ManifoldOrientation (𝓡 3) U := o₀.comap Subtype.val
    contMDiff_subtype_val fun x =>
      bijective_differential (n := ∞) (U.isLocalDiffeomorph_val x) (by simp)
  obtain ⟨C, T, hT, q, hq⟩ := exists_isOrientedTube_class oU (γ₂ 1)
    (abelianizedClass (curveClass γ₂))
  let c : C(Circle, U) := ⟨fun z => T (z, 0), hT.isOpenEmbedding.continuous.comp (by fun_prop)⟩
  have hc : loopHomologyClass c = loopHomologyClass γ₂ := by
    refine Eq.trans ?_ (congrArg (hurewiczHom (γ₂ 1)) hq)
    exact (AbelianizedFundamentalGroup.hurewiczHom_conj_apply q _).symm
  let j : C(U, ↥A) := ⟨fun p => ⟨ι p, p.2⟩,
    (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hemb : IsOpenEmbedding fun p : U => ι p := he.comp U.2.isOpenEmbedding_subtypeVal
  set τ : Circle × ℂ → W.carrier := fun p => ι (T p)
  have hτe : IsOpenEmbedding τ := hemb.comp hT.isOpenEmbedding
  have hτl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (collarModel 2) ∞ τ := fun p =>
    ((hT.isLocalDiffeomorph p).comp (𝓡 3) X₀ (U.isLocalDiffeomorph_val (T p))).comp
      (collarModel 2) W.carrier (hι (T p))
  have hτrange : range τ ⊆ (collarModel 2).interior W.carrier ∩ A := by
    rintro _ ⟨p, rfl⟩
    exact ⟨hr.le (mem_range_self _), (T p).2⟩
  have hτ1 : τ (1, 0) ∈ connectedComponent (γ 1 : W.carrier) := by
    rw [connectedComponent_eq hcomp]
    refine (isPreconnected_range (hemb.continuous.comp q.continuous)).subset_connectedComponent
      ⟨1, ?_⟩ ⟨0, ?_⟩
    · show ι (q 1) = _
      rw [q.target]
      exact hf 1
    · show ι (q 0) = _
      rw [q.source]
  have hclass : loopHomologyClass (j.comp c) = loopHomologyClass γ := by
    rw [← hγ₁, show γ₁ = j.comp γ₂ from ContinuousMap.ext fun w => Subtype.ext (hf w).symm,
      ← singularHomologyMap_loopHomologyClass j, ← singularHomologyMap_loopHomologyClass j, hc]
  rcases isOrientedTube_or_discConj (o := W.orientation) (K := coreCircle τ) hτe hτl rfl with
      h | h
  · exact ⟨τ, h, hτrange, hτ1, j.comp c, fun _ => rfl, hclass⟩
  · have h0 : ∀ z : Circle, (τ ∘ discConj) (z, 0) = τ (z, 0) := fun z =>
      congrArg τ (Prod.ext rfl (map_zero Complex.conjCLE))
    refine ⟨τ ∘ discConj, ?_, (range_comp_subset_range _ _).trans hτrange,
      (h0 1).symm ▸ hτ1, j.comp c, fun w => (h0 w).symm, hclass⟩
    rwa [show coreCircle (τ ∘ discConj) = coreCircle τ from congrArg range (funext h0)]

end Bordism

end Canon

end
