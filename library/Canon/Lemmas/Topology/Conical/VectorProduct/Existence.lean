/-
The products of singular manifolds with vector spaces.
-/
import Canon.Lemmas.FurtherTheory.ConicalFamilies.LineProduct
import Canon.Lemmas.Topology.Conical.ParacompactOpens
import Canon.Lemmas.Topology.Conical.VectorProduct

/-!
# Products with vector spaces

Every singular manifold has a product with every vector space of finite dimension, the repeated
product with the line.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.paracompactSpace_real_prod`: the product with the line is
  paracompact.
* `Topology.IsVectorProduct.trans`: products of products are products.
* `Topology.exists_isVectorProduct`: products exist.
-/

open Set TopologicalSpace FurtherTheory

noncomputable section

namespace Topology

variable {X P R : ConicallySmoothStratifiedSpace} {E E' E₁ : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁]

/-- The product of a singular manifold with the line is paracompact. -/
theorem ConicallySmoothStratifiedSpace.paracompactSpace_real_prod
    (X : ConicallySmoothStratifiedSpace) : ParacompactSpace (ℝ × X.carrier) := by
  have := X.weaklyLocallyCompactSpace
  obtain ⟨S, hS, hSeq⟩ := exists_isClopen_pieces X.carrier
  let W : range S → Set (ℝ × X.carrier) := fun T => Prod.snd ⁻¹' T.1
  have hW : ∀ T, IsClopen (W T) := by
    rintro ⟨_, y, rfl⟩
    exact (hS y).1.preimage continuous_snd
  have hmem : ∀ x : ℝ × X.carrier, x ∈ W ⟨S x.2, x.2, rfl⟩ := fun x => (hS x.2).2.1
  refine FactorizationHomology.paracompactSpace_of_locallyFinite_cover W W (fun T => (hW T).2)
    (fun x => ⟨_, (hW ⟨S x.2, x.2, rfl⟩).2.mem_nhds (hmem x), ?_⟩) (fun T => (hW T).2)
    (fun T => (hW T).1.closure_eq.le)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, hmem x⟩) fun T => ?_
  · refine (finite_singleton (⟨S x.2, x.2, rfl⟩ : range S)).subset ?_
    rintro ⟨_, y, rfl⟩ ⟨z, hz, hz'⟩
    exact Subtype.ext ((hSeq y z.2 hz).symm.trans (hSeq x.2 z.2 hz'))
  · have : SecondCountableTopology T.1 := by
      obtain ⟨_, y, rfl⟩ := T
      exact X.secondCountableTopology_of_isSigmaCompact (hS y).2.2
    let j : W T → ℝ × T.1 := fun x => (x.1.1, ⟨x.1.2, x.2⟩)
    have hj : Topology.IsEmbedding j := .of_comp (by fun_prop) (g := fun y => (y.1, y.2.1))
      (by fun_prop) IsEmbedding.subtypeVal
    have := hj.secondCountableTopology
    have := metrizableSpace_of_t3_secondCountable (W T)
    let := metrizableSpaceMetric (W T)
    infer_instance

/-- Products of products are products. -/
theorem IsVectorProduct.trans {e : P.carrier ≃ₜ E × X.carrier} {e' : R.carrier ≃ₜ E' × P.carrier}
    (hP : IsVectorProduct E X P e) (hR : IsVectorProduct E' P R e') (L : E₁ ≃L[ℝ] E' × E) :
    IsVectorProduct E₁ X R ((e'.trans (IsVectorProduct.coordinates E' e)).trans
      (L.symm.toHomeomorph.prodCongr (Homeomorph.refl _))) := by
  refine ⟨fun w w' => (hR.strat_le_iff w w').trans (hP.strat_le_iff _ _), fun φ hφ => ?_⟩
  obtain ⟨n, ι, hΦ⟩ := hP.exists_chart φ hφ
  obtain ⟨m, κ, hΨ⟩ := hR.exists_chart _ hΦ
  let ν : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E₁ × EuclideanSpace ℝ (Fin φ.dim) :=
    κ.trans (((ContinuousLinearEquiv.refl ℝ E').prodCongr ι).trans
      ((ContinuousLinearEquiv.prodAssoc ℝ E' E _).symm.trans (L.symm.prodCongr (.refl ℝ _))))
  have h : (fun z : EuclideanSpace ℝ (Fin m) × OpenCone φ.link.carrier =>
      ((e'.trans (IsVectorProduct.coordinates E' e)).trans
        (L.symm.toHomeomorph.prodCongr (Homeomorph.refl _))).symm (φ.prodMap E₁ (ν z.1, z.2))) =
      fun z => e'.symm ((κ z.1).1, e.symm (φ.prodMap E (ι (κ z.1).2, z.2))) := funext fun z => by
    show e'.symm ((L (L.symm ((κ z.1).1, (ι (κ z.1).2).1))).1,
      e.symm ((L (L.symm ((κ z.1).1, (ι (κ z.1).2).1))).2, φ.map ((ι (κ z.1).2).2, z.2))) = _
    rw [L.apply_symm_apply]
    rfl
  exact ⟨m, ν, h ▸ hΨ⟩

/-- The product with the line is a product. -/
theorem isVectorProduct_lineProduct (X : ConicallySmoothStratifiedSpace)
    [ParacompactSpace (ℝ × X.carrier)] :
    IsVectorProduct ℝ X (lineProduct X) (Homeomorph.refl _) :=
  ⟨fun _ _ => Iff.rfl, fun _ hφ => ⟨_, splitHead _, mem_charts_lineProduct hφ⟩⟩

/-- **Products with vector spaces exist**: every singular manifold has a product with every normed
space of finite dimension. -/
theorem exists_isVectorProduct (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ConicallySmoothStratifiedSpace) :
    ∃ (P : ConicallySmoothStratifiedSpace) (e : P.carrier ≃ₜ E × X.carrier),
      IsVectorProduct E X P e := by
  induction h : Module.finrank ℝ E generalizing E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.1 h
    have : Unique E := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
    refine ⟨X, (Homeomorph.uniqueProd E X.carrier).symm, fun _ _ => Iff.rfl, fun φ hφ => ?_⟩
    let ι : EuclideanSpace ℝ (Fin φ.dim) ≃L[ℝ] E × EuclideanSpace ℝ (Fin φ.dim) :=
      (LinearEquiv.uniqueProd (R := ℝ) (M₂ := E)).symm.toContinuousLinearEquiv
    exact ⟨φ.dim, ι, hφ⟩
  | succ n ih =>
    obtain ⟨P, e, hP⟩ := ih (Fin n → ℝ) (by simp)
    have := P.paracompactSpace_real_prod
    exact ⟨_, _, hP.trans (isVectorProduct_lineProduct P)
      (ContinuousLinearEquiv.ofFinrankEq (by simp [h, add_comm]))⟩

end Topology
