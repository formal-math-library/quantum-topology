import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.ClassicalLanglands.Representation.Classification
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.Comodule.GradingTwist
import Canon.Lemmas.LanglandsSatake.Semisimple.SemisimpleQuotient
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterRepresentations

/-!
# Lines of highest weight vectors

A highest weight vector of an irreducible representation spans the vectors of its weight, and all
other weights are lower.  So the vectors of weight zero in a product of two irreducible
representations, twisted by their highest weights, are a line.  The invariant vectors and forms of a
subgroup that contains the torus are determined on this line.

## Main results

* `MainEquivalence.comp_ne_zero_of_act_mem`: invariant vectors and forms on one line.
* `MainEquivalence.exists_height_of_isStableLine`: the other weights are lower.
* `MainEquivalence.act_weightFunctional_mem_span`: the vectors of weight zero.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra SatakeTheory
open scoped TensorProduct

namespace MainEquivalence

section Pairing

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Invariant vectors and forms of a representation pair to a number that is not zero if a
functional on the group with value `1` at `1` maps the representation to a line. -/
theorem comp_ne_zero_of_act_mem {W : FDComod.{u, u} k A} {φ : A →ₗ[k] k} (hφ : φ 1 = 1) {w₀ : W}
    (h : ∀ w, FDComod.act φ W w ∈ k ∙ w₀) {a : 𝟙_ (FDComod k A) ⟶ W} (ha : a ≠ 0)
    {b : W ⟶ 𝟙_ (FDComod k A)} (hb : b ≠ 0) : a ≫ b ≠ 0 := by
  have h₁ (c : k) : FDComod.act φ (𝟙_ (FDComod k A)) c = c := by
    refine (FDComod.act_apply _ _ _).trans ?_
    have h₂ : (𝟙_ (FDComod k A)).coact c = c ⊗ₜ 1 := rfl
    rw [h₂, LinearMap.lTensor_tmul, hφ]
    exact one_smul k c
  let f : k →ₗ[k] W := FDComod.Hom.toLinearMap a
  let g : W →ₗ[k] k := FDComod.Hom.toLinearMap b
  have h₂ (c : k) : f c = FDComod.act φ W (f c) :=
    (congrArg f (h₁ c).symm).trans (LinearMap.congr_fun (FDComod.act_comm φ a) c)
  have h₃ (w : W) : g (FDComod.act φ W w) = g w :=
    (LinearMap.congr_fun (FDComod.act_comm φ b) w).trans (h₁ _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h (f 1))
  obtain ⟨w, hw⟩ : ∃ w, g w ≠ 0 := by
    by_contra! h₀
    exact hb (FDComod.hom_ext (LinearMap.ext h₀))
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (h w)
  rw [← h₃, ← hd, map_smul, smul_eq_mul] at hw
  rw [← h₂] at hc
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact ha (FDComod.hom_ext (LinearMap.ext_ring (hc.symm.trans (zero_smul k w₀))))
  intro h₀
  have h₄ : g (f 1) = 0 := LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap h₀) (1 : k)
  rw [← hc, map_smul, smul_eq_mul] at h₄
  exact mul_ne_zero hc₀ (right_ne_zero_of_mul hw) h₄

end Pairing

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- **The line of the highest weight**: there is a function on the weights whose greatest value on
the weights of an irreducible representation belongs to the line that the Borel subgroup keeps. -/
theorem exists_height_of_isStableLine (hH : IsReductive k H) (T : BorelTorus k H Λ) :
    ∃ d : Λ →+ ℤ, ∀ (V : FDComod.{u, u} k H) [Simple V] {v : V} {χ : Λ},
      v ∈ FDComod.weightSpace T.torus V χ → FDComod.IsStableLine T.borel (k ∙ v) →
        ∀ {ν : Λ} {x : V}, x ∈ FDComod.weightSpace T.torus V ν → x ≠ 0 →
          d ν < d χ ∨ ν = χ ∧ x ∈ k ∙ v := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus hH
  obtain ⟨b, F, -, -, hF⟩ := D.exists_triangularFrame_borelLie
  have := Fintype.ofFinite ι
  refine ⟨(R.toLinearMap.flip b.flip.twoRho).toAddMonoidHom, fun V _ v χ hv hB ν x hx hx₀ => ?_⟩
  obtain ⟨μ, y, hy, hy₀, h⟩ := (BorelTorus.isStableLine_iff hF).1 hB
  obtain rfl : χ = μ := by
    by_contra hne
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h.ge (Submodule.mem_span_singleton_self y))
    exact hy₀ (Submodule.disjoint_def.1 ((FDComod.iSupIndep_weightSpace T.torus V).pairwiseDisjoint
      hne) _ (Submodule.smul_mem _ c hv) hy.mem)
  refine or_iff_not_imp_left.2 fun hlt => ?_
  rw [h]
  exact (RootPairing.Base.WeightRep.lowerSpan_component hy.mem (not_lt.1 hlt)
    ((TriangularFrame.simple_iff_isSimple (F := F).1 ‹Simple V›).lowerSpan_eq_top hy hy₀ ▸
      Submodule.mem_top) hx).resolve_left hx₀

/-- The vectors of weight zero in the product of two irreducible representations, twisted by the
weights of highest weight vectors, are the multiples of the product of these vectors. -/
theorem act_weightFunctional_mem_span (hH : IsReductive k H) (T : BorelTorus k H Λ)
    {V U : FDComod.{u, u} k H} [Simple V] [Simple U] {v : V} {u : U} {χ ψ : Λ}
    (hv : v ∈ FDComod.weightSpace T.torus V χ) (hv' : FDComod.IsStableLine T.borel (k ∙ v))
    (hu : u ∈ FDComod.weightSpace T.torus U ψ) (hu' : FDComod.IsStableLine T.borel (k ∙ u))
    {A : Type u} [CommRing A] [HopfAlgebra k A] {θ : H ⊗[k] A →ₐc[k] AddMonoidAlgebra k Λ}
    (hθ : θ.comp (FDComod.includeLeftBialgHom k H A) = T.torus) {a b : A}
    (ha : IsGroupLikeElem k a) (hb : IsGroupLikeElem k b)
    (ha' : θ (1 ⊗ₜ a) = AddMonoidAlgebra.single (-χ) 1)
    (hb' : θ (1 ⊗ₜ b) = AddMonoidAlgebra.single (-ψ) 1)
    (w : (FDComod.externalTensor V (characterComodule a ha) ⊗
      FDComod.externalTensor U (characterComodule b hb) : FDComod k (H ⊗[k] A))) :
    FDComod.act (FDComod.weightFunctional θ 0) _ w ∈
      k ∙ ((v ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (u ⊗ₜ[k] (1 : k)) : (V ⊗[k] k) ⊗[k] (U ⊗[k] k)) := by
  classical
  obtain ⟨d, hd⟩ := exists_height_of_isStableLine hH T
  let W : FDComod k (H ⊗[k] A) := FDComod.externalTensor V (characterComodule a ha) ⊗
    FDComod.externalTensor U (characterComodule b hb)
  let S : Submodule k W := k ∙ ((v ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (u ⊗ₜ[k] (1 : k)))
  let e : V ⊗[k] U ≃ₗ[k] W :=
    TensorProduct.congr (TensorProduct.rid k V).symm (TensorProduct.rid k U).symm
  -- the weights of the factors
  have h₁ {V : FDComod.{u, u} k H} {x : V} {ν χ : Λ} (hx : x ∈ FDComod.weightSpace T.torus V ν)
      {c : A} (hc : IsGroupLikeElem k c) (hc' : θ (1 ⊗ₜ c) = AddMonoidAlgebra.single (-χ) 1) :
      x ⊗ₜ[k] (1 : k) ∈ FDComod.weightSpace θ
        (FDComod.externalTensor V (characterComodule c hc)) (ν + -χ) := by
    refine FDComod.tmul_mem_weightSpace_tensorObj θ ?_ ?_
    · rw [LanglandsSatake.weightSpace_corestrictObj_comp, hθ]
      exact hx
    · rw [FDComod.mem_weightSpace, ← hc']
      rfl
  have h₂ : S.mkQ ∘ₗ FDComod.act (FDComod.weightFunctional θ 0) W ∘ₗ e.toLinearMap = 0 := by
    refine FDComod.ext_weightSpace T.torus fun ν ν' x hx y hy => ?_
    refine (Submodule.Quotient.mk_eq_zero S).2 ((FDComod.act_weightFunctional_eq θ W
      (FDComod.tmul_mem_weightSpace_tensorObj θ (h₁ hx ha ha') (h₁ hy hb hb')) 0).symm ▸ ?_)
    split_ifs with h
    · obtain rfl | hx₀ := eq_or_ne x 0
      · simp
      obtain rfl | hy₀ := eq_or_ne y 0
      · simp
      have h₃ := congrArg d h
      simp only [map_add, map_neg, map_zero] at h₃
      have h₄ := hd V hv hv' hx hx₀
      have h₅ := hd U hu hu' hy hy₀
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h₄.resolve_left (by
        rcases h₅ with h₅ | ⟨rfl, -⟩ <;> omega)).2
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 (h₅.resolve_left (by
        rcases h₄ with h₄ | ⟨rfl, -⟩ <;> omega)).2
      refine Submodule.mem_span_singleton.2 ⟨c * c', ?_⟩
      change (c * c') • ((v ⊗ₜ 1) ⊗ₜ (u ⊗ₜ 1) : (V ⊗[k] k) ⊗[k] (U ⊗[k] k)) =
        ((c • v) ⊗ₜ 1) ⊗ₜ ((c' • u) ⊗ₜ 1)
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
    · exact zero_mem S
  obtain ⟨z, rfl⟩ := e.surjective w
  exact (Submodule.Quotient.mk_eq_zero S).1 (LinearMap.congr_fun h₂ z)

end MainEquivalence

end
