import Canon.Lemmas.ClassicalLanglands.Representation.Classification
import Canon.Lemmas.Comodule.Tannaka.FunctorReconstruction
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellFunctions

/-!
# Semi-invariant functions on a reductive group

Let `P` be the attractor of a dominant one-parameter group and `χ` a character of it.  The functions
`f` on the group with `f (h p) = χ p * f h` are the matrix coefficients `ξ (h v₀)` of a vector `v₀`
that `P` multiplies by `χ` in an irreducible representation.

## Main results

* `MainEquivalence.exists_hom_apply_eq_of_semiInvariant`: vectors of other representations that `P`
  multiplies by `χ` are images of `v₀`.
* `MainEquivalence.exists_simple_of_semiInvariant`: such a vector exists if such a function does.
* `MainEquivalence.existsUnique_dual_eq`: the functions are the functionals.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

section Character

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A closed subgroup that multiplies a vector by a character keeps its line. -/
theorem act_mem_span_singleton {J : Ideal H} {V : FDComod k H} {v : V} {g : H ⧸ J}
    (hg : (Ideal.Quotient.mkₐ k J).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ[k] g)
    {ψ : H →ₗ[k] k} (hψ : ∀ a ∈ J, ψ a = 0) : FDComod.act ψ V v ∈ k ∙ v := by
  let ψ' : H ⧸ J →ₗ[k] k := (J.restrictScalars k).liftQ ψ hψ
  have h : ψ = ψ' ∘ₗ (Ideal.Quotient.mkₐ k J).toLinearMap := rfl
  rw [FDComod.act_apply, h, LinearMap.lTensor_comp_apply, hg]
  exact Submodule.mem_span_singleton.2 ⟨ψ' g, by simp⟩

/-- The restriction of characters of the attractor to the torus: the weights of the vectors that the
attractor multiplies by them. -/
theorem exists_weightHom {X : Type u} [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (l : X →+ ℤ) : ∃ ω : GroupLike k (ParabolicFunctions φ l) →* Multiplicative X,
      (∀ (a : H) (χ : GroupLike k (ParabolicFunctions φ l)),
        Ideal.Quotient.mk (attractorIdeal (innerAction φ) l) a = χ →
          φ a = AddMonoidAlgebra.single (ω χ).toAdd 1) ∧
      ∀ (χ : GroupLike k (ParabolicFunctions φ l)) (V : FDComod k H) (v : V),
        (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap.lTensor V
          (V.coact v) = v ⊗ₜ[k] (χ : ParabolicFunctions φ l) →
            v ∈ FDComod.weightSpace φ V (ω χ).toAdd := by
  let ψ := quotientHom φ fun a ha => apply_eq_zero_of_mem_fixedIdeal φ l
    (attractorIdeal_le_fixedIdeal (innerAction φ) l ha)
  have hex (χ : GroupLike k (ParabolicFunctions φ l)) :
      ∃ ω : Multiplicative X, AddMonoidAlgebra.single ω.toAdd 1 = ψ χ :=
    AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1 (χ.isGroupLikeElem_val.map ψ)
  choose ω hω using hex
  refine ⟨MonoidHom.mk' ω fun χ η => Multiplicative.toAdd.injective
    (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k)) ?_),
    fun a χ h => (congrArg ψ h).trans (hω χ).symm, fun χ V v hv => FDComod.mem_weightSpace.2 ?_⟩
  · change AddMonoidAlgebra.single (ω (χ * η)).toAdd (1 : k) =
      AddMonoidAlgebra.single ((ω χ).toAdd + (ω η).toAdd) 1
    rw [hω, GroupLike.val_mul, map_mul, ← hω, ← hω, AddMonoidAlgebra.single_mul_single, one_mul]
  · have h : φ.toCoalgHom.toLinearMap = ψ.toCoalgHom.toLinearMap ∘ₗ
      (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap := rfl
    rw [h, LinearMap.lTensor_comp_apply, hv, LinearMap.lTensor_tmul]
    exact congrArg _ (hω χ).symm

end Character

section Injective

variable {k M N A B : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

/-- A pure tensor that comes from an injective map. -/
theorem lTensor_eq_tmul_of_injective {f : M →ₗ[k] N} (hf : Function.Injective f) {q : A →ₗ[k] B}
    {t : M ⊗[k] A} {m : M} {b : B} (h : q.lTensor N (f.rTensor A t) = f m ⊗ₜ[k] b) :
    q.lTensor M t = m ⊗ₜ[k] b := by
  refine Module.Flat.rTensor_preserves_injective_linearMap (M := B) f hf ?_
  rw [LinearMap.rTensor_tmul, ← h, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

end Injective

/-- A function lies in a representation, with the same coaction of subgroups. -/
theorem exists_coeffMap_eq_of_lTensor_comul {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {A : Type*} [AddCommGroup A] [Module k A] {q : H →ₗ[k] A} {f : H} {g : A}
    (hf : q.lTensor H (Coalgebra.comul f) = f ⊗ₜ[k] g) :
    ∃ (U : FDComod k H) (w : U) (ξ : U →ₗ[k] k),
      q.lTensor U (U.coact w) = w ⊗ₜ[k] g ∧ FDComod.coeffMap U ξ w = f := by
  have hW (φ : H →ₗ[k] k) (w) (hw : w ∈ FDComod.orbitSpan (k := k) f) :
    FDComod.regAct φ w ∈ FDComod.orbitSpan (k := k) f := FDComod.regAct_mem_orbitSpan f φ hw
  obtain ⟨x, hx⟩ := FDComod.exists_regularSubIncl_eq _ hW (FDComod.self_mem_orbitSpan f)
  refine ⟨FDComod.regularSub _ hW, x, Coalgebra.counit ∘ₗ FDComod.regularSubIncl _ hW,
    lTensor_eq_tmul_of_injective (FDComod.regularSubIncl_injective _ hW) ?_, ?_⟩
  · rw [FDComod.rTensor_regularSubIncl_coact, hx, hf]
  · rw [FDComod.coeffMap_counit_comp, hx]

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {l : X →+ ℤ} (hH : IsReductive k H) (B : BorelTorus k H X)
  (hl : B.IsDominant l) {χ : GroupLike k (ParabolicFunctions B.torus l)}

include hH hl

/-- The Borel subgroup keeps the lines on which the attractor acts by a character. -/
theorem isStableLine_of_coact_eq {V : FDComod k H} {v : V} (hv : v ≠ 0)
    (hχ : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor V
      (V.coact v) = v ⊗ₜ[k] (χ : ParabolicFunctions B.torus l)) :
    FDComod.IsStableLine B.borel (k ∙ v) := by
  refine ⟨finrank_span_singleton hv, fun w hw => FDComod.coact_mem_range_mkQ_iff.2 fun ψ hψ => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [map_smul]
  exact Submodule.smul_mem _ c (act_mem_span_singleton hχ fun a ha =>
    hψ a ((attractorIdeal_le_borel_iff hH B l).2 hl ha))

/-- A vector that the attractor multiplies by a character lies in an irreducible
subrepresentation. -/
theorem exists_simple_hom_of_semiInvariant {U : FDComod k H} {w : U} (hw₀ : w ≠ 0)
    (hw : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor U
      (U.coact w) = w ⊗ₜ[k] (χ : ParabolicFunctions B.torus l)) :
    ∃ (V : FDComod k H) (_ : Simple V) (v : V) (i : V ⟶ U),
      (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor V
        (V.coact v) = v ⊗ₜ[k] (χ : ParabolicFunctions B.torus l) ∧
      FDComod.Hom.toLinearMap i v = w := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨b, T, -, -, hT⟩ := D.exists_triangularFrame_borelLie
  obtain ⟨μ, v, hv, hv0, hwv⟩ := (BorelTorus.isStableLine_iff hT).1
    (isStableLine_of_coact_eq hH B hl hw₀ hw)
  obtain ⟨N, _, F, y, -, hy⟩ := exists_hom_apply_eq hv hv0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hwv.le (Submodule.mem_span_singleton_self w))
  have hFw : FDComod.Hom.toLinearMap F (c • y) = w := by rw [map_smul, hy, hc]
  have : Mono F := mono_of_nonzero_from_simple (by
    rintro rfl
    exact hv0 (hy.symm.trans rfl))
  refine ⟨N, inferInstance, c • y, F, lTensor_eq_tmul_of_injective (FDComod.injective_of_mono F) ?_,
    hFw⟩
  rw [← FDComod.Hom.comm_apply, hFw, hw]

variable {B} in
/-- **Vectors that the attractor multiplies by the character of a highest weight vector** are images
of this vector. -/
theorem exists_hom_apply_eq_of_semiInvariant {V U : FDComod k H} [Simple V] {v : V} (hv₀ : v ≠ 0)
    (hv : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor V
      (V.coact v) = v ⊗ₜ[k] (χ : ParabolicFunctions B.torus l)) {w : U}
    (hw : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor U
      (U.coact w) = w ⊗ₜ[k] (χ : ParabolicFunctions B.torus l)) :
    ∃ i : V ⟶ U, FDComod.Hom.toLinearMap i v = w := by
  obtain rfl | hw₀ := eq_or_ne w 0
  · exact ⟨0, rfl⟩
  obtain ⟨N, _, y, F, hyχ, rfl⟩ := exists_simple_hom_of_semiInvariant hH B hl hw₀ hw
  have hy : y ≠ 0 := fun h => hw₀ (h ▸ map_zero _)
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨b, T, -, -, hT⟩ := D.exists_triangularFrame_borelLie
  obtain ⟨ω, -, hω⟩ := exists_weightHom B.torus l
  obtain ⟨e⟩ := (BorelTorus.nonempty_iso_iff (V := V) (W := N) D
    ⟨_, isStableLine_of_coact_eq hH B hl hv₀ hv,
      (Submodule.span_singleton_le_iff_mem _ _).2 (hω χ V v hv)⟩
    ⟨_, isStableLine_of_coact_eq hH B hl hy hyχ,
      (Submodule.span_singleton_le_iff_mem _ _).2 (hω χ N y hyχ)⟩).2 rfl
  let g := FDComod.Hom.toLinearMap e.hom
  have hg : g v ≠ 0 := fun h => hv₀ (FDComod.injective_of_mono e.hom (h.trans (map_zero g).symm))
  have hgχ : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor N
      (N.coact (g v)) = g v ⊗ₜ[k] (χ : ParabolicFunctions B.torus l) := by
    rw [FDComod.Hom.comm_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hv, LinearMap.rTensor_tmul]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 <|
    ((BorelTorus.existsUnique_isStableLine hT N).unique (isStableLine_of_coact_eq hH B hl hy hyχ)
      (isStableLine_of_coact_eq hH B hl hg hgχ)).le (Submodule.mem_span_singleton_self y)
  exact ⟨c • (e.hom ≫ F), (map_smul (FDComod.Hom.toLinearMap F) c (g v)).symm.trans
    (congrArg (FDComod.Hom.toLinearMap F) hc)⟩

/-- A function that the attractor multiplies by a character is a matrix coefficient of an
irreducible representation. -/
theorem exists_simple_of_semiInvariant {f : H} (hf₀ : f ≠ 0)
    (hf : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor H
      (Coalgebra.comul f) = f ⊗ₜ[k] (χ : ParabolicFunctions B.torus l)) :
    ∃ (V : FDComod k H) (_ : Simple V) (v₀ : V) (ξ : V →ₗ[k] k), v₀ ≠ 0 ∧
      (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor V
        (V.coact v₀) = v₀ ⊗ₜ[k] (χ : ParabolicFunctions B.torus l) ∧
      FDComod.coeffMap V ξ v₀ = f := by
  obtain ⟨U, w, ξ, hw, rfl⟩ := exists_coeffMap_eq_of_lTensor_comul hf
  have hw₀ : w ≠ 0 := fun h => hf₀ (h ▸ map_zero _)
  obtain ⟨V, _, v, i, hv, rfl⟩ := exists_simple_hom_of_semiInvariant hH B hl hw₀ hw
  exact ⟨V, inferInstance, v, ξ ∘ₗ FDComod.Hom.toLinearMap i, fun h => hw₀ (h ▸ map_zero _), hv,
    (FDComod.coeffMap_hom _ _ _).symm⟩

/-- **Functions that the attractor multiplies by the character of a highest weight vector are matrix
coefficients of this vector.** -/
theorem existsUnique_dual_eq {V : FDComod k H} [Simple V] {v₀ : V} (hv₀ : v₀ ≠ 0)
    (hχ : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor V
      (V.coact v₀) = v₀ ⊗ₜ[k] (χ : ParabolicFunctions B.torus l)) {f : H}
    (hf : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor H
      (Coalgebra.comul f) = f ⊗ₜ[k] (χ : ParabolicFunctions B.torus l)) :
    ∃! ξ : Module.Dual k V, TensorProduct.lid k H (ξ.rTensor H (V.coact v₀)) = f := by
  refine existsUnique_of_exists_of_unique ?_ fun ξ η hξ hη => sub_eq_zero.1 (by_contra fun h => ?_)
  · obtain ⟨U, w, ξ, hw, rfl⟩ := exists_coeffMap_eq_of_lTensor_comul hf
    obtain ⟨i, rfl⟩ := exists_hom_apply_eq_of_semiInvariant hH hl hv₀ hχ hw
    exact ⟨ξ ∘ₗ FDComod.Hom.toLinearMap i, (FDComod.coeffMap_hom _ _ _).symm⟩
  · obtain ⟨w, hw⟩ : ∃ w, (ξ - η) w ≠ 0 := by
      by_contra! h0
      exact h (LinearMap.ext h0)
    obtain ⟨p, hp⟩ := exists_point_apply_act_ne_zero (V := V) (c := ξ - η) (v₀ := ((ξ - η) w)⁻¹ • w)
      (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]) hv₀
    refine hp ?_
    rw [FDComod.apply_act, FDComod.coeffMap_apply, LinearMap.rTensor_sub, LinearMap.sub_apply,
      map_sub, hξ, hη, sub_self, map_zero]

end MainEquivalence
