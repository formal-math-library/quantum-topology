import Canon.Lemmas.Skein.TorusInfinite.GenericRank
import Canon.Lemmas.Skein.TorusInfinite.Hyperbolic
import Canon.Lemmas.Skein.TorusInfinite.Proofs.Circles
import Canon.Lemmas.Skein.TorusInfinite.Torus
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Forward.NaturalMap
import Canon.Lemmas.TensorCat.VecG.FusionRules

/-!
# Skein modules of a torus of infinite rank

For the quantum group of a torus with the form zero, the circle over a point of the sphere with
the colour of a weight `m` is an element `x m` of the skein module of the product of the sphere and
the circle. The reduction of the weights modulo `n` is a braided functor to the modular category of
spaces graded by `ZMod n × ZMod n`, so a linear form that reads the invariants of graphs in this
category gives a form on the skein module that is `1` at `x m` if `n` divides `m`, and `0`
otherwise. The matrix of these values at `m, n ≤ N` is triangular.

## Main results

* `QuantumGroup.TorusInfinite.not_finiteDimensional_of_forms`.
-/

open CategoryTheory StandardForms.SkeinBaseChange RibbonSkein RibbonGraphB TensorProduct TensorCat
open TensorCat.VecG FurtherTheory.GraphTheory.MarkedSphere
open scoped LaurentPolynomial Manifold ContDiff

noncomputable section

namespace QuantumGroup.TorusInfinite

variable {I : Type*} [Fintype I] [IsEmpty I] {G : ReductiveDatum I ℤ} {q : ℤ[T;T⁻¹]ˣ}
  {D : RibbonDatum G ℤ[T;T⁻¹] q} (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
  {M : BordismB.ClosedOrientedManifold 3}
  (ψ : CGP.Keychain.Space ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ M.carrier)
  (hψ : CGP.Keychain.orientation.Preserves M.orientation ψ)

/-- The circle over a point of the sphere with the colour of a weight, next to two circles of
weight zero. -/
def circle (m : ℤ) : InManifold (D.laurentRibbon hD).Obj M.orientation :=
  (drawing (C := (D.laurentRibbon hD).Obj) ![FreeLusztigRep.line G q m, FreeLusztigRep.line G q 0,
    FreeLusztigRep.line G q 0]).graph.mapDiffeomorph ψ hψ

/-- A linear form that reads the invariants of graphs in the modular category of the hyperbolic
bicharacter detects the multiples of `n`. -/
theorem exists_form (hB : D.form = 0) (hφ : D.parity = 0) {K : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Algebra ℤ[T;T⁻¹] K] {n : ℕ} [NeZero n] {ξ : K} (hξ : IsPrimitiveRoot ξ n)
    (f : skeinModule K (twist (FreeLusztigRep.classCocycle (FreeLusztigRep.hyperbolic hξ)))
      M.orientation →ₗ[K] K)
    (hf : ∀ T z, ReshetikhinTuraev.IsGraphInvariant K
      (twist (FreeLusztigRep.classCocycle (FreeLusztigRep.hyperbolic hξ))) (n : K) T 0 z →
        f (skeinModule.mk K _ T) = z) :
    ∃ g : skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist M.orientation
        →ₛₗ[algebraMap ℤ[T;T⁻¹] K] K,
      ∀ m : ℤ, g (skeinModule.mk ℤ[T;T⁻¹] _ (circle hD ψ hψ m)) =
        if (n : ℤ) ∣ m then 1 else 0 := by
  let F := RibbonDatum.laurentClassFunctor hD (FreeLusztigRep.residueHom n)
    (FreeLusztigRep.hyperbolic hξ)
  let _ : F.Braided := RibbonDatum.laurentClassFunctorBraided hD _ hB
    (FreeLusztigRep.hyperbolic_residueHom hξ)
  obtain ⟨φ, hφ⟩ := exists_recolourMap (o := M.orientation) F
    (isRibbon_twist (FreeLusztigRep.classCocycle (FreeLusztigRep.hyperbolic hξ)))
    (RibbonDatum.laurentClassFunctor_map_twist hD _ hB hφ
      (FreeLusztigRep.hyperbolic_residueHom hξ))
    (RibbonDatum.laurentClassFunctor_map_smul hD _ _)
  refine ⟨f.comp φ, fun m => ?_⟩
  have h1 := isRecolouring_drawing F (![FreeLusztigRep.line G q m, FreeLusztigRep.line G q 0,
    FreeLusztigRep.line G q 0] : Fin 3 → (D.laurentRibbon hD).Obj) ψ hψ
  refine (congrArg f (hφ _ _ h1)).trans ((hf _ _
    (DefectTQFT.RT.isGraphInvariant_mapDiffeomorph (isGraphInvariant_drawing
      (FreeLusztigRep.isModular_hyperbolic hξ)
      (fun X _ => IsLocallyFinite.bijective_algebraMap_end K X)
      (FreeLusztigRep.premodularDim_hyperbolic hξ) (NeZero.ne _) _) ψ hψ)).trans ?_)
  have h2 (x : ℤ) : F.obj (FreeLusztigRep.line G q x) =
      single K _ (FreeLusztigRep.weightClass (FreeLusztigRep.residueHom n) x) :=
    FreeLusztigRep.classFunctor_obj_line _ _ x
  change ((fusionCoeff K (F.obj (FreeLusztigRep.line G q m)) (F.obj (FreeLusztigRep.line G q 0))
    (F.obj (FreeLusztigRep.line G q 0)) : ℕ) : K) = _
  have h3 : FreeLusztigRep.weightClass (FreeLusztigRep.residueHom n) m *
      FreeLusztigRep.weightClass (FreeLusztigRep.residueHom n) 0 =
        FreeLusztigRep.weightClass (FreeLusztigRep.residueHom n) 0 ↔ (n : ℤ) ∣ m := by
    rw [mul_eq_right]
    change Multiplicative.ofAdd ((m : ZMod n), (0 : ZMod n)) = 1 ↔ _
    rw [ofAdd_eq_one, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact and_iff_left rfl
  rw [h2, h2, fusionCoeff_single, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact if_congr h3 rfl rfl

include ψ hψ in
/-- **The skein module of a torus with trivial form is of infinite rank** in the product of the
sphere and the circle, if linear forms on the skein modules of the graded spaces read the
invariants of graphs. -/
theorem not_finiteDimensional_of_forms (hB : D.form = 0) (hφ : D.parity = 0) (K : Type) [Field K]
    [IsAlgClosed K] [CharZero K] [Algebra ℤ[T;T⁻¹] K] [FaithfulSMul ℤ[T;T⁻¹] K]
    (hf : ∀ (n : ℕ) [NeZero n] (ξ : K) (hξ : IsPrimitiveRoot ξ n),
      ∃ f : skeinModule K (twist (FreeLusztigRep.classCocycle (FreeLusztigRep.hyperbolic hξ)))
        M.orientation →ₗ[K] K, ∀ T z, ReshetikhinTuraev.IsGraphInvariant K
          (twist (FreeLusztigRep.classCocycle (FreeLusztigRep.hyperbolic hξ))) (n : K) T 0 z →
            f (skeinModule.mk K _ T) = z) :
    ¬ FiniteDimensional (FractionRing ℤ[T;T⁻¹]) (FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]]
      skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist M.orientation) := by
  have hg (n : ℕ) : ∃ g : skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist M.orientation
      →ₛₗ[algebraMap ℤ[T;T⁻¹] K] K, ∀ m : ℤ, g (skeinModule.mk ℤ[T;T⁻¹] _
        (circle hD ψ hψ m)) = if ((n + 1 : ℕ) : ℤ) ∣ m then 1 else 0 := by
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (n + 1)
    obtain ⟨f, hf⟩ := hf (n + 1) ξ hξ
    exact exists_form hD ψ hψ hB hφ hξ f hf
  choose g hg using hg
  refine LinearMap.not_finiteDimensional_of_forall_span_range (K := K) fun N => ?_
  let F : skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist M.orientation
      →ₛₗ[algebraMap ℤ[T;T⁻¹] K] (Fin N → K) :=
    { toFun := fun s i => g i s
      map_add' := fun s t => funext fun i => map_add (g i) s t
      map_smul' := fun a s => funext fun i => map_smulₛₗ (g i) a s }
  refine ⟨_, _, _, F, ?_, (Module.finrank_fin_fun K).ge⟩
  let A : Matrix (Fin N) (Fin N) K :=
    .of fun m => F (skeinModule.mk ℤ[T;T⁻¹] _ (circle hD ψ hψ ((m : ℕ) + 1 : ℕ)))
  have hA (m i : Fin N) : A m i = if (i : ℕ) + 1 ∣ (m : ℕ) + 1 then 1 else 0 :=
    (hg i _).trans (if_congr Int.natCast_dvd_natCast rfl rfl)
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular A fun m i h => (hA m i).trans (if_neg fun h' =>
      (Nat.le_of_dvd (Nat.succ_pos _) h').not_gt
        (Nat.succ_lt_succ (OrderDual.toDual_lt_toDual.1 h)))]
    exact Finset.prod_ne_zero_iff.2 fun i _ =>
      ((hA i i).trans (if_pos dvd_rfl)).trans_ne one_ne_zero
  refine top_unique (((Matrix.linearIndependent_rows_of_det_ne_zero
    hdet).span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card K).symm).ge.trans
      (Submodule.span_mono ?_))
  rintro _ ⟨m, rfl⟩
  exact ⟨_, rfl⟩

end QuantumGroup.TorusInfinite
