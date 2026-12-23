import Canon.Other.Proofs.Category.GradedModule.Restrict
import Canon.Other.Proofs.Category.GradedProjective.ToModule
import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Relations
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Representation
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Projective
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.RightStrand
import Canon.Other.Proofs.QuantumGroup.HighestWeightTensor
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Decategorification.Proofs
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Scaling.ToRouquier
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.BlockModules
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.HighestClass
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Normalisation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Representation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Restriction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.TowerTwoRepresentation

/-!
# The categorical action on modules over a tensor product algebra: proof
-/

noncomputable section

open CategoryTheory

namespace Canon

open TensorProductAlgebra GradedLeftModule

universe u v w

/-- The finite dimensional graded modules of `T^lam` carry the categorified quantum group, with
induction and shifted restriction as `F i` and `E i`, and decategorify to the tensor product.

Route: Theorem 4.31 with the description of `F i` as extension and `E i` as shifted restriction
along the added strand that follows it, and Theorem 4.38 for `K₀`; departure: the action is not
transported from double Stendhal diagrams. The algebras `T^lam(ν)` form a tower under adding a
strand at the right (`Stendhal.Components.tower`), whose commutation of restriction and
coinduction is invertible (`Stendhal.Components.commutes_self`,
`Stendhal.Components.commutes_of_ne`), being a corner of that of cyclotomic quotients; so its
graded modules are a representation of Rouquier's 2-Kac–Moody algebra
(`TwoKacMoody.Tower.Grading.twoRepresentation`), hence, by Brundan's comparison with the bubble
scalars absorbed (`CategorifiedQuantumGroup.respects_toRouquierScaled`), of the categorified
quantum group. Its zigzags give the adjunctions, and a shift at each content makes `F i` left
adjoint to restriction (`TensorProductAlgebra.exists_normalisation`). Induction acts on classes by
`F i` (`TensorProductAlgebra.exists_projective_of_adjunction`) and restriction by `E i`, as the
Euler form is the twisted Shapovalov form
(`TensorProductAlgebra.exists_projective_of_restriction`). -/
theorem exists_tensorProductCategoricalAction_proved {I : Type u} [Finite I] {X : Type w}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I}
    (R : RootDatum D X) (hroot : LinearIndependent ℤ R.root) {k : Type v} [Field k]
    (P : KLRParameters D k) {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (lamX : Fin ℓ → X)
    (hlam : ∀ m i, R.coroot i (lamX m) = lam m i) :
    let wt : (I →₀ ℕ) → X := fun ν => ∑ m, lamX m - ν.sum fun i n => (n : ℤ) • R.root i
    let V := fun ν : I →₀ ℕ =>
      (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory
    let M := fun (ν : I →₀ ℕ) (Y : GradedProjective (degreePiece P lam ν)) =>
      Y.toGradedModule (Stendhal.isInternal_quotient_degreePiece P lam ν)
    ∃ (ρ : TwoPresentation.Representation.{max u v, max (u + 1) (v + 1)}
          (CategorifiedQuantumGroup.presentation R P))
      (Θ : ∀ ν, ρ.obj ⟨wt ν⟩ ≌ V ν)
      (η : TensorProductAlgebra.K0 P lam →ₗ[LaurentPolynomial ℤ]
        QuantumGroup.HighestWeightTensor D lam),
      (∀ ν, (Θ ν).functor.Additive ∧ Functor.Linear k (Θ ν).functor) ∧
      (∀ x : X, (∀ ν, wt ν ≠ x) → ∀ N : ρ.obj ⟨x⟩, Limits.IsZero N) ∧
      (∀ ν (n : ℤ), Nonempty ((Θ ν).inverse ⋙
        ρ.functor (⟨[], add_zero _, n⟩ :
          (CategorifiedQuantumGroup.presentation R P).ShiftedPath (wt ν) (wt ν)) ⋙
            (Θ ν).functor ≅ finiteShiftFunctor n)) ∧
      (∀ ν Y, finiteDimensional (degreePiece P lam ν) (M ν Y)) ∧
      (∀ (ν : I →₀ ℕ) (i : I)
        (f : (CategorifiedQuantumGroup.presentation R P).ShiftedPath (wt ν)
          (wt (ν + Finsupp.single i 1))),
        f.path = [SignedIndex.neg i] → f.shift = 0 →
          Nonempty (((Θ ν).inverse ⋙ ρ.functor f ⋙ (Θ (ν + Finsupp.single i 1)).functor) ⊣
            finiteRestrictFunctor (addStrand ν P lam i)
              fun _ _ h => addStrand_mem_degreePiece ν P lam i h) ∧
          ∀ (Y : GradedProjective (degreePiece P lam ν))
            (hY : finiteDimensional (degreePiece P lam ν) (M ν Y)),
            ∃ Z : GradedProjective (degreePiece P lam (ν + Finsupp.single i 1)),
              Nonempty ((((Θ ν).inverse ⋙ ρ.functor f ⋙
                (Θ (ν + Finsupp.single i 1)).functor).obj ⟨M ν Y, hY⟩).obj ≅ M _ Z) ∧
              η (TensorProductAlgebra.K0.of P lam Z) =
                QuantumGroup.HighestWeightTensor.lowering D lam i
                  (η (TensorProductAlgebra.K0.of P lam Y))) ∧
      (∀ (ν : I →₀ ℕ) (i : I), ∃ s : ℤ,
        ∀ g : (CategorifiedQuantumGroup.presentation R P).ShiftedPath
          (wt (ν + Finsupp.single i 1)) (wt ν),
        g.path = [SignedIndex.pos i] → g.shift = 0 →
          Nonempty ((Θ (ν + Finsupp.single i 1)).inverse ⋙ ρ.functor g ⋙ (Θ ν).functor ≅
            finiteRestrictFunctor (addStrand ν P lam i)
              (fun _ _ h => addStrand_mem_degreePiece ν P lam i h) ⋙ finiteShiftFunctor s) ∧
          ∀ (Y : GradedProjective (degreePiece P lam (ν + Finsupp.single i 1)))
            (hY : finiteDimensional (degreePiece P lam (ν + Finsupp.single i 1)) (M _ Y)),
            ∃ Z : GradedProjective (degreePiece P lam ν),
              Nonempty ((((Θ (ν + Finsupp.single i 1)).inverse ⋙ ρ.functor g ⋙
                (Θ ν).functor).obj ⟨M _ Y, hY⟩).obj ≅ M ν Z) ∧
              η (TensorProductAlgebra.K0.of P lam Z) =
                QuantumGroup.HighestWeightTensor.raising D lam i
                  (η (TensorProductAlgebra.K0.of P lam Y))) ∧
      (∀ (ν : I →₀ ℕ) (i : I) (Y : GradedProjective (degreePiece P lam ν)), ν i = 0 →
        QuantumGroup.HighestWeightTensor.raising D lam i
          (η (TensorProductAlgebra.K0.of P lam Y)) = 0) ∧
      Function.Injective η ∧
      LinearMap.range η = QuantumGroup.HighestWeightTensor.integralForm D lam ∧
      ∀ w : Stendhal.Triple (0 : I →₀ ℕ) ℓ,
        η (TensorProductAlgebra.K0.of P lam (TensorProductAlgebra.projective P lam w)) =
          QuantumGroup.HighestWeightTensor.highest D lam := by
  classical
  have : Fintype I := Fintype.ofFinite I
  intro wt V M
  obtain ⟨C⟩ := CategorifiedQuantumGroup.exists_bubbleParameters (P := P) hroot
  let G := Stendhal.Components.grading P lam R (∑ m, lamX m)
  have hblock : ∀ ν : I →₀ ℕ, Stendhal.Components.blockWeight R (∑ m, lamX m)
      (Stendhal.Components.contentBlock ν) = wt ν :=
    fun ν => Stendhal.Components.blockWeight_contentBlock ν
  have hcoroot : ∀ (ν : I →₀ ℕ) i, R.coroot i (wt ν) = Stendhal.Components.loopIndex D lam ν i :=
    fun ν i => by
      simp [wt, Stendhal.Components.loopIndex, Finsupp.sum, map_sum, hlam, R.coroot_root]
  have hA := Stendhal.Components.isRepresentation_action (P := P) (lam := lam) R (∑ m, lamX m)
    fun i => by simp [map_sum, hlam]
  let ρ := G.twoRepresentation hA (CategorifiedQuantumGroup.respects_toRouquierScaled C)
  obtain ⟨Θ, hlinear, hshift, hF, hE⟩ := exists_normalisation ρ hcoroot
    (fun ν i => by
      simp only [wt]
      rw [Finsupp.sum_add_index' (h := fun j (n : ℕ) => (n : ℤ) • R.root j) (fun j => by simp)
        (fun j a b => by push_cast; rw [add_smul]), Finsupp.sum_single_index (by simp),
        Nat.cast_one, one_smul, sub_add_eq_sub_sub])
    (fun ν => Stendhal.Components.contentEquivalence hroot (hblock ν))
    (fun ν => ⟨inferInstanceAs (Stendhal.Components.toContent hroot (hblock ν)).Additive,
      inferInstanceAs (Functor.Linear k (Stendhal.Components.toContent hroot (hblock ν)))⟩)
    (fun ν n => ⟨Stendhal.Components.contentShiftIso hroot (hblock ν) hA
      (TwoKacMoody.Tower.Grading.add_seqWeight
        (F := CategorifiedQuantumGroup.toRouquierScaled C) (shiftArrow (wt ν) n)) n⟩)
    (fun ν i g hg hg0 => by
      obtain ⟨p, hp, t⟩ := g
      subst hg hg0
      exact ⟨Stendhal.Components.contentStepIso hroot (hblock ν) hA (hblock _)
          (TwoKacMoody.Tower.Grading.add_seqWeight
            (F := CategorifiedQuantumGroup.toRouquierScaled C) ⟨_, hp, 0⟩) 0 ≪≫
        Functor.isoWhiskerLeft _ finiteShiftZero ≪≫ Functor.rightUnitor _⟩)
  obtain ⟨η, hη, -, hinj, hrange, -⟩ := exists_tensorProductDecategorification_proved P lam
  refine ⟨ρ, Θ, η, hlinear, fun x hx N => ?_, hshift, fun ν Y => ?_,
    fun ν i f hf hf0 => ?_, fun ν i => ⟨D.d i * (1 - Stendhal.Components.loopIndex D lam ν i), fun g hg hg0 => ?_⟩,
    fun ν i Y hi => raising_map_of_eq_zero P hη hi Y, hinj, hrange, map_of_no_black P hη⟩
  · exact Stendhal.Components.isZero_of_forall_ne (fun ν e => hx ν ((hblock ν).symm.trans e)) N
  · exact GradedProjective.finiteDimensional_toGradedModule _ _
  · obtain ⟨adj⟩ := hF ν i f hf hf0
    exact ⟨⟨adj⟩, fun Y hY => exists_projective_of_adjunction P lam η hη ν i adj Y hY⟩
  · obtain ⟨⟨e⟩, R', ⟨adj⟩, _⟩ := hE ν i g hg hg0
    exact ⟨⟨e⟩, fun Y hY => exists_projective_of_restriction hη ν i _ rfl e adj Y hY⟩

end Canon
