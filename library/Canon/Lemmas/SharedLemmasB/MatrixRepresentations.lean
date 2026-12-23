/-
Matrix representations and the category of finite-dimensional representations.
-/
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.RingTheory.Representation.CentralCharacter

/-!
# Matrix representations as finite-dimensional representations

A matrix representation of an algebra `A` over a field `k` acts on column vectors, which makes it
an object of the category `Hopf.FDRep k A`.  This gives every representation on a space that is not
zero, up to isomorphism; equivalence of matrix representations is isomorphism, and the irreducible
ones are the simple objects.  So the classes `Algebra.Irrep k A` are the isomorphism classes of
simple objects.

## Main definitions and results

* `SharedLemmasB.MatrixRepresentations.onColumns`: the object of a matrix representation.
* `SharedLemmasB.MatrixRepresentations.equivalent_iff`,
  `SharedLemmasB.MatrixRepresentations.exists_iso_onColumns`,
  `SharedLemmasB.MatrixRepresentations.simple_onColumns_iff`: equivalence, existence and simplicity.
* `SharedLemmasB.MatrixRepresentations.irrep_mk_eq_iff`,
  `SharedLemmasB.MatrixRepresentations.exists_irrep_of_simple`: the classes.
-/

universe u v

open CategoryTheory Matrix

namespace SharedLemmasB.MatrixRepresentations

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- A matrix representation of dimension `n` acts on the space `kⁿ` of column vectors. -/
noncomputable def onColumns (ρ : Algebra.MatrixRepresentation k A) : Hopf.FDRep k A where
  V := Fin ρ.dim → k
  ρ := (Matrix.toLinAlgEquiv' : Matrix (Fin ρ.dim) (Fin ρ.dim) k ≃ₐ[k] _).toAlgHom.comp
    ρ.toAlgHom

/-- Two matrix representations are equivalent exactly when they are isomorphic in the category of
finite-dimensional representations. -/
theorem equivalent_iff (ρ σ : Algebra.MatrixRepresentation k A) :
    ρ.Equivalent σ ↔ Nonempty (onColumns ρ ≅ onColumns σ) := by
  constructor
  · rintro ⟨x, y, hxy, hyx, h⟩
    refine ⟨Hopf.FDRep.isoOfLinearEquiv (Matrix.toLin'OfInv hxy hyx) fun a => ?_⟩
    refine LinearMap.ext fun w : Fin ρ.dim → k => ?_
    change y *ᵥ (ρ.toAlgHom a *ᵥ w) = σ.toAlgHom a *ᵥ (y *ᵥ w)
    rw [h, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hyx, Matrix.one_mul]
  · rintro ⟨e⟩
    let f : (Fin ρ.dim → k) →ₗ[k] (Fin σ.dim → k) := e.hom.1
    let g : (Fin σ.dim → k) →ₗ[k] (Fin ρ.dim → k) := e.inv.1
    have hgf : g ∘ₗ f = LinearMap.id := congrArg Subtype.val e.hom_inv_id
    have hfg : f ∘ₗ g = LinearMap.id := congrArg Subtype.val e.inv_hom_id
    refine ⟨LinearMap.toMatrix' g, LinearMap.toMatrix' f, ?_, ?_, fun a => ?_⟩
    · rw [← LinearMap.toMatrix'_comp, hgf, LinearMap.toMatrix'_id]
    · rw [← LinearMap.toMatrix'_comp, hfg, LinearMap.toMatrix'_id]
    · have h : g ∘ₗ Matrix.toLin' (σ.toAlgHom a) ∘ₗ f = Matrix.toLin' (ρ.toAlgHom a) := by
        have h' : f ∘ₗ Matrix.toLin' (ρ.toAlgHom a) = Matrix.toLin' (σ.toAlgHom a) ∘ₗ f :=
          e.hom.2 a
        rw [← h', ← LinearMap.comp_assoc, hgf, LinearMap.id_comp]
      rw [← LinearMap.toMatrix'_toLin' (ρ.toAlgHom a), ← h, LinearMap.toMatrix'_comp,
        LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', Matrix.mul_assoc]

/-- A finite-dimensional representation on a space that is not zero is isomorphic to a matrix
representation on column vectors. -/
theorem exists_iso_onColumns (M : Hopf.FDRep k A) [Nontrivial M.V] :
    ∃ ρ : Algebra.MatrixRepresentation k A, Nonempty (M ≅ onColumns ρ) := by
  let b := Module.finBasis k M.V
  let ρ : Algebra.MatrixRepresentation k A :=
    ⟨Module.finrank k M.V, Module.finrank_pos, (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp M.ρ⟩
  refine ⟨ρ, ⟨Hopf.FDRep.isoOfLinearEquiv b.equivFun fun a => LinearMap.ext fun w => ?_⟩⟩
  exact (LinearMap.toMatrix_mulVec_repr b b (M.ρ a) w).symm

/-- A matrix representation is irreducible exactly when it is a simple object of the category of
finite-dimensional representations. -/
theorem simple_onColumns_iff (ρ : Algebra.MatrixRepresentation k A) :
    Simple (onColumns ρ) ↔ ρ.toAlgHom.IsIrreducibleMatrix := by
  have : Nonempty (Fin ρ.dim) := ⟨⟨0, ρ.dim_pos⟩⟩
  rw [Hopf.FDRep.simple_iff, AlgHom.isIrreducibleMatrix_iff]
  exact and_congr ⟨fun _ => ρ.dim_pos, fun _ => inferInstanceAs (Nontrivial (Fin ρ.dim → k))⟩
    Iff.rfl

/-- Two irreducible matrix representations have the same class exactly when they are isomorphic in
the category of finite-dimensional representations. -/
theorem irrep_mk_eq_iff {ρ σ : Algebra.MatrixRepresentation k A}
    (hρ : ρ.toAlgHom.IsIrreducibleMatrix) (hσ : σ.toAlgHom.IsIrreducibleMatrix) :
    Algebra.Irrep.mk ρ hρ = Algebra.Irrep.mk σ hσ ↔ Nonempty (onColumns ρ ≅ onColumns σ) := by
  refine ⟨fun h => ?_, fun h => Quot.sound ((equivalent_iff ρ σ).2 h)⟩
  let P : Algebra.Irrep k A → Prop :=
    Quot.lift (fun τ => Nonempty (onColumns ρ ≅ onColumns τ.1)) fun τ τ' h =>
      let ⟨e⟩ := (equivalent_iff τ.1 τ'.1).1 h
      propext ⟨fun ⟨f⟩ => ⟨f ≪≫ e⟩, fun ⟨f⟩ => ⟨f ≪≫ e.symm⟩⟩
  exact (congrArg P h).mp ⟨Iso.refl _⟩

/-- Every simple object of the category of finite-dimensional representations comes from an
irreducible matrix representation, of exactly one class. -/
theorem exists_irrep_of_simple (M : Hopf.FDRep k A) [Simple M] :
    ∃! x : Algebra.Irrep k A, ∃ (ρ : Algebra.MatrixRepresentation k A)
      (hρ : ρ.toAlgHom.IsIrreducibleMatrix), Algebra.Irrep.mk ρ hρ = x ∧
        Nonempty (M ≅ onColumns ρ) := by
  have := ((Hopf.FDRep.simple_iff M).1 inferInstance).1
  obtain ⟨ρ, ⟨e⟩⟩ := exists_iso_onColumns M
  have hρ : ρ.toAlgHom.IsIrreducibleMatrix :=
    (simple_onColumns_iff ρ).1 (Simple.of_iso e.symm)
  refine ⟨_, ⟨ρ, hρ, rfl, ⟨e⟩⟩, ?_⟩
  rintro _ ⟨σ, hσ, rfl, ⟨f⟩⟩
  exact (irrep_mk_eq_iff hσ hρ).2 ⟨f.symm ≪≫ e⟩

end SharedLemmasB.MatrixRepresentations
