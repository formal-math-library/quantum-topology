import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitProducts
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ClassLoops

/-!
# Universal loops with more parameters

The universal loop of an orbit of `N` over an algebra of polynomials in some parameters comes from
the one over the coefficients. So its values do not depend on the coefficients, and they are
products of root points over the polynomials in all variables.

## Main results

* `HopfAlgebra.CellDatum.loops_rename_orbitLoop_eq`: several loops after a change of coefficients.
* `LanglandsStatement.exists_orbitLoop_of_iso`: the loops as products of root points.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra AlgebraicGeometry SatakeTheory.OneLabel MvPolynomial

namespace HopfAlgebra.CellDatum

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type u} {X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- The values of the universal loop do not depend on the coefficients. -/
theorem loops_orbitLoop_eq (m : ι → ℤ) (ν : Y) {R S A : CommAlgCat.{u} k} (f : R ⟶ S)
    {θ : CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) R) ⟶ A}
    {θ' : CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) S) ⟶ A}
    (h : CommAlgCat.ofHom (mapAlgHom f.hom) ≫ θ' = θ) :
    (DiscChange.ofUnit θ 1).loops H (D.orbitLoop b m ν R) =
      (DiscChange.ofUnit θ' 1).loops H (D.orbitLoop b m ν S) := by
  rw [← h, DiscChange.ofUnit_comp_one, DiscChange.loops_comp]
  refine congrArg ((DiscChange.ofUnit θ' 1).loops H) ((DiscChange.loops_ofUnit_one _ _).trans ?_)
  exact D.map_orbitLoop_eq b m ν fun i => map_X _ i

/-- The values of one of several universal loops do not depend on the coefficients. -/
theorem loops_rename_orbitLoop_eq {J : Type u} {m : J → ι → ℤ} {ν : Y}
    {A B A' B' : CommAlgCat.{u} k} {f : A ⟶ B} {g : A' ⟶ B'} {d : ℕ}
    {e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (m j) ν) (MvPolynomial (Fin d) A)) ⟶ A'}
    {a : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (m j) ν) (MvPolynomial (Fin d) B)) ⟶ B'}
    (h : CommAlgCat.ofHom (mapAlgHom (mapAlgHom f.hom)) ≫ a = e ≫ g) (j : J) :
    (DiscChange.ofUnit (CommAlgCat.ofHom ((rename (R := MvPolynomial (Fin d) A)
      (Sigma.mk j)).restrictScalars k) ≫ e ≫ g) 1).loops H (D.orbitLoop b (m j) ν _) =
    (DiscChange.ofUnit (CommAlgCat.ofHom ((rename (R := MvPolynomial (Fin d) B)
      (Sigma.mk j)).restrictScalars k) ≫ a) 1).loops H (D.orbitLoop b (m j) ν _) := by
  refine D.loops_orbitLoop_eq b (m j) ν (R := .of k (MvPolynomial (Fin d) A))
    (S := .of k (MvPolynomial (Fin d) B)) (CommAlgCat.ofHom (mapAlgHom f.hom)) ?_
  rw [← h]
  exact CommAlgCat.hom_ext (AlgHom.ext fun x => congrArg a (map_rename _ _ x).symm)

end HopfAlgebra.CellDatum

namespace LanglandsStatement

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} (hG : IsReductive k H) {ι : Type u} [Finite ι]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  (R : RootDecomposition P.toBorelTorus.torus D.P) (hD : D.torus = P.torus)
  (hb : P.HasBasedRootDatum D.P b) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hG R hD hb hlpos in
/-- Universal loops over polynomials as products of root points. -/
theorem exists_orbitLoop_of_iso {A B : CommAlgCat.{u} k} {J : Type u} [Finite J] {m : J → ι → ℤ}
    {d : ℕ} (e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (m j) (0 : Λ →+ ℤ))
      (MvPolynomial (Fin d) A)) ≅ B) :
    ∃ (σ : Type u) (e₁ : CommAlgCat.of k (MvPolynomial σ A) ≅ B)
      (u : J → LoopGroup k H (MvPolynomial σ A)), Finite σ ∧
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k A _) ≫ e₁.hom =
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k A _) ≫ e.hom ∧
      ∀ j, (∃ x : ι → LaurentSeries (MvPolynomial σ A),
        u j = (D.lpos.map fun i => D.x i (x i)).prod) ∧
        ∀ {B' : CommAlgCat.{u} k} (i : B ⟶ B'), (DiscChange.ofUnit (e₁.hom ≫ i) 1).loops H (u j) =
          (DiscChange.ofUnit (CommAlgCat.ofHom ((rename (Sigma.mk j)).restrictScalars
            k) ≫ e.hom ≫ i) 1).loops H (D.orbitLoop b (m j) 0 (MvPolynomial (Fin d) A)) := by
  let I (j : J) := D.OrbitIndex b (m j) (0 : Λ →+ ℤ)
  let σ := (Σ j, I j) ⊕ Fin d
  let E : CommAlgCat.of k (MvPolynomial σ A) ≅
      CommAlgCat.of k (MvPolynomial (Σ j, I j) (MvPolynomial (Fin d) A)) :=
    CommAlgCat.isoMk ((sumAlgEquiv A (Σ j, I j) (Fin d)).restrictScalars k)
  let v (j : J) : CommAlgCat.of k (MvPolynomial (I j) A) ⟶ .of k (MvPolynomial σ A) :=
    CommAlgCat.ofHom ((rename fun x => Sum.inl ⟨j, x⟩).restrictScalars k)
  have hv (j) : CommAlgCat.ofHom (mapAlgHom (IsScalarTower.toAlgHom k A
      (MvPolynomial (Fin d) A))) ≫ CommAlgCat.ofHom ((rename (R := MvPolynomial (Fin d)
        A) (Sigma.mk j)).restrictScalars k) = v j ≫ E.hom := by
    refine CommAlgCat.hom_ext (algHom_ext' (AlgHom.ext fun a => ?_) fun i => ?_)
    · exact ((congrArg (rename _) (map_C _ a)).trans (rename_C _ _)).trans
        ((congrArg (sumAlgEquiv A _ _) (rename_C _ a)).trans (sumAlgEquiv_C_inl A _ _ a)).symm
    · exact ((congrArg (rename _) (map_X _ i)).trans (rename_X _ _)).trans
        ((congrArg (sumAlgEquiv A (Σ j, I j) (Fin d)) (rename_X (fun x => Sum.inl ⟨j, x⟩) i)).trans
          (sumAlgEquiv_X_inl A _ _ _)).symm
  refine ⟨σ, E ≪≫ e, fun j => (DiscChange.ofUnit (v j) 1).loops H (D.orbitLoop b (m j) 0 A),
    inferInstance, ?_, fun j => ⟨?_, fun i => ?_⟩⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.hom) (CommAlgCat.hom_ext
      (AlgHom.ext fun a => sumAlgEquiv_C_inl A _ _ a)))
  · obtain ⟨_, x, h, hx, -⟩ := exists_prod_eq_orbitLoop hG R hD hb hlpos (v j).hom
    exact ⟨x, (DiscChange.loops_ofUnit_one _ _).trans (h.symm.trans hx)⟩
  · refine .trans ?_ (D.loops_orbitLoop_eq b (m j) 0 (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A
      (MvPolynomial (Fin d) A))) (θ := v j ≫ (E ≪≫ e).hom ≫ i) ?_)
    · rw [DiscChange.ofUnit_comp_one (v j), DiscChange.loops_comp]
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom ≫ i) (hv j)).trans (by
        simp))

end LanglandsStatement

end
