import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.FreeExtension

/-!
# Free extensions of algebras of polynomials

An algebra of polynomials over a free extension of an algebra `R` is a free extension of the
polynomials over `R`, and this does not change under isomorphisms of `R`.

## Main results

* `BunUnipotent.IsFreeExtension.exists_iso_comm`: the two orders.
* `CommAlgCat.finiteType_and_isReduced_of_iso`: algebras isomorphic to polynomials.
-/

universe u

open CategoryTheory MvPolynomial

/-- **A free extension of an algebra of polynomials** as polynomials over a free extension of the
coefficients. -/
theorem BunUnipotent.IsFreeExtension.exists_iso_comm {k : Type u} [Field k]
    {R S A B T : CommAlgCat.{u} k} {σ : Type u} (e : .of k (MvPolynomial σ R) ≅ A) {l : A ⟶ B}
    {d : ℕ} {x : Fin d → B} (hx : IsFreeExtension l x) (f : R ⟶ S) [IsIso f] (m : B ⟶ T)
    [IsIso m] :
    ∃ a : .of k (MvPolynomial σ (MvPolynomial (Fin d) S)) ≅ T,
      CommAlgCat.ofHom (mapAlgHom ((IsScalarTower.toAlgHom k S (MvPolynomial (Fin d) S)).comp
        f.hom)) ≫ a.hom = e.hom ≫ l ≫ m := by
  obtain ⟨o, rfl⟩ := hx.exists_iso_mvPolynomial
  let F := CommAlgCat.algEquivOfIso (asIso f)
  let E := ((commAlgEquiv S (Fin d) σ).symm.restrictScalars k).trans
    (mapAlgEquiv (Fin d) ((mapAlgEquiv σ F.symm).trans (CommAlgCat.algEquivOfIso e)))
  refine ⟨CommAlgCat.isoMk E ≪≫ o ≪≫ asIso m,
    CommAlgCat.hom_ext (AlgHom.ext fun p => congrArg (fun p => m (o.hom p)) ?_)⟩
  have h : (commAlgEquiv S (Fin d) σ).symm (map (C.comp f.hom.toRingHom) p) =
      C (mapAlgEquiv σ F p) := by
    rw [← map_map]
    exact (AlgEquiv.symm_apply_eq _).2 (commAlgEquiv_C _).symm
  refine (congrArg (mapAlgEquiv (Fin d) ((mapAlgEquiv σ F.symm).trans
    (CommAlgCat.algEquivOfIso e))) h).trans ((map_C _ _).trans (congrArg (fun p => C (e.hom p)) ?_))
  exact (mapAlgEquiv σ F).symm_apply_apply p

/-- Algebras isomorphic to polynomials over a domain of finite type. -/
theorem CommAlgCat.finiteType_and_isReduced_of_iso {k : Type u} [Field k] {A B T : CommAlgCat.{u} k}
    (f : A ⟶ T) [IsIso f] [Algebra.FiniteType k T] [IsDomain T] {σ : Type u} [Finite σ]
    (e : .of k (MvPolynomial σ A) ≅ B) : Algebra.FiniteType k B ∧ IsReduced B := by
  have : Algebra.FiniteType k A := .equiv ‹_› (algEquivOfIso (asIso f)).symm
  have : IsDomain A := (algEquivOfIso (asIso f)).toMulEquiv.isDomain
  have : Algebra.FiniteType k (MvPolynomial σ A) := .trans (S := A) inferInstance inferInstance
  let E := algEquivOfIso e
  exact ⟨this.equiv E, isReduced_of_injective E.symm E.symm.injective⟩
