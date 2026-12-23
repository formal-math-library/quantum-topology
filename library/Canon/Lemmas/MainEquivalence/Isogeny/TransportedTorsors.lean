import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusCase
import Canon.Lemmas.MainEquivalence.Groups.TransposeCokernel

/-!
# Torsors of the kernels of an isogeny and of the dual isogeny

A torsor can be read through an isomorphism of groups.  The kernels of an isogeny and of the dual
one are isomorphic diagonalisable groups, so they have equally many torsors on a curve.

## Main results

* `SatakeTheory.MainEquivalence.exists_torsors_of_dualMap`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra LanglandsStatement
  GrpObj.RightAction

namespace SatakeTheory.MainEquivalence

/-- Maps to a torsor that is read through an isomorphism of groups. -/
theorem nonempty_hom_alongIso {B : Scheme.{u}} {M N Y : Over B} [GrpObj M] [GrpObj N] (e : M ⟶ N)
    [IsMonHom e] [IsIso e] (e' : N ⟶ M) [IsMonHom e'] [IsIso e'] (h : e' ≫ e = 𝟙 N)
    {P : SchemeTorsor M Y} {Q : SchemeTorsor N Y} :
    Nonempty (P.Hom (Q.alongIso e)) ↔ Nonempty ((P.alongIso e').Hom Q) := by
  have h' : e ≫ e' = 𝟙 M := by rw [← cancel_mono e, Category.assoc, h]; simp
  have hi {P : SchemeTorsor M Y} {Q : SchemeTorsor N Y} (m : P.tot ⟶ Q.tot) :
      P.act ≫ m = lift (fst P.tot M ≫ m) (snd P.tot M ≫ e) ≫ Q.act ↔
        (lift (fst P.tot N) (snd P.tot N ≫ e') ≫ P.act) ≫ m =
          lift (fst P.tot N ≫ m) (snd P.tot N) ≫ Q.act := by
    refine ⟨fun h₁ => ?_, fun h₁ => ?_⟩
    · rw [Category.assoc, h₁]
      simp [h]
    · have h₂ := lift (fst _ M) (snd _ M ≫ e) ≫= h₁
      simpa [comp_lift_assoc, h'] using h₂
  exact ⟨fun ⟨m⟩ => ⟨⟨m.hom, m.hom_proj,
    (hi (Q := Q) m.hom).1 (m.act_hom.trans (lift_comap e Q.action _ _))⟩⟩,
    fun ⟨m⟩ => ⟨⟨m.hom, m.hom_proj,
      ((hi (P := P) m.hom).2 m.act_hom).trans (lift_comap e Q.action _ _).symm⟩⟩⟩

/-- Isomorphic diagonalisable groups have equally many classes of torsors. -/
theorem exists_torsors_of_addEquiv {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {A A' : Type u} [AddCommGroup A] [AddCommGroup A'] (e : A ≃+ A') {n : ℕ}
    {ξ : Fin n → SchemeTorsor (hopfGroup k (AddMonoidAlgebra k A)) X}
    (hξ : ∀ E : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k A)) X, ∃! i, Nonempty (E.Hom (ξ i))) :
    ∃ ξ' : Fin n → SchemeTorsor (hopfGroup k (AddMonoidAlgebra k A')) X,
      ∀ E : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k A')) X,
        ∃! i, Nonempty (E.Hom (ξ' i)) := by
  let b := AddMonoidAlgebra.domCongrBialgEquiv k k e
  let φ : AddMonoidAlgebra k A →ₐc[k] AddMonoidAlgebra k A' := b
  let ψ : AddMonoidAlgebra k A' →ₐc[k] AddMonoidAlgebra k A := b.symm
  let f : hopfGroup k (AddMonoidAlgebra k A') ⟶ hopfGroup k (AddMonoidAlgebra k A) :=
    algHomEquivSpec (φ : AddMonoidAlgebra k A →ₐ[k] AddMonoidAlgebra k A')
  let g : hopfGroup k (AddMonoidAlgebra k A) ⟶ hopfGroup k (AddMonoidAlgebra k A') :=
    algHomEquivSpec (ψ : AddMonoidAlgebra k A' →ₐ[k] AddMonoidAlgebra k A)
  have : IsMonHom f := BorelTorus.isMonHom_algHomEquivSpec φ
  have : IsMonHom g := BorelTorus.isMonHom_algHomEquivSpec ψ
  have h : g ≫ f = 𝟙 _ := (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
    (AlgHom.ext b.symm_apply_apply)).trans algHomEquivSpec_id)
  have h' : f ≫ g = 𝟙 _ := (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
    (AlgHom.ext b.apply_symm_apply)).trans algHomEquivSpec_id)
  have : IsIso f := ⟨g, h', h⟩
  have : IsIso g := ⟨f, h, h'⟩
  refine ⟨fun i => (ξ i).alongIso f, fun E => ?_⟩
  simp_rw [nonempty_hom_alongIso f g h]
  exact hξ _

/-- The cokernel of a map of lattices from that of its transpose. -/
theorem nonempty_quotient_addEquiv_of_dualMap {M N : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {f : M →+ N}
    (hf : Function.Injective f.toIntLinearMap.dualMap)
    [Finite (Module.Dual ℤ M ⧸ (f.toIntLinearMap.dualMap.toAddMonoidHom).range)] :
    Nonempty (N ⧸ f.range ≃+
      Module.Dual ℤ M ⧸ (f.toIntLinearMap.dualMap.toAddMonoidHom).range) := by
  obtain ⟨e⟩ := nonempty_quotient_dualMap_addEquiv
    (f := f.toIntLinearMap.dualMap.toAddMonoidHom) hf
  let v := Module.evalEquiv ℤ M
  let w := Module.evalEquiv ℤ N
  let g := f.toIntLinearMap.dualMap.toAddMonoidHom.toIntLinearMap.dualMap.toAddMonoidHom
  have h : (w : N →+ _).comp f = g.comp (v : M →+ _) := rfl
  refine ⟨(QuotientAddGroup.congr _ _ w.toAddEquiv
    ((AddMonoidHom.map_range _ _).trans ((congrArg AddMonoidHom.range h).trans ?_))).trans e.symm⟩
  rw [← AddMonoidHom.map_range, AddMonoidHom.range_eq_top.2 v.surjective,
    ← AddMonoidHom.range_eq_map]

/-- **The kernels of an isogeny and of the dual isogeny** have equally many classes of torsors. -/
theorem exists_torsors_of_dualMap {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {M N : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {f : M →+ N}
    (hf : Function.Injective f.toIntLinearMap.dualMap)
    [Finite (Module.Dual ℤ M ⧸ (f.toIntLinearMap.dualMap.toAddMonoidHom).range)] {n : ℕ}
    {ξ : Fin n → SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (N ⧸ f.range))) X}
    (hξ : ∀ E : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (N ⧸ f.range))) X,
      ∃! i, Nonempty (E.Hom (ξ i))) :
    ∃ ξ' : Fin n → SchemeTorsor (hopfGroup k (AddMonoidAlgebra k
        (Module.Dual ℤ M ⧸ (f.toIntLinearMap.dualMap.toAddMonoidHom).range))) X,
      ∀ E : SchemeTorsor _ X, ∃! i, Nonempty (E.Hom (ξ' i)) :=
  have ⟨e⟩ := nonempty_quotient_addEquiv_of_dualMap hf
  exists_torsors_of_addEquiv e hξ

end SatakeTheory.MainEquivalence

end
