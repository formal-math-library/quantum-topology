import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseScheme
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf
import Canon.StatementNotions.WebsterWilliamson.WeilHypercohomology

/-!
# The global sections of constant Weil sheaves on a point

A constant Weil sheaf on a point is given by a projective system of modules with an automorphism.
Its global sections are the limit of the system, and the geometric Frobenius automorphism acts on
them as the automorphism.

## Main results

* `WebsterWilliamson.Weil.exists_equiv_constantSystem`
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M)

/-- The value of a global section of a constant Weil sheaf on a point. -/
def globalSections.value : globalSections (constantSystem (basePoint k) F θ).obj.a →ₗ[R]
    ModuleCat.sectionsSubmodule M where
  toFun s := ⟨fun m ↦ DFunLike.coe (F := LocallyConstant (PrimeSpectrum F) (M.obj m))
      (s.1 m (op (base k F))) ⊥,
    fun {_ n} f ↦ DFunLike.congr_fun (F := LocallyConstant (PrimeSpectrum F) (M.obj n))
      (s.2.2 f (op (base k F))) ⊥⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {F}

theorem globalSections.eq_const (s : globalSections (constantSystem (basePoint k) F θ).obj.a) (m)
    (p : LisseEtale (basePoint k) F) :
    s.1 m (op p) = LocallyConstant.const (PrimeSpectrum p.ring) ((value F θ s).1 m) :=
  (s.2.1 m (toBase p).op).symm.trans (LocallyConstant.ext fun _ ↦ congrArg
    (DFunLike.coe (F := LocallyConstant (PrimeSpectrum F) (M.obj m)) (s.1 m (op (base k F))))
      (Subsingleton.elim (α := PrimeSpectrum F) _ _))

variable (k F)

/-- The direct image of a constant Weil sheaf on a point is the limit of the projective system of
its values, and the geometric Frobenius automorphism acts on it as on the values. -/
theorem exists_equiv_constantSystem :
    ∃ e : (pushforward (basePoint k) F R).obj (constantSystem (basePoint k) F θ) ≃ₗ[R]
        ModuleCat.sectionsSubmodule M,
      ∀ x m, (e (((pushforward (basePoint k) F R).obj (constantSystem _ F θ)).ρ (.ofAdd 1) x)).1 m =
        θ.hom.app m ((e x).1 m) := by
  refine ⟨.ofBijective (globalSections.value F θ) ⟨fun s t h ↦ Subtype.ext (funext₂ fun m p ↦ ?_),
    fun v ↦ ⟨⟨fun m p ↦ LocallyConstant.const (PrimeSpectrum p.unop.ring) (v.1 m),
      fun _ _ _ _ ↦ rfl, fun m n f p ↦ ?_⟩, Subtype.ext rfl⟩⟩, fun s m ↦ ?_⟩
  · exact (globalSections.eq_const θ s m p.unop).trans
      (h ▸ (globalSections.eq_const θ t m p.unop).symm)
  · exact LocallyConstant.ext (X := PrimeSpectrum p.unop.ring) fun _ ↦ v.2 f
  · refine (congrArg (fun t ↦ (globalSections.value F θ t).1 m)
      (globalSections.representation_generator (V := constantSystem _ F θ) s)).trans ?_
    have e := globalSections.eq_const θ s m
      ((LisseEtale.conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm).obj (base k F))
    exact (congrArg (fun t : LocallyConstant (PrimeSpectrum F) (M.obj m) ↦ θ.hom.app m (t ⊥)) e :)

end WebsterWilliamson.Weil
