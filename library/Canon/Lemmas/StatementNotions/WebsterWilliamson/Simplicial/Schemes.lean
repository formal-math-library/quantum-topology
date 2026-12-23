import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.Atlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.SchemesSmooth

/-!
# The schemes of the simplicial scheme of a quotient

The simplicial scheme of the quotient of a variety `X` by an algebraic group `G` consists of the
schemes `G ^ n × X`.

## Main results

* `WebsterWilliamson.QuotientStack.exists_scheme_simplicialScheme`
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

open scoped MonObj

noncomputable section

namespace WebsterWilliamson.QuotientStack

open SimplicialEtale

variable {k : Type} [Field k] {S : QuotientStack k} {G X : Over (Spec (.of k))} [GrpObj G]
  [ModObj G X]

/-- The points of a product `G ^ n × X`. -/
theorem SchemeAction.exists_product (P : S.SchemeAction G X) [LocallyOfFiniteType G.hom]
    [LocallyOfFiniteType X.hom] (n : ℕ) : ∃ Z : Over (Spec (.of k)), LocallyOfFiniteType Z.hom ∧
      ∃ φ : ∀ A : CommAlgCat.{0} k, (Fin n → S.Group A) × S.Points A ≃ (spec k A ⟶ Z),
        ∀ {A B : CommAlgCat.{0} k} (f : A →ₐ[k] B) (g : Fin n → S.Group A) (x : S.Points A),
          φ B (fun j ↦ mapGroup f (g j), mapPoint f x) = specMap f ≫ φ A (g, x) := by
  induction n with
  | zero =>
    exact ⟨X, inferInstance, fun A ↦ (Equiv.uniqueProd _ _).trans (P.pointEquiv A),
      fun f _ x ↦ P.pointEquiv_mapPoint f x⟩
  | succ n ih =>
    obtain ⟨Z, hZ, φ, hφ⟩ := ih
    refine ⟨Z ⊗ G, ?_, fun A ↦
      { toFun g := lift (φ A (Fin.tail g.1, g.2)) (P.groupEquiv A (g.1 0))
        invFun z := (Fin.cons ((P.groupEquiv A).symm (z ≫ snd Z G)) ((φ A).symm (z ≫ fst Z G)).1,
          ((φ A).symm (z ≫ fst Z G)).2)
        left_inv g := ?_
        right_inv z := ?_ }, fun f g x ↦ ?_⟩
    · exact inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst Z.hom G.hom ≫ Z.hom))
    · simp
    · ext1 <;> simp
    · refine Eq.trans ?_ (comp_lift _ _ _).symm
      exact congrArg₂ lift (hφ f (Fin.tail g) x) (P.groupEquiv_mapGroup f (g 0))

variable (S) in
/-- The simplicial scheme of the quotient of a variety by an algebraic group consists of schemes. -/
theorem exists_scheme_simplicialScheme [S.IsAlgebraic] (n : SimplexCategory) :
    ∃ Z : Over (Spec (.of k)), LocallyOfFiniteType Z.hom ∧
      Nonempty (S.simplicialScheme ⋙ (evaluation _ _).obj (op n) ≅
        (algSpec (.of k)).rightOp ⋙ yoneda.obj Z) := by
  obtain ⟨G, X, _, _, ⟨_, _⟩, ⟨_, _, _⟩, ⟨P⟩⟩ := (isAlgebraic_iff_exists_schemeAction S).1 ‹_›
  obtain ⟨Z, hZ, φ, hφ⟩ := P.exists_product n.len
  refine ⟨Z, hZ, ⟨NatIso.ofComponents (fun A ↦ Equiv.toIso
    (Equiv.trans
      { toFun y := (fun j ↦ simplexEdge y j.succ, firstVertex y)
        invFun g := orbitSimplex g.2 (Fin.cons 1 g.1)
        left_inv y := ?_
        right_inv g := ?_ } (φ A))) fun f ↦ ?_⟩⟩
  · exact orbitSimplex_eq_iff.2 ⟨one_smul _ _, fun j ↦ by
      cases j using Fin.cases <;> simp⟩
  · obtain ⟨h, h'⟩ := orbitSimplex_eq_iff.1 (rfl : orbitSimplex g.2 (Fin.cons 1 g.1) = _)
    exact Prod.ext (funext fun j ↦ (mul_one _).symm.trans (h' j.succ)) (h.symm.trans (one_smul _ _))
  · ext y
    exact hφ f.hom (fun j ↦ simplexEdge y j.succ) (firstVertex y)

end WebsterWilliamson.QuotientStack
