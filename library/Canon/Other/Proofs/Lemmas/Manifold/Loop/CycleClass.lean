import Canon.Other.Proofs.Lemmas.Topology.PathCharacter
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure

/-!
# Cycle classes of loops

The class in first singular homology of a loop is unchanged by conjugation with a path and natural
in the space, and it determines the value of every character of paths in a commutative group.

## Main results

* `Canon.loopCycleClass_eq_of_conj`: loops with conjugate classes in the abelianised fundamental
  group have one cycle class;
* `Canon.singularHomologyMap_loopCycleClass`: naturality;
* `Canon.IsPathCharacter.value_eq_of_loopCycleClass_eq`: loops with one cycle class have one value.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

/-- Conjugation by a path does not change the cycle class of a loop. -/
theorem loopCycleClass_conj (γ : Path x y) (p : Path x x) :
    loopCycleClass ((γ.symm.trans p).trans γ) = loopCycleClass p := by
  refine EulerChain.homologyClassHom_injective ?_
  rw [homologyClassHom_loopCycleClass, homologyClassHom_loopCycleClass, Hurewicz.pathClass_trans,
    Hurewicz.pathClass_trans, Hurewicz.pathClass_symm]
  abel

/-- If conjugation by a path carries the abelianised class of `p` to that of `q`, then the loops
have one cycle class. -/
theorem loopCycleClass_eq_of_conj {p : Path x x} {q : Path y y}
    (h : ∃ γ : Path x y, abelianizedClass (FundamentalGroup.fromPath ⟦(γ.symm.trans p).trans γ⟧) =
      abelianizedClass (FundamentalGroup.fromPath ⟦q⟧)) :
    loopCycleClass p = loopCycleClass q := by
  obtain ⟨γ, hγ⟩ := h
  exact (loopCycleClass_conj γ p).symm.trans (congrArg (hurewiczHom y) hγ)

/-- A map takes the cycle class of a loop to that of its image. -/
theorem singularHomologyMap_loopCycleClass (f : C(X, Y)) (p : Path x x) :
    singularHomologyMap 1 f (loopCycleClass p) = loopCycleClass (p.map f.continuous) := by
  have h := Hurewicz.toHomology_naturality (x₀ := x) f
    (abelianizedClass (FundamentalGroup.fromPath ⟦p⟧))
  change singularHomologyMap 1 f ((Hurewicz.toHomology x).hom.toAddMonoidHom _) =
    (Hurewicz.toHomology (f x)).hom.toAddMonoidHom _ at h
  rw [← hurewiczHom_eq_toHomology, ← hurewiczHom_eq_toHomology] at h
  exact h

namespace IsPathCharacter

variable {G : Type} [CommGroup G] {Φ : ∀ {a b : X}, Quotient a b → G}

/-- A value of paths in a commutative group, on a map of the standard 1-simplex. -/
def simplexValue (Φ : ∀ {a b : X}, Quotient a b → G) (f : C(stdSimplex ℝ (Fin 2), X)) : G :=
  Φ (mk (⟨f.comp (stdSimplexHomeomorphUnitInterval.symm : C(I, stdSimplex ℝ (Fin 2))), rfl, rfl⟩ :
    Path _ _))

/-- The homomorphism on 1-chains that a value of paths gives. -/
def chainValue (Φ : ∀ {a b : X}, Quotient a b → G) :
    (singularChainComplex X).X 1 ⟶ ModuleCat.of ℤ (Additive G) :=
  Sigma.desc fun τ => Hurewicz.elementHom
    (Additive.ofMul (simplexValue @Φ ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋1⦌) τ)))

lemma chainValue_chain (f : C(stdSimplex ℝ (Fin 2), X)) :
    (chainValue @Φ).hom (Hurewicz.chain f) = Additive.ofMul (simplexValue @Φ f) := by
  have e : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      (Hurewicz.simplex f) ≫ chainValue @Φ = _ := Sigma.ι_desc _ _
  have h := (congrArg (fun g => g.hom (1 : ℤ)) e).trans (Hurewicz.elementHom_one _)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  refine h.trans ?_
  simp only [Hurewicz.simplex]
  rw [Equiv.apply_symm_apply]
  rfl

lemma simplexValue_face (f : C(stdSimplex ℝ (Fin 3), X)) (i : Fin 3) :
    simplexValue @Φ (f.comp (Hurewicz.face i)) = Φ (mk ((Hurewicz.edge i).map f.continuous)) :=
  pathValue_congr (Φ := Φ) _ _ fun _ => rfl

lemma value_of_simplyConnected (hΦ : IsPathCharacter Φ) {T : Type} [TopologicalSpace T]
    [SimplyConnectedSpace T] (g : C(T, X)) {a b c : T} (u : Path a b) (v : Path b c)
    (w : Path a c) :
    Φ (mk (w.map g.continuous)) = Φ (mk (u.map g.continuous)) * Φ (mk (v.map g.continuous)) := by
  rw [← hΦ.value_trans, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
  exact congrArg Φ (Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic w (u.trans v)).map g))

lemma d_chainValue (hΦ : IsPathCharacter Φ) :
    (singularChainComplex X).d 2 1 ≫ chainValue @Φ = 0 := by
  refine SSet.chainComplex_hom_ext fun τ => ?_
  obtain ⟨f, rfl⟩ : ∃ f : C(stdSimplex ℝ (Fin 3), X), Hurewicz.simplex f = τ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋2⦌)).symm.surjective τ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  show (chainValue @Φ).hom (((singularChainComplex X).d (1 + 1) 1).hom (Hurewicz.chain f)) = 0
  rw [Hurewicz.d_chain, map_sum, Fin.sum_univ_three]
  simp only [map_zsmul, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
    neg_smul, even_two.neg_one_pow]
  erw [chainValue_chain, chainValue_chain, chainValue_chain, simplexValue_face, simplexValue_face,
    simplexValue_face]
  have h := hΦ.value_of_simplyConnected f (Hurewicz.edge 2) (Hurewicz.edge 0) (Hurewicz.edge 1)
  have key : ∀ a b c : Additive G, c = b + a → a + -c + b = 0 := fun a b c hc => by
    subst hc; abel
  exact key _ _ _ (congrArg Additive.ofMul h)

/-- Loops with one cycle class have equal values. -/
theorem value_eq_of_loopCycleClass_eq (hΦ : IsPathCharacter Φ) {p : Path x x} {q : Path y y}
    (h : loopCycleClass p = loopCycleClass q) : Φ (mk p) = Φ (mk q) := by
  let D := (singularChainComplex X).descOpcycles (chainValue @Φ) 2 (ComplexShape.prev_eq' _ rfl)
    (d_chainValue hΦ)
  have key : ∀ {z : X} (r : Path z z),
      D.hom (EulerChain.homologyClassHom (loopCycleClass r)) = Additive.ofMul (Φ (mk r)) := by
    intro z r
    rw [homologyClassHom_loopCycleClass]
    refine ((congrArg (fun g => g.hom (Hurewicz.chain (Hurewicz.pathSimplex r)))
      ((singularChainComplex X).p_descOpcycles (chainValue @Φ) 2 (ComplexShape.prev_eq' _ rfl)
        (d_chainValue hΦ))).trans (chainValue_chain _)).trans
      (congrArg Additive.ofMul (pathValue_congr (Φ := Φ) _ _ fun t => ?_))
    simp [Hurewicz.pathSimplex]
    rfl
  exact Additive.ofMul.injective ((key p).symm.trans ((congrArg _ (congrArg _ h)).trans (key q)))

end IsPathCharacter

end Canon

end
