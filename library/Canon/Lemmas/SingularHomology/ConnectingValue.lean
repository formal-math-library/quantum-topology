/-
The connecting map of the Mayer–Vietoris sequence on chains, and the values of cocycles.
-/
import Canon.Lemmas.CWComplex.CellularComparison.Core
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.CyclicCoveringMayerVietoris
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# Cocycles and the connecting map of the Mayer–Vietoris sequence

A class of a space `Y` that is covered by two pieces `A` and `B` is the class of a chain `c - d`
with `c` in `A` and `d` in `B`, and its image under the connecting map is the class of the common
boundary of `c` and `d`.  So a cocycle that vanishes in `B` and on the classes of `A` takes a value
on `y` that depends on the image of `y` under the connecting map alone.

## Main results

* `SingularHomology.IsMayerVietorisSquare.exists_chains`: the connecting map on chains.
* `SingularHomology.IsMayerVietorisSquare.eval_eq_of_δ_eq`: the value of such a cocycle.
-/

open CategoryTheory Limits AlgebraicTopology

namespace AlgebraicTopology

/-- The value of a cocycle on the class of a cycle is its value on the cycle. -/
theorem singularCocycleEval_cycleClass {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : singularCocyclesB ℤ X ℤ n) {x : (singularChainComplexB ℤ X).X n}
    (hx : IsCycle ℤ (singularChainComplexB ℤ X) n x) :
    singularCocycleEval ℤ n φ (cycleClass ℤ (singularChainComplexB ℤ X) n x) =
      singularChainEval ℤ n φ.1 x := by
  rw [cycleClass_of_isCycle ℤ n x hx]
  refine (singularCocycleEval_homologyπ ℤ φ _).trans ?_
  rw [iCycles_moduleCatCyclesIso_inv]

end AlgebraicTopology

namespace SingularHomology.IsMayerVietorisSquare

variable {P A B Y B' Y' : TopCat.{0}} {a : P ⟶ A} {b : P ⟶ B} {ja : A ⟶ Y} {jb : B ⟶ Y}
  {b' : P ⟶ B'} {ja' : A ⟶ Y'} {jb' : B' ⟶ Y'} {n : ℕ}

/-- **The connecting map on chains.**  Every class of the space is the class of a difference `c - d`
of chains of the two pieces, and the connecting map takes it to the class of the boundary of `c`,
which is that of `d`. -/
theorem exists_chains (h : IsMayerVietorisSquare a b ja jb)
    (y : (singularChainComplexB ℤ Y).homology (n + 1)) :
    ∃ (c : (singularChainComplexB ℤ A).X (n + 1)) (d : (singularChainComplexB ℤ B).X (n + 1))
      (p : (singularChainComplexB ℤ P).X n), IsCycle ℤ (singularChainComplexB ℤ P) n p ∧
      ((singularChainMap ℤ a.hom).f n).hom p = ((singularChainComplexB ℤ A).d (n + 1) n).hom c ∧
      ((singularChainMap ℤ b.hom).f n).hom p = ((singularChainComplexB ℤ B).d (n + 1) n).hom d ∧
      cycleClass ℤ (singularChainComplexB ℤ Y) (n + 1)
        (((singularChainMap ℤ ja.hom).f (n + 1)).hom c -
          ((singularChainMap ℤ jb.hom).f (n + 1)).hom d) = y ∧
      (h.δ (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom y =
        cycleClass ℤ (singularChainComplexB ℤ P) n p := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let S := h.isUnionSquare.shortComplex R
  have hS : S.ShortExact := h.isUnionSquare.shortComplex_shortExact R
  obtain ⟨x, hx, hxy⟩ := exists_cycleClass ℤ (K := S.X₃) (n + 1) ((h.smallIso R (n + 1)).inv.hom y)
  have h₁ := hS.map_of_exact (HomologicalComplex.eval _ _ (n + 1))
  have h₂ := hS.map_of_exact (HomologicalComplex.eval _ _ n)
  obtain ⟨l, rfl⟩ := (ModuleCat.epi_iff_surjective (S.g.f (n + 1))).1 h₁.epi_g x
  have h₃ : (S.g.f n).hom ((S.X₂.d (n + 1) n).hom l) = 0 := by
    rw [← (isCycle_succ_iff ℤ n _).1 hx]
    exact congrArg (fun f => f.hom l) (S.g.comm (n + 1) n).symm
  obtain ⟨p, hp⟩ := (ShortComplex.moduleCat_exact_iff _).1 h₂.exact _ h₃
  replace hp : (S.f.f n).hom p = (S.X₂.d (n + 1) n).hom l := hp
  have ea : S.f ≫ biprod.fst = singularChainMap ℤ a.hom := biprod.lift_fst _ _
  have eb : S.f ≫ biprod.snd = singularChainMap ℤ b.hom := biprod.lift_snd _ _
  refine ⟨((biprod.fst : S.X₂ ⟶ singularChainComplexB ℤ A).f (n + 1)).hom l,
    ((biprod.snd : S.X₂ ⟶ singularChainComplexB ℤ B).f (n + 1)).hom l, p,
    isCycle_of_map_eq_d ℤ hS n l p hp, ?_, ?_, ?_, ?_⟩
  · rw [← ea]
    refine (congrArg ((biprod.fst : S.X₂ ⟶ singularChainComplexB ℤ A).f n).hom hp).trans ?_
    exact congrArg (fun f => f.hom l)
      ((biprod.fst : S.X₂ ⟶ singularChainComplexB ℤ A).comm (n + 1) n).symm
  · rw [← eb]
    refine (congrArg ((biprod.snd : S.X₂ ⟶ singularChainComplexB ℤ B).f n).hom hp).trans ?_
    exact congrArg (fun f => f.hom l)
      ((biprod.snd : S.X₂ ⟶ singularChainComplexB ℤ B).comm (n + 1) n).symm
  · have e : biprod.desc (SSet.chainComplexMap (rangeMapLeft ja jb) R)
        (-SSet.chainComplexMap (rangeMapRight ja jb) R) ≫ SSet.chainComplexMap
          (smallSubcomplex Y {Set.range ja.hom, Set.range jb.hom}).ι R =
            biprod.fst ≫ SSet.chainComplexMap (TopCat.toSSet.map ja) R -
              biprod.snd ≫ SSet.chainComplexMap (TopCat.toSSet.map jb) R :=
      biprod.hom_ext' _ _ (by simp [← Functor.map_comp]) (by simp [← Functor.map_comp])
    refine (congrArg (cycleClass ℤ (singularChainComplexB ℤ Y) (n + 1))
      (congrArg (fun f => (f.f (n + 1)).hom l) e).symm).trans ?_
    refine (homologyMap_cycleClass ℤ _ (n + 1) _ hx).symm.trans ?_
    rw [hxy]
    exact congrArg (fun f => f.hom y) (h.smallIso R (n + 1)).inv_hom_id
  · refine Eq.trans ?_ (δ_cycleClass ℤ hS n l p hp)
    rw [hxy]
    rfl

/-- A cocycle that vanishes in the second piece is evaluated on a chain of the first piece. -/
theorem exists_eval_eq (h : IsMayerVietorisSquare a b ja jb) {φ : singularCocyclesB ℤ Y ℤ (n + 1)}
    (hB : singularCochainMap ℤ ℤ (n + 1) jb.hom φ.1 = 0)
    (y : (singularChainComplexB ℤ Y).homology (n + 1)) :
    ∃ (c : (singularChainComplexB ℤ A).X (n + 1)) (p : (singularChainComplexB ℤ P).X n),
      IsCycle ℤ (singularChainComplexB ℤ P) n p ∧
      ((singularChainMap ℤ a.hom).f n).hom p = ((singularChainComplexB ℤ A).d (n + 1) n).hom c ∧
      singularCocycleEval ℤ (n + 1) φ y =
        singularChainEval ℤ (n + 1) (singularCochainMap ℤ ℤ (n + 1) ja.hom φ.1) c ∧
      (h.δ (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom y =
        cycleClass ℤ (singularChainComplexB ℤ P) n p := by
  obtain ⟨c, d, p, hp, hc, hd, rfl, hy⟩ := h.exists_chains y
  refine ⟨c, p, hp, hc, ?_, hy⟩
  have hcd : IsCycle ℤ (singularChainComplexB ℤ Y) (n + 1)
      (((singularChainMap ℤ ja.hom).f (n + 1)).hom c -
        ((singularChainMap ℤ jb.hom).f (n + 1)).hom d) := by
    have e₁ := congrArg (fun f => f.hom c) ((singularChainMap ℤ ja.hom).comm (n + 1) n)
    have e₂ := congrArg (fun f => f.hom d) ((singularChainMap ℤ jb.hom).comm (n + 1) n)
    have e₃ : singularChainMap ℤ a.hom ≫ singularChainMap ℤ ja.hom =
        singularChainMap ℤ b.hom ≫ singularChainMap ℤ jb.hom :=
      (Functor.map_comp _ _ _).symm.trans ((congrArg _ h.w).trans (Functor.map_comp _ _ _))
    have e₄ := congrArg (fun f => (f.f n).hom p) e₃
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at e₁ e₂ e₄
    rw [isCycle_succ_iff, map_sub, e₁, e₂, ← hc, ← hd, e₄, sub_self]
  rw [singularCocycleEval_cycleClass φ hcd, map_sub]
  have e₁ := singularChainEval_singularCochainMap ℤ ja.hom φ.1 c
  have e₂ := singularChainEval_singularCochainMap ℤ jb.hom φ.1 d
  rw [hB, map_zero, LinearMap.zero_apply] at e₂
  exact (congrArg₂ (· - ·) e₁.symm e₂.symm).trans (sub_zero _)

/-- **A cocycle that vanishes in the second piece and on the classes of the first piece** takes a
value that depends on the image under the connecting map alone, also between spaces with the same
first piece and the same intersection. -/
theorem eval_eq_of_δ_eq (h : IsMayerVietorisSquare a b ja jb)
    (h' : IsMayerVietorisSquare a b' ja' jb') {φ : singularCocyclesB ℤ Y ℤ (n + 1)}
    {φ' : singularCocyclesB ℤ Y' ℤ (n + 1)}
    (hB : singularCochainMap ℤ ℤ (n + 1) jb.hom φ.1 = 0)
    (hB' : singularCochainMap ℤ ℤ (n + 1) jb'.hom φ'.1 = 0)
    (hA : singularCochainMap ℤ ℤ (n + 1) ja.hom φ.1 = singularCochainMap ℤ ℤ (n + 1) ja'.hom φ'.1)
    (h0 : singularCocycleEval ℤ (n + 1) (singularCocycleMap ℤ ℤ (n + 1) ja.hom φ) = 0)
    {y : (singularChainComplexB ℤ Y).homology (n + 1)}
    {y' : (singularChainComplexB ℤ Y').homology (n + 1)}
    (hy : (h.δ (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom y =
      (h'.δ (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom y') :
    singularCocycleEval ℤ (n + 1) φ y = singularCocycleEval ℤ (n + 1) φ' y' := by
  obtain ⟨c, p, hp, hc, e, hδ⟩ := h.exists_eval_eq hB y
  obtain ⟨c', p', hp', hc', e', hδ'⟩ := h'.exists_eval_eq hB' y'
  obtain ⟨w, hw⟩ := (cycleClass_eq_cycleClass_iff ℤ n p p' hp hp').1 (hδ.symm.trans (hy.trans hδ'))
  have h₁ := congrArg (fun f => f.hom w) ((singularChainMap ℤ a.hom).comm (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ A) (n + 1)
      (c - c' - ((singularChainMap ℤ a.hom).f (n + 1)).hom w) := by
    rw [isCycle_succ_iff, map_sub, map_sub, ← hc, ← hc', h₁, hw, map_sub, sub_self]
  have h₂ : singularChainEval ℤ (n + 1) (singularCochainMap ℤ ℤ (n + 1) ja.hom φ.1)
      (c - c' - ((singularChainMap ℤ a.hom).f (n + 1)).hom w) = 0 :=
    (singularCocycleEval_cycleClass (singularCocycleMap ℤ ℤ (n + 1) ja.hom φ) hcyc).symm.trans
      (LinearMap.congr_fun h0 _)
  rw [map_sub, map_sub] at h₂
  have ha : singularCochainMap ℤ ℤ (n + 1) a.hom
      (singularCochainMap ℤ ℤ (n + 1) ja.hom φ.1) = 0 := by
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp,
      show ja.hom.comp a.hom = jb.hom.comp b.hom from congrArg TopCat.Hom.hom h.w,
      singularCochainMap_comp, LinearMap.comp_apply, hB, map_zero]
  have h₃ := singularChainEval_singularCochainMap ℤ a.hom
    (singularCochainMap ℤ ℤ (n + 1) ja.hom φ.1) w
  rw [ha, map_zero, LinearMap.zero_apply] at h₃
  rw [e, e', ← hA, ← sub_eq_zero, ← h₂]
  exact (sub_zero _).symm.trans (congrArg (_ - ·) h₃)

end SingularHomology.IsMayerVietorisSquare
