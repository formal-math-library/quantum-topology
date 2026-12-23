import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlagsAt
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.KoszulClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RingDegrees

/-!
# Finiteness of the cohomology of webs

The cohomology of an open web consists of symmetric polynomials, so it is finite in each degree. The
classes of a closed web come from Koszul cycles, so they are finite in each degree, too.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.Grading.finite_piece_of_isOpen`: open webs.
* `WebsterWilliamson.QuotientStack.FlagTheory.KoszulClasses.finite_piece`: closed webs.
-/

open CategoryTheory MvPolynomial Soergel

noncomputable section

universe w

namespace WebsterWilliamson

/-- The polynomials of one degree in finitely many variables of degree `2`. -/
theorem finite_weightedHomogeneousSubmodule_two (R κ : Type) [CommRing R] [Finite κ] (p : ℤ) :
    Module.Finite R (weightedHomogeneousSubmodule R (fun _ : κ ↦ (2 : ℤ)) p) := by
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  have : Finite {d : κ →₀ ℕ | Finsupp.weight (fun _ ↦ (2 : ℤ)) d = p} := by
    refine (Finsupp.finite_of_degree_le (σ := κ) p.toNat).subset fun d hd ↦ ?_
    have h : Finsupp.weight (fun _ ↦ (2 : ℤ)) d = 2 * (d.degree : ℤ) := by
      simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Finset.mul_sum, mul_comm]
    have hd : Finsupp.weight (fun _ ↦ (2 : ℤ)) d = p := hd
    change d.degree ≤ p.toNat
    omega
  exact Module.Finite.of_basis (basisRestrictSupport R _)

/-- Koszul homology is finite in each degree, if the module is. -/
theorem IsKoszulHomology.finite {R : Type*} [CommRing R] [IsNoetherianRing R] {N : ℕ}
    {Y X : Type*} [AddCommGroup Y] [Module R Y] [AddCommGroup X] [Module R X]
    {θ : Fin N → Module.End R Y} {P : ℤ → Submodule R Y} {Q : ℤ → Submodule R X} {l : ℤ}
    {C : Submodule R ((Finset (Fin N) → Y) × X)} (h : IsKoszulHomology θ P Q l C) {p : ℤ}
    [Module.Finite R (P (p - 2 * l))] : Module.Finite R (Q p) := by
  have hP : (koszulChains P l p).FG := Submodule.fg_pi fun B : Finset (Fin N) ↦ by
    split_ifs
    exacts [Module.Finite.iff_fg.1 inferInstance, Submodule.fg_bot]
  have := isNoetherian_of_fg_of_noetherian _ hP
  have : Module.Finite R (koszulCycles θ P l p) :=
    Module.Finite.iff_fg.2 (.of_le_of_isNoetherian inf_le_left)
  obtain ⟨φ, -, hφ, -⟩ := exists_classMap h.eq_zero (h.exists_class p) (h.exists_cycle p)
    (h.zero_mem_iff p)
  exact hφ ▸ inferInstance

namespace QuotientStack.FlagTheory

variable {k R : Type} [CommRing k] [CommRing R] {N : ℕ}

/-- The inverse image is injective, if the strands of some edges of a web are split. -/
theorem injective_pull_fromFlagsAt (T : FlagTheory.{w} k R) {W : Web N} [Finite W.Vertex]
    [Finite W.Edge] (s : Set W.Edge) :
    Function.Injective (T.pull (W.isSmooth_fromFlagsAt s k)) := fun x y hxy ↦ by
  have := Fintype.ofFinite W.Edge
  have h : ((W.flagsAt s).fromFlags.map k).IsSmooth := (W.flagsAt s).isFlag_fromFlags.isSmooth
  have hc : ((W.fromFlagsAt s).map k).comp ((W.flagsAt s).fromFlags.map k) = W.fromFlags.map k :=
    Web.Hom.map_comp _ _
  have key := T.pull_pull_of_eq (W.isSmooth_fromFlagsAt s k) h W.isFlag_fromFlags.isSmooth hc
  exact T.injective_pull W.isFlag_fromFlags
    ((key x).symm.trans ((congrArg (T.pull h) hxy).trans (key y)))

variable [IsNoetherianRing R]

namespace Grading

variable {T : FlagTheory.{w} k R} (G : T.Grading) {S S' : QuotientStack k} {p : ℤ}

/-- If an inverse image is injective, then the target is finite in each degree in which the source
is. -/
theorem finite_piece_of_injective {φ : Map S S'} {hφ : φ.IsSmooth}
    (h : Function.Injective (T.pull hφ)) [Module.Finite R (G.piece S p)] :
    Module.Finite R (G.piece S' p) :=
  Module.Finite.of_injective ((T.pull hφ).restrict fun _ hx ↦ G.pull_mem hφ hx) fun _ _ hxy ↦
    Subtype.ext (h congr(($hxy).1))

variable {W : Web N} [Finite W.Vertex]

/-- The cohomology of an open web is finite in each degree. -/
theorem finite_piece_of_isOpen [Finite W.Edge] [IsDomain R] {u : T.UnitClass}
    (hu : ∀ S, u.one S ∈ G.piece S 0) (hW : W.IsOpen) (p : ℤ) :
    Module.Finite R (G.piece (W.stack k) p) := by
  have := Fintype.ofFinite W.Edge
  have := finite_weightedHomogeneousSubmodule_two R (W.Edge × Fin N) p
  let F : MvPolynomial (W.Edge × Fin N) R →ₗ[R] T.H (W.flags.stack k) :=
    LinearMap.applyₗ (u.one _) ∘ₗ (T.eval W.isFlag_fromFlags.coordinate).toLinearMap
  have hF {f : MvPolynomial (W.Edge × Fin N) R} {q : ℤ}
      (hf : IsWeightedHomogeneous (fun _ ↦ (2 : ℤ)) f q) : F f ∈ G.piece _ q :=
    zero_add q ▸ G.eval_mem _ hf (hu _)
  have key : G.proj _ p ∘ₗ F = F ∘ₗ weightedHomogeneousComponent (fun _ ↦ (2 : ℤ)) p := by
    refine linearMap_ext fun d ↦ LinearMap.ext fun r ↦ ?_
    have hd := isWeightedHomogeneous_monomial (fun _ ↦ (2 : ℤ)) d r rfl
    change G.proj _ p (F (monomial d r)) = F (weightedHomogeneousComponent _ p (monomial d r))
    obtain rfl | hp := eq_or_ne p (Finsupp.weight (fun _ ↦ (2 : ℤ)) d)
    · rw [hd.weightedHomogeneousComponent_same, proj_of_mem (hF hd)]
    · rw [hd.weightedHomogeneousComponent_ne _ hp, map_zero]
      exact Internal.proj_of_mem_ne _ (G.isInternal _) hp (hF hd)
  have h : (G.piece (W.stack k) p).map (T.pull W.isFlag_fromFlags.isSmooth) ≤
      (weightedHomogeneousSubmodule R (fun _ ↦ (2 : ℤ)) p).map F := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨f, -, hf⟩ := u.exists_eval_eq_pull hW y
    refine ⟨_, weightedHomogeneousComponent_mem _ f p, (LinearMap.congr_fun key f).symm.trans ?_⟩
    exact (congrArg (G.proj _ p) hf).trans (proj_of_mem (G.pull_mem _ hy))
  have := isNoetherian_of_fg_of_noetherian _ ((Module.Finite.iff_fg.1 this).map F)
  have := Module.Finite.iff_fg.2 (Submodule.FG.of_le_of_isNoetherian h)
  exact .equiv (Submodule.equivMapOfInjective _ (T.injective_pull W.isFlag_fromFlags) _).symm

end Grading

namespace KoszulClasses

variable {T₀ T : FlagTheory.{w} k R} {G₀ : T₀.Grading} {G : T.Grading} {M : ℕ} {l : ℤ}
  (K : KoszulClasses G₀ G N l) {V W : Web M} [Finite V.Vertex] [Finite V.Edge] [Finite W.Vertex]
  [Finite W.Edge]

include K in
/-- If the strands of some edges of a web are split and then these edges are cut, so that the web
becomes open, then the cohomology of the web is finite in each degree. -/
theorem finite_piece [IsDomain R] {u : T₀.UnitClass} (hu : ∀ S, u.one S ∈ G₀.piece S 0)
    (hV : V.IsOpen) {s : Set W.Edge} {φ : Map ((W.flagsAt s).stack k) (V.stack k)}
    {χ χ' : Fin N → Character (V.stack k)} (h : φ.IsClosing χ χ') (p : ℤ) :
    Module.Finite R (G.piece (W.stack k) p) := by
  have := G₀.finite_piece_of_isOpen hu hV (p - 2 * l)
  have := (K.isKoszulHomology h (hV.isOverOpenWeb k)).finite (p := p)
  exact G.finite_piece_of_injective (T.injective_pull_fromFlagsAt s)

end KoszulClasses

end QuotientStack.FlagTheory

end WebsterWilliamson
