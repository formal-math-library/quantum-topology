/-
The values of the cocycle of a bounding pair on the loops of the boundary copies.
-/
import Canon.Lemmas.CassonGordon.Twisted.CycleFinite
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Restriction

/-!
# The cocycle of a bounding pair on loops

On the loops of a boundary copy the second component of the cocycle of a bounding pair is the
degree, and the first, read in a larger cyclic group, is any cocycle of a filling of the surgery
that reads the character on the cycles of the complement of the lift.

## Main results

* `FarTopology.CG.snd_apply_loop_eq`, `FarTopology.CG.fst_apply_loop_eq`.
* `FarTopology.CG.linearCombination_eq_of_homotopic`: homotopic maps read alike.
-/

open CategoryTheory AlgebraicTopology SingularSimplex Metric SingularHomology
open Knot.IsZeroSurgeryOfLift Knot.CassonGordon
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.CG

variable {M N W : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace W]
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {m : ℕ}
  {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m}
  {d : integralH1 N →+ ℤ} {i : C(↥((p ⁻¹' K.carrier)ᶜ), M)} {g : C(N, W)}
  {a : singularCochain W (ZMod m × ℤ) 1}

/-- A homomorphism of coefficients applied to a linear combination. -/
theorem linearCombination_comp_hom {X G H : Type} [TopologicalSpace X] [AddCommGroup G]
    [AddCommGroup H] (h : G →+ H) (φ : singularCochain X G 1) (c : singularChain X 1) :
    Finsupp.linearCombination ℤ (fun σ => h (φ σ)) c =
      h (Finsupp.linearCombination ℤ φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single e k => simp

/-- **The degree on loops.** -/
theorem snd_apply_loop_eq (hf : Function.Surjective (integralH1.map f))
    (ha : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1)
    (h : Knot.IsCassonGordonBoundingPair.IsRestriction χ d i f g a) {x : N} (γ : Path x x) :
    (a (singularSimplexMap 1 g (ofPath γ))).2 = d (chainClass (Finsupp.single (ofPath γ) 1)) := by
  obtain ⟨φ, hφ, hφd⟩ := exists_cocycle_chainClass d
  have key := linearCombination_comp_eq hf
    (comp_mem_singularCocycles ha (AddMonoidHom.snd (ZMod m) ℤ)) hφ (g := g)
    (i := ContinuousMap.id N) (fun c hc => by
      rw [linearCombination_comp_hom (AddMonoidHom.snd (ZMod m) ℤ), h c hc, ContinuousMap.id_comp,
        hφd (chainImage f c)
          ((singularChainBoundary_singularChainPush 1 f c).trans (by rw [hc, map_zero]))]
      rfl) (singularChainBoundary_ofPath γ)
  rw [hφd (chainImage (ContinuousMap.id N) (Finsupp.single (ofPath γ) 1))
      ((singularChainBoundary_singularChainPush 1 (ContinuousMap.id N) _).trans
        (by rw [singularChainBoundary_ofPath γ, map_zero])),
    ← map_chainClass_eq _ (singularChainBoundary_ofPath γ), integralH1.map_id] at key
  refine Eq.trans ?_ key
  rw [chainImage, Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
  rfl

/-- **The character on loops.** -/
theorem fst_apply_loop_eq (hf : Function.Surjective (integralH1.map f))
    (ha : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1)
    (h : Knot.IsCassonGordonBoundingPair.IsRestriction χ d i f g a) {G P : Type} [AddCommGroup G]
    [TopologicalSpace P] (e : ZMod m →+ G) {b : singularCochain P G 1}
    (hb : b ∈ singularCocyclesB ℤ P G 1) {iN : C(N, P)}
    (hbχ : ∀ c : singularChain ↥((p ⁻¹' K.carrier)ᶜ) 1, singularChainBoundary _ 1 c = 0 →
      Finsupp.linearCombination ℤ b (chainImage (iN.comp f) c) =
        e (χ (chainClass (chainImage i c)))) {x : N} (γ : Path x x) :
    e (a (singularSimplexMap 1 g (ofPath γ))).1 = b (singularSimplexMap 1 iN (ofPath γ)) := by
  have key := linearCombination_comp_eq hf
    (comp_mem_singularCocycles ha (e.comp (AddMonoidHom.fst (ZMod m) ℤ))) hb
    (g := g) (i := iN) (fun c hc => by
      rw [linearCombination_comp_hom (e.comp (AddMonoidHom.fst (ZMod m) ℤ)), h c hc, hbχ c hc]
      rfl) (singularChainBoundary_ofPath γ)
  simp only [chainImage, Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
    at key
  exact key

/-- **Homotopic maps read a cocycle alike on cycles.** -/
theorem linearCombination_eq_of_homotopic {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup G] {b : singularCochain Y G 1} (hb : b ∈ singularCocyclesB ℤ Y G 1)
    {u v : C(X, Y)} (h : u.Homotopic v) {c : singularChain X 1}
    (hc : singularChainBoundary X 1 c = 0) :
    Finsupp.linearCombination ℤ b (chainImage u c) =
      Finsupp.linearCombination ℤ b (chainImage v c) := by
  obtain ⟨β, hβ⟩ := exists_hom_chainClass hb
  have hp : ∀ φ : C(X, Y), singularChainBoundary Y 1 (chainImage φ c) = 0 := fun φ =>
    (singularChainBoundary_singularChainPush 1 φ c).trans (by rw [hc, map_zero])
  rw [← hβ _ (hp u), ← hβ _ (hp v), ← map_chainClass_eq u hc, ← map_chainClass_eq v hc,
    integralH1.map_eq_of_homotopic h]

end FarTopology.CG
