/-
The coloured invariants of two words that close to the same link with different framings.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.PLMarkov.Assembly
import Canon.Lemmas.ReshetikhinTuraev.SlotTrace
import Canon.Lemmas.TensorCat.TwistScalar

/-!
# Changing the framings of a coloured closed braid

Two braid words whose closures are the same link have labelled braids related by Markov's moves.  So
their coloured invariants differ by the twists of the colours, to the powers by which the framings
of the components differ.

## Main results

* `Braid.IsFramedClosure.lMarkovEquiv`: two words that close to the same link.
* `ReshetikhinTuraev.colouredTrace_of_isFramedClosure`: a change of the framings.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped Manifold ContDiff

namespace Braid

open ReshetikhinTuraev

variable {n n' m : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
  {L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {e : Fin m → Component w} {e' : Fin m → Component w'}

/-- The names of the components of a framed closure as a bijection. -/
def IsFramedClosure.equiv (h : IsFramedClosure w L e) : Fin m ≃ Component w :=
  Equiv.ofBijective e h.bijective

/-- The slots of a word labelled by the components of a framed closure of the word. -/
def IsFramedClosure.label (h : IsFramedClosure w L e) (a : Fin n) : Fin m :=
  h.equiv.symm (Component.mk w a)

/-- The labels are constant along the strands. -/
theorem IsFramedClosure.label_strandPerm (h : IsFramedClosure w L e) (a : Fin n) :
    h.label (strandPerm w a) = h.label a := by
  rw [label, Component.mk_strandPerm, label]

/-- The framing of a component is the signed number of the crossings of its label with itself. -/
theorem IsFramedClosure.weightedExponent_label (h : IsFramedClosure w L e) (c : Fin m) :
    weightedExponent (fun x y => if x = c ∧ y = c then 1 else 0) w h.label = L.framing c := by
  obtain ⟨f, L₀, hcb, -, he, hfr⟩ := id h
  rw [hfr c, he c, linkingMatrix_self_eq_weightedExponent hcb.1 h.label_strandPerm
    (fun d => by rw [label, ← he d]; exact h.equiv.symm_apply_apply d) c]

/-- Two words that close to the same link have labelled braids related by Markov's moves. -/
theorem IsFramedClosure.lMarkovEquiv (h : IsFramedClosure w L e) (h' : IsFramedClosure w' L' e')
    (hL : L.toLink.IsotopicB L'.toLink) :
    LMarkovEquiv (⟨n, BraidGroup.mk n (FreeGroup.mk w), h.label⟩ :
        (n : ℕ) × BraidGroup n × (Fin n → Fin m))
      ⟨n', BraidGroup.mk n' (FreeGroup.mk w'), h'.label⟩ := by
  obtain ⟨f, L₀, hcb, hL₀, he, -⟩ := id h
  obtain ⟨f', L₀', hcb', hL₀', he', -⟩ := id h'
  exact lMarkovEquiv_of_isotopic_closedBraids hcb hcb'
    (Knot.Link.isotopic_of_isotopic_toSphere ((hL₀.symm.trans hL).trans hL₀'))
    h.label_strandPerm (fun d => by rw [label, ← he d]; exact h.equiv.symm_apply_apply d)
    h'.label_strandPerm (fun d => by rw [label, ← he' d]; exact h'.equiv.symm_apply_apply d)

end Braid

namespace ReshetikhinTuraev

open Braid braidClosureValue

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {J : Type*} (V : J → C) [HasBiproduct V]

/-- **A change of the framings.** If two words close to the same link, with the framings of `L`
and of `L'`, then their coloured invariants differ by the twists of the colours, to the powers by
which the framings of the components differ. -/
theorem colouredTrace_of_isFramedClosure (hθ : IsRibbon θ)
    (hV : ∀ j, Function.Bijective (algebraMap k (End (V j)))) {n n' m : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} {e' : Fin m → Component w'} (h : IsFramedClosure w L e)
    (h' : IsFramedClosure w' L' e') (hL : L.toLink.IsotopicB L'.toLink) (col : Fin m → J) :
    colouredTrace θ V w' (col ∘ h'.equiv.symm) =
      (∏ c, twistScalar k θ (V (col c)) ^ (L'.framing c - L.framing c)) •
        colouredTrace θ V w (col ∘ h.equiv.symm) := by
  have hte : ∀ j, θ.hom.app (⨁ V) ≫ biproduct.π V j ≫ biproduct.ι V j =
      twistScalar k θ (V j) • biproduct.π V j ≫ biproduct.ι V j := fun j => by
    have hn : biproduct.π V j ≫ θ.hom.app (V j) = θ.hom.app (⨁ V) ≫ biproduct.π V j :=
      θ.hom.naturality (biproduct.π V j)
    rw [← Category.assoc, ← hn, ← twistScalar_smul_id k θ (hV j), Linear.comp_smul,
      Category.comp_id, Linear.smul_comp]
  have key := labelledTrace_eq_of_lMarkovEquiv (k := k) hθ
    (e := fun c => biproduct.π V (col c) ≫ biproduct.ι V (col c))
    (t := fun c => twistScalar k θ (V (col c))) (fun c => twistScalar_ne_zero k θ (hV _))
    (fun c => by simp) (fun c => hte _) w w' h.label h'.label h.label_strandPerm
    (h.lMarkovEquiv h' hL)
  simp only [labelledTrace, h.weightedExponent_label, h'.weightedExponent_label] at key
  have ht : ∀ c, twistScalar k θ (V (col c)) ≠ 0 := fun c => twistScalar_ne_zero k θ (hV _)
  have h1 : (∏ c, twistScalar k θ (V (col c)) ^ L'.framing c) *
      ∏ c, twistScalar k θ (V (col c)) ^ (-L'.framing c) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun c _ => by rw [← zpow_add₀ (ht c), add_neg_cancel, zpow_zero]
  have h2 : ∏ c, twistScalar k θ (V (col c)) ^ (L'.framing c - L.framing c) =
      (∏ c, twistScalar k θ (V (col c)) ^ L'.framing c) *
        ∏ c, twistScalar k θ (V (col c)) ^ (-L.framing c) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ => by rw [sub_eq_add_neg, zpow_add₀ (ht c)]
  rw [h2, mul_smul]
  refine Eq.trans ?_ (congrArg _ key.symm)
  rw [smul_smul, h1, one_smul]
  rfl

end ReshetikhinTuraev

end
