import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.PullbackTerms
import Canon.Lemmas.StatementNotions.GromovWitten.ConstantFunctions
import Canon.Lemmas.StatementNotions.GromovWitten.SmoothPoint

/-!
# A function with one simple pole outside a connected part of a curve

## Main results

* `StatementNotions.GromovWitten.exists_pole`: if each function on the overlap of two opens that cover
  a curve is a difference of functions on them, there is a function with one simple pole, which
  lies outside a given connected closed part, and with the value zero on that part.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (baseToSections)
open ClassicalLanglands (restrictFun restrictFun_restrictFun)

namespace StatementNotions.GromovWitten

/-- Outside a connected closed part of a curve there is a function with one simple pole. -/
theorem exists_pole {C : Scheme.{0}} (s : C ⟶ Spec (.of ℂ)) [IsProper s] [IsReduced C]
    [ConnectedSpace C] [Nontrivial C] (hdim : topologicalKrullDim C ≤ 1)
    (hsplit : ∀ {V W : C.Opens}, V ⊔ W = ⊤ → ∀ g : Γ(C, V ⊓ W), ∃ (a : Γ(C, V)) (b : Γ(C, W)),
      restrictFun inf_le_left a - restrictFun inf_le_right b = g)
    {Z : Set C} (hZ : IsClosed Z) (hconn : _root_.IsConnected Z) (hne : Z ≠ Set.univ) :
    ∃ (V W : C.Opens) (q : C) (t a : Γ(C, V)) (b : Γ(C, W)), IsAffineOpen V ∧
      Disjoint (V : Set C) Z ∧ q ∈ V ∧ (W : Set C) = {q}ᶜ ∧ V ⊔ W = ⊤ ∧ C.basicOpen t = V ⊓ W ∧
      restrictFun (inf_le_left : V ⊓ W ≤ V) t * (restrictFun inf_le_left a -
        restrictFun (inf_le_right : V ⊓ W ≤ W) b) = 1 ∧
      (∀ z ∈ Z, z ∉ C.basicOpen b) ∧
      ∀ g : Γ(C, V), ∃ (c : ℂ) (h : Γ(C, V)), g = baseToSections s V c + t * h := by
  obtain ⟨V, q, t, hV, hVZ, hqV, hq, ht, -, hcoord⟩ := exists_coordinate s hdim
    (U := ⟨Zᶜ, hZ.isOpen_compl⟩) (Set.nonempty_compl.2 hne)
  let W : C.Opens := ⟨{q}ᶜ, hq.isOpen_compl⟩
  have hZW : Z ⊆ W := fun z hz h ↦ hVZ hqV (Set.mem_singleton_iff.1 h ▸ hz)
  have hVW : V ⊔ W = ⊤ := top_le_iff.1 fun x _ ↦ by
    rcases eq_or_ne x q with rfl | hx
    exacts [.inl hqV, .inr hx]
  have ht' : C.basicOpen t = V ⊓ W := Opens.ext ht
  have hu : IsUnit (restrictFun (inf_le_left : V ⊓ W ≤ V) t) := by
    rw [← restrictFun_restrictFun (C.basicOpen_le t) ht'.ge t]
    exact (C.toRingedSpace.isUnit_res_basicOpen t).map (restrictFun ht'.ge)
  obtain ⟨g, hg⟩ := hu.exists_right_inv
  obtain ⟨a, b, hab⟩ := hsplit hVW g
  obtain ⟨c, hc⟩ := exists_forall_notMem_basicOpen s hZ hconn hZW b
  refine ⟨V, W, q, t, a - baseToSections s V c, b - baseToSections s W c, hV,
    Set.disjoint_left.2 hVZ, hqV, rfl, hVW, ht', ?_, hc, fun g ↦ ?_⟩
  · rw [map_sub, map_sub, show restrictFun inf_le_left (baseToSections s V c) =
        restrictFun inf_le_right (baseToSections s W c) from
      (Scheme.Modules.baseToSections_res s _ c).trans
        (Scheme.Modules.baseToSections_res s _ c).symm, sub_sub_sub_cancel_right, hab, hg]
  · obtain ⟨c, h, hg⟩ := hcoord g
    exact ⟨c, h, by rw [hg, Scheme.Modules.baseToSections_eq_appLE]⟩

end StatementNotions.GromovWitten

end
