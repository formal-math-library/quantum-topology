import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# An order over the interval with a least and a greatest object in the first fibre

The order `0 < 1 < 2` over `0 < 1` by `0, 1 ↦ 0` and `2 ↦ 1`.  The edge from the least element
`0` to `2` is coCartesian and is not Cartesian, as `1` lies between.

## Main results

* `InfinityCat.LeastLift.isCoCartesianEdge_edge`, `InfinityCat.LeastLift.not_isCartesianEdge`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.LeastLift

/-- The monotone map of the orders. -/
def functor : Fin 3 ⥤ Fin 2 :=
  Monotone.functor (f := Fin.predAbove 0) (Fin.predAbove_right_monotone _)

/-- The map of nerves. -/
abbrev proj : nerve (Fin 3) ⟶ nerve (Fin 2) :=
  nerveMap functor

/-- The edge `0 ≤ 1` of the base. -/
def base : Edge (X := nerve (Fin 2)) (nerveEquiv.symm (0 : Fin 2)) (nerveEquiv.symm (1 : Fin 2)) :=
  nerve.edgeMk (homOfLE (Fin.zero_le 1))

/-- The least element over `0`. -/
def least : (fibre proj (nerveEquiv.symm (0 : Fin 2)) : SSet.{0}) _⦋0⦌ :=
  ⟨nerveEquiv.symm 0, (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩

/-- The element over `1`. -/
def top : (fibre proj (nerveEquiv.symm (1 : Fin 2)) : SSet.{0}) _⦋0⦌ :=
  ⟨nerveEquiv.symm 2, (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩

/-- The edge from the least element to the element over `1`. -/
def edge : (nerve (Fin 3)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (Fin.zero_le (2 : Fin 3)))

theorem isCoCartesianEdge_edge : IsCoCartesianEdge proj edge := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff functor _).2 fun z _ w _ => ?_
  have hz : (2 : Fin 3) ≤ z :=
    (by decide : ∀ z : Fin 3, Fin.predAbove 0 2 ≤ Fin.predAbove (0 : Fin 2) z → 2 ≤ z) z (leOfHom w)
  exact ⟨homOfLE hz, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩

/-- No edge from the least element to `2` over the edge of the base is Cartesian. -/
theorem not_isCartesianEdge {e : (nerve (Fin 3)) _⦋1⦌} (h₁ : (nerve (Fin 3)).δ 1 e = least.1)
    (h₀ : (nerve (Fin 3)).δ 0 e = top.1) : ¬ SSet.IsCartesianEdge proj e := by
  intro he
  let g : (nerve (Fin 3)) _⦋1⦌ :=
    ComposableArrows.mk₁ (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
  have e₀ : e.obj 0 = 0 := congrArg (fun s : ComposableArrows (Fin 3) 0 => s.obj 0) h₁
  have e₁ : e.obj 1 = 2 := congrArg (fun s : ComposableArrows (Fin 3) 0 => s.obj 0) h₀
  have hpe : proj.app _ g = proj.app _ e := by
    refine ComposableArrows.ext₁ ?_ ?_ (Subsingleton.elim _ _)
    · change Fin.predAbove 0 1 = Fin.predAbove 0 (e.obj 0)
      rw [e₀]
      decide
    · change Fin.predAbove 0 2 = Fin.predAbove 0 (e.obj 1)
      rw [e₁]
  obtain ⟨σ', hσ'₀, hσ'₁, -⟩ := IsCartesianEdge.exists_two_simplex he g
    (h₀.symm ▸ ComposableArrows.ext₀ rfl) ((nerve (Fin 2)).σ 0 (proj.app _ e))
    (δ_comp_σ_self_apply 0 _) ((δ_comp_σ_succ_apply 0 _).trans hpe.symm)
  have h01 : σ'.obj 0 ≤ σ'.obj 1 := leOfHom (σ'.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)))
  have a : σ'.obj 0 = 1 := congrArg (fun s : ComposableArrows (Fin 3) 1 => s.obj 0) hσ'₁
  have b : σ'.obj 1 = 0 :=
    (congrArg (fun s : ComposableArrows (Fin 3) 1 => s.obj 0) hσ'₀).trans e₀
  rw [a, b] at h01
  exact absurd h01 (by decide)

end InfinityCat.LeastLift
