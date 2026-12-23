/-
A product of tangles without closed components has none itself when the colours along the common
end points of the factors are determined by the colours at the ends of the product.
-/
import Canon.Lemmas.Tangle.Coloured.Classes

/-!
# Closed components of a product of tangles

A closed component of a product of two tangles without closed components runs through common end
points of the factors, and it may be coloured apart from all the arcs. So the product has no
closed component when the colours of its ends determine the colours of the common end points.

## Main results

* `TangleB.IsProduct.circles_eq_zero_of_mid_unique`.
* `TangleB.FramedHom.Stacking.noCircles_comp_of_mid_unique`.
-/

open Set

namespace TangleB

variable {a c : ℕ} {S : Type*}

/-- Two functions give the end points of a face the same colours, read from left to right, exactly
when they agree at each of these end points. -/
theorem map_fst_ptWord_eq_iff (T : TangleB a c) (κ κ' : ℝ × ℝ × ℝ → S) (top : Bool) :
    (T.ptWord κ top).map Prod.fst = (T.ptWord κ' top).map Prod.fst ↔
      ∀ e ∈ T.faceEnds top, κ (T.endPoint e) = κ' (T.endPoint e) := by
  unfold ptWord
  rw [List.map_map, List.map_map]
  exact List.map_inj_left

/-- A colouring of a tangle without closed components that is `false` at all its end points is
`false` on the tangle. -/
theorem IsColouring.eq_false_of_faceEnds {T : TangleB a 0} {κ : ℝ × ℝ × ℝ → Bool}
    (h : T.IsColouring κ) (h0 : ∀ top, ∀ e ∈ T.faceEnds top, κ (T.endPoint e) = false) :
    ∀ p ∈ T.carrier, κ p = false := by
  classical
  exact h.eq_false_of_arc_zero fun i => by
    have h1 := h0 _ (i, false) (T.mem_faceEnds_decide (i, false))
    rwa [endPoint_false] at h1

/-- A product of two tangles without closed components has none itself when the colours along
their common end points are determined by the colours at the end points of the product. -/
theorem IsProduct.circles_eq_zero_of_mid_unique {a₁ a₂ : ℕ} {T₁ : TangleB a₁ 0}
    {T₂ : TangleB a₂ 0} {T : TangleB a c} (h : IsProduct T₁ T₂ T)
    (hu : ∀ α γ β β' : List Bool, T₂.Admits α β → T₁.Admits β γ → T₂.Admits α β' →
      T₁.Admits β' γ → β = β') : c = 0 := by
  classical
  by_contra hc
  obtain ⟨j⟩ : Nonempty (Fin c) := ⟨⟨0, Nat.pos_of_ne_zero hc⟩⟩
  have hκ := T.isColouring_decide_mem_range_circle j
  have h0 : T.IsColouring fun _ => false := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  have hface : ∀ top, (T.ptWord (fun p => decide (p ∈ range (T.circle j))) top).map Prod.fst =
      (T.ptWord (fun _ => false) top).map Prod.fst := by
    intro top
    rw [map_fst_ptWord_eq_iff]
    intro e _
    exact decide_eq_false
      (T.notMem_range_circle j (T.endPoint_mem_carrier' e) (T.endPoint_mem_endLines e).2.2.2)
  have hbot := hface false
  have htop := hface true
  rw [h.ptWord_bot, h.ptWord_bot] at hbot
  rw [h.ptWord_top, h.ptWord_top] at htop
  have hmid : (T₂.ptWord (fun p => decide (p ∈ range (T.circle j))) true).map Prod.fst =
      (T₂.ptWord (fun _ => false) true).map Prod.fst :=
    hu _ _ _ _ ⟨_, h.isColouring_lower hκ, hbot, rfl⟩
      ⟨_, h.isColouring_upper hκ, congrArg (List.map Prod.fst)
        (h.ptWord_mid fun p => decide (p ∈ range (T.circle j))), htop⟩
      ⟨_, h.isColouring_lower h0, rfl, rfl⟩
      ⟨_, h.isColouring_upper h0, congrArg (List.map Prod.fst) (h.ptWord_mid fun _ => false), rfl⟩
  have hlow : ∀ p ∈ T₂.carrier, decide (p ∈ range (T.circle j)) = false :=
    (h.isColouring_lower hκ).eq_false_of_faceEnds fun top => by
      cases top
      · exact (map_fst_ptWord_eq_iff _ _ _ _).1 hbot
      · exact (map_fst_ptWord_eq_iff _ _ _ _).1 hmid
  have hup : ∀ p ∈ T₁.carrier, decide (p + (0, 0, T₂.height) ∈ range (T.circle j)) = false :=
    (h.isColouring_upper hκ).eq_false_of_faceEnds fun top => by
      cases top
      · exact (map_fst_ptWord_eq_iff T₁
          (fun p => decide (p + (0, 0, T₂.height) ∈ range (T.circle j))) (fun _ => false) false).1
          ((congrArg (List.map Prod.fst)
            (h.ptWord_mid fun p => decide (p ∈ range (T.circle j)))).trans (hmid.trans
              (congrArg (List.map Prod.fst) (h.ptWord_mid fun _ => false)).symm))
      · exact (map_fst_ptWord_eq_iff _ _ _ _).1 htop
  have hp := T.circle_mem_carrier j 0
  rw [h.carrier_eq] at hp
  rcases hp with hp | ⟨q, hq, e⟩
  · exact absurd (hlow _ hp) (by rw [decide_eq_true (mem_range_self 0)]; decide)
  · have h2 := hup q hq
    rw [decide_eq_false_iff_not] at h2
    exact h2 ⟨0, e.symm⟩

namespace FramedHom

variable {u v w : List Bool}

/-- A composite of two classes without closed components has none itself when the colours on
the middle line are determined by the colours on the outer lines. -/
theorem Stacking.noCircles_comp_of_mid_unique (G : Stacking) {f : FramedHom u v}
    {g : FramedHom v w} (hf : f.NoCircles) (hg : g.NoCircles)
    (hu : ∀ α γ β β' : List Bool, f.Admits α β → g.Admits β γ → f.Admits α β' →
      g.Admits β' γ → β = β') : (G.comp f g).NoCircles := by
  obtain ⟨a₁, c₁, a₂, c₂, a, c, S₀, T₀, U₀, hS, hT, hU, hP⟩ := (G.isComp_iff f g _).2 rfl
  obtain ⟨a', S', hS'⟩ := hf
  obtain ⟨a'', T', hT'⟩ := hg
  obtain ⟨rfl, rfl⟩ := hS'.components hS
  obtain ⟨rfl, rfl⟩ := hT'.components hT
  have hc : c = 0 := hP.1.circles_eq_zero_of_mid_unique fun α γ β β' h1 h2 h3 h4 =>
    hu α γ β β' (hS.admits_iff.2 h1) (hT.admits_iff.2 h2) (hS.admits_iff.2 h3)
      (hT.admits_iff.2 h4)
  subst hc
  exact ⟨a, U₀, hU⟩

end FramedHom

end TangleB
