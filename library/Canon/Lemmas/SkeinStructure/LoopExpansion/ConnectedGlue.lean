/-
Gluing all legs of a diagram into a connected diagram.
-/
import Canon.Lemmas.Jacobi.GlueReach
import Canon.Lemmas.Jacobi.OneLoop.Components
import Canon.Lemmas.Jacobi.WheelingExp

/-!
# Gluing into a connected diagram

Every component of a diagram has a leg, so gluing all its legs into a connected diagram gives a
connected diagram.

## Main results

* `SkeinStructure.LoopExpansion.connected_glueInto`: the glued diagram is connected.
* `SkeinStructure.LoopExpansion.diffOp_mem_connectedSpan`: the operators keep connected diagrams.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.Diagram

/-- A proper gluing of a graph, whose vertices are all joined by edges and glued legs, gives a
connected graph. -/
theorem connected_glue {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) {m : L → L} (hv : G.GlueValid m) (hm : ∀ l, m (m l) = l)
    (hp : G.GlueProper m) (hne : Nonempty (V ⊕ L))
    (hG : ∀ u w, Relation.ReflTransGen
      (fun a b => G.Adj a b ∨ ∃ l, a = Sum.inr l ∧ b = Sum.inr (m l)) u w) :
    (G.glue m hv).Connected := by
  have hfix : ∀ x : HalfEdge V L, ∃ r, legMap m r = r ∧ G.Reach m x r := by
    rintro (a | l)
    · exact ⟨_, rfl, Reach.refl G m _⟩
    · exact (G.glueProper_iff_reach hm).mp hp l
  let at' : ∀ r : HalfEdge V L, legMap m r = r → V ⊕ {l : L // m l = l} :=
    fun r hr => vertexOf (glueRestrict m r hr)
  have hjoin : ∀ a b, ∀ (ha : legMap m a = a) (hb : legMap m b = b), G.Reach m a b →
      (G.glue m hv).Linked (at' a ha) (at' b hb) := by
    intro a b ha hb hr
    by_cases hab : b = a
    · subst hab
      exact Linked.refl _ _
    · have hend := glueEnd_eq_of_reach G hm ha hb hab hr
      have hpair : (G.glue m hv).pair (glueRestrict m a ha) = glueRestrict m b hb := by
        apply glueIncl_injective m
        rw [glueIncl_glue_pair, glueIncl_glueRestrict, hend, glueIncl_glueRestrict]
      have hl := (G.glue m hv).linked_pair (glueRestrict m a ha)
      rwa [hpair] at hl
  let Q : HalfEdge V L → HalfEdge V L → Prop :=
    fun x y => ∀ a b (ha : legMap m a = a) (hb : legMap m b = b),
      G.Reach m x a → G.Reach m y b → (G.glue m hv).Linked (at' a ha) (at' b hb)
  have htrans : ∀ x y z, Q x y → Q y z → Q x z := fun x y z hxy hyz a c ha hc hxa hzc => by
    obtain ⟨b, hb, hyb⟩ := hfix y
    exact (hxy a b ha hb hxa hyb).trans (hyz b c hb hc hyb hzc)
  have hvertex : ∀ x y, vertexOf x = vertexOf y → Q x y := by
    rintro (⟨v, i⟩ | l) (⟨w, j⟩ | l') e a b ha hb hxa hyb
    · obtain rfl : v = w := Sum.inl_injective e
      exact (hjoin (Sum.inl (v, i)) a rfl ha hxa).symm.trans
        (hjoin (Sum.inl (v, j)) b rfl hb hyb)
    · exact absurd e Sum.inl_ne_inr
    · exact absurd e Sum.inr_ne_inl
    · obtain rfl : l = l' := Sum.inr_injective e
      exact hjoin a b ha hb ((hxa.symm hm).trans hyb)
  have hlink : ∀ {u w}, Relation.ReflTransGen
      (fun a b => G.Adj a b ∨ ∃ l, a = Sum.inr l ∧ b = Sum.inr (m l)) u w →
      ∀ x y, vertexOf x = u → vertexOf y = w → Q x y := by
    intro u w huw
    induction huw with
    | refl => exact fun x y hx hy => hvertex x y (hx.trans hy.symm)
    | tail _ hbc ih =>
      rcases hbc with ⟨z, hz, hz'⟩ | ⟨l, hl, hl'⟩
      · exact fun x y hx hy => htrans x (G.pair z) y
          (fun a b ha hb hxa hyb => ih x z hx hz a b ha hb hxa ((reach_pair G m z).trans hyb))
          (hvertex _ _ (hz'.trans hy.symm))
      · exact fun x y hx hy => htrans x (legMap m (Sum.inr l)) y
          (fun a b ha hb hxa hyb => ih x (Sum.inr l) hx hl.symm a b ha hb hxa
            ((reach_legMap G m _).trans hyb))
          (hvertex _ _ (hl'.symm.trans hy.symm))
  have hrepr : ∀ v : V ⊕ L, ∃ x, vertexOf x = v := by
    rintro (v | l)
    exacts [⟨Sum.inl (v, 0), rfl⟩, ⟨Sum.inr l, rfl⟩]
  have key : ∀ u : V ⊕ {l : L // m l = l}, ∃ r, ∃ hr : legMap m r = r, at' r hr = u := by
    rintro (v | l)
    exacts [⟨Sum.inl (v, 0), rfl, rfl⟩, ⟨Sum.inr l.1, congrArg Sum.inr l.2, rfl⟩]
  refine ⟨?_, fun u w => ?_⟩
  · obtain ⟨u⟩ := hne
    obtain ⟨x, -⟩ := hrepr u
    obtain ⟨r, hr, -⟩ := hfix x
    exact ⟨at' r hr⟩
  · obtain ⟨r, hr, rfl⟩ := key u
    obtain ⟨t, ht, rfl⟩ := key w
    exact hlink (hG (vertexOf r) (vertexOf t)) r t rfl rfl r t hr ht (Reach.refl G m r)
      (Reach.refl G m t)

variable {S : Type}

/-- Gluing all legs of a diagram into a connected diagram gives a connected diagram. -/
theorem connected_glueInto (C : TangleDiagram Unit) (D : TangleDiagram S) (φ : C.L ↪ D.L)
    (h : C.GlueAdmissible D φ) (hD : D.graph.Connected) :
    (C.glueInto D φ h).graph.Connected := by
  classical
  obtain ⟨a₀⟩ := hD.1
  refine connected_glue (C.graph.sum D.graph) h.fst (matching_matching φ) h.snd.1
    ⟨Sum.map Sum.inr Sum.inr a₀⟩ fun u w => ?_
  let R := fun a b => (C.graph.sum D.graph).Adj a b ∨
    ∃ l, a = Sum.inr l ∧ b = Sum.inr (matching φ l)
  have hR : ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine Relation.ReflTransGen.head ?_ ih
      rcases hbc with hbc | ⟨l, rfl, rfl⟩
      · exact Or.inl hbc.symm
      · exact Or.inr ⟨_, rfl, by rw [matching_matching]⟩
  have hlift : ∀ {a b}, (C.graph.sum D.graph).Linked a b → Relation.ReflTransGen R a b :=
    fun hab => by
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact ih.tail (Or.inl hbc)
  have hvD : ∀ z : HalfEdge D.V D.L, vertexOf (sumEquiv C.V D.V C.L D.L (Sum.inr z)) =
      Sum.map Sum.inr Sum.inr (vertexOf z) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have hvC : ∀ z : HalfEdge C.V C.L, vertexOf (sumEquiv C.V D.V C.L D.L (Sum.inl z)) =
      Sum.map Sum.inl Sum.inl (vertexOf z) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have hDD : ∀ a, Relation.ReflTransGen R (Sum.map Sum.inr Sum.inr a₀)
      (Sum.map Sum.inr Sum.inr a) := by
    intro a
    have hx : ∀ b : D.V ⊕ D.L, ∃ x : HalfEdge D.V D.L, vertexOf x = b := by
      rintro (v | l)
      exacts [⟨Sum.inl (v, 0), rfl⟩, ⟨Sum.inr l, rfl⟩]
    obtain ⟨x, rfl⟩ := hx a
    obtain ⟨x₀, rfl⟩ := hx a₀
    rw [← hvD, ← hvD]
    exact hlift (Linked.map (fun z => sumEquiv C.V D.V C.L D.L (Sum.inr z))
      (fun z => sum_pair_inr C.graph D.graph z)
      (fun z z' e => by rw [hvD, hvD, e]; exact Linked.refl _ _) (hD.2 _ _) x₀ x rfl rfl)
  have hCl : ∀ l : C.L, Relation.ReflTransGen R (Sum.map Sum.inr Sum.inr a₀)
      (Sum.inr (Sum.inl l)) := fun l =>
    (hDD (Sum.inr (φ l))).tail (Or.inr ⟨Sum.inr (φ l), rfl, by rw [matching_inr_apply]⟩)
  have hall : ∀ u, Relation.ReflTransGen R (Sum.map Sum.inr Sum.inr a₀) u := by
    rintro ((v | v) | (l | l))
    · obtain ⟨l, hl⟩ := C.linked_leg v
      refine (hCl l).trans (hlift ?_)
      exact Linked.map (fun z => sumEquiv C.V D.V C.L D.L (Sum.inl z))
        (fun z => sum_pair_inl C.graph D.graph z)
        (fun z z' e => by rw [hvC, hvC, e]; exact Linked.refl _ _) hl.symm
        (Sum.inr l) (Sum.inl (v, 0)) rfl rfl
    · exact hDD (Sum.inl v)
    · exact hCl l
    · exact hDD (Sum.inr l)
  exact (hR (hall u)).trans (hall w)

open TangleSpace

/-- The operator of a balanced combination of diagrams takes connected diagrams of a degree to
combinations of connected diagrams of that degree. -/
theorem diffOp_mem_connectedSpan {k : Type*} [Field k] [CharZero k] {e d : ℕ} {c : OpenSpace k}
    (hc : c ∈ OpenSpace.balancedPart k e) {x : OpenSpace k}
    (hx : x ∈ OpenSpace.connectedSpan k d) :
    diffOp k () (Or.inl rfl) c x ∈ OpenSpace.connectedSpan k d := by
  have h1 : OpenSpace.connectedSpan k d ≤
      (OpenSpace.connectedSpan k d).comap (diffOp k () (Or.inl rfl) c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, hd, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine OpenSpace.balancedPart_le_comap
      ((diffOp k () (Or.inl rfl)).flip (of k (fun _ : Unit => SiteKind.asterisk) D))
      (OpenSpace.connectedSpan k d) e (fun C hV hL => ?_) hc
    classical
    rw [LinearMap.flip_apply, diffOp_of_of, TangleDiagram.diffOp]
    refine Submodule.sum_mem _ fun φ _ => ?_
    split_ifs with hφ
    · refine Submodule.subset_span ⟨_, connected_glueInto C D φ hφ.2 hD, ?_, rfl⟩
      have hv := TangleDiagram.card_V_glueInto C D φ hφ.2
      have hl := TangleDiagram.card_L_glueInto C D φ hφ.2
      simp only [TangleDiagram.degree] at hd ⊢
      omega
    · exact Submodule.zero_mem _
  exact h1 hx

end SkeinStructure.LoopExpansion

end
