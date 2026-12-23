/-
The trivalent vertices of modules of quantum `sl₂` and the vertices of recoupling theory.
-/
import Canon.Lemmas.Links3.QuantumSl2.ClaspImage
import Canon.Lemmas.Links3.QuantumSl2.DiagramTensor
import Canon.Lemmas.TemperleyLieb.FusionFunctor
import Canon.Published3.QuantumSl2.WeylVertex

/-!
# Trivalent vertices on the tensor powers of the fundamental module

The vertex `V_c → V_a ⊗ V_b` is the restriction of the vertex of recoupling theory, which acts on
the tensor powers of the fundamental module, to the summands `V_c`, `V_a` and `V_b`.

* `Published3.QuantumSl2.weylVertex_comp_i`: the projections onto the summands of the upper legs do
  not change the vertex.
* `Published3.QuantumSl2.weylVertex_comp_weylCovertex`: a vertex followed by a reflected vertex.
-/

namespace Published3.QuantumSl2

open CategoryTheory TemperleyLiebB Recoupling
open CategoryTheory.MonoidalCategory hiding tensorHom tensorHom_comp_tensorHom
open CategoryTheory.Semisimple (tensorPowAddIso)
open _root_.QuantumSl2 (TiltingCat)
open QuantumGroup (qInt)

universe u

variable {k : Type u} [Field k] {q : kˣ} {a b c c' : ℕ}
  {ha : ∀ j : ℕ, 1 ≤ j → j ≤ a → qInt q (j : ℤ) ≠ 0}
  {hb : ∀ j : ℕ, 1 ≤ j → j ≤ b → qInt q (j : ℤ) ≠ 0}
  {hc : ∀ j : ℕ, 1 ≤ j → j ≤ c → qInt q (j : ℤ) ≠ 0}
  {hc' : ∀ j : ℕ, 1 ≤ j → j ≤ c' → qInt q (j : ℤ) ≠ 0}

/-- A combination of diagrams that absorbs the Jones–Wenzl elements on the strands of two legs is
not changed by the projections onto the summands of the two legs. -/
theorem diagramHom_comp_projections {m : ℕ} {x : Diagram m (a + b) →₀ k}
    {f : Diagram a a →₀ k} {g : Diagram b b →₀ k}
    (hf : diagramHom q f = (weylSummand q a ha).r ≫ (weylSummand q a ha).i)
    (hg : diagramHom q g = (weylSummand q b hb).r ≫ (weylSummand q b hb).i)
    (hx : compose (-(q : k) - (q : k)⁻¹) x (tensorLin f g) = x) :
    (diagramHom q x ≫ (tensorPowAddIso (TiltingCat.fundamental q) a b).hom ≫
      ((weylSummand q a ha).r ⊗ₘ (weylSummand q b hb).r)) ≫
        ((weylSummand q a ha).i ⊗ₘ (weylSummand q b hb).i) =
      diagramHom q x ≫ (tensorPowAddIso (TiltingCat.fundamental q) a b).hom := by
  rw [Category.assoc, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, ← hf, ← hg,
    ← diagramHom_tensorLin, ← Category.assoc, ← diagramHom_compose, hx]

/-- The vertex absorbs the Jones–Wenzl elements of its upper legs. -/
theorem vertex_comp_tensorHom {δ : k}
    (hΔa : ∀ j < a, IsUnit ((Polynomial.Chebyshev.S k j).eval δ))
    (hΔb : ∀ j < b, IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    vertex k δ a b c ≫ tensorHom (jonesWenzl k δ a) (jonesWenzl k δ b) = vertex k δ a b c := by
  by_cases h : GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c]
  · have key : ∀ {A B : TLCat k δ} (u : A ⟶ A) (t : A ⟶ B) {w : B ⟶ B}, w ≫ w = w →
        (u ≫ t ≫ w) ≫ w = u ≫ t ≫ w := fun u t w hw => by
      rw [Category.assoc, Category.assoc, hw]
    rw [vertex, dif_pos h]
    exact key _ _ (tensorHom_comp_tensorHom_of_eq (jonesWenzl_mul_self hΔa)
      (jonesWenzl_mul_self hΔb))
  · rw [vertex, dif_neg h]
    exact Limits.zero_comp

/-- The projections of the upper legs do not change the vertex: it takes `V_c`, as a summand of
`V^{⊗c}`, to the summand `V_a ⊗ V_b` of `V^{⊗(a + b)}`. -/
theorem weylVertex_comp_i :
    weylVertex q ha hb hc ≫ ((weylSummand q a ha).i ⊗ₘ (weylSummand q b hb).i) =
      (weylSummand q c hc).i ≫ (diagramFunctor q).map (vertex k _ a b c) ≫
        (tensorPowAddIso (TiltingCat.fundamental q) a b).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (diagramHom_comp_projections diagramHom_jonesWenzl
    diagramHom_jonesWenzl (vertex_comp_tensorHom (isUnit_eval_S ha) (isUnit_eval_S hb))))

/-- A vertex followed by a reflected vertex with the same upper legs is the restriction of the
composite of the vertices of recoupling theory. -/
theorem weylVertex_comp_weylCovertex :
    weylVertex q ha hb hc ≫ weylCovertex q ha hb hc' =
      (weylSummand q c hc).i ≫ (diagramFunctor q).map (vertex k _ a b c ≫ covertex k _ a b c') ≫
        (weylSummand q c' hc').r := by
  have key : ∀ {A B B' C D E : TiltingCat q} (i : A ⟶ B) (F : B ⟶ C) (α : C ≅ D) (G : C ⟶ B')
      (r : B' ⟶ E), (i ≫ F ≫ α.hom) ≫ α.inv ≫ G ≫ r = i ≫ (F ≫ G) ≫ r := fun i F α G r => by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [weylCovertex, ← Category.assoc, weylVertex_comp_i]
  exact (key _ _ _ _ _).trans (congrArg (fun z => (weylSummand q c hc).i ≫ z ≫
    (weylSummand q c' hc').r) ((diagramFunctor q).map_comp _ _).symm)

end Published3.QuantumSl2
