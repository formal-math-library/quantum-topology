/-
Dots pass through braids and born annuli.
-/
import Canon.Models.StatementNotions.DotSlide.Slide
import Canon.Models.StatementNotions.Shapes.DotMaps
import Canon.Models.StatementNotions.Shapes.LayerDiagrams
import Canon.Models.StatementNotions.Shapes.Moves

/-!
# Sandwiches

A layer of constant strands gives the identity.  A layer between two of them carries a dot of the
inner one to every dot of the outer one that lies on the same sheet of the composite.

## Main results

* `Lasagna.Shape.exists_sheet`: sheets over sets of pairs.
* `Lasagna.Theory.dotMap_eq_of_slide`: a dot slides.
* `Lasagna.Theory.totalMap_comp_dotMap`: dots pass through a layer.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {R : Type} [CommRing R] {N : ℕ} {k k' : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **A sheet over a set of pairs** strictly inside the shell is connected interior points. -/
theorem Shape.exists_sheet {K K' : SphereLink} {D : Diagram (fun _ : Unit => K) K'} {r : ℝ}
    (hr : 0 < r) (hb : ∀ x, (D.ball ()).toFun x = r • x) {S : Shape m}
    (hS : D.surface.HasShape T S) {i : Fin m} {P : Set (ℝ × ℂ)} (hP : IsPreconnected P)
    (hPS : ∀ p ∈ P, (∃ v, (i, p, v) ∈ S) ∧ p.1 ∈ Ioo r 1) :
    IsPreconnected ((fun q : (ℝ × ℂ) × ℝ => shellMap T i (q.1.1, q.2, q.1.2)) '' (P ×ˢ univ)) ∧
      (fun q : (ℝ × ℂ) × ℝ => shellMap T i (q.1.1, q.2, q.1.2)) '' (P ×ˢ univ) ⊆
        D.surface.carrier \ D.surface.boundary := by
  refine ⟨(hP.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_), ?_⟩
  · exact (contDiff_shellMap T i).continuous.comp
      (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))
  rintro _ ⟨⟨p, t⟩, ⟨hp, -⟩, rfl⟩
  obtain ⟨⟨v, hv⟩, hρ⟩ := hPS p hp
  refine ⟨hS.carrier_eq.superset ⟨i, p, v, hv, t, rfl⟩, fun hbd => ?_⟩
  have hn : ‖shellMap T i (p.1, t, p.2)‖ = p.1 := by
    rw [shellMap, norm_smul, BraidShell.norm_chart, mul_one, Real.norm_eq_abs,
      abs_of_pos (hr.trans hρ.1)]
  rw [D.boundary_eq'] at hbd
  rcases hbd with ⟨q, -, e⟩ | hbd
  · have := hn.symm.trans (congrArg norm e.symm)
    rw [show ‖Ball.standard.sphereMap q‖ = 1 from norm_eq_of_mem_sphere q] at this
    linarith [hρ.2]
  · obtain ⟨⟨⟩, q, -, e⟩ := mem_iUnion.1 hbd
    have := hn.symm.trans (congrArg norm e.symm)
    rw [show (D.ball ()).sphereMap q = r • (q : E4) from hb q, norm_smul, norm_eq_of_mem_sphere,
      mul_one, Real.norm_eq_abs, abs_of_pos hr] at this
    linarith [hρ.1]

/-- **A dot slides.** -/
theorem Theory.dotMap_eq_of_slide (A : Theory.{0} R N) {K K' : SphereLink}
    {D : Diagram (fun _ : Unit => K) K'}
    {F F' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K'}
    (h : D.IsDottedOn F) (h' : D.IsDottedOn F') {Z : Set E4} (hZ : IsPreconnected Z)
    (hZS : Z ⊆ D.surface.carrier \ D.surface.boundary) (hF : (F.ball none).toFun 0 ∈ Z)
    (hF' : (F'.ball none).toFun 0 ∈ Z) {p : ℤ × ℤ} (x : A.space roundUnknot p) :
    A.dotMap F' x = A.dotMap F x := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.dotMap_of]
  exact A.of_evaluate_eq_of_slide h h' hZ hZS hF hF' (fun b : Option Unit => b.elim p fun _ => d)
    fun b => match b with
      | none => x
      | some () => v

/-- **Dots pass through a layer.**  Of two dots on the layers of constant strands inside and
outside of a layer `B`, whose centres lie in one connected set of interior points of the composite
of the three, the first before `B` and the second after it give one map. -/
theorem Theory.totalMap_comp_dotMap (A : Theory.{0} R N) {S : Shape m}
    {I₁ : Diagram (fun _ : Unit => cable T k) (cable T k)}
    {B : Diagram (fun _ : Unit => cable T k) (cable T k')}
    {I₂ : Diagram (fun _ : Unit => cable T k') (cable T k')}
    {B₁ B₂ Y : Diagram (fun _ : Unit => cable T k) (cable T k')}
    (hI₁ : ∀ x, (I₁.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (sI₁ : I₁.surface.HasShape T (Shape.strands k (Shape.constPath k) (Icc (1 / 2) 1)))
    (hI₂ : ∀ x, (I₂.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (sI₂ : I₂.surface.HasShape T (Shape.strands k' (Shape.constPath k') (Icc (1 / 2) 1)))
    (hB : ∀ x, (B.ball ()).toFun x = (1 / 2 : ℝ) • x) (sB : B.surface.HasShape T S)
    (hB₁ : ∀ x, (B₁.ball ()).toFun x = (1 / 4 : ℝ) • x)
    (sB₁ : B₁.surface.HasShape T
      (S ∪ Shape.scale (1 / 2) (Shape.strands k (Shape.constPath k) (Icc (1 / 2) 1))))
    (hB₂ : ∀ x, (B₂.ball ()).toFun x = (1 / 4 : ℝ) • x)
    (sB₂ : B₂.surface.HasShape T
      (Shape.strands k' (Shape.constPath k') (Icc (1 / 2) 1) ∪ Shape.scale (1 / 2) S))
    (hY : ∀ x, (Y.ball ()).toFun x = (1 / 8 : ℝ) • x)
    (sY : Y.surface.HasShape T (Shape.strands k' (Shape.constPath k') (Icc (1 / 2) 1) ∪
      (Shape.scale (1 / 2) S ∪
        Shape.scale (1 / 4) (Shape.strands k (Shape.constPath k) (Icc (1 / 2) 1)))))
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k) (cable T k)}
    (hF : I₁.IsDottedOn F)
    {F' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k') (cable T k')}
    (hF' : I₂.IsDottedOn F') {Z : Set E4} (hZ : IsPreconnected Z)
    (hZS : Z ⊆ Y.surface.carrier \ Y.surface.boundary)
    (hc : (1 / 4 : ℝ) • (F.ball none).toFun 0 ∈ Z) (hc' : (F'.ball none).toFun 0 ∈ Z)
    {p : ℤ × ℤ} (hp : Even p.1) (x : A.space roundUnknot p) :
    A.totalMap B ∘ₗ A.dotMap F x = A.dotMap F' x ∘ₗ A.totalMap B := by
  have hI : ∀ {l : (Fin m → ℕ) × (Fin m → ℕ)} {I : Diagram (fun _ : Unit => cable T l) (cable T l)},
      (∀ x, (I.ball ()).toFun x = (1 / 2 : ℝ) • x) →
      I.surface.HasShape T (Shape.strands l (Shape.constPath l) (Icc (1 / 2) 1)) →
        A.totalMap I = LinearMap.id :=
    fun h s => A.totalMap_eq_id ⟨by norm_num, by norm_num⟩ _ h s
  have i₁ := Shape.isInsertion hI₁ hB hB₁ (by norm_num) sI₁ sB sB₁ rfl
  have i₂ := Shape.isInsertion hB hI₂ hB₂ (by norm_num) sB sI₂ sB₂ rfl
  have i₃ : IsInsertion B₁ I₂.asOption.ball I₂.asOption.surface Y.asSum.ball Y.asSum.surface :=
    Shape.isInsertion hB₁ hI₂ hY (by norm_num) sB₁ sI₂ sY (by
      rw [Shape.scale_union, Shape.scale_scale]
      norm_num)
  have i₄ : IsInsertion I₁ B₂.asOption.ball B₂.asOption.surface Y.asSum.ball Y.asSum.surface :=
    Shape.isInsertion hI₁ hB₂ hY (by norm_num) sI₁ sB₂ sY (by rw [union_assoc])
  obtain ⟨G, hG, hGb, hGe⟩ := A.exists_dotMap_inner i₁ hF
  obtain ⟨G', hG', hG'b, hG'e⟩ := A.exists_dotMap_inner i₃ hG
  obtain ⟨H, hH, hHb, hHe⟩ := A.exists_dotMap_outer i₂ hF'
  obtain ⟨H', hH', hH'b, hH'e⟩ := A.exists_dotMap_outer i₄ hH
  have h0 : (0 : E4) ∈ closedBall (0 : E4) 1 := mem_closedBall_self zero_le_one
  have hcG : (G'.ball none).toFun 0 = (1 / 4 : ℝ) • (F.ball none).toFun 0 := by
    rw [hG'b h0, comp_apply, hGb h0, comp_apply, hI₂, hB, smul_smul]
    norm_num
  have key := A.dotMap_eq_of_slide hG' hH' hZ hZS (hcG ▸ hc) (by rwa [hH'b, hHb]) x
  rw [← hG'e, ← hGe, ← hH'e hp, ← hHe hp, hI hI₂ sI₂, hI hI₁ sI₁, LinearMap.id_comp,
    LinearMap.comp_id] at key
  exact key.symm

end Lasagna

end
