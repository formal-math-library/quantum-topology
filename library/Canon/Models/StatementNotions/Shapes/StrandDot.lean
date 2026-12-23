/-
The map of a dot on a strand.
-/
import Canon.Models.StatementNotions.DotSlide.DiscFill
import Canon.Models.StatementNotions.Shapes.Sandwich
import Canon.Models.StatementNotions.Shapes.StrandDots

/-!
# The dot on a strand

As the map of a dot on the identity layer depends on the strand only, each strand has one map for
each label.  For the label of the flat disc it is the identity.

## Main definitions and results

* `Lasagna.Theory.strandDot`: the map of a dot on a strand.
* `Lasagna.Theory.strandDot_comm`, `Lasagna.Theory.strandDot_strandDot`: two dots.
* `Lasagna.Theory.strandDot_disc`: a disc is no dot.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

namespace Shape

/-- An identity layer with a dot on a strand whose disc is framed like the layer. -/
theorem exists_strandDotting (a : Strand k) :
    ∃ F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k) (cable T k),
      ∃ I : Diagram (fun _ : Unit => cable T k) (cable T k),
        (∀ x, (I.ball ()).toFun x = (1 / 2 : ℝ) • x) ∧
        I.surface.HasShape T (strands k (constPath k) (Icc (1 / 2) 1)) ∧ I.IsDottedOn F ∧
        (F.ball none).toFun 0 ∈ strandSheet T (1 / 2) a ∧
        ∀ x ∈ flatDisc, (⟨(F.ball none).toFun x,
          fderiv ℝ (F.ball none).toFun x (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))⟩ :
            TangentBundle (𝓡 4) E4) ∈ I.surface.normal := by
  obtain ⟨I, hb, -, hS⟩ := exists_radial_hasShape T k (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hmem : shellMap T a.1 (3 / 4, 0, a.point) ∈ strandSheet T (1 / 2) a :=
    ⟨_, ⟨by norm_num, by norm_num⟩, _, rfl⟩
  obtain ⟨hp, hpb⟩ := strandSheet_subset ⟨by norm_num, by norm_num⟩ hb hS a hmem
  obtain ⟨F, hF, -, hc, hn⟩ := I.exists_isDottedOn hp hpb isOpen_univ (mem_univ _)
  exact ⟨F, I, hb, hS, hF, by rw [hc]; exact hmem, hn⟩

end Shape

variable {R : Type} [CommRing R] {N : ℕ} {p : ℤ × ℤ}

/-- **The map of a dot on a strand.** -/
def Theory.strandDot (A : Theory.{0} R N) (a : Strand k) (x : A.space roundUnknot p) :
    (⨁ d, A.space (cable T k) d) →ₗ[R] ⨁ d, A.space (cable T k) d :=
  A.dotMap (Shape.exists_strandDotting T a).choose x

variable {T}

/-- **Dots on strands commute.** -/
theorem Theory.strandDot_comm (A : Theory.{0} R N) (a b : Strand k) (hp : Even p.1)
    (x : A.space roundUnknot p) :
    A.strandDot T a x ∘ₗ A.strandDot T b x = A.strandDot T b x ∘ₗ A.strandDot T a x := by
  obtain ⟨I, hb, hS, h, ha, -⟩ := (Shape.exists_strandDotting T a).choose_spec
  obtain ⟨I', hb', hS', h', ha', -⟩ := (Shape.exists_strandDotting T b).choose_spec
  exact A.dotMap_comp_comm hb hS h
    (h'.congr (fun i z _ => by rw [hb', hb]) (by rw [hS.carrier_eq, hS'.carrier_eq])
      (by rw [hS.frames_eq, hS'.frames_eq]) (by rw [hS.normal_eq, hS'.normal_eq])) ha ha' hp x

/-- **Two dots on one strand** give zero in `gl₂` homology. -/
theorem Theory.strandDot_strandDot {F : Type} [Field F] (A : Theory.{0} F 2)
    (hA : A.HasUnlinkValues) (a : Strand k) (x y : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) :
    A.strandDot T a x ∘ₗ A.strandDot T a y = 0 := by
  obtain ⟨I, hb, hS, h, ha, -⟩ := (Shape.exists_strandDotting T a).choose_spec
  exact A.dotMap_comp_eq_zero hA hb hS h h ha ha x y

/-- **A disc is no dot**: with the label of the flat disc the map is the identity. -/
theorem Theory.strandDot_disc (A : Theory.{0} R N) (a : Strand k)
    {U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hUc : U.surface.carrier = flatDisc) (hUf : U.surface.frames = FlatDisc.discFrames)
    (hUn : U.surface.normal = Set.range FlatDisc.discField) :
    A.strandDot T a (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) = LinearMap.id := by
  obtain ⟨I, hb, hS, h, -, hn⟩ := (Shape.exists_strandDotting T a).choose_spec
  rw [← A.totalMap_eq_id ⟨by norm_num, by norm_num⟩ I hb hS]
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.strandDot, Theory.dotMap_of,
    Theory.totalMap_of]
  refine Eq.trans ?_ (A.of_evaluate_eq_of_disc h hn hUc hUf hUn (fun _ => d) fun _ => v)
  congr 2
  funext b
  rcases b with _ | ⟨⟩ <;> rfl

end Lasagna

end
