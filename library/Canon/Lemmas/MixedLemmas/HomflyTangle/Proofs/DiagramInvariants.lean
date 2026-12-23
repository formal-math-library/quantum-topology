/-
Functions of oriented diagrams that satisfy the framed Homfly relations.
-/
import Canon.Lemmas.Tangle.Ribbon.Proofs.DrawnTangle
import Canon.Lemmas.MixedLemmas.HomflyTangle.LinearMaps

/-!
# Functions of oriented diagrams in the rectangle

A function of oriented diagrams in the rectangle that is invariant under the second and the third
Reidemeister move and satisfies the framed Homfly relations at one crossing, one curl and one circle
does not change when a curl changes its side or when two curls of opposite signs cancel.  So it is a
function of framed tangles, and a linear map of their skein algebra.

## Main definitions

* `MixedLemmas.Homfly.IsDiagramInvariant`: the functions of diagrams that satisfy the relations.
* `MixedLemmas.Homfly.diagramClass`: the class of a diagram in the skein algebra.

## Main results

* `MixedLemmas.Homfly.isDiagramInvariant_diagramClass`: the class of a diagram is such a function.
* `MixedLemmas.Homfly.IsDiagramInvariant.exists_linearMap`: all of them factor through the class.
* `MixedLemmas.Homfly.forall_skeinRelation_iff`: the relations between tangles are the relations
  between diagrams.
-/

open CategoryTheory MonoidalCategory
open Diagram.Layered Published2.Links.LayeredIsotopy TangleB TangleB.LayeredDiagram

noncomputable section

namespace MixedLemmas.Homfly

variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N] {w : List Bool}

/-- The diagrams in the rectangle with the word `w` below and above. -/
abbrev RectDiagram (w : List Bool) : Type :=
  {D : List StrandLayer // IsDiagram w D w}

/-- A function of diagrams takes the factor `c` when a part `M` is removed. -/
def Scales (f : RectDiagram w → N) (c : R) (M : List StrandLayer) : Prop :=
  ∀ (B C : List StrandLayer) (p q : List Bool) (D D' : RectDiagram w),
    D.1 = B ++ M.map (Layer.whisker p q) ++ C → D'.1 = B ++ C → f D = c • f D'

/-- The functions of diagrams in the rectangle that are invariant under regular isotopy and satisfy
the relations at a crossing of upward strands, at a positive curl of an upward strand and at a
circle. -/
structure IsDiagramInvariant (x v : Rˣ) (z : R) (f : RectDiagram w → N) : Prop where
  /-- Invariance under regular isotopy. -/
  isotopic : ∀ D D', RegularIsotopic D D' → f D = f D'
  /-- The relation at a crossing. -/
  crossing : ∀ (B C : List StrandLayer) (p q : List Bool) (D₁ D₂ D₃ : RectDiagram w),
    D₁.1 = B ++ [(p, .cross false false true, q)] ++ C →
    D₂.1 = B ++ [(p, .cross false false false, q)] ++ C → D₃.1 = B ++ C →
      (↑x⁻¹ : R) • f D₁ - (x : R) • f D₂ = z • f D₃
  /-- The relation at a curl on the right. -/
  rightCurl : Scales f ((x : R) * ↑v⁻¹) (curlRight true false)
  /-- The relation at a curl on the left. -/
  leftCurl : Scales f ((x : R) * ↑v⁻¹) (curlLeft true false)
  /-- The relation at a circle. -/
  circle : ∀ (B C : List StrandLayer) (p q : List Bool) (a : Bool) (D D' : RectDiagram w),
    D.1 = B ++ [(p, .cup a, q), (p, .cap (!a), q)] ++ C → D'.1 = B ++ C →
      z • f D = ((↑v⁻¹ : R) - v) • f D'

namespace IsDiagramInvariant

/-- The factor of a positive or a negative curl. -/
def factor (x v : Rˣ) (o : Bool) : R :=
  if o then (x : R) * ↑v⁻¹ else (↑x⁻¹ : R) * v

/-- The factors of a positive and a negative curl are inverse to each other. -/
theorem factor_mul_factor_not (x v : Rˣ) (o : Bool) :
    (factor x v o : R) * factor x v (!o) = 1 := by
  have h : ((x : R) * ↑v⁻¹) * ((↑x⁻¹ : R) * v) = 1 := by
    rw [mul_mul_mul_comm, Units.mul_inv, Units.inv_mul, one_mul]
  cases o
  · exact (mul_comm _ _).trans h
  · exact h

variable {x v : Rˣ} {z : R}

/-- The crossing relation gives the value of a negative curl from that of a positive curl. -/
theorem eq_smul_of_crossing {a b : N} (h : (↑x⁻¹ : R) • ((x : R) * ↑v⁻¹) • b - (x : R) • a =
    ((↑v⁻¹ : R) - v) • b) : a = ((↑x⁻¹ : R) * v) • b := by
  rw [smul_smul, Units.inv_mul_cancel_left, sub_smul, sub_right_inj] at h
  rw [mul_smul, ← h, smul_smul, Units.inv_mul, one_smul]

variable {f : RectDiagram w → N} (hf : IsDiagramInvariant x v z f)

include hf

/-- The right curls of an upward strand. -/
theorem scales_curlRight_up (o : Bool) : Scales f (factor x v o : R) (curlRight o false) := by
  cases o
  · intro B C p q D D' hD hD'
    have hp := hD ▸ D.2
    let D₁ : RectDiagram w := ⟨_, isDiagram_replace (isDiagram_curlRight false false)
      (List.cons_ne_nil _ _) (isDiagram_curlRight true false) hp⟩
    let D₃ : RectDiagram w := ⟨_, isDiagram_replace (isDiagram_curlRight false false)
      (List.cons_ne_nil _ _) (M' := [([false], .cup false, []), ([false], .cap true, [])])
        ⟨rfl, rfl, rfl⟩ hp⟩
    have h := hf.crossing (B ++ [(p ++ [false], .cup false, q)])
      ([(p ++ [false], .cap true, q)] ++ C) p (true :: q) D₁ D D₃
      (by simp [D₁, curlRight, Layer.whisker]) (by simp [hD, curlRight, Layer.whisker])
      (by simp [D₃, Layer.whisker])
    rw [hf.rightCurl B C p q D₁ D' rfl hD', hf.circle B C (p ++ [false]) q false D₃ D'
      (by simp [D₃, Layer.whisker]) hD'] at h
    exact eq_smul_of_crossing h
  · exact hf.rightCurl

/-- The left curls of an upward strand. -/
theorem scales_curlLeft_up (o : Bool) : Scales f (factor x v o : R) (curlLeft o false) := by
  cases o
  · intro B C p q D D' hD hD'
    have hp := hD ▸ D.2
    let D₁ : RectDiagram w := ⟨_, isDiagram_replace (isDiagram_curlLeft false false)
      (List.cons_ne_nil _ _) (isDiagram_curlLeft true false) hp⟩
    let D₃ : RectDiagram w := ⟨_, isDiagram_replace (isDiagram_curlLeft false false)
      (List.cons_ne_nil _ _) (M' := [([], .cup true, [false]), ([], .cap false, [false])])
        ⟨rfl, rfl, rfl⟩ hp⟩
    have h := hf.crossing (B ++ [(p, .cup true, false :: q)])
      ([(p, .cap false, false :: q)] ++ C) (p ++ [true]) q D₁ D D₃
      (by simp [D₁, curlLeft, Layer.whisker]) (by simp [hD, curlLeft, Layer.whisker])
      (by simp [D₃, Layer.whisker])
    rw [hf.leftCurl B C p q D₁ D' rfl hD', hf.circle B C p (false :: q) true D₃ D'
      (by simp [D₃, Layer.whisker]) hD'] at h
    exact eq_smul_of_crossing h
  · exact hf.leftCurl

/-- The right curls of any strand: a downward strand is turned around. -/
theorem scales_curlRight (o a : Bool) : Scales f (factor x v o : R) (curlRight o a) := by
  cases a
  · exact hf.scales_curlRight_up o
  · intro B C p q D D' hD hD'
    obtain ⟨hB, hC⟩ := isDiagram_parts (isDiagram_curlRight o true) (List.cons_ne_nil _ _)
      (hD ▸ D.2)
    rw [← List.append_assoc] at hB hC
    have h := (isotopic_curlRight o).inside hB hC
    have h' := (Isotopic.step (u := [true]) (w := [true]) (move_zag false) [] [] [] []
      ⟨rfl, rfl, rfl⟩ rfl).inside hB hC
    rw [hf.isotopic D ⟨_, h.1⟩ (hD ▸ h.symm : Isotopic w w D.1 _).2.2,
      hf.isotopic D' ⟨_, h'.1⟩ (by simpa [hD'] using h'.symm : Isotopic w w D'.1 _).2.2]
    exact hf.scales_curlLeft_up o (B ++ [(p ++ [true], .cup false, q)])
      ([(p, .cap false, true :: q)] ++ C) (p ++ [true]) (true :: q) _ _
      (by simp [Layer.whisker]) (by simp [Layer.whisker])

/-- The left curls of any strand: a downward strand is turned around. -/
theorem scales_curlLeft (o a : Bool) : Scales f (factor x v o : R) (curlLeft o a) := by
  cases a
  · exact hf.scales_curlLeft_up o
  · intro B C p q D D' hD hD'
    obtain ⟨hB, hC⟩ := isDiagram_parts (isDiagram_curlLeft o true) (List.cons_ne_nil _ _)
      (hD ▸ D.2)
    rw [← List.append_assoc] at hB hC
    have h := (isotopic_curlLeft o).inside hB hC
    have h' := (Isotopic.step (u := [true]) (w := [true]) (move_zig true) [] [] [] []
      ⟨rfl, rfl, rfl⟩ rfl).inside hB hC
    rw [hf.isotopic D ⟨_, h.1⟩ (hD ▸ h.symm : Isotopic w w D.1 _).2.2,
      hf.isotopic D' ⟨_, h'.1⟩ (by simpa [hD'] using h'.symm : Isotopic w w D'.1 _).2.2]
    exact hf.scales_curlRight_up o (B ++ [(p, .cup true, true :: q)])
      ([(p ++ [true], .cap true, q)] ++ C) (p ++ [true]) (true :: q) _ _
      (by simp [Layer.whisker]) (by simp [Layer.whisker])

/-- Framed isotopic diagrams have the same value. -/
theorem eq_of_framedIsotopic (D D' : RectDiagram w) (h : FramedIsotopic w w D.1 D'.1) :
    f D = f D' := by
  suffices ∀ D D' : RectDiagram w, Relation.EqvGen
      (fun D D' : RectDiagram w => Replaces FramedMove D.1 D'.1) D D' → f D = f D' from
    this _ _ h.2.2
  intro D D' h
  induction h with
  | rel D D' h =>
    obtain ⟨B, C, M, M', p, q, hm, e, e'⟩ := h
    rcases hm with hm | ⟨o, a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hf.isotopic D D' (.rel _ _ ⟨B, C, M, M', p, q, hm, e, e'⟩)
    · let D₀ : RectDiagram w := ⟨B ++ C, by
        simpa using isDiagram_replace (M' := []) (isDiagram_curlLeft o a) (List.cons_ne_nil _ _) rfl
          (e ▸ D.2)⟩
      exact (hf.scales_curlLeft o a B C p q D D₀ e rfl).trans
        (hf.scales_curlRight o a B C p q D' D₀ e' rfl).symm
    · let D₀ : RectDiagram w := ⟨B ++ (curlRight (!o) a).map (Layer.whisker p q) ++ C,
        isDiagram_replace (isPath_append.2 ⟨_, isDiagram_curlRight o a, isDiagram_curlRight (!o) a⟩)
          (List.cons_ne_nil _ _) (isDiagram_curlRight (!o) a) (e ▸ D.2)⟩
      rw [hf.scales_curlRight o a B ((curlRight (!o) a).map (Layer.whisker p q) ++ C) p q D D₀
        (by simpa using e) (by simp [D₀]), hf.scales_curlRight (!o) a B C p q D₀ D' rfl
        (by simpa using e'), smul_smul, factor_mul_factor_not, one_smul]
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

end IsDiagramInvariant

variable (x v : Rˣ) (z : R) (n : ℕ)

/-- The class of a diagram in the skein algebra. -/
def diagramClass (D : RectDiagram (upRow n)) : TangleAlgebra R x v z n :=
  TangleAlgebra.ofTangle x v z (drawn D.1 D.2)

variable {n}

/-- The class of a diagram that consists of two parts. -/
theorem diagramClass_eq {B C : List StrandLayer} {u : List Bool} (D : RectDiagram (upRow n))
    (hD : D.1 = B ++ C) (hB : IsDiagram (upRow n) B u) (hC : IsDiagram u C (upRow n)) :
    diagramClass x v z n D = TangleAlgebra.ofTangle x v z (drawn B hB ≫ drawn C hC) := by
  obtain ⟨_, h⟩ := D
  subst hD
  exact congrArg (TangleAlgebra.ofTangle x v z) (drawn_append hB hC)

/-- The class of a diagram with a part beside further strands. -/
theorem diagramClass_parts {B C M : List StrandLayer} {p q s t : List Bool}
    (D : RectDiagram (upRow n)) (hD : D.1 = B ++ M.map (Layer.whisker p q) ++ C)
    (hB : IsDiagram (upRow n) B (p ++ (s ++ q))) (hM : IsDiagram s M t)
    (hC : IsDiagram (p ++ (t ++ q)) C (upRow n)) : diagramClass x v z n D =
      TangleAlgebra.ofTangle x v z (drawn B hB ≫ FT.of p ◁ drawn M hM ▷ FT.of q ≫ drawn C hC) :=
  congrArg (TangleAlgebra.ofTangle x v z) (drawn_parts hB hM hC D.2 hD)

/-- The class of a diagram satisfies the relations. -/
theorem isDiagramInvariant_diagramClass : IsDiagramInvariant x v z (diagramClass x v z n) where
  isotopic D D' h := congrArg (TangleAlgebra.ofTangle x v z)
    (drawn_eq_of_isotopic (⟨D.2, D'.2, h⟩ : Isotopic _ _ D.1 D'.1))
  crossing B C p q D₁ D₂ D₃ h₁ h₂ h₃ := by
    have h₁' : D₁.1 = B ++ [([], .cross false false true, [])].map (Layer.whisker p q) ++ C := by
      simpa [Layer.whisker] using h₁
    have h₂' : D₂.1 = B ++ [([], .cross false false false, [])].map (Layer.whisker p q) ++ C := by
      simpa [Layer.whisker] using h₂
    obtain ⟨hB, hC⟩ := isDiagram_parts (isDiagram_cross false false true)
      (List.cons_ne_nil _ _) (h₁' ▸ D₁.2)
    rw [diagramClass_parts x v z D₁ h₁' hB (isDiagram_cross false false true) hC,
      diagramClass_parts x v z D₂ h₂' hB (isDiagram_cross false false false) hC,
      diagramClass_eq x v z D₃ h₃ hB hC, drawn_cross, drawn_cross_inv]
    exact TangleAlgebra.ofTangle_crossing x v z (drawn B hB) (drawn C hC)
  rightCurl := by
    intro B C p q D D' hD hD'
    obtain ⟨hB, hC⟩ := isDiagram_parts (isDiagram_curlRight true false) (List.cons_ne_nil _ _)
      (hD ▸ D.2)
    rw [diagramClass_parts x v z D hD hB (isDiagram_curlRight true false) hC,
      diagramClass_eq x v z D' hD' hB hC, drawn_curlRight]
    exact TangleAlgebra.ofTangle_kink x v z (drawn B hB) (drawn C hC)
  leftCurl := by
    intro B C p q D D' hD hD'
    obtain ⟨hB, hC⟩ := isDiagram_parts (isDiagram_curlLeft true false) (List.cons_ne_nil _ _)
      (hD ▸ D.2)
    rw [diagramClass_parts x v z D hD hB (isDiagram_curlLeft true false) hC,
      diagramClass_eq x v z D' hD' hB hC, drawn_curlLeft]
    exact TangleAlgebra.ofTangle_kink x v z (drawn B hB) (drawn C hC)
  circle B C p q a D D' hD hD' := by
    have h : D.1 = B ++ [([], .cup a, []), ([], .cap (!a), [])].map (Layer.whisker p q) ++ C := by
      simpa [Layer.whisker] using hD
    obtain ⟨hB, hC⟩ := isDiagram_parts (isDiagram_circle a) (List.cons_ne_nil _ _) (h ▸ D.2)
    rw [diagramClass_parts x v z D h hB (isDiagram_circle a) hC, diagramClass_eq x v z D' hD' hB hC,
      drawn_circle]
    exact TangleAlgebra.ofTangle_circle x v z (drawn B hB) (drawn C hC)

variable {x v z}

/-- A function of diagrams that satisfies the relations is a linear map of the skein algebra. -/
theorem IsDiagramInvariant.exists_linearMap {f : RectDiagram (upRow n) → N}
    (hf : IsDiagramInvariant x v z f) :
    ∃ φ : TangleAlgebra R x v z n →ₗ[R] N, ∀ D, φ (diagramClass x v z n D) = f D := by
  choose W hW hWT using fun T : End (upRow n) => exists_drawn_eq (u := upRow n) (w := upRow n) T
  let F : End (upRow n) → N := fun T => f ⟨W T, hW T⟩
  have key (D : RectDiagram (upRow n)) : F (drawn D.1 D.2) = f D :=
    hf.eq_of_framedIsotopic _ _ (framedIsotopic_of_drawn_eq _ _ (hWT _))
  have parts {B C M : List StrandLayer} {p q s t : List Bool}
      (hB : IsDiagram (upRow n) B (p ++ (s ++ q))) (hM : IsDiagram s M t)
      (hC : IsDiagram (p ++ (t ++ q)) C (upRow n)) :
      f ⟨_, isDiagram_of_parts hB hM hC⟩ =
        F (drawn B hB ≫ FT.of p ◁ drawn M hM ▷ FT.of q ≫ drawn C hC) :=
    (key _).symm.trans (congrArg F (drawn_parts hB hM hC _ rfl))
  have whole {B C : List StrandLayer} {s : List Bool} (hB : IsDiagram (upRow n) B s)
      (hC : IsDiagram s C (upRow n)) :
      f ⟨_, isPath_append.2 ⟨s, hB, hC⟩⟩ = F (drawn B hB ≫ drawn C hC) :=
    (key _).symm.trans (congrArg F (drawn_append hB hC))
  have hF : F ∈ TangleAlgebra.skeinFunctions x v z n N := by
    refine ⟨fun {p q : List Bool} a b => ?_, fun {p q : List Bool} a b => ?_,
      fun {p q : List Bool} a b => ?_⟩
    · obtain ⟨B, hB, rfl⟩ := exists_drawn_eq (u := upRow n) (w := p ++ ([false, false] ++ q)) a
      obtain ⟨C, hC, rfl⟩ := exists_drawn_eq (u := p ++ ([false, false] ++ q)) (w := upRow n) b
      have h := hf.crossing B C p q ⟨_, isDiagram_of_parts hB (isDiagram_cross _ _ true) hC⟩
        ⟨_, isDiagram_of_parts hB (isDiagram_cross _ _ false) hC⟩ ⟨_, isPath_append.2 ⟨_, hB, hC⟩⟩
        (by simp [Layer.whisker]) (by simp [Layer.whisker]) rfl
      rw [parts hB (isDiagram_cross _ _ true) hC, parts hB (isDiagram_cross _ _ false) hC,
        whole hB hC, drawn_cross, drawn_cross_inv] at h
      exact h
    · obtain ⟨B, hB, rfl⟩ := exists_drawn_eq (u := upRow n) (w := p ++ ([false] ++ q)) a
      obtain ⟨C, hC, rfl⟩ := exists_drawn_eq (u := p ++ ([false] ++ q)) (w := upRow n) b
      have h := hf.rightCurl B C p q ⟨_, isDiagram_of_parts hB (isDiagram_curlRight true false) hC⟩
        ⟨_, isPath_append.2 ⟨_, hB, hC⟩⟩ rfl rfl
      rw [parts hB (isDiagram_curlRight true false) hC, whole hB hC, drawn_curlRight] at h
      exact h
    · obtain ⟨B, hB, rfl⟩ := exists_drawn_eq (u := upRow n) (w := p ++ ([] ++ q)) a
      obtain ⟨C, hC, rfl⟩ := exists_drawn_eq (u := p ++ ([] ++ q)) (w := upRow n) b
      have h := hf.circle B C p q false ⟨_, isDiagram_of_parts hB (isDiagram_circle false) hC⟩
        ⟨_, isPath_append.2 ⟨_, hB, hC⟩⟩ (by simp [Layer.whisker]) rfl
      rw [parts hB (isDiagram_circle false) hC, whole hB hC, drawn_circle] at h
      exact h
  obtain ⟨φ, hφ⟩ := TangleAlgebra.exists_linearMap_ofTangle hF
  exact ⟨φ, fun D => (hφ _).trans (key D)⟩

/-- **The relations `MixedLemmas.Homfly.SkeinRelation` are those of the source.**  A linear map takes
the same value at related combinations of tangles exactly when its values at the oriented diagrams
in the rectangle do not change under the second and the third Reidemeister move and satisfy the
relations at a crossing, a curl and a circle. -/
theorem forall_skeinRelation_iff (φ : MonoidAlgebra R (End (upRow n)) →ₗ[R] N) :
    (∀ a b, SkeinRelation x v z n a b → φ a = φ b) ↔
      IsDiagramInvariant x v z fun D : RectDiagram (upRow n) =>
        φ (MonoidAlgebra.of R _ (drawn D.1 D.2)) := by
  refine ⟨fun h => ?_, fun h a b hab => ?_⟩
  · have hF : (fun T => φ (MonoidAlgebra.of R _ T)) ∈ TangleAlgebra.skeinFunctions x v z n N := by
      refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
      · simpa only [placed, map_sub, map_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
          Category.id_comp] using h _ _ (.crossing a b)
      · simpa only [placed, map_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
          Category.id_comp] using h _ _ (.kink a b)
      · simpa only [placed, map_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
          Category.id_comp] using h _ _ (.circle a b)
    obtain ⟨ψ, hψ⟩ := TangleAlgebra.exists_linearMap_ofTangle hF
    simp only [← hψ]
    change IsDiagramInvariant x v z fun D => ψ (diagramClass x v z n D)
    have hd := isDiagramInvariant_diagramClass x v z (n := n)
    refine ⟨fun D D' e => congrArg ψ (hd.isotopic D D' e), fun B C p q D₁ D₂ D₃ h₁ h₂ h₃ => ?_,
      fun B C p q D D' e e' => ?_, fun B C p q D D' e e' => ?_, fun B C p q s D D' e e' => ?_⟩
    · simpa only [map_sub, map_smul] using congrArg ψ (hd.crossing B C p q D₁ D₂ D₃ h₁ h₂ h₃)
    · simpa only [map_smul] using congrArg ψ (hd.rightCurl B C p q D D' e e')
    · simpa only [map_smul] using congrArg ψ (hd.leftCurl B C p q D D' e e')
    · simpa only [map_smul] using congrArg ψ (hd.circle B C p q s D D' e e')
  · obtain ⟨ψ, hψ⟩ := h.exists_linearMap
    have e : φ = ψ ∘ₗ (RingQuot.mkAlgHom R (SkeinRelation x v z n)).toLinearMap := by
      refine MonoidAlgebra.lhom_ext' fun T => LinearMap.ext_ring ?_
      obtain ⟨D, hD, rfl⟩ := exists_drawn_eq (u := upRow n) (w := upRow n) T
      exact (hψ ⟨D, hD⟩).symm
    rw [e]
    exact congrArg ψ (RingQuot.mkAlgHom_rel R hab)

end MixedLemmas.Homfly

end
