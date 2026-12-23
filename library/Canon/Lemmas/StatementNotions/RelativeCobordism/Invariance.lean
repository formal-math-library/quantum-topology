/-
Front boundary equivalent diagrams of Kirby tangles present the same cobordisms.
-/
import Canon.Lemmas.StatementNotions.BlowDown.TwistedCircle
import Canon.Lemmas.StatementNotions.RelativeCobordism.MoveValues
import Canon.Lemmas.StatementNotions.RelativeCobordism.TwistedLoop

/-!
# Front boundary equivalence keeps the presented cobordisms

Diagrams of Kirby tangles that are front boundary equivalent present the same classes of relative
cobordisms.

Route: a circle which is twisted together with some strands can be erased from a framed tangle.  In
the ribbon category of framed tangles modulo these circles every closed strand is a strand of
surgery, so strands slide over it and a circle round it erases it.  Hence front boundary equivalent
diagrams have the same value there, and the framed tangles they draw differ by twisted circles.

## Main results

* `StatementNotions.PresentsCobordism.of_frontBoundaryEquiv`.
-/

open CategoryTheory MonoidalCategory TangleB Kirby FiniteTypeFoundations WordCategory
open TangleB.RibbonCat (ofList pt)

noncomputable section

namespace StatementNotions

/-- The circles which are twisted together with some strands are erased. -/
inductive ErasesLoop : HomRel RibbonCat
  | erase (b s : Bool) (w : RibbonCat) : ErasesLoop (twistedLoop b s w) (𝟙 w)

section Circles

variable {g f : ℕ} {x : CobordismClass g f} {v w p u : RibbonCat}

/-- Reversing closed components changes nothing in what is dug. -/
theorem DugClass.of_hasSameFraming {F G : v ⟶ w}
    (h : FramedHom.HasSameFraming (FT.classFunctor.map F) (FT.classFunctor.map G))
    (hF : DugClass (FT.classFunctor.map F) x) : DugClass (FT.classFunctor.map G) x := by
  obtain ⟨k, S, B, M, hS, hB, hM⟩ := hF
  obtain ⟨r, hr⟩ := h.exists_isClassOf_reverse_circles hS
  exact ⟨k, _, B, M, hr, hB.reverse_circles r, hM⟩

/-- A circle twisted together with some strands can be erased, whatever its direction. -/
theorem dugClass_twistedLoop_iff (b s : Bool) (L : v ⟶ w ⊗ p) (U : w ⊗ p ⟶ u) :
    DugClass (FT.classFunctor.map (L ≫ twistedLoop b s w ▷ p ≫ U)) x ↔
      DugClass (FT.classFunctor.map (L ≫ U)) x := by
  have hd : ∀ s s' : Bool, FramedHom.HasSameFraming
      (FT.classFunctor.map (L ≫ twistedLoop b s w ▷ p ≫ U))
      (FT.classFunctor.map (L ≫ twistedLoop b s' w ▷ p ≫ U)) := fun s s' => by
    have e : ∀ s, FT.classFunctor.map (L ≫ twistedLoop b s w ▷ p ≫ U) = FT.classFunctor.map L ≫
        FT.classFunctor.map (twistedLoop b s w) ▷ FT.classFunctor.obj p ≫ FT.classFunctor.map U :=
      fun s => by rw [Functor.map_comp, Functor.map_comp, FT.classFunctor_map_whiskerRight]; rfl
    rw [e, e]
    exact FT.hasSameFraming_comp (.refl _) (FT.hasSameFraming_comp
      (FT.hasSameFraming_whiskerRight (hasSameFraming_twistedLoop b s s' w) rfl) (.refl _))
  refine Iff.trans ⟨.of_hasSameFraming (hd s false), .of_hasSameFraming (hd false s)⟩ ?_
  rw [show twistedLoop b false w = RibbonCat.twistedCircle (if b then 1 else -1) w from
    twistedLoop_false b w]
  exact dugClass_twistedCircle_iff (by cases b <;> simp) L U

theorem dugClass_iff_of_closure {F G : v ⟶ w} (h : MonoidalQuotient.Closure ErasesLoop F G)
    {v' w' : RibbonCat} (p : RibbonCat) (L : v' ⟶ v ⊗ p) (U : w ⊗ p ⟶ w') :
    DugClass (FT.classFunctor.map (L ≫ F ▷ p ≫ U)) x ↔
      DugClass (FT.classFunctor.map (L ≫ G ▷ p ≫ U)) x := by
  induction h generalizing v' w' p with
  | of h =>
    cases h with
    | erase b s w =>
      rw [id_whiskerRight, Category.id_comp]
      exact dugClass_twistedLoop_iff b s L U
  | @whiskerLeft Z a b F G _ ih =>
    have e : ∀ F : a ⟶ b, L ≫ (Z ◁ F) ▷ p ≫ U = (L ≫ (β_ Z a).hom ▷ p ≫ (α_ a Z p).hom) ≫
        F ▷ (Z ⊗ p) ≫ (α_ b Z p).inv ≫ (β_ Z b).inv ▷ p ≫ U := fun F => by
      have h : Z ◁ F = (β_ Z a).hom ≫ F ▷ Z ≫ (β_ Z b).inv := by
        rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h]
      simp only [comp_whiskerRight, whiskerRight_tensor, Category.assoc, Iso.hom_inv_id_assoc]
    rw [e, e]
    exact ih _ _ _
  | @whiskerRight a b F G Z _ ih =>
    have e : ∀ F : a ⟶ b, L ≫ (F ▷ Z) ▷ p ≫ U = (L ≫ (α_ a Z p).hom) ≫
        F ▷ (Z ⊗ p) ≫ (α_ b Z p).inv ≫ U := fun F => by simp
    rw [e, e]
    exact ih _ _ _
  | comp_left F _ ih => simpa only [comp_whiskerRight, Category.assoc] using ih p (L ≫ F ▷ p) U
  | comp_right G _ ih => simpa only [comp_whiskerRight, Category.assoc] using ih p L (G ▷ p ≫ U)

/-- The same cobordisms are dug from framed tangles which differ by twisted circles. -/
theorem dugClass_iff_of_erasesLoop {F G : v ⟶ w}
    (h : (MonoidalQuotient.functor ErasesLoop).map F =
      (MonoidalQuotient.functor ErasesLoop).map G) :
    DugClass (FT.classFunctor.map F) x ↔ DugClass (FT.classFunctor.map G) x := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel F G h =>
    have e : ∀ F : v ⟶ w, F = (ρ_ v).inv ≫ F ▷ 𝟙_ RibbonCat ≫ (ρ_ w).hom := fun F => by simp
    rw [e F, e G]
    exact dugClass_iff_of_closure h _ _ _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Circles

/-- Modulo twisted circles the strands are strands of surgery. -/
theorem isSurgeryStrand_strand (s : Bool) :
    LinkedFamily.IsSurgeryStrand (MonoidalQuotient.twist ErasesLoop RibbonCat.twist)
      (StrandCategory.strand s : MonoidalQuotient ErasesLoop) (StrandCategory.strand !s) where
  pos A := (RibbonCat.rightPartialTrace_strand ErasesLoop s
    (RibbonCat.twist.app (A.as ⊗ pt s)).hom).trans
      (MonoidalQuotient.functor_map_eq (ErasesLoop.erase true s A))
  neg A := (RibbonCat.rightPartialTrace_strand ErasesLoop s
    (RibbonCat.twist.app (A.as ⊗ pt s)).inv).trans
      (MonoidalQuotient.functor_map_eq (ErasesLoop.erase false s A))

variable {s t : ℕ}

/-- **Front boundary equivalent diagrams present the same cobordisms.** -/
theorem PresentsCobordism.of_frontBoundaryEquiv {D E : KirbyDiagram (2 * s) (2 * t)}
    {x : CobordismClass t s} (h : KirbyDiagram.FrontBoundaryEquiv D E)
    (hx : PresentsCobordism D x) : PresentsCobordism E x := by
  obtain ⟨v, w, F, hF, hx⟩ := presentsCobordism_iff.1 hx
  -- the drawn class modulo twisted circles is an arrow of the value of both diagrams
  have hv := hF.mem_value (r := ErasesLoop)
  have hθ := Ends.isTwist_twist
    (MonoidalQuotient.isTwist_twist (r := ErasesLoop) RibbonCat.isTwist_twist)
  rw [Ends.value_eq_of_frontBoundaryEquiv (StrandCategory.isSurgeryStrand isSurgeryStrand_strand) hθ
    (StrandCategory.curlRight_eq_curlLeft (RibbonCat.curl_strand _))
    (StrandCategory.twist_eq_curlRight (RibbonCat.twist_strand _)) h] at hv
  obtain ⟨v', w', G, hG, e⟩ := drawsValue _ _ hv
  have h₁ : v' = v := congrArg Comma.left e
  have h₂ : w' = w := congrArg Comma.right e
  subst h₁ h₂
  -- so the same cobordisms are dug from what the two diagrams draw
  have hG' := (dugClass_iff_of_erasesLoop (Arrow.mk_injective _ _ e)).2
    (show DugClass (FT.classFunctor.map (FT.wordFunctor.map F)) x by
      rwa [FT.classFunctor_map_wordFunctor_map])
  rw [FT.classFunctor_map_wordFunctor_map] at hG'
  exact presentsCobordism_iff.2 ⟨_, _, G, hG, hG'⟩

end StatementNotions

end
