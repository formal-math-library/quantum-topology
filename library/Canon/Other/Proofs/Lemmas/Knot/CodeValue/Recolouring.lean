import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Context
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Rename
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Crossing
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveRecolouring

/-!
# Values of codes with new colours

Plainly isotopic words stay so when their strands get new colours, and a value of a code, with
new colours, is a value of the code with these colours.

## Main results

* `Canon.SlicedTangle.PlainIsotopic.recolour`
* `Canon.LinkDiagram.HasValue.recolour`
-/

noncomputable section

namespace Canon

namespace SlicedTangle

variable {κ κ' : Type} (g : κ → κ')

/-- New colours, directions kept. -/
theorem Slice.redirect_false (x : Slice κ (NoCoupon κ)) :
    x.redirect g (fun _ => false) = x.colourStrands g := by
  have h : redirectEnd g (fun _ => false) = Prod.map g _root_.id := funext fun ⟨c, b⟩ => by
    simp [redirectEnd]
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [Slice.colourStrands, Slice.redirect, Generator.colourStrands, Generator.redirect, h]

theorem PlainMove.recolour {w w' : List (Slice κ (NoCoupon κ))} (m : PlainMove w w') :
    PlainMove (w.map (Slice.redirect g fun _ => false))
      (w'.map (Slice.redirect g fun _ => false)) := by
  cases m with
  | turaev h =>
    simpa only [funext (Slice.redirect_false g)] using PlainMove.turaev (h.colourStrands g)
  | uncurl a o =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      PlainMove.uncurl (redirectEnd g (fun _ => false) a) o

/-- Plain isotopic words with new colours are plain isotopic. -/
theorem PlainIsotopic.recolour {s t : List (TangleEnd κ)} {w w' : List (Slice κ (NoCoupon κ))}
    (h : PlainIsotopic s t w w') :
    PlainIsotopic (s.map (redirectEnd g fun _ => false)) (t.map (redirectEnd g fun _ => false))
      (w.map (Slice.redirect g fun _ => false)) (w'.map (Slice.redirect g fun _ => false)) := by
  obtain ⟨hp, hp', e⟩ := h
  refine ⟨hp.redirect g _, hp'.redirect g _, ?_⟩
  let F : SlicedTangle κ (NoCoupon κ) s t → SlicedTangle κ' (NoCoupon κ') _ _ :=
    fun d => ⟨d.slices.map (Slice.redirect g fun _ => false), d.isPath.redirect g _⟩
  suffices key : ∀ d d', LocallyEquivalent PlainMove d d' →
      LocallyEquivalent PlainMove (F d) (F d') from key ⟨w, hp⟩ ⟨w', hp'⟩ e
  intro d d' e
  induction e with
  | rel x y hxy =>
    obtain ⟨b, a, v, v', l, r, m, hx, hy⟩ := hxy
    exact .rel _ _ ⟨b.map (Slice.redirect g fun _ => false),
      a.map (Slice.redirect g fun _ => false), _, _, l.map (redirectEnd g fun _ => false),
      r.map (redirectEnd g fun _ => false), m.recolour g,
      by simp [F, hx, Function.comp_def, Slice.redirect_whisker],
      by simp [F, hy, Function.comp_def, Slice.redirect_whisker]⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

end SlicedTangle

namespace CodeValue

open SlicedTangle

variable {κ κ' X : Type} {e : X → End κ} (g : κ → κ') {f : X → End κ'}
  (hf : ∀ x, f x = redirectEnd g (fun _ => false) (e x))

/-- A vertex with new colours. -/
def Vertex.recolour (v : Vertex e) : Vertex f :=
  (v.redirect g fun _ => false).rename id hf

theorem Vertex.word_recolour (v : Vertex e) :
    (v.recolour g hf).word = v.word.map (Slice.redirect g fun _ => false) := rfl

theorem Vertex.slots_recolour (v : Vertex e) : (v.recolour g hf).slots = v.slots :=
  List.map_id _

theorem Vertex.Iso.recolour {u v : Vertex e} (h : u.Iso v) :
    (u.recolour g hf).Iso (v.recolour g hf) :=
  Vertex.Iso.rename id hf
    (u := u.redirect g fun _ => false) (v := v.redirect g fun _ => false)
    ⟨h.1, (h.2.recolour g).cast rfl (by simp [List.map_map])⟩

theorem Vertex.Rot.recolour {u v : Vertex e} :
    u.Rot v → (u.recolour g hf).Rot (v.recolour g hf) := by
  rintro ⟨A, B, h, i⟩
  refine Vertex.Rot.rename id hf ⟨A, B, h, ?_⟩
  refine (Vertex.Iso.of_eq ?_ ?_).trans
    (⟨i.1, (i.2.recolour g).cast rfl (by simp [List.map_map])⟩ :
      ((u.turn A B h).redirect g fun _ => false).Iso (v.redirect g fun _ => false))
  · rw [Vertex.redirect_turn]
  · rw [Vertex.redirect_turn]

/-- The classes of vertices with new colours. -/
def recolourClass : Quotient (rotSetoid e) → Quotient (rotSetoid f) :=
  Quotient.map (Vertex.recolour g hf) fun _ _ h => h.recolour g hf

variable {G : Edges e} {G' : Edges f}

include hf in
/-- A value with new colours is a value in the new colours. -/
theorem Value.recolour (hG : ∀ x, G'.partner x = G.partner x) {S : State e} {w : Word κ}
    (h : Value G S w) :
    Value G' (S.map (recolourClass g hf)) (w.map (Slice.redirect g fun _ => false)) := by
  obtain rfl : f = redirectEnd g (fun _ => false) ∘ e := funext hf
  induction h with
  | done l hl =>
    have := Value.done (G := G') (l.map (Vertex.recolour g hf)) fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      rw [Vertex.slots_recolour, hl u hu]
    simpa [List.flatMap_map, List.map_flatMap, Vertex.word_recolour, Function.comp_def,
      recolourClass] using this
  | @step x S T w hc _ ih =>
    refine .step x ?_ ih
    cases hc with
    | join u v A B C hu hv R =>
      have key : ∀ y, y = G'.partner x → ∀ (hv : v.slots = y :: C) (hxy : e y = (e x).flip),
          Contract G' x ((⟦u⟧ ::ₘ ⟦v⟧ ::ₘ R).map (recolourClass g hf))
            ((⟦u.graft v A x y B C hu hv hxy⟧ ::ₘ R).map (recolourClass g hf)) := by
        rintro _ rfl hv hxy
        have hc' := Contract.join (G := G') (x := x) (u.recolour g hf) (v.recolour g hf) A B C
          ((u.slots_recolour g hf).trans hu) ((v.slots_recolour g hf).trans hv)
          (R.map (recolourClass g hf))
        simp only [Multiset.map_cons, recolourClass, Quotient.map_mk]
        refine (congrArg (fun q => Contract G' x _ (q ::ₘ _)) ?_).mp hc'
        refine Quotient.sound (.of_iso (Vertex.Iso.of_eq ?_ ?_))
        · simp [Vertex.recolour, Vertex.rename, Vertex.graft, Vertex.close]
        · rw [Vertex.word_recolour]
          simp [Vertex.recolour, Vertex.rename, Vertex.graft, Vertex.insert, Vertex.close,
            Function.comp_def, Slice.redirect_whisker, Slice.redirect_cap]
      exact key _ (hG x).symm hv _
    | close v A B hv R =>
      have key : ∀ y, y = G'.partner x → ∀ (hv : v.slots = A ++ x :: y :: B)
          (hxy : e y = (e x).flip),
          Contract G' x ((⟦v⟧ ::ₘ R).map (recolourClass g hf))
            ((⟦v.close A x y B hv hxy⟧ ::ₘ R).map (recolourClass g hf)) := by
        rintro _ rfl hv hxy
        have hc' := Contract.close (G := G') (x := x) (v.recolour g hf) A B
          ((v.slots_recolour g hf).trans hv) (R.map (recolourClass g hf))
        simp only [Multiset.map_cons, recolourClass, Quotient.map_mk]
        refine (congrArg (fun q => Contract G' x _ (q ::ₘ _)) ?_).mp hc'
        refine Quotient.sound (.of_iso (Vertex.Iso.of_eq ?_ ?_))
        · simp [Vertex.recolour, Vertex.rename, Vertex.close]
        · rw [Vertex.word_recolour]
          simp [Vertex.recolour, Vertex.rename, Vertex.close, Function.comp_def,
            Slice.redirect_cap]
      exact key _ (hG x).symm hv _

end CodeValue

namespace LinkDiagram

open SlicedTangle CodeValue

variable {κ κ' : Type}

/-- A value of a code, with new colours, is a value of the code coloured by them. -/
theorem HasValue.recolour {D : LinkDiagram} (C : D.Colouring κ) (C' : D.Colouring κ') (g : κ → κ')
    (hcol : ∀ x, C'.colour x = g (C.colour x))
    (hcirc : @circleColours D κ' C' = (@circleColours D κ C).map g) {w : Word κ}
    (h : @HasValue D κ C w) : @HasValue D κ' C' (w.map (Slice.redirect g fun _ => false)) := by
  have hf : ∀ x, @slotEnd D κ' C' x = redirectEnd g (fun _ => false) (@slotEnd D κ C x) := fun x =>
    Prod.ext (hcol x) (Bool.false_xor _).symm
  have := Value.recolour g hf (G' := @codeEdges D κ' C') (fun _ => rfl) h
  refine (congrArg (fun S => Value _ S _) ?_).mp this
  simp only [codeState, Multiset.map_add, Multiset.map_coe, List.map_map, hcirc, Multiset.map_map]
  refine congrArg₂ (· + ·) (congrArg _ (List.map_congr_left fun c _ => ?_))
    (Multiset.map_congr rfl fun k _ => ?_)
  · refine Quotient.sound (.of_iso (.of_eq (by simp [crossingVertex, crossingSlots,
      Vertex.recolour, Vertex.rename]) ?_))
    simp [crossingVertex, Vertex.word_recolour, Slice.redirect, Generator.redirect, redirectEnd,
      leftColour, rightColour, hcol]
  · exact Quotient.sound (.of_iso (.of_eq rfl (by
      simp [circleVertex, Vertex.word_recolour, Slice.redirect, Generator.redirect, redirectEnd])))

end LinkDiagram

end Canon
