import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Circle
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Slides

/-!
# Interchange of two removals at a closed pair, and extra circles

Two removals commute compatibly with reduction where the first closes a pair, as this is the passage
of a circle past a removal. Passing circles also shows that compatibility of the interchange at a
normal form persists when a circle is added.

## Main definitions

* `ElbowMove.circlePair`: a circle passes two layers.

## Main results

* `PairNormal.compatibleAt_natEv_ev_closed`: the interchange where the first removal closes a pair.
* `PairNormal.compatibleAt_natEv_ev_addLoop`: the interchange with one more circle.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- A pair inserted and removed at the head commutes with two layers. -/
def ElbowMove.circlePair {L L' L'' : List O} (f : Layer (ElbowLayer a b) L L')
    (g : Layer (ElbowLayer a b) L' L'') :
    ElbowMove a b (.cons f (.cons g (.cons (.of (.coev L'')) (.single (.of (.ev L''))))))
      (.cons (.of (.coev L)) (.cons (.of (.ev L)) (.cons f (.single g)))) :=
  .trans (.prepend f (.circle g)) (.append (.circle f) (.single g))

/-- A circle carries the interchange of a removal with a layer to itself. -/
theorem eval_prepend_natEv_circle (d : ElbowIsos obj a b e c) {L L' : List O}
    (f : Layer (ElbowLayer a b) L L') :
    (ElbowMove.prepend (.of (.coev (a :: b :: L)))
        (.prepend (.of (.ev (a :: b :: L))) (.natEv f))).eval d =
      (ElbowMove.trans (.symm (.circlePair (.cons a (.cons b f)) (.of (.ev L'))))
        (.trans (.append (.natEv f) (.cons (.of (.coev L')) (.single (.of (.ev L')))))
          (.circlePair (.of (.ev L)) f))).eval d := by
  have h := circleHeadNat_natural e c (evHeadNat e (f.eval obj (ElbowLayer.eval obj e c))).hom
  rw [circleHeadNat_comp e c (evHead e (nest obj L)) (f.eval obj (ElbowLayer.eval obj e c)),
    circleHeadNat_comp e c (tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b))
      (f.eval obj (ElbowLayer.eval obj e c)))) (evHead e (nest obj L'))] at h
  ext
  simp only [ElbowMove.circlePair, ElbowMove.eval, eval_circle, Iso.trans_hom, Iso.symm_hom]
  rw [eq_comm, Iso.inv_comp_eq]
  simp only [Iso.trans_hom, Layers.evalAppend]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun η => 𝟙 _ ⊗≫ η ⊗≫ 𝟙 _) h) ?_)
  all_goals
    dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, Layers.evalAppend, whiskerLeftIso,
      whiskerRightIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Iso.refl_hom, Iso.refl_inv]
    bicategory

namespace PairNormal

variable {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- A cell compatible behind a layer is compatible after its step up to relatedness. -/
theorem CompatibleAt.of_prepend_upTo (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) {L L' L'' : List O} {N : PairNormal a b L}
    {f : Layer (ElbowLayer a b) L L'} {p q : Layers (ElbowLayer a b) L' L''}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    {K : PairNormal a b L'}
    {η : N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ K.eval obj e c}
    (hf : StepsUpTo φ N f K η)
    (h : CompatibleAt φ N (p := .cons f p) (q := .cons f q)
      (whiskerLeftIso (f.eval obj (ElbowLayer.eval obj e c)) κ)) :
    CompatibleAt φ K κ := by
  obtain ⟨K', η', hf', hr⟩ := hf
  exact CompatibleAt.of_related H hφ hab (hr.symm H)
    (CompatibleAt.of_prepend (N := N) (f := f) hf' h)

/-- Exchanges behind a closed pair keep it closed. -/
theorem Related.exists_addPair_appendWord {L L' : List O} {N : PairNormal a b (a :: b :: L)}
    {K : PairNormal a b L} {ρ : N.eval obj e c ≅ K.addPair.eval obj e c}
    (h : Related obj e c N K.addPair ρ) (v : SwapWord L L') :
    ∃ ρ', Related obj e c (N.appendWord (.lift a (.lift b v))) (K.appendWord v).addPair ρ' :=
  ⟨_, (h.appendWord _).trans (Related.moveWord (obj := obj) (e := e) (c := c) (n := K.loops)
    (P := () :: K.pairs) (.trans (.liftComp a _ _) (.lift a (.liftComp b K.word v))))⟩

variable {d : ElbowIsos obj a b e c}

/-- Two removals interchange compatibly where the first closes a pair. -/
theorem compatibleAt_natEv_ev_closed (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) (hR : RobustMoves φ d) {K : List O} (N : PairNormal a b (a :: b :: K)) :
    CompatibleAt φ N.addPair ((ElbowMove.natEv (.of (.ev K))).eval d) := by
  refine CompatibleAt.of_prepend_upTo H hφ hab (stepsUpTo_coev N) ?_
  convert CompatibleAt.trans hab
    (CompatibleAt.symm H (Compatible.compatibleAt
      ((hR.natCoev (.of (.ev K))).moveAppend H hφ hab (.single (.of (.ev K)))).compatible N))
    (Compatible.compatibleAt (compatible_circle_ev H hφ hab d K) N) using 1
  ext
  simp [ElbowMove.circle, ElbowMove.eval]

/-- A circle passes a removal behind two letters compatibly with reduction. -/
theorem compatible_circle_cons_cons (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hR : RobustMoves φ d) (K : List O) :
    Compatible φ ((ElbowMove.circle (.cons a (.cons b (.of (.ev K))))).eval d) := by
  refine compatible_iff.2 fun N => ?_
  refine CompatibleAt.trans hab
    (Compatible.compatibleAt ((hR.natCoev (Layer.cons a (Layer.cons b (Layer.of (ElbowLayer.ev K))))
      ).moveAppend H hφ hab (.single (.of (.ev (a :: b :: K))))).compatible N) ?_
  obtain ⟨K₁, η, hf, hr⟩ := stepsUpTo_coev (φ := φ) (e := e) (c := c) N
  refine CompatibleAt.prepend H hφ hab hf (CompatibleAt.of_related H hφ hab hr
    (compatibleAt_natEv_cons_cons H hφ hab hR _ ?_))
  obtain ⟨ρ₁, h₁⟩ :=
      (Related.refl (obj := obj) (e := e) (c := c) N.addPair).exists_addPair_appendWord
    (.lift a (.swap b a (b :: K)))
  obtain ⟨ρ₂, h₂⟩ := h₁.exists_addPair_appendWord (.lift a (.lift a (.swap b b K)))
  obtain ⟨ρ₃, h₃⟩ := h₂.exists_addPair_appendWord (.swap a a (b :: b :: K))
  obtain ⟨ρ₄, h₄⟩ := h₃.exists_addPair_appendWord (.lift a (.swap a b (b :: K)))
  exact CompatibleAt.of_related H hφ hab h₄ (compatibleAt_natEv_ev_closed H hφ hab hR _)

/-- The interchange of two removals compatible at a normal form is compatible with one more
circle. -/
theorem compatibleAt_natEv_ev_addLoop (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) (hR : RobustMoves φ d) {K : List O}
    {N : PairNormal a b (a :: b :: a :: b :: K)}
    (h : CompatibleAt φ N ((ElbowMove.natEv (.of (.ev K))).eval d)) :
    CompatibleAt φ N.addLoop ((ElbowMove.natEv (.of (.ev K))).eval d) := by
  refine CompatibleAt.of_prepend_upTo H hφ hab (stepsUpTo_ev_addPair H hφ hab N) ?_
  refine CompatibleAt.of_prepend_upTo H hφ hab (stepsUpTo_coev N) ?_
  have hp := CompatibleAt.trans hab
    (Compatible.compatibleAt (Compatible.prepend H hφ hab
      (Layer.cons a (Layer.cons b (Layer.of (ElbowLayer.ev K))))
      (compatible_circle_ev H hφ hab d K)) N)
    (Compatible.compatibleAt (Compatible.append H hφ hab
      (compatible_circle_cons_cons H hφ hab hR K) (.single (.of (.ev K)))) N)
  have hq := CompatibleAt.trans hab
    (Compatible.compatibleAt (Compatible.prepend H hφ hab (Layer.of (ElbowLayer.ev (a :: b :: K)))
      (compatible_circle_ev H hφ hab d K)) N)
    (Compatible.compatibleAt (Compatible.append H hφ hab
      (compatible_circle_ev H hφ hab d (a :: b :: K)) (.single (.of (.ev K)))) N)
  have h' := CompatibleAt.trans hab (CompatibleAt.symm H hp)
    (CompatibleAt.trans hab
      (CompatibleAt.append H hφ hab h (.cons (.of (.coev K)) (.single (.of (.ev K)))))
      hq)
  have he := eval_prepend_natEv_circle d (Layer.of (ElbowLayer.ev (a := a) (b := b) K))
  exact (congrArg (CompatibleAt φ N) he).mpr h'

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
