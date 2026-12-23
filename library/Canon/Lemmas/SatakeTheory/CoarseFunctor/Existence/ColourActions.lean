import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.FamiliesOfPairs
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadingTransport
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FixedColour
import Canon.Lemmas.SatakeTheory.Tori.Scalars.FullTransports
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SelfTransport

/-!
# A fixed colour acting on modules with labels

A colour `C` with labels `Q` acts on the modules with labels `J`, naturally in the labels `J`.  This
is compatible with the pullback of a module without labels to the labels `J`, and with the values of
colours: a colour followed by `C` is the convolution of both.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main definitions and results

* `SatakeTheory.ColourEmbedding.ActsByConvolution`: colours act on the values of colours by
  convolution, as on the values on an object.
* `SatakeTheory.CoarseFunctor.IsColourAction`: a colour acts with given values.
* `SatakeTheory.CoarseFunctor.IsCouniversalAction`: an arrow `C · F ⟶ G` is couniversal for the
  action of `C`, also after further labels are added.
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalentOver_addInFront`: labels are added before or after
  a colour acts.
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalentOver_orbit_convolve`: a colour acts on the values
  of colours.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

section

open NewLabels

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}

/-- **Further colours act on the values of colours by convolution.** -/
def ColourEmbedding.ActsByConvolution (Y : ColourEmbedding q r col) : Prop :=
  ∀ ⦃K : SSet.{w}⦄ ⦃t : K ⟶ nerve (NewLabels.{w} 0 × NewLabels.{w} 0)⦄ ⦃v v' : K ⟶ newColours r⦄,
    v ≫ pullback.snd _ _ = t ≫ nerveMap besideColour →
    v' ≫ pullback.snd _ _ = t ≫ nerveMap (union ⋙ over (PlainOperator.moduleObject 0)) →
    IsTransportOf r convolve t (v ≫ pullback.fst _ _) (v' ≫ pullback.fst _ _) → ∀ ⦃a : K ⟶ E⦄,
    IsTransportOf q actBeside t (v ≫ Y.orbit ≫ pullback.fst _ _) a →
      AreNaturallyEquivalentOver q a (v' ≫ Y.orbit ≫ pullback.fst _ _)

/-- They do so on the values on an object. -/
theorem OrbitEmbedding.actsByConvolution (hq : IsCoCartesianFibration q)
    {y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
    (Y : OrbitEmbedding q r col y) : Y.ActsByConvolution :=
  fun _ _ _ _ hv hv' hvv' _ ha => Y.areNaturallyEquivalentOver_besideColour hq hv hv' hvv' ha

end

namespace CoarseFunctor

open NewLabels

variable {E R K : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}

section Actions

variable (q) in
/-- The modules with `n` labels. -/
abbrev modulesOver (n : ℕ) : SSet.{w} :=
  fibre q (nerveEquiv.symm (PlainOperator.moduleObject n))

variable {Q : NewLabels.{w} 0}

variable (q col) in
/-- The colour `C` acts by the operation `f` on the modules with `n` labels, with the values `a`. -/
def IsColourAction (C : (fibre r (nerveEquiv.symm (colour.obj Q)) : SSet.{w}) _⦋0⦌) {n k : ℕ}
    (f : (⟨colour.obj Q, n⟩ : PlainOperator.{w}) ⟶ PlainOperator.moduleObject k)
    (a : modulesOver q n ⟶ modulesOver q k) : Prop :=
  ∃ g : modulesOver q n ⟶ fibre q (nerveEquiv.symm (⟨colour.obj Q, n⟩ : PlainOperator.{w})),
    Carries q (x := (⟨colour.obj Q, n⟩ : PlainOperator.{w}))
      (y := PlainOperator.moduleObject n) (ModuleFibre.forgetColours (colour.obj Q) n) g (𝟙 _) ∧
    AreNaturallyEquivalentOver r (g ≫ (fibre q _).ι ≫ col) (SSet.const C.1) ∧
    Carries q f g a

variable (q col) in
/-- The arrow `ε` from the value `C · F` to a module `G` with the labels `Q` is couniversal for the
action of `C`, also after any further labels are added. -/
def IsCouniversalAction
    (C : (fibre r (nerveEquiv.symm (colour.obj Q)) : SSet.{w}) _⦋0⦌)
    {b : modulesOver q 0 ⟶ modulesOver q (Q.card + 1)}
    {F : HomotopyCategory ((truncation 2).obj (modulesOver q 0))}
    {G : HomotopyCategory ((truncation 2).obj (modulesOver q (Q.card + 1)))}
    (ε : (mapHo b).obj F ⟶ G) : Prop :=
  ∀ (J : NewLabels.{w} 0) {p : modulesOver q 0 ⟶ modulesOver q (J.card + 1)}
    {a : modulesOver q (J.card + 1) ⟶ modulesOver q (J.card + Q.card + 1 + 1)}
    {ψ : modulesOver q (Q.card + 1) ⟶ modulesOver q (J.card + Q.card + 1 + 1)},
    Carries q (LabelledOperator.toRelabel.app (alone.obj J)) (𝟙 _) p →
    Carries q ((addInFront Q).app J) (𝟙 _) ψ →
    IsColourAction q col C (actBeside.app (J, Q)) a →
    ∀ (α : mapHo p ⋙ mapHo a ≅ mapHo b ⋙ mapHo ψ) (W), Function.Bijective
      fun g : W ⟶ (mapHo p).obj F => (mapHo a).map g ≫ α.hom.app F ≫ (mapHo ψ).map ε

end Actions

variable (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
  (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
  (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q (nerve.edgeMk f) F ∧
          IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol _) F))
  {Q : NewLabels.{w} 0} {t : K ⟶ nerve (NewLabels.{w} 0)} {c : K ⟶ R} {x a : K ⟶ E}

include hq hr hcol hcc hid

/-- **Further labels may be added before or after a colour acts.**  The module `m₀` without labels
is pulled back to the labels `J`, a colour with the labels `Q` stands beside it and acts. -/
theorem areNaturallyEquivalentOver_addInFront {m₀ m x₀ a₀ z : K ⟶ E}
    (hm : IsTransportOf q (Functor.whiskerLeft alone LabelledOperator.toRelabel) t m₀ m)
    (hx : IsTransportOf q (Functor.whiskerRight (forgetBeside Q) LabelledOperator.relabel) t x m)
    (hxc : AreNaturallyEquivalentOver r (x ≫ col) c)
    (ha : IsTransportOf q (Functor.whiskerLeft (followedBy Q) actBeside) t x a)
    (hx₀ : IsTransportOf q (Functor.whiskerRight (forgetBeside Q) LabelledOperator.proj) t x₀ m₀)
    (hxc₀ : AreNaturallyEquivalentOver r (x₀ ≫ col) c)
    (ha₀ : IsTransportOf q (actAlone Q) t x₀ a₀) (hz : IsTransportOf q (addInFront Q) t a₀ z) :
    AreNaturallyEquivalentOver q a z := by
  have := hq.1
  have hx₀q : x₀ ≫ q = t ≫ nerveMap ((followedBy Q ⋙ besideColour) ⋙ LabelledOperator.proj) := by
    obtain ⟨H, hH, rfl, -⟩ := hx₀
    rw [Category.assoc, hH, ι₀_comp_assoc, ι₀_nerveHomotopy]
  obtain ⟨y, hy⟩ := exists_isTransportOf hq
    (Functor.whiskerLeft (followedBy Q ⋙ besideColour) LabelledOperator.toRelabel) _ _ hx₀q
  obtain ⟨n, hn⟩ := exists_isTransportOf hq
    (Functor.whiskerRight (forgetBeside Q) LabelledOperator.relabel) y _ hy.comp_eq
  have hyx : AreNaturallyEquivalentOver q y x := by
    refine areNaturallyEquivalentOver_of_isTransportOf (δ := Functor.whiskerRight (forgetBeside Q)
      LabelledOperator.relabel) hcol hq hr hcc (fun J => ?_) hn hx ?_ ?_
    · exact hid (LabelledOperator.relabel.map ((forgetBeside Q).app J)) (fun _ => rfl)
        Function.bijective_id
    · have h := hy.comp_right hcol hcc
      have hα : Functor.whiskerRight (Functor.whiskerLeft (followedBy Q ⋙ besideColour)
          LabelledOperator.toRelabel) PlainOperator.colours = 𝟙 ((followedBy Q ⋙ besideColour) ⋙
            LabelledOperator.proj ⋙ PlainOperator.colours) := NatTrans.ext (funext fun _ => rfl)
      have h' : IsTransportOf r (𝟙 ((followedBy Q ⋙ besideColour) ⋙
        LabelledOperator.proj ⋙ PlainOperator.colours)) _ _ _ := hα ▸ h
      exact CatTransfer.areNaturallyEquivalentOver_trans hr
        (CatTransfer.areNaturallyEquivalentOver_symm hr (h'.equivalent_of_id hr))
          (CatTransfer.areNaturallyEquivalentOver_trans hr hxc₀
            (CatTransfer.areNaturallyEquivalentOver_symm hr hxc))
    · have h := hy.comp hq.1 hn
      rw [Functor.whiskerLeft_comp_whiskerRight] at h
      exact h.equivalent hq (hx₀.comp hq.1 hm) (CatTransfer.areNaturallyEquivalentOver_rfl _)
  obtain ⟨b, hb⟩ := exists_isTransportOf hq (Functor.whiskerLeft (followedBy Q) actBeside) y _
    hy.comp_eq
  have h := hy.comp hq.1 hb
  rw [← actAlone_comp_addInFront] at h
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    (ha.equivalent hq hb (CatTransfer.areNaturallyEquivalentOver_symm hq hyx))
    (h.equivalent hq (ha₀.comp hq.1 hz) (CatTransfer.areNaturallyEquivalentOver_rfl _))

/-- **A fixed colour acts on the values of colours by convolution.**  The colours `v` consist of the
colours `k` and of the fixed colour `c`, and `v'` are their convolutions. -/
theorem areNaturallyEquivalentOver_orbit_convolve {Y : ColourEmbedding q r col}
    (hY : Y.ActsByConvolution) {k v v' : K ⟶ newColours r}
    (hv : IsTransportOf (pullback.snd r (nerveMap LabelledOperator.colours)) (forgetBeside Q) t v k)
    (hvc : AreNaturallyEquivalentOver r (v ≫ Y.kept) c)
    (hv' : v' ≫ pullback.snd _ _ = t ≫ nerveMap (followedBy Q ⋙ union ⋙ alone))
    (hvv' : IsTransportOf r (Functor.whiskerLeft (followedBy Q) convolve) t (v ≫ pullback.fst _ _)
      (v' ≫ pullback.fst _ _))
    (hx : IsTransportOf q (Functor.whiskerRight (forgetBeside Q) LabelledOperator.relabel) t x
      (k ≫ Y.orbit ≫ pullback.fst _ _))
    (hxc : AreNaturallyEquivalentOver r (x ≫ col) c)
    (ha : IsTransportOf q (Functor.whiskerLeft (followedBy Q) actBeside) t x a) :
    AreNaturallyEquivalentOver q a (v' ≫ Y.orbit ≫ pullback.fst _ _) := by
  have := hq.1
  have := hr.1
  have sE := IsPullback.of_hasPullback q (nerveMap LabelledOperator.relabel.{w})
  have hvo : IsTransportOf q (Functor.whiskerRight (forgetBeside Q) LabelledOperator.relabel) t
      (v ≫ Y.orbit ≫ pullback.fst _ _) (k ≫ Y.orbit ≫ pullback.fst _ _) := by
    have h := (hv.comp_over Y.orbit_comp fun e => Y.isCoCartesianEdge_orbit).comp_right (q' := q)
      pullback.condition fun e he => hq.isCoCartesianEdge_app_of_isPullback sE he
    simpa only [Category.assoc] using h
  have hvx : AreNaturallyEquivalentOver q x (v ≫ Y.orbit ≫ pullback.fst _ _) := by
    refine areNaturallyEquivalentOver_of_isTransportOf hcol hq hr hcc (fun J => ?_) hx hvo ?_
      (CatTransfer.areNaturallyEquivalentOver_rfl _)
    · exact hid (LabelledOperator.relabel.map ((forgetBeside Q).app J)) (fun _ => rfl)
        Function.bijective_id
    · have e := CatTransfer.areNaturallyEquivalentOver_comp_left v Y.orbit_kept
      simp only [Category.assoc]
      exact CatTransfer.areNaturallyEquivalentOver_trans hr hxc
        (CatTransfer.areNaturallyEquivalentOver_symm hr
          (CatTransfer.areNaturallyEquivalentOver_trans hr e hvc))
  obtain ⟨a', ha'⟩ := exists_isTransportOf hq (Functor.whiskerLeft (followedBy Q) actBeside)
    (v ≫ Y.orbit ≫ pullback.fst _ _) t hvo.start_comp_eq
  exact CatTransfer.areNaturallyEquivalentOver_trans hq (ha.equivalent hq ha' hvx)
    (hY hv.start_comp_eq hv' hvv'.of_whiskerLeft ha'.of_whiskerLeft)

end CoarseFunctor

end SatakeTheory
