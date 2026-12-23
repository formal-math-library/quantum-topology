/-
A 2-cell of any shape is represented through values on sentences out of the unit.
-/
import Canon.Lemmas.BordismPresentation.Generation.Bending
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.BendContexts
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.SentenceValues

/-!
# Representing 2-cells through values on sentences out of the unit

Values on sentences out of the unit determine, for a 2-cell between sentences with any source,
the 2-cell that agrees with it, provided that the generating objects are dual to themselves by
sentences with cusps isomorphic to identities: out of the unit it is the value itself, and the
source is moved to the target by bending.  So the values of all generators may be read off from
the values on sentences out of the unit, and agreement may be tested in one bent context.

## Main definitions

* `ShortProofs.TuraevViroExtended.bendContext`: bending as a context.
* `ShortProofs.TuraevViroExtended.SentenceValues.Represented`: every 2-cell out of a word has
  exactly one 2-cell agreeing with it.

## Main results

* `SentenceValues.agree_of_bend`, `SentenceValues.Represented.agree_of_value_eq`: the tests.
* `SentenceValues.represented`: every word is represented.
-/

universe w v u₁ w' v' u₁' u

open CategoryTheory Bicategory BordismPresentation.Generation
open scoped CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {a a' b d z A A' : FreeMonoidalCategory G₀}

section Bijective

variable {B : Type*} [Bicategory B] {p q : B} {f g : p ⟶ q}

/-- Whiskering by a 1-cell isomorphic to an identity is bijective. -/
theorem bijective_whiskerLeft_of_iso {h : p ⟶ p} (φ : h ≅ 𝟙 p) :
    Function.Bijective fun η : f ⟶ g => h ◁ η := by
  have e : (fun η : f ⟶ g => h ◁ η) =
      Iso.homCongr (whiskerRightIso φ f ≪≫ λ_ f).symm (whiskerRightIso φ g ≪≫ λ_ g).symm :=
    funext fun η => by
      simpa using (Iso.eq_comp_inv (whiskerRightIso φ g)).2 (whisker_exchange φ.hom η)
  rw [e]
  exact Equiv.bijective _

/-- The same on the other side. -/
theorem bijective_whiskerRight_of_iso {h : q ⟶ q} (φ : h ≅ 𝟙 q) :
    Function.Bijective fun η : f ⟶ g => η ▷ h := by
  have e : (fun η : f ⟶ g => η ▷ h) =
      Iso.homCongr (whiskerLeftIso f φ ≪≫ ρ_ f).symm (whiskerLeftIso g φ ≪≫ ρ_ g).symm :=
    funext fun η => by
      simpa using (Iso.eq_comp_inv (whiskerLeftIso g φ)).2 (whisker_exchange η φ.hom).symm
  rw [e]
  exact Equiv.bijective _

end Bijective

section Operation

variable {N : SymMonBicat.{w, v, u₁}} {o : G₀ → N.carrier}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g)}

/-- An operation conjugate to a bijective one is bijective. -/
theorem PartOperation.Conj.bijective {x y : FreeMonoidalCategory G₀}
    {F G : PartOperation N o m a b x y} (h : PartOperation.Conj t F G) {f g : BinarySentence G₁ a b}
    (hG : Function.Bijective (G.map (f := f) (g := g))) :
    Function.Bijective (F.map (f := f) (g := g)) := by
  obtain ⟨φ, -, hn⟩ := h
  have e : F.map (f := f) (g := g) = (Iso.homCongr (φ f) (φ g)).symm ∘ G.map := funext fun η => by
    simpa [Iso.homCongr] using (Iso.eq_comp_inv _).2 (hn η)
  rw [e]
  exact (Equiv.bijective _).comp hG

/-- A sentence before which a sentence isomorphic to an identity is put keeps its value. -/
theorem nonempty_iso_tensorId_comp {x : FreeMonoidalCategory G₀}
    {h : BinarySentence G₁ a a}
    (hh : Nonempty (N.evalSentence o m h ≅ N.evalSentence o m (BinarySentence.id a)))
    (k : BinarySentence G₁ x (a.tensor d)) :
    Nonempty (N.evalSentence o m k ≅
      N.evalSentence o m ((h.tensor (BinarySentence.id d)).comp k)) := by
  obtain ⟨φ⟩ := hh
  exact ⟨(N.evalSymbol₂ o m (.leftUnitComp k)).symm ≪≫
    whiskerLeftIso (N.evalSentence o m k) (N.evalSymbol₂ o m (.tensorUnit a d)) ≪≫
    whiskerLeftIso (N.evalSentence o m k) (N.monoidal.tensorHomIso φ.symm (Iso.refl _))⟩

end Operation

/-- The context in which a part out of `z ⊗ A` is bent to one out of `z`. -/
def bendContext (c : BinarySentence G₁ .unit (A.tensor A')) (z b : FreeMonoidalCategory G₀) :
    Context G₁ z (b.tensor A') (z.tensor A) b :=
  .leftOf (BinarySentence.id A') (.after (bendIn c z) .hole)

namespace SentenceValues

variable {N : SymMonBicat.{w, v, u₁}} {oN : G₀ → N.carrier}
  {mN : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord oN a ⟶ N.evalWord oN b)}
  {M : SymMonBicat.{w', v', u₁'}} {oM : G₀ → M.carrier}
  {mM : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (M.evalWord oM a ⟶ M.evalWord oM b)}
  {tN : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence oN mN f ⟶ N.evalSentence oN mN g)}
  {tM : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (M.evalSentence oM mM f ⟶ M.evalSentence oM mM g)}
  (τ : SentenceValues tN tM) {f g : BinarySentence G₁ a b}
  {η : N.evalSentence oN mN f ⟶ N.evalSentence oN mN g}
  {x : M.evalSentence oM mM f ⟶ M.evalSentence oM mM g}

/-- Values in a context are values in a coherently conjugate one. -/
theorem value_map_of_conj {y : FreeMonoidalCategory G₀} {K K' : Context G₁ .unit y a b}
    (h : PartOperation.Conj (N := (freeOf (WithGenerator G₂ f g)).freeQuotient)
      (o := (freeOf (WithGenerator G₂ f g)).freeModel.obj)
      (m := fun e => (freeOf (WithGenerator G₂ f g)).freeModel.hom e)
      (fun e => (freeOf (WithGenerator G₂ f g)).freeModel.hom₂ e) K.op K'.op)
    (hK : τ.value _ _ (K'.map N oN mN η) = K'.map M oM mM x) :
    τ.value _ _ (K.map N oN mN η) = K.map M oM mM x := by
  obtain ⟨p, q, hp, hq, h'⟩ := exists_paragraphs_of_conj h
  exact τ.value_map_of_isConjugation hp hq h' hK

open ParagraphIsomorphic in
/-- A sentence out of the unit into a product with the unit is the right unit followed by a
sentence tensored with the unit. -/
theorem exists_paragraphIsomorphic_tensorLeft (l : BinarySentence G₁ .unit (.tensor .unit d)) :
    ∃ w : BinarySentence G₁ .unit d, ParagraphIsomorphic N oN mN tN l
      (((BinarySentence.id .unit).tensor w).comp (.word (.sym (.rightUnitor .unit)))) := by
  let r' : BinarySentence G₁ (FreeMonoidalCategory.unit.tensor .unit) .unit :=
    .word (.symInv (.rightUnitor .unit))
  let l₁ : BinarySentence G₁ (FreeMonoidalCategory.unit.tensor d) d :=
    .word (.sym (.leftUnitor d))
  let l₀' : BinarySentence G₁ .unit (FreeMonoidalCategory.unit.tensor .unit) :=
    .word (.symInv (.leftUnitor .unit))
  refine ⟨l₁.comp (l.comp (r'.comp l₀')), ?_⟩
  have h₁ : ParagraphIsomorphic N oN mN tN
      ((BinarySentence.id (FreeMonoidalCategory.unit : FreeMonoidalCategory G₀)).tensor
        (l₁.comp (l.comp (r'.comp l₀')))) (l.comp r') := by
    refine (id_comp _).symm.trans ?_
    refine ((ofSymbol (.unit (.leftUnitor d))).comp (refl _)).trans ?_
    refine (assoc _ _ _).trans ?_
    refine ((ParagraphIsomorphic.refl _).comp (ofSymbol (.leftUnitNat _)).symm).trans ?_
    refine ((refl _).comp (assoc _ _ _)).trans ?_
    refine (assoc _ _ _).symm.trans ?_
    refine ((ofSymbol (.unit (.leftUnitor d))).symm.comp (refl _)).trans ?_
    refine (id_comp _).trans ((assoc _ _ _).trans ((refl _).comp ?_))
    exact (assoc _ _ _).trans
      (((refl _).comp (ofSymbol (.unit (.leftUnitor .unit))).symm).trans (comp_id _))
  refine ((comp_id l).symm.trans
    ((ParagraphIsomorphic.refl l).comp (ofSymbol (.unit (.rightUnitor .unit))))).trans ?_
  exact (assoc _ _ _).symm.trans (h₁.symm.comp (refl _))

open PartOperation in
/-- Out of the unit the value agrees. -/
theorem agree_value {f g : BinarySentence G₁ .unit b}
    (η : N.evalSentence oN mN f ⟶ N.evalSentence oN mN g) : τ.Agree η (τ.value f g η) := by
  refine τ.agree_of_part fun d l => ?_
  obtain ⟨w, ⟨φ, -⟩⟩ := exists_paragraphIsomorphic_tensorLeft (tN := tN) l
  let K : Context G₁ .unit (b.tensor d) .unit b :=
    .before (((BinarySentence.id b).tensor w).comp (.word (.sym (.rightUnitor b)))) .hole
  refine τ.value_part_of_iso φ (τ.value_map_of_conj (K' := K) ?_ ?_)
  · exact (((conj_assocAfter ((BinarySentence.id .unit).tensor w)
        (.word (.sym (.rightUnitor .unit)))).symm.precomp
        (tensorRight (BinarySentence.id d)))).trans
      (((conj_slide w).symm.context (.after (.word (.sym (.rightUnitor .unit))) .hole)).trans
        (((conj_assocMiddle ((BinarySentence.id b).tensor w)
            (.word (.sym (.rightUnitor .unit)))).precomp
            (tensorRight (BinarySentence.id .unit))).trans
          ((conj_rightUnit.context (.before ((BinarySentence.id b).tensor w) .hole)).trans
            (conj_assocBefore _ _))))
  · exact τ.value_whiskerRight _ f g η

/-- Every 2-cell between sentences out of `a` has exactly one 2-cell agreeing with it. -/
def Represented (a : FreeMonoidalCategory G₀) : Prop :=
  ∀ (b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b)
    (η : N.evalSentence oN mN f ⟶ N.evalSentence oN mN g), ∃! x, τ.Agree η x

/-- The unit is represented. -/
theorem represented_unit : τ.Represented .unit := fun _ f g η =>
  ⟨τ.value f g η, τ.agree_value η, fun _ hx => (hx _ .hole).symm⟩

open PartOperation in
/-- Agreement may be tested after the first leg of a retraction. -/
theorem agree_of_afterSentence (l : BinarySentence G₁ a' a) (l' : BinarySentence G₁ a a')
    (e : Nonempty (N.evalSentence oN mN (l.comp l') ≅ N.evalSentence oN mN (BinarySentence.id a)))
    (h : τ.Agree (f := f.comp l) (g := g.comp l) (N.evalSentence oN mN l ◁ η)
      (M.evalSentence oM mM l ◁ x)) : τ.Agree η x := by
  refine τ.agree_of_part fun d k => ?_
  obtain ⟨φ⟩ := nonempty_iso_tensorId_comp e k
  refine τ.value_part_of_iso φ
    (τ.value_map_of_conj (K' := .after l (.after l' (Context.part d k))) ?_
      (h _ (.after l' (Context.part d k))))
  exact (((conj_assocAfter l l').context (Context.part d k)).trans
    (((conj_after_tensorId (l.comp l') d).context (.after k .hole)).trans
      ((conj_assocAfter ((l.comp l').tensor (BinarySentence.id d)) k).precomp
        (tensorRight (BinarySentence.id d))))).symm

/-- Representability passes along an equivalence of words. -/
theorem Represented.of_retraction {τ : SentenceValues tN tM} (h : τ.Represented a')
    (l : BinarySentence G₁ a' a) (l' : BinarySentence G₁ a a')
    (eN : Nonempty (N.evalSentence oN mN (l.comp l') ≅ N.evalSentence oN mN (BinarySentence.id a)))
    (eM : Nonempty (M.evalSentence oM mM (l.comp l') ≅ M.evalSentence oM mM (BinarySentence.id a)))
    (eM' : Nonempty
      (M.evalSentence oM mM (l'.comp l) ≅ M.evalSentence oM mM (BinarySentence.id a'))) :
    τ.Represented a := by
  intro b f g η
  have two {p q : FreeMonoidalCategory G₀} (i : BinarySentence G₁ p q)
      (j : BinarySentence G₁ q p)
      (he : Nonempty (M.evalSentence oM mM (i.comp j) ≅ M.evalSentence oM mM (BinarySentence.id q)))
      (f g : BinarySentence G₁ q b) :
      Function.Bijective fun z : M.evalSentence oM mM f ⟶ M.evalSentence oM mM g =>
        M.evalSentence oM mM j ◁ M.evalSentence oM mM i ◁ z :=
    (PartOperation.conj_assocAfter (t := tM) i j).bijective
      (bijective_whiskerLeft_of_iso he.some)
  obtain ⟨y, hy, hy'⟩ := h b (f.comp l) (g.comp l) (N.evalSentence oN mN l ◁ η)
  obtain ⟨x, hx⟩ := (two l l' eM f g).surjective (M.evalSentence oM mM l' ◁ y)
  have e : M.evalSentence oM mM l ◁ x = y :=
    Function.Injective.of_comp (f := fun z => M.evalSentence oM mM l ◁ z)
      (g := fun z => M.evalSentence oM mM l' ◁ z) (two l' l eM' (f.comp l) (g.comp l)).injective hx
  refine ⟨x, τ.agree_of_afterSentence l l' eN (e ▸ hy), fun x' hx' => ?_⟩
  exact Function.Injective.of_comp (f := fun z => M.evalSentence oM mM l' ◁ z)
    (g := fun z => M.evalSentence oM mM l ◁ z) (two l l' eM f g).injective
    ((hy' _ fun w K => hx' w (.after l K)).trans e.symm)

variable (c : BinarySentence G₁ .unit (A.tensor A')) (ev : BinarySentence G₁ (A'.tensor A) .unit)

open PartOperation in
/-- Agreement may be tested after bending. -/
theorem agree_of_bend {f g : BinarySentence G₁ (z.tensor A) b}
    {η : N.evalSentence oN mN f ⟶ N.evalSentence oN mN g}
    {x : M.evalSentence oM mM f ⟶ M.evalSentence oM mM g}
    (e : Nonempty (N.evalSentence oN mN (bendCusp c ev z) ≅
      N.evalSentence oN mN (BinarySentence.id (z.tensor A))))
    (h : τ.Agree ((bendContext c z b).map N oN mN η) ((bendContext c z b).map M oM mM x)) :
    τ.Agree η x := by
  refine τ.agree_of_part fun d k => ?_
  obtain ⟨φ⟩ := nonempty_iso_tensorId_comp e k
  refine τ.value_part_of_iso φ (τ.value_map_of_conj
    (K' := .leftOf (BinarySentence.id A') (.after (bendIn c z)
      (.leftOf (BinarySentence.id A) (.before (bendOut ev b) (Context.part d k))))) ?_
    (h _ (.leftOf (BinarySentence.id A) (.before (bendOut ev b) (Context.part d k)))))
  exact (((conj_bend_bendBack c ev).context (Context.part d k)).trans
    (((conj_after_tensorId (bendCusp c ev z) d).context (.after k .hole)).trans
      ((conj_assocAfter ((bendCusp c ev z).tensor (BinarySentence.id d)) k).precomp
        (tensorRight (BinarySentence.id d))))).symm

/-- Representability passes from `z` to `z ⊗ A` by bending. -/
theorem Represented.tensor {τ : SentenceValues tN tM} (h : τ.Represented z)
    (eN : Nonempty (N.evalSentence oN mN (bendCusp c ev z) ≅
      N.evalSentence oN mN (BinarySentence.id (z.tensor A))))
    (eM : Nonempty (M.evalSentence oM mM (bendCusp c ev z) ≅
      M.evalSentence oM mM (BinarySentence.id (z.tensor A))))
    (eM' : ∀ b, Nonempty (M.evalSentence oM mM (bendCusp' c ev b) ≅
      M.evalSentence oM mM (BinarySentence.id (b.tensor A')))) :
    τ.Represented (z.tensor A) := by
  intro b f g η
  let B := (bendContext (G₁ := G₁) c z b).op (N := M) (o := oM) (m := mM)
  let B' := (Context.leftOf (BinarySentence.id A) (.before (bendOut ev b) .hole) :
    Context G₁ (z.tensor A) b z (b.tensor A')).op (N := M) (o := oM) (m := mM)
  have h₁ : Function.Bijective ((B.andThen B').map (f := f) (g := g)) :=
    (PartOperation.conj_bend_bendBack (t := tM) c ev).bijective
      (bijective_whiskerLeft_of_iso eM.some)
  have h₂ : Function.Bijective ((B'.andThen B).map (f := B.plug f) (g := B.plug g)) :=
    (PartOperation.conj_bendBack_bend (t := tM) c ev).bijective
      (bijective_whiskerRight_of_iso (eM' b).some)
  obtain ⟨y, hy, hy'⟩ := h _ _ _ ((bendContext c z b).map N oN mN η)
  obtain ⟨x, hx⟩ := h₁.surjective (B'.map y)
  have e : B.map x = y :=
    Function.Injective.of_comp (f := B.map) (g := B'.map) h₂.injective hx
  subst e
  refine ⟨x, τ.agree_of_bend c ev eN hy, fun x' hx' => ?_⟩
  exact Function.Injective.of_comp (f := B'.map) (g := B.map) h₁.injective
    (hy' _ fun w K => hx' w (.leftOf (BinarySentence.id A') (.after (bendIn c z) K)))

/-- An equality of values in a context in which 2-cells of `M` are determined gives agreement. -/
theorem Represented.agree_of_value_eq {τ : SentenceValues tN tM} (h : τ.Represented a)
    {y : FreeMonoidalCategory G₀} (K : Context G₁ .unit y a b)
    (hK : Function.Injective (K.map M oM mM (f := f) (g := g)))
    (hx : τ.value _ _ (K.map N oN mN η) = K.map M oM mM x) : τ.Agree η x := by
  obtain ⟨x', h', -⟩ := h b f g η
  exact hK ((h' y K).symm.trans hx) ▸ h'

/-- Every word may be moved to the target if every generating object may. -/
theorem represented_tensor
    (h : ∀ (x : G₀) (z : FreeMonoidalCategory G₀), τ.Represented z →
      τ.Represented (z.tensor (.of x))) :
    ∀ w z : FreeMonoidalCategory G₀, τ.Represented z → τ.Represented (z.tensor w)
  | .of x, z, hz => h x z hz
  | .unit, z, hz =>
    hz.of_retraction (.word (.sym (.rightUnitor z))) (.word (.symInv (.rightUnitor z)))
      ⟨N.evalSymbol₂ oN mN (.counit (.rightUnitor z))⟩
      ⟨M.evalSymbol₂ oM mM (.counit (.rightUnitor z))⟩
      ⟨(M.evalSymbol₂ oM mM (.unit (.rightUnitor z))).symm⟩
  | .tensor w₁ w₂, z, hz =>
    (represented_tensor h w₂ _ (represented_tensor h w₁ z hz)).of_retraction
      (.word (.sym (.assoc z w₁ w₂))) (.word (.symInv (.assoc z w₁ w₂)))
      ⟨N.evalSymbol₂ oN mN (.counit (.assoc z w₁ w₂))⟩
      ⟨M.evalSymbol₂ oM mM (.counit (.assoc z w₁ w₂))⟩
      ⟨(M.evalSymbol₂ oM mM (.unit (.assoc z w₁ w₂))).symm⟩

/-- **Representability.**  Every word is represented if every generating object may be bent. -/
theorem represented (h : ∀ (x : G₀) (z : FreeMonoidalCategory G₀), τ.Represented z →
    τ.Represented (z.tensor (.of x))) (a : FreeMonoidalCategory G₀) : τ.Represented a :=
  (τ.represented_tensor h a .unit τ.represented_unit).of_retraction
    (.word (.sym (.leftUnitor a))) (.word (.symInv (.leftUnitor a)))
    ⟨N.evalSymbol₂ oN mN (.counit (.leftUnitor a))⟩
    ⟨M.evalSymbol₂ oM mM (.counit (.leftUnitor a))⟩
    ⟨(M.evalSymbol₂ oM mM (.unit (.leftUnitor a))).symm⟩

end SentenceValues

end ShortProofs.TuraevViroExtended
