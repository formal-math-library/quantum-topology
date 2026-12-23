import Canon.Lemmas.SatakeTheory.Existence.LinkedFamilies
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.VariablePower

/-!
# Powers with an exponent that is a quotient of constant labels

Let the exponent be a discrete right fibration all whose simplices over `K` are values of finitely
many sections over `K`, the labels.  The base change to `K` of the power with this exponent consists
of the families, one simplex for each label, that agree where the labels have the same value.

## Main results

* `SatakeTheory.exists_isPullback_linkedFamilies`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat

noncomputable section

namespace SatakeTheory

variable {N S A W K : SSet.{u}} {p : N ⟶ S} {J : Type} {t : K ⟶ S} {s : J → (K ⟶ N)}

/-- The vertices at which two labels have the same value. -/
def sameValue (s : J → (K ⟶ N)) (i j : J) : Set (K _⦋0⦌) :=
  {x | (s i).app _ x = (s j).app _ x}

/-- Labels that have the same value at the vertices of a simplex have the same value there. -/
theorem app_eq_of_mem_sameValue (hp : IsDiscreteRightFibration p) (hs : ∀ j, s j ≫ p = t)
    {n : SimplexCategoryᵒᵖ} (x : K.obj n) {i j : J} :
    x ∈ (fullSubcomplex K (sameValue s i j)).obj n ↔ (s i).app n x = (s j).app n x := by
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  refine ⟨fun hx => hp.eq_of_app_eq ?_ ?_, fun h v => ?_⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app ((hs i).trans (hs j).symm) _) x
  · rw [vertexOf_app, vertexOf_app]
    exact hx _
  · change (s i).app _ (K.map v.op x) = (s j).app _ (K.map v.op x)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]

/-- Every simplex of the exponent over `K` is the value of a label. -/
theorem exists_label_eq (hp : IsDiscreteRightFibration p) (hs : ∀ j, s j ≫ p = t)
    (hsurj : ∀ (x : K _⦋0⦌) (z : N _⦋0⦌), p.app _ z = t.app _ x → ∃ j, (s j).app _ x = z)
    {n : SimplexCategoryᵒᵖ} (x : K.obj n) (z : N.obj n) (h : p.app n z = t.app n x) :
    ∃ j, (s j).app n x = z := by
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  obtain ⟨j, hj⟩ := hsurj (vertexOf x (Fin.last n)) (vertexOf z (Fin.last n)) (by
    rw [← vertexOf_app, h, vertexOf_app])
  refine ⟨j, hp.eq_of_app_eq ?_ ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hs j) _) x).trans h.symm
  · rw [vertexOf_app, hj]

/-- The map from the linked families to the power, with value at a simplex of the exponent the
member at each of its labels. -/
theorem exists_toPower (hp : IsDiscreteRightFibration p) (hs : ∀ j, s j ≫ p = t)
    (hsurj : ∀ (x : K _⦋0⦌) (z : N _⦋0⦌), p.app _ z = t.app _ x → ∃ j, (s j).app _ x = z)
    (a : S ⟶ A) (q : W ⟶ A) :
    ∃ e : (linkedFamilies q (t ≫ a) (sameValue s) : SSet.{u}) ⟶ variablePower p a q,
      e ≫ variablePower.hom p a q = linkedFamilies.proj q (t ≫ a) (sameValue s) ≫ t ∧
      ∀ {n : SimplexCategoryᵒᵖ} (x : (linkedFamilies q (t ≫ a) (sameValue s) : SSet.{u}).obj n)
        (z : N.obj n) (h : p.app n z = (variablePower.hom p a q).app n (e.app n x)) (j : J),
          (s j).app n ((linkedFamilies.proj q (t ≫ a) (sameValue s)).app n x) = z →
            variablePower.value (e.app n x) z h =
              (linkedFamilies.member q (t ≫ a) (sameValue s) j).app n x := by
  let L := (linkedFamilies q (t ≫ a) (sameValue s) : SSet.{u})
  let π : L ⟶ K := linkedFamilies.proj q (t ≫ a) (sameValue s)
  let μ : J → (L ⟶ W) := linkedFamilies.member q (t ≫ a) (sameValue s)
  choose l hl using fun {n : SimplexCategoryᵒᵖ} (x : K.obj n) (z : N.obj n) =>
    exists_label_eq hp hs hsurj x z
  have hμ : ∀ {n : SimplexCategoryᵒᵖ} (x : L.obj n) (i j : J),
      (s i).app n (π.app n x) = (s j).app n (π.app n x) → (μ i).app n x = (μ j).app n x :=
    fun x i j h => linkedFamilies.member_app_eq x ((app_eq_of_mem_sameValue hp hs _).2 h)
  have hz : ∀ {n m : SimplexCategoryᵒᵖ} (x : L.obj n) (θ : n ⟶ m) (z : N.obj m),
      p.app m z = S.map θ (t.app n (π.app n x)) → p.app m z = t.app m (π.app m (L.map θ x)) :=
    fun x θ z h => by rw [h, NatTrans.naturality_apply, NatTrans.naturality_apply]
  have hφ : ∀ {n m : SimplexCategoryᵒᵖ} (x : L.obj n) (φ : n ⟶ m) {z : N.obj n} {j : J},
      (s j).app n (π.app n x) = z → (s j).app m (π.app m (L.map φ x)) = N.map φ z :=
    fun x φ _ _ h => by rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]
  let e₀ : ∀ n, L.obj n → PowerSimplex p a q n := fun n x =>
    { base := t.app n (π.app n x)
      value := fun {m} θ z h => (μ (l _ z (hz x θ z h))).app m (L.map θ x)
      app_value := fun {m} θ z h => by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (linkedFamilies.member_comp q
          (t ≫ a) (sameValue s) _) m) (L.map θ x)).trans ?_
        exact (congrArg (a.app m) (hz x θ z h)).symm
      map_value := fun {m m'} θ φ z h h' => by
        rw [← NatTrans.naturality_apply, ← Functor.map_comp_apply]
        refine hμ _ _ _ (Eq.trans ?_ (hl _ _ (hz x (θ ≫ φ) _ h')).symm)
        rw [Functor.map_comp_apply]
        exact hφ _ φ (hl _ _ (hz x θ z h)) }
  refine ⟨{ app n := ↾fun x => e₀ n x
            naturality := fun n m θ => ConcreteCategory.hom_ext _ _ fun x =>
              PowerSimplex.ext_of (x := e₀ m (L.map θ x)) (y := (e₀ n x).restrict θ) ?_
                fun φ z h h' => ?_ }, rfl, fun {n} x z h j hj => ?_⟩
  · exact (congrArg (t.app m) (NatTrans.naturality_apply π θ x)).trans
      (NatTrans.naturality_apply t θ _)
  · have hc := Functor.map_comp_apply L θ φ x
    refine (hμ _ _ _ ?_).trans (congrArg _ hc.symm)
    exact (hl _ _ (hz _ φ z h)).trans ((congrArg (fun y => (s _).app _ (π.app _ y)) hc.symm).trans
      (hl _ _ (hz x (θ ≫ φ) z (h'.trans (Functor.map_comp_apply S θ φ _).symm)))).symm
  · have hi := Functor.map_id_apply L n x
    refine (hμ _ _ j ?_).trans (congrArg _ hi)
    refine (hl _ _ _).trans (Eq.symm ?_)
    exact (congrArg (fun y => (s j).app _ (π.app _ y)) hi).trans hj

/-- The evaluation at a family of simplices of the power and of the exponent. -/
theorem ev_lift_app {T : SSet.{u}} {a : S ⟶ A} {q : W ⟶ A} (f : T ⟶ variablePower p a q)
    (g : T ⟶ N) (w : f ≫ variablePower.hom p a q = g ≫ p) {n : SimplexCategoryᵒᵖ} (x : T.obj n)
    {z : N.obj n} (hz : g.app n x = z)
    (h : p.app n z = (variablePower.hom p a q).app n (f.app n x)) :
    (pullback.lift f g w ≫ variablePower.ev p a q).app n x =
      variablePower.value (f.app n x) z h := by
  have h₁ : (pullback.fst (variablePower.hom p a q) p).app n ((pullback.lift f g w).app n x) =
      f.app n x := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst f g w) n) x
  have h₂ : (pullback.snd (variablePower.hom p a q) p).app n ((pullback.lift f g w).app n x) = z :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd f g w) n) x).trans hz
  exact PowerSimplex.value_congr (p := p) (a := a) (q := q) h₁ rfl h₂ _ _

/-- **The power is the linked families** where the exponent is a quotient of constant labels; the
members are the values at the labels. -/
theorem exists_isPullback_linkedFamilies (hp : IsDiscreteRightFibration p) (hs : ∀ j, s j ≫ p = t)
    (hsurj : ∀ (x : K _⦋0⦌) (z : N _⦋0⦌), p.app _ z = t.app _ x → ∃ j, (s j).app _ x = z)
    (a : S ⟶ A) (q : W ⟶ A) :
    ∃ e : (linkedFamilies q (t ≫ a) (sameValue s) : SSet.{u}) ⟶ variablePower p a q,
      IsPullback e (linkedFamilies.proj q (t ≫ a) (sameValue s)) (variablePower.hom p a q) t ∧
      ∀ {n : SimplexCategoryᵒᵖ} (x : (linkedFamilies q (t ≫ a) (sameValue s) : SSet.{u}).obj n)
        (z : N.obj n) (h : p.app n z = (variablePower.hom p a q).app n (e.app n x)) (j : J),
          (s j).app n ((linkedFamilies.proj q (t ≫ a) (sameValue s)).app n x) = z →
            variablePower.value (e.app n x) z h =
              (linkedFamilies.member q (t ≫ a) (sameValue s) j).app n x := by
  obtain ⟨e, he, hval⟩ := exists_toPower hp hs hsurj a q
  have hw : ∀ (c : PullbackCone (variablePower.hom p a q) t) (j : J),
      c.fst ≫ variablePower.hom p a q = (c.snd ≫ s j) ≫ p := fun c j => by
    rw [c.condition, Category.assoc, hs]
  have hw' : ∀ (c : PullbackCone (variablePower.hom p a q) t) (j : J) {n : SimplexCategoryᵒᵖ}
      (x : c.pt.obj n), p.app n ((s j).app n (c.snd.app n x)) =
        (variablePower.hom p a q).app n (c.fst.app n x) := fun c j n x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hw c j) n) x).symm
  have key : ∀ c : PullbackCone (variablePower.hom p a q) t,
      ∃ l : c.pt ⟶ (linkedFamilies q (t ≫ a) (sameValue s) : SSet.{u}),
        l ≫ linkedFamilies.proj q (t ≫ a) (sameValue s) = c.snd ∧
          ∀ j, l ≫ linkedFamilies.member q (t ≫ a) (sameValue s) j =
            pullback.lift c.fst (c.snd ≫ s j) (hw c j) ≫ variablePower.ev p a q := fun c =>
    ⟨linkedFamilies.lift c.snd _ (fun j => by
      rw [Category.assoc, variablePower.ev_comp, pullback.lift_fst_assoc, ← Category.assoc,
        c.condition, Category.assoc]) fun i j n x hx => by
      rw [ev_lift_app _ _ _ x rfl (hw' c i x),
        ev_lift_app _ _ _ x ((app_eq_of_mem_sameValue hp hs _).1 hx).symm (hw' c i x)]
      rfl,
      linkedFamilies.lift_proj _ _ _ _, fun j => linkedFamilies.lift_member _ _ _ _ j⟩
  choose l hl hlj using key
  have hval' : ∀ (c : PullbackCone (variablePower.hom p a q) t)
      (f : c.pt ⟶ (linkedFamilies q (t ≫ a) (sameValue s) : SSet.{u})),
      f ≫ linkedFamilies.proj q (t ≫ a) (sameValue s) = c.snd → ∀ {n : SimplexCategoryᵒᵖ}
        (x : c.pt.obj n) (j : J) (z : N.obj n) (h), (s j).app n (c.snd.app n x) = z →
          (linkedFamilies.member q (t ≫ a) (sameValue s) j).app n (f.app n x) =
            variablePower.value (e.app n (f.app n x)) z h := fun c f hf n x j z h hz =>
    (hval (f.app n x) z h j ((congrArg ((s j).app n)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hf n) x)).trans hz)).symm
  refine ⟨e, ⟨⟨he⟩, ⟨PullbackCone.IsLimit.mk _ l (fun c => ?_) hl fun c m h₁ h₂ => ?_⟩⟩, hval⟩
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
      variablePower.ext_of ?_ fun {m} θ z h h' => ?_)
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app he n) _).trans ?_
      refine (congrArg (t.app n)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hl c) n) x)).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app c.condition n) x).symm
    · have hc := NatTrans.naturality_apply c.fst θ x
      have hd := NatTrans.naturality_apply (l c ≫ e) θ x
      have h₂ := h'.trans (congrArg ((variablePower.hom p a q).app m) hc.symm)
      obtain ⟨j, hj⟩ := exists_label_eq hp hs hsurj _ z (h₂.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app c.condition m) (c.pt.map θ x)))
      refine (PowerSimplex.value_congr (p := p) (a := a) (q := q) hd.symm rfl rfl _ _).trans
        ((hval' c (l c) (hl c) (c.pt.map θ x) j z (h.trans (congrArg _ hd.symm)) hj).symm.trans ?_)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hlj c j) m) _).trans
        ((ev_lift_app c.fst (c.snd ≫ s j) (hw c j) (c.pt.map θ x) hj h₂).trans ?_)
      exact PowerSimplex.value_congr (p := p) (a := a) (q := q) hc rfl rfl _ _
  · refine linkedFamilies.hom_ext (h₂.trans (hl c).symm) fun j => (NatTrans.ext (funext fun n =>
      ConcreteCategory.hom_ext _ _ fun x => ?_)).trans (hlj c j).symm
    have h₄ : e.app n (m.app n x) = c.fst.app n x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x
    refine (hval' c m h₂ x j _ ((hw' c j x).trans (congrArg _ h₄.symm)) rfl).trans ?_
    refine Eq.trans ?_ (ev_lift_app _ _ _ x rfl (hw' c j x)).symm
    exact PowerSimplex.value_congr (p := p) (a := a) (q := q) h₄ rfl rfl _ _

end SatakeTheory
