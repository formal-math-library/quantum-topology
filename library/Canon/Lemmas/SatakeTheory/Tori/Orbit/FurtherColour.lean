import Canon.Lemmas.LanglandsSpectral.HK.CommutingSquares
import Canon.Lemmas.SatakeTheory.Tori.Orbit.NewLabels
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TransportAlong
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TransportComp

/-!
# A further colour acting on values of colours

A colour `K` with labels `J` acts on a module without labels, and a further colour `C` with labels
`Q` acts on the result.  This is the action of the convolution of `K` and `C`, whose labels are the
union of `J` and `Q`.  All of this is natural in both sets of labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main definitions and results

* `SatakeTheory.NewLabels.colour`: the Hecke colours with given labels.
* `SatakeTheory.NewLabels.besideColour`: the labels of a module and a colour beside it.
* `SatakeTheory.NewLabels.convolve`: the convolution of two colours.
* `SatakeTheory.NewLabels.actBeside`: the further colour acts on the module.
* `SatakeTheory.OrbitEmbedding.areNaturallyEquivalentOver_besideColour`: a further colour takes the
  values of colours to the values of the convolutions with it.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

open LanglandsStatement.HeckeActionOperad

/-- The labels of two sets are those of their union. -/
def unionLabels (n m : ℕ) : Fin (n + 1) ⊕ Fin (m + 1) ≃ Fin (n + m + 1 + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- The labels of the first set come first. -/
lemma unionLabels_inl (n m : ℕ) (i : Fin (n + 1)) : unionLabels n m (.inl i) = leftLabel n m i :=
  rfl

/-- The labels of the second set come last. -/
lemma unionLabels_inr (n m : ℕ) (i : Fin (m + 1)) : unionLabels n m (.inr i) = rightLabel n m i :=
  rfl

namespace NewLabels

/-- One Hecke colour with given labels, in one cluster. -/
@[simps]
def colour : NewLabels.{w} 0 ⥤ FactorisationOperad.{w} where
  obj Q := (heckeObject Q.card).points
  map g := (colourDiagonal (Hom.label g) (Hom.surjective g)).points
  map_id Q := by
    refine factorisation_hom_ext (funext fun (a : Fin 1) => ?_)
      (fun (a : Fin 1) (b : Fin 1) _ _ _ => rfl)
        fun (b : Fin 1) j (a : Fin 1) (a' : Fin 1) _ _ h => ?_
    · rw [Subsingleton.elim a 0]
      rfl
    · rw [Subsingleton.elim a' a] at h
      exact absurd h (FactorisationOperad.Hom.before_irrefl _ _ _ _)
  map_comp f g := by
    refine factorisation_hom_ext rfl (fun (a : Fin 1) (b : Fin 1) h h' i => ?_)
      fun (b : Fin 1) j (a : Fin 1) (a' : Fin 1) _ _ h => ?_
    · exact (FactorisationOperad.compLabel_eq
        (colourDiagonal (Hom.label f) (Hom.surjective f)).points
        (colourDiagonal (Hom.label g) (Hom.surjective g)).points (b := (0 : Fin 1)) rfl h i).symm
    · rw [Subsingleton.elim a' a] at h
      exact absurd h (FactorisationOperad.Hom.before_irrefl _ _ _ _)

/-- A map of two colours with one cluster that is given by labels is a diagonal. -/
lemma eq_colourDiagonal {n n' : ℕ} {c c' : Fin 1 → FactorisationColour.{w}}
    (hc : c = fun _ => FactorisationColour.whole n true)
    (hc' : c' = fun _ => FactorisationColour.whole n' true)
    (F : (⟨FinPtd.of 1, c⟩ : FactorisationOperad.{w}) ⟶ ⟨FinPtd.of 1, c'⟩)
    {l : Fin (n + 1) → Fin (n' + 1)} (hl : Function.Surjective l)
    (h : ∀ (h₀ : F.index (0 : Fin 1) = some (0 : Fin 1)) (i : (c 0).Label) (i' : Fin (n + 1)),
      i.val = i'.val → (F.label (0 : Fin 1) (0 : Fin 1) h₀ i).val = (l i').val) :
    F = eqToHom (congrArg (FactorisationOperad.mk (FinPtd.of 1)) hc) ≫
      (colourDiagonal l hl).points ≫
        eqToHom (congrArg (FactorisationOperad.mk (FinPtd.of 1)) hc').symm := by
  subst hc hc'
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₀ : F.index (0 : Fin 1) = some (0 : Fin 1) := by
    obtain ⟨a, ha, -⟩ := F.exists_eq_label (0 : Fin 1) rfl (0 : Fin (n' + 1))
    rwa [Subsingleton.elim (α := Fin 1) a 0] at ha
  refine factorisation_hom_ext (funext fun (a : Fin 1) => ?_)
    (fun (a : Fin 1) (b : Fin 1) h₁ _ i => ?_)
      fun (b : Fin 1) j (a : Fin 1) (a' : Fin 1) _ _ h => ?_
  · rw [Subsingleton.elim a 0]
    exact h₀
  · obtain rfl := Subsingleton.elim (0 : Fin 1) a
    obtain rfl := Subsingleton.elim (0 : Fin 1) b
    exact Fin.ext (h h₁ i i rfl)
  · rw [Subsingleton.elim a' a] at h
    exact absurd h (FactorisationOperad.Hom.before_irrefl _ _ _ _)

/-- A colour before none is the only one. -/
lemma cons_whole (n : ℕ) (P : Fin 0 → FactorisationColour.{w}) :
    (Fin.cons (FactorisationColour.whole n true) P : Fin 1 → FactorisationColour.{w}) =
      fun _ => FactorisationColour.whole n true :=
  funext fun i => by
    fin_cases i
    rfl

/-- **The new colours over the module alone** are the colours with the given labels. -/
theorem over_comp_colours :
    over (PlainOperator.moduleObject 0) ⋙ LabelledOperator.colours = colour.{w} :=
  CategoryTheory.Functor.ext (fun Q => congrArg (FactorisationOperad.mk (FinPtd.of 1))
    (cons_whole Q.card _)) fun Q Q' g => eq_colourDiagonal (cons_whole Q.card _)
      (cons_whole Q'.card _) _ (Hom.surjective g)
        fun _ _ _ hi => congrArg (fun j => (Hom.label g j).val) (Fin.ext hi)

/-- The union of two sets of labels. -/
@[simps]
def union : NewLabels.{w} 0 × NewLabels.{w} 0 ⥤ NewLabels.{w} 0 where
  obj Z := ⟨Z.1.card + Z.2.card + 1, Fin.elim0⟩
  map {Z Z'} f :=
    { label := unionLabels Z'.1.card Z'.2.card ∘ Sum.map (Hom.label f.1) (Hom.label f.2) ∘
        (unionLabels Z.1.card Z.2.card).symm
      surjective := (Equiv.surjective _).comp
        ((Sum.map_surjective.2 ⟨Hom.surjective f.1, Hom.surjective f.2⟩).comp (Equiv.surjective _))
      comm := fun i => Fin.elim0 i : Hom _ _ }
  map_id Z := Hom.ext (funext fun i => by
    change unionLabels _ _ (Sum.map id id _) = i
    rw [Sum.map_id_id]
    exact (unionLabels _ _).apply_symm_apply i)
  map_comp f g := Hom.ext (funext fun i => by
    change unionLabels _ _ (Sum.map (Hom.label g.1 ∘ Hom.label f.1)
      (Hom.label g.2 ∘ Hom.label f.2) _) =
        unionLabels _ _ (Sum.map _ _ ((unionLabels _ _).symm (unionLabels _ _ _)))
    rw [Equiv.symm_apply_apply, ← Sum.map_comp_map]
    rfl)

/-- The map of the union on the first labels. -/
lemma union_map_left {Z Z' : NewLabels.{w} 0 × NewLabels.{w} 0} (f : Z ⟶ Z')
    (i : Fin (Z.1.card + 1)) :
    Hom.label (union.map f) (leftLabel Z.1.card Z.2.card i) = leftLabel _ _ (Hom.label f.1 i) := by
  rw [← unionLabels_inl, ← unionLabels_inl]
  change unionLabels _ _ (Sum.map _ _ ((unionLabels _ _).symm (unionLabels _ _ _))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The map of the union on the second labels. -/
lemma union_map_right {Z Z' : NewLabels.{w} 0 × NewLabels.{w} 0} (f : Z ⟶ Z')
    (i : Fin (Z.2.card + 1)) :
    Hom.label (union.map f) (rightLabel Z.1.card Z.2.card i) =
      rightLabel _ _ (Hom.label f.2 i) := by
  rw [← unionLabels_inr, ← unionLabels_inr]
  change unionLabels _ _ (Sum.map _ _ ((unionLabels _ _).symm (unionLabels _ _ _))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The module with the first labels, and one colour with the second labels beside it. -/
@[simps]
def besideColour : NewLabels.{w} 0 × NewLabels.{w} 0 ⥤ LabelledOperator.{w} where
  obj Z := ⟨PlainOperator.besideModule.obj (colour.obj Z.2), Z.1.card, Fin.elim0⟩
  map {Z Z'} f :=
    { operator := PlainOperator.besideModule.map (colour.map f.2)
      label := Hom.label f.1
      surjective := Hom.surjective f.1
      comm := fun i => Fin.elim0 i : LabelledOperator.Hom
        ⟨PlainOperator.besideModule.obj (colour.obj Z.2), Z.1.card, Fin.elim0⟩
        ⟨PlainOperator.besideModule.obj (colour.obj Z'.2), Z'.1.card, Fin.elim0⟩ }
  map_id Z := LabelledOperator.Hom.ext
    ((congrArg PlainOperator.besideModule.map (colour.map_id Z.2)).trans
      (PlainOperator.besideModule.map_id _)) rfl
  map_comp f g := LabelledOperator.Hom.ext
    ((congrArg PlainOperator.besideModule.map (colour.map_comp f.2 g.2)).trans
      (PlainOperator.besideModule.map_comp _ _)) rfl

/-- The colour acts on the module, whose labels are then those of both. -/
def actBeside : besideColour.{w} ⋙ LabelledOperator.relabel ⟶
    (union ⋙ over (PlainOperator.moduleObject 0)) ⋙ LabelledOperator.relabel where
  app Z := actSecondMap Z.1.card Z.2.card
  naturality Z Z' f := by
    refine action_hom_ext (factorisation_hom_ext (funext fun (a : Fin 1) =>
        Subsingleton.elim (α := Option (Fin 0)) _ _) (fun _ b => Fin.elim0 b) fun b => Fin.elim0 b)
      (funext fun i => Fin.elim0 i) (fun (a : Fin 1) => ?_) (funext fun i => ?_)
        fun (a : Fin 1) (a' : Fin 1) _ _ h => ?_
    · refine (compAct_of_index (LabelledOperator.relabelMap (besideColour.map f))
        (actSecondMap Z'.1.card Z'.2.card) (a := a) (b := (0 : Fin 1)) rfl).trans
          (Eq.trans (congrArg some (funext fun i => ?_)) (compAct_of_none
            (actSecondMap Z.1.card Z.2.card) (LabelledOperator.relabelMap
              ((over (PlainOperator.moduleObject 0)).map (union.map f))) (a := a) rfl).symm)
      exact (union_map_right f i).symm
    · exact (union_map_left f i).symm
    · rw [Subsingleton.elim a' a] at h
      exact absurd h (HeckeActionOperad.Hom.before_irrefl _ _)

/-- The colours with the two sets of labels are convolved, the further one last. -/
def convolve : besideColour.{w} ⋙ LabelledOperator.colours ⟶ union ⋙ colour where
  app Z := (convolveMap Z.1.card Z.2.card).points
  naturality Z Z' f := by
    refine factorisation_hom_ext (funext fun (a : Fin 2) => ?_)
      (fun (a : Fin 2) (b : Fin 1) h h' i => ?_)
        fun (b : Fin 1) j (a : Fin 2) (a' : Fin 2) ha ha' h => ?_
    · match a with
      | 0 => rfl
      | 1 => rfl
    · obtain rfl := Subsingleton.elim (0 : Fin 1) b
      match a with
      | 0 =>
        exact (FactorisationOperad.compLabel_eq (LabelledOperator.colours.map (besideColour.map f))
          (convolveMap Z'.1.card Z'.2.card).points (a := (0 : Fin 2)) (b := (0 : Fin 2)) rfl rfl
            i).trans ((union_map_left f i).symm.trans (FactorisationOperad.compLabel_eq
              (convolveMap Z.1.card Z.2.card).points (colour.map (union.map f)) (a := (0 : Fin 2))
                (b := (0 : Fin 1)) rfl rfl i).symm)
      | 1 =>
        exact (FactorisationOperad.compLabel_eq (LabelledOperator.colours.map (besideColour.map f))
          (convolveMap Z'.1.card Z'.2.card).points (a := (1 : Fin 2)) (b := (1 : Fin 2)) rfl rfl
            i).trans ((union_map_right f i).symm.trans (FactorisationOperad.compLabel_eq
              (convolveMap Z.1.card Z.2.card).points (colour.map (union.map f)) (a := (1 : Fin 2))
                (b := (0 : Fin 1)) rfl rfl i).symm)
    · match a, a' with
      | 0, 0 => exact absurd h (FactorisationOperad.Hom.before_irrefl _ _ _ _)
      | 1, 1 => exact absurd h (FactorisationOperad.Hom.before_irrefl _ _ _ _)
      | 0, 1 =>
        exact ⟨ha, ha', Or.inl ⟨(0 : Fin 1), congrArg some (Subsingleton.elim (α := Fin 1) 0 b),
          leftLabel _ _ 0, rfl, rfl, trivial, ⟨(0 : Fin (Z.1.card + 1)), trivial⟩,
            ⟨(0 : Fin (Z.2.card + 1)), trivial⟩, Nat.zero_lt_one⟩⟩
      | 1, 0 =>
        obtain ⟨-, -, ⟨c, -, -, hc, hc', -⟩ | ⟨c, c', hc, hc', -, -, hlt⟩⟩ := h
        · have h₁ : some (1 : Fin 2) = some c := hc
          have h₀ : some (0 : Fin 2) = some c := hc'
          exact nomatch h₀.trans h₁.symm
        · obtain rfl : (1 : Fin 2) = c := Option.some_injective _ hc
          obtain rfl : (0 : Fin 2) = c' := Option.some_injective _ hc'
          exact nomatch hlt

/-- The first of two colours acts on the module without labels. -/
lemma actFirst_colour (n m : ℕ) :
    actFirst (heckeObject.{w} m).points n = actFirstMap n m := by
  refine action_hom_ext (factorisation_hom_ext (funext fun (a : Fin 2) => ?_)
    (fun (a : Fin 2) (b : Fin 1) h h' i => ?_) fun _ _ _ _ _ _ h => h.elim)
      (funext fun i => Fin.elim0 i) (fun (a : Fin 2) => ?_) (funext fun i => Fin.elim0 i)
      fun _ _ _ _ h => h.elim
  · match a with
    | 0 => rfl
    | 1 => rfl
  · match a with
    | 0 => exact nomatch h
    | 1 =>
      obtain rfl := Subsingleton.elim (0 : Fin 1) b
      rfl
  · match a with
    | 0 => rfl
    | 1 => rfl

/-- An operation of one colour that acts is the Hecke map. -/
lemma eqToHom_comp_eq_heckeMap {n : ℕ} {c : Fin 1 → FactorisationColour.{w}}
    (hc : (fun _ => FactorisationColour.whole n true) = c)
    (A : (⟨⟨FinPtd.of 1, c⟩, MarkedFin.of 0, 0⟩ : HeckeActionOperad.{w}) ⟶ moduleObject (n + 1))
    (hA : ∃ l, A.act (0 : Fin 1) = some l ∧ ∀ i, (l i).val = i.val) :
    ofPoints (eqToHom (congrArg (FactorisationOperad.mk (FinPtd.of 1)) hc)) id ≫ A =
      heckeMap n := by
  subst hc
  have e : ofPoints (𝟙 (heckeObject.{w} n).points) (id : Fin 0 → Fin 0) = 𝟙 _ :=
    HeckeActionOperad.Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl
      fun _ _ => Iff.rfl
  refine ((congrArg (· ≫ A) e).trans (Category.id_comp A)).trans ?_
  obtain ⟨l, hl, hl'⟩ := hA
  refine action_hom_ext (factorisation_hom_ext (funext fun (a : Fin 1) =>
      Subsingleton.elim (α := Option (Fin 0)) _ _) (fun _ b => Fin.elim0 b) fun b => Fin.elim0 b)
    (funext fun i => Fin.elim0 i) (fun (a : Fin 1) => ?_) (funext fun i => Fin.elim0 i)
      fun (a : Fin 1) (a' : Fin 1) _ _ h => ?_
  · obtain rfl := Subsingleton.elim (0 : Fin 1) a
    exact hl.trans (congrArg some (funext fun i => Fin.ext (hl' i)))
  · rw [Subsingleton.elim a' a] at h
    exact absurd h (HeckeActionOperad.Hom.before_irrefl _ _)

/-- The convolution, as new colours over the module alone. -/
def convolveNew : besideColour.{w} ⋙ LabelledOperator.colours ⟶
    (union ⋙ over (PlainOperator.moduleObject 0)) ⋙ LabelledOperator.colours :=
  convolve ≫ eqToHom (congrArg (union ⋙ ·) over_comp_colours.symm)

/-- **Two colours act in turn as their convolution.** -/
theorem convolveNew_comp_act : Functor.whiskerRight convolveNew PlainOperator.besideModule ≫
    Functor.whiskerLeft (union ⋙ over (PlainOperator.moduleObject 0)) LabelledOperator.act =
      Functor.whiskerLeft besideColour.{w} LabelledOperator.act ≫ actBeside := by
  ext Z
  let n := Z.1.card
  let m := Z.2.card
  have h₁ : convolveNew.app Z = (convolveMap n m).points ≫
      eqToHom (congrArg (FactorisationOperad.mk (FinPtd.of 1)) (cons_whole (n + m + 1) _)).symm :=
    congrArg (_ ≫ ·) (eqToHom_app _ _)
  have h₂ := eqToHom_comp_eq_heckeMap (cons_whole.{w} (n + m + 1) Fin.elim0).symm
    (actFirst ⟨FinPtd.of 0, Fin.elim0⟩ (n + m + 1)) ⟨_, rfl, fun _ => rfl⟩
  have h₃ := LanglandsSpectral.convolveMap_comp_heckeMap.{w} n m
  refine (congrArg (fun f => PlainOperator.besideModule.map f ≫ LabelledOperator.act.app _)
    h₁).trans ?_
  refine (congrArg (· ≫ LabelledOperator.act.app _)
    (PlainOperator.besideModule.map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (PlainOperator.besideModule.map (convolveMap n m).points ≫ ·) h₂).trans ?_
  exact h₃.trans (congrArg (· ≫ actSecondMap n m) (actFirst_colour n m).symm)

end NewLabels

section

variable {O D : Type w} [Category.{0} O] [Category.{0} D] {K E R : SSet.{w}}

/-- Transports do not see equalities of functors. -/
theorem IsTransportOf.comp_eqToHom {p : E ⟶ nerve O} {F G G' : D ⥤ O} {α : F ⟶ G}
    {t : K ⟶ nerve D} {s e : K ⟶ E} (h : IsTransportOf p α t s e) (hG : G = G') :
    IsTransportOf p (α ≫ eqToHom hG) t s e := by
  subst hG
  rwa [eqToHom_refl, Category.comp_id]

variable {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}
  {y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
  (Y : OrbitEmbedding q r col y)

/-- Let operations `α` on modules correspond to maps `β` of colours.  Then they take the values of
colours to the values of their images. -/
theorem OrbitEmbedding.areNaturallyEquivalentOver_orbit (hq : IsCoCartesianFibration q)
    {F G : D ⥤ LabelledOperator.{w}}
    {α : F ⋙ LabelledOperator.relabel ⟶ G ⋙ LabelledOperator.relabel}
    {β : F ⋙ LabelledOperator.colours ⟶ G ⋙ LabelledOperator.colours}
    (h : Functor.whiskerRight β PlainOperator.besideModule ≫
      Functor.whiskerLeft G LabelledOperator.act = Functor.whiskerLeft F LabelledOperator.act ≫ α)
    {t : K ⟶ nerve D} {v v' : K ⟶ newColours r} (hv : v ≫ pullback.snd _ _ = t ≫ nerveMap F)
    (hv' : v' ≫ pullback.snd _ _ = t ≫ nerveMap G)
    (hvv' : IsTransportOf r β t (v ≫ pullback.fst _ _) (v' ≫ pullback.fst _ _)) {a : K ⟶ E}
    (ha : IsTransportOf q α t (v ≫ Y.orbit ≫ pullback.fst _ _) a) :
    AreNaturallyEquivalentOver q a (v' ≫ Y.orbit ≫ pullback.fst _ _) := by
  have h₁ := (hv ▸ Y.isTransportOf_orbit.comp_left v).whiskerLeft
  have h₂ := (hv' ▸ Y.isTransportOf_orbit.comp_left v').whiskerLeft
  have h₃ := hvv'.comp_right Y.beside_comp fun _ => Y.isCoCartesianEdge_beside
  rw [Category.assoc, Category.assoc] at h₃
  have h₄ := h₃.comp hq.1 h₂
  rw [show _ = _ from h] at h₄
  have := hq.1
  exact (h₁.comp hq.1 ha).equivalent hq h₄ (CatTransfer.areNaturallyEquivalentOver_rfl _)

open NewLabels in
/-- **A further colour acts on the values of colours** by convolution: it takes the value of `K` to
the value of the convolution of `K` with it, naturally in both colours and their labels. -/
theorem OrbitEmbedding.areNaturallyEquivalentOver_besideColour (hq : IsCoCartesianFibration q)
    {t : K ⟶ nerve (NewLabels.{w} 0 × NewLabels.{w} 0)} {v v' : K ⟶ newColours r}
    (hv : v ≫ pullback.snd _ _ = t ≫ nerveMap besideColour)
    (hv' : v' ≫ pullback.snd _ _ = t ≫ nerveMap (union ⋙ over (PlainOperator.moduleObject 0)))
    (hvv' : IsTransportOf r convolve t (v ≫ pullback.fst _ _) (v' ≫ pullback.fst _ _)) {a : K ⟶ E}
    (ha : IsTransportOf q actBeside t (v ≫ Y.orbit ≫ pullback.fst _ _) a) :
    AreNaturallyEquivalentOver q a (v' ≫ Y.orbit ≫ pullback.fst _ _) :=
  Y.areNaturallyEquivalentOver_orbit hq convolveNew_comp_act hv hv' (hvv'.comp_eqToHom _) ha

end

end SatakeTheory
