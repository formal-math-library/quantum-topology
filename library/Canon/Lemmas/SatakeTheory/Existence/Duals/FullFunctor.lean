import Canon.Lemmas.SatakeTheory.Existence.Duals.DroppedUnits
import Canon.Lemmas.SatakeTheory.Existence.Duals.ValueJoins
import Canon.Lemmas.SatakeTheory.Existence.FullTuples

/-!
# Functors of one label with values in a class of objects

Let the values of a functor of one label belong to a class of objects that contains the universal
images and the tuples of its objects.  It is then a functor to the full subcategory of this class,
with the same joins of values.  Full faithfulness and rigidity may be shown there, and dropping
units is asked for the objects of the class only.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.full`: the functor to the full subcategory.
* `SatakeTheory.OneLabelFunctor.isFullyFaithful_of_full`, `SatakeTheory.OneLabelFunctor.isRigid_of_full`
* `SatakeTheory.OneLabelFunctor.isValueJoin_full_iff`: joins of values.
* `SatakeTheory.OneLabelFunctor.KeepsUnitsIn`, `SatakeTheory.OneLabelFunctor.KeepsUnitsIn.full`:
  dropping units from the objects of a class.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P) {𝒬 : ObjectProperty 𝒳}
  (h𝒬 : IsTupleClass P 𝒬) (hF : ∀ V, 𝒬 (F.toFunctor.obj V))

include h𝒬 hF in
/-- Pairs of values belong to the class. -/
theorem pair_mem (V W : C) : 𝒬 (F.pair V W) :=
  h𝒬.tuple (Y := steps 2) (z := ![F.toFunctor.obj V, F.toFunctor.obj W])
    (π := fun b : Fin 2 => match b with
      | 0 => F.fst V W
      | 1 => F.snd V W) (obj_pair V W)
    (fun b : Fin 2 => match b with
      | 0 => isStronglyCocartesian_fst' V W
      | 1 => isStronglyCocartesian_snd' V W)
    fun b : Fin 2 => match b with
      | 0 => hF V
      | 1 => hF W

/-- The functor to the full subcategory of the class. -/
def full : OneLabelFunctor C (𝒬.ι ⋙ P) where
  toFunctor := 𝒬.lift F.toFunctor hF
  isHomLift_map f := isHomLift_ι_comp_iff.2 (F.isHomLift_map f)
  pair V W := ⟨F.pair V W, F.pair_mem h𝒬 hF V W⟩
  fst V W := 𝒬.homMk (F.fst V W)
  snd V W := 𝒬.homMk (F.snd V W)
  isStronglyCocartesian_fst V W := isStronglyCocartesian_ι_comp (F.isStronglyCocartesian_fst V W)
  isStronglyCocartesian_snd V W := isStronglyCocartesian_ι_comp (F.isStronglyCocartesian_snd V W)
  mul V W := 𝒬.homMk (F.mul V W)
  isStronglyCocartesian_mul V W := isStronglyCocartesian_ι_comp (F.isStronglyCocartesian_mul V W)
  mul_natural f g h _ h₁ h₂ := by
    have : P.IsHomLift (𝟙 (steps 2)) h.hom := isHomLift_ι_comp_iff.1 ‹_›
    exact 𝒬.hom_ext (F.mul_natural f g h.hom (congrArg (·.hom) h₁) (congrArg (·.hom) h₂))
  mul_assoc a b l r ha hb hl hr hab l₁ l₂ r₁ r₂ := by
    have := isHomLift_ι_comp_iff.1 ha
    have := isHomLift_ι_comp_iff.1 hb
    have := isHomLift_ι_comp_iff.1 hl
    have := isHomLift_ι_comp_iff.1 hr
    exact 𝒬.hom_ext (F.mul_assoc a.hom b.hom l.hom r.hom (congrArg (·.hom) hab)
      (congrArg (·.hom) l₁) (congrArg (·.hom) l₂) (congrArg (·.hom) r₁) (congrArg (·.hom) r₂))

variable {F h𝒬 hF}

/-- Full faithfulness may be shown in the full subcategory. -/
theorem isFullyFaithful_of_full (h : (F.full h𝒬 hF).IsFullyFaithful) : F.IsFullyFaithful :=
  fun V W g hg => by
    obtain ⟨f, hf, hu⟩ := h (V := V) (W := W) (𝒬.homMk g) (isHomLift_ι_comp_iff.2 hg)
    exact ⟨f, congrArg (·.hom) hf, fun f' hf' => hu f' (𝒬.hom_ext hf')⟩

/-- Rigidity may be shown in the full subcategory. -/
theorem isRigid_of_full (h : (F.full h𝒬 hF).IsRigid) : F.IsRigid := by
  intro V W V' W' o o' J K K' a b ρ ha hb hρ g hg
  have hJ := h𝒬.image ha (F.pair_mem h𝒬 hF V W)
  have hK := h𝒬.image hb (F.pair_mem h𝒬 hF V' W')
  have hK' := h𝒬.image hρ hK
  obtain ⟨k, ⟨hk, e⟩, hu⟩ := h (V := V) (W := W) (V' := V') (W' := W') (o := o) (o' := o')
    (J := ⟨J, hJ⟩) (K := ⟨K, hK⟩) (K' := ⟨K', hK'⟩) (𝒬.homMk a) (𝒬.homMk b) (𝒬.homMk ρ)
    (isStronglyCocartesian_ι_comp ha) (isStronglyCocartesian_ι_comp hb)
    (isStronglyCocartesian_ι_comp hρ) (𝒬.homMk g) (isHomLift_ι_comp_iff.2 hg)
  exact ⟨k.hom, ⟨isHomLift_ι_comp_iff.1 hk, congrArg (·.hom) e⟩, fun k' ⟨hk', e'⟩ =>
    congrArg (·.hom) (hu (𝒬.homMk k') ⟨isHomLift_ι_comp_iff.2 hk', 𝒬.hom_ext e'⟩)⟩

variable {p : ℕ} {V : Fin p → C} {X : FactorisationOperad.{w}}

/-- Tuples of values in the full subcategory are those of the whole. -/
theorem isValueTuple_full_iff (hP : HasImages P) {T : 𝒬.FullSubcategory} :
    (F.full h𝒬 hF).IsValueTuple V T ↔ F.IsValueTuple V T.obj :=
  and_congr_right fun _ => forall_congr' fun _ =>
    ⟨fun ⟨π, hπ⟩ => ⟨π.hom, (h𝒬.isStronglyCocartesian_iff hP).1 hπ⟩,
      fun ⟨π, hπ⟩ => ⟨𝒬.homMk π, isStronglyCocartesian_ι_comp hπ⟩⟩

/-- Tuples of values belong to the class. -/
theorem IsValueTuple.mem {T : 𝒳} (hT : F.IsValueTuple V T) (h𝒬 : IsTupleClass P 𝒬)
    (hF : ∀ V, 𝒬 (F.toFunctor.obj V)) : 𝒬 T := by
  choose π hπ using hT.2
  exact h𝒬.tuple hT.1 hπ fun b => hF (V b)

/-- Joins of values belong to the class. -/
theorem IsValueJoin.mem {f : steps p ⟶ X} {J : 𝒳} (hJ : F.IsValueJoin V f J)
    (h𝒬 : IsTupleClass P 𝒬) (hF : ∀ V, 𝒬 (F.toFunctor.obj V)) : 𝒬 J := by
  obtain ⟨T, a, hT, ha⟩ := hJ
  exact h𝒬.image ha (hT.mem h𝒬 hF)

/-- **Joins of values** in the full subcategory are those of the whole. -/
theorem isValueJoin_full_iff (hP : HasImages P) {f : steps p ⟶ X} {J : 𝒬.FullSubcategory} :
    (F.full h𝒬 hF).IsValueJoin V f J ↔ F.IsValueJoin V f J.obj := by
  constructor
  · rintro ⟨T, a, hT, ha⟩
    exact ⟨T.obj, a.hom, (isValueTuple_full_iff hP).1 hT,
      (h𝒬.isStronglyCocartesian_iff hP).1 ha⟩
  · rintro ⟨T, a, hT, ha⟩
    exact ⟨⟨T, hT.mem h𝒬 hF⟩, 𝒬.homMk a, (isValueTuple_full_iff hP).2 hT,
      isStronglyCocartesian_ι_comp ha⟩

variable (F) (hP : HasTuples P)

variable (𝒬) in
/-- Joining the value at the unit after an object of a class over a colour of Hecke kind gives the
object back, naturally for the maps over the colour. -/
def KeepsUnitsIn : Prop :=
  ∀ ⦃c : FactorisationColour.{w}⦄ (hc : c.isHecke = true) (j : c.Label),
    ∃ u : ∀ N : 𝒳, P.obj N = single c → 𝒬 N → (F.add hP N (𝟙_ C) ⟶ N),
      (∀ N hN h, P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) (u N hN h)) ∧
        ∀ N M hN hM h h' (f : N ⟶ M), P.IsHomLift (𝟙 (single c)) f →
          F.addMap hP f (𝟙 (𝟙_ C)) ≫ u M hM h' = u N hN h ≫ f

variable (h𝒬 hF) in
include h𝒬 hF in
/-- Objects of the class with an added value belong to it. -/
theorem add_mem {N : 𝒳} (hN : 𝒬 N) (V : C) : 𝒬 (F.add hP N V) := by
  choose E m hm using fun b => hP.hasImages (positionMap (P.obj N) b) N rfl
  exact h𝒬.tuple (Y := addStep (P.obj N)) (z := (Fin.cons (F.toFunctor.obj V) E :
      Fin ((P.obj N).index.card + 1) → 𝒳))
    (π := Fin.cases (F.added hP N V) fun b => F.base hP N V ≫ m b) (F.obj_add hP rfl V)
    (Fin.cases (F.isStronglyCocartesian_added hP rfl) fun b => isStronglyCocartesian_comp
      (F.isStronglyCocartesian_base hP rfl) (hm b) (forgetStep_positionMap _ b).symm)
    (Fin.cases (hF V) fun b => h𝒬.image (hm b) hN)

variable {F} (hP' : HasTuples (𝒬.ι ⋙ P))

/-- An object with an added value in the full subcategory is one in the whole. -/
theorem exists_fullAdd {N : 𝒬.FullSubcategory} (hN : P.obj N.obj = X) (V : C) :
    ∃ θ : ((F.full h𝒬 hF).add hP' N V).obj ⟶ F.add hP N.obj V,
      P.IsStronglyCocartesian (𝟙 (addStep X)) θ ∧
        θ ≫ F.base hP N.obj V = ((F.full h𝒬 hF).base hP' N V).hom ∧
          θ ≫ F.added hP N.obj V = ((F.full h𝒬 hF).added hP' N V).hom := by
  have hb := (h𝒬.isStronglyCocartesian_iff hP.hasImages).1
    ((F.full h𝒬 hF).isStronglyCocartesian_base hP' (V := V) hN)
  have ha := (h𝒬.isStronglyCocartesian_iff hP.hasImages).1
    ((F.full h𝒬 hF).isStronglyCocartesian_added hP' (V := V) hN)
  have hb' := F.isStronglyCocartesian_base hP (V := V) hN
  have ha' := F.isStronglyCocartesian_added hP (V := V) hN
  obtain ⟨θ, ⟨hθ, e, e'⟩, -⟩ := hP.existsUnique_added hb' ha' (h := 𝟙 _)
    (isHomLift_congr hb.toIsHomLift (Category.id_comp _).symm)
    (isHomLift_congr ha.toIsHomLift (Category.id_comp _).symm)
  refine ⟨θ, hP.isStronglyCocartesian_added hb' ha' hθ ?_ ?_, e, e'⟩
  · rw [e, Category.id_comp]
    exact hb
  · rw [e', Category.id_comp]
    exact ha

variable {hP}

/-- **Units can be dropped** in the full subcategory. -/
theorem KeepsUnitsIn.full (h : F.KeepsUnitsIn 𝒬 hP) : (F.full h𝒬 hF).KeepsUnits hP' := by
  intro c hc j
  obtain ⟨u, hu, hn⟩ := h hc j
  choose θ hθ h₁ h₂ using fun (N : 𝒬.FullSubcategory) (hN : P.obj N.obj = single c) =>
    exists_fullAdd hP (h𝒬 := h𝒬) (hF := hF) hP' hN (𝟙_ C)
  refine ⟨fun N hN => 𝒬.homMk (θ N hN ≫ u N.obj hN N.property), fun N hN =>
    isStronglyCocartesian_ι_comp (isStronglyCocartesian_comp (hθ N hN) (hu N.obj hN N.property)
      (Category.id_comp _).symm), fun N M hN hM f hf => 𝒬.hom_ext ?_⟩
  have e : ((F.full h𝒬 hF).addMap hP' f (𝟙 (𝟙_ C))).hom ≫ θ M hM =
      θ N hN ≫ F.addMap hP f.hom (𝟙 (𝟙_ C)) := by
    refine add_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h₁, addMap_base, reassoc_of% h₁]
      exact 𝒬.ι.congr_map ((F.full h𝒬 hF).addMap_base hP' f (𝟙 _))
    · rw [Category.assoc, Category.assoc, h₂, addMap_added, reassoc_of% h₂]
      exact 𝒬.ι.congr_map ((F.full h𝒬 hF).addMap_added hP' f (𝟙 _))
  have := hn N.obj M.obj hN hM N.property M.property f.hom (isHomLift_ι_comp_iff.1 hf)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
    ((Category.assoc _ _ _).trans ((congrArg (θ N hN ≫ ·) this).trans
      (Category.assoc _ _ _).symm)))

/-- Units joined before joins of values can be dropped in the full subcategory. -/
theorem KeepsUnitsFirst.full (h : F.KeepsUnitsFirst hP) :
    (F.full h𝒬 hF).KeepsUnitsFirst hP' := fun c hc j p V f J hJ => by
  have hJ' := (isValueJoin_full_iff hP.hasImages).1 hJ
  obtain ⟨v, hv⟩ := h hc j hJ'
  obtain ⟨θ, hθ, -⟩ := exists_fullAdd hP (h𝒬 := h𝒬) (hF := hF) hP' hJ'.obj_eq (𝟙_ C)
  exact ⟨𝒬.homMk (θ ≫ v), isStronglyCocartesian_ι_comp (isStronglyCocartesian_comp hθ hv
    (Category.id_comp _).symm)⟩

end SatakeTheory.OneLabelFunctor
