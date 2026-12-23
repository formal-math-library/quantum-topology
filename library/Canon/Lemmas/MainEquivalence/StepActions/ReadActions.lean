import Canon.Lemmas.MainEquivalence.Commutators.TensorOperations
import Canon.Lemmas.MainEquivalence.StepActions.WordActions

/-!
# Linear functors from readings

Let the words of the objects of a monoidal category act on modules.  Let words beside a module be
read as tuples of objects of a symmetric monoidal category, such that the word of an object `V` is
read as `T V` for a monoidal functor `T`, and products of words as tensor products.  Then the value
of the action on a module is read as the tensor product of both readings, and the readings of the
modules are a linear functor.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions and results

* `SatakeTheory.MainEquivalence.wordOp`, `SatakeTheory.MainEquivalence.moduleOp`,
  `SatakeTheory.MainEquivalence.valueOp`: the readings at a pair of a word and a module.
* `SatakeTheory.MainEquivalence.exists_isLinearOver_of_reading`: the functor is linear.
-/

universe w

open CategoryTheory MonoidalCategory SegalAction SatakeTheory.CoarseFunctor InfinityCat
  InfinityCat.Operators
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.Fiber (fiberInclusion)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {𝒮 E : Type*} [Category* 𝒮] [Category* E] {P : E ⥤ FinPtd.{w}} {hP : IsOperatorCategory P}
  {G : 𝒮 ⥤ Colours hP}

section Universal

variable {a : E} {x y : 𝒮} {f : OpTo G a x}

/-- Maps out of the target of a universal operation. -/
theorem OpTo.hom_ext [G.Faithful] (hf : IsUniversalArrow P f) {s t : x ⟶ y}
    (h : f.map s = f.map t) : s = t :=
  G.map_injective (colourHom_ext hf h)

/-- Universal operations with the same positions have isomorphic targets. -/
theorem OpTo.exists_iso [G.Full] [G.Faithful] (hf : IsUniversalArrow P f) {g : OpTo G a y}
    (hg : IsUniversalArrow P g) (h : f.positions = g.positions) :
    ∃ i : x ≅ y, f.map i.hom = g :=
  ⟨G.preimageIso (descIso hf hg h),
    (congrArg (fun u : G.obj x ⟶ G.obj y => f ≫ u.1)
      (G.map_preimage (descIso hf hg h).hom)).trans fac_descIso⟩

end Universal

variable {𝒟 𝒜 𝒳 ℛ : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* ℛ]
  [MonoidalCategory ℛ] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟} {Q : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
  (M : MonoidalWords q o Q ℛ) (hr : IsTensored q r o Q) {T : ℛ ⥤ 𝒮} {R : 𝒳 ⥤ E} {C : 𝒜 ⥤ E}
  (χ : R ⟶ r ⋙ C) {S : (r ⋙ q).Fiber o ⥤ 𝒮}
  (value : ∀ m, OpTo G (R.obj (fiberInclusion.obj m)) (S.obj m))
  (op : ∀ V, OpTo G (C.obj (M.word.obj V).obj) (T.obj V))

/-- The reading of the word, at the pair of a word and a module. -/
abbrev wordOp (V : ℛ) (m : (r ⋙ q).Fiber o) :
    OpTo G (R.obj (hr.pair (M.word.obj V) m)) (T.obj V) :=
  (op V).comp (χ.app _ ≫ C.map (hr.wordIso _ m).hom)

/-- The reading of the module, at the pair of a word and a module. -/
abbrev moduleOp (V : ℛ) (m : (r ⋙ q).Fiber o) :
    OpTo G (R.obj (hr.pair (M.word.obj V) m)) (S.obj m) :=
  (value m).comp (R.map (hr.proj _ m))

/-- The reading of the value of the action, at the pair of a word and a module. -/
abbrev valueOp (V : ℛ) (m : (r ⋙ q).Fiber o) :
    OpTo G (R.obj (hr.pair (M.word.obj V) m)) (S.obj (hr.valueFiber (M.word.obj V) m)) :=
  (value _).comp (R.map (hr.toValue _ m))

/-- **Readings of modules are linear**, if the positions of a pair of a word and a module are those
of the word and those of the module. -/
theorem exists_isLinearOver_of_reading [G.Full] [G.Faithful] [MonoidalCategory 𝒮]
    [SymmetricCategory 𝒮] [G.Braided] [BraidedCategory ℛ] [T.Braided]
    [(act hr (M.word.obj (𝟙_ ℛ))).IsEquivalence]
    (hR : ∀ {c d : 𝒟} (f : c ⟶ d) {x y : 𝒳} (φ : x ⟶ y), (r ⋙ q).IsStronglyCocartesian f φ →
      IsUniversalArrow P (R.map φ))
    (hχ : ∀ x, IsUniversalArrow P (χ.app x)) (hv : ∀ m, IsUniversalArrow P (value m))
    (hv' : ∀ {m n : (r ⋙ q).Fiber o} (g : m ⟶ n),
      (value m).map (S.map g) = (value n).comp (R.map (fiberInclusion.map g)))
    (ho : ∀ V, IsUniversalArrow P (op V))
    (ho' : ∀ {V V' : ℛ} (f : V ⟶ V'),
      (op V).map (T.map f) = (op V').comp (C.map (M.word.map f).hom))
    (hμ : ∀ V V', ∃ H, (op (V ⊗ V')).comp (C.map (M.product V V').toProduct.hom) =
      (((op V).comp (C.map (M.product V V').cut.right)).tensor
        ((op V').comp (C.map (M.product V V').cut.left)) H).map (μ T V V'))
    (hd : ∀ V m, Disjoint (wordOp M hr χ op V m).positions (moduleOp M hr value V m).positions)
    (hu : ∀ V m, (valueOp M hr value V m).positions =
      union (wordOp M hr χ op V m).positions (moduleOp M hr value V m).positions) :
    ∃ w : ∀ V, act hr (M.word.obj V) ⋙ S ≅ S ⋙ tensorLeft (T.obj V), IsLinearOver T S w ∧
      ∀ V m, (valueOp M hr value V m).map ((w V).hom.app m) =
        (wordOp M hr χ op V m).tensor (moduleOp M hr value V m) (hd V m) := by
  have hval (V m) : IsUniversalArrow P (valueOp M hr value V m) :=
    (hR (M.word.obj V).s _ inferInstance).comp (hv _)
  have hex (V m) : ∃ i : S.obj (hr.valueFiber (M.word.obj V) m) ≅ T.obj V ⊗ S.obj m,
      (valueOp M hr value V m).map i.hom =
        (wordOp M hr χ op V m).tensor (moduleOp M hr value V m) (hd V m) :=
    OpTo.exists_iso (hval V m) (OpTo.isUniversalArrow_tensor _
      (((hχ _).comp (isUniversalArrow_of_isIso _)).comp (ho V)) ((hR (M.word.obj V).t _
        inferInstance).comp (hv m)))
        ((hu V m).trans (OpTo.positions_tensor _).symm)
  choose w hw using hex
  have hcomp {x y z : 𝒳} {Z : 𝒮} (f : OpTo G (R.obj z) Z) (p : x ⟶ y) (p' : y ⟶ z) :
      (f.comp (R.map p')).comp (R.map p) = f.comp (R.map (p ≫ p')) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (R.map_comp p p').symm)
  have hmap {x : 𝒳} {m n : (r ⋙ q).Fiber o} (p : x ⟶ fiberInclusion.obj m) (g : m ⟶ n) :
      ((value m).comp (R.map p)).map (S.map g) =
        (value n).comp (R.map (p ≫ fiberInclusion.map g)) := by
    rw [OpTo.comp_map, hv', hcomp]
  have hword {x : 𝒳} {V m} (p : x ⟶ hr.pair (M.word.obj V) m) {g : r.obj x ⟶ (M.word.obj V).obj}
      (hg : r.map p ≫ (hr.wordIso _ m).hom = g) :
      (wordOp M hr χ op V m).comp (R.map p) = (op V).comp (χ.app x ≫ C.map g) := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ op V) ?_)
    rw [← hg, C.map_comp, χ.naturality_assoc]
    rfl
  have key {V V' : ℛ} (f : V ⟶ V') {m n : (r ⋙ q).Fiber o} (g : m ⟶ n) :
      S.map (valueMap hr (M.word.map f) g) ≫ (w V' n).hom =
        (w V m).hom ≫ (T.map f ⊗ₘ S.map g) := by
    refine OpTo.hom_ext (hval V m) ?_
    have h : (wordOp M hr χ op V' n).comp (R.map (pairMap hr (M.word.map f) g)) =
        (wordOp M hr χ op V m).map (T.map f) := by
      rw [hword _ (map_pairMap hr _ g), OpTo.comp_map, ho', C.map_comp]
      exact (congrArg (· ≫ op V') (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _)
    rw [OpTo.map_comp, OpTo.map_comp, hw, hmap, toValue_valueMap, ← hcomp, OpTo.comp_map, hw,
      OpTo.comp_tensor, OpTo.tensor_map]
    exact OpTo.tensor_congr h (by rw [hcomp, pairMap_proj, hmap]) _
  refine ⟨fun V => NatIso.ofComponents (w V) fun g => ?_, isLinearOver_of_words M hr
    (fun f m => ?_) fun V V' m => ?_, hw⟩
  · change S.map (valueMap hr (𝟙 (M.word.obj V)) g) ≫ _ = (w V _).hom ≫ T.obj V ◁ S.map g
    rw [← M.word.map_id, key, T.map_id, id_tensorHom]
  · change _ ≫ (w _ _).hom = (w _ _).hom ≫ _
    rw [key, S.map_id, tensorHom_id]
  · change _ ≫ (w _ _).hom ≫ _ ◁ (w _ _).hom = (w _ _).hom ≫ _
    let W := (M.product V V').pair
    let c := (M.product V V').cut
    let t := (M.product V V').toProduct
    have := isIso_valueMap hr t (M.product V V').cocartesian m
    let u : OpTo G (R.obj (hr.pair W m)) _ := (value _).comp (R.map (hr.toValue W m))
    have hu' : IsUniversalArrow P u := (hR W.s _ inferInstance).comp (hv _)
    let p := χ.app (hr.pair W m) ≫ C.map (hr.wordIso W m).hom
    let n := (value m).comp (R.map (hr.proj W m))
    have hp {y : 𝒜} {Z : 𝒮} (f : OpTo G (C.obj y) Z) (g : W.obj ⟶ y) :
        f.comp (χ.app _ ≫ C.map ((hr.wordIso W m).hom ≫ g)) = (f.comp (C.map g)).comp p := by
      rw [C.map_comp]
      exact (congrArg (· ≫ f) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _)
    let a := ((op V).comp (C.map c.right)).comp p
    let b := ((op V').comp (C.map c.left)).comp p
    have ha : (wordOp M hr χ op V m).comp (R.map (splitRight hr c m)) = a :=
      (hword _ (map_splitRight hr c m)).trans (hp _ _)
    have hb : (wordOp M hr χ op V' _).comp (R.map (splitLeft hr c m)) = b :=
      (hword _ (map_splitLeft hr c m)).trans (hp _ _)
    have hn : (moduleOp M hr value V m).comp (R.map (splitRight hr c m)) = n := by
      rw [hcomp, splitRight_proj]
    have H₂ : Disjoint a.positions n.positions := by
      rw [← ha, ← hn]
      exact OpTo.disjoint_comp _ (hd V m)
    have han : ((moduleOp M hr value V' _).comp (R.map (splitLeft hr c m))).map (w V m).hom =
        a.tensor n H₂ := by
      rw [hcomp, splitLeft_proj, ← hcomp, OpTo.comp_map, hw, OpTo.comp_tensor]
      exact OpTo.tensor_congr ha hn _
    have H₃ : Disjoint b.positions (a.tensor n H₂).positions := by
      rw [← hb, ← han, OpTo.positions_map]
      exact OpTo.disjoint_comp _ (hd V' _)
    obtain ⟨H, hH⟩ := hμ V V'
    have H₁ : Disjoint a.positions b.positions := OpTo.disjoint_comp p H
    have hab : (wordOp M hr χ op (V ⊗ V') m).comp (R.map (pairMap hr t (𝟙 m))) =
        (a.tensor b H₁).map (μ T V V') := by
      rw [hword _ (map_pairMap hr t (𝟙 m)), hp, hH, ← OpTo.comp_map, OpTo.comp_tensor]
    have hn' : (moduleOp M hr value (V ⊗ V') m).comp (R.map (pairMap hr t (𝟙 m))) = n := by
      rw [hcomp, pairMap_proj, fiberInclusion.map_id, Category.comp_id]
    have h₁ : u.map (S.map (valueMap hr t (𝟙 m) ≫ (M.mulIso hr V V' m).hom)) =
        (valueOp M hr value V' _).comp (R.map (splitLeft hr c m)) := by
      rw [show valueMap hr t (𝟙 m) ≫ (M.mulIso hr V V' m).hom = split hr c m from
        (M.product V V').valueMap_comp_iso hr m, hmap, toValue_split, ← hcomp]
    have h₂ : u.map (S.map (valueMap hr t (𝟙 m))) =
        (valueOp M hr value (V ⊗ V') m).comp (R.map (pairMap hr t (𝟙 m))) := by
      rw [hmap, toValue_valueMap, ← hcomp]
    have hL : u.map (S.map (valueMap hr t (𝟙 m) ≫ (M.mulIso hr V V' m).hom) ≫ (w V' _).hom ≫
        T.obj V' ◁ (w V m).hom) = b.tensor (a.tensor n H₂) H₃ := by
      rw [OpTo.map_comp, h₁, OpTo.map_comp, OpTo.comp_map, hw, OpTo.comp_tensor, ← id_tensorHom,
        OpTo.tensor_map]
      exact OpTo.tensor_congr ((OpTo.map_id _).trans hb) han _
    have H₃' : Disjoint b.positions n.positions :=
      (disjoint_union_right.1 (OpTo.positions_tensor H₂ ▸ H₃)).2
    have H₄ := OpTo.disjoint_tensor_left H₁ H₂ H₃'
    have hR' : u.map (S.map (valueMap hr t (𝟙 m)) ≫ (w (V ⊗ V') m).hom ≫
        (δ T V V' ≫ (β_ _ _).hom) ▷ S.obj m ≫ (α_ _ _ _).hom) = b.tensor (a.tensor n H₂) H₃ := by
      rw [OpTo.map_comp, h₂, OpTo.map_comp, OpTo.comp_map, hw, OpTo.comp_tensor,
        OpTo.tensor_congr hab hn', ← OpTo.tensor_map_right _ H₄, ← OpTo.map_comp,
        ← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ_assoc, OpTo.map_comp,
        OpTo.tensor_map_right H₁ H₄ (β_ _ _).hom (by simpa using H₄),
        OpTo.tensor_congr (OpTo.tensor_braiding H₁) rfl,
        OpTo.tensor_associator H₁.symm (OpTo.disjoint_tensor_left H₁.symm H₃' H₂) H₂ H₃]
    refine (cancel_epi (S.map (valueMap hr t (𝟙 m)))).1 (OpTo.hom_ext hu' ?_)
    rw [← S.map_comp_assoc]
    exact hL.trans hR'.symm

end SatakeTheory.MainEquivalence

end
