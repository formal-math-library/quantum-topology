import Canon.Lemmas.FurtherTheory.RelativeTensor.OrderedTwoSided
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap
import Canon.Lemmas.InfinityCat.Witnesses.TraceFunctor.Subsets
import Canon.Lemmas.FurtherNotions.AssociatedMap.ActionEnds
import Canon.Models.FurtherNotions.EnvelopingAlgebra.MonoidIntervals
import Canon.Models.FurtherNotions.EnvelopingAlgebra.PowerSetBimodule

/-!
# The truth values as a bimodule over themselves

The trivial monoid has the truth values as its subsets, with conjunction.  Its bar construction as a
bimodule over itself consists of families `(x, a₁, …, aₖ, y)` of truth values, as that of the truth
values acting on themselves from the right and from the left.  So the conjunction of the truth
values is a functor of a cone on this bar construction.

## Main results

* `FurtherNotions.TruthPairing.exists_bimodule`: the truth values act on themselves from both sides.
* `FurtherNotions.TruthPairing.exists_isConeFunctor`: the functors of cones on the bar construction.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat FurtherTheory MonoidBar MonoidTrace FoundationalLemmas.MonoidAction
open FurtherTheory.StableRelativeTensor.OrderedBar FurtherTheory.OrderedTwoSided
open scoped Pointwise

noncomputable section

namespace FurtherNotions.TruthPairing

/-- The pairs of elements of the trivial monoid. -/
abbrev Pair : Type := PUnit.{1} × PUnit.{1}ᵐᵒᵖ

/-- The subsets of the pairs are two truth values, in their order. -/
abbrev linearOrderSet : LinearOrder (Set Pair) :=
  { (inferInstance : PartialOrder (Set Pair)) with
    le_total := fun s t => by
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact Or.inl (Set.empty_subset t)
      · exact Or.inr fun y _ => Subsingleton.elim x y ▸ hx
    toDecidableLE := Classical.decRel _
    min := fun s t => @ite _ (s ≤ t) (Classical.dec _) s t
    max := fun s t => @ite _ (s ≤ t) (Classical.dec _) t s
    min_def := fun _ _ => by congr
    max_def := fun _ _ => by congr }

attribute [local instance] linearOrderSet

section Sets

/-- The set with an element exactly if `s` has one. -/
def conv {α β : Type} (s : Set α) : Set β := {_x | s.Nonempty}

theorem nonempty_conv {α β : Type} [Nonempty β] {s : Set α} :
    (conv s : Set β).Nonempty ↔ s.Nonempty :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨Classical.arbitrary β, h⟩⟩

/-- Subsets of a point are equal if both have elements or none. -/
theorem ext_nonempty {α : Type} [Subsingleton α] {s t : Set α}
    (h : s.Nonempty ↔ t.Nonempty) : s = t :=
  Set.ext fun x => ⟨fun hx => (h.1 ⟨x, hx⟩).elim fun y hy => Subsingleton.elim y x ▸ hy,
    fun hx => (h.2 ⟨x, hx⟩).elim fun y hy => Subsingleton.elim y x ▸ hy⟩

theorem conv_conv {α β : Type} [Subsingleton α] [Nonempty α] [Nonempty β] (s : Set α) :
    conv (conv s : Set β) = s :=
  ext_nonempty (nonempty_conv.trans nonempty_conv)

theorem conv_mono {α β : Type} {s t : Set α} (h : s ≤ t) : (conv s : Set β) ≤ conv t :=
  fun _ hs => Set.Nonempty.mono h hs

end Sets

/-- An ordered product of sets of pairs has an element exactly if the sets have. -/
theorem nonempty_segProd {k : ℕ} (s : Fin k → Set Pair) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    (segProd s a b).Nonempty ↔ ∀ i : Fin k, a ≤ i → (i : ℕ) < b → (s i).Nonempty := by
  constructor
  · rintro ⟨m, hm⟩ i h₁ h₂
    obtain ⟨g, hg, -⟩ := (PowerSets.mem_segProd_iff s hab hb m).1 hm
    exact ⟨_, hg i h₁ h₂⟩
  · exact fun h => ⟨_, (PowerSets.mem_segProd_iff s hab hb _).2 ⟨fun _ => 1,
      fun i h₁ h₂ => (h i h₁ h₂).elim fun y hy => Subsingleton.elim y 1 ▸ hy, rfl⟩⟩

/-- The entries of `(x, a₁, …, aₖ, y)`. -/
def entry {k : ℕ} (v : (Fin k → Set Pair) × (Set Pair × Set Pair)) (c : ℕ) : Set Pair :=
  if c = 0 then v.2.1 else if h : c - 1 < k then v.1 ⟨c - 1, h⟩ else v.2.2

variable {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
  (v : (Fin k → Set Pair) × (Set Pair × Set Pair))

theorem entry_zero : entry v 0 = v.2.1 := if_pos rfl

theorem entry_succ (l : Fin k) : entry v (l + 1) = v.1 l :=
  (if_neg (Nat.succ_ne_zero _)).trans (dif_pos (by simp))

theorem entry_last {c : ℕ} (hc : k < c) : entry v c = v.2.2 :=
  (if_neg (by omega)).trans (dif_neg (by omega))

/-- The entries that an entry of the image is made of. -/
theorem nonempty_segProd_entry {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    (segProd v.1 a b).Nonempty ↔ ∀ i, a + 1 ≤ i → i < b + 1 → (entry v i).Nonempty := by
  refine (nonempty_segProd v.1 hab hb).trans ⟨fun h i h₁ h₂ => ?_, fun h i h₁ h₂ => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact entry_succ v ⟨i, by omega⟩ ▸ h ⟨i, by omega⟩ (by simpa using h₁) (by simpa using h₂)
  · exact entry_succ v i ▸ h (i + 1) (by omega) (by omega)

theorem nonempty_first : (twoSidedMap φ v).2.1.Nonempty ↔
    ∀ i, i < (φ 0 : ℕ) + 1 → (entry v i).Nonempty := by
  change (v.2.1 * segProd v.1 0 (φ 0)).Nonempty ↔ _
  rw [Set.mul_nonempty, nonempty_segProd_entry v (Nat.zero_le _) (Fin.is_le _)]
  refine ⟨fun h i hi => ?_, fun h => ⟨entry_zero v ▸ h 0 (Nat.succ_pos _), fun i _ hi => h i hi⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | h'
  · exact (entry_zero v).symm ▸ h.1
  · exact h.2 i h' hi

theorem nonempty_mid (l : Fin m) : ((twoSidedMap φ v).1 l).Nonempty ↔
    ∀ i, (φ l.castSucc : ℕ) + 1 ≤ i → i < (φ l.succ : ℕ) + 1 → (entry v i).Nonempty :=
  nonempty_segProd_entry v (φ.monotone (Fin.castSucc_le_succ l)) (Fin.is_le _)

theorem nonempty_last : (twoSidedMap φ v).2.2.Nonempty ↔
    ∀ i, (φ (Fin.last m) : ℕ) + 1 ≤ i → i < k + 2 → (entry v i).Nonempty := by
  change (segProd v.1 (φ (Fin.last m)) k * v.2.2).Nonempty ↔ _
  rw [Set.mul_nonempty, nonempty_segProd_entry v (Fin.is_le _) le_rfl]
  refine ⟨fun h i h₁ h₂ => ?_, fun h => ⟨fun i h₁ h₂ => h i h₁ (by omega),
    entry_last v (Nat.lt_succ_self k) ▸ h (k + 1) (by have := (φ (Fin.last m)).is_le; omega)
      (by omega)⟩⟩
  rcases Nat.lt_or_ge i (k + 1) with h' | h'
  · exact h.1 i h₁ h'
  · exact (entry_last v h').symm ▸ h.2

section Families

variable (Y : (DeltaN.{1} 1)ᵒᵖ)

/-- The interval of the bar construction over an interval. -/
abbrev barInterval : (DeltaN.{1} 1)ᵒᵖ :=
  op (DeltaN.barOverObj Y.unop).left

/-- The families of subsets of the members of the bar construction of the trivial monoid. -/
abbrev Values : Type :=
  ∀ c : Fin ((barFamily PUnit).obj Y).card, Set (((barFamily PUnit).obj Y).mem c)

/-- The members of the bar construction of the trivial monoid have one element each. -/
local instance (c : Fin ((barFamily PUnit).obj Y).card) :
    Unique (((barFamily PUnit).obj Y).mem c) :=
  inferInstanceAs (Unique (∀ i, (folding PUnit).app Y i = some c → PUnit))

/-- A member of the bar construction, by its number. -/
abbrev member (c : ℕ) (hc : c < len Y + 2) : Fin ((barFamily PUnit).obj Y).card :=
  cell (barInterval Y) c hc

variable {Y}

/-- A family of subsets as subsets of pairs. -/
def toPairs (s : Values Y) : (Fin (len Y) → Set Pair) × (Set Pair × Set Pair) :=
  (fun l => conv (s (member Y (l + 1) (by omega))),
    (conv (s (member Y 0 (by omega))), conv (s (member Y (len Y + 1) (by omega)))))

theorem entry_toPairs (s : Values Y) (c : Fin ((barFamily PUnit).obj Y).card) :
    entry (toPairs s) c = conv (s c) := by
  obtain ⟨c, hc⟩ : ∃ a : ℕ, ∃ h, c = member Y a h := ⟨c, cell_lt (x := barInterval Y) c, rfl⟩
  obtain ⟨hc, rfl⟩ := hc
  change entry (toPairs s) c = _
  rcases Nat.eq_zero_or_pos c with rfl | h
  · exact entry_zero _
  · obtain ⟨c, rfl⟩ : ∃ a, c = a + 1 := ⟨c - 1, by omega⟩
    rcases Nat.lt_or_ge c (len Y) with h' | h'
    · exact entry_succ (toPairs s) ⟨c, h'⟩
    · obtain rfl : c = len Y := by omega
      exact entry_last _ (Nat.lt_succ_self _)

variable (Y) in
/-- A family of subsets is a family of subsets of pairs. -/
def split : Values Y ≃ (Fin (len Y) → Set Pair) × (Set Pair × Set Pair) where
  toFun := toPairs
  invFun v c := conv (entry v c)
  left_inv s := funext fun c => (congrArg conv (entry_toPairs s c)).trans (conv_conv _)
  right_inv v := Prod.ext (funext fun l => (conv_conv _).trans (entry_succ v l))
    (Prod.ext ((conv_conv _).trans (entry_zero v))
      ((conv_conv _).trans (entry_last v (Nat.lt_succ_self _))))

theorem nonempty_entry (s : Values Y) (c : Fin ((barFamily PUnit).obj Y).card) :
    (entry (split Y s) c).Nonempty ↔ (s c).Nonempty :=
  (iff_of_eq (congrArg Set.Nonempty (entry_toPairs s c))).trans nonempty_conv

variable {Y' : (DeltaN.{1} 1)ᵒᵖ} (f : Y ⟶ Y')

/-- The map of the intervals of the bar construction. -/
abbrev barArrow : barInterval Y ⟶ barInterval Y' :=
  (DeltaN.barOver.map f.unop).left.op

theorem vert_barArrow_zero : vert (barArrow f) 0 = 0 := rfl

theorem vert_barArrow_succ (t : Fin (len Y' + 1)) :
    vert (barArrow f) (t + 1) = ((f.unop 0).toOrderHom t : ℕ) + 1 :=
  (vert_eq (barArrow f) t.castSucc.succ).trans
    (congrArg Fin.val (DeltaN.barFun_mid (f.unop 0).toOrderHom t))

theorem vert_barArrow_last : vert (barArrow f) (len Y' + 2) = len Y + 2 :=
  (vert_eq (barArrow f) (Fin.last (len Y' + 2))).trans
    (congrArg Fin.val (DeltaN.barFun_last (f.unop 0).toOrderHom))

/-- An image has an element if the subsets have. -/
theorem nonempty_image (s : Values Y) (c : Fin ((barFamily PUnit).obj Y').card) :
    (PowerSets.image ((barFamily PUnit).map f) c fun i => s i.1).Nonempty ↔
      ∀ i : ℕ, vert (barArrow f) c ≤ i → i < vert (barArrow f) (c + 1) →
        (entry (split Y s) i).Nonempty := by
  have hi (i : Fin ((barFamily PUnit).obj Y).card) :
      ((barFamily PUnit).map f).index i = some c ↔
        vert (barArrow f) c ≤ i ∧ (i : ℕ) < vert (barArrow f) (c + 1) :=
    (iff_of_eq (congrArg (· = some c)
      (congrFun (FoundationalLemmas.index_pushFamily_map (circleFamily PUnit) (folding PUnit) f)
        i))).trans (cut_map_eq_some_iff' (barArrow f) i c)
  rw [PowerSets.image, Set.image_nonempty]
  constructor
  · rintro ⟨x, hx⟩ i h₁ h₂
    let j := member Y i (h₂.trans_le (vert_le (barArrow f) _))
    exact (nonempty_entry s j).2 ⟨_, hx j ((hi j).2 ⟨h₁, h₂⟩)⟩
  · exact fun h => ⟨fun _ _ => default, fun i h' => ((nonempty_entry s i).1
      (h i ((hi i).1 h').1 ((hi i).1 h').2)).elim fun y hy =>
        (Subsingleton.elim y default ▸ hy : default ∈ s i)⟩

/-- **Images multiply the subsets of pairs.** -/
theorem split_image (s : Values Y) :
    split Y' (fun c => PowerSets.image ((barFamily PUnit).map f) c fun i => s i.1) =
      twoSidedMap (f.unop 0).toOrderHom (split Y s) := by
  refine Prod.ext (funext fun l => ext_nonempty ?_) (Prod.ext (ext_nonempty ?_) (ext_nonempty ?_))
  · refine nonempty_conv.trans ((nonempty_image f s _).trans
      (Iff.trans ?_ (nonempty_mid _ _ l).symm))
    have h₁ := vert_barArrow_succ f l.castSucc
    have h₂ := vert_barArrow_succ f l.succ
    change (∀ i, vert (barArrow f) (l + 1) ≤ i → i < vert (barArrow f) (l + 1 + 1) → _) ↔ _
    rw [Fin.val_castSucc] at h₁
    rw [Fin.val_succ] at h₂
    rw [h₁, h₂]
  · refine nonempty_conv.trans ((nonempty_image f s _).trans
      (Iff.trans ?_ (nonempty_first _ _).symm))
    have h₂ := vert_barArrow_succ f 0
    change (∀ i, vert (barArrow f) 0 ≤ i → i < vert (barArrow f) (0 + 1) → _) ↔ _
    rw [Fin.val_zero] at h₂
    rw [vert_barArrow_zero, h₂]
    exact forall_congr' fun i => ⟨fun h => h (Nat.zero_le i), fun h _ => h⟩
  · refine nonempty_conv.trans ((nonempty_image f s _).trans
      (Iff.trans ?_ (nonempty_last _ _).symm))
    have h₁ := vert_barArrow_succ f (Fin.last _)
    change (∀ i, vert (barArrow f) (len Y' + 1) ≤ i →
      i < vert (barArrow f) (len Y' + 1 + 1) → _) ↔ _
    rw [Fin.val_last] at h₁
    rw [h₁, vert_barArrow_last]

end Families

/-! ### The bar construction of the truth values -/

section Bar

/-- An isomorphism over the base is an equivalence over it. -/
theorem isEquivalenceOver_iso {X Y B : SSet.{u}} (i : X ≅ Y) {q : X ⟶ B} {q' : Y ⟶ B}
    (h : i.hom ≫ q' = q) (hq : InnerFibration q) (hq' : InnerFibration q') :
    IsEquivalenceOver q q' i.hom := by
  refine ⟨h, i.inv, ?_, ?_, ?_⟩
  · rw [← h, Iso.inv_hom_id_assoc]
  · rw [Iso.hom_inv_id]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  · rw [Iso.inv_hom_id]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- The functor of a cone may leave every bar construction that its diagram classifies. -/
theorem exists_isConeFunctor_of_isClassifyingEquivalence
    {C : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u}} {A M N : SSet.{u}}
    {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
    {f : catElements (barCategory C) ⟶ pullback r l}
    (hf : IsClassifyingEquivalence (barCategory C) (barToBase p r l) f) :
    ∃ (T : SSet.{u}) (P : pullback r l ⟶ T), IsConeFunctor C p r l P := by
  have := quasicategory_nDelta_one.{u}
  obtain ⟨_, T, _, P, g, R, -, hR, hE, hP⟩ := InfinityCat.exists_isConeFunctor C
  have : Quasicategory T := hE.2.1
  obtain ⟨h, -, hfh, -⟩ := hf.2.exists_inverse (isCoCartesianFibration_catElementsProj _)
  refine ⟨T, h ≫ g ≫ P, f, R, hf, hR, hE, hP.trans ?_⟩
  have e := hfh.areNaturallyEquivalent.comp_right (g ≫ P)
  simp only [Category.assoc, Category.id_comp] at e
  exact e

/-- The infinity-categories of the bar construction of the subsets of the trivial monoid. -/
def barValues : (DeltaN.{0} 1)ᵒᵖ ⥤ CatObj.{0} :=
  DeltaN.changeUniverse.{1, 0} 1 ⋙ barFamily PUnit ⋙ PowerSets.functor ⋙
    CoherentNerve.underlying PresentableFamily.subcategory.{0, 0}.inclusion ⋙
      CoherentNerve.underlying CatFamily.product

theorem barCategory_cone {G : Fin 1 ⥤ TypeProd}
    (α : CategoryTheory.Prod.fst (DeltaN.{1} 1)ᵒᵖ (Fin 1) ⋙ barFamily PUnit ⟶
      CategoryTheory.Prod.snd _ _ ⋙ G) :
    barCategory (nerveMap (Join.mkFunctor (barFamily PUnit) G α) ≫ PowerSets.map) =
      strictDiagram barValues := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (congrArg (CatInftyTimes.product.app d)
    (CoherentNerve.ofOrderFunctor_comp_enriched _ _)).trans ?_
  refine (CoherentNerve.ofOrderFunctor_comp_enriched _ _).trans ?_
  rfl

theorem monotone_split (Y : (DeltaN.{1} 1)ᵒᵖ) : Monotone (split Y) :=
  fun _ _ h => ⟨fun _ => conv_mono (h _), conv_mono (h _), conv_mono (h _)⟩

theorem monotone_split_symm (Y : (DeltaN.{1} 1)ᵒᵖ) : Monotone (split Y).symm := by
  intro v v' h c
  refine conv_mono ?_
  unfold entry
  split_ifs
  · exact h.2.1
  · exact h.1 _
  · exact h.2.2

/-- The bar construction of the subsets is that of the regular actions. -/
def barAction : FurtherNotions.AssociatedMap.StrictAction barValues
    (nerveMap (OrderedElements.π (twoSidedFunctor (Set Pair)))) :=
  OrderedElements.strictAction (fun i => piNerveIso
    (Q := fun c => Set (((barFamily PUnit).obj ((DeltaN.changeUniverse.{1, 0} 1).obj i)).mem c))
    ((split ((DeltaN.changeUniverse.{1, 0} 1).obj i)).trans
      (PowerSets.fibreEquiv (twoSidedFunctor (Set Pair)) i))
    (fun h => ⟨monotone_split _ h⟩) fun h => monotone_split_symm _ h.down)
    fun f x => split_image ((DeltaN.changeUniverse.{1, 0} 1).map f) fun c =>
      PowerSets.elements (x c)

end Bar

/-! ### The subsets of the pairs acting on themselves -/

section Module

attribute [local instance] MulAction.prodOfSMulCommClass

theorem conv_smul (s : Set Pair) (t : Set PUnit) :
    (conv (s • t) : Set Pair) = s * conv t :=
  ext_nonempty (nonempty_conv.trans (Set.smul_nonempty.trans
    ((and_congr_right' nonempty_conv.symm).trans Set.mul_nonempty.symm)))

theorem conv_mul (s t : Set Pair) : (conv (s * t) : Set PUnit) = s • (conv t : Set PUnit) :=
  ext_nonempty (nonempty_conv.trans (Set.mul_nonempty.trans
    ((and_congr_right' nonempty_conv.symm).trans Set.smul_nonempty.symm)))

attribute [local instance] isOrderedSMul_self

/-- The subsets of the point as subsets of the pairs. -/
def toSelf : OrderedElements (OrderedAction.actFunctor (Set Pair) (Set PUnit.{1})) ⥤
    OrderedElements (OrderedAction.actFunctor (Set Pair) (Set Pair)) where
  obj x := ⟨x.base, (x.val.1, conv x.val.2)⟩
  map f := ⟨f.1, ⟨f.2.1, (conv_smul _ _).ge.trans (conv_mono f.2.2)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The subsets of the pairs as subsets of the point. -/
def ofSelf : OrderedElements (OrderedAction.actFunctor (Set Pair) (Set Pair)) ⥤
    OrderedElements (OrderedAction.actFunctor (Set Pair) (Set PUnit.{1})) where
  obj x := ⟨x.base, (x.val.1, conv x.val.2)⟩
  map f := ⟨f.1, ⟨f.2.1, (conv_mul _ _).ge.trans (conv_mono f.2.2)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem toSelf_comp_ofSelf : nerveMap toSelf ≫ nerveMap ofSelf = 𝟙 _ :=
  OrderedElements.nerve_hom_ext _ rfl fun _ => ComposableArrows.ext₀
    (congrArg (OrderedElements.mk _) (Prod.ext rfl (conv_conv _)))

theorem ofSelf_comp_toSelf : nerveMap ofSelf ≫ nerveMap toSelf = 𝟙 _ :=
  OrderedElements.nerve_hom_ext _ rfl fun _ => ComposableArrows.ext₀
    (congrArg (OrderedElements.mk _) (Prod.ext rfl (conv_conv _)))

/-- The trivial monoid as a bimodule over itself: the subsets of the pairs act on themselves. -/
theorem isModuleCategory_self : IsModuleCategory
    (moduleDiagram TypeProd.proj PowerSets.map (actionModule Pair PUnit.{1}))
    (orderedBarProj (Set Pair)) (OrderedAction.proj (Set Pair) (Set Pair)) := by
  have := quasicategory_nDelta_one.{0}
  have h := PowerSets.isModuleCategory Pair PUnit.{1}
  have := (isDeltaMonoidal_orderedBarProj (Set Pair)).isCoCartesianFibration.1
  have h₁ : InnerFibration (OrderedAction.proj (Set Pair) (Set PUnit.{1}) ≫ orderedBarProj _) :=
    (OrderedElements.isCoCartesianFibration_nerveMap_π _).1
  have h₂ : InnerFibration (OrderedAction.proj (Set Pair) (Set Pair) ≫ orderedBarProj _) :=
    (OrderedElements.isCoCartesianFibration_nerveMap_π _).1
  refine ⟨OrderedAction.isLeftTensored _ _,
    (h.2.iff_exists_isEquivalenceOver (isCoCartesianFibration_catElementsProj _)).2
      ⟨nerveMap toSelf, 𝟙 _, ⟨rfl, nerveMap ofSelf, rfl, ?_, ?_⟩,
        CatTransfer.isEquivalenceOver_refl _, ?_⟩⟩
  · rw [toSelf_comp_ofSelf]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  · rw [ofSelf_comp_toSelf]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  · rw [Category.comp_id]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- **The subsets of the trivial monoid are a bimodule over themselves**: the subsets of the pairs
act on themselves. -/
theorem exists_bimodule (h : IsOperadMap (assProj ≫ nfinInv) TypeProd.proj (monoidAlgebra PUnit)) :
    ∃ K, IsRegularBimodule TypeProd.proj (onIntervals h) K ∧
      IsModuleCategory (moduleDiagram TypeProd.proj PowerSets.map K.1) (orderedBarProj (Set Pair))
        (OrderedAction.proj (Set Pair) (Set Pair)) :=
  ⟨_, (congrArg (IsRegularBimodule TypeProd.proj · _)
    (eq_onIntervals _ (monoidAlg_comp_fst PUnit)).symm).mpr (isRegularBimodule_actionModule PUnit),
    isModuleCategory_self⟩

end Module

/-! ### The pairing -/

attribute [local instance] isOrderedSMul_self in
/-- **Every cone on the bar construction of the truth values is a functor of two variables** on the
truth values that act on themselves from both sides. -/
theorem exists_isConeFunctor {G : Fin 1 ⥤ TypeProd}
    (α : CategoryTheory.Prod.fst (DeltaN.{1} 1)ᵒᵖ (Fin 1) ⋙ barFamily PUnit ⟶
      CategoryTheory.Prod.snd _ _ ⋙ G) : ∃ (T : SSet.{0})
    (P : pullback (rightProj (Set Pair)) (OrderedAction.proj (Set Pair) (Set Pair)) ⟶ T),
      IsConeFunctor (nerveMap (Join.mkFunctor (barFamily PUnit) G α) ≫ PowerSets.map)
        (orderedBarProj (Set Pair)) (rightProj (Set Pair))
        (OrderedAction.proj (Set Pair) (Set Pair)) P := by
  have hq := OrderedElements.isCoCartesianFibration_nerveMap_π (twoSidedFunctor (Set Pair))
  have := hq.1
  have hb := (regularBar_setting (G := Set Pair)).1
  have h : ∃ f, IsClassifyingEquivalence (strictDiagram barValues)
      (nerveMap (OrderedElements.π (twoSidedFunctor (Set Pair)))) f :=
    ⟨_, barAction.isClassifyingEquivalence_toFibration hq⟩
  rw [← barCategory_cone α] at h
  obtain ⟨f, hf⟩ := h
  exact exists_isConeFunctor_of_isClassifyingEquivalence ⟨hb, hf.2.comp
    (isEquivalenceOver_iso (barIso (Set Pair)) (barIso_hom_barToBase _) hq.1 hb.1)
    (isCoCartesianFibration_catElementsProj _)⟩

end FurtherNotions.TruthPairing
