import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.ColourValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Undotted
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainCobordism
import Mathlib.Analysis.Complex.Basic

/-!
# The colour value of a surface with closed seams

Between diagrams without marks colour the circles with two colours and sum over the colours of the
fringed sides of the seams, the other sides having the other colour. A region counts as in Lee's
theory, with its degree lowered by two for each dot and a half for each dot, and a seam counts
`-1` if its fringed side has the first colour. The value multiplies under stacking.

## Main definitions

* `BarNatan.dottedColourValue`: the value of a family of components with dots;
* `ClarkMorrisonWalker.DisorientedSurface.seamedColour`: the value of a surface.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.seamedColour_stack`,
  `ClarkMorrisonWalker.DisorientedSurface.seamedColour_sideBySide`,
  `ClarkMorrisonWalker.DisorientedSurface.seamedColour_plainSurface`.
-/

noncomputable section

namespace Canon.BarNatan

open ComponentData Sum

variable {A A' : Type*}

/-- A component with each dot lowering the degree by two. -/
def dropDots (p : ComponentData A) : ComponentData A :=
  ⟨p.boundary, p.degree - 2 * p.dots, 0⟩

/-- The colour value of dotted components: a dot is worth half of two degrees less. -/
def dottedColourValue (κ : A → Bool) (F : Multiset (ComponentData A)) : ℂ :=
  GaussianInt.toComplex (colourValue κ (F.map dropDots)) * (2⁻¹ : ℂ) ^ (F.map dots).sum

/-- Families multiply. -/
theorem dottedColourValue_add (κ : A → Bool) (F G : Multiset (ComponentData A)) :
    dottedColourValue κ (F + G) = dottedColourValue κ F * dottedColourValue κ G := by
  simp only [dottedColourValue, Multiset.map_add, colourValue_add, map_mul, Multiset.sum_add,
    pow_add]
  ring

/-- Renamed components have the values of the pulled back colours. -/
theorem dottedColourValue_map [DecidableEq A'] (φ : A → A') (κ : A' → Bool)
    (F : Multiset (ComponentData A)) :
    dottedColourValue κ (F.map (ComponentData.map φ)) = dottedColourValue (κ ∘ φ) F := by
  simp only [dottedColourValue, Multiset.map_map]
  congr 2
  rw [← colourValue_map φ κ, Multiset.map_map]
  rfl

variable [DecidableEq A]

/-- Lowering the degrees by the dots commutes with sums. -/
theorem dropDots_sum (F : Multiset (ComponentData A)) :
    dropDots F.sum = (F.map dropDots).sum := by
  induction F using Multiset.induction with
  | empty => simp [dropDots, ComponentData.ext_iff]
  | cons q F ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ← ih]
    refine ComponentData.ext rfl ?_ rfl
    show q.degree + F.sum.degree - 2 * ((q.dots + F.sum.dots : ℕ) : ℤ) = _
    simp only [dropDots, add_degree]
    push_cast
    ring

/-- Gluing commutes with lowering the degrees by the dots. -/
theorem amalgamate_map_dropDots (X : Multiset (ComponentData A)) :
    amalgamate (X.map dropDots) = (amalgamate X).map dropDots := by
  induction X using Multiset.induction with
  | empty => rfl
  | cons p X ih =>
    simp only [amalgamate] at ih
    simp only [amalgamate, Multiset.map_cons, Multiset.foldr_cons, ih, insertComponent,
      Multiset.filter_map, Function.comp_def]
    have hm : ∀ q, Meets (dropDots p) (dropDots q) ↔ Meets p q := fun _ => .rfl
    simp only [hm]
    rw [← dropDots_sum]
    congr 1
    refine ComponentData.ext rfl ?_ rfl
    simp only [dropDots, add_degree, add_dots]
    push_cast
    ring

/-- Gluing keeps values. -/
theorem dottedColourValue_amalgamate (κ : A → Bool) (F : Multiset (ComponentData A)) :
    dottedColourValue κ (amalgamate F) = dottedColourValue κ F := by
  rw [dottedColourValue, ← amalgamate_map_dropDots, colourValue_amalgamate, sum_dots_amalgamate,
    dottedColourValue]

open scoped Classical in
/-- Forgetting labels sums over their colours. -/
theorem sum_dottedColourValue_eq_comap [Fintype A] [Fintype A'] {φ : A' → A}
    (hφ : Function.Injective φ) {F : Multiset (ComponentData A)}
    (hF : ∀ a ∉ Set.range φ, F.countP (fun p => a ∈ p.boundary) = 1) (κ' : A' → Bool) :
    ∑ κ ∈ Finset.univ.filter (fun κ : A → Bool => κ ∘ φ = κ'), dottedColourValue κ F =
      dottedColourValue κ' (F.map (ComponentData.comap φ)) := by
  simp only [dottedColourValue]
  rw [← Finset.sum_mul, ← _root_.map_sum, sum_colourValue_eq_comap hφ, Multiset.map_map,
      Multiset.map_map,
    Multiset.map_map]
  · rfl
  · intro a ha
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    exact hF a ha

variable {X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype X] [Fintype Y]
  [Fintype Z]

/-- Summing over the colours of the common circles glues two families along them. -/
theorem dottedColourValue_gluedFamily {F : Multiset (ComponentData (X ⊕ Y))}
    (G : Multiset (ComponentData (Y ⊕ Z))) (hF : IsClosedFamily ∅ F) (x : X → Bool)
    (z : Z → Bool) :
    dottedColourValue (Sum.elim x z) (gluedFamily F G) =
      ∑ y : Y → Bool,
        dottedColourValue (Sum.elim x y) F * dottedColourValue (Sum.elim y z) G := by
  classical
  rw [gluedFamily, ← sum_dottedColourValue_eq_comap (Function.injective_id.sumMap inr_injective)]
  · refine Finset.sum_nbij' (fun κ => κ ∘ inr ∘ inl) (fun y => Sum.elim x (Sum.elim y z))
      (fun κ _ => Finset.mem_univ _) (fun y _ => ?_) (fun κ hκ => ?_) (fun y _ => rfl)
      fun κ hκ => ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext ?_⟩
      rintro (a | a) <;> rfl
    · funext a
      have h := congrFun (Finset.mem_filter.1 hκ).2
      rcases a with c | c | c
      exacts [(h (inl c)).symm, rfl, (h (inr c)).symm]
    · have h := congrFun (Finset.mem_filter.1 hκ).2
      rw [dottedColourValue_amalgamate, dottedColourValue_add, dottedColourValue_map,
        dottedColourValue_map]
      congr 1 <;> refine congrArg (dottedColourValue · _) (funext ?_) <;> rintro (c | c)
      exacts [h (inl c), rfl, rfl, h (inr c)]
  · intro a ha
    rcases a with a | a | a
    · exact absurd ⟨inl a, rfl⟩ ha
    · refine countP_amalgamate (Multiset.countP_pos.1 ?_)
      rw [Multiset.countP_add, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      refine Nat.lt_of_lt_of_le ?_ (Nat.le_add_right _ _)
      refine lt_of_lt_of_eq (Nat.one_pos) ((Multiset.countP_congr rfl fun p _ => propext ?_).trans
        ((hF.countP_eq (inr a)).trans (if_neg (Finset.notMem_empty _)))).symm
      exact (Function.injective_id.sumMap inl_injective).mem_finset_image (a := inr a)
    · exact absurd ⟨inr a, rfl⟩ ha

end Canon.BarNatan

namespace Canon.ClarkMorrisonWalker

open BarNatan ComponentData Sum

variable {S T U S' T' : DisorientedSmoothing}

namespace DisorientedSurface

/-- The colours of the atoms from those of the circles and of the fringed sides of the seams. -/
def sideColour {Z : Type} (x : S.Circle → Bool) (y : T.Circle → Bool) (c : Z → Bool) :
    SurfaceAtom S T Z → Bool :=
  Sum.elim x (Sum.elim y fun z => bif z.2 then c z.1 else !c z.1)

/-- The sign of the seams: `-1` for each fringed side of the first colour. -/
def seamSign {Z : Type} [Fintype Z] (c : Z → Bool) : ℂ :=
  ∏ z, if c z = true then 1 else -1

/-- The colour value of a surface with closed seams. -/
def seamedColour (f : DisorientedSurface S T) (x : S.Circle → Bool) (y : T.Circle → Bool) : ℂ :=
  ∑ c : f.Seam → Bool, seamSign c * dottedColourValue (sideColour x y c) f.seamRegions

/-- Homeomorphic surfaces have the same value. -/
theorem IsHomeomorphic.seamedColour_eq {f f' : DisorientedSurface S T} (h : f.IsHomeomorphic f') :
    f.seamedColour = f'.seamedColour := by
  classical
  obtain ⟨e, -, hreg⟩ := h
  funext x y
  have hsr : f'.seamRegions = f.seamRegions.map (ComponentData.map (renameSeams e)) := by
    rw [seamRegions, seamRegions, ← hreg, Multiset.map_map, Multiset.map_map]
    rfl
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun c => ?_
  congr 1
  · exact Fintype.prod_equiv e _ _ fun z => by simp
  · rw [hsr, dottedColourValue_map]
    refine congrArg (dottedColourValue · _) (funext ?_)
    rintro (a | a | ⟨z, b⟩) <;> simp [sideColour, renameSeams]

/-- Relabelled surfaces have the values of the pulled back colours. -/
theorem seamedColour_relabel (f : DisorientedSurface S T) (α : Relabelling S S')
    (β : Relabelling T T') (x : S'.Circle → Bool) (y : T'.Circle → Bool) :
    (f.relabel α β).seamedColour x y = f.seamedColour (x ∘ α.circle) (y ∘ β.circle) := by
  classical
  have hsr : (f.relabel α β).seamRegions =
      f.seamRegions.map (ComponentData.map (Sum.map α.circle (Sum.map β.circle id))) := by
    simp only [seamRegions, relabel, Multiset.map_map]
    rfl
  refine Finset.sum_congr rfl fun c _ => congrArg (seamSign c * ·) ?_
  rw [hsr]
  refine (dottedColourValue_map _ _ _).trans (congrArg (dottedColourValue · _) (funext ?_))
  rintro (a | a | a) <;> rfl

/-- Surfaces side by side multiply. -/
theorem seamedColour_sideBySide (f : DisorientedSurface S T) (g : DisorientedSurface S' T')
    (x : (DisorientedSmoothing.disjointUnion S S').Circle → Bool)
    (y : (DisorientedSmoothing.disjointUnion T T').Circle → Bool) :
    (f.sideBySide g).seamedColour x y =
      f.seamedColour (x ∘ inl) (y ∘ inl) * g.seamedColour (x ∘ inr) (y ∘ inr) := by
  classical
  have hsr : (f.sideBySide g).seamRegions =
      f.seamRegions.map (ComponentData.map leftAtom) +
        g.seamRegions.map (ComponentData.map rightAtom) := by
    simp only [seamRegions, sideBySide, Multiset.map_add, Multiset.map_map]
    rfl
  rw [seamedColour, seamedColour, seamedColour, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow f.Seam g.Seam Bool) _ _ fun c => ?_
  rw [hsr]
  refine (congrArg₂ (· * ·) (Fintype.prod_sum_type _) ((dottedColourValue_add _ _ _).trans
    (congrArg₂ (· * ·) (dottedColourValue_map _ _ _) (dottedColourValue_map _ _ _)))).trans
    ((mul_mul_mul_comm _ _ _ _).trans ?_)
  congr 2 <;> refine congrArg (dottedColourValue · _) (funext ?_) <;>
    rintro (a | a | a) <;> rfl

section stacking

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U)
  [IsEmpty S.Mark] [IsEmpty T.Mark] [IsEmpty U.Mark]

/-- The value of a stack is the product of the values. -/
theorem seamedColour_stack (x : S.Circle → Bool) (z : U.Circle → Bool) :
    (f.stack g).seamedColour x z = ∑ y, f.seamedColour x y * g.seamedColour y z := by
  classical
  let E := stackedSeamEquiv f g
  let term₁ : (f.Seam → Bool) → (T.Circle → Bool) → ℂ := fun c y =>
    seamSign c * dottedColourValue (sideColour x y c) f.seamRegions
  let term₂ : (g.Seam → Bool) → (T.Circle → Bool) → ℂ := fun c y =>
    seamSign c * dottedColourValue (sideColour y z c) g.seamRegions
  suffices h : ∀ c : (f.stack g).Seam → Bool,
      seamSign c * dottedColourValue (sideColour x z c) (f.stack g).seamRegions =
      ∑ y, term₁ (fun w => c (E (inl w))) y * term₂ (fun w => c (E (inr w))) y by
    simp only [seamedColour, h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ((E.arrowCongr (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun c => rfl
  intro c
  have hc : IsClosedFamily ∅ (f.seamRegions.map (ComponentData.map lowerSplit)) := by
    have hf := f.isClosedFamily_seamRegions
    refine ⟨fun a => ?_, fun p hp => ?_⟩
    · rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      rcases a with (a | a) | a
      · simpa [lowerSplit] using hf.countP_eq (inl a)
      · simpa [lowerSplit] using hf.countP_eq (inr (inr a))
      · simpa [lowerSplit] using hf.countP_eq (inr (inl a))
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
      obtain ⟨k, hk⟩ := hf.hasGenus q hq
      exact ⟨k, by rwa [map_degree, map_boundary,
        Finset.card_image_of_injective _ lowerSplit_injective]⟩
  let c₁ : f.Seam → Bool := fun w => c (E (inl w))
  let c₂ : g.Seam → Bool := fun w => c (E (inr w))
  have hsign : seamSign c = seamSign c₁ * seamSign c₂ :=
    (Fintype.prod_equiv E (fun w => if c (E w) = true then (1 : ℂ) else -1) _
      fun w => rfl).symm.trans (Fintype.prod_sum_type _)
  rw [seamRegions_stack, hsign]
  erw [dottedColourValue_map]
  rw [show sideColour x z c ∘ stackSplit f g =
      Sum.elim (Sum.elim x fun w => bif w.2 then c₁ w.1 else !c₁ w.1)
        (Sum.elim z fun w => bif w.2 then c₂ w.1 else !c₂ w.1) by
    funext a; rcases a with (a | ⟨w, b⟩) | (a | ⟨w, b⟩) <;> rfl]
  rw [dottedColourValue_gluedFamily _ hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [dottedColourValue_map]
  have hy : (Sum.elim (Sum.elim x fun w => bif w.2 then c₁ w.1 else !c₁ w.1) y ∘ lowerSplit :
      SurfaceAtom S T f.Seam → Bool) = sideColour x y c₁ := by
    funext a; rcases a with a | a | a <;> rfl
  rw [hy]
  exact mul_mul_mul_comm _ _ _ _

end stacking

variable [IsEmpty S.Mark] [IsEmpty T.Mark]

/-- The value of a surface without seams or dots is that of its cobordism. -/
theorem seamedColour_plainSurface
    (f : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle))
    (hf : f.IsUndotted) (x : S.Circle → Bool) (y : T.Circle → Bool) :
    (plainSurface f).seamedColour x y =
      GaussianInt.toComplex (cobordismColour f x y Fin.elim0) := by
  classical
  have : IsEmpty (plainSurface f).Seam := inferInstance
  rw [seamedColour, Fintype.sum_unique, seamSign, Finset.univ_eq_empty, Finset.prod_empty,
    one_mul]
  have hreg : (plainSurface f).seamRegions =
      f.components.map (ComponentData.map plainAtom) := by
    refine (Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun p _ => ?_)
    refine ComponentData.ext rfl ?_ rfl
    show 4 * p.degree / 4 = p.degree
    omega
  rw [hreg]
  refine (dottedColourValue_map _ _ _).trans ?_
  have hdots : ∀ p ∈ f.components, p.dots = 0 := hf
  have hdrop : ∀ p ∈ f.components, dropDots p = id p := fun p hp =>
    ComponentData.ext rfl (by simp [dropDots, hdots p hp]) (hdots p hp).symm
  rw [dottedColourValue, Multiset.map_congr rfl hdrop, Multiset.map_id,
    Multiset.sum_eq_zero fun n hn => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hn; exact hdots p hp,
    pow_zero, mul_one]
  refine congrArg (fun κ => GaussianInt.toComplex (colourValue κ _)) (funext ?_)
  rintro (a | a | a)
  exacts [rfl, rfl, a.elim0]

/-- The value of the product surface is that of the identity. -/
theorem seamedColour_refl (x y : S.Circle → Bool) :
    (DisorientedSurface.refl S).seamedColour x y = if x = y then 1 else 0 := by
  classical
  rw [← (isHomeomorphic_plainSurface_id S).seamedColour_eq,
    seamedColour_plainSurface _ (Cobordism.isUndotted_id _), cobordismColour]
  split_ifs with h
  · refine (congrArg _ (Multiset.prod_eq_one fun v hv => ?_)).trans (map_one _)
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hv
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hp
    · rw [componentColourValue_of_mem _ (Finset.mem_insert_self _ _), if_pos]
      · simp [colourWeight, Cobordism.cylinder]
      · simp [Cobordism.cylinder, h]
    · exact z.elim0
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    refine (congrArg _ (colourValue_eq_zero _ (p := Cobordism.cylinder z)
      (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ _)))) ?_)).trans
      (map_zero _)
    exact componentColourValue_eq_zero _ (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hz

end DisorientedSurface

end Canon.ClarkMorrisonWalker

end
