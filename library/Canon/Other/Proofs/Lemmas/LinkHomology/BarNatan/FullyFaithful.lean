import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Reduction
import Canon.Other.Proofs.LinkHomology.BarNatan.KhovanovTQFT

/-!
# The TQFT is fully faithful

Between smoothings without ends the cobordisms made of discs with at most one dot span the
morphisms, and the TQFT sends them to the elementary matrices. So it is bijective on morphisms.
-/

namespace Canon.BarNatan

open ComponentData Sum Cobordism LinkHomology

variable {k : Type*} [CommRing k] {S T : Smoothing 0}

/-- The dots of the disc cobordism that is sent to an elementary matrix. -/
def elementaryDots (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    S.Circle ⊕ T.Circle → ℕ :=
  Sum.elim (fun c => if x c = .x then 0 else 1) fun c => if y c = .x then 1 else 0

lemma isDisc_zero_iff {p : ComponentData (Atom S T)} :
    p.IsDisc ↔ p.boundary.card = 1 ∧ p.degree = 1 := by
  have hw : walls p = ∅ := Subsingleton.elim _ _
  have hb : boundaryCircles p = p.boundary.card := by
    rw [boundaryCircles_eq_card_image, Finset.card_image_of_injective]
    rintro (a | a | a) (b | b | b) h <;>
      first | exact a.elim0 | exact b.elim0 | simp_all [curveOf]
  rw [IsDisc, hw, hb, Finset.card_empty]
  simp only [Nat.cast_zero, add_zero, Finset.notMem_empty, false_implies, implies_true, true_and]
  exact and_congr_right fun _ => by omega

lemma exists_eq_discs {h : Cobordism S T} (hh : h.IsDottedDiscs) :
    ∃ (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel),
      h = discs (elementaryDots x y) := by
  classical
  have hex : ∀ c : S.Circle ⊕ T.Circle, ∃ p ∈ h.components, c.map id inl ∈ p.boundary :=
    fun c => Multiset.countP_pos.1 ((h.countP_eq_one _).symm ▸ Nat.one_pos)
  choose q hq hmem using hex
  have hbd : ∀ c, (q c).boundary = {c.map id inl} := fun c => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (isDisc_zero_iff.1 (hh _ (hq c)).1).1
    rw [ha, Finset.singleton_inj]
    exact (Finset.mem_singleton.1 (ha ▸ hmem c)).symm
  refine ⟨fun c => if (q (inl c)).dots = 0 then .x else .one,
    fun c => if (q (inr c)).dots = 0 then .one else .x, ?_⟩
  have hinj : Function.Injective q := fun a b e => by
    have : ({a.map id inl} : Finset (Atom S T)) = {b.map id inl} := by rw [← hbd, ← hbd, e]
    exact (Function.injective_id.sumMap inl_injective) (Finset.singleton_inj.1 this)
  have hnd : h.components.Nodup := Multiset.nodup_iff_count_le_one.2 fun p => by
    by_cases hp : p ∈ h.components
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (isDisc_zero_iff.1 (hh p hp).1).1
      refine le_trans ?_ (h.countP_eq_one a).le
      rw [Multiset.count, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
      refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun r hr => ?_)
      subst hr; simp [ha]
    · simp [Multiset.count_eq_zero_of_notMem hp]
  apply Cobordism.ext
  have hcomp : h.components = (Finset.univ : Finset (S.Circle ⊕ T.Circle)).val.map q := by
    refine (Multiset.Nodup.ext hnd ((Multiset.nodup_map_iff_of_injective hinj).2
      Finset.univ.nodup)).2 fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (isDisc_zero_iff.1 (hh p hp).1).1
      obtain ⟨c, rfl⟩ : ∃ c : S.Circle ⊕ T.Circle, c.map id inl = a := by
        rcases a with a | a | a
        exacts [⟨inl a, rfl⟩, ⟨inr a, rfl⟩, a.elim0]
      refine Multiset.mem_map.2 ⟨c, Finset.mem_univ c, ?_⟩
      have h1 := h.countP_eq_one (c.map id inl)
      rw [Multiset.countP_eq_card_filter, Multiset.card_eq_one] at h1
      obtain ⟨r, hr⟩ := h1
      have e1 : p ∈ ({r} : Multiset _) := hr ▸ Multiset.mem_filter.2 ⟨hp, by simp [ha]⟩
      have e2 : q c ∈ ({r} : Multiset _) := hr ▸ Multiset.mem_filter.2 ⟨hq c, hmem c⟩
      rw [Multiset.mem_singleton] at e1 e2
      rw [e1, e2]
    · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hp
      exact hq c
  rw [hcomp]
  refine Multiset.map_congr rfl fun c _ => ComponentData.ext (hbd c)
    (isDisc_zero_iff.1 (hh _ (hq c)).1).2 ?_
  have := (hh _ (hq c)).2
  rcases c with c | c <;> simp only [elementaryDots, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp_all <;> omega

lemma cobordismCoeff_discs (x x' : S.Circle → KhovanovLabel) (y y' : T.Circle → KhovanovLabel) :
    cobordismCoeff k (discs (elementaryDots x y)) x' y' =
      if x = x' ∧ y = y' then 1 else 0 := by
  have hl : ∀ a : KhovanovLabel, a = .one ∨ a = .x := fun a => by cases a <;> simp
  have hv : ∀ c : S.Circle ⊕ T.Circle,
      componentValue k (labelWeight x' y') (⟨{c.map id inl}, 1, elementaryDots x y c⟩ :
        ComponentData (Atom S T)) =
        if Sum.elim x y c = Sum.elim x' y' c then 1 else 0 := by
    intro c
    have hg : (⟨{c.map id inl}, 1, elementaryDots x y c⟩ : ComponentData (Atom S T)).genus = 0 :=
      genus_eq (by simp)
    rw [componentValue, hg]
    rcases c with c | c
    · simp only [elementaryDots, labelWeight, Sum.map_inl, Finset.sum_singleton,
        Sum.elim_inl, id_eq, pow_zero, add_zero]
      rcases hl (x c) with h | h <;> rcases hl (x' c) with h' | h' <;> simp [h, h']
    · simp only [elementaryDots, labelWeight, Sum.map_inr, Finset.sum_singleton,
        Sum.elim_inl, Sum.elim_inr, pow_zero, add_zero]
      rcases hl (y c) with h | h <;> rcases hl (y' c) with h' | h' <;> simp [h, h']
  rw [cobordismCoeff, stateValue]
  simp only [discs, Multiset.map_map, Finset.prod_map_val, Function.comp_apply, hv]
  rw [Finset.prod_boole]
  simp [funext_iff]

/-- The combination of disc cobordisms with given coefficients. -/
noncomputable def discCombination (k : Type*) [CommRing k] (S T : Smoothing 0) :
    ((S.Circle → KhovanovLabel) × (T.Circle → KhovanovLabel) → k) →ₗ[k]
      LocalHom (dottedRelations k) S T :=
  Fintype.linearCombination k fun l => localClass _ (discs (elementaryDots l.1 l.2))

lemma discCombination_surjective : Function.Surjective (discCombination k S T) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← discSpan_eq_top (k := k) (S := S) (T := T),
    discSpan, Submodule.span_le]
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨x, y, rfl⟩ := exists_eq_discs hh
  exact ⟨Pi.single (x, y) 1, by
    rw [discCombination, Fintype.linearCombination_apply_single, one_smul]⟩

lemma dottedHomMap_discCombination
    (a : (S.Circle → KhovanovLabel) × (T.Circle → KhovanovLabel) → k)
    (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    dottedHomMap k S T (discCombination k S T a) (Pi.single x 1) y = a (x, y) := by
  rw [discCombination, Fintype.linearCombination_apply, map_sum]
  simp only [map_smul, dottedHomMap_localClass, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cobordismMap, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply, cobordismCoeff_discs]
  rw [Finset.sum_eq_single (x, y)]
  · simp
  · intro l _ hl
    rw [if_neg (fun h => hl (Prod.ext h.1 h.2)), mul_zero]
  · simp

theorem dottedHomMap_injective : Function.Injective (dottedHomMap k S T) := by
  intro u v h
  obtain ⟨a, rfl⟩ := discCombination_surjective u
  obtain ⟨b, rfl⟩ := discCombination_surjective v
  congr 1
  funext ⟨x, y⟩
  rw [← dottedHomMap_discCombination a x y, h, dottedHomMap_discCombination b x y]

end Canon.BarNatan
