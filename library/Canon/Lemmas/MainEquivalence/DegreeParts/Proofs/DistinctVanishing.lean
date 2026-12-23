import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SpreadWeights
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedAt

/-!
# Functions near tuples of distinct points vanish when they do near one of the points

Let `f : W' ⟶ V × T` be a map to a product.  Over the tuples of distinct points the functions on
`W'_{X^κ}` with a weight of `T` at each point are those on a product of `W'` with another prestack.
So there are none if `W'` has no functions with the weight at one of the points.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `MainEquivalence.splitEntries j X hQ`: the values at an entry `j`, and all others.
* `MainEquivalence.subsingleton_distinctSpread`: the functions with a weight.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor AlgebraicGeometry
open Limits (Fan IsLimit productIsProduct)

noncomputable section

/-- A map followed by a map into a product. -/
theorem DerivedGeometry.Prestack.prod.comp_lift {k : Type*} [CommRing k] {A B C D : Prestack k}
    (h : A ⟶ B) (a : B ⟶ C) (b : B ⟶ D) : h ≫ prod.lift a b = prod.lift (h ≫ a) (h ≫ b) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd]

namespace MainEquivalence

section

variable {k : Type u} [Field k] {κ : Type u} (j : κ) {Q Y : Prestack k}

/-- A power with the factor at an entry split off. -/
theorem exists_isLimit_split [DecidableEq κ] {ρ : {i // i ≠ j} → (Q ⟶ Y)}
    (hQ : IsLimit (Fan.mk Q ρ)) :
    ∃ p : κ → (prod Y Q ⟶ Y), Nonempty (IsLimit (Fan.mk (prod Y Q) p)) ∧
      p j = prod.fst Y Q ∧ ∀ i : {i // i ≠ j}, p i = prod.snd Y Q ≫ ρ i := by
  let p (i : κ) : prod Y Q ⟶ Y :=
    if h : i = j then prod.fst Y Q else prod.snd Y Q ≫ ρ ⟨i, h⟩
  have hj : p j = prod.fst Y Q := dif_pos rfl
  have hp (i : {i // i ≠ j}) : p i = prod.snd Y Q ≫ ρ i := dif_neg i.2
  refine ⟨p, ⟨Fan.IsLimit.mk _ (fun s ↦ prod.lift (s.proj j)
    (Fan.IsLimit.lift hQ fun i ↦ s.proj i)) (fun s i ↦ ?_)
      fun s m hm ↦ prod.hom_ext ?_ ?_⟩, hj, hp⟩
  · by_cases h : i = j
    · subst h
      exact (congrArg (_ ≫ ·) hj).trans (prod.lift_fst _ _)
    · refine (congrArg (_ ≫ ·) (hp ⟨i, h⟩)).trans ((Category.assoc _ _ _).symm.trans ?_)
      exact (congrArg (· ≫ _) (prod.lift_snd _ _)).trans (Fan.IsLimit.fac hQ _ _)
  · exact (congrArg (m ≫ ·) hj).symm.trans ((hm j).trans (prod.lift_fst _ _).symm)
  · refine (Fan.IsLimit.hom_ext hQ _ _ fun i ↦ ?_).trans (prod.lift_snd _ _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (hp i)).symm.trans ((hm i).trans ?_))
    exact (Fan.IsLimit.fac hQ (fun i ↦ s.proj i.1) i).symm

variable (X : Over (Spec (CommRingCat.of k)))

/-- The values near a tuple of distinct points: those at the other entries, and that at `j`. -/
def splitEntries {ρ : {i // i ≠ j} → (Q ⟶ Y)} (hQ : IsLimit (Fan.mk Q ρ)) :
    distinctSpread X Y κ ⟶ prod (prod Q (distinctTuples X κ)) Y :=
  prod.lift (prod.lift
    (Fan.IsLimit.lift hQ fun i ↦ distinctSpreadInclusion X Y κ ≫ entryValue X Y i)
    (distinctSpreadProj X Y κ)) (distinctSpreadInclusion X Y κ ≫ entryValue X Y j)

/-- **Splitting the values at an entry off** is an equivalence. -/
theorem isPointwiseEquivalence_splitEntries [CharZero k] [Finite κ] [IsSeparated X.hom]
    {ρ : {i // i ≠ j} → (Q ⟶ Y)} (hQ : IsLimit (Fan.mk Q ρ)) (hY : IsDerivedStack Y.obj) :
    IsPointwiseEquivalence (splitEntries j X hQ) := by
  classical
  obtain ⟨p, ⟨hp⟩, hpj, hpi⟩ := exists_isLimit_split j hQ
  let q := hp.lift (Fan.mk _ fun i ↦ distinctSpreadInclusion X Y κ ≫ entryValue X Y i)
  have hq (i) : q ≫ p i = distinctSpreadInclusion X Y κ ≫ entryValue X Y i := hp.fac _ ⟨i⟩
  refine Eq.mp (congrArg IsPointwiseEquivalence ?_)
    ((isPointwiseEquivalence_distinctSpread (X := X) hY hp).lift_assoc.comp
      (isPointwiseEquivalence_of_isIso (prodSwap Y (prod Q (distinctTuples X κ))).hom))
  have h₁ : q ≫ prod.fst Y Q = distinctSpreadInclusion X Y κ ≫ entryValue X Y j := hpj ▸ hq j
  have h₂ : q ≫ prod.snd Y Q =
      Fan.IsLimit.lift hQ fun i ↦ distinctSpreadInclusion X Y κ ≫ entryValue X Y i :=
    Fan.IsLimit.hom_ext hQ _ _ fun i ↦ (Category.assoc _ _ _).trans
      ((congrArg (q ≫ ·) (hpi i)).symm.trans ((hq i).trans (Fan.IsLimit.fac hQ (fun i ↦
        distinctSpreadInclusion X Y κ ≫ entryValue X Y i.1) i).symm))
  refine prod.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prod.lift_fst _ _)).trans ?_)
    refine (prod.lift_snd _ _).trans (Eq.trans ?_ (prod.lift_fst _ _).symm)
    exact congrArg (prod.lift · _) h₂
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prod.lift_snd _ _)).trans ?_)
    exact (prod.lift_fst _ _).trans (h₁.trans (prod.lift_snd _ _).symm)

end

variable {k : Type u} [Field k] [CharZero k]

/-- Twisted inverse images followed by an inverse image. -/
theorem nonempty_twisted_comp_sheafPullback_iso {P Y D : Prestack k} (p : Y ⟶ D)
    (c : SheafClasses Y) (t : P ⟶ Y) : Nonempty ((sheafPullback p ⋙ tensorClass c) ⋙
      sheafPullback t ≅ sheafPullback (t ≫ p) ⋙ tensorClass (pullbackClass t c)) := by
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso t c
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (sheafPullback p) κ ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (sheafPullback_comp t p).symm) _⟩

/-- Twisted inverse images compose. -/
theorem nonempty_twisted_comp_twisted_iso {P Y D : Prestack k} (p : Y ⟶ D)
    (c : SheafClasses Y) (t : P ⟶ Y) (d : SheafClasses P) :
    Nonempty ((sheafPullback p ⋙ tensorClass c) ⋙ (sheafPullback t ⋙ tensorClass d) ≅
      sheafPullback (t ≫ p) ⋙ tensorClass (pullbackClass t c * d)) := by
  obtain ⟨κ⟩ := nonempty_twisted_comp_sheafPullback_iso p c t
  obtain ⟨μ⟩ := nonempty_tensorClass_mul_iso (pullbackClass t c) d
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight κ _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ μ⟩

/-- No arrows from twisted inverse images to the structure sheaf, along equivalences. -/
theorem subsingleton_of_twisted {A' A B B₀ Y' Y₁ B₁ : Prestack k} {f : A' ⟶ A} {p : A ⟶ B}
    {c : SheafClasses A} {E : A' ⟶ Y'} {E' : B ⟶ B₀} (hE : IsPointwiseEquivalence E)
    (hE' : IsPointwiseEquivalence E') {f₁ : Y' ⟶ Y₁} {p₁ : Y₁ ⟶ B₁} {c₁ : SheafClasses Y₁}
    {b : B₁ ⟶ B₀} {m : SheafClasses B₁} (hmap : (f ≫ p) ≫ E' = (E ≫ f₁) ≫ p₁ ≫ b)
    (hcl : pullbackClass f c = pullbackClass (E ≫ f₁) (pullbackClass p₁ m * c₁))
    (h : ∀ N, Subsingleton ((sheafPullback f₁).obj ((sheafPullback p₁ ⋙ tensorClass c₁).obj N) ⟶
      unitSheaf Y')) (N : qcohHo.obj (op B)) :
    Subsingleton ((sheafPullback f).obj ((sheafPullback p ⋙ tensorClass c).obj N) ⟶
      unitSheaf A') := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (sheafPullback E).IsEquivalence := hE.isEquivalence_qcohHo_map
  have : (sheafPullback E').IsEquivalence := hE'.isEquivalence_qcohHo_map
  obtain ⟨α⟩ := nonempty_twisted_comp_sheafPullback_iso p c f
  obtain ⟨β⟩ := nonempty_twisted_comp_twisted_iso b m p₁ c₁
  obtain ⟨γ⟩ := nonempty_twisted_comp_sheafPullback_iso (p₁ ≫ b) (pullbackClass p₁ m * c₁) (E ≫ f₁)
  rw [← hcl, ← hmap, sheafPullback_comp] at γ
  let N₀ := (sheafPullback E').objPreimage N
  have ζ := α.app N ≪≫ (sheafPullback (f ≫ p) ⋙ tensorClass _).mapIso
    ((sheafPullback E').objObjPreimageIso N).symm ≪≫ γ.symm.app N₀ ≪≫
      (sheafPullback (E ≫ f₁)).mapIso (β.symm.app N₀) ≪≫
        eqToIso (Functor.congr_obj (sheafPullback_comp E f₁) _)
  exact @Equiv.subsingleton _ _ ((ζ.homCongr (eqToIso (sheafPullback_unitSheaf E).symm)).trans
    (Functor.FullyFaithful.ofFullyFaithful (sheafPullback E)).homEquiv.symm) (h _)

variable (X : Over (Spec (CommRingCat.of k))) {κ : Type u}

omit [CharZero k] in
/-- The value at an entry of distinct points, followed by a map of targets. -/
theorem distinctSpreadMap_entryValue {W W' : Prestack k} (f : W ⟶ W') (i : κ) :
    distinctSpreadMap X f κ ≫ distinctSpreadInclusion X W' κ ≫ entryValue X W' i =
      (distinctSpreadInclusion X W κ ≫ entryValue X W i) ≫ f := by
  rw [← Category.assoc, distinctSpreadMap_inclusion, Category.assoc, spreadMap_entryValue,
    Category.assoc]

omit [CharZero k] in
/-- Splitting the values off is natural. -/
theorem comp_splitEntries {j : κ} {W W' Q Q' : Prestack k} {ρ : {i // i ≠ j} → (Q ⟶ W)}
    {ρ' : {i // i ≠ j} → (Q' ⟶ W')} (hQ : IsLimit (Fan.mk Q ρ)) (hQ' : IsLimit (Fan.mk Q' ρ'))
    {f : W ⟶ W'} {w : distinctSpread X W κ ⟶ distinctSpread X W' κ}
    (hw : w ≫ distinctSpreadProj X W' κ = distinctSpreadProj X W κ)
    (hf : ∀ i, w ≫ distinctSpreadInclusion X W' κ ≫ entryValue X W' i =
      (distinctSpreadInclusion X W κ ≫ entryValue X W i) ≫ f) :
    w ≫ splitEntries j X hQ' = splitEntries j X hQ ≫
      prod.map (prod.map (Fan.IsLimit.lift hQ' fun i ↦ ρ i ≫ f) (𝟙 _)) f := by
  have h : w ≫ (Fan.IsLimit.lift hQ' fun i ↦
      distinctSpreadInclusion X W' κ ≫ entryValue X W' i) = (Fan.IsLimit.lift hQ fun i ↦
      distinctSpreadInclusion X W κ ≫ entryValue X W i) ≫ Fan.IsLimit.lift hQ' fun i ↦ ρ i ≫ f := by
    refine Fan.IsLimit.hom_ext hQ' _ _ fun i ↦ ?_
    refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (Fan.IsLimit.fac hQ' (fun i ↦
      distinctSpreadInclusion X W' κ ≫ entryValue X W' i.1) i)).trans ((hf i).trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Fan.IsLimit.fac hQ' (fun i ↦ ρ i ≫ f) i)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ f) (Fan.IsLimit.fac hQ (fun i ↦
      distinctSpreadInclusion X W κ ≫ entryValue X W i.1) i).symm
  rw [splitEntries, splitEntries, prod.comp_lift, prod.comp_lift, prod.lift_map, prod.lift_map, hf,
    hw, h, Category.comp_id]

/-- **Near distinct points there are no functions with a weight** that has none near one of the
points. -/
theorem subsingleton_distinctSpread [IsSeparated X.hom] [Fintype κ] {W' V T : Prestack k}
    {f : W' ⟶ prod V T} (hW' : IsDerivedStack W'.obj) (hV : IsDerivedStack V.obj)
    (l : κ → (SheafClasses T)ˣ) {j : κ}
    (h : ∀ (Z : Prestack k) (N : qcohHo.obj (op (prod Z V))),
      Subsingleton ((sheafPullback (prod.map (𝟙 Z) f)).obj
        ((sheafPullback (prod.map (𝟙 Z) (prod.fst V T)) ⋙
          tensorClass (pullbackClass (prod.snd Z (prod V T) ≫ prod.snd V T) (l j))).obj N) ⟶
            unitSheaf (prod Z W')))
    (N : qcohHo.obj (op (distinctSpread X V κ))) :
    Subsingleton ((sheafPullback (distinctSpreadMap X f κ)).obj
      ((sheafPullback (distinctSpreadMap X (prod.fst V T) κ) ⋙
        tensorClass (pullbackClass (distinctSpreadInclusion X (prod V T) κ)
          (spreadClass X fun i ↦ pullbackClass (prod.snd V T) (l i)))).obj N) ⟶
            unitSheaf (distinctSpread X W' κ)) := by
  classical
  have := hasFiniteProducts_prestack k
  have hQ := productIsProduct fun _ : {i // i ≠ j} => W'
  have hR := productIsProduct fun _ : {i // i ≠ j} => V
  refine subsingleton_of_twisted (isPointwiseEquivalence_splitEntries j X hQ hW')
    (isPointwiseEquivalence_splitEntries j X hR hV)
    (b := prod.map (prod.map (Fan.IsLimit.lift hR fun i ↦ Limits.Pi.π (fun _ ↦ W') i ≫ f ≫
      prod.fst V T) (𝟙 (distinctTuples X κ))) (𝟙 V))
    (m := pullbackClass (prod.fst _ V) (∏ i : {i // i ≠ j}, pullbackClass
      (prod.fst _ (distinctTuples X κ) ≫ Limits.Pi.π (fun _ ↦ W') i ≫ f ≫ prod.snd V T) (l i)))
    ?_ ?_ (h _) N
  · refine (comp_splitEntries X hQ hR (f := f ≫ prod.fst V T) (by
      rw [Category.assoc, distinctSpreadMap_proj, distinctSpreadMap_proj]) fun i ↦ by
        rw [Category.assoc, distinctSpreadMap_entryValue, ← Category.assoc,
          distinctSpreadMap_entryValue, Category.assoc]).trans ?_
    refine Eq.trans (congrArg (splitEntries j X hQ ≫ ·) ?_) (Category.assoc _ _ _).symm
    rw [prod.map_map, prod.map_map, Category.id_comp, Category.id_comp, Category.comp_id]
  · have h₁ (i : κ) := distinctSpreadMap_entryValue X f i
    have h₂ : splitEntries j X hQ ≫ prod.snd _ _ = distinctSpreadInclusion X W' κ ≫
      entryValue X W' j := prod.lift_snd _ _
    have h₃ (i : {i // i ≠ j}) : splitEntries j X hQ ≫ prod.fst _ _ ≫ prod.fst _ _ ≫
        Limits.Pi.π (fun _ ↦ W') i = distinctSpreadInclusion X W' κ ≫ entryValue X W' i := by
      rw [splitEntries, ← Category.assoc, prod.lift_fst, ← Category.assoc, prod.lift_fst]
      exact Fan.IsLimit.fac hQ (fun i ↦ distinctSpreadInclusion X W' κ ≫ entryValue X W' i.1) i
    simp only [spreadClass, map_prod, map_mul, pullbackClass_pullbackClass]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, mul_comm]
    simp only [Category.assoc] at h₁ h₃
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ congrArg (pullbackClass · _) ?_)
      (congrArg (pullbackClass · _) ?_)
    · simp only [Category.assoc, reassoc_of% @prod.map_fst, Category.id_comp, reassoc_of% h₁,
        reassoc_of% h₃]
    · simp only [Category.assoc, reassoc_of% @prod.map_snd, reassoc_of% h₁, reassoc_of% h₂]

end MainEquivalence
