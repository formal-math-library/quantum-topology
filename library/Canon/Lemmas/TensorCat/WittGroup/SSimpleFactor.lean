/-
An s-simple factor of a self-reverse completely anisotropic category over super vector spaces.
-/
import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.SymmetricAnisotropic
import Canon.Lemmas.TensorCat.UnitarySubcategory
import Canon.Lemmas.TensorCat.UniversalGrading.PointedSimple
import Canon.Lemmas.TensorCat.WittGroup.CenterCancellation
import Canon.Lemmas.TensorCat.WittGroup.CentralizingSubcategories
import Canon.Lemmas.TensorCat.WittGroup.FermionCentralizerClass
import Canon.Lemmas.TensorCat.WittGroup.SubcategoryClass
import Canon.TensorCat.CompletelyAnisotropic
import Canon.TensorCat.SSimple

/-!
# An s-simple factor of order two of a category equivalent to its reverse

Let `χ` be a character of the super Witt group with values in `ℤˣ`, trivial on pointed
categories, and `D` a completely anisotropic category over `sVec` that is braided equivalent to
its reverse, with `χ [D] = -1`.

* `TensorCat.SuperSubcategory.isSuperSubcategory_of_anisotropic`: every fusion subcategory of
  `D` over `sVec` has Müger centre `sVec`.
* `TensorCat.SuperSubcategory.exists_sSimple_factor`: some s-simple subcategory `E` of `D` has
  `[E]² = 1` and `χ [E] = -1`.

After removal of the maximal pointed part, the s-simple subcategories of `D` centralize each
other (Davydov, Nikshych and Ostrik, *On the structure of the Witt group*, §4.3), so an orbit of
one of them under the anti-equivalence splits off; in a smallest stable subcategory with
`χ = -1` such an orbit has odd length and `χ = -1` on its members.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj

universe v u

noncomputable section

namespace TensorCat

namespace SuperSubcategory

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  {e : (SuperVec k).1 ⥤ D} [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]

omit [CharZero k] [BraidedCategory D] in
include k in
/-- Fusion subcategories with the same simple objects are equal. -/
theorem eq_of_forall_out (P Q : ObjectProperty D) [IsThickMonoidal P] [IsThickMonoidal Q]
    (h : ∀ a : SimpleClass D, P a.out ↔ Q a.out) : P = Q :=
  le_antisymm
    (fun _ hX => IsThickMonoidal.prop_of_forall_out k Q fun a ha => (h a).1
      (prop_out_of_finrank_ne_zero k P (IsLocallyFinite.exists_eq_smul_id_of_simple k) hX a ha))
    (fun _ hX => IsThickMonoidal.prop_of_forall_out k P fun a ha => (h a).2
      (prop_out_of_finrank_ne_zero k Q (IsLocallyFinite.exists_eq_smul_id_of_simple k) hX a ha))

omit [IsAlgClosed k] [CharZero k] [IsFusion k D] in
/-- A completely anisotropic category has completely anisotropic full subcategories. -/
theorem isCompletelyAnisotropic_fullSubcategory (hA : IsCompletelyAnisotropic k D)
    (M : ObjectProperty D) [IsThickMonoidal M] :
    IsCompletelyAnisotropic k M.FullSubcategory := by
  intro A _ hcond
  have : M.ι.Additive := ⟨fun {_ _ _ _} => rfl⟩
  have : M.ι.Linear k := ⟨fun {_ _} _ _ => rfl⟩
  obtain ⟨i, hi⟩ := hA (M.ι.obj A) (isCondensable_map A k M.ι hcond)
  refine ⟨M.isoMk i, ⟨ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ ?_⟩⟩
  · have h := hi.one_hom
    rw [Functor.obj.η_def] at h
    simpa using h
  · have h := hi.mul_hom
    rw [Functor.obj.μ_def] at h
    simpa using h

omit [e.Linear k] [e.Faithful] in
/-- In a completely anisotropic category over `sVec` a fusion subcategory that contains `sVec`
meets its centralizer only there. -/
theorem isSuperSubcategory_of_anisotropic (he : e.essImage = mugerCenter D)
    (hA : IsCompletelyAnisotropic k D) (M : ObjectProperty D) [IsThickMonoidal M]
    (hM : mugerCenter D ≤ M) : IsSuperSubcategory e M := by
  refine ⟨inferInstance, he.le.trans hM, ?_⟩
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  rw [he]
  intro Z hZ
  let S : ObjectProperty D := M ⊓ centralizer M
  have : IsThickMonoidal S := IsThickMonoidal.inf M (centralizer M)
  have := IsThickMonoidal.isFusion_fullSubcategory k S
  refine IsThickMonoidal.prop_of_forall_out k (mugerCenter D) fun c hc => ?_
  have hcS : S c.out := prop_out_of_finrank_ne_zero k S
    (IsLocallyFinite.exists_eq_smul_id_of_simple k) hZ c hc
  let f := e.obj (SuperVec.fermionLine k)
  have hf : mugerCenter D f := he ▸ e.obj_mem_essImage _
  have hfS : S f := ⟨hM _ hf, fun Y _ => (mugerCenter_iff D).1 hf Y⟩
  obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e
  have : Simple (⟨c.out, hcS⟩ : S.FullSubcategory) :=
    (SemisimpleAbelian.simple_fullSubcategory_iff k S _).2 inferInstance
  have : Simple (⟨f, hfS⟩ : S.FullSubcategory) :=
    (SemisimpleAbelian.simple_fullSubcategory_iff k S _).2 (simple_of_tensor_self_iso_unit k t)
  by_cases h1 : Nonempty ((⟨c.out, hcS⟩ : S.FullSubcategory) ≅ 𝟙_ _)
  · exact IsThickMonoidal.prop_of_iso _ (S.ι.mapIso h1.some).symm (mugerCenter_unit (C := D))
  · obtain ⟨i⟩ := nonempty_iso_of_symmetric_of_anisotropic k
      (fun X Y => Centralize.of_map S.ι (X.property.2 Y.obj Y.property.1))
      (fun E _ hE => (isCompletelyAnisotropic_fullSubcategory hA S E hE).elim fun i _ => ⟨i⟩)
      (⟨c.out, hcS⟩ : S.FullSubcategory) ⟨f, hfS⟩ h1 fun ⟨i⟩ => by
        have : Simple (S.ι.obj (𝟙_ S.FullSubcategory)) := IsFusion.simple_unit k D
        exact id_nonzero (S.ι.obj (𝟙_ S.FullSubcategory)) (by
          rw [← (S.ι.mapIso i).inv_hom_id]
          have h0 : (S.ι.mapIso i).hom = 0 := SuperVec.hom_map_fermionLine_unit_eq_zero k e _
          rw [h0, comp_zero])
    exact IsThickMonoidal.prop_of_iso _ (S.ι.mapIso i).symm hf

section Reverse

variable (G : D ⥤ RevBraided D) [G.Braided] [G.Additive] [G.Linear k] [G.IsEquivalence]

/-- The preimage of a class of objects under a functor to the reversed category. -/
def swap (M : ObjectProperty D) : ObjectProperty D :=
  fun X => M (G.obj X)

/-- The preimage of a fusion subcategory is one. -/
instance isThickMonoidal_swap (M : ObjectProperty D) [hM : IsThickMonoidal M] :
    IsThickMonoidal (swap G M) :=
  let M' : ObjectProperty (RevBraided D) := M
  have : IsThickMonoidal M' :=
    { prop_unit := M.prop_unit
      prop_tensor := fun _ _ h h' => M.prop_tensor h h'
      of_retract := fun r h => M.prop_of_retract r h
      prop_biprod := fun b hb h h' => hM.prop_biprod b hb h h' }
  IsThickMonoidal.inverseImage G M'

omit [G.Additive] in
/-- An object maps into the centralizer of a class exactly when it centralizes the preimage. -/
theorem centralizer_swap_iff (M : ObjectProperty D) [IsThickMonoidal M] (X : D) :
    centralizer M (G.obj X) ↔ centralizer (swap G M) X := by
  refine ⟨fun h Y hY => Centralize.of_map G ((RevBraided.centralize_iff (M := D) _ _).2 (h _ hY)),
    fun h Y hY => ?_⟩
  have hY' : swap G M (G.objPreimage Y) :=
    IsThickMonoidal.prop_of_iso M (G.objObjPreimageIso Y).symm hY
  have h1 := Centralize.map G (h _ hY')
  let A : D := G.obj (G.objPreimage Y)
  let B : D := G.obj X
  have h2 : Centralize (C := D) A B := ((RevBraided.centralize_iff (M := D) _ _).1 h1).symm
  let i : A ≅ Y := G.objObjPreimageIso Y
  exact (h2.of_iso_left i).symm

omit [BraidedCategory D] [G.Braided] [G.Additive] in
/-- The preimage determines a class closed under isomorphisms. -/
theorem le_of_swap_le {M N : ObjectProperty D}
    [IsThickMonoidal M] [IsThickMonoidal N] (h : swap G M ≤ swap G N) : M ≤ N := fun X hX =>
  IsThickMonoidal.prop_of_iso N (G.objObjPreimageIso X)
    (h _ (IsThickMonoidal.prop_of_iso M (G.objObjPreimageIso X).symm hX))

include k in
omit [IsAlgClosed k] [CharZero k] [G.Additive] [G.Linear k] in
/-- The Müger centre is its own preimage. -/
theorem swap_mugerCenter : swap G (mugerCenter D) = mugerCenter D := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  ext X
  change centralizer (⊤ : ObjectProperty D) (G.obj X) ↔ centralizer ⊤ X
  rw [centralizer_swap_iff G ⊤ X]
  rfl

include k in
omit [IsAlgClosed k] [CharZero k] [IsFusion k D] in
/-- An invertible object is exactly one with invertible image. -/
theorem isInvertible_map_iff (X : D) : IsInvertible (G.obj X) ↔ IsInvertible X := by
  refine ⟨fun h => ?_, fun h => h.map G⟩
  obtain ⟨H, _, _, _, _, hH⟩ := exists_braided_inverse k G
  exact (h.map H).of_iso (G.preimageIso (hH (G.obj X)).some)

/-- The class of the preimage of a subcategory is the inverse class. -/
theorem subClass_swap (he : e.essImage = mugerCenter D) {M : ObjectProperty D}
    (hM : IsSuperSubcategory e M) (hM' : IsSuperSubcategory e (swap G M)) :
    subClass he (swap G M) = (subClass he M)⁻¹ := by
  have := hM.isThickMonoidal
  rw [subClass_eq he hM, subClass_eq he hM', ← TensorCat.of_reverse_eq_inv]
  refine SuperBraidedFusionCat.of_eq_of_isBraidedEquivalent ?_
  let G₀ : D ⥤ D := G
  let _ : G₀.Monoidal := (inferInstance : G.Monoidal)
  have : G₀.Additive := (inferInstance : G.Additive)
  have : G₀.Linear k := (inferInstance : G.Linear k)
  have hG : ∀ X : (swap G M).FullSubcategory, M (((swap G M).ι ⋙ G₀).obj X) := fun X => X.property
  have : (swap G M).ι.Additive := ⟨fun {_ _ _ _} => rfl⟩
  have : (swap G M).ι.Linear k := ⟨fun {_ _} _ _ => rfl⟩
  let _ : (M.lift ((swap G M).ι ⋙ G₀) hG).Monoidal := SubcategoryLift.monoidal M _ hG
  let Φ : (swap G M).FullSubcategory ⥤ RevBraided M.FullSubcategory :=
    M.lift ((swap G M).ι ⋙ G₀) hG
  let _ : Φ.Monoidal := (inferInstance : (M.lift ((swap G M).ι ⋙ G₀) hG).Monoidal)
  let _ : Φ.Braided :=
    { braided := fun X Y => ObjectProperty.hom_ext _
        (Functor.LaxBraided.braided (F := (swap G M).ι ⋙ G) X Y) }
  have : Φ.Additive := SubcategoryLift.additive M _ hG
  have : Φ.Linear k := SubcategoryLift.linear M _ hG
  have : Φ.Full := ⟨fun f => ⟨ObjectProperty.homMk (G.preimage f.hom),
    ObjectProperty.hom_ext _ (G.map_preimage f.hom)⟩⟩
  have : Φ.Faithful := ⟨fun h => ObjectProperty.hom_ext _
    (G.map_injective (congrArg M.ι.map h))⟩
  have : Φ.EssSurj := ⟨fun Y => ⟨⟨G.objPreimage Y.obj,
    IsThickMonoidal.prop_of_iso M (G.objObjPreimageIso Y.obj).symm Y.property⟩,
    ⟨M.isoMk (G.objObjPreimageIso Y.obj)⟩⟩⟩
  have : Φ.IsEquivalence := { }
  have h : IsBraidedEquivalent k (swap G M).FullSubcategory (RevBraided M.FullSubcategory) := by
    have := hM'.isThickMonoidal
    have := IsThickMonoidal.isFusion_fullSubcategory k (swap G M)
    have := IsThickMonoidal.isFusion_fullSubcategory k M
    exact ⟨Φ, inferInstance, IsTensorFunctor.of_isEquivalence Φ, inferInstance⟩
  exact h

/-- **The orbit argument.**  A stable subcategory with `χ = -1` whose invertible simple objects
are transparent contains an s-simple subcategory of order two with `χ = -1`. -/
theorem exists_atom_of_swap_eq (he : e.essImage = mugerCenter D)
    (hA : IsCompletelyAnisotropic k D) (χ : SuperWittGroup.{v, v} k →* ℤˣ)
    (M : ObjectProperty D) (hMt : IsThickMonoidal M) (hMc : mugerCenter D ≤ M)
    (hMG : swap G M = M) (hχ : χ (subClass he M) = -1)
    (hinv : ∀ a : D, Simple a → M a → IsInvertible a → mugerCenter D a) :
    ∃ K : ObjectProperty D, IsThickMonoidal K ∧ mugerCenter D ≤ K ∧ K ≤ M ∧
      K ≠ mugerCenter D ∧
      (∀ L : ObjectProperty D, IsThickMonoidal L → mugerCenter D ≤ L → L ≤ K →
        L = mugerCenter D ∨ L = K) ∧
      subClass he K ^ 2 = 1 ∧ χ (subClass he K) = -1 := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := SimpleClass.finite_of_isFiniteAbelian k D
  let card : ObjectProperty D → ℕ := fun P => {a : SimpleClass D | P a.out}.ncard
  induction hn : card M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
  subst hn
  have hsub : ∀ P : ObjectProperty D, IsThickMonoidal P → mugerCenter D ≤ P →
      IsSuperSubcategory e P := fun P hP h => isSuperSubcategory_of_anisotropic he hA P h
  have hcard : ∀ {P Q : ObjectProperty D}, IsThickMonoidal P → IsThickMonoidal Q → P ≤ Q →
      card Q ≤ card P → P = Q := by
    intro P Q hP hQ hPQ hle
    have h := Set.eq_of_subset_of_ncard_le (s := {a : SimpleClass D | P a.out})
      (t := {a : SimpleClass D | Q a.out}) (fun a ha => hPQ _ ha) hle (Set.toFinite _)
    exact eq_of_forall_out (k := k) P Q fun a => Set.ext_iff.1 h a
  -- a minimal subcategory above the Müger centre
  have hMne : M ≠ mugerCenter D := fun h => by
    rw [h, subClass_mugerCenter, map_one] at hχ
    exact absurd hχ (by decide)
  have hex : ∃ m, ∃ P : ObjectProperty D, IsThickMonoidal P ∧ mugerCenter D ≤ P ∧ P ≤ M ∧
      P ≠ mugerCenter D ∧ card P = m := ⟨_, M, hMt, hMc, le_rfl, hMne, rfl⟩
  obtain ⟨K, hKt, hKc, hKM, hKne, hKm⟩ := Nat.find_spec hex
  have hKmin : ∀ L : ObjectProperty D, IsThickMonoidal L → mugerCenter D ≤ L → L ≤ K →
      L = mugerCenter D ∨ L = K := fun L hL hLc hLK => or_iff_not_imp_left.2 fun hLne =>
    hcard hL hKt hLK (hKm ▸ Nat.find_min' hex ⟨L, hL, hLc, hLK.trans hKM, hLne, rfl⟩)
  -- the orbit of `K`
  let Ks : ℕ → ObjectProperty D := fun i => (swap G)^[i] K
  have hKs : ∀ i, Ks (i + 1) = swap G (Ks i) := fun i => Function.iterate_succ_apply' _ _ _
  have hKst : ∀ i, IsThickMonoidal (Ks i) := by
    intro i
    induction i with
    | zero => exact hKt
    | succ i hi => rw [hKs]; exact isThickMonoidal_swap G (Ks i)
  have hKsc : ∀ i, mugerCenter D ≤ Ks i := by
    intro i
    induction i with
    | zero => exact hKc
    | succ i hi =>
      rw [hKs, ← swap_mugerCenter (k := k) G]
      exact fun X hX => hi _ hX
  have hKsM : ∀ i, Ks i ≤ M := by
    intro i
    induction i with
    | zero => exact hKM
    | succ i hi =>
      rw [hKs, ← hMG]
      exact fun X hX => hi _ hX
  have hinj : ∀ {P Q : ObjectProperty D}, IsThickMonoidal P → IsThickMonoidal Q →
      swap G P = swap G Q → P = Q :=
    fun _ _ h => le_antisymm (le_of_swap_le G h.le) (le_of_swap_le G h.ge)
  have hcancel : ∀ m i j, Ks (i + m) = Ks (j + m) → Ks i = Ks j := by
    intro m
    induction m with
    | zero => exact fun i j h => h
    | succ m hm =>
      intro i j h
      rw [← add_assoc, ← add_assoc, hKs, hKs] at h
      exact hm i j (hinj (hKst _) (hKst _) h)
  have hper : ∃ r, 0 < r ∧ Ks r = K := by
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
      fun i => {a : SimpleClass D | Ks i a.out}
    have h' : Ks i = Ks j := by
      have := hKst i
      have := hKst j
      exact eq_of_forall_out (k := k) _ _ fun a => Set.ext_iff.1 h a
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      exact (hcancel i (j - i) 0 (by rw [Nat.sub_add_cancel hlt.le, zero_add, h'])).trans rfl
    · refine ⟨i - j, Nat.sub_pos_of_lt hlt, ?_⟩
      exact (hcancel j (i - j) 0 (by rw [Nat.sub_add_cancel hlt.le, zero_add, h'])).trans rfl
  obtain ⟨r, ⟨hr0, hr⟩, hrmin⟩ : ∃ r, (0 < r ∧ Ks r = K) ∧ ∀ s < r, ¬ (0 < s ∧ Ks s = K) :=
    ⟨Nat.find hper, Nat.find_spec hper, fun s hs => Nat.find_min hper hs⟩
  have hdist : ∀ i j, i < r → j < r → Ks i = Ks j → i = j := by
    intro i j hi hj h
    rcases lt_trichotomy i j with hlt | hlt | hlt
    · exact absurd ⟨Nat.sub_pos_of_lt hlt, (hcancel i (j - i) 0
        (by rw [Nat.sub_add_cancel hlt.le, zero_add, h])).trans rfl⟩ (hrmin (j - i) (by omega))
    · exact hlt
    · exact absurd ⟨Nat.sub_pos_of_lt hlt, (hcancel j (i - j) 0
        (by rw [Nat.sub_add_cancel hlt.le, zero_add, h])).trans rfl⟩ (hrmin (i - j) (by omega))
  -- the members of the orbit are minimal
  have hmin' : ∀ m i, i + m = r → ∀ L : ObjectProperty D, IsThickMonoidal L →
      mugerCenter D ≤ L → L ≤ Ks i → L = mugerCenter D ∨ L = Ks i := by
    intro m
    induction m with
    | zero => intro i hi; rw [show i = r from hi, hr]; exact hKmin
    | succ m hm =>
      intro i hi L hL hLc hLi
      have h1 : mugerCenter D ≤ swap G L := by
        rw [← swap_mugerCenter (k := k) G]
        exact fun X hX => hLc _ hX
      rcases hm (i + 1) (by omega) (swap G L) inferInstance h1
        (by rw [hKs]; exact fun X hX => hLi _ hX) with h | h
      · exact Or.inl (hinj hL inferInstance (h.trans (swap_mugerCenter (k := k) G).symm))
      · exact Or.inr (hinj hL (hKst i) (h.trans (hKs i)))
  have hmin : ∀ i ≤ r, ∀ L : ObjectProperty D, IsThickMonoidal L → mugerCenter D ≤ L →
      L ≤ Ks i → L = mugerCenter D ∨ L = Ks i := fun i hi => hmin' (r - i) i (by omega)
  have hne : ∀ i, Ks i ≠ mugerCenter D := by
    intro i
    induction i with
    | zero => exact hKne
    | succ i hi =>
      intro h
      rw [hKs, ← swap_mugerCenter (k := k) G] at h
      exact hi (hinj (hKst i) inferInstance h)
  have hcentral : ∀ i j, i < r → j < r → i ≠ j → Ks i ≤ centralizer (Ks j) := by
    intro i j hi hj hij
    have := hKst i
    have := hKst j
    have hS := hsub (Ks j) (hKst j) (hKsc j)
    refine le_centralizer_of_inf_le e he (Ks j) (Ks i) (hS.inf_centralizer_le.trans he.le)
      (fun a ha h => hinv a ha (hKsM j a h)) ?_
    rcases hmin j hj.le _ (IsThickMonoidal.inf (Ks j) (Ks i)) (le_inf (hKsc j) (hKsc i))
      inf_le_left with h | h
    · exact h.le
    · rcases hmin i hi.le (Ks j) (hKst j) (hKsc j) (h ▸ inf_le_right) with h' | h'
      · exact absurd h' (hne j)
      · exact absurd (hdist j i hj hi h').symm hij
  -- the classes along the orbit
  have hclass : ∀ i, subClass he (Ks i) =
      if Even i then subClass he K else (subClass he K)⁻¹ := by
    intro i
    induction i with
    | zero => simp [Ks]
    | succ i hi =>
      rw [hKs, subClass_swap G he (hsub _ (hKst i) (hKsc i))
        (hsub _ inferInstance (hKs i ▸ hKsc (i + 1))), hi]
      by_cases hev : Even i <;> simp [hev, Nat.even_add_one]
  have hχK : ∀ i, χ (subClass he (Ks i)) = χ (subClass he K) := by
    intro i
    rw [hclass]
    split_ifs
    · rfl
    · rw [map_inv, Int.units_inv_eq_self]
  -- split off the orbit
  let N : ℕ → ObjectProperty D := fun i X => M X ∧ ∀ j < i, centralizer (Ks j) X
  have hN0 : N 0 = M := by
    ext X
    exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩
  have hN : ∀ i, N (i + 1) = N i ⊓ centralizer (Ks i) := by
    intro i
    ext X
    constructor
    · exact fun h => ⟨⟨h.1, fun j hj => h.2 j (Nat.lt_succ_of_lt hj)⟩, h.2 i (Nat.lt_succ_self i)⟩
    · rintro ⟨⟨h, h'⟩, h''⟩
      refine ⟨h, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      exacts [h' j hj, h'']
  have hNt : ∀ i, IsThickMonoidal (N i) := by
    intro i
    induction i with
    | zero => rw [hN0]; exact hMt
    | succ i hi => rw [hN]; exact IsThickMonoidal.inf _ _
  have hNc : ∀ i, mugerCenter D ≤ N i := fun i X hX =>
    ⟨hMc X hX, fun j _ Y _ => (mugerCenter_iff D).1 hX Y⟩
  have hsplit : ∀ i ≤ r, χ (subClass he M) = χ (subClass he K) ^ i * χ (subClass he (N i)) := by
    intro i hi
    induction i with
    | zero => rw [hN0, pow_zero, one_mul]
    | succ i ih' =>
      have hle : Ks i ≤ N i := fun X hX =>
        ⟨hKsM i X hX, fun j hj => hcentral i j hi (lt_trans hj hi) hj.ne' X hX⟩
      have hS := hsub (N (i + 1)) (hNt _) (hNc _)
      rw [hN] at hS
      rw [ih' (by omega), subClass_eq_mul he (hsub _ (hNt i) (hNc i))
        (hsub _ (hKst i) (hKsc i)) hle hS, map_mul, hχK, ← hN, pow_succ, mul_assoc]
  -- the rest is stable and smaller
  have hNG : swap G (N r) = N r := by
    ext X
    change (M (G.obj X) ∧ ∀ j < r, centralizer (Ks j) (G.obj X)) ↔
      (M X ∧ ∀ j < r, centralizer (Ks j) X)
    refine and_congr (iff_of_eq (congrFun hMG X)) ?_
    have hs : ∀ j, centralizer (Ks j) (G.obj X) ↔ centralizer (Ks (j + 1)) X := fun j => by
      have := hKst j
      rw [hKs]
      exact centralizer_swap_iff G (Ks j) X
    constructor
    · intro h j hj
      rcases j with _ | j
      · have h' := (hs (r - 1)).1 (h (r - 1) (by omega))
        rw [Nat.sub_add_cancel hr0, hr] at h'
        exact h'
      · exact (hs j).1 (h j (by omega))
    · intro h j hj
      rw [hs]
      rcases Nat.lt_or_ge (j + 1) r with hj' | hj'
      · exact h _ hj'
      · rw [show j + 1 = r by omega, hr]
        exact h 0 hr0
  have hlt : card (N r) < card M := by
    by_contra hle
    have h := hcard (hNt r) hMt (fun X hX => hX.1) (not_lt.1 hle)
    have hKK : K ≤ mugerCenter D := fun X hX =>
      he ▸ (hsub K hKt hKc).inf_centralizer_le X ⟨hX, (h ▸ hKM X hX : N r X).2 0 hr0⟩
    exact hKne (le_antisymm hKK hKc)
  rcases Int.units_eq_one_or (χ (subClass he (N r))) with hrest | hrest
  swap
  · obtain ⟨L, h1, h2, h3, h4⟩ := ih _ hlt (N r) (hNt r) (hNc r) hNG hrest
      (fun a ha h => hinv a ha h.1) rfl
    exact ⟨L, h1, h2, fun X hX => (h3 X hX).1, h4⟩
  have hpow := hsplit r le_rfl
  rw [hχ, hrest, mul_one] at hpow
  rcases Int.units_eq_one_or (χ (subClass he K)) with hK1 | hK1
  · rw [hK1, one_pow] at hpow
    exact absurd hpow (by decide)
  have hodd : ¬ Even r := fun hev => by
    rw [hK1, hev.neg_one_pow] at hpow
    exact absurd hpow (by decide)
  have hinvK := hclass r
  rw [hr, if_neg hodd] at hinvK
  exact ⟨K, hKt, hKc, hKM, hKne, hKmin, by rw [sq]; exact mul_eq_one_iff_eq_inv.2 hinvK, hK1⟩

end Reverse

attribute [local instance] SuperBraidedFusionCat.category

/-- **An s-simple factor of order two.**  Let `χ` be a character of the super Witt group with
values in `ℤˣ`, trivial on pointed categories.  If a completely anisotropic category over `sVec`
is braided equivalent to its reverse and `χ` is `-1` on it, then `χ` is `-1` on the class of a
completely anisotropic s-simple category, of order two. -/
theorem exists_sSimple_factor (χ : SuperWittGroup.{v, v} k →* ℤˣ)
    (hχ : ∀ P : SuperBraidedFusionCat.{v, v} k, IsPointed P.Obj → χ (PresentedGroup.of P) = 1)
    {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [IsFusion k D] (e : (SuperVec k).1 ⥤ D) [e.Braided] [e.Additive]
    [e.Linear k] [e.Full] [e.Faithful] (he : e.essImage = mugerCenter D)
    (hA : IsCompletelyAnisotropic k D) (hrev : IsBraidedEquivalent k D (RevBraided D))
    (hD : χ (superWittClass k e he) = -1) :
    ∃ (E : Type (v + 1)) (_ : Category.{v} E) (_ : Preadditive E) (_ : Linear k E)
      (_ : MonoidalCategory E) (_ : BraidedCategory E) (_ : IsFusion k E)
      (f : (SuperVec k).1 ⥤ E) (_ : f.Braided) (_ : f.Additive) (_ : f.Linear k) (_ : f.Full)
      (_ : f.Faithful) (h : f.essImage = mugerCenter E),
      IsSlightlyDegenerate k E ∧ IsCompletelyAnisotropic k E ∧ IsSSimple k f ∧
        superWittClass k f h ^ 2 = 1 ∧ χ (superWittClass k f h) = -1 := by
  obtain ⟨G, _, ⟨_, _, _, _, _⟩, _⟩ := hrev
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsLocallyFinite.hasKernels k D
  let P := maximalPointedSubcategory k D
  have : IsThickMonoidal P := isThickMonoidal_fusionClosure k (fun X : D => IsInvertible X)
  have hPc : mugerCenter D ≤ P := fun X hX =>
    IsThickMonoidal.prop_of_forall_out k P fun a ha => by
      have ha' : mugerCenter D a.out := prop_out_of_finrank_ne_zero k (mugerCenter D)
        (IsLocallyFinite.exists_eq_smul_id_of_simple k) hX a ha
      change maximalPointedSubcategory k D a.out
      rw [maximalPointedSubcategory_iff_isInvertible]
      obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e
      rcases iso_unit_or_iso_map_fermionLine k e he ha' with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
      · exact IsInvertible.unit.of_iso i.symm
      · exact (IsInvertible.of_tensorIso t t).of_iso i.symm
  have hPsub := isSuperSubcategory_of_anisotropic he hA P hPc
  have hswapP : swap G P = P := eq_of_forall_out (k := k) _ _ fun a => by
    let A : D := G.obj a.out
    have : Simple A := simple_map_of_fullyFaithful k G a.out
    exact (maximalPointedSubcategory_iff_isInvertible k A).trans
      ((isInvertible_map_iff (k := k) G a.out).trans
        (maximalPointedSubcategory_iff_isInvertible k a.out).symm)
  have hMc : mugerCenter D ≤ ⊤ ⊓ centralizer P :=
    le_inf le_top fun X hX Y _ => (mugerCenter_iff D).1 hX Y
  have hMt : IsThickMonoidal ((⊤ : ObjectProperty D) ⊓ centralizer P) :=
    IsThickMonoidal.inf _ _
  have hMG : swap G (⊤ ⊓ centralizer P) = ⊤ ⊓ centralizer P := by
    ext X
    change (True ∧ centralizer P (G.obj X)) ↔ (True ∧ centralizer P X)
    rw [centralizer_swap_iff G P X, hswapP]
  have hPχ : χ (subClass he P) = 1 := by
    rw [subClass_eq he hPsub]
    refine hχ _ fun X hX => ?_
    have hX' : Simple (X : P.FullSubcategory).obj :=
      (SemisimpleAbelian.simple_fullSubcategory_iff k P X).1 hX
    obtain ⟨Y, _, _, _⟩ :=
      (maximalPointedSubcategory_iff_isInvertible k X.obj).1 (X : P.FullSubcategory).property
    have hY : P Y := IsThickMonoidal.prop_rightDual k P (X : P.FullSubcategory).property
    exact IsInvertible.of_tensorIso (C := P.FullSubcategory) (Y := ⟨Y, hY⟩)
      (P.isoMk (asIso (η_ X.obj Y)).symm) (P.isoMk (asIso (ε_ X.obj Y)))
  have hMχ : χ (subClass he (⊤ ⊓ centralizer P)) = -1 := by
    rw [← hD, ← subClass_top he, subClass_eq_mul he (isSuperSubcategory_top he) hPsub le_top
      (isSuperSubcategory_of_anisotropic he hA _ hMc), map_mul, hPχ, one_mul]
  have hMinv : ∀ a : D, Simple a → (⊤ ⊓ centralizer P) a → IsInvertible a → mugerCenter D a :=
    fun a _ ha hi => he ▸ hPsub.inf_centralizer_le a
      ⟨(maximalPointedSubcategory_iff_isInvertible k a).2 hi, ha.2⟩
  obtain ⟨K, hKt, hKc, hKM, hKne, hKmin, hK2, hKχ⟩ :=
    exists_atom_of_swap_eq G he hA χ _ hMt hMc hMG hMχ hMinv
  have := hKt
  have hK := isSuperSubcategory_of_anisotropic he hA K hKc
  rw [subClass_eq he hK] at hK2 hKχ
  let E := obj he hK
  have hEe : E.emb.essImage = mugerCenter E.Obj :=
    SuperBraidedFusionCat.essImage_emb_eq_mugerCenter E
  refine ⟨E.Obj, E.category, E.preadditive, E.linear, E.monoidalCategory, E.braidedCategory,
    E.isFusion, E.emb, E.embBraided, E.embAdditive, E.embLinear, E.embFull, E.embFaithful, hEe,
    (isBraidedEquivalent_mugerCenter_of_essImage k E.emb hEe).symm,
    isCompletelyAnisotropic_fullSubcategory hA K, ⟨hEe.le, fun hp => hKne ?_, ?_⟩, hK2, hKχ⟩
  · refine le_antisymm (fun X hX => IsThickMonoidal.prop_of_forall_out k _ fun a ha => ?_) hKc
    have haK : K a.out := prop_out_of_finrank_ne_zero k K
      (IsLocallyFinite.exists_eq_smul_id_of_simple k) hX a ha
    have h1 : Simple (⟨a.out, haK⟩ : K.FullSubcategory) :=
      (SemisimpleAbelian.simple_fullSubcategory_iff k K _).2 inferInstance
    have h2 : IsInvertible (⟨a.out, haK⟩ : K.FullSubcategory) := hp _ h1
    exact hMinv a.out inferInstance (hKM _ haK) (h2.map K.ι)
  · intro Q hQ hQe
    let Q' : ObjectProperty K.FullSubcategory := Q
    have : IsThickMonoidal Q' := IsFusionSubcategory.isThickMonoidal k (C := E.Obj) Q
    have := IsThickMonoidal.of_fullSubcategory K Q'
    have hmem : ∀ X : K.FullSubcategory, mugerCenter D X.obj → E.emb.essImage X := by
      intro X hX
      obtain ⟨V, ⟨i⟩⟩ := (he ▸ hX : e.essImage X.obj)
      exact ⟨V, ⟨K.isoMk i⟩⟩
    rcases hKmin (fun X => ∃ h : K X, Q' ⟨X, h⟩) inferInstance
      (fun X hX => ⟨hKc X hX, hQe _ (hmem ⟨X, hKc X hX⟩ hX)⟩) (fun X hX => hX.1) with h | h
    · refine Or.inl (le_antisymm (fun X hX => hmem X ?_) hQe)
      rw [← h]
      exact ⟨X.property, hX⟩
    · refine Or.inr (le_antisymm le_top fun X _ => ?_)
      obtain ⟨_, hq⟩ := (h.ge X.obj X.property)
      exact hq

end SuperSubcategory

end TensorCat

end
