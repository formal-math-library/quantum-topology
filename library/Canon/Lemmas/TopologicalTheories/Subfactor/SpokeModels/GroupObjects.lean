import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.EvenObjects

/-!
# The even objects of a near-group generator from bounds on spaces of morphisms

In a Frobenius class with generator `G` let `S a`, `a` in a finite abelian group `ι`, multiply as
the group, let `G` be the unit and at most one further object, and let the translate of `G` by `k`
or by `-k` meet `G ⊗ G` without meeting `G`; by reciprocity both then do, on either side. If
moreover the class has an induction, the
endomorphisms of `G ⊗ G` are at most `12 + |ι|` and few morphisms pass from `G ⊗ S k` to
`S j ⊗ G`, then `G ≅ 𝟙 ⊞ X` with `X ⊗ S k ≅ S (-k) ⊗ X` and `X ⊗ X` the sum of `𝟙` and all
`S k ⊗ X`: the products of the `2 |ι|` objects with the generator are those of two tables.

## Main definitions

* `FarTopology.Subfactor.GroupBounds`: the numbers assumed.
* `FarTopology.Subfactor.IsGroupObjects`: objects with the two tables of products.

## Main results

* `FarTopology.Subfactor.GroupBounds.exists_isGroupObjects`
-/

open CategoryTheory Limits Module MonoidalCategory
open CategoryTheory.ObjectProperty.IsSchurClass (finrank_hom_congr)
open CategoryTheory.HaagerupCount (IsInduction)
open SmallIndexSubfactors.Izumi2221 (finrank_gen_split finrank_tensor_complement)

universe v' u' v u

namespace FarTopology.Subfactor

variable {ι : Type} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]

/-- The products with the generator on the right: `S k` gives `S k` and `S k ⊗ X`; `S k ⊗ X`
gives `S k`, itself twice and the other `S j ⊗ X`. -/
def rightTable : ι ⊕ ι → ι ⊕ ι → ℕ
  | .inl k, .inl j => if k = j then 1 else 0
  | .inl k, .inr j => if k = j then 1 else 0
  | .inr k, .inl j => if k = j then 1 else 0
  | .inr k, .inr j => if k = j then 2 else 1

/-- The products with the generator on the left: as on the right, with `k` negated when
crossing between the two kinds. -/
def leftTable : ι ⊕ ι → ι ⊕ ι → ℕ
  | .inl k, .inl j => if k = j then 1 else 0
  | .inl k, .inr j => if -k = j then 1 else 0
  | .inr k, .inl j => if -k = j then 1 else 0
  | .inr k, .inr j => if k = j then 2 else 1

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [HasBinaryBiproducts C]

variable (ι) in
/-- The numbers assumed of a generator `G` and of objects `S a` multiplying as a group. -/
structure GroupBounds (G : C) (S : ι → C) : Prop where
  /-- The object at zero is the unit. -/
  unit : Nonempty (S 0 ≅ 𝟙_ C)
  /-- The objects multiply as the group. -/
  add : ∀ a b, Nonempty (S a ⊗ S b ≅ S (a + b))
  /-- The unit occurs once in `G`. -/
  hom_unit_G : finrank ℂ (𝟙_ C ⟶ G) = 1
  /-- `G` has at most two summands. -/
  hom_G_G : finrank ℂ (G ⟶ G) ≤ 2
  /-- The bound for the square of `G`. -/
  hom_GG_GG : finrank ℂ (G ⊗ G ⟶ G ⊗ G) ≤ 12 + Fintype.card ι
  /-- Only the unit among the objects occurs in `G`. -/
  hom_S_G : ∀ k, k ≠ 0 → finrank ℂ (S k ⟶ G) = 0
  /-- The translates of `G` do not meet `G`. -/
  hom_SG_G : ∀ k, k ≠ 0 → finrank ℂ (S k ⊗ G ⟶ G) = 0
  /-- The translate of `G` by `k` or by `-k` meets its square. -/
  hom_GS_GG : ∀ k, k ≠ 0 →
    finrank ℂ (G ⊗ S k ⟶ G ⊗ G) ≠ 0 ∨ finrank ℂ (G ⊗ S (-k) ⟶ G ⊗ G) ≠ 0
  /-- The translates on the two sides meet only for opposite elements. -/
  hom_GS_SG : ∀ k j, finrank ℂ (G ⊗ S k ⟶ S j ⊗ G) ≤
    (if k = j then 1 else 0) + if j = -k then 1 else 0

/-- Orthonormal members indexed by two copies of the group, with the products with the generator
of the two tables. -/
structure IsGroupObjects (K : ObjectProperty C) (G : C) (T : ι ⊕ ι → C) : Prop where
  /-- They are members. -/
  prop : ∀ a, K (T a)
  /-- They are orthonormal. -/
  orth : ∀ a b, finrank ℂ (T a ⟶ T b) = if a = b then 1 else 0
  /-- The first is the unit. -/
  unit : Nonempty (T (.inl 0) ≅ 𝟙_ C)
  /-- The products with the generator on the right. -/
  right : ∀ a, K.HasMultiplicity ℂ T (rightTable a) (T a ⊗ G)
  /-- The products with the generator on the left. -/
  left : ∀ a, K.HasMultiplicity ℂ T (leftTable a) (G ⊗ T a)

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] {K : ObjectProperty C} {G : C} {S : ι → C}

namespace GroupBounds

variable (h : GroupBounds ι G S)

include h

omit [HasBinaryBiproducts C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A product of two of the objects is the unit when the elements cancel. -/
theorem nonempty_inverse_iso {a b : ι} (hab : a + b = 0) : Nonempty (S a ⊗ S b ≅ 𝟙_ C) := by
  obtain ⟨u⟩ := h.unit
  obtain ⟨e⟩ := h.add a b
  exact ⟨e ≪≫ eqToIso (congrArg S hab) ≪≫ u⟩

omit [HasBinaryBiproducts C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A product with `X` after one of the objects. -/
theorem nonempty_assoc_iso {a b c : ι} (hab : a + b = c) (Y : C) :
    Nonempty (S a ⊗ (S b ⊗ Y) ≅ S c ⊗ Y) := by
  obtain ⟨e⟩ := h.add a b
  exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso (e ≪≫ eqToIso (congrArg S hab)) Y⟩

omit [HasBinaryBiproducts C] in
/-- Tensoring with one of the objects keeps the numbers of morphisms. -/
theorem finrank_translate (a : ι) (A B : C) :
    finrank ℂ (S a ⊗ A ⟶ S a ⊗ B) = finrank ℂ (A ⟶ B) :=
  finrank_tensorLeft_hom (h.nonempty_inverse_iso (neg_add_cancel a)).some
    (h.nonempty_inverse_iso (add_neg_cancel a)).some A B

omit [HasBinaryBiproducts C] in
/-- One of the objects moved to the other side. -/
theorem finrank_translate_symm (a : ι) (A B : C) :
    finrank ℂ (S a ⊗ A ⟶ B) = finrank ℂ (A ⟶ S (-a) ⊗ B) := by
  obtain ⟨e⟩ := h.nonempty_inverse_iso (neg_add_cancel a)
  rw [← h.finrank_translate (-a) (S a ⊗ A) B,
    finrank_hom_congr (k := ℂ) ((α_ (S (-a)) (S a) A).symm ≪≫ whiskerRightIso e A ≪≫ λ_ A)
      (Iso.refl _)]

/-- The objects are simple in a class where the unit is. -/
theorem finrank_end (hK : K.IsFrobeniusClass ℂ G) (a : ι) : finrank ℂ (S a ⟶ S a) = 1 := by
  rw [finrank_hom_congr (k := ℂ) (ρ_ (S a)).symm (ρ_ (S a)).symm, h.finrank_translate,
    hK.finrank_end_unit]

variable (hK : K.IsFrobeniusClass ℂ G)

include hK

omit h [AddCommGroup ι] [Fintype ι] [DecidableEq ι] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The translates of the generator on the two sides meet its square equally. -/
theorem finrank_left_eq_right {a : ι} (hS : K (S a)) :
    finrank ℂ (S a ⊗ G ⟶ G ⊗ G) = finrank ℂ (G ⊗ S a ⟶ G ⊗ G) := by
  have hG := hK.prop_gen
  rw [hK.finrank_tensorRight hS (hK.prop_tensor hG hG),
    hK.finrank_tensorLeft hS (hK.prop_tensor hG hG)]
  exact finrank_hom_congr (k := ℂ) (Iso.refl _) (α_ G G G)

/-- The translates of the generator by opposite elements meet its square equally. -/
theorem finrank_left_neg (hS : ∀ a, K (S a)) (a : ι) :
    finrank ℂ (S (-a) ⊗ G ⟶ G ⊗ G) = finrank ℂ (S a ⊗ G ⟶ G ⊗ G) := by
  have hG := hK.prop_gen
  have hGG := hK.prop_tensor hG hG
  have hGS := hK.prop_tensor hG (hS a)
  have hGGG := hK.prop_tensor hGG hG
  obtain ⟨e⟩ := h.nonempty_inverse_iso (neg_add_cancel a)
  obtain ⟨e'⟩ := h.nonempty_inverse_iso (add_neg_cancel a)
  rw [finrank_left_eq_right hK (hS a), hK.finrank_tensorRight (hS _) hGG,
    ← finrank_tensorRight_hom e' e, hK.finrank_comm (hK.prop_tensor (hS _) (hS a))
      (hK.prop_tensor hGGG (hS a)),
    finrank_hom_congr (k := ℂ) (α_ (G ⊗ G) G (S a) ≪≫ α_ G G (G ⊗ S a)) e,
    hK.finrank_tensorLeft (hK.prop_tensor hG hGS) hK.prop_unit,
    finrank_hom_congr (k := ℂ) (Iso.refl _) (ρ_ G), hK.finrank_tensorLeft hGS hG]

/-- The translates of the generator meet its square. -/
theorem finrank_left_ne_zero (hS : ∀ a, K (S a)) {a : ι} (ha : a ≠ 0) :
    finrank ℂ (S a ⊗ G ⟶ G ⊗ G) ≠ 0 := by
  rcases h.hom_GS_GG a ha with h' | h'
  · rwa [finrank_left_eq_right hK (hS a)]
  · rwa [← h.finrank_left_neg hK hS a, finrank_left_eq_right hK (hS _)]

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D] [HasBinaryBiproducts D]
  {L : ObjectProperty D} {I : C ⥤ D} {F : D ⥤ D}

/-- **The even objects from the bounds.** -/
theorem exists_isGroupObjects [Nontrivial ι] (hS : ∀ a, K (S a))
    (hI : IsInduction ℂ K G L I F) : ∃ T : ι ⊕ ι → C, IsGroupObjects K G T := by
  obtain ⟨u⟩ := h.unit
  obtain ⟨j₀, hj₀⟩ := exists_ne (0 : ι)
  have h1 := hK.prop_unit
  have hG := hK.prop_gen
  have hGG := hK.prop_tensor hG hG
  obtain ⟨X, hX, ⟨eg⟩⟩ := hK.exists_iso_biprod h1 hG hK.finrank_end_unit
    (by rw [h.hom_unit_G]; exact one_ne_zero)
  let T : ι ⊕ ι → C := Sum.elim S fun k => S k ⊗ X
  have hT : ∀ a, K (T a) := by
    rintro (a | a)
    exacts [hS a, hK.prop_tensor (hS a) hX]
  have hXX := hK.prop_tensor hX hX
  have split := fun {A B : C} (hA : K A) (hB : K B) => finrank_gen_split hK hX ⟨eg⟩ hA hB
  have recip := fun {A B : C} (hA : K A) (hB : K B) =>
    finrank_tensor_complement hK hX ⟨eg⟩ hA hB
  have toG : ∀ {W}, K W → finrank ℂ (W ⟶ G) = finrank ℂ (W ⟶ 𝟙_ C) + finrank ℂ (W ⟶ X) :=
    fun hW => by
      rw [finrank_hom_congr (k := ℂ) (Iso.refl _) eg, hK.finrank_hom_biprod h1 hX hW]
  have fromG : ∀ {W}, K W → finrank ℂ (G ⟶ W) = finrank ℂ (𝟙_ C ⟶ W) + finrank ℂ (X ⟶ W) :=
    fun hW => by
      rw [finrank_hom_congr (k := ℂ) eg (Iso.refl _), hK.finrank_biprod_hom h1 hX hW]
  have toGG : ∀ {W}, K W → finrank ℂ (W ⟶ G ⊗ G) =
      finrank ℂ (W ⟶ 𝟙_ C) + 2 * finrank ℂ (W ⟶ X) + finrank ℂ (W ⟶ X ⊗ X) := fun hW => by
    rw [(split hW hG).2.2.1, (split hW hX).2.2.2, toG hW]
    omega
  -- the objects of the group are orthonormal and miss `X`
  have S_unit : ∀ a, finrank ℂ (S a ⟶ 𝟙_ C) = (if a = 0 then 1 else 0) ∧
      finrank ℂ (S a ⟶ X) = 0 := by
    intro a
    have := toG (hS a)
    split_ifs with ha
    · subst ha
      have hh : finrank ℂ (S 0 ⟶ G) = 1 :=
        (finrank_hom_congr (k := ℂ) u (Iso.refl G)).trans h.hom_unit_G
      have hu : finrank ℂ (S 0 ⟶ 𝟙_ C) = 1 :=
        (finrank_hom_congr (k := ℂ) u (Iso.refl _)).trans hK.finrank_end_unit
      omega
    · have := h.hom_S_G a ha
      omega
  have SS : ∀ a b, finrank ℂ (S a ⟶ S b) = if a = b then 1 else 0 := by
    intro a b
    obtain ⟨e⟩ := h.add (-b) a
    obtain ⟨e'⟩ := h.nonempty_inverse_iso (neg_add_cancel b)
    rw [← h.finrank_translate (-b), finrank_hom_congr (k := ℂ) e e', (S_unit _).1]
    simp [neg_add_eq_sub, sub_eq_zero]
  have S_SX : ∀ a k, finrank ℂ (S a ⟶ S k ⊗ X) = 0 := by
    intro a k
    obtain ⟨e⟩ := h.add (-k) a
    obtain ⟨e'⟩ := h.nonempty_assoc_iso (neg_add_cancel k) X
    rw [← h.finrank_translate (-k),
      finrank_hom_congr (k := ℂ) e (e' ≪≫ whiskerRightIso u X ≪≫ λ_ X), (S_unit _).2]
  -- `X` is not zero, so it is simple
  have eX : finrank ℂ (X ⟶ X) = 1 := by
    have e1 := toG hG
    have e2 := fromG h1
    have e3 := fromG hX
    have := h.hom_G_G
    have := hK.finrank_end_unit
    have := hK.finrank_comm hX h1
    have := toG h1
    have := h.hom_unit_G
    have hne : finrank ℂ (X ⟶ X) ≠ 0 := fun h0 => by
      have hz := hK.isZero_of_finrank_end_eq_zero hX h0
      apply h.finrank_left_ne_zero hK hS hj₀
      have hSX : IsZero (S j₀ ⊗ X) := hK.isZero_of_finrank_end_eq_zero
        (hK.prop_tensor (hS j₀) hX) ((h.finrank_translate j₀ X X).trans h0)
      have : Subsingleton (S j₀ ⊗ X ⟶ G ⊗ G) := ⟨fun f g => hSX.eq_of_src f g⟩
      have : Subsingleton (S j₀ ⟶ X ⊗ X) :=
        ⟨fun f g => (hK.isZero_of_finrank_end_eq_zero hXX (by
          rw [(recip hX hXX).1]
          have : Subsingleton (X ⟶ X ⊗ X ⊗ X) := ⟨fun f g => hz.eq_of_src f g⟩
          have : Subsingleton (X ⟶ (X ⊗ X) ⊗ X) := ⟨fun f g => hz.eq_of_src f g⟩
          exact finrank_zero_of_subsingleton)).eq_of_tgt f g⟩
      rw [(split (hS j₀) hGG).1, finrank_zero_of_subsingleton (R := ℂ) (M := S j₀ ⊗ X ⟶ G ⊗ G),
        toGG (hS j₀), finrank_zero_of_subsingleton (R := ℂ) (M := S j₀ ⟶ X ⊗ X),
        (S_unit j₀).1, (S_unit j₀).2, if_neg hj₀]
    omega
  have SX_SX : ∀ k j, finrank ℂ (S k ⊗ X ⟶ S j ⊗ X) = if k = j then 1 else 0 := by
    intro k j
    split_ifs with hkj
    · rw [hkj, h.finrank_translate, eX]
    · have hne : -j + k ≠ 0 := fun h0 => hkj (by rwa [neg_add_eq_zero, eq_comm] at h0)
      obtain ⟨e⟩ := h.nonempty_assoc_iso (rfl : -j + k = -j + k) X
      obtain ⟨e'⟩ := h.nonempty_assoc_iso (neg_add_cancel j) X
      rw [← h.finrank_translate (-j),
        finrank_hom_congr (k := ℂ) e (e' ≪≫ whiskerRightIso u X ≪≫ λ_ X)]
      have := (split (hS (-j + k)) hG).1
      have := h.hom_SG_G _ hne
      have := toG (hK.prop_tensor (hS (-j + k)) hX)
      omega
  have orth : ∀ a b, finrank ℂ (T a ⟶ T b) = if a = b then 1 else 0 := by
    rintro (a | a) (b | b)
    · exact (SS a b).trans (by simp)
    · exact (S_SX a b).trans (by simp)
    · exact ((hK.finrank_comm (hK.prop_tensor (hS a) hX) (hS b)).trans (S_SX b a)).trans (by simp)
    · exact (SX_SX a b).trans (by simp)
  let iX : S 0 ⊗ X ≅ X := whiskerRightIso u X ≪≫ λ_ X
  -- the products in `X ⊗ X`
  have S_XX : ∀ a, finrank ℂ (S a ⟶ X ⊗ X) = if a = 0 then 1 else 0 := fun a => by
    rw [← (recip (hS a) hX).1, finrank_hom_congr (k := ℂ) (Iso.refl _) iX.symm, SX_SX]
  let n : ι → ℕ := fun k => finrank ℂ (S k ⊗ X ⟶ X ⊗ X)
  have hGG_T : ∀ a, finrank ℂ (T a ⟶ G ⊗ G) =
      Sum.elim (fun a => if a = 0 then 2 else 0) (fun k => (if k = 0 then 2 else 0) + n k) a := by
    rintro (a | k)
    · rw [toGG (hT _)]
      change finrank ℂ (S a ⟶ 𝟙_ C) + 2 * finrank ℂ (S a ⟶ X) + finrank ℂ (S a ⟶ X ⊗ X) = _
      rw [(S_unit a).1, (S_unit a).2, S_XX, Sum.elim_inl]
      split_ifs <;> rfl
    · rw [toGG (hT _)]
      change finrank ℂ (S k ⊗ X ⟶ 𝟙_ C) + 2 * finrank ℂ (S k ⊗ X ⟶ X) + n k = _
      rw [finrank_hom_congr (k := ℂ) (Iso.refl _) u.symm,
        hK.finrank_comm (hK.prop_tensor (hS k) hX) (hS 0), S_SX,
        finrank_hom_congr (k := ℂ) (Iso.refl _) iX.symm, SX_SX]
      simp only [Sum.elim_inr]
      split_ifs <;> simp
  have hn : ∀ k, k ≠ 0 → n k ≠ 0 := fun k hk h0 => h.finrank_left_ne_zero hK hS hk <| by
    rw [(split (hS k) hGG).1]
    change finrank ℂ (T (.inl k) ⟶ G ⊗ G) + finrank ℂ (T (.inr k) ⟶ G ⊗ G) = 0
    rw [hGG_T, hGG_T]
    simp [hk, h0]
  -- `X` occurs in its square, as its induced object is not that of the unit
  have hn0 : n 0 ≠ 0 := by
    intro h0
    have ind : ∀ {A B : C}, K A → K B → finrank ℂ (I.obj A ⟶ I.obj B) =
        finrank ℂ (A ⟶ B) + finrank ℂ (X ⊗ A ⟶ B) := fun hA hB => by
      rw [hI.finrank_ind hA hB, ← hK.finrank_tensorLeft hA hB, (split hA hB).2.1]
    have uX : finrank ℂ (𝟙_ C ⟶ X) = 0 := by
      rw [finrank_hom_congr (k := ℂ) u.symm (Iso.refl _), (S_unit 0).2]
    have hXX_X : finrank ℂ (X ⊗ X ⟶ X) = 0 := by
      rw [hK.finrank_comm hXX hX, finrank_hom_congr (k := ℂ) iX.symm (Iso.refl _)]
      exact h0
    have endI : finrank ℂ (I.obj (𝟙_ C) ⟶ I.obj (𝟙_ C)) = 1 := by
      rw [ind h1 h1, hK.finrank_end_unit, finrank_hom_congr (k := ℂ) (ρ_ X) (Iso.refl _),
        hK.finrank_comm hX h1, uX]
    have endX : finrank ℂ (I.obj X ⟶ I.obj X) = 1 := by rw [ind hX hX, eX, hXX_X]
    have hne : finrank ℂ (I.obj (𝟙_ C) ⟶ I.obj X) ≠ 0 := by
      rw [ind h1 hX, uX, finrank_hom_congr (k := ℂ) (ρ_ X) (Iso.refl _), eX]
      omega
    obtain ⟨e⟩ := hI.schur.nonempty_iso_of_finrank_ne_zero (hI.prop_ind h1) (hI.prop_ind hX)
      endI endX hne
    have hW := hK.prop_tensor (hS j₀) hX
    have := finrank_hom_congr (k := ℂ) e (Iso.refl (I.obj (S j₀ ⊗ X)))
    rw [ind h1 hW, ind hX hW, finrank_hom_congr (k := ℂ) (ρ_ X) (Iso.refl _),
      finrank_hom_congr (k := ℂ) u.symm (Iso.refl _), S_SX, zero_add] at this
    apply hn j₀ hj₀
    change finrank ℂ (S j₀ ⊗ X ⟶ X ⊗ X) = 0
    rw [hK.finrank_comm hW hXX]
    omega
  -- the bound on the square leaves no room
  obtain ⟨R, hR, -, hend⟩ := hK.toIsSchurClass.exists_remainder_finrank_end hT orth hGG
  have hone : ∀ k, n k = 1 := by
    have hb := h.hom_GG_GG
    rw [hend] at hb
    simp only [hGG_T, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_pow,
      zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hb
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ι))] at hb
    simp only [if_true] at hb
    have hcard : (Finset.univ.erase (0 : ι)).card + 1 = Fintype.card ι :=
      Finset.card_erase_add_one (Finset.mem_univ _)
    have hrest : ∑ k ∈ Finset.univ.erase (0 : ι), ((if k = 0 then 2 else 0) + n k) ^ 2 =
        ∑ k ∈ Finset.univ.erase (0 : ι), n k ^ 2 :=
      Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
    rw [hrest] at hb
    have hge : ∀ k ∈ Finset.univ.erase (0 : ι), 1 ≤ n k ^ 2 := fun k hk =>
      Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (hn k (Finset.ne_of_mem_erase hk)))
    have hsum : (Finset.univ.erase (0 : ι)).card ≤ ∑ k ∈ Finset.univ.erase (0 : ι), n k ^ 2 := by
      simpa using Finset.card_nsmul_le_sum _ _ _ hge
    intro k
    by_cases hk : k = 0
    · subst hk
      have : 3 ≤ 2 + n 0 := by omega
      nlinarith
    · by_contra hne
      have h2 : 2 ≤ n k := by have := hn k hk; omega
      have hk' : k ∈ Finset.univ.erase (0 : ι) := Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩
      have hlt := Finset.sum_lt_sum hge ⟨k, hk', (by nlinarith : 1 < n k ^ 2)⟩
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
      have : 3 ≤ 2 + n 0 := by omega
      nlinarith
  have hexact : finrank ℂ (G ⊗ G ⟶ G ⊗ G) = ∑ a, finrank ℂ (T a ⟶ G ⊗ G) ^ 2 := by
    refine le_antisymm (h.hom_GG_GG.trans (le_of_eq ?_)) (hend ▸ Nat.le_add_right _ _)
    simp only [hGG_T, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_pow,
      zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hone]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ι)),
      Finset.sum_congr rfl (fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)] :
        ∀ k ∈ Finset.univ.erase (0 : ι), ((if k = 0 then 2 else 0) + 1) ^ 2 = (0 + 1) ^ 2)]
    have := Finset.card_erase_add_one (Finset.mem_univ (0 : ι))
    rw [Finset.card_univ] at this
    simp
    omega
  have sq : ∀ {W}, K W → finrank ℂ (X ⊗ X ⟶ W) =
      finrank ℂ (𝟙_ C ⟶ W) + ∑ k, finrank ℂ (S k ⊗ X ⟶ W) := fun {W} hW => by
    have he := hK.toIsSchurClass.finrank_hom_eq_sum_of_finrank_end_eq hT orth hGG hexact hW
    simp only [hGG_T, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hone, add_mul, ite_mul,
      zero_mul, one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at he
    have hu : finrank ℂ (T (.inl 0) ⟶ W) = finrank ℂ (𝟙_ C ⟶ W) :=
      finrank_hom_congr (k := ℂ) u (Iso.refl W)
    have hx : finrank ℂ (T (.inr 0) ⟶ W) = finrank ℂ (X ⟶ W) :=
      finrank_hom_congr (k := ℂ) iX (Iso.refl W)
    have hk : ∑ k, finrank ℂ (T (.inr k) ⟶ W) = ∑ k, finrank ℂ (S k ⊗ X ⟶ W) := rfl
    rw [hu, hx, hk, (split hG hW).2.1, (split hX hW).1, fromG hW] at he
    omega
  -- the twist
  have twist : ∀ k, Nonempty (X ⊗ S k ≅ S (-k) ⊗ X) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      exact ⟨whiskerLeftIso X u ≪≫ ρ_ X ≪≫ iX.symm ≪≫
        eqToIso (congrArg (fun a => S a ⊗ X) neg_zero.symm)⟩
    have hW := hK.prop_tensor hX (hS k)
    have hW1 : finrank ℂ (X ⊗ S k ⟶ X ⊗ S k) = 1 :=
      (finrank_tensorRight_hom (h.nonempty_inverse_iso (add_neg_cancel k)).some
        (h.nonempty_inverse_iso (neg_add_cancel k)).some X X).trans eX
    have hne : finrank ℂ (G ⊗ G ⟶ X ⊗ S k) ≠ 0 := by
      rw [hK.finrank_comm hGG hW]
      have e1 := (split (hS k) hGG).2.1
      have e2 : finrank ℂ (S k ⟶ G ⊗ G) = 0 := (hGG_T (.inl k)).trans (if_neg hk)
      have := h.finrank_left_ne_zero hK hS hk
      have := finrank_left_eq_right hK (hS k)
      omega
    obtain ⟨a, ⟨e⟩⟩ := hK.toIsSchurClass.exists_iso_of_finrank_end_eq hT orth hGG hexact hW hW1 hne
    rcases a with j | j
    · exfalso
      obtain ⟨e'⟩ := h.add (j - k) k
      have hjk : finrank ℂ (S (j - k) ⟶ X) = finrank ℂ (S j ⟶ S j) := by
        rw [← finrank_tensorRight_hom (h.nonempty_inverse_iso (add_neg_cancel k)).some
            (h.nonempty_inverse_iso (neg_add_cancel k)).some (S (j - k)) X,
          finrank_hom_congr (k := ℂ) (e' ≪≫ eqToIso (congrArg S (sub_add_cancel j k))) e]
        rfl
      rw [(S_unit _).2, SS, if_pos rfl] at hjk
      exact zero_ne_one hjk
    · have hb := h.hom_GS_SG k j
      have hSj := hK.prop_tensor (hS j) hX
      have q : finrank ℂ (X ⊗ S k ⟶ S j ⊗ X) = 1 :=
        (finrank_hom_congr (k := ℂ) e (Iso.refl _)).trans ((SX_SX j j).trans (if_pos rfl))
      have q' : finrank ℂ (X ⊗ S k ⟶ S j) = 0 :=
        (finrank_hom_congr (k := ℂ) e (Iso.refl _)).trans (orth (.inr j) (.inl j))
      rw [(split (hS k) (hK.prop_tensor (hS j) hG)).2.1, (split (hS k) (hS j)).2.2.1,
        (split hW (hS j)).2.2.1, SS, S_SX, q, q'] at hb
      obtain rfl : j = -k := by
        by_contra hne
        rw [if_neg hne] at hb
        omega
      exact ⟨e⟩
  -- products of translates of `X ⊗ X`
  have sq_translate : ∀ k {W}, K W → finrank ℂ (S k ⊗ (X ⊗ X) ⟶ W) =
      finrank ℂ (S k ⟶ W) + ∑ j, finrank ℂ (S j ⊗ X ⟶ W) := fun k {W} hW => by
    rw [h.finrank_translate_symm, sq (hK.prop_tensor (hS _) hW), ← h.finrank_translate_symm,
      finrank_hom_congr (k := ℂ) (ρ_ (S k)) (Iso.refl W)]
    refine congrArg _ (Fintype.sum_equiv (Equiv.addLeft k) _ _ fun j => ?_)
    obtain ⟨e⟩ := h.nonempty_assoc_iso (rfl : k + j = k + j) X
    rw [← h.finrank_translate_symm, finrank_hom_congr (k := ℂ) e (Iso.refl W)]
    rfl
  have one_add : ∀ k j : ι, (if k = j then 2 else 1 : ℕ) = (if k = j then 1 else 0) + 1 :=
    fun k j => by split_ifs <;> rfl
  refine ⟨T, hT, orth, h.unit, fun a => ⟨hK.prop_tensor (hT a) hG, fun W hW => ?_⟩,
    fun a => ⟨hK.prop_tensor hG (hT a), fun W hW => ?_⟩⟩
  · rw [(split (hT a) hW).1, Fintype.sum_sum_type]
    rcases a with k | k
    · simp only [rightTable, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      rfl
    · simp only [rightTable, one_add, add_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      change finrank ℂ (S k ⊗ X ⟶ W) + finrank ℂ ((S k ⊗ X) ⊗ X ⟶ W) = _
      rw [finrank_hom_congr (k := ℂ) (α_ (S k) X X) (Iso.refl W), sq_translate k hW]
      exact Nat.add_left_comm _ _ _
  · rw [(split (hT a) hW).2.1, Fintype.sum_sum_type]
    rcases a with k | k
    · obtain ⟨e⟩ := twist k
      change _ + finrank ℂ (X ⊗ S k ⟶ W) = _
      rw [finrank_hom_congr (k := ℂ) e (Iso.refl _)]
      simp only [leftTable, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      rfl
    · obtain ⟨e⟩ := twist k
      rw [finrank_hom_congr (k := ℂ) ((α_ X (S k) X).symm ≪≫ whiskerRightIso e X ≪≫
          α_ (S (-k)) X X : X ⊗ T (.inr k) ≅ S (-k) ⊗ (X ⊗ X)) (Iso.refl _),
        sq_translate (-k) hW]
      simp only [leftTable, one_add, add_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact Nat.add_left_comm _ _ _

end GroupBounds

end FarTopology.Subfactor
