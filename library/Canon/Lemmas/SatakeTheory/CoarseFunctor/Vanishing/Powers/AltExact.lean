import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.ExteriorCofibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.PowerLetters
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.PowerProducts

/-!
# The triangles of exterior powers

In a closed symmetric monoidal triangulated category over the rational numbers let `q : C ⟶ C'` be
the cofibre of a map `φ` from the unit to `C`.  If the objects on which the coordinate given by `φ`
has a section detect zero, then the fibre of the map from an exterior power of `C` to that of `C'`
is the exterior power of `C'` of the order below.

The fibre maps to this power, because the first letter of a word that vanishes on `C'` is `φ`.  An
object with a section sees that this is an isomorphism: its maps from an exterior power of `C` are
determined up to those that come from `C'` by the contraction of a letter.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.altSplit`: splitting off a letter.
* `SatakeTheory.CoarseFunctor.exists_distinguished_altPow`: the triangles.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep Pretriangulated Equiv

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Detect

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A map is an isomorphism if maps to enough objects see it as a bijection. -/
theorem isIso_of_detect {A B : D} {f : A ⟶ B} {S : D → Prop} (hS : ∀ Y, S Y → S (Y⟦(-1 : ℤ)⟧))
    (h1 : ∀ Y, S Y → ∀ g : A ⟶ Y, ∃ g', f ≫ g' = g) (h2 : ∀ Y, S Y → ∀ g : B ⟶ Y, f ≫ g = 0 → g = 0)
    (hD : ∀ K : D, (∀ Y, S Y → ∀ f : K ⟶ Y, f = 0) → IsZero K) : IsIso f := by
  obtain ⟨K, v, w, hK⟩ := distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hK).1 (hD K fun Y hY g => ?_)
  refine eq_zero_of_mor₂_comp hK (h1 _ (hS Y hY)) (h2 Y hY _ ?_)
  have h : f ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hK
  exact (Category.assoc f v g).symm.trans (by rw [h, zero_comp])

/-- Maps from the first object of a distinguished triangle extend to the second one if the maps from
the third object to a shift are determined on the second one. -/
theorem exists_mor₁_comp_eq {T : Triangle D} (hT : T ∈ distTriang D) {Y : D}
    (h : ∀ f : T.obj₃ ⟶ Y⟦(1 : ℤ)⟧, T.mor₂ ≫ f = 0 → f = 0) (f : T.obj₁ ⟶ Y) :
    ∃ g, T.mor₁ ≫ g = f := by
  have h₀ : T.mor₃ ≫ f⟦(1 : ℤ)⟧' = 0 := h _ (by
    rw [← Category.assoc, comp_distTriang_mor_zero₂₃ _ hT, zero_comp])
  obtain ⟨g, hg⟩ : ∃ g : T.obj₂⟦(1 : ℤ)⟧ ⟶ Y⟦(1 : ℤ)⟧,
      f⟦(1 : ℤ)⟧' = (-(shiftFunctor D 1).map T.mor₁) ≫ g :=
    Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) _ h₀
  obtain ⟨g', rfl⟩ := (shiftFunctor D (1 : ℤ)).map_surjective g
  refine ⟨-g', (shiftFunctor D (1 : ℤ)).map_injective ?_⟩
  rw [hg, Functor.map_comp, Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp]

end Detect

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [SymmetricCategory D] [Linear ℚ D] [IsIdempotentComplete D] [MonoidalPreadditive D]
  [MonoidalClosed D] [∀ M : D, (tensorRight M).CommShift ℤ]
  [∀ M : D, (tensorRight M).IsTriangulated] {C C' Y : D} {φ : 𝟙_ D ⟶ C} {q : C ⟶ C'}
  {δ : C' ⟶ (𝟙_ D)⟦(1 : ℤ)⟧} (hT : Triangle.mk φ q δ ∈ distTriang D)

variable (q) in
/-- Splitting off the first letter of an exterior power, with the other letters in `C'`. -/
def altSplit (n : ℕ) : altPow C (n + 1) ⟶ C ⊗ altPow C' n :=
  charPow.ιSucc (MonoidHom.id _) C n ≫ C ◁ (tensorPowMap q n ≫ charPow.π (MonoidHom.id _) C' n)

include hT

/-- An alternating map from a power of `C` that does not see the letter `φ` comes from `C'`. -/
theorem HasSection.exists_altPowMap_comp_eq (hY : HasSection φ Y) {n : ℕ} {g : altPow C (n + 1) ⟶ Y}
    (hg : removeLetter φ n (charPow.π _ C (n + 1) ≫ g) = 0) :
    ∃ h, charPowMap (MonoidHom.id _) q (n + 1) ≫ h = g := by
  obtain ⟨h, hh⟩ := hY.exists_tensorPowMap_comp_eq hT (f := charPow.π _ C (n + 1) ≫ g) fun σ => by
    rw [← Category.assoc (permPow C (n + 1) σ).hom, permPow_comp_π, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul]
    exact (congrArg _ hg).trans (smul_zero _)
  refine ⟨charPow.ι _ C' (n + 1) ≫ h, ?_⟩
  rw [charPowMap_ι_assoc, hh, ← Category.assoc, charPow.ι_π, Category.id_comp]

theorem HasSection.eq_zero_of_altPowMap_comp (hY : HasSection φ Y) {n : ℕ} {h : altPow C' n ⟶ Y}
    (hh : charPowMap (MonoidHom.id _) q n ≫ h = 0) : h = 0 := by
  rw [← Category.id_comp h, ← charPow.ι_π, Category.assoc,
    hY.eq_zero_of_tensorPowMap_comp hT (f := charPow.π _ C' n ≫ h) (by
      rw [← Category.assoc, ← π_charPowMap, Category.assoc, hh, comp_zero]), comp_zero]

/-- Removing a letter from an alternating map gives one that comes from `C'`. -/
theorem HasSection.exists_altPowMap_comp_eq_removeLetter (hY : HasSection φ Y) {n : ℕ}
    (f : altPow C (n + 1) ⟶ Y) : ∃ h : altPow C' n ⟶ Y,
      tensorPowMap q n ≫ charPow.π _ C' n ≫ h = removeLetter φ n (charPow.π _ C (n + 1) ≫ f) := by
  have hf : charPow.π _ C (n + 1) ≫ f ∈ (letterRep C Y (MonoidHom.id ℤˣ) (n + 1)).invariants :=
    mem_invariants_letterRep_iff.2 fun σ => by
      rw [← Category.assoc, permPow_comp_π, Preadditive.zsmul_comp]
  cases n with
  | zero =>
    have h : charPow.π (MonoidHom.id _) C' 0 ≫ charPow.ι _ C' 0 = 𝟙 (tensorPow C' 0) :=
      (charPowIso (MonoidHom.id _) C' 0).inv_hom_id
    refine ⟨charPow.ι _ C' 0 ≫ removeLetter φ 0 (charPow.π _ C 1 ≫ f), ?_⟩
    exact (Category.id_comp _).trans ((reassoc_of% h) _)
  | succ n =>
    have hf' := contract_mem_invariants (V := fun n => tensorPow C n ⟶ Y)
      (removeLetter_letterRep _ φ) hf
    have h₁ : charPow.π (MonoidHom.id _) C (n + 1) ≫ charPow.ι (MonoidHom.id _) C (n + 1) ≫
        removeLetter φ (n + 1) (charPow.π (MonoidHom.id _) C (n + 2) ≫ f) =
          removeLetter φ (n + 1) (charPow.π (MonoidHom.id _) C (n + 2) ≫ f) := by
      rw [← Category.assoc, charPow.π_ι]
      exact map_average_comp _ (𝟭 D) (mem_invariants_letterRep_iff.1 hf')
    obtain ⟨h, hh⟩ := hY.exists_altPowMap_comp_eq hT (g := charPow.ι _ C (n + 1) ≫
      removeLetter φ (n + 1) (charPow.π _ C (n + 2) ≫ f)) (by
        rw [h₁]
        exact removeLetter_removeLetter hf)
    exact ⟨h, by rw [← Category.assoc, ← π_charPowMap, Category.assoc, hh, h₁]⟩

omit [SymmetricCategory D] [IsIdempotentComplete D] [MonoidalClosed D]
  [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated] in
/-- Maps that come from `C'` do not see the letter `φ`. -/
theorem removeLetter_tensorPowMap_comp {n : ℕ} (g : tensorPow C' (n + 1) ⟶ Y) :
    removeLetter φ n (tensorPowMap q (n + 1) ≫ g) = 0 := by
  have h : φ ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
  change insertPow φ n ≫ tensorPowMap q (n + 1) ≫ g = 0
  rw [← Category.assoc, insertPow_comp_tensorPowMap h, zero_comp]

omit [MonoidalClosed D] [∀ M : D, (tensorRight M).CommShift ℤ]
  [∀ M : D, (tensorRight M).IsTriangulated] in
/-- The contraction of the map that belongs to a map from the exterior power below. -/
theorem removeLetter_altSplit {s : C ⊗ Y ⟶ Y} (hs : insertFirst φ Y ≫ s = 𝟙 Y) (n : ℕ)
    (h : altPow C' n ⟶ Y) :
    removeLetter φ n (charPow.π _ C (n + 1) ≫ altSplit q n ≫ C ◁ h ≫ s) =
      (n + 1 : ℚ)⁻¹ • (tensorPowMap q n ≫ charPow.π _ C' n ≫ h) := by
  let ρ := letterRep C Y (MonoidHom.id ℤˣ)
  have hi := insertLetter_letterRep (MonoidHom.id ℤˣ) s
  have hci (n : ℕ) := removeLetter_insertLetter (n := n) hs
  let g : tensorPow C n ⟶ Y := tensorPowMap q n ≫ charPow.π _ C' n ≫ h
  have hg : g ∈ (ρ n).invariants := fun σ => by
    have h' : charPow.π _ C' n ≫ h ∈ (letterRep C' Y (MonoidHom.id ℤˣ) n).invariants :=
      mem_invariants_letterRep_iff.2 fun σ => by
        rw [← Category.assoc, permPow_comp_π, Preadditive.zsmul_comp]
    exact (letterRep_tensorPowMap q σ _).trans (congrArg _ (h' σ))
  have h₁ : (n + 1 : ℚ) • (charPow.π (MonoidHom.id _) C (n + 1) ≫ altSplit q n ≫ C ◁ h ≫ s) =
      insertions ρ (insertLetter s) n g := by
    rw [insertions_letterRep _ s hg, ← charPow.π_ι, altSplit, Category.assoc, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]
    rfl
  have h₃ : removeLetter φ n (insertions ρ (insertLetter s) n g) = g := by
    cases n with
    | zero => exact contract_insertions_zero hci g
    | succ n =>
      refine (contract_insertions hi (removeLetter_letterRep _ φ) hci
        (removeLetter_swap_insertLetter _) hg).trans ?_
      rw [removeLetter_tensorPowMap_comp hT, map_zero, smul_zero, add_zero]
  rw [← inv_smul_smul₀ (n.cast_add_one_ne_zero (R := ℚ)) (charPow.π _ C (n + 1) ≫ _), h₁, map_smul,
    h₃]

/-- **The triangles of exterior powers.** -/
theorem exists_distinguished_altPow
    (hD : ∀ K : D, (∀ Y, HasSection φ Y → ∀ f : K ⟶ Y, f = 0) → IsZero K) (n : ℕ) :
    ∃ (e : altPow C' n ⟶ altPow C (n + 1)) (δ' : altPow C' (n + 1) ⟶ (altPow C' n)⟦(1 : ℤ)⟧),
      Triangle.mk e (charPowMap (MonoidHom.id _) q (n + 1)) δ' ∈ distTriang D := by
  obtain ⟨K, k, d, hK⟩ := distinguished_cocone_triangle₁ (charPowMap (MonoidHom.id _) q (n + 1))
  have hk : k ≫ charPowMap (MonoidHom.id _) q (n + 1) = 0 := comp_distTriang_mor_zero₁₂ _ hK
  obtain ⟨κ, hκ⟩ : ∃ κ : K ⟶ altPow C' n, κ ≫ insertFirst φ _ = k ≫ altSplit q n := by
    have h : altSplit q n ≫ q ▷ altPow C' n = charPowMap (MonoidHom.id _) q (n + 1) ≫
        charPow.ιSucc _ C' n ≫ C' ◁ charPow.π _ C' n := by
      have h : charPowMap (MonoidHom.id _) q (n + 1) ≫ charPow.ιSucc _ C' n =
          charPow.ιSucc _ C n ≫ (q ⊗ₘ tensorPowMap q n) := charPowMap_ι _ q (n + 1)
      rw [reassoc_of% h, altSplit, Category.assoc, ← tensorHom_def', tensorHom_comp_whiskerLeft]
    obtain ⟨g, hg⟩ : ∃ g : K ⟶ 𝟙_ D ⊗ altPow C' n, k ≫ altSplit q n = g ≫ φ ▷ _ :=
      Triangle.coyoneda_exact₂ _ ((tensorRight (altPow C' n)).map_distinguished _ hT) _ (by
        change (k ≫ altSplit q n) ≫ q ▷ altPow C' n = 0
        rw [Category.assoc, h, ← Category.assoc, hk, zero_comp])
    refine ⟨g ≫ (λ_ _).hom, ?_⟩
    rw [hg, insertFirst, Category.assoc, Iso.hom_inv_id_assoc]
  have hc {Y : D} {s : C ⊗ Y ⟶ Y} (hs : insertFirst φ Y ≫ s = 𝟙 Y) (h : altPow C' n ⟶ Y) :
      κ ≫ h = k ≫ altSplit q n ≫ C ◁ h ≫ s := by
    rw [← reassoc_of% hκ, insertFirst_naturality_assoc, hs, Category.comp_id]
  have : IsIso κ := by
    refine isIso_of_detect (S := HasSection φ) (fun Y hY => hY.shift (-1)) (fun Y hY f => ?_)
      (fun Y hY h hh => ?_) hD
    · obtain ⟨s, hs⟩ := hY.exists_section
      obtain ⟨f, rfl⟩ : ∃ f' : altPow C (n + 1) ⟶ Y, k ≫ f' = f := exists_mor₁_comp_eq hK
        (fun _ => (hY.shift 1).eq_zero_of_altPowMap_comp hT) f
      obtain ⟨h, hh⟩ := hY.exists_altPowMap_comp_eq_removeLetter hT f
      refine ⟨(n + 1 : ℚ) • h, sub_eq_zero.1 ?_⟩
      obtain ⟨g, hg⟩ := hY.exists_altPowMap_comp_eq hT
        (g := (n + 1 : ℚ) • (altSplit q n ≫ C ◁ h ≫ s) - f) (by
          rw [Preadditive.comp_sub, Linear.comp_smul, map_sub, map_smul,
            removeLetter_altSplit hT hs, smul_inv_smul₀ n.cast_add_one_ne_zero, hh, sub_self])
      rw [Linear.comp_smul, hc hs, ← Linear.comp_smul, ← Preadditive.comp_sub, ← hg,
        ← Category.assoc, hk, zero_comp]
    · obtain ⟨s, hs⟩ := hY.exists_section
      obtain ⟨g, hg⟩ : ∃ g, altSplit q n ≫ C ◁ h ≫ s = charPowMap (MonoidHom.id _) q (n + 1) ≫ g :=
        Triangle.yoneda_exact₂ _ hK _ ((hc hs h).symm.trans hh)
      have h₁ := removeLetter_altSplit hT hs n h
      rw [hg, reassoc_of% π_charPowMap, removeLetter_tensorPowMap_comp hT] at h₁
      have h₂ := hY.eq_zero_of_tensorPowMap_comp hT
        ((smul_eq_zero_iff_right (inv_ne_zero n.cast_add_one_ne_zero)).1 h₁.symm)
      rw [← Category.id_comp h, ← charPow.ι_π, Category.assoc, h₂, comp_zero]
  refine ⟨inv κ ≫ k, d ≫ (shiftFunctor D 1).map κ, isomorphic_distinguished _ hK _
    (Triangle.isoMk _ _ (asIso κ).symm (Iso.refl _) (Iso.refl _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_)⟩
  change (d ≫ (shiftFunctor D 1).map κ) ≫ (shiftFunctor D 1).map (inv κ) = 𝟙 _ ≫ d
  rw [Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp]

end SatakeTheory.CoarseFunctor

end
