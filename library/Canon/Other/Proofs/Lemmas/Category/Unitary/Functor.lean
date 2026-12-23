import Canon.Other.Proofs.Lemmas.Category.Unitary.Positive
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Unitary forms of braided functors

A linear functor between fusion categories with positive definite daggers is isomorphic to one
preserving the daggers. A braided equivalence which does so becomes unitary when each coherence map
is replaced by the unitary part of its polar decomposition, and it still carries one unitary
embedding to another. So braided equivalences under a category may be taken unitary.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace MonoidalUnitaryStructure

section Tensor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  (U : MonoidalUnitaryStructure C) {X Y X' Y' : C}

theorem dagger_whiskerRight (f : X ⟶ Y) (Z : C) : U.dagger (f ▷ Z) = U.dagger f ▷ Z := by
  rw [← tensorHom_id, U.dagger_tensorHom, U.dagger_id', tensorHom_id]

theorem dagger_whiskerLeft (Z : C) (f : X ⟶ Y) : U.dagger (Z ◁ f) = Z ◁ U.dagger f := by
  rw [← id_tensorHom, U.dagger_tensorHom, U.dagger_id', id_tensorHom]

variable {U}

theorem IsUnitaryHom.dagger {f : X ⟶ Y} (h : U.IsUnitaryHom f) :
    U.IsUnitaryHom (U.dagger f) := by
  constructor <;> rw [U.dagger_dagger]
  exacts [h.2, h.1]

theorem IsUnitaryHom.isIso {f : X ⟶ Y} (h : U.IsUnitaryHom f) : IsIso f :=
  ⟨⟨U.dagger f, h.1, h.2⟩⟩

theorem IsUnitaryHom.tensor {f : X ⟶ Y} {g : X' ⟶ Y'} (h : U.IsUnitaryHom f)
    (h' : U.IsUnitaryHom g) : U.IsUnitaryHom (f ⊗ₘ g) := by
  constructor <;> rw [U.dagger_tensorHom, tensorHom_comp_tensorHom]
  · rw [h.1, h'.1, id_tensorHom_id]
  · rw [h.2, h'.2, id_tensorHom_id]

theorem isUnitaryHom_id (X : C) : U.IsUnitaryHom (𝟙 X) := by
  constructor <;> simp [U.dagger_id']

theorem IsUnitaryHom.whiskerRight {f : X ⟶ Y} (h : U.IsUnitaryHom f) (Z : C) :
    U.IsUnitaryHom (f ▷ Z) := by
  simpa using h.tensor (isUnitaryHom_id Z)

theorem IsUnitaryHom.whiskerLeft {f : X ⟶ Y} (h : U.IsUnitaryHom f) (Z : C) :
    U.IsUnitaryHom (Z ◁ f) := by
  simpa using (isUnitaryHom_id Z).tensor h

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]
  (hU : U.IsPositiveDefinite)

include hU

theorem isPositiveEnd_tensor {a : X ⟶ X} {b : Y ⟶ Y} (ha : U.IsPositiveEnd a)
    (hb : U.IsPositiveEnd b) : U.IsPositiveEnd (a ⊗ₘ b) := by
  obtain ⟨s, hs, rfl⟩ := U.exists_sqrt hU ha
  obtain ⟨t, ht, rfl⟩ := U.exists_sqrt hU hb
  have := U.isIso_of_isPositiveEnd hU hs
  have := U.isIso_of_isPositiveEnd hU ht
  have h := U.isPositiveEnd_comp_dagger hU (s ⊗ₘ t) fun S f hf => by
    rwa [← Limits.zero_comp (f := s ⊗ₘ t), cancel_mono] at hf
  rwa [U.dagger_tensorHom, hs.1, ht.1, tensorHom_comp_tensorHom] at h

theorem isPositiveEnd_whiskerRight {a : X ⟶ X} (ha : U.IsPositiveEnd a) (Z : C) :
    U.IsPositiveEnd (a ▷ Z) := by
  simpa using isPositiveEnd_tensor hU ha (U.isPositiveEnd_id hU Z)

theorem isPositiveEnd_whiskerLeft {a : X ⟶ X} (ha : U.IsPositiveEnd a) (Z : C) :
    U.IsPositiveEnd (Z ◁ a) := by
  simpa using isPositiveEnd_tensor hU (U.isPositiveEnd_id hU Z) ha

/-- A positive endomorphism carried along a unitary. -/
theorem isPositiveEnd_carry {b : X ⟶ X} (hb : U.IsPositiveEnd b) {w : X ⟶ Y}
    (hw : U.IsUnitaryHom w) : U.IsPositiveEnd (U.dagger w ≫ b ≫ w) := by
  have := hw.dagger.isIso
  simpa [U.dagger_dagger] using U.isPositiveEnd_conj hU hb (U.dagger w)

end Tensor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [IsFusionCategory ℂ D]
  {UC : MonoidalUnitaryStructure C} {UD : MonoidalUnitaryStructure D}
  (hC : UC.IsPositiveDefinite) (hD : UD.IsPositiveDefinite)

include hC hD

/-- A linear functor is isomorphic to one that preserves the daggers. -/
theorem exists_iso_dagger_preserving (F : C ⥤ D) [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (_ : F ≅ G),
      ∀ {X Y : C} (f : X ⟶ Y), G.map (UC.dagger f) = UD.dagger (G.map f) := by
  classical
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  cases nonempty_fintype (SimpleClass C)
  choose n u l hl hn hsum using fun (X : C) (s : SimpleClass C) =>
    UC.exists_eigenBasis hC (X := X) (a := 𝟙 X) s.rep (UC.dagger_id' X)
  have hid : ∀ X, ∑ s, ∑ i, UC.dagger (u X s i) ≫ u X s i = 𝟙 X := fun X => by
    refine hom_ext_simple fun S _ g => ?_
    obtain ⟨e⟩ := SimpleClass.rep_mk S
    rw [Category.comp_id, ← cancel_epi e.hom, Preadditive.comp_sum, Preadditive.comp_sum,
      Finset.sum_eq_single (SimpleClass.mk S)]
    · rw [Preadditive.comp_sum, Preadditive.comp_sum]
      conv_rhs => rw [← hsum X (SimpleClass.mk S) (e.hom ≫ g)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Category.assoc, ← Category.assoc, UC.homInner_smul_id, Linear.smul_comp,
        Category.id_comp]
    · intro t _ ht
      rw [Preadditive.comp_sum, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
      rw [← Category.assoc, ← Category.assoc, (isSplittingFamily_simpleRep ℂ (C := C)).eq_zero _ _
        (Ne.symm ht) ((e.hom ≫ g) ≫ UC.dagger (u X t i)), Limits.zero_comp]
    · simp
  let a (X : C) (s : SimpleClass C) (i : Fin (n X s)) : F.obj X ⟶ F.obj s.rep :=
    F.map (UC.dagger (u X s i))
  let P (X : C) : F.obj X ⟶ F.obj X := ∑ s, ∑ i, a X s i ≫ UD.dagger (a X s i)
  have hP : ∀ X, UD.IsPositiveEnd (P X) := fun X => by
    refine ⟨by simp only [P, UD.dagger_sum, UD.dagger_comp, UD.dagger_dagger],
      fun S _ g r hr hg => ?_⟩
    have hr' : r = ∑ s, ∑ i, UD.homInner (g ≫ a X s i) (g ≫ a X s i) := by
      have e : g ≫ P X ≫ UD.dagger g =
          (∑ s, ∑ i, UD.homInner (g ≫ a X s i) (g ≫ a X s i)) • 𝟙 S := by
        simp only [P, Finset.sum_smul, Preadditive.comp_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
        rw [← UD.homInner_smul_id, UD.dagger_comp]
        simp
      rw [hr] at e
      exact smul_left_injective ℂ (id_nonzero S) e
    have hnn : ∀ s i, 0 ≤ (UD.homInner (g ≫ a X s i) (g ≫ a X s i)).re := fun s i =>
      (UD.homCore hD S (F.obj s.rep)).re_inner_nonneg _
    rw [hr', Complex.re_sum]
    simp only [Complex.re_sum]
    obtain ⟨s, i, hsi⟩ : ∃ s i, g ≫ a X s i ≠ 0 := by
      by_contra h
      push Not at h
      apply hg
      rw [← Category.comp_id g, ← F.map_id, ← hid X]
      simp only [F.map_sum, F.map_comp, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => by
        rw [← Category.assoc, show g ≫ F.map (UC.dagger (u X s i)) = 0 from h s i,
          Limits.zero_comp]
    refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun i _ => hnn s i)
      ⟨s, Finset.mem_univ _, Finset.sum_pos' (fun i _ => hnn s i)
        ⟨i, Finset.mem_univ _, UD.re_homInner_pos hD hsi⟩⟩
  have hPF : ∀ {X Y : C} (f : X ⟶ Y),
      P Y ≫ UD.dagger (F.map f) = F.map (UC.dagger f) ≫ P X := by
    intro X Y f
    simp only [P, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    refine Finset.sum_congr rfl fun s _ => ?_
    let c (k : Fin (n X s)) (j : Fin (n Y s)) : ℂ := UC.homInner (u Y s j) (u X s k ≫ f)
    have e₁ : ∀ j, F.map f ≫ a Y s j = ∑ k, c k j • a X s k := fun j => by
      have e := congrArg UC.dagger (hsum X s (u Y s j ≫ UC.dagger f))
      rw [UC.dagger_sum, UC.dagger_comp, UC.dagger_dagger] at e
      simp only [a]
      rw [← F.map_comp, ← e, F.map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [UC.dagger_smul, F.map_smul, UC.homInner_conj]
      congr 1
      simp only [c, homInner, UC.dagger_comp, UC.dagger_dagger, Category.assoc]
    have e₂ : ∀ k, F.map (UC.dagger f) ≫ a X s k = ∑ j, (starRingEnd ℂ) (c k j) • a Y s j :=
      fun k => by
        simp only [a]
        rw [← F.map_comp, ← UC.dagger_comp, ← hsum Y s (u X s k ≫ f), UC.dagger_sum, F.map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [UC.dagger_smul, F.map_smul]
    simp only [← UD.dagger_comp, e₁, UD.dagger_sum, UD.dagger_smul, Preadditive.comp_sum,
      Linear.comp_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Category.assoc, e₂, Preadditive.sum_comp]
    simp only [Linear.smul_comp]
  choose h hh hsq using fun X => UD.exists_sqrt hD (hP X)
  have hiso : ∀ X, IsIso (h X) := fun X => UD.isIso_of_isPositiveEnd hD (hh X)
  let G : C ⥤ D :=
    { obj := F.obj
      map := fun {X Y} f => inv (h X) ≫ F.map f ≫ h Y
      map_id := fun X => by simp
      map_comp := fun f g => by simp }
  refine ⟨G, NatIso.ofComponents (fun X => asIso (h X)) fun f => by simp [G], fun {X Y} f => ?_⟩
  have hinv : UD.dagger (inv (h X)) = inv (h X) := by
    refine IsIso.eq_inv_of_hom_inv_id ?_
    have e := UD.dagger_comp (inv (h X)) (h X)
    rw [IsIso.inv_hom_id, UD.dagger_id', (hh X).1] at e
    exact e.symm
  show inv (h Y) ≫ F.map (UC.dagger f) ≫ h X = UD.dagger (inv (h X) ≫ F.map f ≫ h Y)
  rw [UD.dagger_comp, UD.dagger_comp, hinv, (hh Y).1, Category.assoc, IsIso.inv_comp_eq,
    ← cancel_mono (h X)]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hsq]
  rw [← hPF f, ← hsq Y, Category.assoc]

variable [BraidedCategory C] [BraidedCategory D]

omit hC [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C] in
/-- A full dagger-preserving braided functor has a unitary braided structure, differing from the
given one by positive endomorphisms. -/
theorem exists_unitary_coreMonoidal (G : C ⥤ D) [G.Braided] [G.Full]
    (hG : ∀ {X Y : C} (f : X ⟶ Y), G.map (UC.dagger f) = UD.dagger (G.map f))
    (hCβ : ∀ X Y, UC.dagger (β_ X Y).hom = (β_ X Y).inv)
    (hDβ : ∀ X Y, UD.dagger (β_ X Y).hom = (β_ X Y).inv) :
    ∃ K : G.CoreMonoidal,
      (∀ X Y : C, UD.dagger (K.μIso X Y).hom = (K.μIso X Y).inv) ∧
      UD.dagger K.εIso.hom = K.εIso.inv ∧
      (∀ X Y : C, (K.μIso X Y).hom ≫ G.map (β_ X Y).hom =
        (β_ (G.obj X) (G.obj Y)).hom ≫ (K.μIso Y X).hom) ∧
      (∀ X Y : C, ∃ T, UD.IsPositiveEnd T ∧ (K.μIso X Y).hom ≫ T = μ G X Y) ∧
      ∃ T, UD.IsPositiveEnd T ∧ K.εIso.hom ≫ T = ε G := by
  have hGU : ∀ {X Y : C} (f : X ≅ Y), UC.dagger f.hom = f.inv → UD.IsUnitaryHom (G.map f.hom) :=
    fun f hf => by constructor <;> simp [← hG, hf, ← G.map_comp]
  choose w T hw hT hwT using fun X Y => UD.exists_polar hD (μ G X Y)
  obtain ⟨w₀, T₀, hw₀, hT₀, hwT₀⟩ := UD.exists_polar hD (ε G)
  have nl : ∀ {X Y : C} (f : X ⟶ Y) (Z : C), w X Z ≫ G.map (f ▷ Z) = G.map f ▷ G.obj Z ≫ w Y Z ∧
      T X Z ≫ G.map (f ▷ Z) = G.map (f ▷ Z) ≫ T Y Z := fun f Z =>
    UD.polar_natural hD (hw _ _) (hT _ _) (hw _ _) (hT _ _)
      (by rw [hwT, hwT, μ_natural_left])
      (by rw [hwT, hwT, ← hG, UC.dagger_whiskerRight, UD.dagger_whiskerRight, ← hG,
        μ_natural_left])
  have nr : ∀ (Z : C) {X Y : C} (f : X ⟶ Y), w Z X ≫ G.map (Z ◁ f) = G.obj Z ◁ G.map f ≫ w Z Y ∧
      T Z X ≫ G.map (Z ◁ f) = G.map (Z ◁ f) ≫ T Z Y := fun Z {X Y} f =>
    UD.polar_natural hD (hw _ _) (hT _ _) (hw _ _) (hT _ _)
      (by rw [hwT, hwT, μ_natural_right])
      (by rw [hwT, hwT, ← hG, UC.dagger_whiskerLeft, UD.dagger_whiskerLeft, ← hG,
        μ_natural_right])
  have pl : ∀ {X : C} (t : X ⟶ X) (Z : C), UD.IsPositiveEnd (G.map t) →
      UD.IsPositiveEnd (G.map (t ▷ Z)) := fun {X} t Z ht => by
    have e : G.map (t ▷ Z) = UD.dagger (w X Z) ≫ (G.map t ▷ G.obj Z) ≫ w X Z := by
      rw [← (nl t Z).1, ← Category.assoc, (hw X Z).2, Category.id_comp]
    rw [e]
    exact isPositiveEnd_carry hD (isPositiveEnd_whiskerRight hD ht _) (hw X Z)
  have pr : ∀ {X : C} (Z : C) (t : X ⟶ X), UD.IsPositiveEnd (G.map t) →
      UD.IsPositiveEnd (G.map (Z ◁ t)) := fun {X} Z t ht => by
    have e : G.map (Z ◁ t) = UD.dagger (w Z X) ≫ (G.obj Z ◁ G.map t) ≫ w Z X := by
      rw [← (nr Z t).1, ← Category.assoc, (hw Z X).2, Category.id_comp]
    rw [e]
    exact isPositiveEnd_carry hD (isPositiveEnd_whiskerLeft hD ht _) (hw Z X)
  obtain ⟨t₀, ht₀⟩ := G.map_surjective T₀
  subst ht₀
  have hlu : ∀ X, (λ_ (G.obj X)).hom = w₀ ▷ G.obj X ≫ w (𝟙_ C) X ≫ G.map (λ_ X).hom := by
    intro X
    have hl := hGU (λ_ X) (UC.dagger_leftUnitor X)
    have hc : G.map (t₀ ▷ X) ≫ T (𝟙_ C) X = T (𝟙_ C) X ≫ G.map (t₀ ▷ X) := ((nl t₀ X).2).symm
    have hp := isPositiveEnd_carry hD
      (UD.isPositiveEnd_comp hD (pl t₀ X hT₀) (hT _ _) hc) hl
    refine ((UD.polar_unique hD ((hw₀.whiskerRight _).comp ((hw _ _).comp hl)) hp
      ⟨?_, ?_⟩ (UD.isPositiveEnd_id hD _) ?_).1).symm
    · rw [UD.dagger_leftUnitor, Iso.hom_inv_id]
    · rw [UD.dagger_leftUnitor, Iso.inv_hom_id]
    · rw [Category.comp_id, Functor.LaxMonoidal.left_unitality G X, ← hwT, ← hwT₀,
        comp_whiskerRight]
      simp only [Category.assoc]
      rw [← reassoc_of% (nl t₀ X).1, reassoc_of% hl.1]
  have hru : ∀ X, (ρ_ (G.obj X)).hom = G.obj X ◁ w₀ ≫ w X (𝟙_ C) ≫ G.map (ρ_ X).hom := by
    intro X
    have hl := hGU (ρ_ X) (UC.dagger_rightUnitor X)
    have hc : G.map (X ◁ t₀) ≫ T X (𝟙_ C) = T X (𝟙_ C) ≫ G.map (X ◁ t₀) := ((nr X t₀).2).symm
    have hp := isPositiveEnd_carry hD
      (UD.isPositiveEnd_comp hD (pr X t₀ hT₀) (hT _ _) hc) hl
    refine ((UD.polar_unique hD ((hw₀.whiskerLeft _).comp ((hw _ _).comp hl)) hp
      ⟨?_, ?_⟩ (UD.isPositiveEnd_id hD _) ?_).1).symm
    · rw [UD.dagger_rightUnitor, Iso.hom_inv_id]
    · rw [UD.dagger_rightUnitor, Iso.inv_hom_id]
    · rw [Category.comp_id, Functor.LaxMonoidal.right_unitality G X, ← hwT, ← hwT₀,
        MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]
      rw [← reassoc_of% (nr X t₀).1, reassoc_of% hl.1]
  have hassoc : ∀ X Y Z, w X Y ▷ G.obj Z ≫ w (X ⊗ Y) Z ≫ G.map (α_ X Y Z).hom =
      (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom ≫ G.obj X ◁ w Y Z ≫ w X (Y ⊗ Z) := by
    intro X Y Z
    obtain ⟨t, ht⟩ := G.map_surjective (T X Y)
    obtain ⟨t', ht'⟩ := G.map_surjective (T Y Z)
    have ha := hGU (α_ X Y Z) (UC.dagger_associator X Y Z)
    have ha' : UD.IsUnitaryHom (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom := by
      constructor <;> simp [UD.dagger_associator]
    refine (UD.polar_unique hD
      (((hw X Y).whiskerRight _).comp ((hw _ _).comp ha))
      (isPositiveEnd_carry hD (UD.isPositiveEnd_comp hD (pl t Z (ht ▸ hT X Y)) (hT _ _)
        ((nl t Z).2).symm) ha)
      (ha'.comp (((hw Y Z).whiskerLeft _).comp (hw _ _)))
      (UD.isPositiveEnd_comp hD (pr X t' (ht' ▸ hT Y Z)) (hT _ _) ((nr X t').2).symm) ?_).1
    have e := Functor.LaxMonoidal.associativity G X Y Z
    rw [← hwT X Y, ← hwT Y Z, ← hwT (X ⊗ Y) Z, ← hwT X (Y ⊗ Z), ← ht, ← ht', comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp] at e
    simp only [Category.assoc] at e ⊢
    rw [← reassoc_of% (nl t Z).1, ← reassoc_of% (nr X t').1] at e
    rw [reassoc_of% ha.1]
    exact e
  have hbr : ∀ X Y, w X Y ≫ G.map (β_ X Y).hom = (β_ (G.obj X) (G.obj Y)).hom ≫ w Y X := by
    intro X Y
    have hb := hGU (β_ X Y) (hCβ X Y)
    have hb' : UD.IsUnitaryHom (β_ (G.obj X) (G.obj Y)).hom := by constructor <;> simp [hDβ]
    refine (UD.polar_unique hD ((hw X Y).comp hb) (isPositiveEnd_carry hD (hT X Y) hb)
      (hb'.comp (hw Y X)) (hT Y X) ?_).1
    simp only [Category.assoc]
    rw [reassoc_of% hb.1, ← Category.assoc, hwT, hwT]
    exact Functor.LaxBraided.braided X Y
  let K : G.CoreMonoidal :=
    { εIso := ⟨w₀, UD.dagger w₀, hw₀.1, hw₀.2⟩
      μIso := fun X Y => ⟨w X Y, UD.dagger (w X Y), (hw X Y).1, (hw X Y).2⟩
      μIso_hom_natural_left := fun f Z => (nl f Z).1.symm
      μIso_hom_natural_right := fun Z f => (nr Z f).1.symm
      associativity := hassoc
      left_unitality := hlu
      right_unitality := hru }
  exact ⟨K, fun X Y => rfl, rfl, hbr, fun X Y => ⟨_, hT X Y, hwT X Y⟩, _, hT₀, hwT₀⟩

variable {B : Type u₃} [Category.{v₃} B] [MonoidalCategory B]

/-- A braided linear equivalence carrying one unitary embedding of `B` to another may be replaced
by a unitary one, carrying the embeddings to each other by unitaries. -/
theorem exists_unitary_braidedEquivalenceUnder
    (hCβ : ∀ X Y, UC.dagger (β_ X Y).hom = (β_ X Y).inv)
    (hDβ : ∀ X Y, UD.dagger (β_ X Y).hom = (β_ X Y).inv)
    (dB : ∀ {X Y : B}, (X ⟶ Y) → (Y ⟶ X)) {ι : B ⥤ C} {ι' : B ⥤ D} [ι.Monoidal] [ι.Full]
    [ι'.Monoidal]
    (hι : ∀ {X Y : B} (f : X ⟶ Y), ι.map (dB f) = UC.dagger (ι.map f))
    (hιμ : ∀ X Y, UC.dagger (μ ι X Y) = δ ι X Y) (hιε : UC.dagger (ε ι) = η ι)
    (hι' : ∀ {X Y : B} (f : X ⟶ Y), ι'.map (dB f) = UD.dagger (ι'.map f))
    (hι'μ : ∀ X Y, UD.dagger (μ ι' X Y) = δ ι' X Y) (hι'ε : UD.dagger (ε ι') = η ι')
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence] (i : ι ⋙ F ≅ ι')
    [NatTrans.IsMonoidal i.hom] :
    ∃ (G : C ⥤ D) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear ℂ) (_ : G.IsEquivalence)
      (j : ι ⋙ G ≅ ι'), NatTrans.IsMonoidal j.hom ∧
        (∀ {X Y : C} (f : X ⟶ Y), G.map (UC.dagger f) = UD.dagger (G.map f)) ∧
        (∀ X Y, UD.dagger (μ G X Y) = δ G X Y) ∧ UD.dagger (ε G) = η G ∧
        ∀ X, UD.IsUnitaryHom (j.hom.app X) := by
  obtain ⟨G, e, hG⟩ := exists_iso_dagger_preserving hC hD F
  have : G.IsEquivalence := Functor.isEquivalence_of_iso e
  have : G.Additive := Functor.additive_of_iso e
  have hGl : G.Linear ℂ := ⟨fun {X Y} f r => by
    rw [← cancel_epi (e.hom.app X), Linear.comp_smul, ← e.hom.naturality, ← e.hom.naturality,
      F.map_smul, Linear.smul_comp]⟩
  let _ : G.Monoidal := Functor.Monoidal.transport e
  have he : NatTrans.IsMonoidal e.hom := Functor.Monoidal.natTransIsMonoidal_of_transport e
  let _ : G.Braided :=
    { braided := fun X Y => by
        rw [Functor.Monoidal.transport_μ, Functor.Monoidal.transport_μ]
        simp only [Category.assoc]
        rw [← e.hom.naturality, reassoc_of% (Functor.LaxBraided.braided (F := F) X Y),
          ← reassoc_of% BraidedCategory.braiding_naturality] }
  have hm : NatTrans.IsMonoidal (Functor.isoWhiskerLeft ι e).inv := by
    simp only [Functor.isoWhiskerLeft_inv]
    infer_instance
  let i' : ι ⋙ G ≅ ι' := (Functor.isoWhiskerLeft ι e).symm ≪≫ i
  have hi' : NatTrans.IsMonoidal i'.hom := by
    simp only [i', Iso.trans_hom, Iso.symm_hom]
    infer_instance
  obtain ⟨K, hKμ, hKε, hKβ, hKT, T₀, hT₀, hKT₀⟩ :=
    exists_unitary_coreMonoidal hD G hG hCβ hDβ
  choose T hT hKT using hKT
  choose v p hv hp hvp using fun X => UD.exists_polar hD (i'.hom.app X)
  have nat : ∀ {X Y : B} (f : X ⟶ Y), v X ≫ ι'.map f = G.map (ι.map f) ≫ v Y ∧
      p X ≫ ι'.map f = ι'.map f ≫ p Y := fun {X Y} f =>
    UD.polar_natural hD (hv X) (hp X) (hv Y) (hp Y)
      (by rw [hvp, hvp]; exact (i'.hom.naturality f).symm)
      (by
        rw [hvp, hvp, ← hι', ← hG, ← hι]
        exact (i'.hom.naturality (dB f)).symm)
  have move : ∀ {X : B} {Z Z' : D} (w : Z ⟶ Z') (hw : UD.IsUnitaryHom w) (T : Z' ⟶ Z')
      (_ : UD.IsPositiveEnd T) (q : Z' ⟶ G.obj (ι.obj X)) (_ : UD.IsUnitaryHom q),
      ∃ P : ι'.obj X ⟶ ι'.obj X, UD.IsPositiveEnd P ∧
        (w ≫ T ≫ q) ≫ v X ≫ p X = (w ≫ q ≫ v X) ≫ P := by
    intro X Z Z' w hw T hT q hq
    obtain ⟨c, hc⟩ := G.map_surjective (UD.dagger q ≫ T ≫ q)
    obtain ⟨b, rfl⟩ := ι.map_surjective c
    have hb : ι'.map b = UD.dagger (v X) ≫ G.map (ι.map b) ≫ v X := by
      rw [← (nat b).1, ← Category.assoc, (hv X).2, Category.id_comp]
    refine ⟨ι'.map b ≫ p X, UD.isPositiveEnd_comp hD ?_ (hp X) (nat b).2.symm, ?_⟩
    · rw [hb]
      exact isPositiveEnd_carry hD (by rw [hc]; exact isPositiveEnd_carry hD hT hq) (hv X)
    · simp only [Category.assoc]
      rw [reassoc_of% (nat b).1, hc]
      simp only [Category.assoc]
      rw [reassoc_of% hq.1]
  have hιu : ∀ X Y, UD.IsUnitaryHom (G.map (μ ι X Y)) := fun X Y => by
    constructor <;> simp [← hG, hιμ, ← G.map_comp]
  have hιu₀ : UD.IsUnitaryHom (G.map (ε ι)) := by
    constructor <;> simp [← hG, hιε, ← G.map_comp]
  have htensor : ∀ X Y, ((K.μIso (ι.obj X) (ι.obj Y)).hom ≫ G.map (μ ι X Y)) ≫ v (X ⊗ Y) =
      (v X ⊗ₘ v Y) ≫ μ ι' X Y := by
    intro X Y
    have hk : UD.IsUnitaryHom (K.μIso (ι.obj X) (ι.obj Y)).hom := by
      constructor <;> simp [hKμ]
    have hμ' : UD.IsUnitaryHom (μ ι' X Y) := by constructor <;> simp [hι'μ]
    obtain ⟨P, hP, hP'⟩ := move _ hk (T (ι.obj X) (ι.obj Y)) (hT _ _) _ (hιu X Y)
    rw [Category.assoc]
    refine (UD.polar_unique hD (hk.comp ((hιu X Y).comp (hv _))) hP
      (((hv X).tensor (hv Y)).comp hμ')
      (isPositiveEnd_carry hD (isPositiveEnd_tensor hD (hp X) (hp Y)) hμ') ?_).1
    rw [← hP', reassoc_of% hKT, hvp]
    simp only [Category.assoc]
    rw [reassoc_of% hμ'.1, tensorHom_comp_tensorHom_assoc, hvp, hvp]
    have h := NatTrans.IsMonoidal.tensor (τ := i'.hom) X Y
    simpa using h
  have hunit : (K.εIso.hom ≫ G.map (ε ι)) ≫ v (𝟙_ B) = ε ι' := by
    have hk : UD.IsUnitaryHom K.εIso.hom := by constructor <;> simp [hKε]
    have hε' : UD.IsUnitaryHom (ε ι') := by constructor <;> simp [hι'ε]
    obtain ⟨P, hP, hP'⟩ := move _ hk T₀ hT₀ _ hιu₀
    rw [Category.assoc]
    refine (UD.polar_unique hD (hk.comp (hιu₀.comp (hv _))) hP hε'
      (UD.isPositiveEnd_id hD _) ?_).1
    rw [← hP', reassoc_of% hKT₀, hvp, Category.comp_id]
    have h := NatTrans.IsMonoidal.unit (τ := i'.hom)
    simpa using h
  let M : G.Monoidal := K.toMonoidal
  let Br : G.Braided :=
    { toMonoidal := M
      braided := fun X Y => hKβ X Y }
  let j : ι ⋙ G ≅ ι' := NatIso.ofComponents (fun X => @asIso _ _ _ _ (v X) (hv X).isIso)
    fun f => (nat f).1.symm
  exact ⟨G, Br, inferInstance, hGl, inferInstance, j,
    { unit := hunit, tensor := htensor }, hG, hKμ, hKε, hv⟩

end MonoidalUnitaryStructure

end Canon
