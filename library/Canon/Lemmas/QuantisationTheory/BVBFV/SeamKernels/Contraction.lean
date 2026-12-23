/-
Filling the last arguments of a form on a product with vectors of the second factor.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.State.BlockWedge
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# Products with forms on a product, contracted with vectors of the second factor

A form on `E × F` with vectors of `F` put in its last arguments is a form on `E`.  This operation
commutes with products by forms pulled back from `E`.  Applied twice, it turns a product of forms
on `E × F₁` and `E × F₂` into the product of the two contracted forms.

## Main definitions

* `QuantisationTheory.BVBFV.secondSlot`: the contracted form.

## Main results

* `QuantisationTheory.BVBFV.wedgeAt_fst_secondSlot`
* `QuantisationTheory.BVBFV.wedgeAt_pair_secondSlot`

This file contains lemmas and auxiliary definitions only.
-/

open Module Manifold Manifold.WedgeAlgebra Function
open _root_.BVBFV (HomForm degreeSum wedgeValue wedgeForm wedgeForm_apply wedgeForm_append
  wedgeValue_map_comp wedgeValue_of_degree_ne degreeSum_append degreeSum_map_compContinuousLinearMap
  wedgeValue_congr_cast wedgeValue_singleton_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p q r : ℕ}

/-- Vectors of the first factor followed by vectors of the second, in the product. -/
def pairFrame (v : Fin q → E) (w : Fin r → F) : Fin (q + r) → E × F :=
  Fin.append (fun i => (v i, (0 : F))) fun j => ((0 : E), w j)

/-- A form on `E × F` with the vectors `w` in its last arguments, as a form on `E`. -/
def secondSlot (ω : (E × F) [⋀^Fin (q + r)]→L[ℝ] ℝ) (w : Fin r → F) : E [⋀^Fin q]→L[ℝ] ℝ :=
  (_root_.BVBFV.frameContraction (fun j => ((0 : E), w j)) ω).compContinuousLinearMap
    (ContinuousLinearMap.inl ℝ E F)

/-- The value of the contracted form. -/
theorem secondSlot_apply (ω : (E × F) [⋀^Fin (q + r)]→L[ℝ] ℝ) (w : Fin r → F) (v : Fin q → E) :
    secondSlot ω w v = ω (pairFrame v w) :=
  rfl

/-- Pairs transformed factor by factor. -/
theorem map_pairFrame {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (A : E →L[ℝ] E') (B : F →L[ℝ] F') (v : Fin q → E)
    (w : Fin r → F) :
    (A.prodMap B) ∘ pairFrame v w = pairFrame (A ∘ v) (B ∘ w) := by
  funext a
  induction a using Fin.addCases with
  | left j => simp [pairFrame]
  | right j => simp [pairFrame]

/-- The contraction is natural in both factors. -/
theorem secondSlot_compContinuousLinearMap {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ω : (E' × F') [⋀^Fin (q + r)]→L[ℝ] ℝ) (A : E →L[ℝ] E') (B : F →L[ℝ] F') (w : Fin r → F) :
    secondSlot (ω.compContinuousLinearMap (A.prodMap B)) w =
      (secondSlot ω (B ∘ w)).compContinuousLinearMap A := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [secondSlot_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, secondSlot_apply, map_pairFrame]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The selection of vectors of a pair that keeps all of those of the second factor, as a pair. -/
theorem exists_perm_pairFrame (v : Fin (p + q) → E) (w : Fin r → F)
    (σ : Fin (q + r) → Fin (p + q + r)) (hσ : Injective σ)
    (hw : ∀ j, ∃ i, σ i = Fin.natAdd (p + q) j) :
    ∃ (π : Equiv.Perm (Fin (q + r))) (x : Fin q → E),
      pairFrame v w ∘ σ ∘ π = pairFrame x w := by
  choose g hg using hw
  have hginj : Injective g := fun a b h =>
    Fin.natAdd_injective _ _ ((hg a).symm.trans ((congrArg σ h).trans (hg b)))
  have hcard : (Finset.univ.image g)ᶜ.card = q := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hginj]
    simp
  set h : Fin q ↪o Fin (q + r) := (Finset.univ.image g)ᶜ.orderEmbOfFin hcard
  have hmem : ∀ i, h i ∉ Finset.univ.image g := fun i =>
    Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ hcard i)
  have hbij : Bijective (Fin.append (⇑h) g) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
    intro a b hab
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j => simp only [Fin.append_left] at hab; rw [h.injective hab]
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at hab
        exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hab.symm⟩) (hmem i)
    | right i =>
      induction b using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at hab
        exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hab⟩) (hmem j)
      | right j => simp only [Fin.append_right] at hab; rw [hginj hab]
  refine ⟨Equiv.ofBijective _ hbij, fun i => (pairFrame v w (σ (h i))).1, funext fun a => ?_⟩
  induction a using Fin.addCases with
  | left i =>
    obtain ⟨s, hs⟩ : ∃ s : Fin (p + q), σ (h i) = Fin.castAdd r s := by
      rcases Nat.lt_or_ge (σ (h i)).val (p + q) with hlt | hge
      · exact ⟨⟨_, hlt⟩, rfl⟩
      · exfalso
        obtain ⟨j, hj⟩ : ∃ j : Fin r, σ (h i) = Fin.natAdd (p + q) j :=
          ⟨⟨(σ (h i)).val - (p + q), by omega⟩, Fin.ext (by simp; omega)⟩
        exact hmem i (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hσ ((hg j).trans hj.symm)⟩)
    simp [pairFrame, hs]
  | right j => simp [pairFrame, hg]

/-- **Products with forms of the first factor commute with the contraction**, on the standard
vectors of a power of the line. -/
theorem wedgeAt_fst_secondSlot_basis (α : E [⋀^Fin p]→L[ℝ] ℝ)
    (ω : (E × (Fin r → ℝ)) [⋀^Fin (q + r)]→L[ℝ] ℝ) (v : Fin (p + q) → E) :
    wedgeAt (α.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E (Fin r → ℝ))) ω
        (pairFrame v (fun j => Pi.single j (1 : ℝ)) ∘ Fin.cast (Nat.add_assoc p q r).symm) =
      wedgeAt α (secondSlot ω fun j => Pi.single j (1 : ℝ)) v := by
  classical
  set e : Fin r → Fin r → ℝ := fun j => Pi.single j (1 : ℝ)
  set fst := ContinuousLinearMap.fst ℝ E (Fin r → ℝ)
  set snd := ContinuousLinearMap.snd ℝ E (Fin r → ℝ)
  set δ := AngularForm.detForm (Pi.basisFun ℝ (Fin r))
  have hδ : δ e = 1 := by
    rw [AngularForm.detForm_apply, show e = ⇑(Pi.basisFun ℝ (Fin r)) from
      funext fun i => (Pi.basisFun_apply ℝ (Fin r) i).symm, Basis.det_self]
  set ω' : (E × (Fin r → ℝ)) [⋀^Fin (q + r)]→L[ℝ] ℝ :=
    wedgeAt ((secondSlot ω e).compContinuousLinearMap fst) (δ.compContinuousLinearMap snd)
  have hframe : ∀ x : Fin q → E, ω' (pairFrame x e) = ω (pairFrame x e) := fun x => by
    refine (wedgeAt_fst_snd (secondSlot ω e) δ x e).trans ?_
    rw [hδ, mul_one, secondSlot_apply]
  set u := pairFrame v e ∘ Fin.cast (Nat.add_assoc p q r).symm
  have heq : wedgeAt (α.compContinuousLinearMap fst) ω u =
      wedgeAt (α.compContinuousLinearMap fst) ω' u := by
    rw [wedgeAt_apply, wedgeAt_apply, altSum, altSum]
    refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
    by_cases hw : ∀ j, ∃ i, σ (Fin.natAdd p i) =
        Fin.cast (Nat.add_assoc p q r) (Fin.natAdd (p + q) j)
    · refine congrArg (α.compContinuousLinearMap fst _ * ·) ?_
      obtain ⟨π, x, hx⟩ := exists_perm_pairFrame v e
        (fun i => Fin.cast (Nat.add_assoc p q r).symm (σ (Fin.natAdd p i)))
        ((Fin.cast_injective _).comp (σ.injective.comp (Fin.natAdd_injective _ _)))
        fun j => by
          obtain ⟨i, hi⟩ := hw j
          exact ⟨i, by simp [hi]⟩
      have hy : (u ∘ ⇑σ) ∘ Fin.natAdd p = pairFrame x e ∘ ⇑π.symm := by
        funext i
        have := congrFun hx (π.symm i)
        simpa [u] using this
      rw [hy]
      have hperm : ∀ β : (E × (Fin r → ℝ)) [⋀^Fin (q + r)]→L[ℝ] ℝ,
          β (pairFrame x e ∘ ⇑π.symm) = (Equiv.Perm.sign π.symm : ℤ) • β (pairFrame x e) :=
        fun β => β.toAlternatingMap.map_perm _ π.symm
      rw [hperm ω, hperm ω', hframe]
    · push Not at hw
      obtain ⟨j, hj⟩ := hw
      obtain ⟨a, ha⟩ := σ.surjective (Fin.cast (Nat.add_assoc p q r) (Fin.natAdd (p + q) j))
      obtain ⟨i, rfl⟩ : ∃ i : Fin p, a = Fin.castAdd (q + r) i := by
        induction a using Fin.addCases with
        | left i => exact ⟨i, rfl⟩
        | right i => exact absurd ha (hj i)
      have h0 : (α.compContinuousLinearMap fst) ((u ∘ ⇑σ) ∘ Fin.castAdd (q + r)) = 0 := by
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
        refine α.map_coord_zero i ?_
        simp [u, ha, fst, pairFrame]
      rw [h0, zero_mul, zero_mul]
  rw [heq]
  have hassoc := wedgeAt_assoc (α.compContinuousLinearMap fst)
    ((secondSlot ω e).compContinuousLinearMap fst) (δ.compContinuousLinearMap snd)
    (pairFrame v e)
  refine hassoc.symm.trans ?_
  rw [wedgeAt_compContinuousLinearMap]
  refine (wedgeAt_fst_snd (wedgeAt α (secondSlot ω e)) δ v e).trans ?_
  rw [hδ, mul_one]

/-- **Products with forms of the first factor commute with the contraction.** -/
theorem wedgeAt_fst_secondSlot (α : E [⋀^Fin p]→L[ℝ] ℝ) (ω : (E × F) [⋀^Fin (q + r)]→L[ℝ] ℝ)
    (v : Fin (p + q) → E) (w : Fin r → F) :
    wedgeAt (α.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F)) ω
        (pairFrame v w ∘ Fin.cast (Nat.add_assoc p q r).symm) =
      wedgeAt α (secondSlot ω w) v := by
  set L : (Fin r → ℝ) →L[ℝ] F :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ w)
  set e : Fin r → Fin r → ℝ := fun j => Pi.single j (1 : ℝ)
  have hL : ⇑L ∘ e = w := funext fun j => by
    simp [L, e, Fintype.linearCombination_apply_single]
  set A := (ContinuousLinearMap.id ℝ E).prodMap L
  have hframe : A ∘ pairFrame v e = pairFrame v w := by
    rw [map_pairFrame, hL]
    rfl
  have hfst : (ContinuousLinearMap.fst ℝ E F).comp A = ContinuousLinearMap.fst ℝ E (Fin r → ℝ) :=
    rfl
  rw [← hframe, Function.comp_assoc, ← ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ← wedgeAt_compContinuousLinearMap]
  refine (wedgeAt_fst_secondSlot_basis α (ω.compContinuousLinearMap A) v).trans
    (congrArg (fun β => wedgeAt α β v) ?_)
  rw [secondSlot_compContinuousLinearMap, hL]
  rfl

/-- **Products of lists commute with the contraction.** -/
theorem wedgeValue_map_fst_append (l : List (HomForm E)) (l' : List (HomForm (E × F)))
    (hl : degreeSum l + q = p) (v : Fin p → E) (w : Fin r → F) :
    wedgeValue (l.map (·.comp (ContinuousLinearMap.fst ℝ E F)) ++ l') (pairFrame v w) =
      wedgeValue (l ++ [⟨q, secondSlot (wedgeForm (q + r) l') w⟩]) v := by
  subst hl
  have hmap : degreeSum (l.map (·.comp (ContinuousLinearMap.fst ℝ E F))) = degreeSum l :=
    degreeSum_map_compContinuousLinearMap _ _
  by_cases hl' : degreeSum l' = q + r
  · have hsingle : wedgeForm q [(⟨q, secondSlot (wedgeForm (q + r) l') w⟩ : HomForm E)] =
        secondSlot (wedgeForm (q + r) l') w := ContinuousAlternatingMap.ext fun x => by
      rw [wedgeForm_apply, wedgeValue_singleton_apply]
    have hfst : wedgeForm (degreeSum l) (l.map (·.comp (ContinuousLinearMap.fst ℝ E F))) =
        (wedgeForm (degreeSum l) l).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F) :=
      ContinuousAlternatingMap.ext fun x => by
        rw [wedgeForm_apply, wedgeValue_map_comp, ← wedgeForm_apply]
        rfl
    rw [wedgeValue_congr_cast _ (Nat.add_assoc (degreeSum l) q r).symm, ← wedgeForm_apply,
      ← wedgeForm_apply, wedgeForm_append _ _ hmap hl',
      wedgeForm_append _ _ rfl (by simp [degreeSum]), hsingle, hfst]
    exact wedgeAt_fst_secondSlot _ _ _ _
  · have h0 : wedgeForm (q + r) l' = 0 := dif_neg hl'
    rw [h0, wedgeValue_of_degree_ne _ (by rw [degreeSum_append, hmap]; omega)]
    refine (_root_.BVBFV.wedgeValue_eq_zero_of_mem (q := q) ?_ _).symm
    refine List.mem_append_right _ (List.mem_singleton.2 (congrArg (Sigma.mk q) ?_))
    ext x
    simp [secondSlot]

/-- Forms on `E × F₁` and `E × F₂`, multiplied and contracted with both frames, give the product
of the contracted forms, up to a sign of the degrees. -/
theorem wedgeAt_pair_secondSlot {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {a b r₁ r₂ : ℕ}
    (ω₁ : (E × F₁) [⋀^Fin (a + r₁)]→L[ℝ] ℝ) (ω₂ : (E × F₂) [⋀^Fin (b + r₂)]→L[ℝ] ℝ)
    (v : Fin (a + b) → E) (w₁ : Fin r₁ → F₁) (w₂ : Fin r₂ → F₂) :
    wedgeAt (ω₁.compContinuousLinearMap (ContinuousLinearMap.fst ℝ (E × F₁) F₂))
        (ω₂.compContinuousLinearMap
          ((ContinuousLinearMap.fst ℝ E F₁).prodMap (ContinuousLinearMap.id ℝ F₂)))
        (pairFrame (pairFrame v w₁ ∘ Fin.cast (by omega : a + r₁ + b = a + b + r₁)) w₂ ∘
          Fin.cast (by omega : a + r₁ + (b + r₂) = a + r₁ + b + r₂)) =
      (-1) ^ (r₁ * b) * wedgeAt (secondSlot ω₁ w₁) (secondSlot ω₂ w₂) v := by
  rw [wedgeAt_fst_secondSlot, secondSlot_compContinuousLinearMap, ContinuousLinearMap.coe_id',
    Function.id_comp, wedgeAt_comm, wedgeAt_comm (secondSlot ω₁ w₁) (secondSlot ω₂ w₂)]
  have h := wedgeAt_fst_secondSlot (secondSlot ω₂ w₂) ω₁
    (v ∘ Fin.cast (Nat.add_comm b a)) w₁
  have hframe : (pairFrame v w₁ ∘ Fin.cast (by omega : a + r₁ + b = a + b + r₁)) ∘
      ⇑(finCongr (Nat.add_comm b (a + r₁))) = pairFrame (v ∘ Fin.cast (Nat.add_comm b a)) w₁ ∘
        Fin.cast (Nat.add_assoc b a r₁).symm := by
    funext i
    obtain ⟨i, rfl⟩ : ∃ j, i = Fin.cast (Nat.add_assoc b a r₁) j :=
      ⟨Fin.cast (Nat.add_assoc b a r₁).symm i, by simp⟩
    induction i using Fin.addCases with
    | left j =>
      simp only [Function.comp_apply, finCongr_apply, Fin.cast_cast]
      rw [show Fin.cast _ (Fin.castAdd r₁ j) = Fin.castAdd r₁ (Fin.cast (Nat.add_comm b a) j) from
        Fin.ext rfl]
      simp [pairFrame]
    | right j =>
      simp only [Function.comp_apply, finCongr_apply, Fin.cast_cast]
      rw [show Fin.cast _ (Fin.natAdd (b + a) j) = Fin.natAdd (a + b) j from
        Fin.ext (by simp [Nat.add_comm])]
      simp [pairFrame]
  rw [hframe, h]
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_add, show r₁ * b + a * b = (a + r₁) * b by ring]
  rfl

end QuantisationTheory.BVBFV
