/-
The Euler characteristic of quasi-affine complex algebraic sets.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexChi
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexMaps
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.LinearSection

/-!
# Quasi-affine sets

The complement of a zero set in a complex affine algebraic set is a closed set in one coordinate
more, the added one being the inverse of the polynomial.  A finite union of such complements is
handled by inclusion and exclusion on the open cover, both Euler characteristics being additive.

## Main definitions

* `SkeinStructure.Constructible.nonvanishingLocus`: points of a set where one of finitely many
  polynomials is not zero.

## Main results

* `SkeinStructure.Constructible.IsComplexAlgebraic.eulerCharacteristic_nonvanishingLocus`.
-/

open Set MvPolynomial AlgebraicTopology Topology

noncomputable section

namespace SkeinStructure.Constructible

variable {ι : Type} [Fintype ι]

/-- The points of `V` at which some member of `s` does not vanish. -/
def nonvanishingLocus (V : Set (ι × Bool → ℝ)) (s : Finset (MvPolynomial ι ℂ)) :
    Set (ι × Bool → ℝ) :=
  {x ∈ V | ∃ q ∈ s, eval (complexCoord x) q ≠ 0}

omit [Fintype ι] in
/-- The value of a complex polynomial is rational in the real coordinates. -/
theorem isRationalOn_eval_complexCoord (q : MvPolynomial ι ℂ) (X : Set (ι × Bool → ℝ)) :
    IsRationalOn (fun x => MvPolynomial.eval (complexCoord x) q) X :=
  IsRationalOn.eval (fun i => IsRationalOn.coord X (i, false) (i, true)) q

omit [Fintype ι] in
/-- A non-vanishing locus of a constructible set is constructible. -/
theorem isConstructible_nonvanishingLocus {V : Set (ι × Bool → ℝ)} (hV : IsConstructible V)
    (s : Finset (MvPolynomial ι ℂ)) : IsConstructible (nonvanishingLocus V s) := by
  have h := hV.diff (IsComplexAlgebraic.isAlgebraic
    (S := {x | ∀ q ∈ s, eval (complexCoord x) q = 0}) ⟨s, rfl⟩).isConstructible
  convert h using 1
  ext x
  simp [nonvanishingLocus]

/-- **A principal open set.** The complement of the zeros of one polynomial in a complex affine
algebraic set has the Euler characteristic with compact supports. -/
theorem IsComplexAlgebraic.eulerCharacteristic_principalOpen {V : Set (ι × Bool → ℝ)}
    (hV : IsComplexAlgebraic V) (q : MvPolynomial ι ℂ) :
    (∃ N, IsHomologyFinite ↥(nonvanishingLocus V {q}) N) ∧
      eulerCharacteristic ↥(nonvanishingLocus V {q}) = chi (nonvanishingLocus V {q}) := by
  classical
  have hVa := hV.isAlgebraic
  obtain ⟨F, rfl⟩ := hV
  set c := Fintype.card ι with hc
  let e := Fintype.equivFin ι
  let emb : ι → Fin (c + 1) := fun i => (e i).succ
  set W : Set (Fin (c + 1) × Bool → ℝ) := {y | ∀ p ∈ insert (MvPolynomial.X 0 * rename emb q - 1)
    (F.image (rename emb)), eval (complexCoord y) p = 0} with hW
  have hWc : IsComplexAlgebraic W := ⟨_, rfl⟩
  obtain ⟨⟨N, hN⟩, hχ⟩ := hWc.eulerCharacteristic_eq_chi
  let f : (ι × Bool → ℝ) → Fin (c + 1) × Bool → ℝ := fun x => realCoord
    (Fin.cons (α := fun _ => ℂ) (eval (complexCoord x) q)⁻¹ fun j => complexCoord x (e.symm j))
  let g : (Fin (c + 1) × Bool → ℝ) → ι × Bool → ℝ := fun y t => y (emb t.1, t.2)
  have hfemb : ∀ x, (complexCoord (f x)) ∘ emb = complexCoord x := fun x => by
    funext i
    simp [f, emb]
  have hgc : ∀ y, complexCoord (g y) = complexCoord y ∘ emb := fun y => rfl
  have hWmem : ∀ y, y ∈ W ↔ (complexCoord y 0 * eval (complexCoord y ∘ emb) q = 1 ∧
      ∀ p ∈ F, eval (complexCoord y ∘ emb) p = 0) := fun y => by
    simp [W, eval_rename, sub_eq_zero]
  have hfm : MapsTo f (nonvanishingLocus {x | ∀ p ∈ F, eval (complexCoord x) p = 0} {q}) W := by
    rintro x ⟨hx, p, hp, hne⟩
    rw [Finset.mem_singleton] at hp
    subst hp
    rw [hWmem, hfemb]
    exact ⟨by simp [f, inv_mul_cancel₀ hne], hx⟩
  have hgm : MapsTo g W (nonvanishingLocus {x | ∀ p ∈ F, eval (complexCoord x) p = 0} {q}) := by
    intro y hy
    rw [hWmem] at hy
    refine ⟨fun p hp => by rw [hgc]; exact hy.2 p hp, q, Finset.mem_singleton_self q, ?_⟩
    rw [hgc]
    exact fun h => by simpa [h] using hy.1
  have hgf : ∀ x, g (f x) = x := fun x => by
    rw [← realCoord_complexCoord (g (f x)), hgc, hfemb, realCoord_complexCoord]
  have hfg : ∀ y ∈ W, f (g y) = y := fun y hy => by
    rw [hWmem] at hy
    rw [← realCoord_complexCoord y]
    refine congrArg realCoord (funext fun i => Fin.cases ?_ (fun j => ?_) i)
    · rw [Fin.cons_zero, realCoord_complexCoord, hgc]
      exact inv_eq_of_mul_eq_one_left hy.1
    · rw [Fin.cons_succ, realCoord_complexCoord, hgc]
      simp [emb]
  have hfr : IsRegularOn f (nonvanishingLocus {x | ∀ p ∈ F, eval (complexCoord x) p = 0} {q}) := by
    refine isRegularOn_realCoord fun i => Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      refine (isRationalOn_eval_complexCoord q _).inv fun x hx => ?_
      obtain ⟨-, p, hp, hne⟩ := hx
      rwa [Finset.mem_singleton.1 hp] at hne
    · simp only [Fin.cons_succ]
      exact IsRationalOn.coord _ (e.symm j, false) (e.symm j, true)
  have hgr : IsRegularOn g W :=
    isRegularOn_coordMap (fun t : ι × Bool => (emb t.1, t.2)) W
  let h : ↥(nonvanishingLocus {x | ∀ p ∈ F, eval (complexCoord x) p = 0} {q}) ≃ₜ W :=
    { toFun := fun x => ⟨f x, hfm x.2⟩
      invFun := fun y => ⟨g y, hgm y.2⟩
      left_inv := fun x => Subtype.ext (hgf x)
      right_inv := fun y => Subtype.ext (hfg y y.2)
      continuous_toFun := hfr.1.domRestrict.subtype_mk _
      continuous_invFun := hgr.1.domRestrict.subtype_mk _ }
  refine ⟨⟨N, hN.of_homeomorph h.symm⟩, ?_⟩
  rw [eulerCharacteristic_eq_of_homeomorph h, hχ]
  exact (chi_eq_of_bijOn (isConstructible_nonvanishingLocus hVa.isConstructible _)
    hWc.isAlgebraic.isConstructible f g hfr hgr ⟨fun x _ => hgf x, hfg⟩ hfm hgm).symm

/-- **Quasi-affine sets.** The points of a complex affine algebraic set at which one of finitely
many polynomials is not zero have the Euler characteristic with compact supports. -/
theorem IsComplexAlgebraic.eulerCharacteristic_nonvanishingLocus {V : Set (ι × Bool → ℝ)}
    (hV : IsComplexAlgebraic V) (s : Finset (MvPolynomial ι ℂ)) :
    (∃ N, IsHomologyFinite ↥(nonvanishingLocus V s) N) ∧
      eulerCharacteristic ↥(nonvanishingLocus V s) = chi (nonvanishingLocus V s) := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · have h0 : nonvanishingLocus V ∅ = ∅ := by simp [nonvanishingLocus]
      rw [h0]
      exact ⟨⟨0, isHomologyFinite_of_isEmpty⟩, by rw [eulerCharacteristic_of_isEmpty, chi_empty]⟩
    set s' := s.erase q with hs'
    have hlt : s'.card < s.card := Finset.card_erase_lt_of_mem hq
    set A := nonvanishingLocus V {q} with hA
    set B := nonvanishingLocus V s' with hB
    have hAB : nonvanishingLocus V s = A ∪ B := by
      ext x
      simp only [nonvanishingLocus, A, B, s', mem_ofPred_eq, mem_union, Finset.mem_singleton,
        Finset.mem_erase, exists_eq_left]
      constructor
      · rintro ⟨hx, p, hp, hne⟩
        by_cases h : p = q
        · exact Or.inl ⟨hx, h ▸ hne⟩
        · exact Or.inr ⟨hx, p, ⟨h, hp⟩, hne⟩
      · rintro (⟨hx, hne⟩ | ⟨hx, p, ⟨-, hp⟩, hne⟩)
        exacts [⟨hx, q, hq, hne⟩, ⟨hx, p, hp, hne⟩]
    have hI : A ∩ B = nonvanishingLocus V (s'.image (q * ·)) := by
      ext x
      simp only [nonvanishingLocus, A, B, mem_ofPred_eq, mem_inter_iff, Finset.mem_singleton,
        exists_eq_left, Finset.exists_mem_image, map_mul, mul_ne_zero_iff]
      exact ⟨fun ⟨⟨hx, h⟩, _, p, hp, h'⟩ => ⟨hx, p, hp, h, h'⟩,
        fun ⟨hx, p, hp, h, h'⟩ => ⟨⟨hx, h⟩, hx, p, hp, h'⟩⟩
    obtain ⟨⟨NA, hNA⟩, hχA⟩ := hV.eulerCharacteristic_principalOpen q
    obtain ⟨⟨NB, hNB⟩, hχB⟩ := ih _ hlt s' rfl
    obtain ⟨⟨NI, hNI⟩, hχI⟩ := ih _ (Finset.card_image_le.trans_lt hlt) (s'.image (q * ·)) rfl
    rw [← hI] at hNI hχI
    set Y : Set (ι × Bool → ℝ) := A ∪ B with hY
    have hopen : ∀ t : Finset (MvPolynomial ι ℂ), nonvanishingLocus V t ⊆ Y →
        IsOpen {y : Y | (y : ι × Bool → ℝ) ∈ nonvanishingLocus V t} := fun t ht => by
      have h : {y : Y | (y : ι × Bool → ℝ) ∈ nonvanishingLocus V t} =
          ⋃ p ∈ t, {y : Y | eval (complexCoord (y : ι × Bool → ℝ)) p ≠ 0} := by
        ext y
        have hy : (y : ι × Bool → ℝ) ∈ V := by
          rcases y.2 with h | h
          exacts [h.1, h.1]
        simp [nonvanishingLocus, hy]
      rw [h]
      exact isOpen_biUnion fun p _ => isOpen_ne_fun
        ((MvPolynomial.continuous_eval p).comp (continuous_complexCoord.comp
          continuous_subtype_val)) continuous_const
    let eA : ↥{y : Y | (y : ι × Bool → ℝ) ∈ A} ≃ₜ A :=
      SingularHomology.subspaceHomeomorph _ subset_union_left fun _ => Iff.rfl
    let eB : ↥{y : Y | (y : ι × Bool → ℝ) ∈ B} ≃ₜ B :=
      SingularHomology.subspaceHomeomorph _ subset_union_right fun _ => Iff.rfl
    let eI : ↥({y : Y | (y : ι × Bool → ℝ) ∈ A} ∩ {y : Y | (y : ι × Bool → ℝ) ∈ B}) ≃ₜ
        ↥(A ∩ B) :=
      SingularHomology.subspaceHomeomorph _ (inter_subset_left.trans subset_union_left)
        fun _ => Iff.rfl
    have huniv : {y : Y | (y : ι × Bool → ℝ) ∈ A} ∪ {y : Y | (y : ι × Bool → ℝ) ∈ B} = univ :=
      eq_univ_of_forall fun y => y.2
    obtain ⟨M, hMA, hMB, hMI⟩ : ∃ M, NA ≤ M ∧ NB ≤ M ∧ NI ≤ M :=
      ⟨max NA (max NB NI), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    obtain ⟨h1, h2⟩ := IsHomologyFinite.union_of_isOpen (hopen {q} subset_union_left)
      (hopen s' subset_union_right) ((hNA.mono hMA).of_homeomorph eA.symm)
      ((hNB.mono hMB).of_homeomorph eB.symm) ((hNI.mono hMI).of_homeomorph eI.symm)
    rw [huniv] at h1 h2
    rw [hAB]
    refine ⟨⟨M + 1, h1.of_homeomorph (Homeomorph.Set.univ Y)⟩, ?_⟩
    rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ Y), h2,
      eulerCharacteristic_eq_of_homeomorph eA, eulerCharacteristic_eq_of_homeomorph eB,
      eulerCharacteristic_eq_of_homeomorph eI, hχA, hχB, hχI,
      ← chi_union_add_inter (isConstructible_nonvanishingLocus hV.isAlgebraic.isConstructible _)
        (isConstructible_nonvanishingLocus hV.isAlgebraic.isConstructible _), add_sub_cancel_right]

end SkeinStructure.Constructible

end
