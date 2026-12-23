import Canon.Lemmas.Soergel.TwoStrandTrefoil
import Canon.Lemmas.Soergel.Yified.BasepointSplit
import Canon.Lemmas.Soergel.Yified.Lefschetz.Defs
import Canon.Lemmas.Soergel.Yified.ReducedFinite
import Canon.Lemmas.Soergel.Yified.Reduction
import Canon.Lemmas.Soergel.Yified.TautologicalQuotient

/-!
# Reduced homology of the unknot and of the right-handed trefoil

For a braid word whose permutation is one cycle the variable of the base point is injective on
the triply graded homology over a field of characteristic zero, so the ranks at the base point
are first differences of those of the triply graded homology, and they are those of two shifted
copies of reduced homology.

## Main results

* `Soergel.finrank_basepointPiece_add`: the two differences in ranks.
* `Soergel.finrank_reducedPiece_unknot`, `Soergel.finrank_reducedPiece_trefoil`: the values.
-/

noncomputable section

namespace Soergel

namespace Internal

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {κ : Type*} [DecidableEq κ]

/-- The elements of a degree in the image of an operator of fixed degree are images of elements
of one degree. -/
theorem range_inf_eq_map (P : κ → Submodule k V) (h : DirectSum.IsInternal P) {f : V →ₗ[k] V}
    (e : κ ≃ κ) (hf : ∀ i, ∀ v ∈ P i, f v ∈ P (e i)) (i : κ) :
    LinearMap.range f ⊓ P (e i) = (P i).map f := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mpr fun v hv => ⟨⟨v, rfl⟩, hf i v hv⟩)
  rintro _ ⟨⟨w, rfl⟩, hw⟩
  exact ⟨proj P h i w, proj_mem P h i w,
    by rw [← proj_apply_of_mapsTo P h e hf, proj_of_mem P h hw]⟩

end Internal

section Ranks

open BimoduleComplex

variable {k : Type} [Field k] {n : ℕ} {M : BimoduleComplex k n}

/-- The triply graded homology is a tridegree of the homology of the Hochschild complex. -/
theorem nonempty_HHH_equiv_operatorPiece (a j b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k] ↥(OperatorHomology.piece (M.hochschildDifferential Finset.univ)
      (M.hochschildPiece Finset.univ) a j b)) := by
  obtain ⟨e⟩ := M.nonempty_HHH_equiv_piece a j b
  let d := M.hochschildDifferential Finset.univ
  let P := M.hochschildPiece Finset.univ
  let K : Submodule k (M.HochschildTotal Finset.univ) := LinearMap.ker d ⊓ P a j b
  let g : ↥K →ₗ[k] OperatorHomology d := ((LinearMap.range d).submoduleOf (LinearMap.ker d)).mkQ ∘ₗ
    Submodule.inclusion inf_le_left
  have hr : LinearMap.range g = OperatorHomology.piece d P a j b := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨⟨v.1, v.2.1⟩, v.2.2, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨⟨v.1, v.2, hv⟩, rfl⟩
  have hk : LinearMap.ker g = ((P a j (b - 1)).map d).submoduleOf K := by
    have hb := Internal.range_inf_eq_map _ (M.isInternal_hochschildPiece Finset.univ)
      (f := d) (Equiv.prodCongr (Equiv.refl ℤ)
        (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))))
      (fun _ _ hv => M.hochschildDifferential_mem_hochschildPiece Finset.univ hv) (a, j, b - 1)
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.coe_addRight,
      sub_add_cancel] at hb
    ext v
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun h => ?_, fun h => ?_⟩
    · exact hb.le ⟨h, v.2.2⟩
    · exact (hb.ge h).1
  exact ⟨e.trans ((Submodule.quotEquivOfEq _ _ hk.symm).trans
    (g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr)))⟩

variable [CharZero k]

/-- The part of a tridegree at the base point of all the variables is the image of that of the
homology of Hochschild cohomology, when the base point variable is injective on both. -/
theorem map_operatorPiece_eq_basepointPiece_univ {σ : Equiv.Perm (Fin n)}
    (T : TwistedAction M σ) (t : DiagonalTranslation M) (r : Fin n) (a j b : ℤ) :
    (OperatorHomology.piece (M.hochschildDifferential Finset.univ)
        (M.hochschildPiece Finset.univ) a j b).map
      (OperatorHomology.map (E := TwistedAction.basepointD M Finset.univ r)
        (LinearMap.range (TwistedAction.hochschildX M Finset.univ r)).mkQ rfl) =
      M.basepointPiece Finset.univ r a j b := by
  let d := M.hochschildDifferential Finset.univ
  let X := TwistedAction.hochschildX M Finset.univ r
  have hX : Commute d X := (TwistedAction.commute_X_hochschildD M Finset.univ r).symm
  have hdd : d * d = 0 :=
    (T.isTwistedAction_hochschild Finset.univ (Finset.erase_subset r Finset.univ)).d_d
  have hE : TwistedAction.basepointD M Finset.univ r ∘ₗ (LinearMap.range X).mkQ =
      (LinearMap.range X).mkQ ∘ₗ d := rfl
  let χ : OperatorHomology d →ₗ[k] M.BasepointHomology Finset.univ r :=
    OperatorHomology.map (LinearMap.range X).mkQ hE
  let P := OperatorHomology.piece d (M.hochschildPiece Finset.univ)
  have hi : Function.Injective (OperatorHomology.act X hX) :=
    t.injective_act_hochschildX Finset.univ r hX
  have hint : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2 :=
    Internal.isInternal_operatorHomology _ (M.isInternal_hochschildPiece Finset.univ) d
      (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))))
      fun _ _ hv => M.hochschildDifferential_mem_hochschildPiece Finset.univ hv
  have hχs : Function.Surjective χ :=
    OperatorHomology.map_surjective_of_exact (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _)
      hdd hE hX (t.injective_hochschildX Finset.univ r) hi
  have hmap : (P a j b).map χ = M.basepointPiece Finset.univ r a j b := by
    refine Internal.map_eq_of_surjective _ hint
      (fun p : ℤ × ℤ × ℤ => M.basepointPiece Finset.univ r p.1 p.2.1 p.2.2)
      (M.isInternal_basepointPiece Finset.univ r) χ ?_ hχs (a, j, b)
    rintro p _ ⟨v, hv, rfl⟩
    have hv0 : d v.1 = 0 := v.2
    refine ⟨⟨(LinearMap.range X).mkQ v.1, ?_⟩, ⟨v.1, hv, rfl⟩, rfl⟩
    exact LinearMap.mem_ker.mpr ((congrArg (LinearMap.range X).mkQ hv0).trans (map_zero _))
  exact hmap

/-- The rank at the base point is the first difference of the ranks of the triply graded
homology. -/
theorem finrank_basepointPiece_univ_add {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ)
    (t : DiagonalTranslation M) (r : Fin n) (a j b : ℤ) [Module.Finite k (HHH M a j b)] :
    Module.finrank k ↥(M.basepointPiece Finset.univ r a j b) +
        Module.finrank k (HHH M (a - 2) j b) =
      Module.finrank k (HHH M a j b) := by
  let d := M.hochschildDifferential Finset.univ
  let X := TwistedAction.hochschildX M Finset.univ r
  have hX : Commute d X := (TwistedAction.commute_X_hochschildD M Finset.univ r).symm
  have hdd : d * d = 0 :=
    (T.isTwistedAction_hochschild Finset.univ (Finset.erase_subset r Finset.univ)).d_d
  have hE : TwistedAction.basepointD M Finset.univ r ∘ₗ (LinearMap.range X).mkQ =
      (LinearMap.range X).mkQ ∘ₗ d := rfl
  let χ : OperatorHomology d →ₗ[k] M.BasepointHomology Finset.univ r :=
    OperatorHomology.map (LinearMap.range X).mkQ hE
  let A := OperatorHomology.act X hX
  let P := OperatorHomology.piece d (M.hochschildPiece Finset.univ)
  have hi : Function.Injective A := t.injective_act_hochschildX Finset.univ r hX
  have hint : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => P p.1 p.2.1 p.2.2 :=
    Internal.isInternal_operatorHomology _ (M.isInternal_hochschildPiece Finset.univ) d
      (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))))
      fun _ _ hv => M.hochschildDifferential_mem_hochschildPiece Finset.univ hv
  have hχk : LinearMap.ker χ = LinearMap.range A :=
    OperatorHomology.ker_map_of_exact (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _)
      hdd hE hX (t.injective_hochschildX Finset.univ r)
  have hmap : (P a j b).map χ = M.basepointPiece Finset.univ r a j b :=
    map_operatorPiece_eq_basepointPiece_univ T t r a j b
  have hA : LinearMap.range A ⊓ P a j b = (P (a - 2) j b).map A := by
    have h := Internal.range_inf_eq_map _ hint (f := A)
      (Equiv.prodCongr (Equiv.addRight (2 : ℤ)) (Equiv.refl _))
      (fun p v hv => OperatorHomology.act_mem_map_mkQ hX
        (fun w hw => M.hochschildX_mem_hochschildPiece Finset.univ r hw) hv)
      (a - 2, j, b)
    simpa using h
  obtain ⟨e⟩ := nonempty_HHH_equiv_operatorPiece (M := M) a j b
  obtain ⟨e'⟩ := nonempty_HHH_equiv_operatorPiece (M := M) (a - 2) j b
  have : Module.Finite k ↥(P a j b) := Module.Finite.equiv e
  let f := χ.domRestrict (P a j b)
  have hr : LinearMap.range f = M.basepointPiece Finset.univ r a j b := by
    rw [← hmap]
    show LinearMap.range (χ ∘ₗ (P a j b).subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : LinearMap.ker f = ((P (a - 2) j b).map A).submoduleOf (P a j b) := by
    ext v
    show v.1 ∈ LinearMap.ker χ ↔ v.1 ∈ (P (a - 2) j b).map A
    rw [hχk, ← hA]
    exact (and_iff_left v.2).symm
  have hle : (P (a - 2) j b).map A ≤ P a j b := hA.symm.le.trans inf_le_right
  have h := f.finrank_range_add_finrank_ker
  rwa [hr, hk, (Submodule.submoduleOfEquivOfLe hle).finrank_eq,
    ← (Submodule.equivMapOfInjective A hi _).finrank_eq, ← e.finrank_eq, ← e'.finrank_eq] at h

omit [CharZero k] in
/-- Hochschild degrees outside `0, …, n - 1` do not occur in reduced homology. -/
theorem basepointPiece_erase_eq_bot (r : Fin n) (a j b : ℤ) (hj : j < 0 ∨ (n : ℤ) ≤ j) :
    M.basepointPiece (Finset.univ.erase r) r a j b = ⊥ := by
  have hK : M.koszulPiece (Finset.univ.erase r) a j b = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun φ hφ => funext fun I => by
      refine (((M.mem_koszulPiece _).mp hφ) I).2 fun hI => ?_
      have h1 := Finset.card_le_card I.2
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin] at h1
      have := r.pos
      omega
  have hH : M.hochschildPiece (Finset.univ.erase r) a j b = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, Submodule.submoduleOf, Submodule.mem_comap, hK, Submodule.mem_bot] at hv
    exact (congrArg _ (Subtype.ext hv)).trans (map_zero _)
  refine (Submodule.eq_bot_iff _).mpr ?_
  rintro _ ⟨v, ⟨w, hw, hwv⟩, rfl⟩
  rw [hH, SetLike.mem_coe, Submodule.mem_bot] at hw
  rw [hw, map_zero] at hwv
  exact (congrArg _ (Subtype.ext hwv.symm)).trans (map_zero _)

variable {σ : Equiv.Perm (Fin n)}

/-- For one cycle the ranks of two copies of reduced homology are first differences of those of
the triply graded homology. -/
theorem finrank_basepointPiece_add (T : TwistedAction M σ) (t : DiagonalTranslation M)
    (hM : M.IsRightFinite) {r : Fin n} (hσ : ∀ i, σ.SameCycle r i) (a j b : ℤ)
    [Module.Finite k (HHH M a j b)] :
    Module.finrank k ↥(M.basepointPiece (Finset.univ.erase r) r a j b) +
        Module.finrank k ↥(M.basepointPiece (Finset.univ.erase r) r (a + 2) (j - 1) b) +
          Module.finrank k (HHH M (a - 2) j b) =
      Module.finrank k (HHH M a j b) := by
  obtain ⟨e, he, -⟩ := T.exists_basepointHomologyEquiv_prod (r := r) hσ
  have := T.moduleFinite_basepointHomology hM (Finset.Subset.refl (Finset.univ.erase r)) hσ
  let A := M.basepointPiece (Finset.univ.erase r) r a j b
  let B := M.basepointPiece (Finset.univ.erase r) r (a + 2) (j - 1) b
  have hg : LinearMap.range (A.subtype.prodMap B.subtype) = A.prod B := by
    rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype]
  have h : Module.finrank k ↥(M.basepointPiece Finset.univ r a j b) =
      Module.finrank k ↥A + Module.finrank k ↥B := by
    rw [(e.submoduleMap _).finrank_eq, he a j b, ← hg,
      LinearMap.finrank_range_of_inj (fun v w h => Prod.ext
        (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))),
      Module.finrank_prod]
  rw [← h, finrank_basepointPiece_univ_add T t r a j b]

end Ranks

/-- A part of reduced homology is one tridegree at the base point. -/
theorem reducedPiece_eq_basepointPiece {k : Type} [CommRing k] {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} (r : Fin n) {e : ℤ}
    (he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = e)
    {a q t a' j b : ℤ} (ha : 2 * j - n + e + 1 = a) (hq : a' + 2 * j + n - 1 = q)
    (ht : j - b + e = t) :
    reducedPiece k n w r a q t =
      (rouquierEH k n w).basepointPiece (Finset.univ.erase r) r a' j b := by
  subst he
  refine le_antisymm (iSup_le fun a₁ => iSup_le fun j₁ => iSup_le fun b₁ => iSup_le fun h1 =>
    iSup_le fun h2 => iSup_le fun h3 => ?_) ?_
  · obtain rfl : j₁ = j := by omega
    obtain rfl : a₁ = a' := by omega
    obtain rfl : b₁ = b := by omega
    rfl
  · exact le_iSup_of_le a' (le_iSup_of_le j (le_iSup_of_le b
      (le_iSup_of_le ha (le_iSup_of_le hq (le_iSup_of_le ht le_rfl)))))

/-- An `a`-degree of the wrong parity does not occur. -/
theorem reducedPiece_eq_bot_of_parity {k : Type} [CommRing k] {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} (r : Fin n) {e : ℤ}
    (he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = e)
    {a q t : ℤ} (ha : ∀ j : ℤ, 2 * j - n + e + 1 ≠ a) : reducedPiece k n w r a q t = ⊥ := by
  subst he
  exact eq_bot_iff.mpr (iSup_le fun a₁ => iSup_le fun j₁ => iSup_le fun b₁ => iSup_le fun h1 =>
    absurd h1 (ha j₁))

/-- The first difference in the degree `c` of the indicator of `0 ≤ c + 2 h` with `c` even. -/
theorem ite_nonneg_even_eq_add (A B : Prop) [Decidable A] [Decidable B] (c h : ℤ) :
    (if A ∧ B ∧ 0 ≤ c + 2 * h ∧ Even c then 1 else 0 : ℕ) =
      (if A ∧ B ∧ 0 ≤ c - 2 + 2 * h ∧ Even (c - 2) then 1 else 0) +
        if A ∧ B ∧ c + 2 * h = 0 then 1 else 0 := by
  by_cases hA : A
  · by_cases hB : B
    · simp only [hA, hB, true_and, Int.even_iff]
      split_ifs <;> omega
    · simp [hB]
  · simp [hA]

variable (k : Type) [Field k] [CharZero k]

/-- The reduced homology of the unknot has rank one in degree `(0, 0, 0)`. -/
theorem finrank_reducedPiece_unknot (a q t : ℤ) :
    Module.finrank k ↥(reducedPiece k 1 [] 0 a q t) = if (a, q, t) = (0, 0, 0) then 1 else 0 := by
  have he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum 1 (Braid.BraidGroup.mk 1 (FreeGroup.mk []))) = 0 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]; rfl
  by_cases ha : ∃ j : ℤ, 2 * j = a
  swap
  · rw [reducedPiece_eq_bot_of_parity 0 he (fun j h => ha ⟨j, by simpa using h⟩), finrank_bot,
      if_neg]
    simp only [Prod.mk.injEq]
    exact fun h => ha ⟨0, by omega⟩
  obtain ⟨j, rfl⟩ := ha
  rw [reducedPiece_eq_basepointPiece 0 he (a' := q - 2 * j) (j := j) (b := j - t) (by simp)
    (by simp) (by simp)]
  by_cases hj : j < 0 ∨ (1 : ℤ) ≤ j
  · rw [basepointPiece_erase_eq_bot 0 _ _ _ hj, finrank_bot, if_neg]
    simp only [Prod.mk.injEq]
    omega
  obtain rfl : j = 0 := by omega
  have hfin : ∀ c h b : ℤ, Module.Finite k (HHH (rouquierEH k 1 []) c h b) := fun c h b =>
    TwoStrand.finite_HHH_regular k 1 c h b
  obtain ⟨tr⟩ := nonempty_diagonalTranslation_rouquierEH k 1 []
  have h0 := finrank_basepointPiece_add (rouquierAction k 1 []) tr (isRightFinite_rouquierEH [])
    (r := 0) (fun i => (Subsingleton.elim 0 i) ▸ Equiv.Perm.SameCycle.refl _ _) (q - 2 * 0) 0
    (0 - t)
  have hH : ∀ c b : ℤ, Module.finrank k (HHH (rouquierEH k 1 []) c 0 b) =
      if b = 0 ∧ ((0 : ℤ) = 0 ∨ (0 : ℤ) = 1) ∧ 0 ≤ c + 2 * 0 ∧ Even c then 1 else 0 :=
    fun c b => TwoStrand.finrank_HHH_regular_one_eq k c 0 b
  rw [basepointPiece_erase_eq_bot (0 : Fin 1) _ (0 - 1) _ (Or.inl (by omega)), finrank_bot, hH,
    hH] at h0
  show Module.finrank k ↥((rouquierEH k 1 []).basepointPiece (Finset.univ.erase 0) 0
    (q - 2 * 0) 0 (0 - t)) = _
  simp only [Int.even_iff, Prod.mk.injEq, true_or, true_and] at h0 ⊢
  split_ifs at h0 ⊢ <;> omega

/-- The reduced homology of the right-handed trefoil: `a² q⁻² + a² q² t² + a⁴ t³`. -/
theorem finrank_reducedPiece_trefoil (a q t : ℤ) :
    Module.finrank k ↥(reducedPiece k 2 (List.replicate 3 (0, true)) 0 a q t) =
      if (a, q, t) = (2, -2, 0) ∨ (a, q, t) = (2, 2, 2) ∨ (a, q, t) = (4, 0, 3) then 1 else 0 := by
  let w : List (Fin (2 - 1) × Bool) := [(0, true), (0, true), (0, true)]
  show Module.finrank k ↥(reducedPiece k 2 w 0 a q t) = _
  have he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum 2 (Braid.BraidGroup.mk 2 (FreeGroup.mk w))) = 3 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]; rfl
  have hperm : (Braid.BraidGroup.toPerm 2
      (Braid.BraidGroup.mk 2 (FreeGroup.mk w))) 0 = 1 := rfl
  have hσ : ∀ i, (Braid.BraidGroup.toPerm 2
      (Braid.BraidGroup.mk 2 (FreeGroup.mk w)))⁻¹.SameCycle 0 i := fun i => by
    rw [Equiv.Perm.sameCycle_inv]
    fin_cases i
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by rw [zpow_one]; exact hperm⟩
  by_cases ha : ∃ j : ℤ, 2 * j + 2 = a
  swap
  · rw [reducedPiece_eq_bot_of_parity 0 he (fun j h => ha ⟨j, by omega⟩), finrank_bot, if_neg]
    simp only [Prod.mk.injEq]
    exact fun h => h.elim (fun h => ha ⟨0, by omega⟩) fun h =>
      h.elim (fun h => ha ⟨0, by omega⟩) fun h => ha ⟨1, by omega⟩
  obtain ⟨j, rfl⟩ := ha
  rw [reducedPiece_eq_basepointPiece 0 he (a' := q - 2 * j - 1) (j := j) (b := j + 3 - t)
    (by omega) (by omega) (by omega)]
  by_cases hj : j < 0 ∨ (2 : ℤ) ≤ j
  · rw [basepointPiece_erase_eq_bot 0 _ _ _ hj, finrank_bot, if_neg]
    simp only [Prod.mk.injEq]
    omega
  have hfin : ∀ c h b : ℤ, Module.Finite k (HHH (rouquierEH k 2 w) c h b) :=
    TwoStrand.finite_HHH_rouquierEH_trefoil k
  have hH := TwoStrand.finrank_HHH_rouquierEH_trefoil k
  obtain ⟨tr⟩ := nonempty_diagonalTranslation_rouquierEH k 2 w
  have h0 : ∀ c b : ℤ,
      Module.finrank k ↥((rouquierEH k 2 w).basepointPiece (Finset.univ.erase 0) 0 c 0 b) +
        Module.finrank k (HHH (rouquierEH k 2 w) (c - 2) 0 b) =
      Module.finrank k (HHH (rouquierEH k 2 w) c 0 b) := fun c b => by
    have h := finrank_basepointPiece_add (rouquierAction k 2 w) tr (isRightFinite_rouquierEH w)
      hσ c 0 b
    rwa [basepointPiece_erase_eq_bot (0 : Fin 2) _ (0 - 1) _ (Or.inl (by omega)), finrank_bot,
      add_zero] at h
  have hdiff : ∀ c h b : ℤ, Module.finrank k (HHH (rouquierEH k 2 w) c h b) =
      Module.finrank k (HHH (rouquierEH k 2 w) (c - 2) h b) +
        ((if b - 3 = 0 ∧ (h = 0 ∨ h = 1) ∧ c + 3 + 2 * h = 0 then 1 else 0) +
          (if b - 1 = 0 ∧ (h = 0 ∨ h = 1) ∧ c - 1 + 2 * h = 0 then 1 else 0) +
          (if b - 1 = 0 ∧ (h - 1 = 0 ∨ h - 1 = 1) ∧ c + 3 + 2 * (h - 1) = 0 then 1 else 0)) :=
    fun c h b => by
    rw [hH, hH, show c - 2 + 3 = c + 3 - 2 by ring, show c - 2 - 1 = c - 1 - 2 by ring]
    rw [ite_nonneg_even_eq_add (b - 3 = 0) (h = 0 ∨ h = 1) (c + 3),
      ite_nonneg_even_eq_add (b - 1 = 0) (h = 0 ∨ h = 1) (c - 1),
      ite_nonneg_even_eq_add (b - 1 = 0) (h - 1 = 0 ∨ h - 1 = 1) (c + 3)]
    omega
  simp only [Prod.mk.injEq]
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · show Module.finrank k ↥((rouquierEH k 2 w).basepointPiece (Finset.univ.erase 0) 0
      (q - 2 * 0 - 1) 0 (0 + 3 - t)) = _
    have h := h0 (q - 2 * 0 - 1) (0 + 3 - t)
    rw [hdiff (q - 2 * 0 - 1), add_comm] at h
    rw [Nat.add_left_cancel h]
    split_ifs <;> omega
  · show Module.finrank k ↥((rouquierEH k 2 w).basepointPiece (Finset.univ.erase 0) 0
      (q - 2 * 1 - 1) 1 (1 + 3 - t)) = _
    have h := finrank_basepointPiece_add (rouquierAction k 2 w) tr (isRightFinite_rouquierEH w)
      hσ (q - 2 * 1 - 1) 1 (1 + 3 - t)
    have h' := h0 (q - 2 * 1 - 1 + 2) (1 + 3 - t)
    rw [sub_self, hdiff (q - 2 * 1 - 1), add_comm] at h
    have h2 := Nat.add_left_cancel h
    rw [hdiff (q - 2 * 1 - 1 + 2), add_comm] at h'
    rw [Nat.add_left_cancel h'] at h2
    split_ifs at h2 ⊢ <;> omega

end Soergel
