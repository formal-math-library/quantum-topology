import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.FrobeniusAction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantStrata
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenStratum
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BraidChart

/-!
# Isogenies between constant sheaves on the stack of a closed braid

On the open stratum the constant sheaves in different degrees, or with different actions of the
Frobenius automorphism, are not isogenous, and not even direct summands of each other over a larger
field. Let `j` be the inclusion of the open cell of a crossing, and `i` that of its complement. For
the constant sheaf `i^* j_*` and `i^! j_!` are not zero, even up to isogeny.

## Main results

* `WebsterWilliamson.eq_of_isSummandUpTo`
* `WebsterWilliamson.not_isZero_closedPart_of_isSummandUpTo`
-/

open CategoryTheory Limits DerivedCategory Pretriangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O]
  [IsDomain O] [CharZero O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]

variable {u v : Oˣ} {d e : ℤ}

/-- On the open stratum the constant sheaves in different degrees, or with different actions of the
Frobenius automorphism, are not direct summands of each other, up to a power of `ℓ`. -/
theorem eq_of_isSummandUpTo {K K' : Plus (WeilSheaf (braidStack w k) F O)}
    (h : Nonempty (stratumPart ∅ false K ≅ stratumPart ∅ false (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) ∅))⟦d⟧)))
    (h' : Nonempty (stratumPart ∅ false K' ≅ stratumPart ∅ false (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ v) ∅))⟦e⟧)))
    (hK : IsSummandUpTo ℓ K K') : u = v ∧ d = e := by
  let b : SemiInvariant (braidStack w k) :=
    ⟨fun A _ _ x ↦ ∏ a, (braidStack.letter w k a).value x, fun A B _ _ _ _ g x ↦ by
      simp_rw [map_prod, SemiInvariant.map_value],
      fun A _ _ g x ↦ .prod _ _ _ fun a _ ↦ (braidStack.letter w k a).associated_value_smul g x⟩
  have hb (p : Chart (braidStack w k) F) : IsUnit (b.value p.point) ↔
      ∀ a, IsUnit ((braidStack.letter w k a).value p.point) :=
    IsUnit.prod_univ_iff (f := fun a ↦ (braidStack.letter w k a).value p.point)
  have hb' (m : ℕ) : ∃ (p : Chart (braidStack w k) F) (g : p ⟶ p), p.level = m ∧ g.power = 1 ∧
      IsUnit (b.value p.point) ∧ _root_.IsConnected (p.locus ∅) := by
    obtain ⟨p, g, hp, hg, h, h'⟩ := braidStack.exists_chart (k := k) (F := F) (w := w) ∅ m
    exact ⟨p, g, hp, hg, (hb p).2 fun a ↦ h a (Finset.notMem_empty a),
      by simpa using h' ∅ subset_rfl⟩
  let R := Plus.homologyFunctor (WeilSheaf (braidStack w k) F O) (-d) ⋙ restriction F O b.openPart
  have key (K : Plus (WeilSheaf (braidStack w k) F O)) :
      Nonempty (R.obj (stratumPart ∅ false K) ≅ R.obj K) := by
    simpa [stratumPart, R] using nonempty_foldr_iso (F := F) (L := List.finRange w.length)
      (s := fun _ ↦ false) (Y := K) (fun a _ p hp ↦ (hb p).1 hp a) (-d)
  have key' {K : Plus (WeilSheaf (braidStack w k) F O)} {t : Oˣ} {c : ℤ}
      (h : Nonempty (stratumPart ∅ false K ≅ stratumPart ∅ false (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ t) ∅))⟦c⟧))) :
      Nonempty (R.obj K ≅ R.obj (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ t) ∅))⟦c⟧)) :=
    ⟨(key K).some.symm ≪≫ R.mapIso h.some ≪≫ (key _).some⟩
  obtain ⟨e₁⟩ := key' h
  obtain ⟨e₂⟩ := key' h'
  obtain ⟨i₁⟩ := nonempty_homology_iso (X := locallyConstantSheaf (S := braidStack w k) F
    (adicQuotients ℓ O) (scalarAut _ u) ∅) (d := d) ⟨Iso.refl _⟩ rfl
  let j₁ := e₁ ≪≫ (restriction F O b.openPart).mapIso i₁
  by_cases hd : d = e
  · subst hd
    obtain ⟨i₂⟩ := nonempty_homology_iso (X := locallyConstantSheaf (S := braidStack w k) F
      (adicQuotients ℓ O) (scalarAut _ v) ∅) (d := d) ⟨Iso.refl _⟩ rfl
    exact ⟨eq_of_isSummandUpTo_restriction hb'
      ((hK.map R).of_iso j₁ (e₂ ≪≫ (restriction F O b.openPart).mapIso i₂)), rfl⟩
  · have h₀ : IsZero (R.obj K') := ((restriction F O b.openPart).map_isZero
      (isZero_homology ⟨Iso.refl _⟩ fun h ↦ hd (neg_injective h))).of_iso e₂
    obtain ⟨m, hm⟩ := (hK.map R).exists_smul_eq_zero h₀
    exact (u.ne_zero (self_eq_neg.1 (congrArg Units.val (eq_of_isSummandUpTo_restriction (ℓ := ℓ)
      (v := -u) hb' ((IsSummandUpTo.of_smul_eq_zero hm).of_iso j₁ (Iso.refl _)))))).elim

variable (u) in
/-- No power of `ℓ` kills a constant sheaf on a closed stratum. -/
theorem pow_smul_id_locallyConstantSheaf_ne_zero (S : Finset (Fin w.length)) (N : ℕ) :
    ℓ ^ N • 𝟙 (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
      (braidStack.letter w k '' S)) ≠ 0 := fun h ↦ by
  refine u.ne_zero (self_eq_neg.1 (congrArg Units.val (eq_of_comp_eq_smul (v := -u) (N := N)
    (fun m ↦ ?_) (φ := 0) (ψ := 0) (zero_comp.trans h.symm))))
  obtain ⟨p, f, hp, hf, -, h⟩ := braidStack.exists_chart (k := k) (F := F) S m
  exact ⟨p, f, hp, hf, h S subset_rfl⟩

/-- The constant sheaf on a closed stratum is not isogenous to a complex in another degree. -/
theorem not_isogenies_of_iso {S : Finset (Fin w.length)}
    {K K' : Plus (WeilSheaf (braidStack w k) F O)} {M : WeilSheaf (braidStack w k) F O}
    (h : Nonempty (K ≅ ((Plus.singleFunctor _ 0).obj M)⟦d⟧))
    (h' : Nonempty (K' ≅ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
      (scalarAut _ u) (braidStack.letter w k '' S)))⟦e⟧)) (hd : d ≠ e) {f : K ⟶ K'} :
    ¬ MorphismProperty.isogenies _ ℓ f := fun hf ↦ by
  let H := Plus.homologyFunctor (WeilSheaf (braidStack w k) F O) (-e)
  obtain ⟨i⟩ : Nonempty (H.obj K' ≅ _) := nonempty_homology_iso h' rfl
  obtain ⟨g, N, -, hg⟩ := isogenies_map H hf
  have h₀ : H.map f = 0 := (isZero_homology h fun h ↦ hd (neg_injective h).symm).eq_of_src _ _
  rw [h₀, comp_zero] at hg
  refine pow_smul_id_locallyConstantSheaf_ne_zero (k := k) (F := F) (ℓ := ℓ) u S N ?_
  simpa using congr(i.inv ≫ $hg.symm ≫ i.hom)

variable [IsAlgClosed F] [NeZero (ℓ : k)] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- For the constant sheaf `i^* j_*` and `i^! j_!` are not zero, and `j_*` and `j_!` are no direct
summands of complexes for which they are, up to a power of `ℓ`. -/
theorem not_isZero_closedPart_of_isSummandUpTo (a : Fin w.length) (s : Bool)
    {L : Plus (WeilSheaf (braidStack w k) F O)}
    (h : IsSummandUpTo ℓ (((extension F O (braidStack.letter w k a).openPart s).obj
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
        ∅)))⟦d⟧) L) :
    ¬ IsZero ((closedPart F O (braidStack.letter w k a).openPart (!s)).obj L) := fun hL ↦ by
  let c := braidStack.letter w k a
  let q : Oˣ := Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit
  let Y : Plus (WeilSheaf (braidStack w k) F O) := (Plus.singleFunctor _ 0).obj
    (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) ∅)
  have h : ObjectProperty.primaryTorsion _ ℓ
      ((closedPart F O c.openPart (!s)).obj ((extension F O c.openPart s).obj Y)) := by
    obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F O c.openPart (!s)
    exact (ObjectProperty.prop_shift_iff_of_isStableUnderShift _ _ d).1
      (ObjectProperty.prop_of_iso _ (((closedPart F O c.openPart (!s)).commShiftIso d).app _)
        ((h.map _).exists_smul_eq_zero hL))
  have hc : ({c} : Set _) = braidStack.letter w k '' ({a} : Finset _) := by simp [c]
  obtain ⟨e₁⟩ : Nonempty ((closedPart F O c.openPart true).obj Y ≅ ((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ (q * u)) {c}))⟦(-2 : ℤ)⟧) := by
    simpa only [Finset.coe_empty, Set.image_empty, insert_empty_eq, ← hc] using
      nonempty_closedPart_locallyConstantSheaf_iso w F ℓ (k := k) (u := u) (v := q * u)
        (by simp [q]) (Finset.notMem_empty a)
  obtain ⟨e₂⟩ := nonempty_closedPart_false_iso (F := F) (adicQuotients ℓ O) (scalarAut _ u) ∅ c 0
  rw [insert_empty_eq, hc] at e₂
  replace e₂ := (closedPart F O c.openPart false).mapIso ((shiftFunctorZero _ ℤ).app Y).symm ≪≫ e₂
  cases s
  · obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F O c.openPart true
    obtain ⟨δ, hδ⟩ := (isLocalisation_extension (extensionByZeroAdjunction F O c.openPart)
      (restrictionAdjunction F O c.openPart)).1 Y
    have := (ObjectProperty.trW_iff_of_distinguished' _ _
      ((closedPart F O c.openPart true).map_distinguished _ hδ)).2 h
    rw [ObjectProperty.trW_primaryTorsion] at this
    obtain ⟨e₃⟩ := nonempty_closedPart_true_iso 0 (isZero_restriction (F := F) (adicQuotients ℓ O)
      (scalarAut _ u) c (hc.subset rfl))
    exact not_isogenies_of_iso ⟨e₁⟩ ⟨(closedPart F O c.openPart true).mapIso e₂ ≪≫ e₃⟩
      (by decide) this
  · obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F O c.openPart false
    obtain ⟨δ, hδ⟩ := (isLocalisation_directImage (extensionByZeroAdjunction F O c.openPart)
      (restrictionAdjunction F O c.openPart)).1 Y
    have := (ObjectProperty.trW_iff_of_distinguished _ _
      ((closedPart F O c.openPart false).map_distinguished _ hδ)).2 h
    rw [ObjectProperty.trW_primaryTorsion] at this
    obtain ⟨e₃⟩ := nonempty_closedPart_false_iso (F := F) (adicQuotients ℓ O)
      (scalarAut _ (q * u)) {c} c (-2)
    exact not_isogenies_of_iso ⟨(closedPart F O c.openPart false).mapIso e₁ ≪≫ e₃⟩ ⟨e₂⟩
      (by decide) this

end WebsterWilliamson
