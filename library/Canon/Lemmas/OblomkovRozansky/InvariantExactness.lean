/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.KoszulOperators
import Canon.Lemmas.OblomkovRozansky.InvariantForms

/-!
# Koszul complexes of semi-invariant sequences of invariant functions

On a space with an action of `G × B^ℓ × T_sc` the functions invariant under `G` are the sum of
their weight spaces for `T^ℓ × T_sc`, and multiplication by a semi-invariant function shifts the
weights.  So where the Koszul complex of a regular sequence of semi-invariant functions is exact,
a cycle with coefficients of given weights is the boundary of a chain with such coefficients.

## Main definitions

* `MatrixFactorization.BorelSpace.HasWeight`: semi-invariant functions.

## Main results

* `MatrixFactorization.BorelSpace.exists_contract_eq`.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ)

/-- A function on which `G × T^ℓ × T_sc` acts by a character. -/
def HasWeight (θ : StrongGroup G n ℓ →* ℂˣ) (f : S.Point → ℂ) : Prop :=
  ∀ s z, f (strongIncl G n ℓ s • z) = (θ s : ℂ) * f z

variable {S} {θ θ' : StrongGroup G n ℓ →* ℂˣ} {f g : S.Point → ℂ}

theorem HasWeight.add (hf : S.HasWeight θ f) (hg : S.HasWeight θ g) : S.HasWeight θ (f + g) :=
  fun s z => by simp [hf s z, hg s z, mul_add]

theorem hasWeight_zero : S.HasWeight θ 0 := fun s z => by simp

theorem HasWeight.smul (c : ℂ) (hf : S.HasWeight θ f) : S.HasWeight θ (c • f) := fun s z => by
  simp [hf s z, mul_left_comm]

theorem HasWeight.mul (hf : S.HasWeight θ f) (hg : S.HasWeight θ' g) :
    S.HasWeight (θ * θ') (f * g) := fun s z => by
  simp [hf s z, hg s z]
  ring

theorem HasWeight.sum {α : Type*} (t : Finset α) {F : α → S.Point → ℂ}
    (h : ∀ i ∈ t, S.HasWeight θ (F i)) : S.HasWeight θ (∑ i ∈ t, F i) :=
  Finset.sum_induction _ (S.HasWeight θ) (fun _ _ => HasWeight.add) hasWeight_zero h

theorem invariantTranslate_mem (s : ScaledTorus n ℓ) :
    ∀ f ∈ Subalgebra.toSubmodule S.leftInvariants,
      (S.mapRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)).comp (torusIncl G n ℓ) s f ∈
        Subalgebra.toSubmodule S.leftInvariants := fun f hf => by
  refine mem_leftInvariants.2 ⟨regularMaps_complex.1 (mapRep_mem_regularMaps _
    (regularMaps_complex.2 (mem_leftInvariants.1 hf).1)), fun g z => ?_⟩
  have hcomm : (torusIncl G n ℓ s)⁻¹ * ((g, 1, 1) : EquivGroup G n ℓ) =
      (g, 1, 1) * (torusIncl G n ℓ s)⁻¹ := by
    refine Prod.ext ?_ ?_ <;> simp [torusIncl, strongIncl]
  simp only [MonoidHom.comp_apply, mapRep_apply, MonoidHom.one_apply, Module.End.one_apply]
  rw [← SemigroupAction.mul_smul, hcomm, SemigroupAction.mul_smul, (mem_leftInvariants.1 hf).2]

variable (S) in
/-- The invariant functions, with their action of the torus. -/
def invariantTranslate :
    ScaledTorus n ℓ →* Module.End ℂ (Subalgebra.toSubmodule S.leftInvariants) :=
  restrictAction ((S.mapRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)).comp (torusIncl G n ℓ))
    _ invariantTranslate_mem

theorem iSup_weightVectors_invariantTranslate :
    ⨆ χ, weightVectors S.invariantTranslate χ = ⊤ :=
  iSup_weightVectors_restrictAction _ _ fun _ hf => mem_span_characters_of_mem_regularMaps
    (mapRep_torusIncl_mem_regularMaps isRationalRep_trivial
      (regularMaps_complex.2 (mem_leftInvariants.1 hf).1))

/-- The character by which the torus translates functions of weight `θ`. -/
def translateCharacter (θ : StrongGroup G n ℓ →* ℂˣ) : ScaledTorus n ℓ →* ℂˣ :=
  (θ.comp (MonoidHom.inr G _))⁻¹

theorem invariantTranslate_apply_of_hasWeight (hf : S.HasWeight θ f) (s : ScaledTorus n ℓ)
    (z : S.Point) :
    f ((torusIncl G n ℓ s)⁻¹ • z) = (translateCharacter θ s : ℂ) * f z := by
  have h := hf (1, s) ((torusIncl G n ℓ s)⁻¹ • z)
  rw [show strongIncl G n ℓ (1, s) = torusIncl G n ℓ s from rfl, smul_inv_smul] at h
  rw [h, ← mul_assoc, translateCharacter, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  simp

/-- Invariant functions of weight `θ` are weight vectors. -/
theorem hasWeight_iff (hθ : ∀ g : G, θ (g, 1, 1) = 1)
    (u : Subalgebra.toSubmodule S.leftInvariants) :
    S.HasWeight θ u.1 ↔
      u ∈ weightVectors S.invariantTranslate (toCharacter (translateCharacter θ)) := by
  refine ⟨fun h s => Subtype.ext (funext fun z => ?_), fun h => ?_⟩
  · simpa [invariantTranslate, restrictAction] using invariantTranslate_apply_of_hasWeight h s z
  · rintro ⟨g, t⟩ z
    have hs : ((g, t) : StrongGroup G n ℓ) = (g, 1, 1) * (1, t) :=
      Prod.ext (mul_one g).symm (Prod.ext (one_mul t.1).symm (one_mul t.2).symm)
    have e := congrFun (congrArg Subtype.val (h t⁻¹)) z
    simp [invariantTranslate, restrictAction, translateCharacter] at e
    rw [hs, map_mul, map_mul, strongIncl_left, SemigroupAction.mul_smul,
      (mem_leftInvariants.1 u.2).2, hθ, one_mul]
    refine e.trans ?_
    rw [show θ (1, t⁻¹) = (θ (1, t))⁻¹ by
      rw [← map_inv]
      exact congrArg θ (Prod.ext inv_one.symm rfl), Units.val_inv_eq_inv_val, inv_inv]

/-- Multiplication by an invariant function. -/
def invariantMulLeft (r : S.leftInvariants) :
    Subalgebra.toSubmodule S.leftInvariants →ₗ[ℂ] Subalgebra.toSubmodule S.leftInvariants where
  toFun u := ⟨r.1 * u.1, S.leftInvariants.mul_mem r.2 u.2⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' c u := Subtype.ext (mul_smul_comm c r.1 u.1)

theorem intertwinesUpTo_invariantMulLeft (r : S.leftInvariants) (hr : S.HasWeight θ r.1) :
    IntertwinesUpTo S.invariantTranslate S.invariantTranslate (translateCharacter θ)
      (invariantMulLeft r) := fun s v => Subtype.ext <| funext fun z => by
  simp [invariantTranslate, restrictAction, invariantMulLeft,
    invariantTranslate_apply_of_hasWeight hr, mul_assoc]

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- A cycle of given weights in the Koszul complex of a regular sequence of semi-invariant
functions is the boundary of a chain of such weights. -/
theorem exists_contract_eq {row : ι → S.Point → ℂ} (hrow : ∀ a, row a ∈ S.leftInvariants)
    {w : ι → StrongGroup G n ℓ →* ℂˣ} (hw : ∀ a, S.HasWeight (w a) (row a)) {l : List ι}
    (hl : l.Nodup) (hall : ∀ a, a ∈ l)
    (hreg : RingTheory.Sequence.IsWeaklyRegular S.leftInvariants
      (l.map fun a => (⟨row a, hrow a⟩ : S.leftInvariants)))
    {θ : Finset ι → StrongGroup G n ℓ →* ℂˣ} (hθ : ∀ B (g : G), θ B (g, 1, 1) = 1)
    (hshift : ∀ a B, a ∉ B → θ B = w a * θ (insert a B))
    {j : ℕ} {c : Finset ι → S.Point → ℂ} (hc : ∀ B, c B ∈ S.leftInvariants)
    (hcw : ∀ B, S.HasWeight (θ B) (c B)) (hsupp : ∀ B, B.card ≠ j → c B = 0)
    (hcycle : Forms.contract row c = 0)
    (hzero : j = 0 → (⟨c ∅, hc ∅⟩ : S.leftInvariants) ∈
      Ideal.span (Set.range fun a => (⟨row a, hrow a⟩ : S.leftInvariants))) :
    ∃ y : Finset ι → S.Point → ℂ, (∀ B, y B ∈ S.leftInvariants) ∧
      (∀ B, S.HasWeight (θ B) (y B)) ∧ (∀ B, B.card ≠ j + 1 → y B = 0) ∧
      Forms.contract row y = c := by
  classical
  let R := S.leftInvariants
  let r : ι → R := fun a => ⟨row a, hrow a⟩
  let C : Finset ι → R := fun B => ⟨c B, hc B⟩
  have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a => by simp [hall a]
  have hC : KoszulForms.IsSupported l.toFinset j C := fun B hB => Subtype.ext <| hsupp B fun e =>
    hB ⟨by simp [huniv], e⟩
  have hval : ∀ (Y : Finset ι → R) B z, (KoszulForms.contraction r Finset.univ Y B).1 z =
      Forms.contract row (fun B => (Y B).1) B z := fun Y B z => by
    rw [Forms.contract_eq_contraction, KoszulForms.contraction_apply,
      KoszulForms.contraction_apply]
    simp [r, Finset.sum_apply]
  obtain ⟨Y, hY, hYc⟩ : ∃ Y, KoszulForms.IsSupported l.toFinset (j + 1) Y ∧
      KoszulForms.contraction r l.toFinset Y = C := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hmem : C ∅ ∈ Ideal.ofList (l.map r) • (⊤ : Submodule R R) := by
        rw [smul_eq_mul, Ideal.mul_top]
        refine Ideal.span_mono ?_ (hzero rfl)
        rintro _ ⟨a, rfl⟩
        exact List.mem_map.2 ⟨a, hall a, rfl⟩
      obtain ⟨Y, hY, e⟩ := KoszulForms.exists_eq_contraction_empty r l hmem
      refine ⟨Y, hY, funext fun B => ?_⟩
      rcases Finset.eq_empty_or_nonempty B with rfl | hB
      · exact e
      · rw [(hY.contraction r).eq_zero fun _ h => hB.card_pos.ne' h,
          hC.eq_zero fun _ h => hB.card_pos.ne' h]
    · refine KoszulForms.exists_contraction_eq r hl hreg hj.ne' hC
        (funext fun B => Subtype.ext (funext fun z => ?_))
      rw [huniv, hval]
      exact congrFun (congrFun hcycle B) z
  let P := fun B => weightProjection (iSup_weightVectors_invariantTranslate (S := S))
    (toCharacter (translateCharacter (θ B)))
  let y : Finset ι → Subalgebra.toSubmodule S.leftInvariants := fun B => P B ⟨(Y B).1, (Y B).2⟩
  refine ⟨fun B => (y B).1, fun B => (y B).2,
    fun B => (hasWeight_iff (hθ B) _).2 (weightProjection_mem _ _ _), fun B hB => ?_, ?_⟩
  · have h0 : Y B = 0 := hY.eq_zero fun _ h => hB h
    simp only [y]
    rw [show (⟨(Y B).1, (Y B).2⟩ : Subalgebra.toSubmodule S.leftInvariants) = 0 from
      Subtype.ext (by rw [h0]), map_zero]
    exact Submodule.coe_zero
  funext B z
  have hmul : ∀ a, a ∉ B → ∀ z, row a z * (y (insert a B)).1 z =
      (P B ⟨row a * (Y (insert a B)).1, R.mul_mem (hrow a) (Y _).2⟩).1 z := fun a ha z => by
    have h := (intertwinesUpTo_invariantMulLeft (r a) (hw a)).map_weightProjection
      iSup_weightVectors_invariantTranslate iSup_weightVectors_invariantTranslate
      (toCharacter (translateCharacter (θ (insert a B)))) ⟨(Y (insert a B)).1, (Y _).2⟩
    have hχ : toCharacter (translateCharacter (w a)) *
        toCharacter (translateCharacter (θ (insert a B))) =
          toCharacter (translateCharacter (θ B)) := by
      rw [← toCharacter_mul, hshift a B ha]
      congr 1
      refine MonoidHom.ext fun s => ?_
      simp [translateCharacter, mul_comm]
    rw [hχ] at h
    exact congrFun (congrArg Subtype.val h) z
  have hsum : ∑ a ∈ Finset.univ \ B, KoszulForms.insertSign a B •
      (⟨row a * (Y (insert a B)).1, R.mul_mem (hrow a) (Y _).2⟩ :
        Subalgebra.toSubmodule S.leftInvariants) = ⟨c B, hc B⟩ := by
    refine Subtype.ext ?_
    have e := congrArg Subtype.val (congrFun hYc B)
    rw [huniv, KoszulForms.contraction_apply] at e
    simpa [r, C] using e
  have e := congrFun (congrArg Subtype.val (congrArg (P B) hsum)) z
  simp only [P] at e
  rw [weightProjection_of_mem _ ((hasWeight_iff (hθ B) ⟨c B, hc B⟩).1 (hcw B)), map_sum] at e
  refine Eq.trans ?_ e
  rw [Forms.contract_eq_contraction, KoszulForms.contraction_apply, Submodule.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_zsmul]
  rw [Submodule.coe_smul_of_tower]
  simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul]
  rw [hmul a (Finset.mem_sdiff.1 ha).2 z]

end BorelSpace

end MatrixFactorization
