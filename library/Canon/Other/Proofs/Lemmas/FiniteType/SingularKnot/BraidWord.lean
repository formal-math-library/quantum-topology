import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Realisation

/-!
# Resolutions of singular braids and the augmentation filtration

The resolution of a singular braid is the braid with all double points positive, times an element
of the group algebra of pure braids that realises its chord diagram. The resolutions of singular
pure braids with `k` double points span the power `k` of the augmentation ideal.
-/

namespace Canon

open BraidGroup
open MonoidAlgebra (single mapDomainAlgHom mapRingHom)

namespace SingularWord

variable {m : ℕ} (R : Type*) [CommRing R]

/-- The braid obtained by making every double point a positive crossing. -/
def underlyingBraid : SingularWord m → BraidGroup m
  | [] => 1
  | (i, some false) :: w => (σ i)⁻¹ * underlyingBraid w
  | (i, some true) :: w => σ i * underlyingBraid w
  | (i, none) :: w => σ i * underlyingBraid w

/-- The element of the group algebra of pure braids by which the resolution differs from the
underlying braid. -/
noncomputable def correction : SingularWord m → MonoidAlgebra R (pureBraidGroup m)
  | [] => 1
  | (i, none) :: w => -groupDelta (bandElement (underlyingBraid w)⁻¹ i)⁻¹ * correction w
  | (_, some _) :: w => correction w

variable (m) in
/-- The inclusion of the group algebra of pure braids in that of all braids. -/
noncomputable def pureAlgHom :
    MonoidAlgebra R (pureBraidGroup m) →ₐ[R] MonoidAlgebra R (BraidGroup m) :=
  mapDomainAlgHom R R (pureBraidGroup m).subtype

theorem toPerm_underlyingBraid : ∀ w : SingularWord m,
    toPerm (underlyingBraid w) = w.permutation
  | [] => map_one _
  | (i, some false) :: w => by
    rw [underlyingBraid, permutation, map_mul, map_inv, toPerm_σ, Equiv.swap_inv,
      toPerm_underlyingBraid w]
  | (i, some true) :: w => by
    rw [underlyingBraid, permutation, map_mul, toPerm_σ, toPerm_underlyingBraid w]
  | (i, none) :: w => by
    rw [underlyingBraid, permutation, map_mul, toPerm_σ, toPerm_underlyingBraid w]

theorem underlyingBraid_mem {w : SingularWord m} (hw : w.permutation = 1) :
    underlyingBraid w ∈ pureBraidGroup m := by
  rw [pureBraidGroup, MonoidHom.mem_ker, toPerm_underlyingBraid, hw]

theorem resolution_cons (l : Fin (m - 1) × Option Bool) (w : SingularWord m) :
    resolution R (l :: w) = letterResolution R l * resolution R w := by
  simp [resolution]

theorem resolution_append (u w : SingularWord m) :
    resolution R (u ++ w) = resolution R u * resolution R w := by
  simp [resolution]

theorem doublePoints_append (u w : SingularWord m) :
    doublePoints (u ++ w) = doublePoints u + doublePoints w := by
  simp [doublePoints]

theorem permutation_append : ∀ u w : SingularWord m,
    permutation (u ++ w) = permutation u * permutation w
  | [], w => (one_mul _).symm
  | (i, s) :: u, w => by
    show Equiv.swap (left i) (right i) * permutation (u ++ w) =
      Equiv.swap (left i) (right i) * permutation u * permutation w
    rw [permutation_append u w, mul_assoc]

/-- The resolution of a singular braid is the underlying braid times its correction. -/
theorem resolution_eq : ∀ w : SingularWord m,
    resolution R w = single (underlyingBraid w) 1 * pureAlgHom m R (correction R w)
  | [] => by rw [underlyingBraid, correction, map_one, mul_one]; rfl
  | (i, some false) :: w => by
    rw [resolution_cons, resolution_eq w]
    simp [letterResolution, underlyingBraid, correction, ← mul_assoc,
      MonoidAlgebra.single_mul_single]
  | (i, some true) :: w => by
    rw [resolution_cons, resolution_eq w]
    simp [letterResolution, underlyingBraid, correction, ← mul_assoc,
      MonoidAlgebra.single_mul_single]
  | (i, none) :: w => by
    rw [resolution_cons, resolution_eq w, correction, map_mul, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [pureAlgHom, map_neg, mapDomain_groupDelta]
    simp only [letterResolution, underlyingBraid, groupDelta, neg_sub, sub_mul, mul_sub, mul_one,
      MonoidAlgebra.single_mul_single]
    congr 2
    simp only [Subgroup.coe_subtype, Subgroup.coe_inv, bandElement]
    group

theorem pureResolution_eq {w : SingularWord m} {y : MonoidAlgebra R (pureBraidGroup m)}
    (h : resolution R w = pureAlgHom m R y) : pureResolution R w = y := by
  refine MonoidAlgebra.ext (Finsupp.ext fun p => ?_)
  rw [pureResolution, h]
  simp [pureAlgHom, Finsupp.mapDomain_apply Subtype.coe_injective]

theorem resolution_eq_pureAlgHom {w : SingularWord m} (hw : w.permutation = 1) :
    resolution R w = pureAlgHom m R
      (single ⟨underlyingBraid w, underlyingBraid_mem hw⟩ 1 * correction R w) := by
  rw [resolution_eq, map_mul]
  simp [pureAlgHom]

theorem pureResolution_eq_correction {w : SingularWord m} (hw : w.permutation = 1) :
    pureResolution R w = single ⟨underlyingBraid w, underlyingBraid_mem hw⟩ 1 * correction R w :=
  pureResolution_eq R (resolution_eq_pureAlgHom R hw)

theorem pureAlgHom_pureResolution {w : SingularWord m} (hw : w.permutation = 1) :
    pureAlgHom m R (pureResolution R w) = resolution R w := by
  rw [pureResolution_eq_correction R hw, ← resolution_eq_pureAlgHom R hw]

theorem pureResolution_append {u w : SingularWord m} (hu : u.permutation = 1)
    (hw : w.permutation = 1) :
    pureResolution R (u ++ w) = pureResolution R u * pureResolution R w := by
  refine pureResolution_eq R ?_
  rw [map_mul, pureAlgHom_pureResolution R hu, pureAlgHom_pureResolution R hw, resolution_append]

theorem chordDiagram_mem_degree : ∀ w : SingularWord m,
    w.chordDiagram R ∈ HorizontalChordAlgebra.degree R m w.doublePoints
  | [] => SetLike.one_mem_graded _
  | (i, none) :: w => by
    rw [chordDiagram, show doublePoints ((i, none) :: w) = 1 + doublePoints w by
      simp [doublePoints, Nat.add_comm]]
    exact SetLike.mul_mem_graded (HorizontalChordAlgebra.chord_mem_degree_one _ _)
      (chordDiagram_mem_degree w)
  | (i, some s) :: w => by
    rw [chordDiagram, show doublePoints ((i, some s) :: w) = doublePoints w by
      simp [doublePoints]]
    exact chordDiagram_mem_degree w

theorem realizes_correction : ∀ w : SingularWord m,
    Realizes w.doublePoints (w.chordDiagram R) (correction R w)
  | [] => by
    show Realizes 0 1 1
    simpa only [map_one] using Realizes.scalar (m := m) (1 : R)
  | (i, some s) :: w => by
    simpa [doublePoints, chordDiagram, correction] using realizes_correction w
  | (i, none) :: w => by
    rw [chordDiagram, correction, show doublePoints ((i, none) :: w) = 1 + doublePoints w by
      simp [doublePoints, Nat.add_comm]]
    refine Realizes.mul ?_ (realizes_correction w)
    set g := bandElement (underlyingBraid w)⁻¹ i
    have hg : IsBand ((permutation w).symm (left i)) ((permutation w).symm (right i)) g := by
      have := isBand_bandElement (underlyingBraid w)⁻¹ i
      rwa [map_inv, toPerm_underlyingBraid, Equiv.Perm.inv_def] at this
    refine (Realizes.chord hg).congr (Submodule.neg_mem _ (groupDelta_mem_one _)) ?_
    have := groupDelta_mul_sub_mem (R := R) g g⁻¹
    rw [mul_inv_cancel, groupDelta_one, zero_sub, Submodule.neg_mem_iff] at this
    rwa [sub_neg_eq_add]

theorem realizes_pureResolution {w : SingularWord m} (hw : w.permutation = 1) :
    Realizes w.doublePoints (w.chordDiagram R) (pureResolution R w) := by
  rw [pureResolution_eq_correction R hw]
  refine (realizes_correction R w).congr
    (mul_mem_augmentationPower_of_mem _ (realizes_correction R w).mem) ?_
  rw [← Submodule.neg_mem_iff, neg_sub]
  exact single_mul_sub_mem _ (realizes_correction R w).mem

theorem exists_word (b : BraidGroup m) :
    ∃ u : SingularWord m, u.doublePoints = 0 ∧ u.permutation = toPerm b ∧
      ∀ (S : Type) [CommRing S], resolution S u = single b 1 := by
  induction b using induction_on with
  | one => exact ⟨[], rfl, (map_one _).symm, fun S _ => by simp [resolution, MonoidAlgebra.one_def]⟩
  | σ_mul i b ih =>
    obtain ⟨u, h₁, h₂, h₃⟩ := ih
    refine ⟨(i, some true) :: u, by simpa [doublePoints] using h₁,
      by rw [permutation, h₂, map_mul, toPerm_σ], fun S _ => ?_⟩
    simp [resolution_cons, h₃, letterResolution, MonoidAlgebra.single_mul_single]
  | inv_σ_mul i b ih =>
    obtain ⟨u, h₁, h₂, h₃⟩ := ih
    refine ⟨(i, some false) :: u, by simpa [doublePoints] using h₁,
      by rw [permutation, h₂, map_mul, map_inv, toPerm_σ, Equiv.swap_inv], fun S _ => ?_⟩
    simp [resolution_cons, h₃, letterResolution, MonoidAlgebra.single_mul_single]

theorem mem_span_pureResolution_of_band (p : pureBraidGroup m) {a b : Fin m}
    {t : pureBraidGroup m} (h : IsBand a b t) {S : Type} [CommRing S] :
    ∃ w : SingularWord m, w.permutation = 1 ∧ w.doublePoints = 1 ∧
      w.pureResolution S = single p 1 * groupDelta t := by
  obtain ⟨u, i, rfl, -⟩ := h
  obtain ⟨x, x₁, x₂, x₃⟩ := exists_word (p : BraidGroup m)
  obtain ⟨y, y₁, y₂, y₃⟩ := exists_word u
  obtain ⟨z, z₁, z₂, z₃⟩ := exists_word u⁻¹
  refine ⟨x ++ (y ++ ([(i, some true), (i, none)] ++ z)), ?_, ?_, pureResolution_eq S ?_⟩
  · simp only [permutation_append, x₂, y₂, z₂, permutation, MonoidHom.mem_ker.mp p.2]
    simp [map_inv, Equiv.swap_mul_self]
  · simp only [doublePoints_append, x₁, y₁, z₁]
    simp [doublePoints]
  · rw [resolution_append, resolution_append, resolution_append, x₃, y₃, z₃, map_mul, pureAlgHom,
      mapDomain_groupDelta]
    simp [resolution, letterResolution, groupDelta, MonoidAlgebra.single_mul_single, mul_sub,
      sub_mul, bandElement, MonoidAlgebra.one_def, pow_two, mul_assoc]

theorem chordDiagram_append : ∀ (u w : SingularWord m), w.permutation = 1 →
    chordDiagram R (u ++ w) = chordDiagram R u * chordDiagram R w
  | [], w, _ => (one_mul _).symm
  | (i, some s) :: u, w, hw => chordDiagram_append u w hw
  | (i, none) :: u, w, hw => by
    rw [List.cons_append, chordDiagram, chordDiagram, chordDiagram_append u w hw,
      permutation_append, hw, mul_one, mul_assoc]

theorem chordDiagram_append_of_classical : ∀ (u w : SingularWord m), u.doublePoints = 0 →
    chordDiagram R (u ++ w) = chordDiagram R w
  | [], _, _ => rfl
  | (i, some s) :: u, w, hu =>
    chordDiagram_append_of_classical u w (by simpa [doublePoints] using hu)
  | (i, none) :: u, w, hu => by simp [doublePoints] at hu

theorem exists_word_chordDiagram : ∀ l : List (Fin m × Fin m), (∀ p ∈ l, p.1 ≠ p.2) →
    ∃ w : SingularWord m, w.permutation = 1 ∧ w.doublePoints = l.length ∧
      w.chordDiagram R = (l.map fun p => chord p.1 p.2).prod
  | [], _ => ⟨[], rfl, rfl, rfl⟩
  | (a, b) :: l, hl => by
    have hab : a ≠ b := hl (a, b) List.mem_cons_self
    obtain ⟨w, w₁, w₂, w₃⟩ := exists_word_chordDiagram l fun p hp =>
      hl p (List.mem_cons_of_mem _ hp)
    have hm : 2 ≤ m := by
      have := a.2; have := b.2; have := Fin.val_ne_of_ne hab; omega
    obtain ⟨u, hu⟩ := exists_toPerm_apply hm ![a, b] (by
      intro i j; fin_cases i <;> fin_cases j <;> simp [hab, hab.symm])
    obtain ⟨x, x₁, x₂, -⟩ := exists_word u
    obtain ⟨z, z₁, z₂, -⟩ := exists_word u⁻¹
    let i : Fin (m - 1) := ⟨0, by omega⟩
    have hp : permutation (x ++ (i, some true) :: (i, none) :: z) = 1 := by
      rw [permutation_append, permutation, permutation, x₂, z₂, map_inv,
        ← mul_assoc (Equiv.swap _ _), Equiv.swap_mul_self, one_mul, mul_inv_cancel]
    refine ⟨(x ++ (i, some true) :: (i, none) :: z) ++ w, ?_, ?_, ?_⟩
    · rw [permutation_append, hp, w₁, one_mul]
    · rw [doublePoints_append, doublePoints_append, x₁, w₂]
      simp only [doublePoints] at z₁ ⊢
      simp [z₁]
      omega
    · rw [chordDiagram_append R _ _ w₁, chordDiagram_append_of_classical R _ _ x₁, chordDiagram,
        chordDiagram, z₂, map_inv, Equiv.Perm.inv_def, Equiv.symm_symm,
        show chordDiagram R z = 1 by
          simpa [chordDiagram] using chordDiagram_append_of_classical R z [] z₁,
        mul_one, w₃, show toPerm u (left i) = a from hu 0,
        show toPerm u (right i) = b from hu 1, List.map_cons, List.prod_cons]

theorem augmentationPower_eq_span {S : Type} [CommRing S] (k : ℕ) :
    augmentationPower S (pureBraidGroup m) k =
      Submodule.span S {x | ∃ w : SingularWord m,
        w.permutation = 1 ∧ w.doublePoints = k ∧ w.pureResolution S = x} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · induction k with
    | zero =>
      intro x _
      induction x using MonoidAlgebra.induction_linear with
      | zero => exact Submodule.zero_mem _
      | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
      | single p r =>
        rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single]
        obtain ⟨u, u₁, u₂, u₃⟩ := exists_word (p : BraidGroup m)
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, ?_, u₁, pureResolution_eq S ?_⟩)
        · rw [u₂, MonoidHom.mem_ker.mp p.2]
        · rw [u₃ S, pureAlgHom]; simp
    | succ k ih =>
      rw [augmentationPower]
      refine (mul_le_mul' ih
        (augmentationIdeal_le_span_of_closure (closure_bands m))).trans ?_
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨w, w₁, w₂, rfl⟩, _, ⟨g, t, ⟨a, b, ht⟩, rfl⟩, rfl⟩
      obtain ⟨v, v₁, v₂, v₃⟩ := mem_span_pureResolution_of_band g ht (S := S)
      refine Submodule.subset_span ⟨w ++ v, ?_, ?_, ?_⟩
      · rw [permutation_append, w₁, v₁, one_mul]
      · rw [doublePoints_append, w₂, v₂]
      · rw [pureResolution_append S w₁ v₁, v₃]
  · rintro _ ⟨w, w₁, rfl, rfl⟩
    exact (realizes_pureResolution S w₁).mem

/-- The extension of an invariant of a class of braids, read through translation. -/
theorem linearCombination_subtypeDomain {A : Type*} [AddCommGroup A] (b : BraidGroup m)
    (v : BraidClass (toPerm b) → A) (y : MonoidAlgebra ℤ (pureBraidGroup m)) :
    Finsupp.linearCombination ℤ v
        ((single b 1 * pureAlgHom m ℤ y).coeff.subtypeDomain fun β => toPerm β = toPerm b) =
      groupAlgebraExtend (R := ℤ) (v ∘ BraidClass.translate b) y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, mul_zero, map_zero]
    exact map_zero _
  | add a c ha hc =>
    rw [map_add (pureAlgHom m ℤ), mul_add, map_add, ← ha, ← hc, MonoidAlgebra.coeff_add,
      Finsupp.subtypeDomain_add]
    exact map_add (Finsupp.linearCombination ℤ v) _ _
  | single p r =>
    have e : Finsupp.subtypeDomain (fun β => toPerm β = toPerm b)
        (Finsupp.single (b * (p : BraidGroup m)) r) =
          Finsupp.single (BraidClass.translate b p) r := by
      classical
      refine Finsupp.ext fun c => ?_
      show Finsupp.single (b * (p : BraidGroup m)) r c.1 =
        Finsupp.single (BraidClass.translate b p) r c
      rw [Finsupp.single_apply]
      exact (if_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ rfl rfl).trans
        (Finsupp.single_apply (a := BraidClass.translate b p) (a' := c) (b := r)).symm
    have h₁ : Finsupp.subtypeDomain (fun β => toPerm β = toPerm b)
        (single b 1 * pureAlgHom m ℤ (single p r)).coeff =
          Finsupp.single (BraidClass.translate b p) r := by
      simpa [pureAlgHom, MonoidAlgebra.single_mul_single] using e
    rw [groupAlgebraExtend_single]
    exact (congrArg (Finsupp.linearCombination ℤ v) h₁).trans
      (Finsupp.linearCombination_single ℤ _ _)

theorem isVassilievBraidInvariant_iff {A : Type*} [AddCommGroup A] (b : BraidGroup m) (k : ℕ)
    (v : BraidClass (toPerm b) → A) :
    IsVassilievBraidInvariant k v ↔
      IsVassilievMap k (groupAlgebraExtend (R := ℤ) (v ∘ BraidClass.translate b)) := by
  constructor
  · intro h x hx
    rw [augmentationPower_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, w₁, w₂, rfl⟩ := hx
      obtain ⟨u, u₁, u₂, u₃⟩ := exists_word b
      have := h (u ++ w) (by rw [permutation_append, u₂, w₁, mul_one])
        (by rw [doublePoints_append, u₁, w₂]; omega)
      rw [resolution_append, u₃ ℤ, ← pureAlgHom_pureResolution ℤ w₁,
        linearCombination_subtypeDomain] at this
      exact this
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  · intro h w hw hk
    have hp : b⁻¹ * underlyingBraid w ∈ pureBraidGroup m := by
      rw [pureBraidGroup, MonoidHom.mem_ker, map_mul, map_inv, toPerm_underlyingBraid, hw,
        inv_mul_cancel]
    rw [resolution_eq,
      show (single (underlyingBraid w) 1 : MonoidAlgebra ℤ (BraidGroup m)) =
        single b 1 * pureAlgHom m ℤ (single ⟨_, hp⟩ 1) by
          simp [pureAlgHom, MonoidAlgebra.single_mul_single],
      mul_assoc, ← map_mul, linearCombination_subtypeDomain]
    exact h _ (augmentationPower_antitone hk
      (mul_mem_augmentationPower_of_mem _ (realizes_correction ℤ w).mem))

end SingularWord

end Canon
