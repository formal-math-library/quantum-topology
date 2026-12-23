import Canon.Other.Proofs.Lemmas.Algebra.GroupAlgebraWeight
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.PureSeries

/-!
# Boxes inserted in a closed braid, modulo the next step of the Y-graph filtration

A box at three positions is the commutator of two bands with the middle position in common. The
alternating sum over `n` boxes inserted in a braid is read in the quotient of the formal sums of
homology spheres by the step `n + 1` of the Y-graph filtration. There it depends only on the
positions of the boxes and on the braid modulo commutators of pure braids, and the Markov moves
carry it along. All this only uses that an insertion of weight `w` lies in the step `w`.

## Main definitions

* `Canon.BraidGroup.pureSeries`: the lower central series of the pure braids, among all braids.
* `Canon.BraidGroup.RespectsWeight`: insertions of weight `w` lie in the step `w`.
* `Canon.BraidGroup.boxValue`: the value of a braid with boxes at given positions.

## Main results

* `Canon.BraidGroup.boxValue_eq_mk`: any braids congruent to the boxes give the value.
* `Canon.BraidGroup.boxValue_mul`, `Canon.BraidGroup.boxValue_conj`,
  `Canon.BraidGroup.boxValue_stabilization`: invariance.
-/

noncomputable section

namespace Canon

open scoped commutatorElement

namespace BraidGroup

open MonoidAlgebra

variable {m n : ℕ}

/-- The lower central series of the pure braid group, inside the braid group. -/
def pureSeries (m r : ℕ) : Subgroup (BraidGroup m) :=
  (pureBraidGroup m).lowerCentralSeries r

theorem pureSeries_antitone (m : ℕ) : Antitone (pureSeries m) :=
  (pureBraidGroup m).lowerCentralSeries_antitone

instance normal_pureSeries (m r : ℕ) : (pureSeries m r).Normal := by
  have : (pureBraidGroup m).Normal := MonoidHom.normal_ker _
  induction r with
  | zero => exact this
  | succ r ih =>
    have : ((pureBraidGroup m).lowerCentralSeries r).Normal := ih
    exact Subgroup.commutator_normal _ _

theorem pureSeries_le_pure (m r : ℕ) : pureSeries m r ≤ pureBraidGroup m :=
  pureSeries_antitone m r.zero_le

theorem coe_mem_pureSeries {r : ℕ} {x : pureBraidGroup m}
    (h : x ∈ (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries r) :
    (x : BraidGroup m) ∈ pureSeries m r := by
  rw [pureSeries, ← Subgroup.top_subtype_lowerCentralSeries]
  exact ⟨x, h, rfl⟩

theorem commutator_pureSeries_one {a b : BraidGroup m} (ha : a ∈ pureSeries m 1)
    (hb : b ∈ pureSeries m 1) : ⁅a, b⁆ ∈ pureSeries m 3 := by
  rw [pureSeries, ← Subgroup.top_subtype_lowerCentralSeries] at ha hb ⊢
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨⁅x, y⁆, commutator_mem_lowerCentralSeries hx hy (i := 1) (j := 1) le_rfl,
    map_commutatorElement _ x y⟩

/-- The commutators of pure braids are the term `1`. -/
theorem commutator_eq_pureSeries (m : ℕ) :
    ⁅pureBraidGroup m, pureBraidGroup m⁆ = pureSeries m 1 :=
  rfl

/-- A chosen band at two positions, `1` at a repeated one. -/
def chosenBand (a b : Fin m) : pureBraidGroup m :=
  if h : a ≠ b then (exists_isBand h).choose else 1

theorem isBand_chosenBand {a b : Fin m} (h : a ≠ b) : IsBand a b (chosenBand a b) := by
  rw [chosenBand, dif_pos h]
  exact (exists_isBand h).choose_spec

/-- The box at three positions: the commutator of two bands with the middle one in common. -/
def tripleBox (a b c : Fin m) : BraidGroup m :=
  ((⁅chosenBand a b, chosenBand b c⁆ : pureBraidGroup m) : BraidGroup m)

theorem tripleBox_mem (a b c : Fin m) : tripleBox a b c ∈ pureSeries m 1 :=
  coe_mem_pureSeries (commutator_mem_lowerCentralSeries (Subgroup.mem_top _) (Subgroup.mem_top _)
    (i := 0) (j := 0) le_rfl)

/-- Any two bands at the same positions give the box modulo weight two. -/
theorem commutatorElement_mul_tripleBox_inv_mem {a b c : Fin m} {g h : pureBraidGroup m}
    (hg : IsBand a b g) (hh : IsBand b c h) :
    ((⁅g, h⁆ : pureBraidGroup m) : BraidGroup m) * (tripleBox a b c)⁻¹ ∈ pureSeries m 2 :=
  coe_mem_pureSeries
    ((isBand_chosenBand hg.ne).commutatorElement_congr hg (isBand_chosenBand hh.ne) hh)

/-- A conjugated box is the box at the permuted positions modulo weight two. -/
theorem conj_tripleBox_mul_inv_mem {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c)
    (u : BraidGroup m) :
    u * tripleBox a b c * u⁻¹ * (tripleBox (toPerm u a) (toPerm u b) (toPerm u c))⁻¹ ∈
      pureSeries m 2 := by
  have hN : (pureBraidGroup m).Normal := MonoidHom.normal_ker _
  let g : pureBraidGroup m := ⟨_, hN.conj_mem _ (chosenBand a b).2 u⟩
  let h : pureBraidGroup m := ⟨_, hN.conj_mem _ (chosenBand b c).2 u⟩
  have := commutatorElement_mul_tripleBox_inv_mem ((isBand_chosenBand hab).conj_of_eq u g rfl)
    ((isBand_chosenBand hbc).conj_of_eq u h rfl)
  convert this using 2
  simp [g, h, tripleBox, commutatorElement_def]
  group

/-- A box with a straight strand added is a box modulo weight two. -/
theorem inclusion_succ_tripleBox_mul_inv_mem {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) :
    inclusion m.le_succ (tripleBox a b c) *
      (tripleBox a.castSucc b.castSucc c.castSucc)⁻¹ ∈ pureSeries (m + 1) 2 := by
  have := commutatorElement_mul_tripleBox_inv_mem (isBand_chosenBand hab).pureInclusion
    (isBand_chosenBand hbc).pureInclusion
  rwa [← map_commutatorElement, coe_pureInclusion] at this

/-- Insertions of weight `w` lie in the step `w` of the Y-graph filtration. -/
def RespectsWeight : Prop :=
  ∀ (m : ℕ) (φ : Fin m → ℤ) (β : BraidGroup m) (w : ℕ),
    ∀ a ∈ weightSubmodule ℚ (pureSeries m) w,
      classMap m φ (of ℚ _ β * a) ∈ yGraphFiltration ℚ w

variable (n) in
/-- The formal sums of homology spheres modulo the step `n + 1` of the Y-graph filtration. -/
abbrev YGraphQuotient : Type 1 :=
  (HomologySphereClass →₀ ℚ) ⧸ yGraphFiltration ℚ (n + 1)

/-- The value of the braid `β`, framed by `φ`, with `n` boxes at the positions `t`. -/
def boxValue (φ : Fin m → ℤ) (β : BraidGroup m) (t : Fin n → Fin 3 → Fin m) : YGraphQuotient n :=
  Submodule.Quotient.mk (classMap m φ (of ℚ _ β *
    augmentationProd ℚ (List.ofFn fun i => tripleBox (t i 0) (t i 1) (t i 2))))

/-- An insertion of weight above `n` vanishes in the quotient. -/
theorem mk_classMap_eq_zero (hF : RespectsWeight) (φ : Fin m → ℤ) (β : BraidGroup m)
    {a : MonoidAlgebra ℚ (BraidGroup m)} (ha : a ∈ weightSubmodule ℚ (pureSeries m) (n + 1)) :
    (Submodule.Quotient.mk (classMap m φ (of ℚ _ β * a)) : YGraphQuotient n) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (hF m φ β (n + 1) a ha)

/-- Any braids congruent to the boxes modulo weight two give the value. -/
theorem boxValue_eq_mk (hF : RespectsWeight) (φ : Fin m → ℤ) (β : BraidGroup m)
    (t : Fin n → Fin 3 → Fin m) (x : Fin n → BraidGroup m)
    (hx : ∀ i, x i * (tripleBox (t i 0) (t i 1) (t i 2))⁻¹ ∈ pureSeries m 2) :
    boxValue φ β t =
      Submodule.Quotient.mk (classMap m φ (of ℚ _ β * augmentationProd ℚ (List.ofFn x))) := by
  have key : augmentationProd ℚ (List.ofFn x) -
      augmentationProd ℚ (List.ofFn fun i => tripleBox (t i 0) (t i 1) (t i 2)) ∈
        weightSubmodule ℚ (pureSeries m) (n + 1) := by
    have h := augmentationProd_sub_mem_of_forall₂ (R := ℚ) (N := pureSeries m)
      (pureSeries_antitone m one_le_two) (l := List.ofFn x)
      (l' := List.ofFn fun i => tripleBox (t i 0) (t i 1) (t i 2))
      (List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => ⟨by simp [tripleBox_mem], by simpa using hx _⟩⟩)
    simpa using h
  have := mk_classMap_eq_zero hF φ β key
  rw [mul_sub, map_sub, Submodule.Quotient.mk_sub, sub_eq_zero] at this
  exact this.symm

/-- A commutator of pure braids multiplied to the braid keeps the value. -/
theorem boxValue_mul (hF : RespectsWeight) (φ : Fin m → ℤ) (β : BraidGroup m)
    (t : Fin n → Fin 3 → Fin m) {k : BraidGroup m} (hk : k ∈ pureSeries m 1) :
    boxValue φ (β * k) t = boxValue φ β t := by
  set l := List.ofFn fun i => tripleBox (t i 0) (t i 1) (t i 2)
  have hl : l.length = n := List.length_ofFn
  have key : augmentationProd ℚ (k :: l) ∈ weightSubmodule ℚ (pureSeries m) (n + 1) := by
    refine augmentationProd_insert_mem (r := 1) (l₁ := []) (by simp) (fun y hy => ?_) hk
      (by simp; omega)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact tripleBox_mem _ _ _
  have := mk_classMap_eq_zero hF φ β key
  rw [augmentationProd_cons, sub_mul, one_mul, mul_sub, map_sub, Submodule.Quotient.mk_sub,
    sub_eq_zero, ← mul_assoc, ← map_mul] at this
  exact this

/-- Insertions that give the same classes term by term give the same sums. -/
theorem classMap_hom_eq {m' : ℕ} {G : Type*} [Monoid G] {φ : Fin m → ℤ} {φ' : Fin m' → ℤ}
    {β c : BraidGroup m} {β' c' : BraidGroup m'} (h : G →* BraidGroup m) (h' : G →* BraidGroup m')
    (hc : ∀ y, closureClass (β * h y * c) φ = closureClass (β' * h' y * c') φ')
    (a : MonoidAlgebra ℚ G) :
    classMap m φ (of ℚ _ β * MonoidAlgebra.mapDomainRingHom ℚ h a * of ℚ _ c) =
      classMap m' φ' (of ℚ _ β' * MonoidAlgebra.mapDomainRingHom ℚ h' a * of ℚ _ c') := by
  induction a using MonoidAlgebra.induction_on with
  | of y =>
    have e : ∀ {k : ℕ} (g : G →* BraidGroup k),
        MonoidAlgebra.mapDomainRingHom ℚ g (of ℚ _ y) = of ℚ _ (g y) := fun g => by simp [of_apply]
    rw [e, e, ← map_mul, ← map_mul, ← map_mul, ← map_mul, classMap_of, classMap_of, hc]
  | add a b ha hb =>
    rw [map_add, mul_add, add_mul, map_add, ha, hb, map_add, mul_add, add_mul, map_add]
  | smul r a ha =>
    have e : ∀ {k : ℕ} (g : G →* BraidGroup k),
        MonoidAlgebra.mapDomainRingHom ℚ g (r • a) = r • MonoidAlgebra.mapDomainRingHom ℚ g a :=
      fun g => map_smul (MonoidAlgebra.mapDomainLinearMap ℚ ℚ g) r a
    rw [e, e, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, ha]

/-- Products of augmentation elements are carried along by homomorphisms. -/
theorem mapDomain_augmentationProd {G H : Type*} [Group G] [Group H] (h : G →* H) (l : List G) :
    MonoidAlgebra.mapDomainRingHom ℚ h (augmentationProd ℚ l) = augmentationProd ℚ (l.map h) := by
  induction l with
  | nil => simp [augmentationProd]
  | cons x l ih =>
    rw [List.map_cons, augmentationProd_cons, augmentationProd_cons, map_mul, ih, map_sub, map_one]
    simp [of_apply]

/-- If two images of one family of braids are boxes and give, term by term, the same classes then
the two values agree. -/
theorem boxValue_eq_of_homs (hF : RespectsWeight) {m' : ℕ} {G : Type*} [Group G]
    {φ : Fin m → ℤ} {φ' : Fin m' → ℤ} {β : BraidGroup m} {β' : BraidGroup m'}
    {t : Fin n → Fin 3 → Fin m} {t' : Fin n → Fin 3 → Fin m'} (h : G →* BraidGroup m)
    (h' : G →* BraidGroup m') (x : Fin n → G)
    (hc : ∀ y, closureClass (β * h y) φ = closureClass (β' * h' y) φ')
    (ht : ∀ i, h (x i) * (tripleBox (t i 0) (t i 1) (t i 2))⁻¹ ∈ pureSeries m 2)
    (ht' : ∀ i, h' (x i) * (tripleBox (t' i 0) (t' i 1) (t' i 2))⁻¹ ∈ pureSeries m' 2) :
    boxValue φ β t = boxValue φ' β' t' := by
  have key := classMap_hom_eq (c := 1) (c' := 1) h h' (by simpa using hc)
    (augmentationProd ℚ (List.ofFn x))
  rw [map_one, map_one, mul_one, mul_one, mapDomain_augmentationProd, mapDomain_augmentationProd,
    List.map_ofFn, List.map_ofFn] at key
  rw [boxValue_eq_mk hF φ β t _ ht, boxValue_eq_mk hF φ' β' t' _ ht']
  exact congrArg Submodule.Quotient.mk key

/-- A map of braids that keeps the classes and carries boxes to boxes carries the value along. -/
theorem boxValue_eq_of_hom (hF : RespectsWeight) {m' : ℕ} {φ : Fin m → ℤ} {φ' : Fin m' → ℤ}
    {β : BraidGroup m} {β' : BraidGroup m'} {t : Fin n → Fin 3 → Fin m}
    {t' : Fin n → Fin 3 → Fin m'} (h : BraidGroup m →* BraidGroup m')
    (hc : ∀ y, closureClass (β * y) φ = closureClass (β' * h y) φ')
    (ht : ∀ i, h (tripleBox (t i 0) (t i 1) (t i 2)) *
      (tripleBox (t' i 0) (t' i 1) (t' i 2))⁻¹ ∈ pureSeries m' 2) :
    boxValue φ β t = boxValue φ' β' t' :=
  boxValue_eq_of_homs hF (MonoidHom.id _) h (fun i => tripleBox (t i 0) (t i 1) (t i 2)) hc
    (fun _ => by simp [one_mem]) ht

/-- Conjugation carries the boxes with the strands. -/
theorem boxValue_conj (hF : RespectsWeight) (φ : Fin m → ℤ) (β g : BraidGroup m)
    (t : Fin n → Fin 3 → Fin m) (ht : ∀ i, t i 0 ≠ t i 1 ∧ t i 1 ≠ t i 2) :
    boxValue (φ ∘ toPerm g) (g⁻¹ * β * g) (fun i k => (toPerm g).symm (t i k)) =
      boxValue φ β t := by
  refine (boxValue_eq_of_hom hF (MulAut.conj g⁻¹).toMonoidHom (fun y => ?_) fun i => ?_).symm
  · rw [← closureClass_conj (β * y) g]
    congr 1
    simp [mul_assoc]
  · have := conj_tripleBox_mul_inv_mem (ht i).1 (ht i).2 g⁻¹
    simpa [Equiv.Perm.inv_def] using this

/-- Stabilisation away from the boxes keeps the value. -/
theorem boxValue_stabilization (hF : RespectsWeight) (φ : Fin (m + 1) → ℤ)
    (β : BraidGroup (m + 1)) (o : Bool) (t : Fin n → Fin 3 → Fin (m + 1))
    (ht : ∀ i, t i 0 ≠ t i 1 ∧ t i 1 ≠ t i 2) (hlast : ∀ i k, t i k ≠ Fin.last m) :
    boxValue (Fin.snoc φ (φ (Fin.last m))) (stabilization m.succ_pos β o)
      (fun i k => (t i k).castSucc) = boxValue φ β t := by
  obtain ⟨s, hs, hsπ⟩ : ∃ s : BraidGroup (m + 2),
      (∀ y, stabilization m.succ_pos y o = inclusion (m + 1).le_succ y * s) ∧
        toPerm s = Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) :=
    ⟨_, fun _ => rfl, by cases o <;> simp [Equiv.Perm.inv_def] <;> rfl⟩
  refine (boxValue_eq_of_hom hF
    ((MulAut.conj s⁻¹).toMonoidHom.comp (inclusion (m + 1).le_succ)) (fun y => ?_) fun i => ?_).symm
  · rw [← closureClass_stabilization (β * y) φ o, hs, hs, map_mul]
    congr 1
    simp [mul_assoc]
  · obtain ⟨h₁, h₂⟩ := ht i
    have hfix : ∀ k, toPerm s⁻¹ (t i k).castSucc = (t i k).castSucc := fun k => by
      rw [map_inv, hsπ, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne
        (fun e => hlast i k (Fin.castSucc_injective _ e)) (Fin.castSucc_ne_last _)]
    have hincl := inclusion_succ_tripleBox_mul_inv_mem h₁ h₂
    have hconj := conj_tripleBox_mul_inv_mem
      (a := (t i 0).castSucc) (b := (t i 1).castSucc) (c := (t i 2).castSucc)
      (by simpa using h₁) (by simpa using h₂) s⁻¹
    rw [hfix, hfix, hfix] at hconj
    have := mul_mem ((normal_pureSeries (m + 2) 2).conj_mem _ hincl s⁻¹) hconj
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this ⊢
    convert this using 1
    group

end BraidGroup

end Canon
