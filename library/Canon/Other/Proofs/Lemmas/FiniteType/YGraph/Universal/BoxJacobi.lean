import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxValue
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.HallWitt

/-!
# The IHX identity for boxes

The commutator of a box with a band at one of its positions is read as two boxes: the box moves to
a new ring with a meridian, and the band turns the linking of the meridian into a second box. The
cyclic product of the three double commutators of bands from one position lies in weight three, so
the three pairs of boxes add to zero: the IHX relation.

## Main results

* `Canon.BraidGroup.boxValue_jacobi`
-/

noncomputable section

namespace Canon

open scoped commutatorElement

namespace BraidGroup

open MonoidAlgebra

variable {m n : ℕ}

theorem coe_mem_pureSeries_iff {r : ℕ} {x : pureBraidGroup m} :
    (x : BraidGroup m) ∈ pureSeries m r ↔
      x ∈ (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries r := by
  refine ⟨fun h => ?_, coe_mem_pureSeries⟩
  rw [pureSeries, ← Subgroup.top_subtype_lowerCentralSeries] at h
  obtain ⟨y, hy, e⟩ := h
  rwa [← Subtype.ext (show (y : BraidGroup m) = x from e)]

theorem commutatorElement_mem_pureSeries {i j r : ℕ} {x y : BraidGroup m}
    (hx : x ∈ pureSeries m i) (hy : y ∈ pureSeries m j) (h : r ≤ i + j + 1) :
    ⁅x, y⁆ ∈ pureSeries m r := by
  lift x to pureBraidGroup m using pureSeries_le_pure m i hx
  lift y to pureBraidGroup m using pureSeries_le_pure m j hy
  exact coe_mem_pureSeries (r := r) (x := ⁅x, y⁆)
    (commutator_mem_lowerCentralSeries (coe_mem_pureSeries_iff.1 hx)
        (coe_mem_pureSeries_iff.1 hy) h)

/-- A band with two straight strands added is a band. -/
theorem exists_isBand_inclusion_two {a b : Fin m} {g : pureBraidGroup m} (h : IsBand a b g) :
    ∃ g' : pureBraidGroup (m + 2),
      (g' : BraidGroup (m + 2)) = inclusion (Nat.le_add_right m 2) g ∧
        IsBand (Fin.castLE (Nat.le_add_right m 2) a) (Fin.castLE (Nat.le_add_right m 2) b) g' :=
  ⟨pureInclusion (m + 1) (pureInclusion m g), by
    rw [coe_pureInclusion, coe_pureInclusion, inclusion_inclusion],
    h.pureInclusion.pureInclusion⟩

/-- A box with two straight strands added is the box at the same positions modulo weight two. -/
theorem inclusion_tripleBox_mul_inv_mem {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) :
    inclusion (Nat.le_add_right m 2) (tripleBox a b c) *
      (tripleBox (Fin.castLE (Nat.le_add_right m 2) a) (Fin.castLE (Nat.le_add_right m 2) b)
        (Fin.castLE (Nat.le_add_right m 2) c))⁻¹ ∈ pureSeries (m + 2) 2 := by
  obtain ⟨g, hg, hgb⟩ := exists_isBand_inclusion_two (isBand_chosenBand hab)
  obtain ⟨h, hh, hhb⟩ := exists_isBand_inclusion_two (isBand_chosenBand hbc)
  have := commutatorElement_mul_tripleBox_inv_mem hgb hhb
  simpa [tripleBox, commutatorElement_def, hg, hh] using this

/-- A band away from the positions of a box commutes with it modulo weight three. -/
theorem commutatorElement_tripleBox_mem {a b c u v : Fin m} {z : pureBraidGroup m} (hab : a ≠ b)
    (hbc : b ≠ c) (hz : IsBand u v z) (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hva : v ≠ a)
    (hvb : v ≠ b) (hvc : v ≠ c) :
    ⁅(z : BraidGroup m), tripleBox a b c⁆ ∈ pureSeries m 3 := by
  set g := chosenBand a b with hg
  set h := chosenBand b c with hh
  set K := (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries 3
  have hzg := hz.commutatorElement_mem_of_disjoint (isBand_chosenBand hab) hua hub hva hvb
  have hhz := (isBand_chosenBand hbc).commutatorElement_mem_of_disjoint hz hub.symm hvb.symm
    huc.symm hvc.symm
  have h₂ : ⁅⁅h, z⁆, g⁆ ∈ K :=
    commutator_mem_lowerCentralSeries hhz (Subgroup.mem_top g) (j := 0) le_rfl
  have h₃ : ⁅⁅z, g⁆, h⁆ ∈ K :=
    commutator_mem_lowerCentralSeries hzg (Subgroup.mem_top h) (j := 0) le_rfl
  have key : ⁅⁅g, h⁆, z⁆ * ⁅⁅h, z⁆, g⁆ * ⁅⁅z, g⁆, h⁆ ∈ K :=
    commutator_hallWitt (i := 0) (j := 0) (l := 0) (Subgroup.mem_top g) (Subgroup.mem_top h)
      (Subgroup.mem_top z)
  rw [Subgroup.mul_mem_cancel_right _ h₃, Subgroup.mul_mem_cancel_right _ h₂] at key
  have := coe_mem_pureSeries (K.inv_mem key)
  rw [commutatorElement_inv] at this
  simpa [tripleBox, commutatorElement_def, hg, hh] using this

/-- Conjugation by a pure braid keeps the classes. -/
theorem classMap_conj_pure (φ : Fin m → ℤ) {g : BraidGroup m} (hg : g ∈ pureBraidGroup m)
    (s : MonoidAlgebra ℚ (BraidGroup m)) :
    classMap m φ (of ℚ _ g * s * of ℚ _ g⁻¹) = classMap m φ s := by
  induction s using MonoidAlgebra.induction_on with
  | of y =>
    rw [← map_mul, ← map_mul, classMap_of, classMap_of]
    have := closureClass_conj y g⁻¹ φ
    rwa [inv_inv, map_inv, show toPerm g = 1 from hg, inv_one, Equiv.Perm.coe_one,
      Function.comp_id] at this
  | add a b ha hb => rw [mul_add, add_mul, map_add, ha, hb, map_add]
  | smul r a ha => rw [mul_smul_comm, smul_mul_assoc, map_smul, ha, map_smul]

/-- A conjugated product of augmentation elements is the product of the conjugates. -/
theorem of_mul_augmentationProd_mul_of {G : Type*} [Group G] (g : G) : ∀ l : List G,
    of ℚ G g * augmentationProd ℚ l * of ℚ G g⁻¹ =
      augmentationProd ℚ (l.map fun y => g * y * g⁻¹)
  | [] => by simp [augmentationProd, MonoidAlgebra.one_def]
  | x :: l => by
    have h : of ℚ G g⁻¹ * of ℚ G g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have e : of ℚ G (g * x * g⁻¹) - 1 = of ℚ G g * (of ℚ G x - 1) * of ℚ G g⁻¹ := by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
    rw [List.map_cons, augmentationProd_cons, augmentationProd_cons,
      ← of_mul_augmentationProd_mul_of g l, e]
    simp only [mul_assoc]
    rw [← mul_assoc (of ℚ G g⁻¹) (of ℚ G g), h, one_mul]

/-- A double commutator `c = x y⁻¹` minus one is `x - y` up to a product of higher weight. -/
theorem augmentationProd_commutator_step {G : Type*} [Group G] (P : MonoidAlgebra ℚ G)
    (l : List G) {c x y : G} (h : c * y = x) :
    P * augmentationProd ℚ l * (of ℚ G c - 1) = P * augmentationProd ℚ l * (of ℚ G x - 1) -
      P * augmentationProd ℚ l * (of ℚ G y - 1) - P * augmentationProd ℚ (l ++ [c, y]) := by
  rw [← h, map_mul, augmentationProd_append, augmentationProd_cons, augmentationProd_cons,
    show augmentationProd ℚ ([] : List G) = 1 from rfl]
  noncomm_ring

/-- Moving `e` before `w` splits the difference into products of augmentation elements. -/
theorem augmentationProd_conj_step {G : Type*} [Group G] (P : MonoidAlgebra ℚ G) (l : List G)
    (w e x : G) :
    P * augmentationProd ℚ l * (of ℚ G x - 1) -
        P * augmentationProd ℚ l * of ℚ G w * (of ℚ G (e * x) - 1) =
      -(P * augmentationProd ℚ (l ++ [w, x])) -
        P * augmentationProd ℚ (l ++ [w * e * w⁻¹, w * x]) -
          P * augmentationProd ℚ (l ++ [w * e * w⁻¹]) := by
  have h : of ℚ G w * of ℚ G (e * x) = of ℚ G (w * e * w⁻¹) * of ℚ G (w * x) := by
    rw [← map_mul, ← map_mul]
    congr 1
    group
  simp only [augmentationProd_append, augmentationProd_cons,
    show augmentationProd ℚ ([] : List G) = 1 from rfl]
  rw [mul_sub _ (of ℚ G (e * x)) 1, mul_assoc _ (of ℚ G w), h, map_mul (of ℚ G) w x]
  noncomm_ring

/-- The braid of a meridian `p` along the position `k` and of a ring `q` around it. -/
def meridianRing (k : Fin m) : BraidGroup (m + 2) :=
  ((chosenBand (Fin.castLE (Nat.le_add_right m 2) k) (Fin.last m).castSucc *
    (chosenBand (Fin.last m).castSucc (Fin.last (m + 1)))⁻¹ : pureBraidGroup (m + 2)) :
      BraidGroup (m + 2))

/-- The shape of a ring: a box on the position `a` is the box on a new ring `q` with a meridian
`p` along `a`. -/
def HasRings (m : ℕ) : Prop :=
  ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c → ∃ (A : BraidGroup (m + 2)) (x : BraidGroup m)
    (x' : BraidGroup (m + 2)),
    A * (meridianRing a)⁻¹ ∈ pureSeries (m + 2) 1 ∧
    x * (tripleBox a b c)⁻¹ ∈ pureSeries m 2 ∧
    x' * (tripleBox (Fin.last (m + 1)) (Fin.castLE (Nat.le_add_right m 2) b)
      (Fin.castLE (Nat.le_add_right m 2) c))⁻¹ ∈ pureSeries (m + 2) 2 ∧
    ∀ (φ : Fin m → ℤ) (X : BraidGroup m),
      closureClass (inclusion (Nat.le_add_right m 2) X * A) (Fin.snoc (Fin.snoc φ 0) 0) =
          closureClass X φ ∧
        closureClass (inclusion (Nat.le_add_right m 2) X * A * x') (Fin.snoc (Fin.snoc φ 0) 0) =
          closureClass (X * x) φ

/-- The commutator of a band `k c` with a meridian along `k`, seen after it, is the box at `c`, `k`
and the meridian, modulo weight two. -/
theorem conj_commutator_meridian_mul_inv_mem {k c : Fin m} {z : pureBraidGroup (m + 2)}
    (hz : IsBand (Fin.castLE (Nat.le_add_right m 2) k) (Fin.castLE (Nat.le_add_right m 2) c) z)
    {A : BraidGroup (m + 2)} (hA0 : A ∈ pureSeries (m + 2) 0)
    (hA : A * (meridianRing k)⁻¹ ∈ pureSeries (m + 2) 1) :
    A⁻¹ * ⁅(z : BraidGroup (m + 2)), A⁆ * A *
      (tripleBox (Fin.castLE (Nat.le_add_right m 2) c) (Fin.castLE (Nat.le_add_right m 2) k)
        (Fin.last m).castSucc)⁻¹ ∈ pureSeries (m + 2) 2 := by
  unfold meridianRing at hA
  set g := chosenBand (Fin.last m).castSucc (Fin.last (m + 1))
  set h := chosenBand (Fin.castLE (Nat.le_add_right m 2) k) (Fin.last m).castSucc
  have hgb : IsBand _ _ g := isBand_chosenBand (Fin.castSucc_ne_last _)
  have hhb : IsBand _ _ h := isBand_chosenBand (by simp [Fin.ext_iff]; omega)
  lift A to pureBraidGroup (m + 2) using hA0 with A'
  set K := (⊤ : Subgroup (pureBraidGroup (m + 2))).lowerCentralSeries 2
  have h₁ : ⁅z, A'⁆ * ⁅z, h * g⁻¹⁆⁻¹ ∈ K :=
    commutatorElement_congr_lowerCentralSeries (i := 0) (j := 0) (Subgroup.mem_top _)
      (Subgroup.mem_top _) (by simp) (coe_mem_pureSeries_iff.1 hA)
  have h₂ : ⁅z, g⁆ ∈ K := hz.commutatorElement_mem_of_disjoint hgb
    (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff]; omega)
  have h₃ : ⁅z, h * g⁻¹⁆ * ⁅z, h⁆⁻¹ ∈ K := by
    have := (inferInstance : K.Normal).conj_mem _ (K.inv_mem h₂) (⁅z, h⁆ * h * g⁻¹)
    convert this using 1
    simp only [commutatorElement_def]
    group
  have h₄ := commutatorElement_mul_tripleBox_inv_mem hz.symm hhb
  have h₅ := coe_mem_pureSeries (r := 2) (mul_mem h₁ h₃)
  have h₆ := commutatorElement_mem_pureSeries (r := 2) (inv_mem (A'.2 :
      (A' : BraidGroup (m + 2)) ∈ pureSeries (m + 2) 0))
    (commutatorElement_mem_pureSeries (z.2 : (z : BraidGroup (m + 2)) ∈ pureSeries (m + 2) 0)
      (A'.2 : (A' : BraidGroup (m + 2)) ∈ pureSeries (m + 2) 0) (r := 1)
      (show 1 ≤ 0 + 0 + 1 from le_rfl)) le_rfl
  have := mul_mem h₆ (mul_mem h₅ h₄)
  convert this using 1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def]
  group

/-- The positions of the boxes of one term: the old ones, then `c k p` and `q b a`. -/
def jacobiBoxes (rest : Fin n → Fin 3 → Fin m) (k a b c : Fin m) :
    Fin (n + 2) → Fin 3 → Fin (m + 2) :=
  Fin.snoc (Fin.snoc (fun i j => Fin.castLE (Nat.le_add_right m 2) (rest i j))
    ![Fin.castLE (Nat.le_add_right m 2) c, Fin.castLE (Nat.le_add_right m 2) k,
      (Fin.last m).castSucc])
    ![Fin.last (m + 1), Fin.castLE (Nat.le_add_right m 2) b, Fin.castLE (Nat.le_add_right m 2) a]

/-- A double commutator of bands from the position `k`, inserted with boxes, is minus the value of
two boxes joined by a meridian. -/
theorem exists_mk_classMap_commutator (hF : RespectsWeight) (hring : HasRings m) (φ : Fin m → ℤ)
    (β : BraidGroup m) (rest : Fin n → Fin 3 → Fin m)
    (hrest : ∀ i, rest i 0 ≠ rest i 1 ∧ rest i 1 ≠ rest i 2) {k a b c : Fin m} (hka : k ≠ a)
    (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ cc : pureBraidGroup m,
      cc * ⁅⁅chosenBand k a, chosenBand k b⁆, chosenBand k c⁆⁻¹ ∈
          (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries 3 ∧
      (Submodule.Quotient.mk (classMap m φ (of ℚ _ β *
          augmentationProd ℚ (List.ofFn fun i => tripleBox (rest i 0) (rest i 1) (rest i 2)) *
            (of ℚ _ (cc : BraidGroup m) - 1))) : YGraphQuotient (n + 2)) =
        -boxValue (Fin.snoc (Fin.snoc φ 0) 0)
          (inclusion (Nat.le_add_right m 2) β * meridianRing k) (jacobiBoxes rest k a b c) := by
  obtain ⟨A, x, x', hA, hx, hx', hcl⟩ := hring k b a hkb hka hab.symm
  set I := inclusion (Nat.le_add_right m 2)
  set φ' : Fin (m + 2) → ℤ := Fin.snoc (Fin.snoc φ 0) 0
  set Z := chosenBand k c with hZ
  obtain ⟨Z', hZ', hZb⟩ := exists_isBand_inclusion_two (isBand_chosenBand hkc)
  set l := List.ofFn fun i => tripleBox (rest i 0) (rest i 1) (rest i 2) with hl
  have hlen : l.length = n := List.length_ofFn
  have hlmem : ∀ y ∈ l, y ∈ pureSeries m 1 := fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact tripleBox_mem _ _ _
  -- the pieces are pure braids of known weight
  have hx1 : x ∈ pureSeries m 1 := by
    simpa using mul_mem (pureSeries_antitone m one_le_two hx) (tripleBox_mem k b a)
  have hx'1 : x' ∈ pureSeries (m + 2) 1 := by
    simpa using mul_mem (pureSeries_antitone _ one_le_two hx') (tripleBox_mem (Fin.last (m + 1))
      (Fin.castLE (Nat.le_add_right m 2) b) (Fin.castLE (Nat.le_add_right m 2) a))
  have hA0 : A ∈ pureSeries (m + 2) 0 := by
    have hm : meridianRing k ∈ pureSeries (m + 2) 0 := SetLike.coe_mem _
    have := mul_mem (pureSeries_antitone _ zero_le_one hA) hm
    rwa [meridianRing, inv_mul_cancel_right] at this
  have hZ0 : (Z : BraidGroup m) ∈ pureSeries m 0 := Z.2
  have hIZ : I (Z : BraidGroup m) ∈ pureSeries (m + 2) 0 := hZ' ▸ Z'.2
  lift x to pureBraidGroup m using pureSeries_le_pure m 1 hx1 with X
  refine ⟨⁅X, Z⁆, ?_, ?_⟩
  · -- the box `k b a` is the commutator of the bands `k a` and `k b`
    refine commutatorElement_congr_lowerCentralSeries (i := 1) (j := 0)
      (commutator_mem_lowerCentralSeries (Subgroup.mem_top _) (Subgroup.mem_top _)
        (i := 0) (j := 0) le_rfl) (Subgroup.mem_top _) ?_ (by simp)
    have h4 : ⁅chosenBand k b, chosenBand k a⁆ * ⁅chosenBand k b, chosenBand b a⁆ ∈
        (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries 2 :=
      (isBand_chosenBand hkb).commutatorElement_mul_mem (isBand_chosenBand hka)
        (isBand_chosenBand hab.symm) hka hab.symm
    have h5 : X * ⁅chosenBand k b, chosenBand b a⁆⁻¹ ∈
        (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries 2 := by
      rw [← coe_mem_pureSeries_iff]
      exact hx
    set K := (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries (1 + 1)
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h5
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul] at h4
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      mul_inv_eq_one.1 h5, ← commutatorElement_inv (chosenBand k b) (chosenBand k a),
      QuotientGroup.mk_inv, inv_inv, eq_inv_of_mul_eq_one_right h4, inv_mul_cancel]
  -- linear forms of the closure identities
  have hQ : ∀ s : MonoidAlgebra ℚ (BraidGroup m),
      classMap m φ (s * (of ℚ _ (X : BraidGroup m) - 1)) = classMap (m + 2) φ'
        (MonoidAlgebra.mapDomainRingHom ℚ I s * of ℚ _ A * (of ℚ _ x' - 1)) := by
    intro s
    induction s using MonoidAlgebra.induction_on with
    | of y =>
      rw [show MonoidAlgebra.mapDomainRingHom ℚ I (of ℚ _ y) = of ℚ _ (I y) by simp [of_apply],
        mul_sub, mul_one, mul_sub, mul_one, map_sub, map_sub, ← map_mul, ← map_mul, ← map_mul,
        classMap_of, classMap_of, classMap_of, classMap_of, (hcl φ y).1, (hcl φ y).2]
    | add a b ha hb => simp only [add_mul, map_add, ha, hb]
    | smul r a ha =>
      rw [smul_mul_assoc, map_smul, ha, show MonoidAlgebra.mapDomainRingHom ℚ I (r • a) =
        r • MonoidAlgebra.mapDomainRingHom ℚ I a from
          map_smul (MonoidAlgebra.mapDomainLinearMap ℚ ℚ I) r a, smul_mul_assoc, smul_mul_assoc,
        map_smul]
  set δ := ⁅I (Z : BraidGroup m), A⁆ with hδ
  set e := ⁅I (Z : BraidGroup m), x'⁆ with he
  set κ : BraidGroup (m + 2) → BraidGroup (m + 2) := fun y => A⁻¹ * y * A with hκ
  set L : List (BraidGroup (m + 2)) := l.map fun y => κ (I y) with hL
  have hLlen : L.length = n := by simp [hL, hlen]
  have hκmem : ∀ r y, y ∈ pureSeries (m + 2) r → κ y ∈ pureSeries (m + 2) r := fun r y hy => by
    simpa [hκ] using (normal_pureSeries (m + 2) r).conj_mem y hy A⁻¹
  have hboxI : ∀ i, I (tripleBox (rest i 0) (rest i 1) (rest i 2)) ∈ pureSeries (m + 2) 1 :=
    fun i => by
      have := mul_mem (pureSeries_antitone _ one_le_two
        (inclusion_tripleBox_mul_inv_mem (hrest i).1 (hrest i).2))
          (tripleBox_mem (Fin.castLE (Nat.le_add_right m 2) (rest i 0))
            (Fin.castLE (Nat.le_add_right m 2) (rest i 1))
            (Fin.castLE (Nat.le_add_right m 2) (rest i 2)))
      rwa [inv_mul_cancel_right] at this
  have hLmem : ∀ y ∈ L, y ∈ pureSeries (m + 2) 1 := fun y hy => by
    simp only [hL, hl, List.map_ofFn] at hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact hκmem 1 _ (hboxI i)
  have hδ1 : δ ∈ pureSeries (m + 2) 1 := commutatorElement_mem_pureSeries hIZ hA0 le_rfl
  have he3 : e ∈ pureSeries (m + 2) 3 := by
    set B := tripleBox (Fin.last (m + 1)) (Fin.castLE (Nat.le_add_right m 2) b)
      (Fin.castLE (Nat.le_add_right m 2) a)
    have h₁ : ⁅I (Z : BraidGroup m), x' * B⁻¹⁆ ∈ pureSeries (m + 2) 3 :=
      commutatorElement_mem_pureSeries hIZ hx' le_rfl
    have h₂ : ⁅I (Z : BraidGroup m), B⁆ ∈ pureSeries (m + 2) 3 := by
      rw [← hZ']
      refine commutatorElement_tripleBox_mem ?_ ?_ hZb ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Fin.ext_iff] <;> omega
    have := mul_mem h₁ ((normal_pureSeries (m + 2) 3).conj_mem _ h₂ (x' * B⁻¹))
    convert this using 1
    rw [he, commutatorElement_def, commutatorElement_def, commutatorElement_def]
    group
  -- conjugation by the band moves to the meridian
  have hIg : ∀ y, MonoidAlgebra.mapDomainRingHom ℚ I (of ℚ _ y) = of ℚ _ (I y) := fun y => by
    simp [of_apply]
  set s₀ := of ℚ _ β * augmentationProd ℚ l with hs₀
  set x'' := (Z : BraidGroup m) * X * (Z : BraidGroup m)⁻¹ with hx''
  set Is := MonoidAlgebra.mapDomainRingHom ℚ I s₀ with hIs
  have hT : classMap m φ (s₀ * (of ℚ _ x'' - 1)) = classMap (m + 2) φ'
      (Is * of ℚ _ (δ * A) * (of ℚ _ (e * x') - 1)) := by
    have e₁ : s₀ * (of ℚ _ x'' - 1) = of ℚ _ (Z : BraidGroup m) *
        (of ℚ _ (Z : BraidGroup m)⁻¹ * s₀ * of ℚ _ (Z : BraidGroup m) *
          (of ℚ _ (X : BraidGroup m) - 1)) * of ℚ _ (Z : BraidGroup m)⁻¹ := by
      simp only [mul_sub, sub_mul, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one,
        one_mul]
      simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, hx'']
    have e₂ : of ℚ _ (I (Z : BraidGroup m))⁻¹ * (Is * of ℚ _ (δ * A) * (of ℚ _ (e * x') - 1)) *
        of ℚ _ ((I (Z : BraidGroup m))⁻¹)⁻¹ = of ℚ _ (I (Z : BraidGroup m))⁻¹ * Is *
          of ℚ _ (I (Z : BraidGroup m)) * of ℚ _ A * (of ℚ _ x' - 1) := by
      simp only [mul_sub, sub_mul, mul_one, mul_assoc, ← map_mul, inv_inv]
      simp only [hδ, he, commutatorElement_def]
      congr 4 <;> group
    rw [e₁, classMap_conj_pure φ Z.2, hQ, map_mul (MonoidAlgebra.mapDomainRingHom ℚ I),
      map_mul (MonoidAlgebra.mapDomainRingHom ℚ I), hIg, hIg, map_inv I, ← e₂,
      classMap_conj_pure φ' (inv_mem hIZ)]
  -- the three errors have weight above `n + 2`
  have herr₁ : augmentationProd ℚ (l ++ [(⁅X, Z⁆ : pureBraidGroup m).1, x'']) ∈
      weightSubmodule ℚ (pureSeries m) (n + 2 + 1) := by
    refine augmentationProd_insert_mem (r := 2) (l₂ := [x'']) hlmem ?_
      (commutatorElement_mem_pureSeries hx1 hZ0 le_rfl) (by simp [hlen])
    simpa [hx''] using (normal_pureSeries m 1).conj_mem _ hx1 (Z : BraidGroup m)
  set w := κ δ with hw
  have herr₂ : ∀ t : List (BraidGroup (m + 2)), (∀ y ∈ t, y ∈ pureSeries (m + 2) 1) →
      augmentationProd ℚ (L ++ w * e * w⁻¹ :: t) ∈
        weightSubmodule ℚ (pureSeries (m + 2)) (n + 2 + 1) := fun t ht =>
    augmentationProd_insert_mem hLmem ht
      ((normal_pureSeries (m + 2) 3).conj_mem _ he3 w) (by rw [hLlen]; omega)
  set Q := (yGraphFiltration ℚ (n + 2 + 1)).mkQ
  have hQ0 : ∀ {m : ℕ} (φ : Fin m → ℤ) (β : BraidGroup m) {s : MonoidAlgebra ℚ (BraidGroup m)},
      s ∈ weightSubmodule ℚ (pureSeries m) (n + 2 + 1) →
        Q (classMap m φ (of ℚ _ β * s)) = 0 := fun φ β _ hs =>
    mk_classMap_eq_zero hF φ β hs
  have hR : Is * of ℚ _ A = of ℚ _ (I β * A) * augmentationProd ℚ L := by
    have := of_mul_augmentationProd_mul_of A⁻¹ (l.map I)
    rw [inv_inv, List.map_map] at this
    rw [hIs, hs₀, map_mul, hIg, mapDomain_augmentationProd, map_mul (of ℚ _), hL,
      show (fun y => κ (I y)) = (fun y => A⁻¹ * y * A) ∘ I from rfl, ← this]
    simp only [mul_assoc]
    rw [← mul_assoc (of ℚ _ A) (of ℚ _ A⁻¹), ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hdec₁ : of ℚ _ β * augmentationProd ℚ l * (of ℚ _ ((⁅X, Z⁆ : pureBraidGroup m) :
      BraidGroup m) - 1) = s₀ * (of ℚ _ (X : BraidGroup m) - 1) - s₀ * (of ℚ _ x'' - 1) -
        of ℚ _ β * augmentationProd ℚ (l ++ [(⁅X, Z⁆ : pureBraidGroup m).1, x'']) :=
    augmentationProd_commutator_step _ l (by simp [hx'', commutatorElement_def]; group)
  have hdec₂ : Is * of ℚ _ A * (of ℚ _ x' - 1) - Is * of ℚ _ (δ * A) * (of ℚ _ (e * x') - 1) =
      -(of ℚ _ (I β * A) * augmentationProd ℚ (L ++ [w, x'])) -
        of ℚ _ (I β * A) * augmentationProd ℚ (L ++ [w * e * w⁻¹, w * x']) -
          of ℚ _ (I β * A) * augmentationProd ℚ (L ++ [w * e * w⁻¹]) := by
    have hδA : of ℚ _ (δ * A) = of ℚ _ A * of ℚ _ w := by
      rw [← map_mul, hw, hκ]
      congr 1
      group
    rw [hδA, ← mul_assoc Is, hR]
    exact augmentationProd_conj_step _ L w e x'
  -- the band turns the meridian into the box `c k p`
  have hwbox := conj_commutator_meridian_mul_inv_mem hZb hA0 hA
  rw [hZ'] at hwbox
  rw [hdec₁]
  simp only [map_sub, Submodule.Quotient.mk_sub]
  show Q _ - Q _ - Q _ = _
  rw [hQ0 φ β herr₁, sub_zero, hQ, hT, ← map_sub, ← map_sub, hdec₂]
  simp only [map_sub, map_neg]
  rw [hQ0 φ' _ (herr₂ _ (by simp [hx'1, hκmem 1 δ hδ1, hw, mul_mem])), sub_zero,
    hQ0 φ' _ (herr₂ [] (by simp)), sub_zero]
  congr 1
  -- change to the chosen meridian and boxes
  have hmer : inclusion (Nat.le_add_right m 2) β * meridianRing k =
      I β * A * (A⁻¹ * meridianRing k) := by group; rfl
  rw [hmer, boxValue_mul hF φ' _ _ ?_, boxValue_eq_mk hF φ' _ _
    (Fin.snoc (Fin.snoc (fun i => κ (I (tripleBox (rest i 0) (rest i 1) (rest i 2)))) w) x') ?_]
  · show Q _ = Q _
    congr 3
    simp only [hL, hl, List.map_ofFn, List.ofFn_succ', List.concat_eq_append, Fin.snoc_castSucc,
      Fin.snoc_last, List.append_assoc, List.singleton_append, Function.comp_def]
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [jacobiBoxes] using hx'
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        simp only [jacobiBoxes, Fin.snoc_castSucc, Fin.snoc_last, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        exact hwbox
      | cast i =>
        simp only [jacobiBoxes, Fin.snoc_castSucc]
        have h₁ := commutatorElement_mem_pureSeries (r := 2) (inv_mem hA0) (hboxI i) le_rfl
        have := mul_mem h₁ (inclusion_tripleBox_mul_inv_mem (hrest i).1 (hrest i).2)
        convert this using 1
        simp only [hκ, commutatorElement_def, show I = inclusion (Nat.le_add_right m 2) from rfl]
        group
  · have h := (normal_pureSeries (m + 2) 1).conj_mem _ (inv_mem hA) A⁻¹
    convert h using 1
    simp only [meridianRing, mul_inv_rev, inv_inv]
    group

/-- Three terms add up to their product, up to products of higher weight. -/
theorem mul_sub_one_sum_eq {G : Type*} [Group G] (P : MonoidAlgebra ℚ G) (l : List G)
    (x y z : G) :
    P * augmentationProd ℚ l * (of ℚ G x - 1) + P * augmentationProd ℚ l * (of ℚ G y - 1) +
        P * augmentationProd ℚ l * (of ℚ G z - 1) =
      P * augmentationProd ℚ (l ++ [x * y * z]) - P * augmentationProd ℚ (l ++ [x, y * z]) -
        P * augmentationProd ℚ (l ++ [y, z]) := by
  simp only [augmentationProd_append, augmentationProd_cons,
    show augmentationProd ℚ ([] : List G) = 1 from rfl, map_mul]
  noncomm_ring

/-- The IHX relation for boxes: from one position `k` and three others, the three ways of joining
a box on two of them to a box on the third and `k` by a meridian add up to zero. -/
theorem boxValue_jacobi (hF : RespectsWeight) (hring : HasRings m) (φ : Fin m → ℤ)
    (β : BraidGroup m) (rest : Fin n → Fin 3 → Fin m)
    (hrest : ∀ i, rest i 0 ≠ rest i 1 ∧ rest i 1 ≠ rest i 2) {k a b c : Fin m} (hka : k ≠ a)
    (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    boxValue (Fin.snoc (Fin.snoc φ 0) 0) (inclusion (Nat.le_add_right m 2) β * meridianRing k)
        (jacobiBoxes rest k a b c) +
      boxValue (Fin.snoc (Fin.snoc φ 0) 0) (inclusion (Nat.le_add_right m 2) β * meridianRing k)
        (jacobiBoxes rest k b c a) +
      boxValue (Fin.snoc (Fin.snoc φ 0) 0) (inclusion (Nat.le_add_right m 2) β * meridianRing k)
        (jacobiBoxes rest k c a b) = 0 := by
  obtain ⟨u, hu, eu⟩ :=
    exists_mk_classMap_commutator hF hring φ β rest hrest hka hkb hkc hab hac hbc
  obtain ⟨v, hv, ev⟩ :=
    exists_mk_classMap_commutator hF hring φ β rest hrest hkb hkc hka hbc hab.symm hac.symm
  obtain ⟨w, hw, ew⟩ :=
    exists_mk_classMap_commutator hF hring φ β rest hrest hkc hka hkb hac.symm hbc.symm hab
  set K := (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries 3
  have h2 : ∀ {p q r : Fin m} {t : pureBraidGroup m},
      t * ⁅⁅chosenBand k p, chosenBand k q⁆, chosenBand k r⁆⁻¹ ∈ K →
        (t : BraidGroup m) ∈ pureSeries m 2 := fun {p q r t} h => by
    refine coe_mem_pureSeries ?_
    have h' : ⁅⁅chosenBand k p, chosenBand k q⁆, chosenBand k r⁆ ∈
        (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries 2 :=
      commutator_mem_lowerCentralSeries (i := 1) (j := 0)
        (commutator_mem_lowerCentralSeries (i := 0) (j := 0) (Subgroup.mem_top _)
          (Subgroup.mem_top _) le_rfl) (Subgroup.mem_top _) le_rfl
    have := mul_mem (Subgroup.lowerCentralSeries_antitone ⊤ (by omega : 2 ≤ 3) h) h'
    rwa [inv_mul_cancel_right] at this
  have h3 : ((u * v * w : pureBraidGroup m) : BraidGroup m) ∈ pureSeries m 3 := by
    refine coe_mem_pureSeries ?_
    have key := IsBand.commutatorElement_hallWitt (isBand_chosenBand hka) (isBand_chosenBand hka)
      (isBand_chosenBand hka) (isBand_chosenBand hkb) (isBand_chosenBand hkb)
      (isBand_chosenBand hkb) (isBand_chosenBand hkc) (isBand_chosenBand hkc)
      (isBand_chosenBand hkc)
    rw [← QuotientGroup.eq_one_iff (N := K), QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      mul_inv_eq_one] at hu hv hw
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul] at key ⊢
    rw [hu, hv, hw]
    exact key
  set l := List.ofFn fun i => tripleBox (rest i 0) (rest i 1) (rest i 2) with hl
  have hlen : l.length = n := List.length_ofFn
  have hlmem : ∀ y ∈ l, y ∈ pureSeries m 1 := fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact tripleBox_mem _ _ _
  have h1 : ∀ {t : BraidGroup m}, t ∈ pureSeries m 2 → t ∈ pureSeries m 1 :=
    fun h => pureSeries_antitone m one_le_two h
  have hvw : (v : BraidGroup m) * w ∈ pureSeries m 2 := mul_mem (h2 hv) (h2 hw)
  have z₁ := mk_classMap_eq_zero hF (n := n + 2) φ β (augmentationProd_insert_mem (r := 3)
    (l₁ := l) (l₂ := []) hlmem (by simp) h3 (by simp [hlen]))
  have z₂ := mk_classMap_eq_zero hF (n := n + 2) φ β (augmentationProd_insert_mem (r := 2)
    (l₁ := l) (l₂ := [(v : BraidGroup m) * w]) hlmem (by simpa using h1 hvw) (h2 hu)
    (by simp [hlen]))
  have z₃ := mk_classMap_eq_zero hF (n := n + 2) φ β (augmentationProd_insert_mem (r := 2)
    (l₁ := l) (l₂ := [(w : BraidGroup m)]) hlmem (by simpa using h1 (h2 hw)) (h2 hv)
    (by simp [hlen]))
  have key := congrArg (fun s => (Submodule.Quotient.mk (classMap m φ s) : YGraphQuotient (n + 2)))
    (mul_sub_one_sum_eq (of ℚ _ β) l (u : BraidGroup m) v w)
  simp only [map_add, map_sub, Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub, eu, ev, ew,
    ← Subgroup.coe_mul, z₁, z₃, sub_zero] at key
  rw [← Subgroup.coe_mul] at z₂
  rw [z₂, sub_zero] at key
  rw [← neg_eq_zero, neg_add, neg_add]
  exact key

end BraidGroup

end Canon
