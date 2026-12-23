import Canon.Lemmas.WFoam.SKTG.Intertwine

/-!
# When two maps of knotted trivalent graphs agree

Let `F` and `G` intertwine the operations of signed knotted trivalent graphs, with one value in
degree `0` on all graphs of one skeleton, and let them agree below degree `m`. Their difference
in degree `m` vanishes on the square of the augmentation ideal. On the ideal it is then read
through the term with one chord of a homomorphic expansion, so it vanishes as soon as it does on
the diagrams with one chord and on one graph of every skeleton.

## Main results

* `WFoamB.SKTG.augPow_spec`.
* `WFoamB.SKTG.chordSpace_le_agreeing`, `WFoamB.SKTG.eq_of_agreeing`.
* `WFoamB.SKTG.eq_of_forall_agreeing`.
-/

namespace WFoamB

namespace SKTG

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {U : Op₁ × Kind → W →ₗ[K] W} {B : Sym₂ → W →ₗ[K] W →ₗ[K] W}
  {F G : ∀ α, sKTG.Obj α → ℕ → W} {m : ℕ}

/-- Families that agree in a degree agree on combinations in that degree. -/
theorem extend_congr {j : ℕ} (h : ∀ α x, F α x j = G α x j) (α : sKTGSig.Kind)
    (f : sKTG.Obj α →₀ K) : sKTG.extend K F α f j = sKTG.extend K G α f j :=
  Finsupp.sum_congr fun x _ => by rw [h]

/-- A value that depends on the skeleton alone vanishes on combinations with sum zero. -/
theorem extend_zero_eq_zero (h : ∀ α (x y : sKTG.Obj α), F α x 0 = F α y 0) {α : sKTGSig.Kind}
    {f : sKTG.Obj α →₀ K} (hf : (f.sum fun _ c => c) = 0) : sKTG.extend K F α f 0 = 0 := by
  rcases isEmpty_or_nonempty (sKTG.Obj α) with he | ⟨⟨y⟩⟩
  · exact Finset.sum_eq_zero fun x _ => (IsEmpty.false x).elim
  · refine (Finsupp.sum_congr (g2 := fun _ c => c • F α y 0) fun x _ => by rw [h α x y]).trans ?_
    rw [Finsupp.sum, ← Finset.sum_smul]
    exact (congrArg (· • F α y 0) hf).trans (zero_smul K _)

/-- In degree `0` the extension vanishes on the augmentation ideal, and in degree `m` the
extensions agree on its square. -/
theorem augPow_spec (hF0 : Intertwines U B F 0)
    (hF : Intertwines U B F m) (hG : Intertwines U B G m)
    (h0 : ∀ α (x y : sKTG.Obj α), F α x 0 = F α y 0)
    (hm : ∀ j < m, ∀ α x, F α x j = G α x j) (hz : ∀ α x, F α x 0 = G α x 0)
    {k : ℕ} {α : sKTGSig.Kind} {f : sKTG.Obj α →₀ K} (h : f ∈ sKTG.augSubmodule K k α) :
    (1 ≤ k → sKTG.extend K F α f 0 = 0) ∧
      (2 ≤ k → sKTG.extend K F α f m = sKTG.extend K G α f m) := by
  classical
  induction h with
  | zero k α => exact ⟨fun _ => Finsupp.sum_zero_index, fun _ => by simp [AlgStructure.extend]⟩
  | all α f => exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | aug α f h => exact ⟨fun _ => extend_zero_eq_zero h0 h, fun h => absurd h (by decide)⟩
  | add k α f g _ _ hf hg =>
    have e : ∀ (F : ∀ α, sKTG.Obj α → ℕ → W) j, sKTG.extend K F α (f + g) j =
        sKTG.extend K F α f j + sKTG.extend K F α g j := fun F j =>
      Finsupp.sum_add_index (fun _ _ => zero_smul K _) fun _ _ _ _ => add_smul _ _ _
    exact ⟨fun h => by rw [e, hf.1 h, hg.1 h, add_zero],
      fun h => by rw [e, e, hf.2 h, hg.2 h]⟩
  | smul k α c f _ hf =>
    have e : ∀ (F : ∀ α, sKTG.Obj α → ℕ → W) j, sKTG.extend K F α (c • f) j =
        c • sKTG.extend K F α f j := fun F j => by
      simp [AlgStructure.extend, Finsupp.sum_smul_index', Finsupp.smul_sum, smul_smul]
    exact ⟨fun h => by rw [e, hf.1 h, smul_zero], fun h => by rw [e, e, hf.2 h]⟩
  | anti k α f _ hf => exact ⟨fun h => hf.1 (by omega), fun h => hf.2 (by omega)⟩
  | op β n f _ ih =>
    rcases β with i | j
    · have hn : ∑ l, n l = n ⟨0, Nat.zero_lt_one⟩ := Finset.sum_singleton _ _
      obtain ⟨a1, a2⟩ := ih ⟨0, Nat.zero_lt_one⟩
      exact ⟨fun h => (hF0.extend_unary i f).trans
          ((congrArg (U i) (a1 (hn ▸ h))).trans (map_zero _)),
        fun h => ((hF.extend_unary i f).trans (congrArg (U i) (a2 (hn ▸ h)))).trans
          (hG.extend_unary i f).symm⟩
    · obtain ⟨a1, a2⟩ := ih ⟨0, Nat.zero_lt_two⟩
      obtain ⟨b1, b2⟩ := ih ⟨1, Nat.one_lt_two⟩
      have hn : ∑ l, n l = n ⟨0, Nat.zero_lt_two⟩ + n ⟨1, Nat.one_lt_two⟩ := Fin.sum_univ_two _
      have hA : ∀ l, l < m ∨ l = 0 → ∀ α (p : sKTG.Obj α →₀ K),
          sKTG.extend K F α p l = sKTG.extend K G α p l := fun l hl α p =>
        hl.elim (fun hl => extend_congr (hm l hl) α p) fun hl => hl ▸ extend_congr hz α p
      refine ⟨fun h => ?_, fun h => ?_⟩
      · refine (hF0.extend_binary j f).trans ?_
        rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        rcases Nat.eq_zero_or_pos (n ⟨0, Nat.zero_lt_two⟩) with e | e
        · exact (congrArg (B j _) (b1 (by omega))).trans (map_zero _)
        · exact (congrArg (fun z => B j z _) (a1 e)).trans (LinearMap.map_zero₂ _ _)
      · refine ((hF.extend_binary j f).trans (Finset.sum_congr rfl fun t ht => ?_)).trans
          (hG.extend_binary j f).symm
        have htm := Finset.mem_antidiagonal.1 ht
        rcases Nat.eq_zero_or_pos t.1 with e₁ | e₁
        · rw [e₁, show t.2 = m by omega]
          have ez := hA 0 (Or.inr rfl) _ (f ⟨0, Nat.zero_lt_two⟩)
          rcases Nat.eq_zero_or_pos (n ⟨0, Nat.zero_lt_two⟩) with e | e
          · exact congrArg₂ (fun a b => B j a b) ez (b2 (by omega))
          · refine ((congrArg (fun z => B j z _) (a1 e)).trans (LinearMap.map_zero₂ _ _)).trans ?_
            exact ((congrArg (fun z => B j z _) (ez.symm.trans (a1 e))).trans
              (LinearMap.map_zero₂ _ _)).symm
        rcases Nat.eq_zero_or_pos t.2 with e₂ | e₂
        · rw [e₂, show t.1 = m by omega]
          have ez := hA 0 (Or.inr rfl) _ (f ⟨1, Nat.one_lt_two⟩)
          rcases Nat.eq_zero_or_pos (n ⟨1, Nat.one_lt_two⟩) with e | e
          · exact congrArg₂ (fun a b => B j a b) (a2 (by omega)) ez
          · refine ((congrArg (B j _) (b1 e)).trans (map_zero _)).trans ?_
            exact ((congrArg (B j _) (ez.symm.trans (b1 e))).trans (map_zero _)).symm
        exact congrArg₂ (fun a b => B j a b) (hA t.1 (Or.inl (by omega)) _ _)
          (hA t.2 (Or.inl (by omega)) _ _)

variable {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}

/-- The one chord terms of the combinations with sum zero on which `F` and `G` agree in degree
`m`. -/
noncomputable def Agreeing (Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m)
    (F G : ∀ α, sKTG.Obj α → ℕ → W) (m : ℕ) (α : sKTGSig.Kind) :
    Submodule K (ChordSpace.Raw K) :=
  (sKTG.augSubmodule K 1 α ⊓ LinearMap.eqLocus
      (Finsupp.linearCombination K fun x => F α x m)
      (Finsupp.linearCombination K fun x => G α x m)).map
    (Finsupp.linearCombination K fun x => ((Z α x 1).1 : ChordSpace.Raw K))

/-- An element of `WFoamB.SKTG.Agreeing`. -/
theorem mem_agreeing {α : sKTGSig.Kind} {a : ChordSpace.Raw K} :
    a ∈ Agreeing Z F G m α ↔ ∃ f ∈ sKTG.augSubmodule K 1 α,
      sKTG.extend K F α f m = sKTG.extend K G α f m ∧
        (sKTG.extend K Z α f 1).1 = a := by
  have e : ∀ f : sKTG.Obj α →₀ K, (sKTG.extend K Z α f 1).1 =
      Finsupp.linearCombination K (fun x => ((Z α x 1).1 : ChordSpace.Raw K)) f := fun f => by
    simp [AlgStructure.extend, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [e]
  exact ⟨fun ⟨f, ⟨h1, h2⟩, h3⟩ => ⟨f, h1, h2, h3⟩, fun ⟨f, h1, h2, h3⟩ => ⟨f, ⟨h1, h2⟩, h3⟩⟩

variable (hZ : IsHomomorphicExpansionU K Z) (hF0 : Intertwines U B F 0) (hF : Intertwines U B F m)
  (hG : Intertwines U B G m) (h0 : ∀ α (x y : sKTG.Obj α), F α x 0 = F α y 0)
  (hm : ∀ j < m, ∀ α x, F α x j = G α x j) (hz : ∀ α x, F α x 0 = G α x 0)

include hZ in
/-- Every combination of chord diagrams of degree `k` is the term of degree `k` of the value of
a combination in the `k`-th power of the ideal. -/
theorem exists_extend_eq {k : ℕ} {α : sKTGSig.Kind} (a : ChordSpace K α k) :
    ∃ f ∈ sKTG.augSubmodule K k α, sKTG.extend K Z α f k = a := by
  obtain ⟨⟨π, -, -, hπ⟩, -⟩ := hZ
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (π k α a)
  exact ⟨f.1, f.2, (hπ k α f).2 a hf.symm⟩

include hZ in
/-- The value of a combination in the `k`-th power of the ideal vanishes below degree `k`. -/
theorem extend_lt {k j : ℕ} {α : sKTGSig.Kind} {f : sKTG.Obj α →₀ K}
    (hf : f ∈ sKTG.augSubmodule K k α) (hj : j < k) : sKTG.extend K Z α f j = 0 := by
  obtain ⟨⟨π, -, -, hπ⟩, -⟩ := hZ
  exact (hπ k α ⟨f, hf⟩).1 j hj

include hZ in
/-- The term of degree `0` of an expansion depends only on the skeleton. -/
theorem apply_zero_eq {α : sKTGSig.Kind} (x y : sKTG.Obj α) : Z α x 0 = Z α y 0 := by
  have hf : Finsupp.single x (1 : K) - Finsupp.single y 1 ∈ sKTG.augSubmodule K 1 α :=
    AlgStructure.AugPow.aug _ _ (by
      rw [Finsupp.sum_sub_index fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl, sub_self])
  have h := extend_lt hZ hf Nat.zero_lt_one
  rw [AlgStructure.extend, Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _] at h
  simpa [sub_eq_zero] using h

include hF0 h0 in
/-- A value that depends on the skeleton alone vanishes on the ideal. -/
theorem extend_eq_zero_of_mem {α : sKTGSig.Kind} {f : sKTG.Obj α →₀ K}
    (hf : f ∈ sKTG.augSubmodule K 1 α) : sKTG.extend K F α f 0 = 0 :=
  (augPow_spec hF0 hF0 hF0 h0 (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => rfl)
    hf).1 le_rfl

/-- The values in the space of all chord diagrams of a linear extension. -/
theorem extend_coe (α : sKTGSig.Kind) (f : sKTG.Obj α →₀ K) (j : ℕ) :
    sKTG.extend K (fun α x m => ((Z α x m).1 : ChordSpace.Raw K)) α f j =
      (sKTG.extend K Z α f j).1 := by
  simp [AlgStructure.extend, Finsupp.sum]

include hZ hF0 hF hG h0 hm hz in
/-- On the augmentation ideal the difference in degree `m` is read through the one chord term. -/
theorem extend_eq_extend_of_agreeing {α : sKTGSig.Kind} {f : sKTG.Obj α →₀ K}
    (hf : f ∈ sKTG.augSubmodule K 1 α) (ha : (sKTG.extend K Z α f 1).1 ∈ Agreeing Z F G m α) :
    sKTG.extend K F α f m = sKTG.extend K G α f m := by
  obtain ⟨g, hg, he, hzg⟩ := mem_agreeing.1 ha
  obtain ⟨⟨π, -, hs, hπ⟩, -⟩ := hZ
  have hfg : f - g ∈ sKTG.augSubmodule K 1 α := sub_mem hf hg
  have hd : sKTG.extend K Z α (f - g) 1 = 0 := by
    have e : sKTG.extend K Z α (f - g) 1 = sKTG.extend K Z α f 1 - sKTG.extend K Z α g 1 :=
      Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _
    rw [e, sub_eq_zero]
    exact Subtype.ext hzg.symm
  obtain ⟨b, hb⟩ := hs 1 α (sKTG.gradMk K 1 α ⟨_, hfg⟩)
  have hb0 : b = 0 := ((hπ 1 α ⟨_, hfg⟩).2 b hb).symm.trans hd
  rw [hb0, map_zero] at hb
  have h2 : f - g ∈ sKTG.augSubmodule K 2 α :=
    Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _
      (x := (⟨_, hfg⟩ : sKTG.augSubmodule K 1 α))).1 hb.symm)
  have h := (augPow_spec hF0 hF hG h0 hm hz h2).2 le_rfl
  have e : ∀ F : ∀ α, sKTG.Obj α → ℕ → W,
      sKTG.extend K F α (f - g) m = sKTG.extend K F α f m - sKTG.extend K F α g m := fun F =>
    Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _
  rw [e, e, he] at h
  exact sub_left_inj.1 h

include hZ hF0 hF hG h0 hm hz in
/-- **The families agree in degree `m`** when they agree on the diagrams with one chord and on
one graph of the skeleton. -/
theorem eq_of_agreeing {α : sKTGSig.Kind} (ha : ChordSpace K α 1 ≤ Agreeing Z F G m α)
    {y : sKTG.Obj α} (hy : F α y m = G α y m) (x : sKTG.Obj α) : F α x m = G α x m := by
  have hf : Finsupp.single x (1 : K) - Finsupp.single y 1 ∈ sKTG.augSubmodule K 1 α :=
    AlgStructure.AugPow.aug _ _ (by
      rw [Finsupp.sum_sub_index fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl, sub_self])
  have h := extend_eq_extend_of_agreeing hZ hF0 hF hG h0 hm hz hf (ha (Subtype.prop _))
  have e : ∀ F : ∀ α, sKTG.Obj α → ℕ → W,
      sKTG.extend K F α (Finsupp.single x 1 - Finsupp.single y 1) m = F α x m - F α y m :=
    fun F => by
    rw [AlgStructure.extend, Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _]
    simp
  rw [e, e, hy] at h
  exact sub_left_inj.1 h

include hZ hF hG in
/-- The one chord terms on which the families agree are stable under an operation with one
input. -/
theorem aux_mem_agreeing (i : Op₁ × Kind) {a : ChordSpace.Raw K}
    (ha : a ∈ Agreeing Z F G m i.2) :
    ChordSpace.aux K i.1 a ∈ Agreeing Z F G m (sKTGSig.cod (Sum.inl i)) := by
  obtain ⟨f, hf, he, rfl⟩ := mem_agreeing.1 ha
  let g : ∀ l : Fin (sKTGSig.dom (Sum.inl i)).length,
      sKTG.Obj ((sKTGSig.dom (Sum.inl i)).get l) →₀ K := fun l => match l with | ⟨0, _⟩ => f
  have hg : sKTG.AugPow K (∑ _l : Fin (sKTGSig.dom (Sum.inl i)).length, 1) _
      (sKTG.opLin K (Sum.inl i) g) :=
    AlgStructure.AugPow.op (O := sKTG) (Sum.inl i) _ g fun l => match l with | ⟨0, _⟩ => hf
  rw [show (∑ _l : Fin (sKTGSig.dom (Sum.inl i)).length, 1) = 1 from Finset.sum_singleton _ _] at hg
  refine mem_agreeing.2 ⟨_, hg, ?_, ?_⟩
  · exact ((hF.extend_unary i g).trans (congrArg (U i) he)).trans (hG.extend_unary i g).symm
  · exact (extend_coe _ _ _).symm.trans (((hZ.intertwines 1).extend_unary i g).trans
      (congrArg (ChordSpace.aux K i.1) (extend_coe _ f 1)))

include hZ hF0 hF hG h0 hm hz in
/-- They are stable under an operation with two inputs when the other input has no chord. -/
theorem bin_mem_agreeing_left (j : Sym₂) {a : ChordSpace.Raw K}
    (ha : a ∈ Agreeing Z F G m j.1.2.1) {b : ChordSpace.Raw K}
    (hb : b ∈ ChordSpace K j.1.2.2 0) :
    ChordSpace.bin K j.1.1 a b ∈ Agreeing Z F G m (sKTGSig.cod (Sum.inr j)) := by
  obtain ⟨f, hf, he, rfl⟩ := mem_agreeing.1 ha
  obtain ⟨p, hp, hpb⟩ := exists_extend_eq hZ (⟨b, hb⟩ : ChordSpace K j.1.2.2 0)
  let g : ∀ l : Fin (sKTGSig.dom (Sum.inr j)).length,
      sKTG.Obj ((sKTGSig.dom (Sum.inr j)).get l) →₀ K :=
    fun l => match l with | ⟨0, _⟩ => f | ⟨1, _⟩ => p
  let n : Fin (sKTGSig.dom (Sum.inr j)).length → ℕ :=
    fun l => match l with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  have hg : sKTG.AugPow K (∑ l, n l) _ (sKTG.opLin K (Sum.inr j) g) :=
    AlgStructure.AugPow.op (O := sKTG) (Sum.inr j) _ g fun l =>
      match l with | ⟨0, _⟩ => hf | ⟨1, _⟩ => hp
  rw [show ∑ l, n l = 1 from Fin.sum_univ_two _] at hg
  have hf0 : sKTG.extend K F j.1.2.1 f 0 = 0 :=
    (extend_eq_zero_of_mem hF0 h0 hf)
  refine mem_agreeing.2 ⟨_, hg, ?_, ?_⟩
  · refine ((hF.extend_binary j g).trans (Finset.sum_congr rfl fun t ht => ?_)).trans
      (hG.extend_binary j g).symm
    have htm := Finset.mem_antidiagonal.1 ht
    rcases Nat.eq_zero_or_pos t.1 with e₁ | e₁
    · rw [e₁]
      refine ((congrArg (fun z => B j z _) hf0).trans (LinearMap.map_zero₂ _ _)).trans ?_
      exact ((congrArg (fun z => B j z _) ((extend_congr hz _ f).symm.trans hf0)).trans
        (LinearMap.map_zero₂ _ _)).symm
    rcases Nat.eq_zero_or_pos t.2 with e₂ | e₂
    · rw [e₂, show t.1 = m by omega]
      exact congrArg₂ (fun a b => B j a b) he (extend_congr hz _ p)
    exact congrArg₂ (fun a b => B j a b) (extend_congr (hm _ (by omega)) _ _)
      (extend_congr (hm _ (by omega)) _ _)
  · have hz₁ : sKTG.extend K (fun α x m => ((Z α x m).1 : ChordSpace.Raw K)) j.1.2.1 f 0 = 0 :=
      (extend_coe _ f 0).trans (congrArg Subtype.val (extend_lt hZ hf Nat.zero_lt_one))
    refine (extend_coe _ _ _).symm.trans (((hZ.intertwines 1).extend_binary j g).trans ?_)
    rw [show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl, Finset.sum_pair (by decide)]
    refine ((congrArg₂ (· + ·) ((congrArg (fun z => ChordSpace.bin K j.1.1 z _) hz₁).trans
      (LinearMap.map_zero₂ _ _)) rfl).trans (zero_add _)).trans ?_
    exact congrArg₂ (fun a b => ChordSpace.bin K j.1.1 a b) (extend_coe _ f 1)
      ((extend_coe _ p 0).trans (congrArg Subtype.val hpb))

include hZ hF0 hF hG h0 hm hz in
/-- They are stable under an operation with two inputs when the first input has no chord. -/
theorem bin_mem_agreeing_right (j : Sym₂) {a : ChordSpace.Raw K}
    (ha : a ∈ Agreeing Z F G m j.1.2.2) {b : ChordSpace.Raw K}
    (hb : b ∈ ChordSpace K j.1.2.1 0) :
    ChordSpace.bin K j.1.1 b a ∈ Agreeing Z F G m (sKTGSig.cod (Sum.inr j)) := by
  obtain ⟨f, hf, he, rfl⟩ := mem_agreeing.1 ha
  obtain ⟨p, hp, hpb⟩ := exists_extend_eq hZ (⟨b, hb⟩ : ChordSpace K j.1.2.1 0)
  let g : ∀ l : Fin (sKTGSig.dom (Sum.inr j)).length,
      sKTG.Obj ((sKTGSig.dom (Sum.inr j)).get l) →₀ K :=
    fun l => match l with | ⟨0, _⟩ => p | ⟨1, _⟩ => f
  let n : Fin (sKTGSig.dom (Sum.inr j)).length → ℕ :=
    fun l => match l with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  have hg : sKTG.AugPow K (∑ l, n l) _ (sKTG.opLin K (Sum.inr j) g) :=
    AlgStructure.AugPow.op (O := sKTG) (Sum.inr j) _ g fun l =>
      match l with | ⟨0, _⟩ => hp | ⟨1, _⟩ => hf
  rw [show ∑ l, n l = 1 from Fin.sum_univ_two _] at hg
  have hf0 : sKTG.extend K F j.1.2.2 f 0 = 0 :=
    (extend_eq_zero_of_mem hF0 h0 hf)
  refine mem_agreeing.2 ⟨_, hg, ?_, ?_⟩
  · refine ((hF.extend_binary j g).trans (Finset.sum_congr rfl fun t ht => ?_)).trans
      (hG.extend_binary j g).symm
    have htm := Finset.mem_antidiagonal.1 ht
    rcases Nat.eq_zero_or_pos t.2 with e₂ | e₂
    · rw [e₂]
      refine ((congrArg (B j _) hf0).trans (map_zero _)).trans ?_
      exact ((congrArg (B j _) ((extend_congr hz _ f).symm.trans hf0)).trans (map_zero _)).symm
    rcases Nat.eq_zero_or_pos t.1 with e₁ | e₁
    · rw [e₁, show t.2 = m by omega]
      exact congrArg₂ (fun a b => B j a b) (extend_congr hz _ p) he
    exact congrArg₂ (fun a b => B j a b) (extend_congr (hm _ (by omega)) _ _)
      (extend_congr (hm _ (by omega)) _ _)
  · have hz₁ : sKTG.extend K (fun α x m => ((Z α x m).1 : ChordSpace.Raw K)) j.1.2.2 f 0 = 0 :=
      (extend_coe _ f 0).trans (congrArg Subtype.val (extend_lt hZ hf Nat.zero_lt_one))
    refine (extend_coe _ _ _).symm.trans (((hZ.intertwines 1).extend_binary j g).trans ?_)
    rw [show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl, Finset.sum_pair (by decide)]
    refine ((congrArg₂ (· + ·) rfl ((congrArg (ChordSpace.bin K j.1.1 _) hz₁).trans
      (map_zero _))).trans (add_zero _)).trans ?_
    exact congrArg₂ (fun a b => ChordSpace.bin K j.1.1 a b)
      ((extend_coe _ p 0).trans (congrArg Subtype.val hpb)) (extend_coe _ f 1)

/-- The families agree on all one chord terms when they do on the diagrams with one chord. -/
theorem chordSpace_le_agreeing {α : sKTGSig.Kind}
    (h1 : ∀ d : Diagram Unit, ChordSpace.IsOn α d → d.chords.length = 1 →
      ChordSpace.of K d ∈ Agreeing Z F G m α) :
    ChordSpace K α 1 ≤ Agreeing Z F G m α :=
  Submodule.span_le.2 fun _ ⟨d, hd, hl, e⟩ => e ▸ h1 d hd hl

omit hF0 hF hG hm in
include hZ h0 hz in
/-- **Two families agree** when, in every degree in which they agree below, they intertwine the
operations and agree on the diagrams with one chord and on one graph of every skeleton. -/
theorem eq_of_forall_agreeing (hF : ∀ k, Intertwines U B F k)
    (h : ∀ k, (∀ l < k, ∀ α x, F α x l = G α x l) → Intertwines U B G k ∧
      (∀ (t : sKTGSig.Kind) (d : Diagram Unit), ChordSpace.IsOn t d →
        d.chords.length = 1 → ChordSpace.of K d ∈ Agreeing Z F G k t) ∧
      ∀ α, ∃ y : sKTG.Obj α, F α y k = G α y k)
    (k : ℕ) (α : sKTGSig.Kind) (x : sKTG.Obj α) : F α x k = G α x k := by
  induction k using Nat.strong_induction_on generalizing α x with
  | _ k ih =>
    obtain ⟨hG, h1, hy⟩ := h k ih
    obtain ⟨y, hy⟩ := hy α
    exact eq_of_agreeing hZ (hF 0) (hF k) hG h0 ih hz
      (chordSpace_le_agreeing (h1 α)) hy x

end SKTG

end WFoamB
