/-
The labelled states of a single tetrahedron between the two cuts of a quadrilateral.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Replacement
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipWeight

/-!
# The labelled states of one tetrahedron

The source of a relative complex made of one tetrahedron is one cut of a quadrilateral, its
target the other.  The labelled states with given restriction to the source are the labels of the
new diagonal with the states of the two new triangles, and the weight of such a state is the
product of the roots of the dimensions of the two diagonals with the weight in the places.

## Main definitions

* `Reads`: a labelled state of a complex on the four corners read in the places.

## Main results

* `partialMap_insertAt`: the map of a replacement on the vector of a labelled state.
* `exists_reads`: every labelled state of the first cut is read in the places.
* `sum_inner_eq`: the sum over the labelled states of the tetrahedron.
* `stateWeight_eq_weightAt`: their weights.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum PreAbstractSimplicialComplex
open TuraevViro (label DiscClosure discTransport RelativeComplex)
open TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex stateRank)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section PartialMap

open TuraevViro.Excision

variable {n₁ n₂ nS nS' mW mM : ℕ} {ι ι' : Type}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι → Fin n₂}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)} {vS : ι' → Fin nS}
  {KS' : PreAbstractSimplicialComplex (Fin nS')} {PS' : Set (Fin 3 → Fin nS')}
  {vS' : ι' → Fin nS'}
  {T : DiscClosure K₁ P₁ v₁} {T' : DiscClosure K₂ P₂ v₂}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {M : PreAbstractSimplicialComplex (Fin mM)} {W : RelativeComplex S S' LW QW}
  {e : Fin nS → Fin n₁} {e' : Fin nS' → Fin n₂} {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM}
  {g : Fin mW → Fin mM} (h : IsReplacement W T T' M e e' q q' g)

open Classical in
/-- **The map of a replacement on the vector of a labelled state**: the sum over the labelled
states of the relative complex that agree with it on the replaced part. -/
theorem partialMap_insertAt [Fintype (LabelledState k C LW)] (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (x : LabelledState k C K₁)
    (glue : ∀ y : LabelledState k C LW,
      y.restrict W.source W.source_strictMono W.image_source_mem k =
        x.restrict e h.source_pushout.strictMono_left h.source_pushout.image_left_mem k →
      LabelledState k C M)
    (hglue : ∀ y hy, h.first k (glue y hy) = x ∧ h.inner k (glue y hy) = y) :
    h.partialMap k Y r D ∘ₗ insertAt k T Y x =
      ∑ y : LabelledState k C LW,
        if hy : y.restrict W.source W.source_strictMono W.image_source_mem k =
            x.restrict e h.source_pushout.strictMono_left h.source_pushout.image_left_mem k then
          W.stateWeight k ⟨r.1, r.2.1⟩ D y • (insertAt k T' Y (h.second k (glue y hy)) ∘ₗ
            discTransport k (a := T.discSides Y x.1)
              (b := T'.discSides Y (h.second k (glue y hy)).1)
              fun j => (T.discSides_congr Y (congrArg Sigma.fst (hglue y hy).1.symm) j).trans
                (discSides_mapEdge_eq T T' h.source_pushout.strictMono_inl
                  h.target_pushout.strictMono_inl h.source_pushout.image_inl_mem
                  h.target_pushout.image_inl_mem Y h.disc_sides (glue y hy).1 j))
        else 0 := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite M.OrdEdge := Subtype.finite
  have : Finite M.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C M) := Fintype.ofFinite _
  rw [IsReplacement.partialMap, finsum_eq_sum_of_fintype]
  refine (map_sum (LinearMap.lcomp k _ (insertAt k T Y x)) _ _).trans ?_
  simp only [LinearMap.lcomp_apply']
  have hzero : ∀ z : LabelledState k C M, x ≠ h.first k z →
      (W.stateWeight k ⟨r.1, r.2.1⟩ D (h.inner k z) • transfer k T T'
        h.source_pushout.strictMono_inl h.target_pushout.strictMono_inl
        h.source_pushout.image_inl_mem h.target_pushout.image_inl_mem Y
        (discSides_mapEdge_eq T T' h.source_pushout.strictMono_inl
          h.target_pushout.strictMono_inl h.source_pushout.image_inl_mem
          h.target_pushout.image_inl_mem Y h.disc_sides) z) ∘ₗ insertAt k T Y x = 0 :=
    fun z hz => by
      rw [LinearMap.smul_comp, transfer_comp_insertAt_of_ne k T T' _ _ _ _ Y _ z hz, smul_zero]
  symm
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_of_injOn (fun y => glue y.1 (Finset.mem_filter.1 y.2).2) ?_
    (fun y _ => Finset.mem_univ _) ?_ fun y _ => ?_
  · intro y _ y' _ he
    refine Subtype.ext ?_
    have h₁ := (hglue y.1 (Finset.mem_filter.1 y.2).2).2
    have h₂ := (hglue y'.1 (Finset.mem_filter.1 y'.2).2).2
    rw [← h₁, ← h₂]
    exact congrArg (h.inner k) he
  · intro z _ hz
    refine hzero z fun hx => hz ?_
    subst hx
    have hy := (h.source_pushout.restrict_restrict_eq z).symm
    refine ⟨⟨h.inner k z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩,
      Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    obtain ⟨h₁, h₂⟩ := hglue (h.inner k z) hy
    exact h.source_pushout.restrict_ext h₁ h₂
  · obtain ⟨h₁, h₂⟩ := hglue y.1 (Finset.mem_filter.1 y.2).2
    rw [LinearMap.smul_comp, transfer_comp_insertAt k T T' _ _ _ _ Y _
      (glue y.1 (Finset.mem_filter.1 y.2).2) h₁.symm,
      congrArg (W.stateWeight k ⟨r.1, r.2.1⟩ D) h₂]

end PartialMap

section Quad

/-- The corner opposite to three others. -/
theorem opposite_eq : ∀ a b c u : Fin 4, a ≠ b → a ≠ c → b ≠ c → u ≠ a → u ≠ b → u ≠ c →
    u = 2 - (a + b + c) := by
  decide

/-- Each place is missed by a sorted triple of places. -/
theorem exists_sorted (π : Equiv.Perm (Fin 4)) (m : Fin 4) :
    ∃ a b c : Fin 4, π a < π b ∧ π b < π c ∧ 2 - (a + b + c) = m := by
  obtain ⟨x, y, w, hxy, hyw, hx, hy, hw⟩ : ∃ x y w : Fin 4,
      x < y ∧ y < w ∧ π m ≠ x ∧ π m ≠ y ∧ π m ≠ w := by
    generalize π m = u
    revert u
    decide
  obtain ⟨a, rfl⟩ := π.surjective x
  obtain ⟨b, rfl⟩ := π.surjective y
  obtain ⟨c, rfl⟩ := π.surjective w
  exact ⟨a, b, c, hxy, hyw, (opposite_eq a b c m (fun h => hxy.ne (congrArg π h))
    (fun h => (hxy.trans hyw).ne (congrArg π h)) (fun h => hyw.ne (congrArg π h))
    (fun h => hx (congrArg π h)) (fun h => hy (congrArg π h))
    fun h => hw (congrArg π h)).symm⟩

/-- A sorted triple of places is determined by the place it misses. -/
theorem sorted_unique {π : Equiv.Perm (Fin 4)} {a b c p q r : Fin 4} (hab : π a < π b)
    (hbc : π b < π c) (hpq : π p < π q) (hqr : π q < π r)
    (h : 2 - (a + b + c) = 2 - (p + q + r)) : a = p ∧ b = q ∧ c = r := by
  have off : ∀ p q r : Fin 4, p ≠ q → p ≠ r → q ≠ r → 2 - (p + q + r) ≠ p ∧
      2 - (p + q + r) ≠ q ∧ 2 - (p + q + r) ≠ r := by decide
  obtain ⟨u₁, u₂, u₃⟩ := off a b c (fun h => hab.ne (congrArg π h))
    (fun h => (hab.trans hbc).ne (congrArg π h)) fun h => hbc.ne (congrArg π h)
  obtain ⟨w₁, w₂, w₃⟩ := off p q r (fun h => hpq.ne (congrArg π h))
    (fun h => (hpq.trans hqr).ne (congrArg π h)) fun h => hqr.ne (congrArg π h)
  rw [← h] at w₁ w₂ w₃
  have key : ∀ u x y z : Fin 4, x < y → y < z → u ≠ x → u ≠ y → u ≠ z →
      (x, y, z) = ![(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)] u := by decide
  have e := (key (π (2 - (a + b + c))) _ _ _ hab hbc (π.injective.ne u₁) (π.injective.ne u₂)
    (π.injective.ne u₃)).trans (key _ _ _ _ hpq hqr (π.injective.ne w₁) (π.injective.ne w₂)
    (π.injective.ne w₃)).symm
  simpa only [Prod.mk.injEq, π.injective.eq_iff] using e

/-- A labelled state of a complex on the four corners, read in the places by the labels `χ` and
the recorded states `s`. -/
def Reads {K : PreAbstractSimplicialComplex (Fin 4)} (π : Equiv.Perm (Fin 4))
    (z : LabelledState k C K) (χ : Fin 4 → Fin 4 → SimpleClass C)
    (s : Fin 4 → Fin 4 → Fin 4 → StateIndex k C) : Prop :=
  (∀ (e : K.OrdEdge) (a b : Fin 4), e.1 = (π a, π b) → z.1 e = χ a b) ∧
    ∀ (t : K.OrdTriangle) (a b c : Fin 4), t.1 = (π a, π b, π c) →
      s a b c = stateIndex k z.1 t (z.2 t)

variable {K : PreAbstractSimplicialComplex (Fin 4)} {π : Equiv.Perm (Fin 4)}
  {χ : Fin 4 → Fin 4 → SimpleClass C} {s : Fin 4 → Fin 4 → Fin 4 → StateIndex k C}

/-- A labelled state is determined by what it reads. -/
theorem Reads.eq {z z' : LabelledState k C K} (hz : Reads k π z χ s) (hz' : Reads k π z' χ s) :
    z = z' := by
  refine TuraevViro.RelativeComplex.LabelledState.ext' k (funext fun e => ?_) fun t => ?_
  · obtain ⟨a, ha⟩ := π.surjective e.1.1
    obtain ⟨b, hb⟩ := π.surjective e.1.2
    rw [hz.1 e a b (Prod.ext ha.symm hb.symm), hz'.1 e a b (Prod.ext ha.symm hb.symm)]
  · obtain ⟨a, ha⟩ := π.surjective t.1.1
    obtain ⟨b, hb⟩ := π.surjective t.1.2.1
    obtain ⟨c, hc⟩ := π.surjective t.1.2.2
    have ht : t.1 = (π a, π b, π c) := Prod.ext ha.symm (Prod.ext hb.symm hc.symm)
    exact congrArg (fun i : StateIndex k C => i.2.2.2.val)
      ((hz.2 t a b c ht).symm.trans (hz'.2 t a b c ht))

/-- Labels and states that fit are read by a labelled state. -/
theorem exists_reads_of_fit
    (hfit : ∀ a b c : Fin 4, π a < π b → π b < π c →
      (s a b c).labels = (χ b c, χ a c, χ a b)) :
    ∃ z : LabelledState k C K, Reads k π z χ s := by
  let ℓ : K.OrdEdge → SimpleClass C := fun e => χ (π.symm e.1.1) (π.symm e.1.2)
  have hlab : ∀ t : K.OrdTriangle, (s (π.symm t.1.1) (π.symm t.1.2.1) (π.symm t.1.2.2)).labels =
      (ℓ t.edge0, ℓ t.edge1, ℓ t.edge2) := fun t =>
    hfit _ _ _ (by simpa only [π.apply_symm_apply] using t.2.1)
      (by simpa only [π.apply_symm_apply] using t.2.2.1)
  have hlt : ∀ (i : StateIndex k C) (A B D : SimpleClass C), i.labels = (A, B, D) →
      i.2.2.2.val < stateRank k A B D := by
    rintro ⟨A, B, D, i⟩ A' B' D' h
    simp only [ShortProofs.TuraevViroRelative.StateIndex.labels, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact i.isLt
  have hmk : ∀ (i : StateIndex k C) (A B D : SimpleClass C) (h : i.labels = (A, B, D)),
      i = ⟨A, B, D, ⟨i.2.2.2.val, hlt i A B D h⟩⟩ := by
    rintro ⟨A, B, D, i⟩ A' B' D' h
    simp only [ShortProofs.TuraevViroRelative.StateIndex.labels, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  refine ⟨⟨ℓ, fun t => ⟨_, hlt _ _ _ _ (hlab t)⟩⟩, fun e a b he => ?_, fun t a b c ht => ?_⟩
  · show χ _ _ = _
    rw [he]
    simp only [π.symm_apply_apply]
  · obtain rfl : π.symm t.1.1 = a := π.symm_apply_eq.2 (congrArg Prod.fst ht)
    obtain rfl : π.symm t.1.2.1 = b := π.symm_apply_eq.2 (congrArg (fun x => x.2.1) ht)
    obtain rfl : π.symm t.1.2.2 = c := π.symm_apply_eq.2 (congrArg (fun x => x.2.2) ht)
    exact hmk _ _ _ _ (hlab t)

variable (π) in
/-- The first cut: the triangles with the places `1 2 3` and `0 1 3`. -/
def IsFirstCut (K : PreAbstractSimplicialComplex (Fin 4)) : Prop :=
  ∀ s : Finset (Fin 4), s ∈ K.faces ↔
    s.Nonempty ∧ (s ⊆ {π 1, π 2, π 3} ∨ s ⊆ {π 0, π 1, π 3})

variable (π) in
/-- The second cut: the triangles with the places `0 1 2` and `0 2 3`. -/
def IsSecondCut (K : PreAbstractSimplicialComplex (Fin 4)) : Prop :=
  ∀ s : Finset (Fin 4), s ∈ K.faces ↔
    s.Nonempty ∧ (s ⊆ {π 0, π 1, π 2} ∨ s ⊆ {π 0, π 2, π 3})

/-- The pairs of places that are sides of the first cut. -/
theorem IsFirstCut.pair_mem_iff (hK : IsFirstCut π K) (a b : Fin 4) :
    {π a, π b} ∈ K.faces ↔ ¬(a = 0 ∧ b = 2) ∧ ¬(a = 2 ∧ b = 0) := by
  rw [hK]
  simp only [Finset.insert_nonempty, true_and, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton, π.injective.eq_iff]
  revert a b
  decide

/-- The pairs of places that are sides of the second cut. -/
theorem IsSecondCut.pair_mem_iff (hK : IsSecondCut π K) (a b : Fin 4) :
    {π a, π b} ∈ K.faces ↔ ¬(a = 1 ∧ b = 3) ∧ ¬(a = 3 ∧ b = 1) := by
  rw [hK]
  simp only [Finset.insert_nonempty, true_and, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton, π.injective.eq_iff]
  revert a b
  decide

/-- **Every labelled state of the first cut is read in the places**, whatever the label of the
other diagonal and the states of its triangles. -/
theorem exists_reads (hK : IsFirstCut π K) (z : LabelledState k C K) :
    ∃ (e01 e12 e23 e03 x : SimpleClass C) (σ₀ σ₂ : StateIndex k C), ∀ j p q,
      Reads k π z (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q) := by
  classical
  let ℓ : Fin 4 → Fin 4 → SimpleClass C := fun a b =>
    if h : π a ≠ π b ∧ {π a, π b} ∈ K.faces then z.1 (Dart.edge ⟨(π a, π b), h⟩)
    else SimpleClass.unit k C
  have hsymm : ∀ a b, ℓ a b = ℓ b a := fun a b => by
    simp only [ℓ]
    by_cases h : π a ≠ π b ∧ {π a, π b} ∈ K.faces
    · rw [dif_pos h, dif_pos ⟨h.1.symm, Finset.pair_comm (π a) (π b) ▸ h.2⟩]
      exact congrArg z.1 ((Dart.edge_eq_iff _ _).2 (Or.inr rfl))
    · rw [dif_neg h, dif_neg fun h' => h ⟨h'.1.symm, Finset.pair_comm (π b) (π a) ▸ h'.2⟩]
  have hedge : ∀ (e : K.OrdEdge) (a b : Fin 4), e.1 = (π a, π b) → z.1 e = ℓ a b :=
    fun e a b he => by
      obtain ⟨ha, hb⟩ := Prod.ext_iff.1 he
      have h : π a ≠ π b ∧ {π a, π b} ∈ K.faces :=
        ⟨fun h => e.2.1.ne (by rw [ha, hb]; exact h), by have := e.2.2; rwa [ha, hb] at this⟩
      simp only [ℓ]
      rw [dif_pos h]
      refine congrArg z.1 (Subtype.ext ?_)
      have hlt : π a < π b := by have := e.2.1; rwa [ha, hb] at this
      rw [he, show Dart.edge (⟨(π a, π b), h⟩ : K.Dart) = ⟨(π a, π b), hlt, h.2⟩ from dif_pos hlt]
  -- the two triangles, by their missing places
  have htri : ∀ m : Fin 4, m = 0 ∨ m = 2 → ∃ i : StateIndex k C, ∀ (t : K.OrdTriangle)
      (a b c : Fin 4), t.1 = (π a, π b, π c) → 2 - (a + b + c) = m →
      i = stateIndex k z.1 t (z.2 t) := by
    intro m hm
    by_cases hex : ∃ (t : K.OrdTriangle) (a b c : Fin 4),
        t.1 = (π a, π b, π c) ∧ 2 - (a + b + c) = m
    · obtain ⟨t₀, a₀, b₀, c₀, ht₀, hm₀⟩ := hex
      refine ⟨stateIndex k z.1 t₀ (z.2 t₀), fun t a b c ht hm' => ?_⟩
      obtain rfl : t₀ = t := by
        have g₀ := t₀.2.1; have g₀' := t₀.2.2.1; have g := t.2.1; have g' := t.2.2.1
        rw [ht₀] at g₀ g₀'
        rw [ht] at g g'
        obtain ⟨rfl, rfl, rfl⟩ := sorted_unique g₀ g₀' g g' (hm₀.trans hm'.symm)
        exact Subtype.ext (ht₀.trans ht.symm)
      rfl
    · exfalso
      apply hex
      obtain ⟨a, b, c, hab, hbc, habc⟩ := exists_sorted π m
      have hmem : ({π a, π b, π c} : Finset (Fin 4)) ∈ K.faces := by
        rw [hK]
        refine ⟨Finset.insert_nonempty _ _, ?_⟩
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
          Finset.mem_singleton, π.injective.eq_iff]
        have key : ∀ a b c m : Fin 4, a ≠ b → a ≠ c → b ≠ c → 2 - (a + b + c) = m →
            (m = 0 ∨ m = 2) → ((a = 1 ∨ a = 2 ∨ a = 3) ∧ (b = 1 ∨ b = 2 ∨ b = 3) ∧
              (c = 1 ∨ c = 2 ∨ c = 3)) ∨ ((a = 0 ∨ a = 1 ∨ a = 3) ∧ (b = 0 ∨ b = 1 ∨ b = 3) ∧
              (c = 0 ∨ c = 1 ∨ c = 3)) := by decide
        exact key a b c m (fun h => hab.ne (congrArg π h))
          (fun h => (hab.trans hbc).ne (congrArg π h)) (fun h => hbc.ne (congrArg π h)) habc hm
      exact ⟨⟨(π a, π b, π c), hab, hbc, hmem⟩, a, b, c, rfl, habc⟩
  obtain ⟨σ₀, hσ₀⟩ := htri 0 (Or.inl rfl)
  obtain ⟨σ₂, hσ₂⟩ := htri 2 (Or.inr rfl)
  refine ⟨ℓ 0 1, ℓ 1 2, ℓ 2 3, ℓ 0 3, ℓ 1 3, σ₀, σ₂, fun j p q =>
    ⟨fun e a b he => ?_, fun t a b c ht => ?_⟩⟩
  · rw [hedge e a b he]
    have hab : a ≠ b := fun h => e.2.1.ne (by rw [(Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2, h])
    obtain ⟨h₁, h₂⟩ := (hK.pair_mem_iff a b).1 (by
      have := e.2.2; rwa [(Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2] at this)
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd rfl hab
        | exact absurd ⟨rfl, rfl⟩ h₁
        | exact absurd ⟨rfl, rfl⟩ h₂
        | rfl
        | exact hsymm _ _
  · obtain ⟨h₁, h₂⟩ : t.1.1 < t.1.2.1 ∧ t.1.2.1 < t.1.2.2 := ⟨t.2.1, t.2.2.1⟩
    simp only [ht] at h₁ h₂
    have hm : 2 - (a + b + c) = 0 ∨ 2 - (a + b + c) = 2 := by
      have hsub : ({π a, π b, π c} : Finset (Fin 4)) ∈ K.faces := by
        have := t.2.2.2; rwa [ht] at this
      have hsub' := ((hK _).1 hsub).2
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton, π.injective.eq_iff] at hsub'
      have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
          ((a = 1 ∨ a = 2 ∨ a = 3) ∧ (b = 1 ∨ b = 2 ∨ b = 3) ∧ (c = 1 ∨ c = 2 ∨ c = 3)) ∨
            ((a = 0 ∨ a = 1 ∨ a = 3) ∧ (b = 0 ∨ b = 1 ∨ b = 3) ∧ (c = 0 ∨ c = 1 ∨ c = 3)) →
          2 - (a + b + c) = 0 ∨ 2 - (a + b + c) = 2 := by decide
      exact key a b c (fun h => h₁.ne (congrArg π h))
        (fun h => (h₁.trans h₂).ne (congrArg π h)) (fun h => h₂.ne (congrArg π h)) hsub'
    show ![σ₀, p, σ₂, q] (2 - (a + b + c)) = _
    rcases hm with hm | hm <;> rw [hm]
    exacts [hσ₀ t a b c ht hm, hσ₂ t a b c ht hm]

variable {LW : PreAbstractSimplicialComplex (Fin 4)}

open Classical in
/-- **The sum over the labelled states of the tetrahedron** with a given restriction to the first
cut is the sum over the label of the new diagonal and the states of its two triangles. -/
theorem sum_inner_eq [Fintype (SimpleClass C)] [Fintype (LabelledState k C LW)]
    {KS : PreAbstractSimplicialComplex (Fin 4)}
    (hK : IsFirstCut π KS) (hL : (Finset.univ : Finset (Fin 4)) ∈ LW.faces) {f : Fin 4 → Fin 4}
    (hf : StrictMono f) (hfL : ∀ s ∈ KS.faces, s.image f ∈ LW.faces) (z : LabelledState k C KS)
    {e01 e12 e23 e03 x : SimpleClass C} {σ₀ σ₂ : StateIndex k C}
    (hz : ∀ j p q, Reads k π z (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q))
    {M : Type*} [AddCommMonoid M] (G : LabelledState k C LW → M)
    (F : SimpleClass C → StateIndex k C → StateIndex k C → M)
    (hG : ∀ y j q p, Reads k π y (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q) →
      y.restrict f hf hfL k = z → G y = F j q p)
    (hF : ∀ j q p, (∃ a b c, π a < π b ∧ π b < π c ∧
      (quadStates k σ₀ σ₂ p q a b c).labels ≠ (quadLabels e01 e12 e23 e03 x j b c,
        quadLabels e01 e12 e23 e03 x j a c, quadLabels e01 e12 e23 e03 x j a b)) → F j q p = 0) :
    ∑ y, (if y.restrict f hf hfL k = z then G y else 0) = ∑ j, ∑ q, ∑ p, F j q p := by
  obtain rfl : f = id := funext fun i => by
    have h1 := hf.id_le i
    have h2 := hf.le_id i
    exact le_antisymm h2 h1
  have hmem : ∀ s : Finset (Fin 4), s.Nonempty → s ∈ LW.faces := fun s hs =>
    mem_faces_of_subset hL (Finset.subset_univ _) hs
  -- a labelled state reads what its labels and states at the new diagonal say
  let tri : Fin 4 → Fin 4 → Fin 4 → Prop := fun a b c => π a < π b ∧ π b < π c
  have hsorted : ∀ m : Fin 4, ∃ a b c, tri a b c ∧ 2 - (a + b + c) = m := fun m =>
    let ⟨a, b, c, h₁, h₂, h₃⟩ := exists_sorted π m
    ⟨a, b, c, ⟨h₁, h₂⟩, h₃⟩
  have hreads : ∀ y : LabelledState k C LW, y.restrict id hf hfL k = z → ∃ j q p,
      Reads k π y (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q) := by
    intro y hy
    let ℓy : Fin 4 → Fin 4 → SimpleClass C := fun a b =>
      if h : π a ≠ π b then y.1 (Dart.edge ⟨(π a, π b), h, hmem _ (Finset.insert_nonempty _ _)⟩)
      else SimpleClass.unit k C
    obtain ⟨a₁, b₁, c₁, h₁, hm₁⟩ := hsorted 3
    obtain ⟨a₂, b₂, c₂, h₂, hm₂⟩ := hsorted 1
    let t₁ : LW.OrdTriangle := ⟨(π a₁, π b₁, π c₁), h₁.1, h₁.2, hmem _ (Finset.insert_nonempty _ _)⟩
    let t₂ : LW.OrdTriangle := ⟨(π a₂, π b₂, π c₂), h₂.1, h₂.2, hmem _ (Finset.insert_nonempty _ _)⟩
    refine ⟨ℓy 0 2, stateIndex k y.1 t₁ (y.2 t₁), stateIndex k y.1 t₂ (y.2 t₂),
      fun e a b he => ?_, fun t a b c ht => ?_⟩
    · have hlt : π a < π b := by have := e.2.1; rwa [he] at this
      by_cases hpair : {π a, π b} ∈ KS.faces
      · refine Eq.trans ?_ ((hz (ℓy 0 2) σ₀ σ₀).1 ⟨(π a, π b), hlt, hpair⟩ a b rfl)
        rw [← hy]
        exact congrArg y.1 (Subtype.ext he)
      · rw [hK.pair_mem_iff, not_and_or, not_not, not_not] at hpair
        have hne : π a ≠ π b := hlt.ne
        have hl : y.1 e = ℓy a b := by
          simp only [ℓy, dif_pos hne]
          refine congrArg y.1 (Subtype.ext ?_)
          rw [he]
          exact (congrArg Subtype.val (dif_pos hlt :
            Dart.edge (⟨(π a, π b), hne, hmem _ (Finset.insert_nonempty _ _)⟩ : LW.Dart) =
              ⟨(π a, π b), hlt, hmem _ (Finset.insert_nonempty _ _)⟩)).symm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hl
        · refine hl.trans ?_
          simp only [ℓy, dif_pos hne, dif_pos hne.symm]
          exact congrArg y.1 ((Dart.edge_eq_iff _ _).2 (Or.inr rfl))
    · obtain ⟨g₁, g₂⟩ : π a < π b ∧ π b < π c := by
        refine ⟨?_, ?_⟩
        · have := t.2.1; rwa [ht] at this
        · have := t.2.2.1; rwa [ht] at this
      by_cases htm : ({π a, π b, π c} : Finset (Fin 4)) ∈ KS.faces
      · refine Eq.trans ((hz (ℓy 0 2) (stateIndex k y.1 t₂ (y.2 t₂))
          (stateIndex k y.1 t₁ (y.2 t₁))).2 ⟨(π a, π b, π c), g₁, g₂, htm⟩ a b c rfl) ?_
        subst hy
        obtain rfl : t = mapTriangle id hf hfL ⟨(π a, π b, π c), g₁, g₂, htm⟩ := Subtype.ext ht
        rfl
      · rw [hK] at htm
        simp only [Finset.insert_nonempty, true_and, Finset.insert_subset_iff,
          Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton,
          π.injective.eq_iff] at htm
        have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
            ¬(((a = 1 ∨ a = 2 ∨ a = 3) ∧ (b = 1 ∨ b = 2 ∨ b = 3) ∧ (c = 1 ∨ c = 2 ∨ c = 3)) ∨
              ((a = 0 ∨ a = 1 ∨ a = 3) ∧ (b = 0 ∨ b = 1 ∨ b = 3) ∧ (c = 0 ∨ c = 1 ∨ c = 3))) →
            2 - (a + b + c) = 3 ∨ 2 - (a + b + c) = 1 := by decide
        have ne3 : ∀ {p q r : Fin 4}, π p < π q → π q < π r → p ≠ q ∧ p ≠ r ∧ q ≠ r :=
          fun u v => ⟨fun h => u.ne (congrArg π h), fun h => (u.trans v).ne (congrArg π h),
            fun h => v.ne (congrArg π h)⟩
        have same : ∀ {p q r : Fin 4} (t₀ : LW.OrdTriangle) (hp : π p < π q) (hq : π q < π r),
            t₀.1 = (π p, π q, π r) → 2 - (a + b + c) = 2 - (p + q + r) → t = t₀ := by
          intro p q r t₀ hp hq ht₀ hsum
          obtain ⟨rfl, rfl, rfl⟩ := sorted_unique g₁ g₂ hp hq hsum
          exact Subtype.ext (ht.trans ht₀.symm)
        show ![σ₀, stateIndex k y.1 t₂ (y.2 t₂), σ₂, stateIndex k y.1 t₁ (y.2 t₁)]
          (2 - (a + b + c)) = _
        obtain ⟨m₁, m₂, m₃⟩ := ne3 g₁ g₂
        rcases key a b c m₁ m₂ m₃ htm with hm | hm <;> rw [hm]
        · obtain rfl := same t₁ h₁.1 h₁.2 rfl (hm.trans hm₁.symm)
          rfl
        · obtain rfl := same t₂ h₂.1 h₂.2 rfl (hm.trans hm₂.symm)
          rfl
  have : Nonempty (SimpleClass C) := ⟨x⟩
  have : Nonempty (StateIndex k C) := ⟨σ₀⟩
  choose! jOf qOf pOf hOf using hreads
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Finset.sum_filter]
  refine Finset.sum_of_injOn (fun y => ((jOf y, qOf y), pOf y)) ?_ (fun y _ => Finset.mem_univ _)
    ?_ fun y hy => hG y _ _ _ (hOf y (Finset.mem_filter.1 hy).2) (Finset.mem_filter.1 hy).2
  · intro y hy y' hy' he
    simp only [Prod.mk.injEq] at he
    have h₁ := hOf y (Finset.mem_filter.1 hy).2
    rw [he.1.1, he.1.2, he.2] at h₁
    exact h₁.eq k (hOf y' (Finset.mem_filter.1 hy').2)
  · rintro ⟨⟨j, q⟩, p⟩ _ hne
    refine hF j q p (by_contra fun hbad => hne ?_)
    push Not at hbad
    obtain ⟨y, hy⟩ := exists_reads_of_fit (K := LW) k hbad
    have hyz : y.restrict id hf hfL k = z :=
      Reads.eq k (χ := quadLabels e01 e12 e23 e03 x j) (s := quadStates k σ₀ σ₂ p q)
        ⟨fun e a b he => hy.1 (mapEdge id hf hfL e) a b he,
          fun t a b c ht => hy.2 (mapTriangle id hf hfL t) a b c ht⟩ (hz j p q)
    refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyz⟩, ?_⟩
    obtain ⟨hl, hs⟩ := hOf y hyz
    have pick : ∀ m, ![σ₀, pOf y, σ₂, qOf y] m = ![σ₀, p, σ₂, q] m := by
      intro m
      obtain ⟨a, b, c, habc, hm⟩ := hsorted m
      have := (hs ⟨(π a, π b, π c), habc.1, habc.2, hmem _ (Finset.insert_nonempty _ _)⟩ a b c
        rfl).trans (hy.2 ⟨(π a, π b, π c), habc.1, habc.2,
          hmem _ (Finset.insert_nonempty _ _)⟩ a b c rfl).symm
      rw [← hm]
      exact this
    have hj : jOf y = j := by
      rcases lt_or_gt_of_ne (π.injective.ne (show (0 : Fin 4) ≠ 2 by decide)) with h | h
      · exact (hl ⟨(π 0, π 2), h, hmem _ (Finset.insert_nonempty _ _)⟩ 0 2 rfl).symm.trans
          (hy.1 _ 0 2 rfl)
      · exact (hl ⟨(π 2, π 0), h, hmem _ (Finset.insert_nonempty _ _)⟩ 2 0 rfl).symm.trans
          (hy.1 _ 2 0 rfl)
    simp only [Prod.mk.injEq]
    exact ⟨⟨hj, pick 3⟩, pick 1⟩

variable {KS KS' : PreAbstractSimplicialComplex (Fin 4)} {PS PS' : Set (Fin 3 → Fin 4)}
  {ι' : Type} {vS vS' : ι' → Fin 4} {S : DiscClosure KS PS vS}
  {S' : DiscClosure KS' PS' vS'} {QW : Set (Fin 4 → Fin 4)}

open Classical in
/-- **The weight of a labelled state of the tetrahedron** between the two cuts, read in the
places: the roots of the dimensions at the two diagonals times the weight in the places. -/
theorem stateWeight_eq_weightAt [Fintype (SimpleClass C)] (hK : IsFirstCut π KS)
    (hK' : IsSecondCut π KS') (hL : (Finset.univ : Finset (Fin 4)) ∈ LW.faces)
    (hQ : (id : Fin 4 → Fin 4) ∈ QW ↔ Equiv.Perm.sign π = 1)
    (W : RelativeComplex S S' LW QW)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (y : LabelledState k C LW)
    {e01 e12 e23 e03 x j : SimpleClass C} {σ₀ σ₂ p q : StateIndex k C}
    (hy : Reads k π y (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q)) :
    W.stateWeight k r D y =
      r.1 x * r.1 j *
        letI : LinearOrder (Fin 4) := LinearOrder.lift' π π.injective
        (modelEdges k (quadLabels e01 e12 e23 e03 x j)).weightAt
          (modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q))
          false (id : Fin 4 → Fin 4) Function.injective_id := by
  have hid : ∀ {g : Fin 4 → Fin 4}, StrictMono g → g = id := fun hg =>
    funext fun i => le_antisymm (hg.le_id i) (hg.id_le i)
  have hmem : ∀ s : Finset (Fin 4), s.Nonempty → s ∈ LW.faces := fun s hs =>
    mem_faces_of_subset hL (Finset.subset_univ _) hs
  rw [RelativeComplex.stateWeight]
  congr 1
  · -- the factors of the cells
    have hv : ∀ v : Fin 4, v ∈ Set.range W.source ∧ v ∈ Set.range W.target := fun v => by
      rw [hid W.source_strictMono, hid W.target_strictMono]
      simp
    rw [RelativeComplex.cellWeight,
      finprod_eq_one_of_forall_eq_one fun v => show RelativeComplex.cellFactor k _ _ _ _ = 1 from
        if_pos (hv v), one_mul]
    have hrange : ∀ {K : PreAbstractSimplicialComplex (Fin 4)} (g : Fin 4 → Fin 4)
        (hg : StrictMono g) (hgL : ∀ s ∈ K.faces, s.image g ∈ LW.faces) (e : LW.OrdEdge),
        e ∈ Set.range (mapEdge g hg hgL) ↔ ({e.1.1, e.1.2} : Finset (Fin 4)) ∈ K.faces := by
      intro K g hg hgL e
      obtain rfl := hid hg
      constructor
      · rintro ⟨e', rfl⟩
        exact e'.2.2
      · exact fun h => ⟨⟨e.1, e.2.1, h⟩, rfl⟩
    let d : ∀ a b : Fin 4, a ≠ b → LW.OrdEdge := fun a b h =>
      Dart.edge ⟨(π a, π b), π.injective.ne h, hmem _ (Finset.insert_nonempty _ _)⟩
    have hd : ∀ a b (h : a ≠ b), (d a b h).1 = (π a, π b) ∨ (d a b h).1 = (π b, π a) := by
      intro a b h
      rcases lt_or_gt_of_ne (π.injective.ne h) with hlt | hlt
      · exact Or.inl (congrArg Subtype.val (dif_pos hlt))
      · exact Or.inr (congrArg Subtype.val (dif_neg hlt.not_gt))
    have hlab : ∀ a b (h : a ≠ b), y.1 (d a b h) = quadLabels e01 e12 e23 e03 x j a b ∨
        y.1 (d a b h) = quadLabels e01 e12 e23 e03 x j b a := fun a b h =>
      (hd a b h).imp (hy.1 _ a b) (hy.1 _ b a)
    have h13 : y.1 (d 1 3 (by decide)) = x := (hlab 1 3 (by decide)).elim id id
    have h02 : y.1 (d 0 2 (by decide)) = j := (hlab 0 2 (by decide)).elim id id
    have hne : d 1 3 (by decide) ≠ d 0 2 (by decide) := fun h => by
      rcases hd 1 3 (by decide) with h₁ | h₁ <;> rcases hd 0 2 (by decide) with h₂ | h₂ <;>
        simp [h, h₂, π.injective.eq_iff] at h₁
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := {d 1 3 (by decide), d 0 2 (by decide)}),
      Finset.prod_pair hne, h13, h02]
    · have hK13 : ∀ a b, (d 1 3 (by decide)).1 = (a, b) →
          ({a, b} : Finset (Fin 4)) ∈ KS.faces ∧ ({a, b} : Finset (Fin 4)) ∉ KS'.faces := by
        intro a b h
        rcases hd 1 3 (by decide) with h₁ | h₁ <;> rw [h] at h₁ <;>
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₁ <;>
          simp [hK.pair_mem_iff, hK'.pair_mem_iff]
      have hK02 : ∀ a b, (d 0 2 (by decide)).1 = (a, b) →
          ({a, b} : Finset (Fin 4)) ∉ KS.faces ∧ ({a, b} : Finset (Fin 4)) ∈ KS'.faces := by
        intro a b h
        rcases hd 0 2 (by decide) with h₁ | h₁ <;> rw [h] at h₁ <;>
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₁ <;>
          simp [hK.pair_mem_iff, hK'.pair_mem_iff]
      simp only [RelativeComplex.cellFactor, hrange, hK13 _ _ rfl, hK02 _ _ rfl, and_false,
        false_and, or_false, false_or, if_true, if_false]
    · intro e he
      contrapose! he
      rw [Function.notMem_mulSupport]
      obtain ⟨a, ha⟩ := π.surjective e.1.1
      obtain ⟨b, hb⟩ := π.surjective e.1.2
      have hab : a ≠ b := fun h => e.2.1.ne (by rw [← ha, ← hb, h])
      have he' : ¬(a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) := by
        rintro h
        refine he ?_
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        have hlt : π a < π b := by rw [ha, hb]; exact e.2.1
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Subtype.ext (((congrArg Subtype.val (dif_pos hlt)).trans
            (Prod.ext ha hb)).symm))
        · exact Or.inl (Subtype.ext (((congrArg Subtype.val (dif_neg hlt.not_gt)).trans
            (Prod.ext ha hb)).symm))
        · exact Or.inr (Subtype.ext (((congrArg Subtype.val (dif_pos hlt)).trans
            (Prod.ext ha hb)).symm))
        · exact Or.inr (Subtype.ext (((congrArg Subtype.val (dif_neg hlt.not_gt)).trans
            (Prod.ext ha hb)).symm))
      refine if_pos ⟨(hrange _ _ _ e).2 ?_, (hrange _ _ _ e).2 ?_⟩
      · rw [← ha, ← hb]
        exact (hK.pair_mem_iff a b).2
          ⟨fun h => he' (.inr (.inr (.inl h))), fun h => he' (.inr (.inr (.inr h)))⟩
      · rw [← ha, ← hb]
        exact (hK'.pair_mem_iff a b).2 ⟨fun h => he' (.inl h), fun h => he' (.inr (.inl h))⟩
  · -- the tetrahedron
    let σ : LW.OrdTetrahedron :=
      ⟨(0, 1, 2, 3), by decide, by decide, by decide, hmem _ (Finset.insert_nonempty _ _)⟩
    have huniq : ∀ σ' : LW.OrdTetrahedron, σ' = σ := by
      rintro ⟨⟨a, b, c, d⟩, hab, hbc, hcd, _⟩
      have key : ∀ a b c d : Fin 4, a < b → b < c → c < d → (a, b, c, d) = (0, 1, 2, 3) := by
        decide
      exact Subtype.ext (key a b c d hab hbc hcd)
    have hσ : ∀ i : Fin 4, σ.toFun i = i := fun i => by fin_cases i <;> rfl
    have : Unique LW.OrdTetrahedron := ⟨⟨σ⟩, huniq⟩
    refine (finprod_unique _).trans ?_
    rw [huniq default]
    refine tetrahedronWeight_eq_weightAt (L₀ := LinearOrder.lift' π π.injective) k QW y σ π
      (fun a b => Iff.rfl) ?_ _ _ (fun e a b he => hy.1 e a b (by simpa only [hσ] using he))
      fun t a b c ht => hy.2 t a b c (by simpa only [hσ] using ht)
    rwa [show σ.toFun = id from funext hσ]

end Quad

end ShortProofs.TuraevViroExtended
