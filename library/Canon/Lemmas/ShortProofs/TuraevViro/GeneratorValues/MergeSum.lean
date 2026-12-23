/-
The labelled states of the tetrahedron of a merge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipSum

/-!
# The labelled states of the tetrahedron of a merge

The source of the tetrahedron of a merge consists of the three triangles at the place `1`, its
target of the triangle opposite to that place.  All six edges are in the source, so a labelled
state with given restriction to the source is a state of the last triangle, and its weight is the
factor of the merged vertex, the roots of the dimensions at its three edges and the weight in the
places.

## Main definitions

* `IsMergeSource`: the three triangles at the place `1`.

## Main results

* `exists_reads_merge`: every labelled state of the source is read in the places.
* `sum_merge_eq`: the sum over the labelled states of the tetrahedron.
* `stateWeight_eq_weightAt_merge`: their weights.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum PreAbstractSimplicialComplex
open TuraevViro (DiscClosure RelativeComplex)
open TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

variable {π : Equiv.Perm (Fin 4)} {KS : PreAbstractSimplicialComplex (Fin 4)}

variable (π) in
/-- The source of a merge: the triangles with the places `0 1 2`, `1 2 3` and `0 1 3`. -/
def IsMergeSource (K : PreAbstractSimplicialComplex (Fin 4)) : Prop :=
  ∀ s : Finset (Fin 4), s ∈ K.faces ↔
    s.Nonempty ∧ (s ⊆ {π 0, π 1, π 2} ∨ s ⊆ {π 1, π 2, π 3} ∨ s ⊆ {π 0, π 1, π 3})

/-- Every pair of places is a side of the source of a merge. -/
theorem IsMergeSource.pair_mem (hK : IsMergeSource π KS) (a b : Fin 4) :
    {π a, π b} ∈ KS.faces := by
  rw [hK]
  simp only [Finset.insert_nonempty, true_and, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton, π.injective.eq_iff]
  revert a b
  decide

/-- A triangle of places is in the source of a merge exactly when the place `1` is among its
corners. -/
theorem IsMergeSource.triple_mem_iff (hK : IsMergeSource π KS) {a b c : Fin 4} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : {π a, π b, π c} ∈ KS.faces ↔ 2 - (a + b + c) ≠ 1 := by
  rw [hK]
  simp only [Finset.insert_nonempty, true_and, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton, π.injective.eq_iff]
  revert a b c
  decide

/-- **Every labelled state of the source of a merge is read in the places**, whatever the state
of the last triangle; the states fit the labels. -/
theorem exists_reads_merge (hK : IsMergeSource π KS) (z : LabelledState k C KS) :
    ∃ (e01 e12 e23 e03 x j : SimpleClass C) (σ₀ σ₂ σ : StateIndex k C),
      (∀ p, Reads k π z (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p σ)) ∧
      ∀ a b c : Fin 4, π a < π b → π b < π c → ({a, b, c} : Set (Fin 4)) = {0, 1, 2} →
        σ.labels = (quadLabels e01 e12 e23 e03 x j b c, quadLabels e01 e12 e23 e03 x j a c,
          quadLabels e01 e12 e23 e03 x j a b) := by
  classical
  let ℓ : Fin 4 → Fin 4 → SimpleClass C := fun a b =>
    if h : π a ≠ π b then z.1 (Dart.edge ⟨(π a, π b), h, hK.pair_mem a b⟩)
    else SimpleClass.unit k C
  have hedge : ∀ (e : KS.OrdEdge) (a b : Fin 4), e.1 = (π a, π b) → z.1 e = ℓ a b :=
    fun e a b he => by
      obtain ⟨ha, hb⟩ := Prod.ext_iff.1 he
      have h : π a ≠ π b := fun h => e.2.1.ne (by rw [ha, hb]; exact h)
      simp only [ℓ]
      rw [dif_pos h]
      refine congrArg z.1 (Subtype.ext ?_)
      have hlt : π a < π b := by have := e.2.1; rwa [ha, hb] at this
      rw [he, show Dart.edge (⟨(π a, π b), h, hK.pair_mem a b⟩ : KS.Dart) =
        ⟨(π a, π b), hlt, hK.pair_mem a b⟩ from dif_pos hlt]
  have hsymm : ∀ a b, ℓ a b = ℓ b a := fun a b => by
    simp only [ℓ]
    by_cases h : π a ≠ π b
    · rw [dif_pos h, dif_pos h.symm]
      exact congrArg z.1 ((Dart.edge_eq_iff _ _).2 (Or.inr rfl))
    · rw [dif_neg h, dif_neg fun h' => h h'.symm]
  have htri : ∀ m : Fin 4, m ≠ 1 → ∃ i : StateIndex k C, ∀ (t : KS.OrdTriangle)
      (a b c : Fin 4), t.1 = (π a, π b, π c) → 2 - (a + b + c) = m →
      i = stateIndex k z.1 t (z.2 t) := by
    intro m hm
    obtain ⟨a₀, b₀, c₀, h₁, h₂, hm₀⟩ := exists_sorted π m
    let t₀ : KS.OrdTriangle := ⟨(π a₀, π b₀, π c₀), h₁, h₂,
      (hK.triple_mem_iff (fun h => h₁.ne (congrArg π h)) (fun h => (h₁.trans h₂).ne (congrArg π h))
        fun h => h₂.ne (congrArg π h)).2 (hm₀ ▸ hm)⟩
    refine ⟨stateIndex k z.1 t₀ (z.2 t₀), fun t a b c ht hm' => ?_⟩
    obtain rfl : t₀ = t := by
      have g := t.2.1; have g' := t.2.2.1
      rw [ht] at g g'
      obtain ⟨rfl, rfl, rfl⟩ := sorted_unique h₁ h₂ g g' (hm₀.trans hm'.symm)
      exact Subtype.ext ht.symm
    rfl
  obtain ⟨σ₀, hσ₀⟩ := htri 0 (by decide)
  obtain ⟨σ₂, hσ₂⟩ := htri 2 (by decide)
  obtain ⟨σ, hσ⟩ := htri 3 (by decide)
  have hquad : ∀ a b, a ≠ b →
      quadLabels (ℓ 0 1) (ℓ 1 2) (ℓ 2 3) (ℓ 0 3) (ℓ 1 3) (ℓ 0 2) a b = ℓ a b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd rfl hab
        | rfl
        | exact hsymm _ _
  refine ⟨ℓ 0 1, ℓ 1 2, ℓ 2 3, ℓ 0 3, ℓ 1 3, ℓ 0 2, σ₀, σ₂, σ,
    fun p => ⟨fun e a b he => ?_, fun t a b c ht => ?_⟩, fun a b c hab hbc hset => ?_⟩
  · rw [hedge e a b he, hquad a b fun h => e.2.1.ne (by
      rw [(Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2, h])]
  · obtain ⟨h₁, h₂⟩ : t.1.1 < t.1.2.1 ∧ t.1.2.1 < t.1.2.2 := ⟨t.2.1, t.2.2.1⟩
    simp only [ht] at h₁ h₂
    have hsub : ({π a, π b, π c} : Finset (Fin 4)) ∈ KS.faces := by
      have := t.2.2.2; rwa [ht] at this
    have hm := (hK.triple_mem_iff (fun h => h₁.ne (congrArg π h))
      (fun h => (h₁.trans h₂).ne (congrArg π h)) fun h => h₂.ne (congrArg π h)).1 hsub
    have hm' : ∀ m : Fin 4, m ≠ 1 → m = 0 ∨ m = 2 ∨ m = 3 := by decide
    show ![σ₀, p, σ₂, σ] (2 - (a + b + c)) = _
    rcases hm' _ hm with hm | hm | hm <;> rw [hm]
    exacts [hσ₀ t a b c ht hm, hσ₂ t a b c ht hm, hσ t a b c ht hm]
  · have hne : a ≠ b ∧ a ≠ c ∧ b ≠ c := ⟨fun h => hab.ne (congrArg π h),
      fun h => (hab.trans hbc).ne (congrArg π h), fun h => hbc.ne (congrArg π h)⟩
    have hm : 2 - (a + b + c) = (3 : Fin 4) := by
      have e : ({a, b, c} : Finset (Fin 4)) = {0, 1, 2} :=
        Finset.coe_injective (by simpa using hset)
      revert e hne
      clear hset hab hbc
      revert a b c
      decide
    let t : KS.OrdTriangle := ⟨(π a, π b, π c), hab, hbc,
      (hK.triple_mem_iff hne.1 hne.2.1 hne.2.2).2 (hm ▸ by decide)⟩
    rw [hσ t a b c rfl hm, hquad b c hne.2.2, hquad a c hne.2.1, hquad a b hne.1]
    exact Prod.ext (hedge _ b c rfl) (Prod.ext (hedge _ a c rfl) (hedge _ a b rfl))

variable {LW : PreAbstractSimplicialComplex (Fin 4)}

open Classical in
/-- **The sum over the labelled states of the tetrahedron of a merge** with a given restriction
to the source is the sum over the states of the last triangle. -/
theorem sum_merge_eq [Fintype (SimpleClass C)] [Fintype (LabelledState k C LW)]
    (hK : IsMergeSource π KS) (hL : (Finset.univ : Finset (Fin 4)) ∈ LW.faces)
    {f : Fin 4 → Fin 4} (hf : StrictMono f) (hfL : ∀ s ∈ KS.faces, s.image f ∈ LW.faces)
    (z : LabelledState k C KS) {e01 e12 e23 e03 x j : SimpleClass C}
    {σ₀ σ₂ σ : StateIndex k C}
    (hz : ∀ p, Reads k π z (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p σ))
    {M : Type*} [AddCommMonoid M] (G : LabelledState k C LW → M) (F : StateIndex k C → M)
    (hG : ∀ y p, Reads k π y (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p σ) →
      y.restrict f hf hfL k = z → G y = F p)
    (hF : ∀ p, (∃ a b c, π a < π b ∧ π b < π c ∧
      (quadStates k σ₀ σ₂ p σ a b c).labels ≠ (quadLabels e01 e12 e23 e03 x j b c,
        quadLabels e01 e12 e23 e03 x j a c, quadLabels e01 e12 e23 e03 x j a b)) → F p = 0) :
    ∑ y, (if y.restrict f hf hfL k = z then G y else 0) = ∑ p, F p := by
  obtain rfl : f = id := funext fun i => le_antisymm (hf.le_id i) (hf.id_le i)
  have hmem : ∀ s : Finset (Fin 4), s.Nonempty → s ∈ LW.faces := fun s hs =>
    mem_faces_of_subset hL (Finset.subset_univ _) hs
  obtain ⟨a₁, b₁, c₁, h₁, h₁', hm₁⟩ := exists_sorted π 1
  let t₁ : LW.OrdTriangle := ⟨(π a₁, π b₁, π c₁), h₁, h₁', hmem _ (Finset.insert_nonempty _ _)⟩
  have hreads : ∀ y : LabelledState k C LW, y.restrict id hf hfL k = z →
      Reads k π y (quadLabels e01 e12 e23 e03 x j)
        (quadStates k σ₀ σ₂ (stateIndex k y.1 t₁ (y.2 t₁)) σ) := by
    intro y hy
    refine ⟨fun e a b he => ?_, fun t a b c ht => ?_⟩
    · have hlt : π a < π b := by have := e.2.1; rwa [he] at this
      refine Eq.trans ?_ ((hz σ₀).1 ⟨(π a, π b), hlt, hK.pair_mem a b⟩ a b rfl)
      rw [← hy]
      exact congrArg y.1 (Subtype.ext he)
    · obtain ⟨g₁, g₂⟩ : π a < π b ∧ π b < π c := by
        refine ⟨?_, ?_⟩
        · have := t.2.1; rwa [ht] at this
        · have := t.2.2.1; rwa [ht] at this
      by_cases hm : 2 - (a + b + c) = 1
      · obtain ⟨rfl, rfl, rfl⟩ := sorted_unique g₁ g₂ h₁ h₁' (hm.trans hm₁.symm)
        obtain rfl : t = t₁ := Subtype.ext ht
        show ![σ₀, _, σ₂, σ] (2 - (a + b + c)) = _
        rw [hm]
        rfl
      · have htm := (hK.triple_mem_iff (fun h => g₁.ne (congrArg π h))
          (fun h => (g₁.trans g₂).ne (congrArg π h)) fun h => g₂.ne (congrArg π h)).2 hm
        refine Eq.trans ((hz _).2 ⟨(π a, π b, π c), g₁, g₂, htm⟩ a b c rfl) ?_
        subst hy
        obtain rfl : t = mapTriangle id hf hfL ⟨(π a, π b, π c), g₁, g₂, htm⟩ := Subtype.ext ht
        rfl
  rw [← Finset.sum_filter]
  refine Finset.sum_of_injOn (fun y => stateIndex k y.1 t₁ (y.2 t₁)) ?_
    (fun y _ => Finset.mem_univ _) ?_ fun y hy =>
      hG y _ (hreads y (Finset.mem_filter.1 hy).2) (Finset.mem_filter.1 hy).2
  · intro y hy y' hy' he
    have e := hreads y (Finset.mem_filter.1 hy).2
    rw [show stateIndex k y.1 t₁ (y.2 t₁) = stateIndex k y'.1 t₁ (y'.2 t₁) from he] at e
    exact e.eq k (hreads y' (Finset.mem_filter.1 hy').2)
  · intro p _ hne
    refine hF p (by_contra fun hbad => hne ?_)
    push Not at hbad
    obtain ⟨y, hy⟩ := exists_reads_of_fit (K := LW) k hbad
    have hyz : y.restrict id hf hfL k = z :=
      Reads.eq k (χ := quadLabels e01 e12 e23 e03 x j) (s := quadStates k σ₀ σ₂ p σ)
        ⟨fun e a b he => hy.1 (mapEdge id hf hfL e) a b he,
          fun t a b c ht => hy.2 (mapTriangle id hf hfL t) a b c ht⟩ (hz p)
    refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyz⟩, ?_⟩
    have := hy.2 t₁ a₁ b₁ c₁ rfl
    show stateIndex k y.1 t₁ (y.2 t₁) = p
    rw [← this]
    show ![σ₀, p, σ₂, σ] (2 - (a₁ + b₁ + c₁)) = p
    rw [hm₁]
    rfl

variable {nB : ℕ} {KS' : PreAbstractSimplicialComplex (Fin nB)} {PS : Set (Fin 3 → Fin 4)}
  {PS' : Set (Fin 3 → Fin nB)} {ι' : Type} {vS : ι' → Fin 4} {vS' : ι' → Fin nB}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'} {QW : Set (Fin 4 → Fin 4)}

open Classical in
/-- **The weight of a labelled state of the tetrahedron of a merge**, read in the places: the
factor of the merged vertex and the roots of the dimensions at its three edges times the weight
in the places. -/
theorem stateWeight_eq_weightAt_merge [Fintype (SimpleClass C)]
    (W : RelativeComplex S S' LW QW) (hK : IsMergeSource π KS)
    (hK' : ∀ s : Finset (Fin nB),
      s ∈ KS'.faces ↔ s.Nonempty ∧ s.image W.target ⊆ {π 0, π 2, π 3})
    (hp : π 1 ∉ Set.range W.target) (hp' : ∀ a : Fin 4, a ≠ 1 → π a ∈ Set.range W.target)
    (hL : (Finset.univ : Finset (Fin 4)) ∈ LW.faces)
    (hQ : (id : Fin 4 → Fin 4) ∈ QW ↔ Equiv.Perm.sign π = 1)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (y : LabelledState k C LW)
    {e01 e12 e23 e03 x j : SimpleClass C} {σ₀ σ₂ p σ : StateIndex k C}
    (hy : Reads k π y (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p σ)) :
    W.stateWeight k r D y =
      D.1⁻¹ * (r.1 e01 * r.1 e12 * r.1 x) *
        letI : LinearOrder (Fin 4) := LinearOrder.lift' π π.injective
        (modelEdges k (quadLabels e01 e12 e23 e03 x j)).weightAt
          (modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p σ))
          false (id : Fin 4 → Fin 4) Function.injective_id := by
  have hid : ∀ {g : Fin 4 → Fin 4}, StrictMono g → g = id := fun hg =>
    funext fun i => le_antisymm (hg.le_id i) (hg.id_le i)
  have hmem : ∀ s : Finset (Fin 4), s.Nonempty → s ∈ LW.faces := fun s hs =>
    mem_faces_of_subset hL (Finset.subset_univ _) hs
  rw [RelativeComplex.stateWeight]
  congr 1
  · -- the factors of the cells
    have hsv : ∀ v : Fin 4, v ∈ Set.range W.source := fun v => by
      rw [hid W.source_strictMono]
      simp
    have hvert : ∀ v : Fin 4, RelativeComplex.cellFactor k (v ∈ Set.range W.source)
        (v ∈ Set.range W.target) (PivotalCategoryB.categoryDim k
          fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹ = if v = π 1 then D.1⁻¹ else 1 := by
      intro v
      obtain ⟨a, rfl⟩ := π.surjective v
      by_cases ha : a = 1
      · subst ha
        simp [RelativeComplex.cellFactor, hsv, hp]
      · simp [RelativeComplex.cellFactor, hsv, hp' a ha, π.injective.eq_iff, ha]
    rw [RelativeComplex.cellWeight, finprod_congr hvert,
      finprod_eq_single _ (π 1) (fun v hv => if_neg hv), if_pos rfl]
    refine congrArg (D.1⁻¹ * ·) ?_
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
    have h01 : y.1 (d 0 1 (by decide)) = e01 := (hlab 0 1 (by decide)).elim id id
    have h12 : y.1 (d 1 2 (by decide)) = e12 := (hlab 1 2 (by decide)).elim id id
    have h13 : y.1 (d 1 3 (by decide)) = x := (hlab 1 3 (by decide)).elim id id
    have hne : ∀ a b c e (h : a ≠ b) (h' : c ≠ e), ¬(a = c ∧ b = e) → ¬(a = e ∧ b = c) →
        d a b h ≠ d c e h' := fun a b c e h h' n₁ n₂ he => by
      rcases hd a b h with u | u <;> rcases hd c e h' with u' | u' <;>
        rw [he, u', Prod.ext_iff, π.injective.eq_iff, π.injective.eq_iff] at u
      all_goals (obtain ⟨rfl, rfl⟩ := u; simp at n₁ n₂)
    have htarget : ∀ e : LW.OrdEdge, e ∈ Set.range W.targetEdge ↔ e.1.1 ≠ π 1 ∧ e.1.2 ≠ π 1 := by
      intro e
      constructor
      · rintro ⟨e', rfl⟩
        exact ⟨fun h => hp ⟨_, h⟩, fun h => hp ⟨_, h⟩⟩
      · rintro ⟨h₁, h₂⟩
        have hr : ∀ v, v ≠ π 1 → v ∈ Set.range W.target := fun v hv => by
          obtain ⟨a, rfl⟩ := π.surjective v
          exact hp' a fun h => hv (by rw [h])
        obtain ⟨u, hu⟩ := hr _ h₁
        obtain ⟨w, hw⟩ := hr _ h₂
        have hsub : ∀ v, v ≠ π 1 → v ∈ ({π 0, π 2, π 3} : Finset (Fin 4)) := fun v hv => by
          obtain ⟨a, rfl⟩ := π.surjective v
          simp only [Finset.mem_insert, Finset.mem_singleton, π.injective.eq_iff]
          have : ∀ a : Fin 4, a ≠ 1 → a = 0 ∨ a = 2 ∨ a = 3 := by decide
          exact this a fun h => hv (by rw [h])
        refine ⟨⟨(u, w), W.target_strictMono.lt_iff_lt.1 (hu ▸ hw ▸ e.2.1), (hK' _).2
          ⟨Finset.insert_nonempty _ _, ?_⟩⟩, Subtype.ext (Prod.ext hu hw)⟩
        simp only [Finset.image_insert, Finset.image_singleton, hu, hw, Finset.insert_subset_iff,
          Finset.singleton_subset_iff]
        exact ⟨hsub _ h₁, hsub _ h₂⟩
    have hsource : ∀ e : LW.OrdEdge, e ∈ Set.range W.sourceEdge := fun e => by
      obtain ⟨a, ha⟩ := π.surjective e.1.1
      obtain ⟨b, hb⟩ := π.surjective e.1.2
      refine ⟨⟨e.1, e.2.1, by rw [← ha, ← hb]; exact hK.pair_mem a b⟩, Subtype.ext ?_⟩
      show (W.source e.1.1, W.source e.1.2) = _
      rw [hid W.source_strictMono]
      rfl
    have n01 : (0 : Fin 4) ≠ 1 := by decide
    have n12 : (1 : Fin 4) ≠ 2 := by decide
    have n13 : (1 : Fin 4) ≠ 3 := by decide
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := {d 0 1 n01, d 1 2 n12, d 1 3 n13}),
      Finset.prod_insert (by simp [hne 0 1 1 2 n01 n12 (by decide) (by decide),
        hne 0 1 1 3 n01 n13 (by decide) (by decide)]),
      Finset.prod_pair (hne 1 2 1 3 n12 n13 (by decide) (by decide)), mul_assoc]
    · have hone : ∀ a b (h : a ≠ b), a = 1 ∨ b = 1 → d a b h ∉ Set.range W.targetEdge := by
        intro a b h hab hmem'
        obtain ⟨n₁, n₂⟩ := (htarget _).1 hmem'
        rcases hd a b h with u | u <;> rw [u] at n₁ n₂ <;> rcases hab with rfl | rfl <;>
          first
            | exact n₁ rfl
            | exact n₂ rfl
      simp only [RelativeComplex.cellFactor, hsource, hone 0 1 n01 (Or.inr rfl),
        hone 1 2 n12 (Or.inl rfl), hone 1 3 n13 (Or.inl rfl), and_false, or_false, if_false,
        if_true, h01, h12, h13]
    · intro e he
      contrapose! he
      rw [Function.notMem_mulSupport]
      refine if_pos ⟨hsource e, (htarget e).2 ⟨fun h => he ?_, fun h => he ?_⟩⟩
      all_goals
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        obtain ⟨a, ha⟩ := π.surjective e.1.1
        obtain ⟨b, hb⟩ := π.surjective e.1.2
        have hlt : π a < π b := by rw [ha, hb]; exact e.2.1
        have hab : a ≠ b := fun h => hlt.ne (congrArg π h)
        have key : ∀ c f (hcf : c ≠ f), (a = c ∧ b = f ∨ a = f ∧ b = c) → e = d c f hcf := by
          intro c f hcf hc
          refine Subtype.ext ?_
          rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ((congrArg Subtype.val (dif_pos hlt)).trans (Prod.ext ha hb)).symm
          · exact ((congrArg Subtype.val (dif_neg hlt.not_gt)).trans (Prod.ext ha hb)).symm
        have h1 : a = 1 ∨ b = 1 := by
          first
            | exact Or.inl (π.injective (ha.trans h))
            | exact Or.inr (π.injective (hb.trans h))
        have hcases : ∀ a b : Fin 4, a ≠ b → a = 1 ∨ b = 1 →
            (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) ∨
              (a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) := by decide
        exact (hcases a b hab h1).imp (key 0 1 (by decide))
          (Or.imp (key 1 2 (by decide)) (key 1 3 (by decide)))
  · -- the tetrahedron
    let σ' : LW.OrdTetrahedron :=
      ⟨(0, 1, 2, 3), by decide, by decide, by decide, hmem _ (Finset.insert_nonempty _ _)⟩
    have huniq : ∀ τ : LW.OrdTetrahedron, τ = σ' := by
      rintro ⟨⟨a, b, c, d⟩, hab, hbc, hcd, _⟩
      have key : ∀ a b c d : Fin 4, a < b → b < c → c < d → (a, b, c, d) = (0, 1, 2, 3) := by
        decide
      exact Subtype.ext (key a b c d hab hbc hcd)
    have hσ' : ∀ i : Fin 4, σ'.toFun i = i := fun i => by fin_cases i <;> rfl
    have : Unique LW.OrdTetrahedron := ⟨⟨σ'⟩, huniq⟩
    refine (finprod_unique _).trans ?_
    rw [huniq default]
    refine tetrahedronWeight_eq_weightAt (L₀ := LinearOrder.lift' π π.injective) k QW y σ' π
      (fun a b => Iff.rfl) ?_ _ _ (fun e a b he => hy.1 e a b (by simpa only [hσ'] using he))
      fun t a b c ht => hy.2 t a b c (by simpa only [hσ'] using ht)
    rwa [show σ'.toFun = id from funext hσ']

end ShortProofs.TuraevViroExtended
