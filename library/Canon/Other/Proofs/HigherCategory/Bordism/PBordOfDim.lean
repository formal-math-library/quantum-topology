import Canon.Other.Proofs.HigherCategory.Bordism.PBord

/-!
# Bordisms of any dimension with any number of directions of composition

The variant of the Gamma-space of bordisms whose manifolds have dimension `D` and are cut in `n`
directions of time. With as many directions as dimensions it agrees with that Gamma-space.
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism

variable {D n m m' m'' : ℕ} {k k' k'' : Fin n → ℕ} {l : ℕ} {a b c : SimplexCategory}

/-- `M` is a smooth family of `D`-dimensional bordisms in `ℝ^N` cut by the grid `I` in `n`
directions of time: it lies in `ℝ^N × ℝ^n`, where it is a family of smooth `D`-submanifolds over
the simplex, inside and closed over the open box, proper over it, bounded, and where the `i`-th
time lies in an `i`-th interval it projects submersively to the times in directions `i, …, n`.



-/
structure IsBordismFamilyOfDimIn (D N : ℕ) (I : IntervalGrid k l) (M : Set (Point n l)) :
    Prop where
  mem_box : ∀ p ∈ M, timeParam p ∈ I.box
  eq_zero : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0
  isFibrewiseSubmanifold : IsFibrewiseSubmanifold D (inclPoint N ⁻¹' M)
  isClosed : ∀ p ∈ closure M, timeParam p ∈ I.box → p ∈ M
  proper : ∀ K, IsCompact K → K ⊆ I.box → IsCompact (M ∩ timeParam ⁻¹' K)
  bounded : Bornology.IsBounded ((fun p : Point n l ↦ p.1.1) '' M)
  submersive : ∀ p ∈ M, ∀ i, ∀ j,
    p.1.2 i ∈ Icc ((I i).lo j p.2) ((I i).hi j p.2) →
      SurjectsOntoTimesFrom (verticalTangent M p) i

/-- A family of bordisms in `ℝ^N` is one in every larger `ℝ^N'`. -/
theorem IsBordismFamilyOfDimIn.mono {I : IntervalGrid k l} {M : Set (Point n l)} {N N' : ℕ}
    (hM : IsBordismFamilyOfDimIn D N I M) (hle : N ≤ N') : IsBordismFamilyOfDimIn D N' I M := by
  refine { hM with eq_zero := fun p hp j hj ↦ hM.eq_zero p hp j (hle.trans hj),
                   isFibrewiseSubmanifold := ?_ }
  have hN := hM.eq_zero
  have hfam := hM.isFibrewiseSubmanifold
  let ι : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N' → ℝ) × (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (fun j ↦ if h : (j : ℕ) < N then v.1 ⟨j, h⟩ else 0, v.2)
        map_add' := fun v w ↦ by ext j <;> simp; split <;> simp
        map_smul' := fun c v ↦ by ext j <;> simp }
  let r : (Fin N' → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (fun j ↦ v.1 (Fin.castLE hle j), v.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hιr : ∀ e, r (ι e) = e := fun e ↦ by
    refine Prod.ext (funext fun j ↦ ?_) rfl
    simp [ι, r]
  have hincl : ∀ q, inclPoint (l := l) N' (Prod.map ι id q) = inclPoint N q := fun q ↦ by
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
    by_cases hj : j < N
    · simp [inclPoint, ι, hj, hj.trans_le hle]
    · simp [inclPoint, ι, hj]
  convert hfam.image_of_retraction ι r hιr using 1
  ext q
  refine ⟨fun hq ↦ ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := exists_inclPoint (hN _ hq)
    refine ⟨q₀, show inclPoint N q₀ ∈ M from hq₀ ▸ hq, ?_⟩
    rw [← hincl] at hq₀
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (congrArg (fun p : Point n l ↦ p.1.2) hq₀))
      (congrArg (fun p : Point n l ↦ p.2) hq₀)
    simpa [inclPoint] using congrArg (fun p : Point n l ↦ p.1.1 j) hq₀
  · rintro ⟨q₀, hq₀, rfl⟩
    show inclPoint N' _ ∈ M
    rw [hincl]
    exact hq₀

/-- `M` is a family of bordisms in some `ℝ^N`, as the colimit over the finite-dimensional
subspaces of `ℝ^∞` has it. -/
def IsBordismFamilyOfDim (D : ℕ) (I : IntervalGrid k l) (M : Set (Point n l)) : Prop :=
  ∃ N, IsBordismFamilyOfDimIn D N I M

namespace IsBordismFamilyOfDim

variable {I : IntervalGrid k l} {M : Set (Point n l)}

theorem intro (mem_box : ∀ p ∈ M, timeParam p ∈ I.box)
    (exists_chart : ∃ N : ℕ, (∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold D (inclPoint N ⁻¹' M))
    (isClosed : ∀ p ∈ closure M, timeParam p ∈ I.box → p ∈ M)
    (proper : ∀ K, IsCompact K → K ⊆ I.box → IsCompact (M ∩ timeParam ⁻¹' K))
    (bounded : Bornology.IsBounded ((fun p : Point n l ↦ p.1.1) '' M))
    (submersive : ∀ p ∈ M, ∀ i, ∀ j,
      p.1.2 i ∈ Icc ((I i).lo j p.2) ((I i).hi j p.2) →
        SurjectsOntoTimesFrom (verticalTangent M p) i) :
    IsBordismFamilyOfDim D I M :=
  let ⟨N, hzero, hfam⟩ := exists_chart
  ⟨N, mem_box, hzero, hfam, isClosed, proper, bounded, submersive⟩

theorem mem_box (hM : IsBordismFamilyOfDim D I M) : ∀ p ∈ M, timeParam p ∈ I.box :=
  hM.choose_spec.mem_box

theorem exists_chart (hM : IsBordismFamilyOfDim D I M) :
    ∃ N : ℕ, (∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold D (inclPoint N ⁻¹' M) :=
  let ⟨N, h⟩ := hM
  ⟨N, h.eq_zero, h.isFibrewiseSubmanifold⟩

theorem isClosed (hM : IsBordismFamilyOfDim D I M) :
    ∀ p ∈ closure M, timeParam p ∈ I.box → p ∈ M :=
  hM.choose_spec.isClosed

theorem proper (hM : IsBordismFamilyOfDim D I M) :
    ∀ K, IsCompact K → K ⊆ I.box → IsCompact (M ∩ timeParam ⁻¹' K) :=
  hM.choose_spec.proper

theorem bounded (hM : IsBordismFamilyOfDim D I M) :
    Bornology.IsBounded ((fun p : Point n l ↦ p.1.1) '' M) :=
  hM.choose_spec.bounded

theorem submersive (hM : IsBordismFamilyOfDim D I M) :
    ∀ p ∈ M, ∀ i, ∀ j, p.1.2 i ∈ Icc ((I i).lo j p.2) ((I i).hi j p.2) →
      SurjectsOntoTimesFrom (verticalTangent M p) i :=
  hM.choose_spec.submersive

theorem exists_chart_le (hM : IsBordismFamilyOfDim D I M) :
    ∃ N, ∀ N', N ≤ N' →
      (∀ p ∈ M, ∀ j, N' ≤ j → p.1.1 j = 0) ∧ IsFibrewiseSubmanifold D (inclPoint N' ⁻¹' M) :=
  let ⟨N, h⟩ := hM
  ⟨N, fun _ hle ↦ ⟨(h.mono hle).eq_zero, (h.mono hle).isFibrewiseSubmanifold⟩⟩

end IsBordismFamilyOfDim

theorem IsBordismFamilyOfDim.eventually_eq_or_notMem {I : IntervalGrid k b.len}
    {part : Fin m → Set (Point n b.len)} (hpart : ∀ β, IsBordismFamilyOfDim D I (part β))
    (hdisj : Pairwise (Function.onFun Disjoint part)) (f : a ⟶ b) {β : Fin m} {p : Point n a.len}
    (hp : (p.1, TopologicalSimplex.map f p.2) ∈ part β)
    (hbox : timeParam (p.1, TopologicalSimplex.map f p.2) ∈ I.box) :
    ∀ᶠ q in nhds p, ∀ γ, γ = β ∨ (q.1, TopologicalSimplex.map f q.2) ∉ part γ := by
  refine Filter.eventually_all.2 fun γ ↦ ?_
  rcases eq_or_ne γ β with h | h
  · exact Filter.Eventually.of_forall fun q ↦ Or.inl h
  · have : (p.1, TopologicalSimplex.map f p.2) ∉ closure (part γ) := fun hc ↦
      Set.disjoint_left.1 (hdisj h.symm) hp ((hpart γ).isClosed _ hc hbox)
    exact ((continuous_pull f).continuousAt.eventually
      (isClosed_closure.isOpen_compl.mem_nhds this)).mono
        fun q hq ↦ Or.inr fun h ↦ hq (subset_closure h)

theorem IsBordismFamilyOfDim.eventually_mem_iff {I : IntervalGrid k b.len}
    {part : Fin m → Set (Point n b.len)} (hpart : ∀ β, IsBordismFamilyOfDim D I (part β))
    (hdisj : Pairwise (Function.onFun Disjoint part)) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    {β : Fin m} {β' : Fin m'} (hβ : φ β = some β') {p : Point n a.len}
    (hbox : timeParam p ∈ (I.reindex g f).box)
    (hp : (p.1, TopologicalSimplex.map f p.2) ∈ part β) :
    ∀ᶠ q in nhds p,
      q ∈ reindexPart I part φ g f β' ↔ (q.1, TopologicalSimplex.map f q.2) ∈ part β := by
  have hall := IsBordismFamilyOfDim.eventually_eq_or_notMem hpart hdisj f hp
    (I.mapsTo_box_reindex g f (x := timeParam p) hbox)
  filter_upwards [((I.reindex g f).isOpen_box.preimage continuous_timeParam).mem_nhds hbox,
    hall] with q hq hall
  refine ⟨fun ⟨_, γ, _, hγ⟩ ↦ ?_, fun h ↦ ⟨hq, β, hβ, h⟩⟩
  rcases hall γ with h | h
  · exact h ▸ hγ
  · exact absurd hγ h

theorem IsBordismFamilyOfDim.verticalTangent_reindex {I : IntervalGrid k b.len}
    {part : Fin m → Set (Point n b.len)} (hpart : ∀ β, IsBordismFamilyOfDim D I (part β))
    (hdisj : Pairwise (Function.onFun Disjoint part)) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    {β : Fin m} {β' : Fin m'} (hβ : φ β = some β') {p : Point n a.len}
    (hbox : timeParam p ∈ (I.reindex g f).box)
    (hp : (p.1, TopologicalSimplex.map f p.2) ∈ part β) :
    verticalTangent (reindexPart I part φ g f β') p =
      verticalTangent (part β) (p.1, TopologicalSimplex.map f p.2) := by
  have h := (Continuous.prodMk_left (X := Ambient n) p.2).continuousAt.eventually
    (IsBordismFamilyOfDim.eventually_mem_iff hpart hdisj φ g f hβ hbox hp)
  unfold verticalTangent
  congr 1
  refine tangentConeAt_congr ?_
  exact nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2 (h.mono fun e he ↦ he))

theorem IsBordismFamilyOfDim.reindex_exists_chart {I : IntervalGrid k b.len}
    {part : Fin m → Set (Point n b.len)} (hpart : ∀ β, IsBordismFamilyOfDim D I (part β))
    (hdisj : Pairwise (Function.onFun Disjoint part)) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) (β' : Fin m') :
    ∃ N : ℕ, (∀ p ∈ reindexPart I part φ g f β', ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold D (inclPoint N ⁻¹' reindexPart I part φ g f β') := by
  choose N hN using fun β ↦ (hpart β).exists_chart_le
  let N₀ := Finset.univ.sup N
  have hN₀ : ∀ β, N β ≤ N₀ := fun β ↦ Finset.le_sup (Finset.mem_univ β)
  refine ⟨N₀, fun p hp j hj ↦ ?_, IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_⟩
  · obtain ⟨β, -, hβ⟩ := hp.2
    exact (hN β N₀ (hN₀ β)).1 _ hβ j hj
  · obtain ⟨hbox, β, hφ, hβ⟩ := hq
    have hfam := ((hN β N₀ (hN₀ β)).2).preimage (TopologicalSimplex.map f).continuous
    obtain ⟨W, hWS, hW, hqW⟩ := mem_nhds_iff.1 ((continuous_inclPoint N₀).continuousAt.eventually
      (IsBordismFamilyOfDim.eventually_mem_iff hpart hdisj φ g f hφ hbox hβ))
    exact ⟨_, W, hfam, hβ, hW, hqW, fun x hx ↦ hWS hx⟩

/-- Reindexing preserves families of bordisms. -/
theorem IsBordismFamilyOfDim.reindex {I : IntervalGrid k b.len}
    {part : Fin m → Set (Point n b.len)} (hpart : ∀ β, IsBordismFamilyOfDim D I (part β))
    (hdisj : Pairwise (Function.onFun Disjoint part)) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) (β' : Fin m') :
    IsBordismFamilyOfDim D (I.reindex g f) (reindexPart I part φ g f β') := by
  refine .intro (fun _ hp ↦ hp.1)
    (IsBordismFamilyOfDim.reindex_exists_chart hpart hdisj φ g f β')
    (fun p hp hbox ↦ ?_) (fun K hK hKbox ↦ ?_) ?_ (fun p hp i j hij ↦ ?_)
  · have hsub : reindexPart I part φ g f β' ⊆ ⋃ β ∈ {β | φ β = some β'},
        (fun q : Point n a.len ↦ (q.1, TopologicalSimplex.map f q.2)) ⁻¹' closure (part β) := by
      rintro q ⟨-, β, hβ, hq⟩
      exact mem_biUnion hβ (subset_closure hq)
    have := closure_minimal hsub
      ((Set.toFinite _).isClosed_biUnion fun β _ ↦ isClosed_closure.preimage (continuous_pull f)) hp
    obtain ⟨β, hβ, hpβ⟩ := Set.mem_iUnion₂.1 this
    have hpbox : timeParam (p.1, TopologicalSimplex.map f p.2) ∈ I.box := by
      exact IntervalGrid.mapsTo_box_reindex I g f (x := timeParam p) hbox
    exact ⟨hbox, β, hβ, (hpart β).isClosed (p.1, TopologicalSimplex.map f p.2) hpβ hpbox⟩
  · have hK' : IsCompact (Prod.map id (TopologicalSimplex.map f) '' K) :=
      hK.image (continuous_id.prodMap (TopologicalSimplex.map f).continuous)
    have hK'box : Prod.map id (TopologicalSimplex.map f) '' K ⊆ I.box :=
      (I.mapsTo_box_reindex g f).mono_left hKbox |>.image_subset
    let piece : Fin m → Set (Point n a.len) := fun β ↦ timeParam ⁻¹' K ∩
      (fun q : Point n a.len ↦ (q.1, TopologicalSimplex.map f q.2)) ⁻¹'
        (part β ∩ timeParam ⁻¹' (Prod.map id (TopologicalSimplex.map f) '' K))
    have hc : ∀ β, IsCompact (piece β) := fun β ↦ by
      have hL := (hpart β).proper _ hK' hK'box
      refine ((hL.image continuous_fst).prod (hK.image continuous_snd)).of_isClosed_subset
        ((hK.isClosed.preimage continuous_timeParam).inter
          (hL.isClosed.preimage (continuous_pull f))) fun q hq ↦ ?_
      exact ⟨⟨_, hq.2, rfl⟩, ⟨_, hq.1, rfl⟩⟩
    have heq : reindexPart I part φ g f β' ∩ timeParam ⁻¹' K =
        ⋃ β ∈ {β | φ β = some β'}, piece β := by
      ext q
      simp only [mem_inter_iff, mem_iUnion, mem_preimage, piece, exists_prop]
      constructor
      · rintro ⟨⟨-, β, hβ, hq⟩, hqK⟩
        exact ⟨β, hβ, hqK, hq, _, hqK, rfl⟩
      · rintro ⟨β, hβ, hqK, hq, -⟩
        exact ⟨⟨hKbox hqK, β, hβ, hq⟩, hqK⟩
    rw [heq]
    exact (Set.toFinite _).isCompact_biUnion fun β _ ↦ hc β
  · refine ((Bornology.isBounded_iUnion).2 fun β ↦ (hpart β).bounded).subset ?_
    rintro _ ⟨q, ⟨-, β, -, hq⟩, rfl⟩
    exact mem_iUnion.2 ⟨β, _, hq, rfl⟩
  · obtain ⟨hbox, β, hφ, hβ⟩ := hp
    rw [IsBordismFamilyOfDim.verticalTangent_reindex hpart hdisj φ g f hφ hbox hβ]
    exact (hpart β).submersive _ hβ i (g i j) hij

/-- A simplex of the bordisms of dimension `D` in `n` directions with `m` labels, after the
colimit over the finite-dimensional ambient spaces: a grid and pairwise disjoint families cut by
it, each in some `ℝ^N`.



-/
@[ext]
structure BordismFamilyOfDim (D n m : ℕ) (k : Fin n → ℕ) (l : ℕ) where
  /-- The grid of intervals. -/
  intervals : IntervalGrid k l
  /-- The family with a given label. -/
  part : Fin m → Set (Point n l)
  isBordismFamily : ∀ β, IsBordismFamilyOfDim D intervals (part β)
  disjoint : Pairwise (Function.onFun Disjoint part)

namespace BordismFamilyOfDim

/-- The union of all labelled parts. -/
def total (σ : BordismFamilyOfDim D n m k l) : Set (Point n l) := ⋃ β, σ.part β

/-- The effect of a map of pointed labels, of monotone maps of interval indices and of a map of
vertices of simplices.

-/
noncomputable def reindex (σ : BordismFamilyOfDim D n m k b.len) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    BordismFamilyOfDim D n m' k' a.len where
  intervals := σ.intervals.reindex g f
  part := reindexPart σ.intervals σ.part φ g f
  isBordismFamily := IsBordismFamilyOfDim.reindex σ.isBordismFamily σ.disjoint φ g f
  disjoint β₁ β₂ hne := Set.disjoint_left.2 fun p ⟨_, γ₁, h₁, hp₁⟩ ⟨_, γ₂, h₂, hp₂⟩ ↦ by
    rcases eq_or_ne γ₁ γ₂ with rfl | hγ
    · exact hne (Option.some_injective _ (h₁.symm.trans h₂))
    · exact Set.disjoint_left.1 (σ.disjoint hγ) hp₁ hp₂

theorem reindex_id (σ : BordismFamilyOfDim D n m k a.len) :
    σ.reindex some (fun _ ↦ OrderHom.id) (𝟙 a) = σ := by
  refine BordismFamilyOfDim.ext σ.intervals.reindex_id (funext fun β ↦ Set.ext fun p ↦ ?_)
  simp only [reindex, reindexPart, IntervalGrid.reindex_id, TopologicalSimplex.map_id]
  exact ⟨fun ⟨_, _, h, hp⟩ ↦ Option.some_injective _ h ▸ hp,
    fun hp ↦ ⟨(σ.isBordismFamily β).mem_box _ hp, β, rfl, hp⟩⟩

theorem reindex_reindex (σ : BordismFamilyOfDim D n m k b.len) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    (φ' : Fin m' → Option (Fin m'')) (g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1))
    (f' : c ⟶ a) :
    (σ.reindex φ g f).reindex φ' g' f' =
      σ.reindex (fun β ↦ (φ β).bind φ') (fun i ↦ (g i).comp (g' i)) (f' ≫ f) := by
  refine BordismFamilyOfDim.ext (σ.intervals.reindex_reindex g f g' f')
    (funext fun β'' ↦ Set.ext fun p ↦ ?_)
  simp only [reindex, reindexPart, IntervalGrid.reindex_reindex, Option.bind_eq_some_iff,
    mem_ofPred_eq, TopologicalSimplex.map_comp]
  constructor
  · rintro ⟨h, β', hβ', -, β, hβ, hp⟩
    exact ⟨h, β, ⟨β', hβ, hβ'⟩, hp⟩
  · rintro ⟨h, β, ⟨β', hβ, hβ'⟩, hp⟩
    have h' : timeParam p ∈ ((σ.intervals.reindex g f).reindex g' f').box := by
      rw [IntervalGrid.reindex_reindex]; exact h
    have h'' : timeParam (p.1, TopologicalSimplex.map f' p.2) ∈ (σ.intervals.reindex g f).box := by
      exact IntervalGrid.mapsTo_box_reindex (σ.intervals.reindex g f) g' f' (x := timeParam p) h'
    exact ⟨h, β', hβ', h'', β, hβ, hp⟩

end BordismFamilyOfDim

/-- A family of bordisms with as many directions as dimensions, regarded as one of that
dimension. -/
@[simps]
def BordismFamily.toOfDim (σ : BordismFamily n m k l) : BordismFamilyOfDim n n m k l where
  intervals := σ.intervals
  part := σ.part
  isBordismFamily β :=
    let h := σ.isBordismFamily β
    .intro h.mem_box h.exists_chart h.isClosed h.proper h.bounded h.submersive
  disjoint := σ.disjoint

end Canon.Bordism

namespace Canon

open Bordism

/-- The Gamma-space of `D`-dimensional bordisms with `n` directions of composition: labels add up
by disjoint union, and the faces in each direction cut along intervals. No Segal or completeness
property is part of it.



-/
noncomputable def PBordOfDim (D n : ℕ) : GammaSpace n where
  obj A :=
    { obj := fun L ↦ BordismFamilyOfDim D n A.1.card (fun i ↦ (A.2.unop i).len) L.unop.len
      map := fun f ↦ ↾fun σ ↦ σ.reindex some (fun _ ↦ OrderHom.id) f.unop
      map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ σ.reindex_id
      map_comp := fun f f' ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        (σ.reindex_reindex some (fun _ ↦ OrderHom.id) f.unop some
          (fun _ ↦ OrderHom.id) f'.unop).symm }
  map {A B} u :=
    { app := fun L ↦ ↾fun σ ↦ σ.reindex u.1.toFun (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
        refine ((σ.reindex_reindex some (fun _ ↦ OrderHom.id) f.unop u.1.toFun
          (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _)).trans ?_).trans
          (σ.reindex_reindex u.1.toFun (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _) some
            (fun _ ↦ OrderHom.id) f.unop).symm
        rw [Category.id_comp, Category.comp_id]
        congr 1
        funext β
        show u.1.toFun β = (u.1.toFun β).bind some
        cases u.1.toFun β <;> rfl }
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ σ.reindex_id)
  map_comp u v := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    (σ.reindex_reindex u.1.toFun (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _) v.1.toFun
      (fun i ↦ (v.2.unop i).toOrderHom) (𝟙 _)).symm)

end Canon
