/-
Families of charts which are flat over a vector space.
-/
import Canon.Lemmas.Topology.Conical.Generation.Slice

/-!
# Families of charts which are flat over a vector space

Let `h i : ℝᵏ × ℝᵐ × C(L i) → X` be charts of a singular manifold, such that the sheets
`w ↦ h i (w, y)` agree where they meet.  If the part of their images over `0` is compact, it is a
compact singular manifold `Λ`, and the charts make up an open embedding of the product `ℝᵏ × Λ`.

## Main results

* `Topology.ConicallySmoothStructure.comp_linear_mem_charts`: charts after linear changes of the
  coordinates.
* `Topology.ConicallySmoothStratifiedSpace.exists_link`: the open embedding of `ℝᵏ × Λ`.
-/

open Set

noncomputable section

namespace Topology

/-- A chart after a linear change of the coordinates of its cone-locus is a chart. -/
theorem ConicallySmoothStructure.comp_linear_mem_charts {X : StratifiedSpace.{0}}
    (a : ConicallySmoothStructure X) {m n : ℕ} {L : StratifiedSpace.{0}}
    {b : ConicallySmoothStructure L} {f : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → X.carrier}
    (hf : (⟨n, L, b, f⟩ : BasicChart ConicallySmoothStructure X) ∈ a.charts)
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (⟨m, L, b, fun z => f (e z.1, z.2)⟩ : BasicChart ConicallySmoothStructure X) ∈ a.charts := by
  have hL : CompactSpace L.carrier := a.compactSpace_link hf
  have he : IsOpenEmbedding fun z : EuclideanSpace ℝ (Fin m) × OpenCone L.carrier =>
      (e z.1, z.2) := (e.toHomeomorph.prodCongr (.refl _)).isOpenEmbedding
  refine a.comp_mem_charts hf m b hL (a.rank_lt_of_mem hf) (fun z => (e z.1, z.2))
    ((a.isStratifiedOpenEmbedding_map hf).comp ⟨he, ⟨⟨_, he.continuous⟩, ContinuousMap.id _,
      fun _ => rfl⟩, rfl, fun _ _ _ _ h => h⟩)
    ⟨he, Conical.smoothOn_base b isOpen_univ e.contDiff.contDiffOn (mapsTo_univ _ _), fun g hg =>
      (Conical.smoothOn_base b isOpen_univ e.symm.contDiff.contDiffOn (mapsTo_univ _ _)).congr ?_⟩
  rintro _ ⟨z, rfl⟩
  simpa using hg z

namespace ConicallySmoothStratifiedSpace

/-- Charts of `ℝᵏ × ℝᵐ × C(L)` which are flat over `ℝᵏ`, with compact slice at `0`, come from a
compact singular manifold `Λ` and an open embedding of `ℝᵏ × Λ`. -/
theorem exists_link (X : ConicallySmoothStratifiedSpace) {ι : Type} {k : ℕ} {m : ι → ℕ}
    {L : ι → ConicallySmoothStratifiedSpace}
    {h : ∀ i, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m i)) × OpenCone (L i).carrier →
      X.carrier}
    (hc : ∀ i, ∃ (n : ℕ) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
        EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m i))),
      (⟨n, (L i).toStratifiedSpace, (L i).str, fun z => h i ((e z.1).1, (e z.1).2, z.2)⟩ :
        BasicChart ConicallySmoothStructure X.toStratifiedSpace) ∈ X.charts)
    (hflat : ∀ i j w w' y y', h i (w, y) = h j (w', y') →
      w = w' ∧ ∀ v, h i (v, y) = h j (v, y'))
    (hK : IsCompact {x | ∃ i y, h i (0, y) = x}) :
    ∃ (Λ : ConicallySmoothStratifiedSpace) (κ : EuclideanSpace ℝ (Fin k) × Λ.carrier → X.carrier)
      (q : Λ.toStratifiedSpace.poset ≃o X.toStratifiedSpace.poset),
      CompactSpace Λ.carrier ∧ Λ.rank = X.rank ∧ IsOpenEmbedding κ ∧
        (range κ = ⋃ i, range (h i)) ∧
        (∀ i, ∃ σ : EuclideanSpace ℝ (Fin (m i)) × OpenCone (L i).carrier → Λ.carrier,
          IsOpenEmbedding σ ∧ ∀ w y, κ (w, σ y) = h i (w, y)) ∧
        (∀ w x, WithUpper.ofUpper (X.toStratifiedSpace.strat (κ (w, x))) =
          q (WithUpper.ofUpper (Λ.toStratifiedSpace.strat x))) ∧
        ∀ η ∈ Λ.charts, ∀ (n : ℕ) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
            EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin η.dim)),
          (⟨n, η.link, η.str, fun z => κ ((e z.1).1, η.map ((e z.1).2, z.2))⟩ :
            BasicChart ConicallySmoothStructure X.toStratifiedSpace) ∈ X.charts := by
  have ho : ∀ i, IsOpenEmbedding (h i) := fun i => by
    obtain ⟨n, e, he⟩ := hc i
    convert (X.str.isOpenEmbedding_map he).comp ((Homeomorph.prodAssoc _ _ _).symm.trans
      (e.symm.toHomeomorph.prodCongr (Homeomorph.refl _))).isOpenEmbedding using 1
    exact funext fun z =>
      congrArg (fun q => h i (q.1, q.2, z.2.2)) (e.apply_symm_apply (z.1, z.2.1)).symm
  let H := {x | ∃ i y, h i (0, y) = x}
  have : CompactSpace H := isCompact_iff_compactSpace.1 hK
  choose c y hy using fun x : H => x.2
  let κ : EuclideanSpace ℝ (Fin k) × H → X.carrier := fun p => h (c p.2) (p.1, y p.2)
  let σ : ∀ i, EuclideanSpace ℝ (Fin (m i)) × OpenCone (L i).carrier → H :=
    fun i z => ⟨h i (0, z), i, z, rfl⟩
  have hσy : ∀ x, σ (c x) (y x) = x := fun x => Subtype.ext (hy x)
  have hκσ : ∀ i w z, κ (w, σ i z) = h i (w, z) := fun i w z => (hflat _ _ _ _ _ _ (hy (σ i z))).2 w
  have hσ : ∀ i, IsOpenEmbedding (σ i) := fun i => by
    refine .of_continuous_injective_isOpenMap (((ho i).continuous.comp
      (continuous_const.prodMk continuous_id)).subtype_mk _) (fun z z' hz => ?_) fun U hU => ?_
    · exact (Prod.ext_iff.1 ((ho i).injective (congrArg Subtype.val hz))).2
    · refine isOpen_induced_iff.2 ⟨_, (ho i).isOpenMap _ (isOpen_univ.prod hU), ?_⟩
      ext x
      constructor
      · rintro ⟨⟨w, z⟩, ⟨-, hz⟩, hx⟩
        exact ⟨z, hz, Subtype.ext (((hflat _ _ _ _ _ _ (hx.trans (hy x).symm)).2 0).trans (hy x))⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(0, z), ⟨mem_univ _, hz⟩, rfl⟩
  have hκ : IsOpenEmbedding κ := by
    refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 ?_) ?_ fun U hU => ?_
    · rintro ⟨w, x⟩
      have h1 := (IsOpenEmbedding.id.prodMap (hσ (c x))).continuousAt_iff (g := κ)
        (x := ((w, y x) : EuclideanSpace ℝ (Fin k) × _))
      rw [show Prod.map id (σ (c x)) (w, y x) = (w, x) from Prod.ext rfl (hσy x)] at h1
      refine h1.1 ?_
      exact (ho (c x)).continuous.continuousAt.congr
        (Filter.Eventually.of_forall fun z => (hκσ _ _ _).symm)
    · rintro ⟨w, x⟩ ⟨w', x'⟩ hx
      obtain ⟨h1, h2⟩ := hflat _ _ _ _ _ _ hx
      exact Prod.ext h1 (Subtype.ext ((hy x).symm.trans ((h2 0).trans (hy x'))))
    · have h1 : κ '' U = ⋃ i, h i '' (Prod.map id (σ i) ⁻¹' U) := by
        ext p
        simp only [mem_image, mem_iUnion]
        constructor
        · rintro ⟨⟨w, x⟩, hx, rfl⟩
          exact ⟨c x, (w, y x), by simpa [hσy] using hx, rfl⟩
        · rintro ⟨i, ⟨w, z⟩, hz, rfl⟩
          exact ⟨(w, σ i z), hz, hκσ i w z⟩
      rw [h1]
      exact isOpen_iUnion fun i => (ho i).isOpenMap _
        (hU.preimage (continuous_id.prodMap (hσ i).continuous))
  let s : ∀ n, EuclideanSpace ℝ (Fin (n + k)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) := fun n =>
    ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
  have hcov : ∀ x : H, ∃ (n : ℕ) (L : StratifiedSpace.{0}) (a : ConicallySmoothStructure L)
      (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → H),
        X.IsFactorChart s κ n L a σ ∧ x ∈ range σ := fun x => by
    obtain ⟨n, e, he⟩ := hc (c x)
    refine ⟨m (c x), (L (c x)).toStratifiedSpace, (L (c x)).str, σ (c x), ⟨hσ _, ?_⟩, _, hσy x⟩
    simp only [hκσ]
    simpa using! X.str.comp_linear_mem_charts he ((s (m (c x))).trans e.symm)
  refine ⟨slice hcov hκ, κ, OrderIso.refl _, this, rfl, hκ, ?_,
    fun i => ⟨σ i, hσ i, hκσ i⟩,
    fun w x => congrArg WithUpper.ofUpper (strat_slice_eq hcov w x), fun η hη n e => ?_⟩
  · ext p
    simp only [mem_range, mem_iUnion]
    exact ⟨fun ⟨⟨w, x⟩, hx⟩ => ⟨c x, (w, y x), hx⟩, fun ⟨i, ⟨w, z⟩, hz⟩ =>
      ⟨(w, σ i z), (hκσ i w z).trans hz⟩⟩
  · simpa using! X.str.comp_linear_mem_charts (mem_charts_slice hcov hκ hη) (e.trans (s η.dim).symm)

end ConicallySmoothStratifiedSpace

end Topology
