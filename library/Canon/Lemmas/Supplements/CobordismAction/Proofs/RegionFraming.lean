import Canon.Lemmas.Bordism.Higher.LocalModels
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BaseChangeFramed
import Canon.Lemmas.Supplements.CobordismAction.RegionGraph

/-!
# Framings of relations over the strand region

A continuous family of linear maps that is injective on the vertical vectors of a relation is a
framing of it, when the relation is given by the right number of equations.  Framings of finitely
many disjoint relations form one of their union.

## Main results

* `Supplements.IsPictureRelation.isFramedRegion_regionGraph`: the framing of a relation.
* `Supplements.IsFramedRegion.iUnion`: the framing of a union.
-/

open Bundle Function Set Filter HigherBord HigherFusion CobordismSingularities
  CobordismSingularities.Collar

noncomputable section

namespace Supplements

variable {a c l : ℕ}

/-- **Framings of relations.**  A continuous family of linear maps to `ℝ^(3-j)` that is injective
on the vertical vectors in the orthant is a framing of a relation given by `a + j` equations. -/
theorem IsPictureRelation.isFramedRegion_regionGraph {j : ℕ} {Z : Type} {J : Cell}
    {θ : Fin (l + 1) →o Fin (J.dim + 1)} {C : Set (Fin 3 → ℝ)} {E : Set (Total a 3 l)}
    (hE : IsPictureRelation J θ C E (a + j)) (z : Z)
    {φ : (Fin a → ℝ) → (Fin 3 → ℝ) →
      (Fin a → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (3 - j))}
    (hφ : Continuous fun q : ((Fin a → ℝ) × (Fin 3 → ℝ)) × ((Fin a → ℝ) × (Fin 3 → ℝ)) =>
      φ q.1.1 q.1.2 q.2)
    (hinj : ∀ x ∈ E, (∀ i : Fin a, (i : ℕ) < c → 0 ≤ x.1 i) → ∀ v ∈ verticalSpace E x,
      φ x.1 x.2.1 v = 0 → v = 0) :
    IsFramedRegion E c (regionGraph E c z φ) := by
  refine ⟨fun q => ⟨WithTopology.toTopology ⊥ z, φ q.1.1.1 q.1.1.2.1 q.1.2⟩, ?_,
    fun x hx hpos => ?_, image_eq_range _ _⟩
  · refine (Trivial.homeomorphProd _ _).symm.continuous.comp (continuous_const.prodMk (hφ.comp
      (f := fun q : orthantBundle E c => ((q.1.1.1, q.1.1.2.1), q.1.2)) ?_))
    fun_prop
  · let T : verticalSpace E x →ₗ[ℝ] EuclideanSpace ℝ (Fin (3 - j)) :=
      φ x.1 x.2.1 ∘ₗ (verticalSpace E x).subtype
    have hT : Injective T := (injective_iff_map_eq_zero T).2 fun v hv =>
      Subtype.ext (hinj x hx hpos v.1 v.2 hv)
    have hdim : Module.finrank ℝ (verticalSpace E x) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 - j))) := by
      have := hE.finrank_verticalSpace hx
      rw [finrank_euclideanSpace_fin]
      omega
    refine ⟨WithTopology.toTopology ⊥ z, LinearMap.linearEquivOfInjective T hT hdim,
      fun q hq => ?_⟩
    subst hq
    rfl

/-- Framings of finitely many disjoint closed families form a framing of their union. -/
theorem IsFramedRegion.iUnion {ι : Type*} [Finite ι] {F X : Type} {V : X → Type}
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] {E : ι → Set (Total a 3 l)}
    {U : ι → Set (GraphInf F V 3 l)} (hU : ∀ v, IsFramedRegion (E v) c (U v))
    (hE : ∀ v, IsClosed (E v)) (hdisj : Pairwise (onFun Disjoint E)) :
    IsFramedRegion (⋃ v, E v) c (⋃ v, U v) := by
  choose Φ hΦ hlin hUΦ using hU
  have hvert : ∀ {v x}, x ∈ E v → verticalSpace (⋃ w, E w) x = verticalSpace (E v) x :=
    fun hx => verticalSpace_eq_of_eventually (eventually_mem_iUnion_iff hE hdisj hx)
  have hmem : ∀ {v} {q : orthantBundle (⋃ w, E w) c}, q.1.1 ∈ E v → q.1 ∈ orthantBundle (E v) c :=
    fun {v q} hq => ⟨⟨hq, hvert hq ▸ q.2.1.2⟩, q.2.2⟩
  choose idx hidx using fun q : orthantBundle (⋃ w, E w) c => mem_iUnion.1 q.2.1.1
  have hagree : ∀ {v} {q : orthantBundle (⋃ w, E w) c} (hq : q.1.1 ∈ E v),
      Φ (idx q) ⟨q.1, hmem (hidx q)⟩ = Φ v ⟨q.1, hmem hq⟩ := fun {v q} hq => by
    obtain rfl : idx q = v := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) (hidx q) hq
    rfl
  refine ⟨fun q => Φ (idx q) ⟨q.1, hmem (hidx q)⟩, continuous_iff_continuousAt.2 fun q => ?_,
    fun x hx hpos => ?_, ?_⟩
  · refine continuousAt_of_eventually_eq (hΦ (idx q)) continuous_subtype_val.continuousAt ?_
    filter_upwards [(continuous_fst.comp continuous_subtype_val).continuousAt.eventually
      (eventually_mem_iUnion_iff hE hdisj (hidx q))] with q' hq'
    exact ⟨hmem (hq'.1 q'.2.1.1), hagree (hq'.1 q'.2.1.1)⟩
  · obtain ⟨v, hv⟩ := mem_iUnion.1 hx
    obtain ⟨z, e, he⟩ := hlin v x hv hpos
    refine ⟨z, (LinearEquiv.ofEq _ _ (hvert hv)).trans e, fun q hq => ?_⟩
    subst hq
    exact (hagree hv).trans (he ⟨q.1, hmem hv⟩ rfl)
  · ext z
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨v, hz⟩
      rw [hUΦ v] at hz
      obtain ⟨q, rfl⟩ := hz
      exact ⟨⟨q.1, ⟨mem_iUnion.2 ⟨v, q.2.1.1⟩, (hvert q.2.1.1).symm ▸ q.2.1.2⟩, q.2.2⟩,
        Prod.ext rfl (hagree q.2.1.1)⟩
    · rintro ⟨q, rfl⟩
      refine ⟨idx q, ?_⟩
      rw [hUΦ]
      exact ⟨⟨q.1, hmem (hidx q)⟩, rfl⟩

end Supplements
