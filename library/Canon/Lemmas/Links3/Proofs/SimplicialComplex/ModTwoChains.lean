import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.Lemmas.SimplicialComplex.ChainOrderIso
import Canon.Lemmas.SimplicialComplex.SurfaceEuler

/-!
# Chains modulo two on finite sets of faces and the simplicial chain complex

The count of dimensions for closed combinatorial surfaces works with functions to `ZMod 2` on
finite sets of faces and with the map `PreAbstractSimplicialComplex.incidence` between them.
When the finite sets consist of all simplices of dimension `q + 1` and of all simplices of
dimension `q`, these functions are the simplicial chains with coefficients in `ZMod 2`, the
map is the differential of `AbstractSimplicialComplex.simplicialChainComplex`, and
`PreAbstractSimplicialComplex.vertexChain` is the chain of one vertex. The signs of the
differential, and with them the order of the vertices, disappear modulo two.

A `PreAbstractSimplicialComplex` on `V` need not contain every point of `V`, so its chain complex
is that of the same complex on its own set of vertices.

## Main results

* `Published3.Links.ModTwoChains.incidence_chainEquiv`: the incidence map is the differential.
* `Published3.Links.ModTwoChains.vertexChain_eq_chainEquiv`: the chain of a vertex.
* `Published3.Links.ModTwoChains.mem_iff_exists_simplex`: the two results apply to the faces of
  any `PreAbstractSimplicialComplex`.
-/

open Finset AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace Published3.Links.ModTwoChains

universe u

variable {V : Type*} {W : Type u} {K : AbstractSimplicialComplex W} {f : W ↪ V}
  {q : ℕ} {A B : Finset (Finset V)}

/-- The `q`-simplices of a complex are the elements of a finite set `A` that consists of their
sets of vertices, the vertices being embedded into `V`. -/
noncomputable def simplexEquiv (hA : ∀ s, s ∈ A ↔ ∃ t : K.Simplex q, t.vertices.map f = s) :
    K.Simplex q ≃ ↥A :=
  Equiv.ofBijective (fun t => ⟨t.vertices.map f, (hA _).2 ⟨t, rfl⟩⟩)
    ⟨fun _ _ h => Simplex.ext (map_injective f (congrArg Subtype.val h)),
      fun s => ((hA s.1).1 s.2).imp fun _ h => Subtype.ext h⟩

/-- The simplicial `q`-chains modulo two are the functions on the finite set `A`. -/
noncomputable def chainEquiv (hA : ∀ s, s ∈ A ↔ ∃ t : K.Simplex q, t.vertices.map f = s) :
    (K.Simplex q →₀ ZMod 2) ≃ₗ[ZMod 2] (↥A → ZMod 2) :=
  Finsupp.domLCongr (simplexEquiv hA) ≪≫ₗ Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) ↥A

theorem chainEquiv_apply (hA : ∀ s, s ∈ A ↔ ∃ t : K.Simplex q, t.vertices.map f = s)
    (c : K.Simplex q →₀ ZMod 2) (t : K.Simplex q) :
    chainEquiv hA c (simplexEquiv hA t) = c t := by
  simp [chainEquiv]

/-- A complex `L` on `V`, regarded as a complex on its own set of vertices. -/
def vertexComplex (L : PreAbstractSimplicialComplex V) :
    AbstractSimplicialComplex {v : V // {v} ∈ L.faces} where
  faces := {s | s.map (.subtype _) ∈ L.faces}
  isRelLowerSet_faces := fun _ hs => ⟨map_nonempty.1 (L.isRelLowerSet_faces hs).1,
    fun _ hts ht => (L.isRelLowerSet_faces hs).2 (map_subset_map.2 hts) ht.map⟩
  singleton_mem v := by
    change ({v} : Finset {v : V // {v} ∈ L.faces}).map _ ∈ L.faces
    rw [map_singleton]
    exact v.2

/-- The faces of a complex `L` with `q + 1` vertices are the `q`-simplices of `L`, regarded as a
complex on its own set of vertices. So the two theorems below apply to the finite sets of all
faces of `L` with a given number of vertices. -/
theorem mem_iff_exists_simplex (L : PreAbstractSimplicialComplex V) (s : Finset V) :
    s ∈ L.faces ∧ s.card = q + 1 ↔
      ∃ t : (vertexComplex L).Simplex q, t.vertices.map (.subtype _) = s := by
  constructor
  · rintro ⟨hs, hq⟩
    classical
    have h : (s.subtype fun v => {v} ∈ L.faces).map (.subtype _) = s :=
      subtype_map_of_mem fun v hv => (L.isRelLowerSet_faces hs).2 (singleton_subset_iff.2 hv)
        (singleton_nonempty v)
    exact ⟨⟨s.subtype _, (congrArg (· ∈ L.faces) h).mpr hs,
      (card_map _).symm.trans ((congrArg card h).trans hq)⟩, h⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.mem, (card_map _).trans t.card_eq⟩

variable [DecidableEq V]

theorem chainEquiv_single (hA : ∀ s, s ∈ A ↔ ∃ t : K.Simplex q, t.vertices.map f = s)
    (s : K.Simplex q) (r : ZMod 2) :
    chainEquiv hA (Finsupp.single s r) = Pi.single (simplexEquiv hA s) r := by
  funext a
  obtain ⟨t, rfl⟩ := (simplexEquiv hA).surjective a
  classical
  rw [chainEquiv_apply, Finsupp.single_apply, Pi.single_apply]
  exact if_congr ((simplexEquiv hA).injective.eq_iff.symm.trans eq_comm) rfl rfl

/-- **The chain of a vertex** is the corresponding generator of the simplicial `0`-chains. -/
theorem vertexChain_eq_chainEquiv (hB : ∀ s, s ∈ B ↔ ∃ t : K.Simplex 0, t.vertices.map f = s)
    (v : W) :
    vertexChain B (f v) =
      chainEquiv hB (Finsupp.single ⟨{v}, K.singleton_mem v, card_singleton v⟩ 1) := by
  rw [chainEquiv_single]
  funext s
  rw [Pi.single_apply]
  refine if_congr ?_ rfl rfl
  rw [Subtype.ext_iff, ← map_singleton]
  rfl

variable [LinearOrder W]

/-- The incidence map modulo two between the sets of all simplices of two consecutive dimensions
is the boundary map of simplicial chains. -/
theorem incidence_boundary
    (hA : ∀ s, s ∈ A ↔ ∃ t : K.Simplex (q + 1), t.vertices.map f = s)
    (hB : ∀ s, s ∈ B ↔ ∃ t : K.Simplex q, t.vertices.map f = s)
    (c : K.Simplex (q + 1) →₀ ZMod 2) :
    incidence A B (chainEquiv hA c) = chainEquiv hB (simplicialBoundaryMap K (ZMod 2) q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add]
  | single s r =>
    funext b
    obtain ⟨t, rfl⟩ := (simplexEquiv hB).surjective b
    rw [chainEquiv_apply, incidence_apply, chainEquiv_single, sum_pi_single',
      simplicialBoundaryMap, Finsupp.linearCombination_single, Finsupp.smul_apply,
      Finsupp.finsetSum_apply]
    have hsub : (simplexEquiv hB t).1 ⊆ (simplexEquiv hA s).1 ↔ t.vertices ⊆ s.vertices :=
      map_subset_map
    have hsign : ∀ m : Fin (q + 2), (((-1) ^ (m : ℕ) : ℤ) •
        Finsupp.single (s.deleteVertex m) (1 : ZMod 2)) t =
          if s.vertices.erase (s.vertex m) = t.vertices then 1 else 0 := fun m => by
      classical
      rcases neg_one_pow_eq_or ℤ (m : ℕ) with h | h <;>
        simp [h, Finsupp.single_apply, Simplex.ext_iff, Simplex.deleteVertex, CharTwo.neg_eq]
    rw [sum_congr rfl fun m _ => hsign m]
    simp only [mem_filter, mem_univ, true_and, hsub]
    split_ifs with h
    · obtain ⟨v, hv⟩ := card_eq_one.1 (by
        rw [card_sdiff_of_subset h, s.card_eq, t.card_eq, Nat.add_sub_cancel_left] :
          (s.vertices \ t.vertices).card = 1)
      obtain ⟨hvs, hvt⟩ := mem_sdiff.1 (hv ▸ mem_singleton_self v)
      obtain ⟨m, rfl⟩ : v ∈ Set.range s.vertex :=
        (range_orderEmbOfFin s.vertices s.card_eq).symm ▸ hvs
      have hm : ∀ n, s.vertices.erase (s.vertex n) = t.vertices ↔ n = m := by
        refine fun n => ⟨fun hn => ?_, ?_⟩
        · by_contra hnm
          exact hvt (hn ▸ mem_erase.2 ⟨fun h' => hnm (s.vertex.injective h').symm, hvs⟩)
        · rintro rfl
          rw [← sdiff_singleton_eq_erase, ← hv, Finset.sdiff_sdiff_eq_self h]
      simp [hm]
    · have hm : ∀ m, s.vertices.erase (s.vertex m) ≠ t.vertices := fun m hm =>
        h (hm ▸ erase_subset _ _)
      simp [hm]

/-- **The incidence map modulo two is the differential of the simplicial chain complex.** Here
`A` consists of the sets of vertices of all `(q + 1)`-simplices and `B` of those of all
`q`-simplices. -/
theorem incidence_chainEquiv
    (hA : ∀ s, s ∈ A ↔ ∃ t : K.Simplex (q + 1), t.vertices.map f = s)
    (hB : ∀ s, s ∈ B ↔ ∃ t : K.Simplex q, t.vertices.map f = s)
    (c : K.Simplex (q + 1) →₀ ZMod 2) :
    incidence A B (chainEquiv hA c) =
      chainEquiv hB (((simplicialChainComplex K (ZMod 2)).d (q + 1) q).hom c) := by
  rw [d_hom_succ]
  exact incidence_boundary hA hB c

end Published3.Links.ModTwoChains
