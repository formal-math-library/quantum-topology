import Canon.Quantum.ToricCodeSchema
import Canon.Quantum.TopologicalOrder
import Canon.Lemmas.Quantum.CSSCode
import Canon.Lemmas.Quantum.HamiltonianSchema
import Canon.Lemmas.Triangulation.CocycleDisk
import Canon.Lemmas.Triangulation.SurfaceStar
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The toric code schema is stable

The ground space of the toric code on a complex `K`, and that of the terms inside a region `N` of
edges, are codes of cosets: the bit strings without flux through the triangles whose star lies in
`N`, up to the coboundaries of the vertices whose star lies in `N`.

On a triangulated surface let the edges within `r` edges of a vertex `v` lie in an open disk, the
vertices farther away in the component of `v` being connected. A cocycle is a coboundary on these
edges, since the disk has no cohomology in degree one, and one carried by them is a coboundary,
since the disk has none with compact supports. Near the region, a potential is normalised to
vanish beyond `r`, as is the family of triangles that bounds a cycle in the region, by the
connectedness beyond `r`. The two axioms of topological quantum order follow.

## Main results

* `Quantum.HamiltonianSchema.toricCode.isCosetCode_groundSpace_regionHamiltonian`: the ground
  spaces as codes of cosets.
* `Quantum.HamiltonianSchema.toricCode.isTQO_of_chartedSpace`: the two axioms at every scale.
* `Quantum.HamiltonianSchema.toricCode.isStable`: the toric code schema is stable.
-/

namespace Quantum

namespace HamiltonianSchema

namespace toricCode

/-- A vector orthogonal to every vector that annihilates a subspace lies in the subspace. -/
theorem mem_of_forall_dotProduct_eq_zero {k ι : Type*} [Field k] [Fintype ι]
    (W : Submodule k (ι → k)) (y : ι → k)
    (h : ∀ z : ι → k, (∀ w ∈ W, z ⬝ᵥ w = 0) → z ⬝ᵥ y = 0) : y ∈ W := by
  classical
  by_contra hy
  obtain ⟨φ, hφ, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  have hrep : ∀ x, (fun i => φ (Pi.single i 1)) ⬝ᵥ x = φ x := fun x => by
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp [dotProduct, mul_comm]
  refine hφ ?_
  rw [← hrep]
  refine h _ fun w hw => ?_
  rw [hrep]
  have : φ w ∈ W.map φ := Submodule.mem_map_of_mem hw
  rwa [hφW, Submodule.mem_bot] at this

section Code

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- The bit pattern of the star operator of the vertex `v`: the edges at `v`. -/
def starPattern (v : Fin n) : sites {2} K → ZMod 2 :=
  fun e => if v ∈ (e : Finset (Fin n)) then 1 else 0

/-- The bit pattern of the plaquette operator of the triangle `f`: the edges of `f`. -/
def facePattern (f : sites {3} K) : sites {2} K → ZMod 2 :=
  fun e => if (e : Finset (Fin n)) ⊆ f then 1 else 0

/-- The coboundary of values at the vertices: on each edge, the sum of its two ends. -/
noncomputable def coboundary : (Fin n → ZMod 2) →ₗ[ZMod 2] (sites {2} K → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) (starPattern K)

/-- The bit strings without flux through the triangles whose closed star lies in `N`. -/
def cocycles (N : Finset (sites {2} K)) : AddSubgroup (sites {2} K → ZMod 2) where
  carrier := {x | ∀ f : sites {3} K, starSites {2} K f ⊆ N → facePattern K f ⬝ᵥ x = 0}
  zero_mem' _ _ := dotProduct_zero _
  add_mem' hx hy f hf := by rw [dotProduct_add, hx f hf, hy f hf, add_zero]
  neg_mem' hx f hf := by rw [dotProduct_neg, hx f hf, neg_zero]

/-- The coboundaries of values at the vertices whose closed star lies in `N`. -/
noncomputable def coboundaries (N : Finset (sites {2} K)) : AddSubgroup (sites {2} K → ZMod 2) where
  carrier := {x | ∃ g, (∀ w, ¬ starSites {2} K {w} ⊆ N → g w = 0) ∧ coboundary K g = x}
  zero_mem' := ⟨0, fun _ _ => rfl, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    exact ⟨g + g', fun w hw => by simp [hg w hw, hg' w hw], map_add _ g g'⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨-g, fun w hw => by simp [hg w hw], map_neg _ g⟩

/-- The coboundary of arbitrary values is a coboundary for the region of all edges. -/
theorem coboundary_mem_coboundaries_univ (g : Fin n → ZMod 2) :
    coboundary K g ∈ coboundaries K Finset.univ :=
  ⟨g, fun _ h => absurd (Finset.subset_univ _) h, rfl⟩

/-- The coboundary has no flux through any triangle. -/
theorem facePattern_dotProduct_coboundary (f : sites {3} K) (g : Fin n → ZMod 2) :
    facePattern K f ⬝ᵥ coboundary K g = 0 := by
  rw [coboundary, Fintype.linearCombination_apply, dotProduct_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [dotProduct_smul]
  exact smul_eq_zero_of_right _ (boundary_dotProduct_star K f w)

/-- The value of the coboundary on the edge `{i, j}`. -/
theorem coboundary_apply_pair (g : Fin n → ZMod 2) {i j : Fin n} (hij : i ≠ j)
    (he : ({i, j} : Finset (Fin n)) ∈ sites {2} K) : coboundary K g ⟨_, he⟩ = g i + g j := by
  simp only [coboundary, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    starPattern, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hij]

/-- An edge is a pair of two distinct vertices. -/
theorem exists_eq_pair (e : sites {2} K) :
    ∃ (i j : Fin n) (h : ({i, j} : Finset (Fin n)) ∈ sites {2} K), i ≠ j ∧ e = ⟨_, h⟩ := by
  obtain ⟨e, he⟩ := e
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (mem_sites.mp he).2
  exact ⟨i, j, he, hij, rfl⟩

/-- The sum of the terms of the schema inside a region is the string Hamiltonian of the vertices
and the triangles whose closed star lies in the region. -/
theorem regionHamiltonian_schema (hK : IsSurfaceComplex K) (Je Jm : ℝ) (N : Finset (sites {2} K)) :
    (schema 0 (-Je) 0 (-Jm)).regionHamiltonian K N =
      -(Je • ∑ v : {v : Fin n // starSites {2} K {v} ⊆ N}, pauliXString (starPattern K v)) -
        Jm • ∑ f : {f : sites {3} K // starSites {2} K f ⊆ N},
          pauliZString (facePattern K f) := by
  classical
  have hv : ∀ v : Fin n, localOpOn (L := fun _ : sites {2} K => ZMod 2) (starSites {2} K {v})
      (localTerm K 0 (-Je) 0 (-Jm) {v}) = (-Je) • pauliXString (starPattern K v) := by
    intro v
    rw [localTerm, if_pos (K.singleton_mem v), if_pos (Finset.card_singleton v),
      SiteString.localOpOn_symm_smul_one_add_smul,
      SiteString.localOpOn_symm_pauliXString (starSites {2} K {v})
        (fun e => if {v} ⊆ (e : Finset (Fin n)) then 1 else 0)]
    · simp only [Finset.singleton_subset_iff]
      change _ = -Je • pauliXString fun e : sites {2} K => if v ∈ (e : Finset (Fin n)) then 1 else 0
      module
    · intro e he
      refine if_neg fun hve => he (mem_starSites.mpr ?_)
      rw [Finset.union_eq_left.mpr hve]
      exact (mem_sites.mp e.2).1
  have hf : ∀ f : sites {3} K, localOpOn (L := fun _ : sites {2} K => ZMod 2)
      (starSites {2} K f) (localTerm K 0 (-Je) 0 (-Jm) f) =
        (-Jm) • pauliZString (facePattern K f) := by
    intro f
    have hf := mem_sites.mp f.2
    have hf3 : (f : Finset (Fin n)).card = 3 := hf.2
    rw [localTerm, if_pos hf.1, if_neg (by rw [hf3]; decide), if_pos hf3,
      SiteString.localOpOn_symm_smul_one_add_smul,
      SiteString.localOpOn_symm_pauliZString (starSites {2} K f)
        (fun e => if (e : Finset (Fin n)) ⊆ f then 1 else 0)]
    · change _ = -Jm • pauliZString fun e : sites {2} K => if (e : Finset (Fin n)) ⊆ f then 1 else 0
      module
    · intro e he
      refine if_neg fun hef => he (mem_starSites.mpr ?_)
      rw [Finset.union_eq_right.mpr hef]
      exact hf.1
  rw [regionHamiltonian, Finset.sum_filter]
  have ht : ∀ s, (schema 0 (-Je) 0 (-Jm)).localTerm K s = localTerm K 0 (-Je) 0 (-Jm) s :=
    fun s => HamiltonianSchema.ofRule_localTerm hK s
  simp only [ht]
  change ∑ s : Finset (Fin n), (if starSites {2} K s ⊆ N then
    localOpOn (L := fun _ : sites {2} K => ZMod 2) (starSites {2} K s)
      (localTerm K 0 (-Je) 0 (-Jm) s) else 0) = _
  rw [sum_eq_sum_singleton_add_sum_sites_three K _ fun s hs => by
    rw [localTerm_of_card K 0 (-Je) 0 (-Jm) hs, localOpOn_zero, ite_self]]
  simp only [hv, hf]
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.smul_sum, ← Finset.smul_sum,
    Finset.sum_subtype _ (p := fun v => starSites {2} K {v} ⊆ N) (fun v => by simp)
      fun v => pauliXString (starPattern K v),
    Finset.sum_subtype _ (p := fun f : sites {3} K => starSites {2} K f ⊆ N) (fun f => by simp)
      fun f => pauliZString (facePattern K f)]
  module

/-- The ground space of the terms inside a region is the code of cosets of the cocycles and the
coboundaries of that region. -/
theorem isCosetCode_groundSpace_regionHamiltonian (hK : IsSurfaceComplex K) {Je Jm : ℝ}
    (hJe : 0 < Je) (hJm : 0 < Jm)
    (N : Finset (sites {2} K)) :
    IsCosetCode (groundSpace ((schema 0 (-Je) 0 (-Jm)).regionHamiltonian K N) :
        Submodule ℂ (EuclideanSpace ℂ (sites {2} K → ZMod 2)))
      (cocycles K N) (coboundaries K N) := by
  classical
  intro ψ
  have horth : ∀ (v : {v : Fin n // starSites {2} K {v} ⊆ N})
      (f : {f : sites {3} K // starSites {2} K f ⊆ N}),
      facePattern K f ⬝ᵥ starPattern K v = 0 := fun v f => boundary_dotProduct_star K f v
  rw [regionHamiltonian_schema K hK, ← SetLike.mem_coe,
    coe_groundSpace_stringHamiltonian Je Jm hJe hJm _ _ horth]
  simp only [Set.mem_ofPred_eq, pauliXString_apply_eq_self_iff, pauliZString_apply_eq_self_iff,
    SetLike.mem_coe]
  refine ⟨fun ⟨hX, hZ⟩ => ⟨fun x hx => ?_, ?_⟩, fun ⟨hC, hB⟩ => ⟨fun v x => ?_, fun f x hx => ?_⟩⟩
  · obtain ⟨f, hf, hne⟩ : ∃ f : sites {3} K,
        starSites {2} K f ⊆ N ∧ facePattern K f ⬝ᵥ x ≠ 0 := by
      by_contra! h
      exact hx h
    exact hZ ⟨f, hf⟩ x hne
  · rintro _ ⟨g, hg, rfl⟩
    rw [coboundary, Fintype.linearCombination_apply]
    generalize (Finset.univ : Finset (Fin n)) = s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      intro x
      rw [Finset.sum_insert ha, ← add_assoc, ih]
      by_cases h : starSites {2} K {a} ⊆ N
      · rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (g a) with h0 | h1
        · simp [h0]
        · rw [h1, one_smul]
          exact hX ⟨a, h⟩ x
      · simp [hg a h]
  · refine hB _ ⟨Pi.single v.1 1, fun w hw => ?_, ?_⟩ x
    · rw [Pi.single_eq_of_ne]
      rintro rfl
      exact hw v.2
    · simp [coboundary, Fintype.linearCombination_apply_single]
  · exact hC x fun hxC => hx (hxC f.1 f.2)

/-- The bit of the edge `{i, j}`, and `0` when this is no edge. -/
noncomputable def pairValue (x : sites {2} K → ZMod 2) (i j : Fin n) : ZMod 2 :=
  if h : ({i, j} : Finset (Fin n)) ∈ sites {2} K then x ⟨_, h⟩ else 0

/-- A bit string without flux is additive on the vertices of each simplex. -/
theorem pairValue_add {x : sites {2} K → ZMod 2} (hx : x ∈ cocycles K Finset.univ) :
    ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s,
      pairValue K x i j + pairValue K x j k = pairValue K x i k := by
  classical
  intro s hs i hi j hj k hk
  have hself : ∀ a, pairValue K x a a = 0 := fun a =>
    dif_neg fun h => by simpa using (mem_sites.mp h).2
  by_cases hij : i = j
  · subst hij
    simp [hself]
  by_cases hjk : j = k
  · subst hjk
    simp [hself]
  by_cases hik : i = k
  · subst hik
    have hsym : pairValue K x j i = pairValue K x i j := by
      simp only [pairValue, Finset.pair_comm j i]
    rw [hsym, hself, CharTwo.add_self_eq_zero]
  have hmem : ∀ {a b}, a ∈ s → b ∈ s → a ≠ b → ({a, b} : Finset (Fin n)) ∈ sites {2} K :=
    fun {a b} ha hb hab => mem_sites.mpr ⟨subset_mem_faces hs
      (by simp [Finset.insert_subset_iff, ha, hb]) (by simp), Finset.card_pair hab⟩
  have hf : ({i, j, k} : Finset (Fin n)) ∈ sites {3} K := mem_sites.mpr
    ⟨subset_mem_faces hs (by simp [Finset.insert_subset_iff, hi, hj, hk]) (by simp),
      Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩⟩
  have hsum := hx ⟨_, hf⟩ (Finset.subset_univ _)
  have hE : (Finset.univ.filter fun e : sites {2} K => (e : Finset (Fin n)) ⊆ {i, j, k}) =
      {⟨_, hmem hi hj hij⟩, ⟨_, hmem hj hk hjk⟩, ⟨_, hmem hi hk hik⟩} := by
    ext e
    obtain ⟨a, b, hab', hab, rfl⟩ := exists_eq_pair K e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨ha, hb⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hab
        | simp [Finset.pair_comm]
    · intro h
      constructor
      · rcases h with h | h | h <;> have := (Finset.ext_iff.mp h a).mp (by simp) <;>
          simp at this <;> tauto
      · rcases h with h | h | h <;> have := (Finset.ext_iff.mp h b).mp (by simp) <;>
          simp at this <;> tauto
  simp only [dotProduct, facePattern, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hE] at hsum
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hsum
  · simp only [pairValue, dif_pos (hmem hi hj hij), dif_pos (hmem hj hk hjk),
      dif_pos (hmem hi hk hik)]
    rw [← add_assoc] at hsum
    exact (CharTwo.add_eq_zero (R := ZMod 2)).mp hsum
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
  · intro h
    exact (by simpa [Ne.symm hij, hjk] using (Finset.ext_iff.mp h j).mp (by simp) : False)
  · exact ⟨fun h => by simpa [hij, hik] using (Finset.ext_iff.mp h i).mp (by simp),
      fun h => by simpa [Ne.symm hij, hjk] using (Finset.ext_iff.mp h j).mp (by simp)⟩

end Code

section Surface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  {T : TriangulationB Y}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] in
/-- The edge `{v, w}` enters, from the families of triangles, through its two triangles only. -/
theorem sum_mul_facePattern (G : Finset (Fin T.numVertices) → ZMod 2)
    {v w a b : Fin T.numVertices} (hvw : v ≠ w)
    (he : ({v, w} : Finset (Fin T.numVertices)) ∈ sites {2} T.complex) (hab : a ≠ b)
    (h : ∀ u, (u ≠ v ∧ u ≠ w ∧ ({u, v, w} : Finset (Fin T.numVertices)) ∈ T.faces) ↔
      (u = a ∨ u = b)) :
    ∑ f : sites {3} T.complex, G f * facePattern T.complex f ⟨_, he⟩ =
      G {a, v, w} + G {b, v, w} := by
  classical
  obtain ⟨hav, haw, ha⟩ := (h a).mpr (Or.inl rfl)
  obtain ⟨hbv, hbw, hb⟩ := (h b).mpr (Or.inr rfl)
  have hset : (sites {3} T.complex).filter
      (fun f => ({v, w} : Finset (Fin T.numVertices)) ⊆ f) = {{a, v, w}, {b, v, w}} := by
    ext f
    simp only [Finset.mem_filter, mem_sites, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hf, hf3⟩, hsub⟩
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show (f \ {v, w}).card = 1 by
        rw [Finset.card_sdiff_of_subset hsub, hf3, Finset.card_pair hvw])
      have hfu : f = {u, v, w} := by
        rw [← Finset.sdiff_union_of_subset hsub, hu, Finset.singleton_union]
      have hu' : u ≠ v ∧ u ≠ w := by
        have hmem := (Finset.mem_sdiff.mp (hu.symm ▸ Finset.mem_singleton_self u)).2
        exact ⟨fun h => hmem (by simp [h]), fun h => hmem (by simp [h])⟩
      rcases (h u).mp ⟨hu'.1, hu'.2, hfu ▸ hf⟩ with rfl | rfl
      · exact Or.inl hfu
      · exact Or.inr hfu
    · rintro (rfl | rfl)
      · exact ⟨⟨ha, Finset.card_eq_three.mpr ⟨a, v, w, hav, haw, hvw, rfl⟩⟩,
          Finset.subset_insert _ _⟩
      · exact ⟨⟨hb, Finset.card_eq_three.mpr ⟨b, v, w, hbv, hbw, hvw, rfl⟩⟩,
          Finset.subset_insert _ _⟩
  simp only [facePattern, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_coe_sort (sites {3} T.complex)
      (fun f => if ({v, w} : Finset (Fin T.numVertices)) ⊆ f then G f else 0),
    ← Finset.sum_filter, hset, Finset.sum_pair]
  intro heq
  have hmem : a ∈ ({b, v, w} : Finset (Fin T.numVertices)) := heq ▸ Finset.mem_insert_self a _
  simp [hab, hav, haw] at hmem

variable {v : Fin T.numVertices} {r : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] in
/-- A vertex within `r` edges of `v` lies in the component of `v`. -/
theorem reachable_of_edist_le {x : Fin T.numVertices} (hx : (skeleton T.complex).edist v x ≤ r) :
    (skeleton T.complex).Reachable v x :=
  SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hx)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] in
/-- A cocycle of the whole surface is a coboundary on the edges of a disk. -/
theorem exists_coboundary_eq_of_disk (hdisk : LiesInOpenDisk (vertexBall T v r))
    {x : sites {2} T.complex → ZMod 2} (hx : x ∈ cocycles T.complex Finset.univ) :
    ∃ g, ∀ e ∈ siteDisk {2} T.complex v r, coboundary T.complex g e = x e := by
  classical
  obtain ⟨D, hDo, hsub, ⟨φ⟩⟩ := hdisk
  obtain ⟨g, hg⟩ := T.complex.exists_add_eq_of_disk (T.toHomeomorph ⁻¹' D)
    (pairValue T.complex x) (hDo.preimage T.toHomeomorph.continuous)
    ((T.toHomeomorph.subtype (p := (· ∈ T.toHomeomorph ⁻¹' D)) (q := (· ∈ D))
      fun _ => Iff.rfl).trans φ)
    (pairValue_add T.complex hx)
  refine ⟨g, fun e he => ?_⟩
  obtain ⟨i, j, hij', hij, rfl⟩ := exists_eq_pair T.complex e
  rw [coboundary_apply_pair T.complex g hij hij']
  have h := hg i j hij (mem_sites.mp hij').1 fun y hy =>
    hsub (Set.mem_iUnion₂.mpr ⟨_, ⟨(mem_sites.mp hij').1, fun z hz => mem_siteDisk.mp he z hz⟩,
      y, hy, rfl⟩)
  rw [pairValue, dif_pos hij'] at h
  rw [← h, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] in
/-- A cocycle of the whole surface carried by the edges of a disk is a coboundary. -/
theorem exists_coboundary_eq_of_supported (hdisk : LiesInOpenDisk (vertexBall T v r))
    {x : sites {2} T.complex → ZMod 2} (hx : x ∈ cocycles T.complex Finset.univ)
    (hA : ∀ e, e ∉ siteDisk {2} T.complex v r → x e = 0) :
    ∃ g, coboundary T.complex g = x := by
  classical
  obtain ⟨D, hDo, hsub, ⟨φ⟩⟩ := hdisk
  set S : Set (Finset (Fin T.numVertices)) :=
    {s ∈ T.complex.faces | ∀ z ∈ s, (skeleton T.complex).edist v z ≤ r}
  have hC : IsCompact (Subtype.val ⁻¹' (⋃ s ∈ S, AbstractSimplicialComplex.closedFace s) :
      Set T.complex.stdRealization) :=
    (Topology.IsEmbedding.subtypeVal.isCompact_preimage_iff (by
      rw [Subtype.range_coe]
      exact Set.iUnion₂_subset fun s hs =>
        T.complex.closedFace_subset_realization hs.1)).mpr
      ((Set.toFinite S).isCompact_biUnion fun s _ =>
        AbstractSimplicialComplex.isCompact_closedFace s)
  have hfar : ∀ i k, ¬(skeleton T.complex).edist v k ≤ r → pairValue T.complex x i k = 0 :=
      fun i k hk => by
    unfold pairValue
    split_ifs with h
    · exact hA _ fun hmem => hk (mem_siteDisk.mp hmem k (by simp))
    · rfl
  obtain ⟨g, hg⟩ := T.complex.exists_add_eq_of_disk_of_compact (T.toHomeomorph ⁻¹' D)
    (pairValue T.complex x) (hDo.preimage T.toHomeomorph.continuous)
    ((T.toHomeomorph.subtype (p := (· ∈ T.toHomeomorph ⁻¹' D)) (q := (· ∈ D))
      fun _ => Iff.rfl).trans φ)
    (pairValue_add T.complex hx) _ hC
    (fun y hy => hsub (by
      obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp hy
      exact Set.mem_iUnion₂.mpr ⟨s, hs, y, hys, rfl⟩))
    (fun i j y ⟨hi, hj⟩ hyC => by
      obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp y.2
      set t := s.filter fun k => (y : Fin T.numVertices → ℝ) k ≠ 0
      have hit : i ∈ t := Finset.mem_filter.mpr
        ⟨AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys (ne_of_gt hi), ne_of_gt hi⟩
      have hjt : j ∈ t := Finset.mem_filter.mpr
        ⟨AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys (ne_of_gt hj), ne_of_gt hj⟩
      have ht : t ∈ T.complex.faces := subset_mem_faces hs (Finset.filter_subset _ _) ⟨i, hit⟩
      have hyt : (y : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace t :=
        ⟨hys.1, fun k hk => by
          by_contra hne
          exact hk (Finset.mem_filter.mpr
            ⟨AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys hne, hne⟩)⟩
      obtain ⟨k, hk, hkfar⟩ : ∃ k ∈ t, ¬(skeleton T.complex).edist v k ≤ r := by
        by_contra! h
        exact hyC (Set.mem_iUnion₂.mpr ⟨t, ⟨ht, h⟩, hyt⟩)
      have h := pairValue_add T.complex hx t ht i hit j hjt k hk
      rwa [hfar j k hkfar, hfar i k hkfar, add_zero] at h)
  refine ⟨g, funext fun e => ?_⟩
  obtain ⟨i, j, hij', hij, rfl⟩ := exists_eq_pair T.complex e
  have h := hg i j hij (mem_sites.mp hij').1
  rw [pairValue, dif_pos hij'] at h
  rw [coboundary_apply_pair T.complex g hij hij', ← h, ← add_assoc, CharTwo.add_self_eq_zero,
    zero_add]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] in
/-- The closed star of a triangle with an edge in the region lies next to the region. -/
theorem starSites_subset_starNeighbourhood {f : Finset (Fin T.numVertices)}
    {e : sites {2} T.complex} (he : e ∈ siteDisk {2} T.complex v r)
    (hef : (e : Finset (Fin T.numVertices)) ⊆ f) :
    starSites {2} T.complex f ⊆ starNeighbourhood (siteDisk {2} T.complex v r) := by
  intro t ht
  refine Finset.mem_biUnion.mpr ⟨e, he, mem_starSites.mpr ?_⟩
  exact subset_mem_faces (mem_starSites.mp ht) (Finset.union_subset_union_right hef)
    ((faces_nonempty (mem_sites.mp t.2).1).mono Finset.subset_union_left)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] in
/-- A bit string carried by the region and without flux near it is the coboundary of values at
vertices whose closed star lies next to the region. -/
theorem mem_coboundaries_of_supported (hdisk : LiesInOpenDisk (vertexBall T v r))
    (hconn : IsConnectedBeyond T.complex v r) {x : sites {2} T.complex → ZMod 2}
    (hx : x ∈ cocycles T.complex (starNeighbourhood (siteDisk {2} T.complex v r)))
    (hA : ∀ e, e ∉ siteDisk {2} T.complex v r → x e = 0) :
    x ∈ coboundaries T.complex (starNeighbourhood (siteDisk {2} T.complex v r)) := by
  classical
  have hx' : x ∈ cocycles T.complex Finset.univ := fun f _ => by
    by_cases h : ∃ e ∈ siteDisk {2} T.complex v r,
        ((e : sites {2} T.complex) : Finset (Fin T.numVertices)) ⊆ f
    · obtain ⟨e, he, hef⟩ := h
      exact hx f (starSites_subset_starNeighbourhood he hef)
    · push Not at h
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he : e ∈ siteDisk {2} T.complex v r
      · simp [facePattern, h e he]
      · simp [hA e he]
  obtain ⟨g, hg⟩ := exists_coboundary_eq_of_supported hdisk hx' hA
  set far : Set (Fin T.numVertices) :=
    {z | (skeleton T.complex).Reachable v z ∧ (r : ℕ∞) < (skeleton T.complex).edist v z}
  have hstep : ∀ i j, (skeleton T.complex).Adj i j → ¬(skeleton T.complex).edist v i ≤ r →
      g i = g j := by
    intro i j hadj hi
    have hij : ({i, j} : Finset (Fin T.numVertices)) ∈ sites {2} T.complex :=
      mem_sites.mpr ⟨hadj.2, Finset.card_pair hadj.1⟩
    have h := hA ⟨_, hij⟩ fun hmem => hi (mem_siteDisk.mp hmem i (by simp))
    rw [← hg, coboundary_apply_pair T.complex g hadj.1 hij] at h
    exact (CharTwo.add_eq_zero (R := ZMod 2)).mp h
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, ∀ z ∈ far, g z = c₀ := by
    rcases far.eq_empty_or_nonempty with h | ⟨z₀, hz₀⟩
    · exact ⟨0, fun z hz => absurd hz (h ▸ Set.notMem_empty z)⟩
    refine ⟨g z₀, fun z hz => ?_⟩
    obtain ⟨p⟩ := hconn ⟨z, hz⟩ ⟨z₀, hz₀⟩
    suffices h : ∀ (a b : far), ((skeleton T.complex).induce far).Walk a b → g a = g b from
      h _ _ p
    intro a b q
    induction q with
    | nil => rfl
    | @cons a b c hadj _ ih => exact (hstep a b hadj (not_le.mpr a.2.2)).trans ih
  let g' : Fin T.numVertices → ZMod 2 := fun z =>
    if (skeleton T.complex).Reachable v z then g z + c₀ else 0
  have hg'0 : ∀ z, ¬(skeleton T.complex).edist v z ≤ r → g' z = 0 := fun z hz => by
    simp only [g']
    split_ifs with hr
    · rw [hc₀ z ⟨hr, not_le.mp hz⟩, CharTwo.add_self_eq_zero]
    · rfl
  refine ⟨g', fun z hz => ?_, funext fun e => ?_⟩
  · by_contra hne
    have hzNear : (skeleton T.complex).edist v z ≤ r := by_contra fun h => hne (hg'0 z h)
    refine hz fun t ht => Finset.mem_biUnion.mpr ⟨t, mem_siteDisk.mpr fun u hu => ?_,
      mem_starSites.mpr (by rw [Finset.union_self]; exact (mem_sites.mp t.2).1)⟩
    by_cases huz : u = z
    · rwa [huz]
    by_contra hu'
    have hadj : (skeleton T.complex).Adj u z := ⟨huz, subset_mem_faces (mem_starSites.mp ht)
      (by simp [Finset.insert_subset_iff, hu]) (by simp)⟩
    have hr := reachable_of_edist_le hzNear
    have hu0 := hg'0 u hu'
    simp only [g', if_pos hr, if_pos (hr.trans hadj.symm.reachable)] at hne hu0
    rw [hstep u z hadj hu'] at hu0
    exact hne hu0
  · obtain ⟨i, j, hij', hij, rfl⟩ := exists_eq_pair T.complex e
    have hadj : (skeleton T.complex).Adj i j := ⟨hij, (mem_sites.mp hij').1⟩
    rw [coboundary_apply_pair T.complex g' hij hij']
    by_cases hi : (skeleton T.complex).Reachable v i
    · have h : x ⟨_, hij'⟩ = g i + g j := by rw [← hg, coboundary_apply_pair T.complex g hij hij']
      simp only [g', if_pos hi, if_pos (hi.trans hadj.reachable)]
      rw [h, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
    · have hj : ¬ (skeleton T.complex).Reachable v j := fun hj =>
        hi (hj.trans hadj.symm.reachable)
      simp only [g', if_neg hi, if_neg hj, add_zero]
      exact (hA _ fun hmem => hi (reachable_of_edist_le (mem_siteDisk.mp hmem i (by simp)))).symm

/-- A bit string without flux near the region agrees on the region with a coboundary. -/
theorem exists_coboundary_eq_of_region (hdisk : LiesInOpenDisk (vertexBall T v r))
    (hconn : IsConnectedBeyond T.complex v r) {y : sites {2} T.complex → ZMod 2}
    (hy : y ∈ cocycles T.complex (starNeighbourhood (siteDisk {2} T.complex v r))) :
    ∃ g, ∀ e ∈ siteDisk {2} T.complex v r, coboundary T.complex g e = y e := by
  classical
  let mask : (sites {2} T.complex → ZMod 2) →ₗ[ZMod 2] (sites {2} T.complex → ZMod 2) :=
    { toFun := fun x e => if e ∈ siteDisk {2} T.complex v r then x e else 0
      map_add' := fun x x' => funext fun e => by
        by_cases e ∈ siteDisk {2} T.complex v r <;> simp [*]
      map_smul' := fun c x => funext fun e => by
        by_cases e ∈ siteDisk {2} T.complex v r <;> simp [*] }
  suffices h : mask y ∈ LinearMap.range (mask ∘ₗ coboundary T.complex) by
    obtain ⟨g, hg⟩ := h
    refine ⟨g, fun e he => ?_⟩
    simpa [mask, he] using congrFun hg e
  refine mem_of_forall_dotProduct_eq_zero _ _ fun z₁ hz₁ => ?_
  set z := mask z₁
  have hmask : ∀ x, z₁ ⬝ᵥ mask x = z ⬝ᵥ x := fun x =>
    Finset.sum_congr rfl fun e _ => by by_cases e ∈ siteDisk {2} T.complex v r <;> simp [mask, z, *]
  have hzA : ∀ e, e ∉ siteDisk {2} T.complex v r → z e = 0 := fun e he => if_neg he
  have hzδ : ∀ g, z ⬝ᵥ coboundary T.complex g = 0 := fun g => by
    rw [← hmask]
    exact hz₁ _ ⟨g, rfl⟩
  rw [hmask]
  -- the cycle `z` bounds
  obtain ⟨F₁, hF₁⟩ : z ∈ LinearMap.range
      (Fintype.linearCombination (ZMod 2) (facePattern T.complex)) := by
    refine mem_of_forall_dotProduct_eq_zero _ _ fun x hx => ?_
    have hxC : x ∈ cocycles T.complex Finset.univ := fun f _ => by
      rw [dotProduct_comm]
      exact hx _ ⟨Pi.single f 1, by simp [Fintype.linearCombination_apply_single]⟩
    obtain ⟨g, hg⟩ := exists_coboundary_eq_of_disk hdisk hxC
    rw [dotProduct_comm, ← hzδ g]
    exact Finset.sum_congr rfl fun e _ => by
      by_cases he : e ∈ siteDisk {2} T.complex v r
      · rw [hg e he]
      · simp [hzA e he]
  let F : Finset (Fin T.numVertices) → ZMod 2 := fun f =>
    if h : f ∈ sites {3} T.complex then F₁ ⟨f, h⟩ else 0
  have hF : ∀ e : sites {2} T.complex,
      ∑ f : sites {3} T.complex, F f * facePattern T.complex f e = z e := fun e => by
    rw [← hF₁, Fintype.linearCombination_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun f _ => by simp [F]
  set far : Set (Fin T.numVertices) :=
    {w | (skeleton T.complex).Reachable v w ∧ (r : ℕ∞) < (skeleton T.complex).edist v w}
  have hedge : ∀ {w : Fin T.numVertices}, w ∈ far → ∀ {s t}, s ∈ T.faces → s.card = 3 → w ∈ s →
      t ∈ T.faces → t.card = 3 → w ∈ t → F s = F t := by
    intro w hw s t hs hs3 hws ht ht3 hwt
    refine T.eq_of_forall_edge_eq w F (fun u huw a b ha hau haw hb hbu hbw => ?_) hs hs3 hws ht ht3
      hwt
    have huwf : ({u, w} : Finset (Fin T.numVertices)) ∈ T.faces :=
      T.down_closed _ ha _ (Finset.subset_insert _ _) (by simp)
    obtain ⟨p, q, hpq, hiff⟩ := T.exists_two_cofaces huw huwf
    have he : ({u, w} : Finset (Fin T.numVertices)) ∈ sites {2} T.complex :=
      mem_sites.mpr ⟨huwf, Finset.card_pair huw⟩
    have h0 := hF ⟨_, he⟩
    rw [hzA _ fun hmem => absurd (mem_siteDisk.mp hmem w (by simp)) (not_le.mpr hw.2),
      sum_mul_facePattern F huw he hpq hiff, CharTwo.add_eq_zero] at h0
    rcases (hiff a).mp ⟨hau, haw, ha⟩ with rfl | rfl <;>
      rcases (hiff b).mp ⟨hbu, hbw, hb⟩ with rfl | rfl
    · rfl
    · exact h0
    · exact h0.symm
    · rfl
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, ∀ w ∈ far, ∀ f ∈ T.faces, f.card = 3 → w ∈ f → F f = c₀ := by
    by_cases h : ∃ w ∈ far, ∃ f ∈ T.faces, f.card = 3 ∧ w ∈ f
    swap
    · exact ⟨0, fun w hw f hf hf3 hwf => absurd ⟨w, hw, f, hf, hf3, hwf⟩ h⟩
    obtain ⟨w₀, hw₀, f₀, hf₀, hf₀3, hwf₀⟩ := h
    refine ⟨F f₀, fun w hw => ?_⟩
    obtain ⟨p⟩ := hconn ⟨w, hw⟩ ⟨w₀, hw₀⟩
    suffices h : ∀ (a b : far), ((skeleton T.complex).induce far).Walk a b →
        ∀ f ∈ T.faces, f.card = 3 → a.1 ∈ f → ∀ f' ∈ T.faces, f'.card = 3 → b.1 ∈ f' → F f = F f' by
      intro f hf hf3 hwf
      exact h _ _ p f hf hf3 hwf f₀ hf₀ hf₀3 hwf₀
    intro a b q
    induction q with
    | @nil a => intro f hf hf3 ha f' hf' hf'3 hb; exact hedge a.2 hf hf3 ha hf' hf'3 hb
    | @cons a b c hadj _ ih =>
      intro f hf hf3 ha f' hf' hf'3 hc
      have hadj' : (skeleton T.complex).Adj a.1 b.1 := hadj
      obtain ⟨p, _, -, hiff⟩ := T.exists_two_cofaces (v := a.1) (w := b.1) hadj'.1 hadj'.2
      obtain ⟨hpa, hpb, hpf⟩ := (hiff p).mpr (Or.inl rfl)
      have h3 := Finset.card_eq_three.mpr ⟨p, a.1, b.1, hpa, hpb, hadj'.1, rfl⟩
      exact (hedge a.2 hf hf3 ha hpf h3 (by simp)).trans (ih _ hpf h3 (by simp) f' hf' hf'3 hc)
  let F' : Finset (Fin T.numVertices) → ZMod 2 := fun f =>
    if ∀ u ∈ f, (skeleton T.complex).Reachable v u then F f + c₀ else 0
  have hF' : ∀ e : sites {2} T.complex,
      ∑ f : sites {3} T.complex, F' f * facePattern T.complex f e = z e := by
    intro e
    obtain ⟨i, j, hij', hij, rfl⟩ := exists_eq_pair T.complex e
    obtain ⟨a, b, hab, hiff⟩ := T.exists_two_cofaces hij (mem_sites.mp hij').1
    rw [sum_mul_facePattern F' hij hij' hab hiff]
    have hcomp : ∀ u, (u = a ∨ u = b) → ((∀ z ∈ ({u, i, j} : Finset (Fin T.numVertices)),
        (skeleton T.complex).Reachable v z) ↔ (skeleton T.complex).Reachable v i) := by
      intro u hu
      obtain ⟨-, -, hf⟩ := (hiff u).mpr hu
      refine ⟨fun h => h i (by simp), fun h z hz => ?_⟩
      by_cases hzi : z = i
      · rwa [hzi]
      exact h.trans (SimpleGraph.Adj.reachable ⟨Ne.symm hzi,
        T.down_closed _ hf _ (by simp [Finset.insert_subset_iff] at hz ⊢; exact hz) (by simp)⟩)
    by_cases hi : (skeleton T.complex).Reachable v i
    · simp only [F', if_pos ((hcomp a (Or.inl rfl)).mpr hi), if_pos ((hcomp b (Or.inr rfl)).mpr hi)]
      rw [← hF ⟨_, hij'⟩, sum_mul_facePattern F hij hij' hab hiff, add_add_add_comm,
        CharTwo.add_self_eq_zero, add_zero]
    · simp only [F', if_neg (mt (hcomp a (Or.inl rfl)).mp hi),
        if_neg (mt (hcomp b (Or.inr rfl)).mp hi), add_zero]
      exact (hzA _ fun hmem => hi (reachable_of_edist_le (mem_siteDisk.mp hmem i (by simp)))).symm
  calc z ⬝ᵥ y = ∑ f : sites {3} T.complex, F' f * (facePattern T.complex f ⬝ᵥ y) := by
        simp only [dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => by
          rw [← hF' e, Finset.sum_mul]
          exact Finset.sum_congr rfl fun f _ => mul_assoc _ _ _
    _ = 0 := Finset.sum_eq_zero fun f _ => by
      by_cases hall : ∀ u ∈ (f : Finset (Fin T.numVertices)), (skeleton T.complex).edist v u ≤ r
      · obtain ⟨e, hef, he2⟩ := Finset.exists_subset_card_eq
          (show 2 ≤ (f : Finset (Fin T.numVertices)).card by
            rw [(mem_sites.mp f.2).2]; norm_num)
        have he : e ∈ sites {2} T.complex := mem_sites.mpr
          ⟨subset_mem_faces (mem_sites.mp f.2).1 hef (Finset.card_pos.mp (by omega)), he2⟩
        rw [hy f (starSites_subset_starNeighbourhood
          (e := ⟨e, he⟩) (mem_siteDisk.mpr fun u hu => hall u (hef hu)) hef), mul_zero]
      · push Not at hall
        obtain ⟨w, hw, hwfar⟩ := hall
        refine mul_eq_zero_of_left ?_ _
        simp only [F']
        split_ifs with hr
        · rw [hc₀ w ⟨hr w hw, hwfar⟩ f (mem_sites.mp f.2).1 (mem_sites.mp f.2).2 hw,
            CharTwo.add_self_eq_zero]
        · rfl

/-- The toric code satisfies the two axioms of topological quantum order on every triangulated
surface at every scale. -/
theorem isTQO_of_chartedSpace {Je Jm : ℝ} (hJe : 0 < Je) (hJm : 0 < Jm) (T : TriangulationB Y)
    (Lstar : ℝ) : (schema 0 (-Je) 0 (-Jm)).IsTQO T Lstar := by
  classical
  intro v r _ hdisk hconn
  have hH : (schema 0 (-Je) 0 (-Jm)).regionHamiltonian T.complex Finset.univ =
      (schema 0 (-Je) 0 (-Jm)).hamiltonian T.complex := by
    rw [regionHamiltonian, Finset.filter_true_of_mem fun s _ => Finset.subset_univ _]
    rfl
  have hG := isCosetCode_groundSpace_regionHamiltonian T.complex (isSurfaceComplex_complex T)
    hJe hJm Finset.univ
  rw [hH] at hG
  set N := starNeighbourhood (siteDisk {2} T.complex v r)
  have hle : cocycles T.complex Finset.univ ≤ cocycles T.complex N :=
    fun x hx f _ => hx f (Finset.subset_univ _)
  refine ⟨isTQO1_of_isCosetCode _ _ hG _ ?_ ?_, isTQO2_of_isCosetCode _ _ _ _ ?_ hle ?_ hG
    (isCosetCode_groundSpace_regionHamiltonian T.complex (isSurfaceComplex_complex T) hJe hJm N) _
    (fun d hd h => mem_coboundaries_of_supported hdisk hconn hd h) ?_⟩
  · intro d hd h
    obtain ⟨g, rfl⟩ := exists_coboundary_eq_of_supported hdisk hd h
    exact coboundary_mem_coboundaries_univ _ g
  · intro c hc
    obtain ⟨g, hg⟩ := exists_coboundary_eq_of_disk hdisk hc
    exact ⟨_, coboundary_mem_coboundaries_univ _ g, hg⟩
  · rintro _ ⟨g, -, rfl⟩ f _
    exact facePattern_dotProduct_coboundary _ f g
  · rintro _ ⟨g, -, rfl⟩
    exact coboundary_mem_coboundaries_univ _ g
  · intro c hc
    obtain ⟨g, hg⟩ := exists_coboundary_eq_of_region hdisk hconn hc
    exact ⟨_, coboundary_mem_coboundaries_univ _ g, hg⟩

end Surface

/-- The toric code schema is stable. -/
theorem isStable (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    (toricCode Je Jm hJe hJm).1.IsStable :=
  ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ T => isTQO_of_chartedSpace hJe hJm T _⟩

end toricCode

end HamiltonianSchema

end Quantum
