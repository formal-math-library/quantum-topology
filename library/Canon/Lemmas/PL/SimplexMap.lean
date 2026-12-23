/-
Parametrised simplices, and the sign of a piecewise-linear map at a point of an ordered simplex.
-/
import Canon.Lemmas.PL.SelectionSign
import Canon.Lemmas.PL.SimplexSign

/-!
# The sign of a piecewise-linear map on an ordered simplex

An affine basis `b` of a space `E` of dimension `n` is a fixed simplex with `n + 1` vertices.  Any
`n + 1` points `v 0, …, v n` of a space `V` are the images of its vertices under one affine map
`PL.simplexMap b v`; when they are affinely independent, this map parametrises the simplex that they
span.  Hence a map `F : V → E` has a sign at each point of an ordered simplex of `V`, the sign of
its expression in the parameter.

## Main results

* `PL.HasSimplexSign.comp_perm`: reordering the vertices multiplies the sign by the sign of the
  permutation.
* `PL.exists_hasSimplexSign_facet`: the signs on two simplices on the two sides of a common facet
  are opposite, when the vertices of the facet are listed in the same order.
-/

open Set Filter Topology Module

namespace PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {n : ℕ}

section Map

/-- The affine map that takes the vertices of the simplex `b` to the points `v`. -/
noncomputable def simplexMap (b : AffineBasis (Fin (n + 1)) ℝ E) (v : Fin (n + 1) → V) :
    E →ᵃ[ℝ] V :=
  (Fintype.linearCombination ℝ v).toAffineMap.comp b.coords

variable {b : AffineBasis (Fin (n + 1)) ℝ E} {v : Fin (n + 1) → V}

/-- The parametrisation of a simplex in barycentric coordinates. -/
theorem simplexMap_apply (y : E) : simplexMap b v y = ∑ i, b.coord i y • v i := by
  simp [simplexMap, Fintype.linearCombination_apply]

/-- The parametrisation of a simplex takes vertices to vertices. -/
theorem simplexMap_basis (i : Fin (n + 1)) : simplexMap b v (b i) = v i := by
  rw [simplexMap_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
    rw [b.coord_apply_ne hj, zero_smul], b.coord_apply_eq, one_smul]

/-- The parametrised simplex is the convex hull of its vertices. -/
theorem image_simplexMap : simplexMap b v '' convexHull ℝ (range b) = convexHull ℝ (range v) := by
  rw [(simplexMap b v).image_convexHull, ← range_comp]
  exact congrArg _ (congrArg range (funext simplexMap_basis))

/-- The parametrisation takes the points of the simplex `b` to points of the simplex `v`. -/
theorem simplexMap_mem_convexHull {y : E} (hy : y ∈ convexHull ℝ (range b)) :
    simplexMap b v y ∈ convexHull ℝ (range v) :=
  image_simplexMap (b := b) (v := v) ▸ mem_image_of_mem _ hy

/-- The parametrisation of a simplex with affinely independent vertices is injective. -/
theorem injective_simplexMap (hv : AffineIndependent ℝ v) : Function.Injective (simplexMap b v) :=
  fun y z hyz => b.ext_elem fun i => congrFun
    ((affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).1 hv
      (fun i => b.coord i y) (fun i => b.coord i z) (b.sum_coord_apply_eq_one y)
      (b.sum_coord_apply_eq_one z) (by
        rwa [Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one y),
          Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one z),
          ← simplexMap_apply, ← simplexMap_apply])) i

/-- The parametrisation of a reordered simplex. -/
theorem simplexMap_comp_perm (π : Equiv.Perm (Fin (n + 1))) :
    simplexMap b (v ∘ π) = (simplexMap b v).comp (simplexMap b (b ∘ π)) :=
  AffineMap.ext_on b.tot fun y hy => by
    obtain ⟨i, rfl⟩ := hy
    rw [AffineMap.comp_apply, simplexMap_basis, simplexMap_basis, Function.comp_apply,
      Function.comp_apply, simplexMap_basis]

/-- A barycentric coordinate vanishes on the facet opposite to its vertex. -/
theorem coord_eq_zero_of_mem_convexHull (hv : AffineIndependent ℝ v) {i : Fin (n + 1)} {y : E}
    (h : simplexMap b v y ∈ convexHull ℝ (v '' {i}ᶜ)) : b.coord i y = 0 := by
  have him : simplexMap b v '' convexHull ℝ (b '' {i}ᶜ) = convexHull ℝ (v '' {i}ᶜ) := by
    rw [(simplexMap b v).image_convexHull, image_image]
    simp only [simplexMap_basis]
  obtain ⟨z, hz, hzy⟩ := him ▸ h
  obtain rfl := injective_simplexMap hv hzy
  have h0 : convexHull ℝ (b '' {i}ᶜ) ⊆ b.coord i ⁻¹' {0} := by
    refine convexHull_min ?_ ((convex_singleton (0 : ℝ)).affine_preimage (b.coord i))
    rintro _ ⟨j, hj, rfl⟩
    exact b.coord_apply_ne (Ne.symm hj)
  exact h0 hz

variable {a a' : V} {g : Fin n → V}

/-- On the facet opposite to the first vertex the parametrisation does not depend on this vertex. -/
theorem simplexMap_cons_of_coord_eq_zero {y : E} (hy : b.coord 0 y = 0) :
    simplexMap b (Fin.cons a g) y = simplexMap b (Fin.cons a' g) y := by
  simp [simplexMap_apply, Fin.sum_univ_succ, hy]

/-- The first barycentric coordinate vanishes on the facet opposite to the first vertex. -/
theorem coord_zero_eq_zero_of_cons (ha : AffineIndependent ℝ (Fin.cons a g : Fin (n + 1) → V))
    {y : E} (h : simplexMap b (Fin.cons a g) y ∈ convexHull ℝ (range g)) : b.coord 0 y = 0 :=
  coord_eq_zero_of_mem_convexHull ha (convexHull_mono (by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, Fin.succ_ne_zero i, Fin.cons_succ _ _ _⟩) h)

/-- A point of the facet opposite to the first vertex that lies in no smaller face has positive
barycentric coordinates with respect to the other vertices. -/
theorem exists_coord_pos (ha : AffineIndependent ℝ (Fin.cons a g : Fin (n + 1) → V)) {p : V}
    (hp : p ∈ convexHull ℝ (range g)) (hp' : ∀ i, p ∉ convexHull ℝ (g '' {i}ᶜ)) :
    ∃ x, b.coord 0 x = 0 ∧ (∀ i, i ≠ 0 → 0 < b.coord i x) ∧
      simplexMap b (Fin.cons a g) x = p := by
  have hpa : p ∈ convexHull ℝ (range (Fin.cons a g : Fin (n + 1) → V)) :=
    convexHull_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, Fin.cons_succ _ _ _⟩) hp
  rw [← image_simplexMap (b := b)] at hpa
  obtain ⟨x, hx, rfl⟩ := hpa
  have hx0 := coord_zero_eq_zero_of_cons ha hp
  rw [b.convexHull_eq_nonneg_coord] at hx
  refine ⟨x, hx0, fun i hi => ?_, rfl⟩
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
  refine lt_of_le_of_ne (hx _) fun h => hp' j ?_
  have h1 := b.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_succ, hx0, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← h,
    zero_add] at h1
  rw [simplexMap_apply, Fin.sum_univ_succ, hx0, zero_smul, zero_add,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← h, zero_smul, zero_add]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx i.succ) h1 fun i hi => by
    rw [Fin.cons_succ]
    exact subset_convexHull ℝ _ (mem_image_of_mem g (Finset.ne_of_mem_erase hi))

/-- A simplex whose number of vertices is one more than the dimension is the closure of its
interior. -/
theorem convexHull_subset_closure_interior (b : AffineBasis (Fin (n + 1)) ℝ E) :
    convexHull ℝ (range b) ⊆ closure (interior (convexHull ℝ (range b))) := by
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    ⟨_, b.centroid_mem_interior_convexHull⟩]
  exact subset_closure

/-- The number of members of an affine basis is one more than the dimension. -/
theorem finrank_eq_of_affineBasis (b : AffineBasis (Fin (n + 1)) ℝ E) : finrank ℝ E = n := by
  have := b.card_eq_finrank_add_one
  rw [Fintype.card_fin] at this
  exact (Nat.succ_injective this).symm

end Map

section Sign

variable [FiniteDimensional ℝ E] {b : AffineBasis (Fin (n + 1)) ℝ E} {v : Fin (n + 1) → V}

/-- A permutation of the vertices of a simplex extends to an affine map whose determinant is the
sign of the permutation. -/
theorem det_linear_simplexMap_perm (b : AffineBasis (Fin (n + 1)) ℝ E)
    (π : Equiv.Perm (Fin (n + 1))) :
    LinearMap.det (simplexMap b (b ∘ π)).linear = ((Equiv.Perm.sign π : ℤ) : ℝ) := by
  have h1 := det_simplexFrame_map (finBasisOfFinrankEq ℝ E (finrank_eq_of_affineBasis b))
    (simplexMap b (b ∘ π)) b
  rw [show simplexMap b (b ∘ π) ∘ b = b ∘ π from funext simplexMap_basis,
    det_simplexFrame_comp_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul] at h1
  exact (mul_right_cancel₀ ((det_simplexFrame_ne_zero_iff _ _).2 b.ind) h1).symm

/-- The parametrisation of a simplex with affinely independent vertices is an embedding. -/
theorem isEmbedding_simplexMap (hv : AffineIndependent ℝ v) : IsEmbedding (simplexMap b v) := by
  have h1 : Function.Injective (simplexMap b v).linear :=
    (simplexMap b v).linear_injective_iff.2 (injective_simplexMap hv)
  have h2 := (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 h1)).isEmbedding
  have h3 : ⇑(simplexMap b v) = (fun z => z + simplexMap b v 0) ∘ (simplexMap b v).linear :=
    funext fun y => by simpa using (simplexMap b v).map_vadd 0 y
  rw [h3]
  exact (Homeomorph.addRight (simplexMap b v 0)).isEmbedding.comp h2

/-- The neighbourhoods of a point of a simplex in the parameter. -/
theorem map_nhdsWithin_simplexMap (hv : AffineIndependent ℝ v) (x : E) :
    map (simplexMap b v) (𝓝[convexHull ℝ (range b)] x) =
      𝓝[convexHull ℝ (range v)] (simplexMap b v x) := by
  rw [(isEmbedding_simplexMap hv).map_nhdsWithin_eq, image_simplexMap]

/-- The map `F` has the sign `ε` at the point `p` of the simplex with the vertices `v`, taken in
this order. -/
def HasSimplexSign (b : AffineBasis (Fin (n + 1)) ℝ E) (ε : ℤˣ) (F : V → E)
    (v : Fin (n + 1) → V) (p : V) : Prop :=
  ∃ x ∈ convexHull ℝ (range b), simplexMap b v x = p ∧
    HasSignWithinAt ε (F ∘ simplexMap b v) (convexHull ℝ (range b)) x

namespace HasSimplexSign

variable {ε ε' δ : ℤˣ} {F G : V → E} {p : V}

omit [FiniteDimensional ℝ E] in
/-- A map has a sign on an ordered simplex only at the points of the simplex. -/
theorem mem_convexHull (h : HasSimplexSign b ε F v p) : p ∈ convexHull ℝ (range v) := by
  obtain ⟨x, hx, rfl, -⟩ := h
  exact simplexMap_mem_convexHull hx

/-- A map has at most one sign at a point of an ordered simplex. -/
theorem unique (hv : AffineIndependent ℝ v) (h : HasSimplexSign b ε F v p)
    (h' : HasSimplexSign b ε' F v p) : ε = ε' := by
  obtain ⟨x, hx, rfl, h⟩ := h
  obtain ⟨y, hy, hxy, h'⟩ := h'
  obtain rfl := injective_simplexMap hv hxy
  exact h.unique h' (convexHull_subset_closure_interior b hx)

/-- The sign on an ordered simplex is locally constant. -/
theorem eventually (hv : AffineIndependent ℝ v) (h : HasSimplexSign b ε F v p) :
    ∀ᶠ q in 𝓝[convexHull ℝ (range v)] p, HasSimplexSign b ε F v q := by
  obtain ⟨x, hx, rfl, h⟩ := h
  rw [← map_nhdsWithin_simplexMap hv, eventually_map]
  filter_upwards [h.eventually, self_mem_nhdsWithin] with y hy hyC
  exact ⟨y, hyC, rfl, hy⟩

/-- The sign on an ordered simplex is multiplied by `δ` when a selection among affine maps of sign
`δ` follows. -/
theorem comp (hv : AffineIndependent ℝ v) (h : HasSimplexSign b ε F v p)
    {A : Finset (E →ᵃ[ℝ] E)} (hA : ∀ a ∈ A, 0 < ((δ : ℤ) : ℝ) * LinearMap.det a.linear)
    (hG : ∀ᶠ q in 𝓝[convexHull ℝ (range v)] p, ∃ a ∈ A, G q = a (F q)) :
    HasSimplexSign b (δ * ε) G v p := by
  obtain ⟨x, hx, rfl, h⟩ := h
  rw [← map_nhdsWithin_simplexMap hv, eventually_map] at hG
  exact ⟨x, hx, rfl, h.comp hA hG⟩

/-- Reordering the vertices of a simplex multiplies the sign by the sign of the permutation. -/
theorem comp_perm (h : HasSimplexSign b ε F v p) (π : Equiv.Perm (Fin (n + 1))) :
    HasSimplexSign b (ε * Equiv.Perm.sign π) F (v ∘ π) p := by
  obtain ⟨x, hx, rfl, h⟩ := h
  have hrange : range (b ∘ π) = range b := π.surjective.range_comp b
  rw [← hrange, ← image_simplexMap (b := b)] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, hy, by rw [simplexMap_comp_perm, AffineMap.comp_apply], ?_⟩
  rw [simplexMap_comp_perm]
  refine h.comp_affine _ ?_ ?_
  · rw [det_linear_simplexMap_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> norm_num [h]
  · rw [mapsTo_iff_image_subset, image_simplexMap, hrange]

end HasSimplexSign

/-- An injective continuous selection among finitely many affine maps has a sign at each point of an
ordered simplex. -/
theorem exists_hasSimplexSign (hv : AffineIndependent ℝ v) {F : V → E} {p : V}
    (hp : p ∈ convexHull ℝ (range v)) {u : Set V} (hu : u ∈ 𝓝[convexHull ℝ (range v)] p)
    (hF : ContinuousOn F u) (hinj : InjOn F u) (A : Finset (V →ᵃ[ℝ] E))
    (hsel : ∀ q ∈ u, ∃ a ∈ A, F q = a q) : ∃ ε, HasSimplexSign b ε F v p := by
  classical
  rw [← image_simplexMap (b := b)] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  rw [← map_nhdsWithin_simplexMap hv, mem_map] at hu
  obtain ⟨ε, hε⟩ := exists_hasSignWithinAt (convex_convexHull ℝ _)
    ⟨_, b.centroid_mem_interior_convexHull⟩ hx hu
    (hF.comp (simplexMap b v).continuous_of_finiteDimensional.continuousOn (mapsTo_preimage _ _))
    (hinj.comp (injective_simplexMap hv).injOn (mapsTo_preimage _ _))
    (A.image fun a => a.comp (simplexMap b v)) fun y hy => by
      obtain ⟨a, ha, hay⟩ := hsel _ hy
      exact ⟨_, Finset.mem_image_of_mem _ ha, hay⟩
  exact ⟨ε, x, hx, rfl, hε⟩

/-- **The signs on the two sides of a facet.**  Two simplices that meet in a common facet have
opposite signs at the inner points of the facet, when the vertices of the facet are listed in the
same order. -/
theorem exists_hasSimplexSign_facet {a a' : V} {g : Fin n → V}
    (ha : AffineIndependent ℝ (Fin.cons a g : Fin (n + 1) → V))
    (ha' : AffineIndependent ℝ (Fin.cons a' g : Fin (n + 1) → V))
    (hint : convexHull ℝ (range (Fin.cons a g : Fin (n + 1) → V)) ∩
      convexHull ℝ (range (Fin.cons a' g : Fin (n + 1) → V)) ⊆ convexHull ℝ (range g)) {x : E}
    (hx0 : b.coord 0 x = 0) (hx : ∀ i, i ≠ 0 → 0 < b.coord i x) {F : V → E} {u : Set V}
    (hu : u ∈ 𝓝[convexHull ℝ (range (Fin.cons a g : Fin (n + 1) → V)) ∪
      convexHull ℝ (range (Fin.cons a' g : Fin (n + 1) → V))] simplexMap b (Fin.cons a g) x)
    (hF : ContinuousOn F u) (hinj : InjOn F u) (A : Finset (V →ᵃ[ℝ] E))
    (hsel : ∀ q ∈ u, ∃ a ∈ A, F q = a q) :
    ∃ ε, HasSimplexSign b ε F (Fin.cons a g) (simplexMap b (Fin.cons a g) x) ∧
      HasSimplexSign b (-ε) F (Fin.cons a' g) (simplexMap b (Fin.cons a g) x) := by
  classical
  have hxC : x ∈ convexHull ℝ (range b) := by
    rw [b.convexHull_eq_nonneg_coord]
    exact fun i => (eq_or_ne i 0).elim (fun hi => by rw [hi, hx0]) fun hi => (hx i hi).le
  have hxx : simplexMap b (Fin.cons a g) x = simplexMap b (Fin.cons a' g) x :=
    simplexMap_cons_of_coord_eq_zero hx0
  rw [nhdsWithin_union, mem_sup] at hu
  obtain ⟨hu, hu'⟩ := hu
  rw [← map_nhdsWithin_simplexMap ha, mem_map] at hu
  rw [hxx, ← map_nhdsWithin_simplexMap ha', mem_map] at hu'
  have hcont : ∀ c, ContinuousOn (F ∘ simplexMap b (Fin.cons c g))
      (simplexMap b (Fin.cons c g) ⁻¹' u ∩ convexHull ℝ (range b)) := fun c =>
    hF.comp (simplexMap b _).continuous_of_finiteDimensional.continuousOn fun y hy => hy.1
  have hsel' : ∀ c, ∀ y ∈ simplexMap b (Fin.cons c g) ⁻¹' u ∩ convexHull ℝ (range b),
      ∃ a₀ ∈ A.image fun a₀ => a₀.comp (simplexMap b (Fin.cons c g)),
        (F ∘ simplexMap b (Fin.cons c g)) y = a₀ y := fun c y hy => by
    obtain ⟨a₀, h₀, h⟩ := hsel _ hy.1
    exact ⟨_, Finset.mem_image_of_mem _ h₀, h⟩
  obtain ⟨ε, h1, h2⟩ := exists_hasSignWithinAt_facet hx0 hx (inter_mem hu self_mem_nhdsWithin)
    (inter_mem hu' self_mem_nhdsWithin) (hcont a) (hcont a')
    (hinj.comp (injective_simplexMap ha).injOn fun y hy => hy.1)
    (hinj.comp (injective_simplexMap ha').injOn fun y hy => hy.1)
    (fun y hy z hz hyz => coord_zero_eq_zero_of_cons ha' (hint ⟨hinj hy.1 hz.1 hyz ▸
      simplexMap_mem_convexHull hy.2, simplexMap_mem_convexHull hz.2⟩))
    (fun y hy h0 => congrArg F (simplexMap_cons_of_coord_eq_zero h0)) _ _ (hsel' a) (hsel' a')
  exact ⟨ε, ⟨x, hxC, rfl, h1⟩, x, hxC, hxx.symm, h2⟩

end Sign

end PL
