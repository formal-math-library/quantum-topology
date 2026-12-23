/-
Unions of facets of the boundary of a simplex.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Lemmas.SimplicialComplex.OrderedSimplexFace
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryOrientation
import Canon.Lemmas.SimplicialComplex.SquareCircle

/-!
# Unions of facets of the boundary of a simplex

The boundary of the simplex with vertex set `W` is the union of its facets, one opposite to each
vertex. For a set `A` of vertices, the union of the facets opposite to the vertices in `A` is the
complex of the nonempty subsets of `W` that omit some element of `A`. For `A` nonempty this is a
ball or, for `A = W`, a sphere, and the pieces into which a bistellar move cuts the boundary of a
simplex are of this kind.

* `Geometry.SimplicialComplex.omittingFaces`: the complex.
* `Geometry.SimplicialComplex.link_single_onFinsupp_omittingFaces`: the link of a vertex in its
  standard realisation is a complex of the same kind on the other vertices.
* `Geometry.SimplicialComplex.bijOn_foldMap`: the linear map that moves one basis vector outside
  `A` to the barycentre of the basis vectors of `A` restricts to a bijection from the polyhedron
  onto a simplex.
* `Geometry.SimplicialComplex.isCombinatorialBall_onFinsupp_omittingFaces`,
  `Geometry.SimplicialComplex.isCombinatorialSphere_onFinsupp_omittingFaces_self`: balls and
  spheres.
* `Geometry.SimplicialComplex.isCombinatorialManifoldWithBoundary_onFinsupp_omittingFaces`: a
  union of facets of the boundary of a simplex is a combinatorial manifold with boundary.
-/

open Set

namespace Geometry.SimplicialComplex

section Omitting

variable {ι : Type*} [DecidableEq ι]

/-- The complex of the nonempty subsets of `W` that omit at least one element of `A`. For
`A ⊆ W` its faces are the faces of the facets, opposite to the elements of `A`, of the boundary
of the simplex with vertex set `W`. -/
def omittingFaces (W A : Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ s ⊆ W ∧ ∃ k ∈ A, k ∉ s}
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨k, hk, hks⟩ := hs.2.2
    exact ⟨hs.1, fun t hts ht => ⟨ht, hts.trans hs.2.1, k, hk, fun h => hks (hts h)⟩⟩

/-- In the standard realisation of the complex of the subsets of `W` omitting an element of `A`,
the link of a vertex `v` is the standard realisation of the complex of the subsets of `W` without
`v` that omit an element of `A` other than `v`. -/
theorem link_single_onFinsupp_omittingFaces (W A : Finset ι) {v : ι} (hv : v ∈ W) :
    (onFinsupp (𝕜 := ℝ) (omittingFaces W A)).link {Finsupp.single v 1} =
      onFinsupp (omittingFaces (W.erase v) (A.erase v)) := by
  refine link_single_onFinsupp _ _ v fun u => ⟨?_, ?_⟩
  · rintro ⟨hne, hu, k, hk, hku⟩
    have hvu : v ∉ u := fun h => (Finset.mem_erase.1 (hu h)).1 rfl
    have hk' := Finset.mem_erase.1 hk
    have huW : u ⊆ W := hu.trans (Finset.erase_subset _ _)
    refine ⟨⟨hne, huW, k, hk'.2, hku⟩, Finset.disjoint_singleton_left.2 hvu,
      hne.mono Finset.subset_union_right,
      Finset.union_subset (Finset.singleton_subset_iff.2 hv) huW, k, hk'.2, ?_⟩
    rw [Finset.mem_union, Finset.mem_singleton]
    exact fun h => h.elim hk'.1 hku
  · rintro ⟨⟨hne, hu, -⟩, hd, -, -, k, hk, hku⟩
    have hvu : v ∉ u := Finset.disjoint_singleton_left.1 hd
    rw [Finset.mem_union, Finset.mem_singleton, not_or] at hku
    exact ⟨hne, fun x hx => Finset.mem_erase.2 ⟨fun h => hvu (h ▸ hx), hu hx⟩, k,
      Finset.mem_erase.2 ⟨hku.1, hk⟩, hku.2⟩

/-- The polyhedron of the standard realisation of the complex of the subsets of `W` omitting an
element of `A`: the vectors with nonnegative coordinates of sum `1` that vanish outside `W` and
at some element of `A`. -/
theorem mem_space_onFinsupp_omittingFaces {W A : Finset ι} (x : ι →₀ ℝ) :
    x ∈ (onFinsupp (𝕜 := ℝ) (omittingFaces W A)).space ↔
      (∀ i, 0 ≤ x i) ∧ coordSum ι x = 1 ∧ (∀ i, i ∉ W → x i = 0) ∧ ∃ k ∈ A, x k = 0 := by
  rw [mem_space_onFinsupp_iff_support]
  refine and_congr_right fun _ => and_congr_right fun hsum => ⟨?_, ?_⟩
  · rintro ⟨-, hW, k, hk, hks⟩
    exact ⟨fun i hi => by_contra fun h => hi (hW (Finsupp.mem_support_iff.2 h)), k, hk,
      Finsupp.notMem_support_iff.1 hks⟩
  · rintro ⟨hW, k, hk, hxk⟩
    refine ⟨?_, fun i hi => by_contra fun h => Finsupp.mem_support_iff.1 hi (hW i h), k, hk,
      Finsupp.notMem_support_iff.2 hxk⟩
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl
    rw [map_zero] at hsum
    exact zero_ne_one hsum

end Omitting

section Fold

variable {ι : Type*}

/-- The vector that the folding map adds for each unit of the coordinate of `b`: the barycentre
of the basis vectors of `A` less the basis vector of `b`. -/
noncomputable def foldVector (A : Finset ι) (b : ι) : ι →₀ ℝ :=
  (A.card : ℝ)⁻¹ • ∑ a ∈ A, Finsupp.single a (1 : ℝ) - Finsupp.single b 1

/-- The coordinates of the vector of the folding map sum to `0`. -/
theorem coordSum_foldVector {A : Finset ι} (hA : A.Nonempty) (b : ι) :
    coordSum ι (foldVector A b) = 0 := by
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hA).ne'
  rw [foldVector, map_sub, map_smul, map_sum, coordSum_single]
  simp only [coordSum_single, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [inv_mul_cancel₀ hcard, sub_self]

/-- The folding map: the linear map that moves the basis vector of `b` to the barycentre of the
basis vectors of `A` and fixes the other basis vectors. -/
noncomputable def foldMap (A : Finset ι) (b : ι) : (ι →₀ ℝ) →ₗ[ℝ] (ι →₀ ℝ) :=
  LinearMap.id + (Finsupp.lapply b).smulRight (foldVector A b)

/-- The folding map adds to a vector its coordinate at `b` times the vector of the map. -/
theorem foldMap_apply (A : Finset ι) (b : ι) (x : ι →₀ ℝ) :
    foldMap A b x = x + x b • foldVector A b :=
  rfl

variable [DecidableEq ι]

/-- The coordinates of the vector of the folding map. -/
theorem foldVector_apply (A : Finset ι) (b i : ι) :
    foldVector A b i = (if i ∈ A then (A.card : ℝ)⁻¹ else 0) - if i = b then 1 else 0 := by
  have hsum : (∑ a ∈ A, Finsupp.single a (1 : ℝ)) i = if i ∈ A then 1 else 0 := by
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    exact Finset.sum_ite_eq' A i fun _ => (1 : ℝ)
  rw [foldVector, Finsupp.sub_apply, Finsupp.smul_apply, hsum, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

/-- The folding map restricts to a bijection from the polyhedron of the complex of the subsets
of `W` omitting an element of `A` onto the simplex with vertex set `W` without `b`, for `A ⊆ W`
nonempty and `b` in `W` outside `A`: the coordinate of `b` is recovered as the least coordinate
on `A` times the number of elements of `A`. -/
theorem bijOn_foldMap {W A : Finset ι} {b : ι} (hA : A.Nonempty) (hAW : A ⊆ W) (hb : b ∈ W)
    (hbA : b ∉ A) :
    BijOn (foldMap A b) (onFinsupp (𝕜 := ℝ) (omittingFaces W A)).space
      (onFinsupp (𝕜 := ℝ) (omittingFaces W {b})).space := by
  have hp : (0 : ℝ) < A.card := Nat.cast_pos.2 (Finset.card_pos.2 hA)
  have hcA : ∀ i ∈ A, foldVector A b i = (A.card : ℝ)⁻¹ := fun i hi => by
    rw [foldVector_apply, if_pos hi, if_neg (fun h : i = b => hbA (h ▸ hi)), sub_zero]
  have hcb : foldVector A b b = -1 := by
    rw [foldVector_apply, if_neg hbA, if_pos rfl, zero_sub]
  have hc0 : ∀ i, i ∉ A → i ≠ b → foldVector A b i = 0 := fun i hi hib => by
    rw [foldVector_apply, if_neg hi, if_neg hib, sub_zero]
  have happ : ∀ (x : ι →₀ ℝ) (i : ι), foldMap A b x i = x i + x b * foldVector A b i :=
    fun x i => by
      rw [foldMap_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  refine ⟨fun x hx => ?_, fun x hx x' hx' hxx' => ?_, fun y hy => ?_⟩
  · obtain ⟨h0, h1, hW, -⟩ := (mem_space_onFinsupp_omittingFaces x).1 hx
    refine (mem_space_onFinsupp_omittingFaces _).2 ⟨fun i => ?_, ?_, fun i hi => ?_, b,
      Finset.mem_singleton_self b, ?_⟩
    · rw [happ]
      by_cases hi : i ∈ A
      · rw [hcA i hi]
        exact add_nonneg (h0 i) (mul_nonneg (h0 b) (inv_nonneg.2 hp.le))
      · by_cases hib : i = b
        · rw [hib, hcb, mul_neg_one, add_neg_cancel]
        · rw [hc0 i hi hib, mul_zero, add_zero]
          exact h0 i
    · rw [foldMap_apply, map_add, map_smul, coordSum_foldVector hA, smul_zero, add_zero, h1]
    · rw [happ, hW i hi, hc0 i (fun h => hi (hAW h)) (fun h => hi (h ▸ hb)), mul_zero, add_zero]
    · rw [happ, hcb, mul_neg_one, add_neg_cancel]
  · obtain ⟨h0, -, -, k, hk, hxk⟩ := (mem_space_onFinsupp_omittingFaces x).1 hx
    obtain ⟨h0', -, -, k', hk', hxk'⟩ := (mem_space_onFinsupp_omittingFaces x').1 hx'
    have e1 := DFunLike.congr_fun hxx' k
    have e2 := DFunLike.congr_fun hxx' k'
    rw [happ, happ, hcA k hk, hxk, zero_add] at e1
    rw [happ, happ, hcA k' hk', hxk', zero_add] at e2
    have hle : x' b * (A.card : ℝ)⁻¹ ≤ x b * (A.card : ℝ)⁻¹ := by
      rw [e1]
      exact le_add_of_nonneg_left (h0' k)
    have hge : x b * (A.card : ℝ)⁻¹ ≤ x' b * (A.card : ℝ)⁻¹ := by
      rw [← e2]
      exact le_add_of_nonneg_left (h0 k')
    have hb' : x b = x' b :=
      mul_right_cancel₀ (inv_ne_zero hp.ne') (le_antisymm hge hle)
    have h1 : x = foldMap A b x - x b • foldVector A b := by
      rw [foldMap_apply, add_sub_cancel_right]
    have h2 : x' = foldMap A b x' - x' b • foldVector A b := by
      rw [foldMap_apply, add_sub_cancel_right]
    rw [h1, h2, hxx', hb']
  · obtain ⟨h0, h1, hW, k₀, hk₀, hyb⟩ := (mem_space_onFinsupp_omittingFaces y).1 hy
    rw [Finset.mem_singleton.1 hk₀] at hyb
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image A (fun a => y a) hA
    have hx : ∀ i, (y - ((A.card : ℝ) * y k) • foldVector A b) i =
        y i - (A.card : ℝ) * y k * foldVector A b i := fun i => by
      rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    have hxb : (y - ((A.card : ℝ) * y k) • foldVector A b) b = (A.card : ℝ) * y k := by
      rw [hx, hcb, hyb, mul_neg_one, sub_neg_eq_add, zero_add]
    have hxA : ∀ i ∈ A, (y - ((A.card : ℝ) * y k) • foldVector A b) i = y i - y k := fun i hi => by
      rw [hx, hcA i hi, mul_comm (A.card : ℝ), mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
    refine ⟨y - ((A.card : ℝ) * y k) • foldVector A b,
      (mem_space_onFinsupp_omittingFaces _).2 ⟨fun i => ?_, ?_, fun i hi => ?_, k, hk, ?_⟩, ?_⟩
    · by_cases hi : i ∈ A
      · rw [hxA i hi]
        exact sub_nonneg.2 (hmin i hi)
      · by_cases hib : i = b
        · rw [hib, hxb]
          exact mul_nonneg hp.le (h0 k)
        · rw [hx, hc0 i hi hib, mul_zero, sub_zero]
          exact h0 i
    · rw [map_sub, map_smul, coordSum_foldVector hA, smul_zero, sub_zero, h1]
    · rw [hx, hW i hi, hc0 i (fun h => hi (hAW h)) (fun h => hi (h ▸ hb)), mul_zero, sub_zero]
    · rw [hxA k hk, sub_self]
    · rw [foldMap_apply, hxb, sub_add_cancel]

end Fold

section Manifold

variable {N m : ℕ}

/-- The complex of the subsets of `W` omitting an element of `A` is a combinatorial ball when
`A ⊆ W` is nonempty and some element `b` of `W` lies outside `A`: folding `b` onto the barycentre
of `A` maps its polyhedron onto the simplex on the other vertices. -/
theorem isCombinatorialBall_onFinsupp_omittingFaces {W A : Finset (Fin N)} {b : Fin N}
    (hA : A.Nonempty) (hAW : A ⊆ W) (hb : b ∈ W) (hbA : b ∉ A) (hW : W.card = m + 2) :
    (onFinsupp (𝕜 := ℝ) (omittingFaces W A)).IsCombinatorialBall m := by
  have hcard : (W.erase b).card = m + 1 := by
    rw [Finset.card_erase_of_mem hb, hW]
    rfl
  have hinj : Function.Injective ((W.erase b).orderEmbOfFin hcard) :=
    ((W.erase b).orderEmbOfFin hcard).injective
  have hmap : omittingFaces W {b} =
      (⊤ : PreAbstractSimplicialComplex (Fin (m + 1))).map ((W.erase b).orderEmbOfFin hcard) := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨?_, ?_⟩)
    · rintro ⟨hne, hs, k, hk, hks⟩
      rw [Finset.mem_singleton.1 hk] at hks
      have hsub : s ⊆ Finset.univ.image ((W.erase b).orderEmbOfFin hcard) := by
        rw [Finset.image_orderEmbOfFin_univ]
        exact fun x hx => Finset.mem_erase.2 ⟨fun h => hks (h ▸ hx), hs hx⟩
      obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 hsub
      exact ⟨u, Finset.image_nonempty.1 hne, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hmem : ∀ x ∈ u.image ((W.erase b).orderEmbOfFin hcard), x ∈ W.erase b := fun x hx => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.orderEmbOfFin_mem _ hcard j
      exact ⟨Finset.image_nonempty.2 hu, fun x hx => Finset.mem_of_mem_erase (hmem x hx), b,
        Finset.mem_singleton_self b, fun h => (Finset.mem_erase.1 (hmem b h)).1 rfl⟩
  obtain ⟨Ψ, hΨ⟩ :=
    (Finsupp.lmapDomain ℝ ℝ ((W.erase b).orderEmbOfFin hcard)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (Finsupp.mapDomain_injective hinj))
  have h1 := bijOn_foldMap hA hAW hb hbA
  rw [hmap] at h1
  have h2 := bijOn_leftInverse_lmapDomain (⊤ : PreAbstractSimplicialComplex (Fin (m + 1))) Ψ
    fun x => LinearMap.congr_fun hΨ x
  exact ⟨PLEquiv.ofLinearBijOn (finite_faces_onFinsupp _) (finite_faces_onFinsupp _)
    (Ψ.comp (foldMap A b)) (h2.comp h1)⟩

/-- The complex of the proper nonempty subsets of a set `W` of `m + 2` vertices, the boundary of
the simplex with vertex set `W`, is a combinatorial `m`-sphere. -/
theorem isCombinatorialSphere_onFinsupp_omittingFaces_self {W : Finset (Fin N)}
    (hW : W.card = m + 2) :
    (onFinsupp (𝕜 := ℝ) (omittingFaces W W)).IsCombinatorialSphere m := by
  have hmap : omittingFaces W W = (properFaces (m + 1)).map (W.orderEmbOfFin hW) := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨?_, ?_⟩)
    · rintro ⟨hne, hs, k, hk, hks⟩
      have hsub : s ⊆ Finset.univ.image (W.orderEmbOfFin hW) := by
        rw [Finset.image_orderEmbOfFin_univ]
        exact hs
      obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 hsub
      refine ⟨u, ⟨Finset.image_nonempty.1 hne, fun hu => hks ?_⟩, rfl⟩
      rw [hu, Finset.image_orderEmbOfFin_univ]
      exact hk
    · rintro ⟨u, ⟨hu, hne⟩, rfl⟩
      obtain ⟨j, hj⟩ : ∃ j, j ∉ u := by
        by_contra hcon
        exact hne (Finset.eq_univ_iff_forall.2 fun j => not_not.1 fun hj => hcon ⟨j, hj⟩)
      refine ⟨Finset.image_nonempty.2 hu, fun x hx => ?_, W.orderEmbOfFin hW j,
        Finset.orderEmbOfFin_mem _ hW j, fun h => ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.orderEmbOfFin_mem _ hW i
      · obtain ⟨i, hi, hij⟩ := Finset.mem_image.1 h
        exact hj ((W.orderEmbOfFin hW).injective hij ▸ hi)
  rw [hmap]
  exact nonempty_plEquiv_onFinsupp_map (properFaces (m + 1)) (W.orderEmbOfFin hW).injective

/-- A union of facets of the boundary of the standard `(m + 2)`-simplex, those opposite to the
vertices of a set `A`, is a combinatorial `(m + 1)`-manifold with boundary: the link of a vertex
is a sphere when `A` contains all the other vertices, and a ball otherwise. -/
theorem isCombinatorialManifoldWithBoundary_onFinsupp_omittingFaces (A : Finset (Fin (m + 3))) :
    (onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ A)).IsCombinatorialManifoldWithBoundary
      (m + 1) := by
  refine ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨k, ⟨-, -, a, ha, hak⟩, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  rw [Finset.mem_singleton] at hak
  have hcard : (Finset.univ.erase k : Finset (Fin (m + 3))).card = m + 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    rfl
  have hsub : A.erase k ⊆ Finset.univ.erase k :=
    Finset.erase_subset_erase k (Finset.subset_univ A)
  show (_ : SimplicialComplex ℝ _).IsCombinatorialSphere m ∨
    (_ : SimplicialComplex ℝ _).IsCombinatorialBall m
  rw [link_single_onFinsupp_omittingFaces _ _ (Finset.mem_univ k)]
  by_cases h : A.erase k = Finset.univ.erase k
  · rw [h]
    exact Or.inl (isCombinatorialSphere_onFinsupp_omittingFaces_self hcard)
  · obtain ⟨b, hb, hbA⟩ := Finset.exists_of_ssubset (hsub.ssubset_of_ne h)
    exact Or.inr (isCombinatorialBall_onFinsupp_omittingFaces
      ⟨a, Finset.mem_erase.2 ⟨hak, ha⟩⟩ hsub hb hbA hcard)

end Manifold

section Restrict

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

open Classical in
/-- The restriction of an orientation of a complex `K` to a subcomplex `L`: a list of vertices
that is an ordered simplex of `L` keeps its sign, and every other list gets `0`. -/
noncomputable def Orientation.restrict {K L : SimplicialComplex ℝ E} {n : ℕ}
    (ω : K.Orientation n) (h : L.faces ⊆ K.faces) : L.Orientation n where
  toFun f := if L.IsOrderedFace f then ω.toFun f else 0
  toFun_eq_zero f hf := if_neg hf
  toFun_eq_one_or f hf := by
    rw [if_pos hf]
    exact ω.toFun_eq_one_or f ⟨hf.1, h hf.2⟩
  toFun_comp_perm f σ := by
    by_cases hf : L.IsOrderedFace f
    · rw [if_pos hf, if_pos ((isOrderedFace_comp_perm f σ).2 hf), ω.toFun_comp_perm]
    · rw [if_neg hf, if_neg fun h' => hf ((isOrderedFace_comp_perm f σ).1 h'), mul_zero]
  opposite a b g hab hg ha hb := by
    rw [if_pos ha, if_pos hb]
    exact ω.opposite a b g hab (h hg) ⟨ha.1, h ha.2⟩ ⟨hb.1, h hb.2⟩

/-- On an ordered simplex of the subcomplex the restricted orientation has the sign of the
orientation. -/
theorem Orientation.restrict_toFun {K L : SimplicialComplex ℝ E} {n : ℕ} (ω : K.Orientation n)
    (h : L.faces ⊆ K.faces) {f : Fin (n + 1) → E} (hf : L.IsOrderedFace f) :
    (ω.restrict h).toFun f = ω.toFun f :=
  if_pos hf

end Restrict

section Index

variable {ι : Type*} [DecidableEq ι] (P : PreAbstractSimplicialComplex ι)

/-- The index of a vertex of the standard realisation of `P`: the vertex is its basis vector. -/
noncomputable def onFinsuppIndex (v : (onFinsupp (𝕜 := ℝ) P).vertices) : ι :=
  (exists_single_eq_of_mem_vertices_onFinsupp v.2).choose

/-- A vertex of the standard realisation is the basis vector of its index. -/
theorem single_onFinsuppIndex (v : (onFinsupp (𝕜 := ℝ) P).vertices) :
    Finsupp.single (onFinsuppIndex P v) (1 : ℝ) = v :=
  (exists_single_eq_of_mem_vertices_onFinsupp v.2).choose_spec.2

/-- Distinct vertices of the standard realisation have distinct indices. -/
theorem onFinsuppIndex_injective : Function.Injective (onFinsuppIndex P) := fun v w h =>
  Subtype.ext (by rw [← single_onFinsuppIndex P v, ← single_onFinsuppIndex P w, h])

/-- The index of the basis vector of `i`, when it is a vertex, is `i`. -/
theorem onFinsuppIndex_mk (i : ι)
    (hi : Finsupp.single i (1 : ℝ) ∈ (onFinsupp (𝕜 := ℝ) P).vertices) :
    onFinsuppIndex P ⟨Finsupp.single i 1, hi⟩ = i :=
  single_one_injective (single_onFinsuppIndex P ⟨_, hi⟩)

/-- The simplex of the standard realisation of `P` whose vertices are the basis vectors of a
face `u` of `P` with `n + 1` elements. -/
noncomputable def onFinsuppSimplex {n : ℕ} (u : Finset ι) (hu : u ∈ P.faces)
    (hcard : u.card = n + 1) : (onFinsupp (𝕜 := ℝ) P).Simplices n :=
  ⟨u.attach.map ⟨fun i => ⟨Finsupp.single i.1 1, (single_mem_vertices_onFinsupp P i.1).2
      ((P.isRelLowerSet_faces hu).2 (Finset.singleton_subset_iff.2 i.2)
        (Finset.singleton_nonempty _))⟩,
      fun _ _ h => Subtype.ext (single_one_injective (congrArg Subtype.val h))⟩, by
    rw [Finset.map_map, Finset.map_eq_image]
    have himg : u.attach.image (fun i => Finsupp.single i.1 (1 : ℝ)) =
        u.image fun i => Finsupp.single i (1 : ℝ) := by
      have h := Finset.image_image (s := u.attach) (f := Subtype.val)
        (g := fun i : ι => Finsupp.single i (1 : ℝ))
      rw [Finset.attach_image_val] at h
      exact h.symm
    exact himg ▸ (image_single_mem_faces_onFinsupp P u).2 hu, by
    rw [Finset.card_map, Finset.card_attach, hcard]⟩

variable [LinearOrder ι]

/-- The order of the vertices of the standard realisation of `P` by their indices. -/
noncomputable abbrev onFinsuppIndexOrder : LinearOrder (onFinsupp (𝕜 := ℝ) P).vertices :=
  LinearOrder.lift' (onFinsuppIndex P) (onFinsuppIndex_injective P)

attribute [local instance] onFinsuppIndexOrder

/-- In the order by indices, the increasing list of the vertices of the simplex with the index
set `u` is the list of the basis vectors of the elements of `u` in increasing order. -/
theorem coe_orderEmbOfFin_onFinsuppSimplex {n : ℕ} (u : Finset ι) (hu : u ∈ P.faces)
    (hcard : u.card = n + 1) :
    (fun i => ((onFinsuppSimplex P u hu hcard).1.orderEmbOfFin
      (onFinsuppSimplex P u hu hcard).2.2 i : ι →₀ ℝ)) =
        fun i => Finsupp.single (u.orderEmbOfFin hcard i) 1 := by
  have hv : ∀ i : Fin (n + 1), Finsupp.single (u.orderEmbOfFin hcard i) (1 : ℝ) ∈
      (onFinsupp (𝕜 := ℝ) P).vertices := fun i =>
    (single_mem_vertices_onFinsupp P _).2 ((P.isRelLowerSet_faces hu).2
      (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem u hcard i))
      (Finset.singleton_nonempty _))
  have h := Finset.orderEmbOfFin_unique (onFinsuppSimplex P u hu hcard).2.2
    (f := fun i => ⟨Finsupp.single (u.orderEmbOfFin hcard i) 1, hv i⟩)
    (fun i => Finset.mem_map.2 ⟨⟨u.orderEmbOfFin hcard i, Finset.orderEmbOfFin_mem u hcard i⟩,
      Finset.mem_attach _ _, rfl⟩)
    (fun i j hij => by
      show onFinsuppIndex P _ < onFinsuppIndex P _
      rw [onFinsuppIndex_mk, onFinsuppIndex_mk]
      exact (u.orderEmbOfFin hcard).strictMono hij)
  funext i
  rw [← congrFun h i]

end Index

section Pieces

variable {n : ℕ}

/-- A union of facets of the boundary of the standard simplex is a subcomplex of the boundary. -/
theorem faces_onFinsupp_omittingFaces_subset (A : Finset (Fin (n + 2))) :
    (onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ A)).faces ⊆
      (stdSimplexBoundary (n + 1)).faces := by
  intro t ht
  obtain ⟨u, ⟨hne, -, k, -, hk⟩, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
  exact (image_single_mem_faces_onFinsupp _ u).2 ⟨hne, fun h => hk (h ▸ Finset.mem_univ k)⟩

/-- The facet of the boundary of the standard simplex opposite to the vertex `k` is a face of
the union of the facets opposite to the vertices in `A` exactly when `k` is in `A`. -/
theorem erase_mem_faces_omittingFaces_iff (A : Finset (Fin (n + 2))) (k : Fin (n + 2)) :
    Finset.univ.erase k ∈ (omittingFaces Finset.univ A).faces ↔ k ∈ A := by
  constructor
  · rintro ⟨-, -, j, hj, hjk⟩
    rw [Finset.mem_erase, not_and, not_imp_not] at hjk
    exact hjk (Finset.mem_univ j) ▸ hj
  · intro hk
    refine ⟨?_, Finset.subset_univ _, k, hk, Finset.notMem_erase k _⟩
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
    exact Nat.succ_pos n

/-- The facet opposite to a vertex has one vertex less than the simplex. -/
theorem card_univ_erase (k : Fin (n + 2)) : (Finset.univ.erase k).card = n + 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  rfl

attribute [local instance] onFinsuppIndexOrder

/-- On a union of facets of the boundary of the standard simplex, with the vertices ordered by
their indices and the orientation restricted from the boundary, the increasing list of the
vertices of the facet opposite to the vertex `k` has the sign `(-1) ^ k`. -/
theorem restrict_orientation_toFun_orderEmbOfFin {A : Finset (Fin (n + 2))} {k : Fin (n + 2)}
    (hk : k ∈ A) :
    ((stdSimplexBoundary.orientation n).restrict (faces_onFinsupp_omittingFaces_subset A)).toFun
      (fun i => ((onFinsuppSimplex (omittingFaces Finset.univ A) (Finset.univ.erase k)
        ((erase_mem_faces_omittingFaces_iff A k).2 hk) (card_univ_erase k)).1.orderEmbOfFin
          (onFinsuppSimplex (omittingFaces Finset.univ A) (Finset.univ.erase k)
            ((erase_mem_faces_omittingFaces_iff A k).2 hk) (card_univ_erase k)).2.2 i :
              Fin (n + 2) →₀ ℝ)) = (-1) ^ (k : ℕ) := by
  rw [Orientation.restrict_toFun _ _ (Simplices.isOrderedFace_orderEmbOfFin _),
    coe_orderEmbOfFin_onFinsuppSimplex]
  have hsucc : k.succAbove = (Finset.univ.erase k).orderEmbOfFin (card_univ_erase k) :=
    Finset.orderEmbOfFin_unique (card_univ_erase k)
      (fun x => Finset.mem_erase.2 ⟨Fin.succAbove_ne k x, Finset.mem_univ _⟩)
      (Fin.strictMono_succAbove k)
  rw [← hsucc]
  exact stdSimplexBoundary.orientation_toFun_succAbove k

/-- The facet of the boundary of a triangle opposite to the vertex `0`, a segment, is no closed
combinatorial `1`-manifold: the link of its end `1` is the single vertex `2`, which is no
`0`-sphere. -/
theorem not_isCombinatorialManifold_onFinsupp_omittingFaces_edge :
    ¬ (onFinsupp (𝕜 := ℝ)
      (omittingFaces Finset.univ ({0} : Finset (Fin 3)))).IsCombinatorialManifold 1 := by
  rintro ⟨-, h⟩
  have hv : (Finsupp.single 1 1 : Fin 3 →₀ ℝ) ∈ (onFinsupp (𝕜 := ℝ)
      (omittingFaces Finset.univ ({0} : Finset (Fin 3)))).vertices :=
    (single_mem_vertices_onFinsupp _ 1).2 ⟨Finset.singleton_nonempty 1, Finset.subset_univ _, 0,
      Finset.mem_singleton_self 0, by decide⟩
  have hs : ((onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ ({0} : Finset (Fin 3)))).link
      {Finsupp.single 1 1}).IsCombinatorialSphere 0 := h _ hv
  rw [link_single_onFinsupp_omittingFaces _ _ (Finset.mem_univ 1)] at hs
  obtain ⟨e⟩ := hs
  have hsub : ∀ x ∈ (onFinsupp (𝕜 := ℝ) (omittingFaces ((Finset.univ : Finset (Fin 3)).erase 1)
      (({0} : Finset (Fin 3)).erase 1))).space, x = Finsupp.single 2 1 := by
    intro x hx
    obtain ⟨-, h1, hW, k, hk, hxk⟩ := (mem_space_onFinsupp_omittingFaces x).1 hx
    have hk0 : k = 0 := Finset.mem_singleton.1 (Finset.mem_of_mem_erase hk)
    rw [hk0] at hxk
    have hx1 : x 1 = 0 := hW 1 (Finset.notMem_erase 1 _)
    rw [coordSum_eq_sum (s := Finset.univ) fun i hi => absurd (Finset.mem_univ i) hi,
      Fin.sum_univ_three, hxk, hx1, zero_add, zero_add] at h1
    refine Finsupp.ext fun i => ?_
    fin_cases i
    · exact hxk.trans (by simp)
    · exact hx1.trans (by simp)
    · exact h1.trans (by simp)
  have p0 : (Finsupp.single 0 1 : Fin 2 →₀ ℝ) ∈ (stdSimplexBoundary 1).space :=
    (single_zero_mem_space_stdSimplex_and_boundary 0).2
  have p1 : (Finsupp.single 1 1 : Fin 2 →₀ ℝ) ∈ (stdSimplexBoundary 1).space :=
    (stdSimplexBoundary 1).subset_space
      ((image_single_mem_faces_onFinsupp _ {1}).2 ⟨Finset.singleton_nonempty 1, by decide⟩)
      (by simp)
  have h01 := (hsub _ (e.toEquiv.symm ⟨_, p0⟩).2).trans (hsub _ (e.toEquiv.symm ⟨_, p1⟩).2).symm
  have heq := e.toEquiv.symm.injective (Subtype.ext h01)
  exact absurd (single_one_injective (congrArg Subtype.val heq)) (by decide)

end Pieces

end Geometry.SimplicialComplex
