/-
Subdivisions in the same space and subdivisions given by a homeomorphism.
-/
import Canon.Lemmas.DefectTQFT.PL.AffineImage
import Canon.Lemmas.PiecewiseLinear.StarFinite
import Canon.Lemmas.SimplicialComplex.LinearImage

/-!
# Subdivisions by a homeomorphism

A subdivision of a complex `K` may be given by a complex `K'` in another space and a homeomorphism
of the geometric realisations that is linear on the simplices of `K'` and carries each of them into
a simplex of `K`.  Up to this homeomorphism it is a subdivision of `K` in its own space.  The
complexes may be infinite.

## Main results

* `Geometry.SimplicialComplex.isSubdivisionOf_iff_subdivision`: the subdivisions of `K` in the same
  space are those whose homeomorphism is the identity.
* `Geometry.SimplicialComplex.Subdivision.exists_isSubdivisionOf`: the homeomorphism of a
  subdivision carries its complex to a subdivision in the same space.
-/

open Set

namespace Geometry.SimplicialComplex

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {K K' : SimplicialComplex ℝ E}

/-- A map of a space into a simplex is continuous as a map to the geometric realisation. -/
theorem continuous_into_simplex (K : SimplicialComplex ℝ E) {X : Type*} [TopologicalSpace X]
    {t : Finset E} (ht : t ∈ K.faces) {f : X → K.space}
    (hf : ∀ x, (f x : E) ∈ convexHull ℝ (t : Set E)) (hc : Continuous fun x => (f x : E)) :
    @Continuous _ _ _ K.weakTopology f := by
  have h := @Continuous.comp _ _ _ _ _ K.weakTopology _ _
    (continuous_iSup_rng (i := (⟨t, ht⟩ : K.faces)) continuous_coinduced_rng) (hc.subtype_mk hf)
  exact h

/-- The barycentre of a simplex is a point of it. -/
theorem barycentre_mem {s : Finset E} (hs : s.Nonempty) :
    (∀ i ∈ s, 0 < (s.card : ℝ)⁻¹) ∧ ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 ∧
      ∑ i ∈ s, (s.card : ℝ)⁻¹ • i ∈ convexHull ℝ (s : Set E) := by
  have h0 : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have h1 : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h0.ne']
  exact ⟨fun _ _ => inv_pos.2 h0, h1,
    Finset.mem_convexHull'.2 ⟨_, fun _ _ => (inv_pos.2 h0).le, h1, rfl⟩⟩

/-- A compact set of the geometric realisation contains the barycentres of finitely many
simplices. -/
theorem finite_of_isCompact {C : Set K.space} (hC : @IsCompact _ K.weakTopology C) :
    {s ∈ K.faces | ∃ x ∈ C, (x : E) = ∑ i ∈ s, (s.card : ℝ)⁻¹ • i}.Finite := by
  let _ : TopologicalSpace K.space := K.weakTopology
  set D := {s ∈ K.faces | ∃ x ∈ C, (x : E) = ∑ i ∈ s, (s.card : ℝ)⁻¹ • i}
  choose b hbC hb using fun s : D => s.2.2
  have hsub : ∀ (s : D) (t : Finset E), t ∈ K.faces → (b s : E) ∈ convexHull ℝ (t : Set E) →
      s.1 ⊆ t := fun s t ht h => by
    obtain ⟨h0, h1, -⟩ := barycentre_mem (K.nonempty_of_mem_faces s.2.1)
    exact subset_of_pos_weights s.2.1 ht h0 h1 (hb s ▸ h)
  have hmem : ∀ s : D, (b s : E) ∈ convexHull ℝ (s.1 : Set E) := fun s =>
    hb s ▸ (barycentre_mem (K.nonempty_of_mem_faces s.2.1)).2.2
  have hinj : Function.Injective b := fun s s' h => Subtype.ext
    ((hsub s _ s'.2.1 (h ▸ hmem s')).antisymm (hsub s' _ s.2.1 (h ▸ hmem s)))
  have hclosed : ∀ B ⊆ range b, IsClosed B := fun B hB => by
    refine isClosed_iSup_iff.2 fun t => isClosed_coinduced.2 (Finite.isClosed ?_)
    refine Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine (t.1.powerset.finite_toSet.image
      fun u : Finset E => ∑ i ∈ u, (u.card : ℝ)⁻¹ • i).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs⟩ := hB hx
    have hx' : (b s : E) = x := congrArg Subtype.val hs
    exact ⟨s.1, Finset.mem_coe.2 (Finset.mem_powerset.2 (hsub s _ t.2 (hx' ▸ x.2))),
      (hb s).symm.trans hx'⟩
  have hfin : (range b).Finite :=
    (hC.of_isClosed_subset (hclosed _ subset_rfl) (range_subset_iff.2 hbC)).finite
      (isDiscrete_iff_forall_mem_exists_isClosed.2 fun B hB =>
        ⟨B, hclosed B hB, inter_eq_left.2 hB⟩)
  have : Finite (range b) := hfin.to_subtype
  exact finite_coe_iff.1 (Finite.of_injective (rangeFactorization b)
    fun s s' h => hinj (congrArg Subtype.val h))

/-- A point of a simplex of `K` lies in a simplex of the finer complex `K'` inside this simplex. -/
theorem exists_finer_face (h : K'.space = K.space)
    (h1 : ∀ s ∈ K'.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E))
    {t : Finset E} (ht : t ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (t : Set E)) :
    ∃ s ∈ K'.faces, x ∈ convexHull ℝ (s : Set E) ∧
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  have pos : ∀ {L : SimplicialComplex ℝ E} {r : Finset E} {w : E → ℝ}, r ∈ L.faces →
      (∀ i ∈ r, 0 ≤ w i) → ∑ i ∈ r, w i = 1 → r.filter (fun i => 0 < w i) ∈ L.faces ∧
        ∑ i ∈ r.filter (fun i => 0 < w i), w i = 1 ∧
          ∑ i ∈ r.filter (fun i => 0 < w i), w i • i = ∑ i ∈ r, w i • i := by
    intro L r w hr h0 h1
    have hz : ∀ i ∈ r, w i ≠ 0 → 0 < w i := fun i hi h => (h0 i hi).lt_of_ne' h
    have hs1 : ∑ i ∈ r.filter (fun i => 0 < w i), w i = 1 :=
      (Finset.sum_filter_of_ne hz).trans h1
    exact ⟨L.down_closed hr (Finset.filter_subset _ _)
      (Finset.nonempty_of_sum_ne_zero (f := w) (hs1 ▸ one_ne_zero)), hs1,
      Finset.sum_filter_of_ne fun i hi h => hz i hi fun h0 => h (by rw [h0, zero_smul])⟩
  obtain ⟨r, hr, hxr⟩ := mem_space_iff.1 (h.ge (convexHull_subset_space ht hx))
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxr
  obtain ⟨hs, hs1, hsx⟩ := pos hr hw0 hw1
  set s := r.filter fun i => 0 < w i
  have hwpos : ∀ i ∈ s, 0 < w i := fun i hi => (Finset.mem_filter.1 hi).2
  refine ⟨s, hs, Finset.mem_convexHull'.2 ⟨w, fun i hi => (hwpos i hi).le, hs1, hsx.trans hwx⟩,
    convexHull_min (fun v hv => ?_) (convex_convexHull ℝ _)⟩
  obtain ⟨t', ht', hst'⟩ := h1 s hs
  choose! b hb0 hb1 hb using fun i (hi : i ∈ s) =>
    Finset.mem_convexHull'.1 (hst' (subset_convexHull ℝ _ (Finset.mem_coe.2 hi)))
  -- the weights of the point at the vertices of `t'`
  let c : E → ℝ := fun j => ∑ i ∈ s, w i * b i j
  have hc0 : ∀ j ∈ t', 0 ≤ c j := fun j hj =>
    Finset.sum_nonneg fun i hi => mul_nonneg (hwpos i hi).le (hb0 i hi j hj)
  have hc1 : ∑ j ∈ t', c j = 1 := by
    rw [Finset.sum_comm, ← hs1]
    exact Finset.sum_congr rfl fun i hi => by rw [← Finset.mul_sum, hb1 i hi, mul_one]
  have hcx : ∑ j ∈ t', c j • j = x := by
    simp only [c, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm, ← hwx, ← hsx]
    exact Finset.sum_congr rfl fun i hi => by rw [← Finset.smul_sum, hb i hi]
  obtain ⟨hu, hu1, hux⟩ := pos ht' hc0 hc1
  have hut := subset_of_pos_weights hu ht (fun j hj => (Finset.mem_filter.1 hj).2) hu1
    (by rwa [hux, hcx])
  have hv' : v ∈ s := hv
  rw [← hb v hv', ← (pos ht' (hb0 v hv') (hb1 v hv')).2.2]
  refine (convex_convexHull ℝ _).sum_mem (fun j hj => (Finset.mem_filter.1 hj).2.le)
    (pos ht' (hb0 v hv') (hb1 v hv')).2.1 fun j hj => subset_convexHull ℝ _ (hut ?_)
  obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
  exact Finset.mem_filter.2 ⟨hj, (mul_pos (hwpos v hv') hj').trans_le
    (Finset.single_le_sum (f := fun i => w i * b i j)
      (fun i hi => mul_nonneg (hwpos i hi).le (hb0 i hi j hj)) hv')⟩

/-- If the simplices of `K'` lie in simplices of `K` and the realisations have the same points, then
the identity is continuous from the realisation of `K'`. -/
theorem continuous_setCongr (h : K'.space = K.space)
    (h1 : ∀ s ∈ K'.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    @Continuous _ _ K'.weakTopology K.weakTopology (Equiv.setCongr h) := by
  refine continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2 ?_
  obtain ⟨t, ht, hst⟩ := h1 s.1 s.2
  exact K.continuous_into_simplex ht (fun x => hst x.2) continuous_subtype_val

/-- The identity is continuous from the realisation of `K` to the realisation of a subdivision. -/
theorem IsSubdivisionOf.continuous_setCongr_symm (h : K'.IsSubdivisionOf K) :
    @Continuous _ _ K.weakTopology K'.weakTopology (Equiv.setCongr h.1).symm := by
  refine continuous_iSup_dom.2 fun t => continuous_coinduced_dom.2 ?_
  let F := {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t.1 : Set E)}
  have : Finite F := (h.2.2 t.1 t.2).to_subtype
  refine @LocallyFinite.continuous F _ _ _ K'.weakTopology
    (fun s => {x : convexHull ℝ (t.1 : Set E) | (x : E) ∈ convexHull ℝ (s.1 : Set E)}) _
    (locallyFinite_of_finite _) (eq_univ_of_forall fun x => ?_)
    (fun s => (s.1.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val) fun s => ?_
  · obtain ⟨s, hs, hxs, hst⟩ := exists_finer_face h.1 h.2.1 t.2 x.2
    exact mem_iUnion.2 ⟨⟨s, hs, hst⟩, hxs⟩
  · refine (@continuousOn_iff_continuous_domRestrict _ _ _ K'.weakTopology _ _).2
      (K'.continuous_into_simplex s.2.1 (fun x => x.2) ?_)
    exact (continuous_subtype_val (p := (· ∈ convexHull ℝ (t.1 : Set E)))).comp
      continuous_subtype_val

/-- **The subdivisions of a complex in its own space are the subdivisions by the identity.** -/
theorem isSubdivisionOf_iff_subdivision :
    K'.IsSubdivisionOf K ↔
      ∃ S : K.Subdivision E, S.complex = K' ∧ ∀ x, (S.toHomeomorph x : E) = x := by
  constructor
  · intro h
    refine ⟨⟨K', @Homeomorph.mk _ _ K'.weakTopology K.weakTopology (Equiv.setCongr h.1)
      (continuous_setCongr h.1 h.2.1) h.continuous_setCongr_symm, fun s hs => ?_⟩, rfl,
        fun _ => rfl⟩
    obtain ⟨t, ht, hst⟩ := h.2.1 s hs
    exact ⟨t, ht, AffineMap.id ℝ E, fun x hx => ⟨rfl, hst hx⟩⟩
  · rintro ⟨S, rfl, hS⟩
    let _ : TopologicalSpace S.complex.space := S.complex.weakTopology
    let _ : TopologicalSpace K.space := K.weakTopology
    have hS' : ∀ x, (S.toHomeomorph.symm x : E) = x := fun x => by
      rw [← hS, S.toHomeomorph.apply_symm_apply]
    refine ⟨Subset.antisymm (fun x hx => ?_) fun x hx => ?_, fun s hs => ?_, fun t ht => ?_⟩
    · have h := (S.toHomeomorph ⟨x, hx⟩).2
      rwa [hS] at h
    · have h := (S.toHomeomorph.symm ⟨x, hx⟩).2
      rwa [hS'] at h
    · obtain ⟨t, ht, a, ha⟩ := S.exists_affineMap s hs
      refine ⟨t, ht, fun x hx => ?_⟩
      have h := ha ⟨x, convexHull_subset_space hs hx⟩ hx
      rw [← h.1, hS] at h
      exact h.2
    · have hc : Continuous fun x : convexHull ℝ (t : Set E) =>
          (⟨x, convexHull_subset_space ht x.2⟩ : K.space) :=
        K.continuous_into_simplex ht (fun x => x.2) continuous_subtype_val
      have : CompactSpace (convexHull ℝ (t : Set E)) :=
        isCompact_iff_compactSpace.1 (t.finite_toSet.isCompact_convexHull ℝ)
      refine (finite_of_isCompact
        (isCompact_range (S.toHomeomorph.symm.continuous.comp hc))).subset fun s hs => ?_
      have hb := (barycentre_mem (S.complex.nonempty_of_mem_faces hs.1)).2.2
      exact ⟨hs.1, _, mem_range_self ⟨_, hs.2 hb⟩, hS' _⟩

/-- **Every subdivision is one in the same space, up to its homeomorphism.**  The homeomorphism `s`
of a subdivision `K'` of `K` is an isomorphism of `K'` with a complex that subdivides `K` in the
space of `K`: the simplices of this complex are spanned by the images of the vertices of the
simplices of `K'`. -/
theorem Subdivision.exists_isSubdivisionOf (S : K.Subdivision E') :
    ∃ (K' : SimplicialComplex ℝ E) (f : E' → E), K'.IsSubdivisionOf K ∧
      (∀ x, (S.toHomeomorph x : E) = f x) ∧
        K'.faces = {t : Finset E | ∃ s ∈ S.complex.faces, (t : Set E) = f '' s} := by
  classical
  let _ : TopologicalSpace S.complex.space := S.complex.weakTopology
  let _ : TopologicalSpace K.space := K.weakTopology
  let f : E' → E := fun y => if h : y ∈ S.complex.space then S.toHomeomorph ⟨y, h⟩ else 0
  have hf : ∀ x : S.complex.space, (S.toHomeomorph x : E) = f x := fun x => by
    simp only [f]
    rw [dif_pos x.2]
  have hinj : InjOn f S.complex.space := fun y hy z hz hyz => by
    have h := (hf ⟨y, hy⟩).trans (hyz.trans (hf ⟨z, hz⟩).symm)
    exact congrArg Subtype.val (S.toHomeomorph.injective (Subtype.ext h))
  choose! t ht a ha using S.exists_affineMap
  have hfa : ∀ s ∈ S.complex.faces, ∀ y ∈ convexHull ℝ (s : Set E'), f y = a s y ∧
      a s y ∈ convexHull ℝ (t s : Set E) := fun s hs y hy => by
    have h := ha s hs ⟨y, convexHull_subset_space hs hy⟩ hy
    exact ⟨(hf _).symm.trans h.1, h.2⟩
  have haff : ∀ s ∈ S.complex.faces, ∀ w : E' → ℝ, (∀ v ∈ s, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
      f (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • f v := fun s hs w hw hw1 => by
    rw [(hfa s hs _ (Finset.mem_convexHull'.2 ⟨w, hw, hw1, rfl⟩)).1]
    have e := Finset.map_affineCombination s _root_.id w hw1 (a s)
    rw [s.affineCombination_eq_linear_combination _ _ hw1,
      s.affineCombination_eq_linear_combination _ _ hw1] at e
    refine e.trans (Finset.sum_congr rfl fun v hv => ?_)
    rw [(hfa s hs v (subset_convexHull ℝ _ hv)).1]
    rfl
  set A := S.complex.imageOfAffineOnFaces f hinj haff with hA
  have hsp : A.space = K.space := by
    rw [hA, space_imageOfAffineOnFaces]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hf ⟨y, hy⟩ ▸ (S.toHomeomorph ⟨y, hy⟩).2
    · intro hz
      obtain ⟨y, hy⟩ := S.toHomeomorph.surjective ⟨z, hz⟩
      exact ⟨y, y.2, (hf y).symm.trans (congrArg Subtype.val hy)⟩
  have hAK : ∀ u ∈ A.faces, ∃ t ∈ K.faces, convexHull ℝ (u : Set E) ⊆ convexHull ℝ (t : Set E) := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨t s, ht s hs, convexHull_min ?_ (convex_convexHull ℝ _)⟩
    rw [Finset.coe_image]
    rintro _ ⟨v, hv, rfl⟩
    have h := hfa s hs v (subset_convexHull ℝ _ hv)
    exact h.1 ▸ h.2
  refine ⟨A, f, isSubdivisionOf_iff_subdivision.2 ⟨⟨A, @Homeomorph.mk _ _ A.weakTopology
    K.weakTopology (Equiv.setCongr hsp) (continuous_setCongr hsp hAK) ?_, fun u hu => ?_⟩, rfl,
      fun _ => rfl⟩, hf, ?_⟩
  · have hmem : ∀ s ∈ S.complex.faces, ∀ y ∈ convexHull ℝ (s : Set E'),
        a s y ∈ convexHull ℝ ((s.image f : Finset E) : Set E) := fun s hs y hy => by
      obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
      rw [← (hfa s hs _ hy).1, haff s hs w hw hw1]
      exact (convex_convexHull ℝ _).sum_mem hw hw1 fun v hv =>
        subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem f hv))
    have hF : @Continuous _ _ S.complex.weakTopology A.weakTopology
        fun y => (Equiv.setCongr hsp).symm (S.toHomeomorph y) := by
      refine continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2 ?_
      have h : ∀ x : convexHull ℝ (s.1 : Set E'),
          (S.toHomeomorph ⟨x, convexHull_subset_space s.2 x.2⟩ : E) = a s.1 x := fun x =>
        (hf _).trans (hfa s.1 s.2 x x.2).1
      refine A.continuous_into_simplex (t := s.1.image f) ⟨s.1, s.2, rfl⟩
        (fun x => (h x).symm ▸ hmem s.1 s.2 x x.2) ?_
      exact ((a s.1).continuousOn_convexHull_finset s.1).domRestrict.congr fun x => (h x).symm
    have hc := @Continuous.comp _ _ _ _ _ A.weakTopology _ _ hF S.toHomeomorph.symm.continuous
    exact @Continuous.congr _ _ _ A.weakTopology _ _ hc fun x =>
      congrArg (Equiv.setCongr hsp).symm (S.toHomeomorph.apply_symm_apply x)
  · obtain ⟨t, ht, hut⟩ := hAK u hu
    exact ⟨t, ht, AffineMap.id ℝ E, fun x hx => ⟨rfl, hut hx⟩⟩
  · ext u
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, Finset.coe_image⟩
    · rintro ⟨s, hs, hu⟩
      exact ⟨s, hs, Finset.coe_injective (Finset.coe_image.trans hu.symm)⟩

end Geometry.SimplicialComplex
