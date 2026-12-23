import Canon.Published3.PointConfiguration.BasisDependence
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Facets

/-!
# The dependence of a basis and a point

The proofs on the 3D index choose the dependence between a point and a finite set of affinely
independent points whose span contains it, and regard it as a function on the space.  The official
notion takes the coefficients from the barycentric coordinates for an affine basis.  The two agree
for the bases of the space, and for the bases of a subspace, which is the image of a space under an
injective affine map.

## Main results

* `Published3.Links.BasisDependence.basisDependence_image`: the two dependences for a basis that is
  carried into another space.
* `Published3.Links.BasisDependence.basisDependence_eq`: the two dependences for a basis of the
  space.
* `Published3.Links.BasisDependence.exists_affineBasis`: all the dependences of the proofs are of
  the first kind.
-/

open SpineCalculus.Regular Function

namespace Published3.Links.BasisDependence

variable {E F ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

open Classical in
/-- There is only one dependence between a basis and a point that has the coefficient `1` at the
point. -/
private theorem basisDependence_unique {A G : Finset E} (hG : IsBasisIn A G) {p : E} (hp : p ∈ A)
    (hpG : p ∉ G) {w : E → ℝ} (hw : IsDependence (insert p G) w) (hwp : w p = 1) :
    basisDependence G p = w := by
  obtain ⟨h1, h2⟩ := hG.basisDependence_spec hp hpG
  have hd := (h1.smul_sub_smul hw 1 1).restrict (Finset.subset_insert p G) fun q hq hqG => by
    rw [(Finset.mem_insert.1 hq).resolve_right hqG]
    simp [h2, hwp]
  have h0 := affineIndependent_iff_dependence.1 hG.indep _ hd
  rwa [one_smul, one_smul, sub_eq_zero] at h0

open Classical in
/-- **The dependence of a basis and a point**, carried into another space by an injective affine
map, is the one of the image of the basis and the image of the point, and it vanishes elsewhere. -/
theorem basisDependence_image [Fintype ι] (b : AffineBasis ι ℝ F) {x : F} (hx : x ∉ Set.range b)
    {φ : F →ᵃ[ℝ] E} (hφ : Injective φ) :
    basisDependence (Finset.univ.image fun i => φ (b i)) (φ x) =
      extend (fun o : Option ι => φ (o.elim x b)) (PointConfiguration.basisDependence b x) 0 := by
  have he : Injective fun o : Option ι => φ (o.elim x b) := hφ.comp fun o o' h => by
    rcases o with _ | i <;> rcases o' with _ | i'
    · rfl
    · exact absurd ⟨i', h.symm⟩ hx
    · exact absurd ⟨i, h⟩ hx
    · exact congrArg some (b.ind.injective h)
  have hsum : ∑ o, PointConfiguration.basisDependence b x o = 0 := by
    simp [Fintype.sum_option, PointConfiguration.basisDependence, b.sum_coord_apply_eq_one]
  have hsmul : ∑ o, PointConfiguration.basisDependence b x o • (o.elim x b : F) = 0 := by
    simp [Fintype.sum_option, PointConfiguration.basisDependence,
      b.linear_combination_coord_eq_self]
  have hins : insert (φ x) (Finset.univ.image fun i => φ (b i)) =
      Finset.univ.image fun o : Option ι => φ (o.elim x b) := by
    ext q
    simp [Option.exists, eq_comm]
  have hxG : φ x ∉ Finset.univ.image fun i => φ (b i) := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact hx ⟨i, hφ hi⟩
  have hrange : ((Finset.univ.image fun i => φ (b i) : Finset E) : Set E) = φ '' Set.range b := by
    rw [← Set.range_comp]
    simp [Function.comp_def]
  refine basisDependence_unique (A := insert (φ x) (Finset.univ.image fun i => φ (b i)))
    ⟨Finset.subset_insert _ _, ?_, ?_⟩ (Finset.mem_insert_self _ _) hxG ?_
    (he.extend_apply _ _ none)
  · refine (b.ind.map' φ hφ).range.mono ?_
    rw [hrange, ← Set.range_comp]
  · rw [Finset.coe_insert, affineSpan_insert_eq_affineSpan]
    rw [hrange, ← AffineSubspace.map_span, b.tot]
    exact ⟨x, AffineSubspace.mem_top ℝ F x, rfl⟩
  · rw [hins]
    refine ⟨fun q hq => extend_apply' _ _ _ fun ⟨o, ho⟩ =>
      hq (Finset.mem_image.2 ⟨o, Finset.mem_univ o, ho⟩), ?_, ?_⟩ <;>
      rw [Finset.sum_image he.injOn]
    · simp only [he.extend_apply]
      exact hsum
    · simp only [he.extend_apply]
      obtain ⟨l, v, hl⟩ : ∃ (l : F →ₗ[ℝ] E) (v : E), ∀ y, φ y = l y + v :=
        ⟨φ.linear, φ 0, congrFun φ.decomp⟩
      simp only [hl, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ← map_smul, ← map_sum]
      rw [hsum, hsmul, map_zero, zero_smul, add_zero]

open Classical in
/-- **The dependence of a basis** of the space **and a point** is the official one; it vanishes
elsewhere. -/
theorem basisDependence_eq [Fintype ι] (b : AffineBasis ι ℝ E) {x : E} (hx : x ∉ Set.range b) :
    basisDependence (Finset.univ.image b) x =
      extend (fun o : Option ι => o.elim x b) (PointConfiguration.basisDependence b x) 0 :=
  basisDependence_image b hx (φ := AffineMap.id ℝ E) injective_id

open Classical in
/-- The bases of the proofs are the images of affine bases under injective affine maps: the span of
a finite set `A` is the image of its direction under a translation. -/
theorem exists_affineBasis {A G : Finset E} (hG : IsBasisIn A G) {p : E} (hp : p ∈ A)
    (hpG : p ∉ G) :
    ∃ (b : AffineBasis G ℝ (vectorSpan ℝ (A : Set E))) (x : vectorSpan ℝ (A : Set E))
      (φ : vectorSpan ℝ (A : Set E) →ᵃ[ℝ] E), Injective φ ∧ x ∉ Set.range b ∧ φ x = p ∧
        Finset.univ.image (fun i => φ (b i)) = G := by
  let φ : vectorSpan ℝ (A : Set E) →ᵃ[ℝ] E :=
    (vectorSpan ℝ (A : Set E)).subtype.toAffineMap + AffineMap.const ℝ _ p
  have hφ : Injective φ := fun v w h => Subtype.ext (add_right_cancel h)
  let c (i : G) : vectorSpan ℝ (A : Set E) := ⟨i - p, vsub_mem_vectorSpan ℝ (hG.subset i.2) hp⟩
  have hc (i : G) : φ (c i) = i := sub_add_cancel _ _
  have himage : φ '' Set.range c = (G : Set E) := by
    rw [← Set.range_comp]
    simp [Function.comp_def, hc]
  have htop : affineSpan ℝ (Set.range c) = ⊤ := by
    refine top_le_iff.1 fun v _ => ?_
    have hv : φ v ∈ affineSpan ℝ (A : Set E) :=
      AffineSubspace.vadd_mem_of_mem_direction ((direction_affineSpan ℝ (A : Set E)).ge v.2)
        (subset_affineSpan ℝ _ hp)
    rw [← hG.span, ← himage, ← AffineSubspace.map_span] at hv
    obtain ⟨w, hw, hwv⟩ := hv
    exact hφ hwv ▸ hw
  have h0 : φ 0 = p := zero_add p
  refine ⟨⟨c, .of_comp φ (by simpa [Function.comp_def, hc] using hG.indep), htop⟩, 0, φ, hφ, ?_, h0,
    ?_⟩
  · rintro ⟨i, hi⟩
    exact hpG (((hc i).symm.trans (congrArg φ hi)).trans h0 ▸ i.2)
  · exact (congrArg (fun f => Finset.univ.image f) (funext hc)).trans (by simp)

end Published3.Links.BasisDependence
