import Canon.Lemmas.Links3.Proofs.NormalSurface.CellFamily
import Canon.Published3.Convex.FaceChain
import Canon.Published3.Polytope.DoubleDescription

/-!
# Polytopes with their corners

The proofs about crushing give a polytope by affine forms and by its corners with the forms that
vanish at each. When no corner lies in the convex hull of the others, this is a double description
of the polytope in which every set of forms of a corner consists of the forms common to some
corners. The corners of a face are then its vertices and the centre of a face is their mean.

* `isCornerModel_iff`: the comparison with the double description.
* `extremePoints_face`, `image_faceCorners`: the corners of a face.
* `faceCentre_eq`: the centre of a face.
* `exists_isCornerModel_not_convexIndependent`: a corner that is not a vertex.
-/

open Set Function NormalSurfaces

namespace Published3.Links.CornerModel

section Hull

variable {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℝ V] {v : J → V}

/-- The points of the convex hull of finitely many points are their means. -/
theorem mem_convexHull_range_iff {x : V} :
    x ∈ convexHull ℝ (range v) ↔ ∃ w ∈ stdSimplex ℝ J, ∑ j, w j • v j = x := by
  classical
  have h := (Fintype.linearCombination ℝ v).image_convexHull (range fun j : J => Pi.single j 1)
  rw [convexHull_rangle_single_eq_stdSimplex, ← range_comp] at h
  have h1 : (⇑(Fintype.linearCombination ℝ v) ∘ fun j : J => Pi.single j (1 : ℝ)) = v := by
    ext j
    simp
  rw [h1] at h
  rw [← h]
  simp [Fintype.linearCombination_apply]

/-- The vertices of the convex hull of finitely many convexly independent points. -/
theorem extremePoints_convexHull_range (hv : ConvexIndependent ℝ v) :
    (convexHull ℝ (range v)).extremePoints ℝ = range v := by
  classical
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨j, rfl⟩
  refine ⟨subset_convexHull ℝ _ ⟨j, rfl⟩, fun x hx y hy hxy => ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_convexHull_range_iff.1 hx
  obtain ⟨q, hq, rfl⟩ := mem_convexHull_range_iff.1 hy
  obtain ⟨a, b, ha, hb, hab, hj⟩ := hxy
  have hw := convex_stdSimplex ℝ J hp hq ha.le hb.le hab
  set w : J → ℝ := a • p + b • q with hwd
  have hwj : w j • v j + ∑ k ∈ Finset.univ.erase j, w k • v k = v j := by
    rw [Finset.add_sum_erase _ (fun k => w k • v k) (Finset.mem_univ j)]
    simpa [hwd, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum] using hj
  have hsum : w j + ∑ k ∈ Finset.univ.erase j, w k = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ j), hw.2]
  have h1 : w j = 1 := by
    by_contra hne
    have hlt : 1 - w j ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hpos : 0 ≤ 1 - w j := by
      rw [← hsum, add_sub_cancel_left]
      exact Finset.sum_nonneg fun k _ => hw.1 k
    refine hv {j}ᶜ j ?_ rfl
    have hv' : v j = ∑ k ∈ Finset.univ.erase j, (w k / (1 - w j)) • v k := by
      rw [← smul_right_inj hlt, Finset.smul_sum, sub_smul, one_smul, sub_eq_iff_eq_add']
      conv_lhs => rw [← hwj]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_div_cancel₀ _ hlt]
    rw [hv']
    refine (convex_convexHull ℝ _).sum_mem (fun k _ => div_nonneg (hw.1 k) hpos) ?_ fun k hk =>
      subset_convexHull ℝ _ ⟨k, Finset.ne_of_mem_erase hk, rfl⟩
    rw [← Finset.sum_div, div_eq_one_iff_eq hlt]
    linarith
  have h0 (k : J) (hk : k ≠ j) : p k = 0 := by
    have hk0 : w k = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hw.1 k).1
      (by linarith : ∑ k ∈ Finset.univ.erase j, w k = 0) k
        (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
    have h2 := mul_nonneg ha.le (hp.1 k)
    have h3 := mul_nonneg hb.le (hq.1 k)
    have h4 : a * p k + b * q k = 0 := hk0
    exact (mul_eq_zero.1 (by linarith)).resolve_left ha.ne'
  have hpj : p j = 1 := by
    rw [← hp.2, Finset.sum_eq_single j (fun k _ hk => h0 k hk) (by simp)]
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [h0 k hk, zero_smul]) (by simp), hpj, one_smul]

end Hull

section Faces

variable {I J V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [Fintype I] [DecidableEq I] [Fintype J]
  {T : J → Finset I} {H : I → V → ℝ} {W : Set V} {v : J → V} (hv : ConvexIndependent ℝ v)

include hv

/-- **Corners of a face.** They are the vertices of the face on which some forms vanish. -/
theorem extremePoints_face (h : IsCornerModel T H W v) (S : Finset I) :
    {y | (y ∈ W ∧ ∀ i, 0 ≤ H i y) ∧ ∀ i ∈ S, H i y = 0}.extremePoints ℝ =
      v '' (faceCorners T S : Set J) := by
  rw [CellFamily.face_eq_convexHull h, image_eq_range]
  exact extremePoints_convexHull_range (hv.comp_embedding (Function.Embedding.subtype _))

/-- **Corners of a face.** They are the official vertices of the face. -/
theorem image_faceCorners {A : AffineSubspace ℝ V} {ℓ : I → V →ᵃ[ℝ] ℝ}
    (h : IsCornerModel T (fun i => ⇑(ℓ i)) A v) (S : Finset I) :
    v '' (faceCorners T S : Set J) = faceVertices A ℓ S :=
  (extremePoints_face hv h S).symm

/-- **Centre of a face.** It is the mean of the vertices of the face. -/
theorem faceCentre_eq (h : IsCornerModel T H W v) (S : Finset I) :
    faceCentre T v S =
      polytopeCentre {y | (y ∈ W ∧ ∀ i, 0 ≤ H i y) ∧ ∀ i ∈ S, H i y = 0} := by
  rw [polytopeCentre, extremePoints_face hv h, ncard_image_of_injective _ hv.injective,
    ncard_coe_finset, finsum_mem_image hv.injective.injOn, finsum_mem_coe_finset, Finset.smul_sum]
  rfl

/-- **Polytopes with their corners.** When no corner lies in the convex hull of the others, they are
double descriptions in which every set of forms of a corner is the set of the forms common to the
corners that have it. -/
theorem isCornerModel_iff : IsCornerModel T H W v ↔
    (∃ (A : AffineSubspace ℝ V) (ℓ : I → V →ᵃ[ℝ] ℝ), (A : Set V) = W ∧ (∀ i, ⇑(ℓ i) = H i) ∧
      IsDoubleDescription A ℓ v fun j => (T j : Set I)) ∧
    ∀ j, ∀ S ⊆ T j, ∀ i ∉ S, ∃ j', S ⊆ T j' ∧ i ∉ T j' := by
  constructor
  · intro h
    let A : AffineSubspace ℝ V :=
      { carrier := W
        smul_vsub_vadd_mem' := fun c p q r hp hq hr => by
          have h1 := h.line_mem _ (h.line_mem r hr p hp (2 * c)) _ (h.line_mem r hr q hq (-2 * c))
            (1 / 2)
          convert h1 using 1
          simp only [vsub_eq_sub, vadd_eq_add]
          module }
    let ℓ (i : I) : V →ᵃ[ℝ] ℝ :=
      { toFun := H i
        linear := (h.affine i).linearPart
        map_vadd' := fun y z => by
          have h1 := (h.affine i).linearPart.map_add z y
          simp only [IsAffineForm.linearPart, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
          simp only [vadd_eq_add]
          linarith }
    refine ⟨⟨A, ℓ, rfl, fun i => rfl, ?_, hv, fun i j => ?_⟩, h.pattern⟩
    · have h1 := CellFamily.face_eq_convexHull h ∅
      rw [← image_univ, ← Finset.coe_univ]
      convert h1.symm using 2
      · simp [faceCorners]
      · ext y
        exact ⟨fun hy => ⟨hy, by simp⟩, fun hy => hy.1⟩
    · refine ⟨h.corner_zero j i, fun h0 => by_contra fun hi => (h.corner_pos j i hi).ne' h0⟩
  · rintro ⟨⟨A, ℓ, rfl, hℓ, hd⟩, hT⟩
    obtain rfl : (fun i => ⇑(ℓ i)) = H := funext hℓ
    have hmem (j : J) : v j ∈ solutionSet A ℓ :=
      hd.convexHull_range ▸ subset_convexHull ℝ _ ⟨j, rfl⟩
    have haff (i : I) : IsAffineForm (ℓ i) := fun y z r =>
      Convex.combo_affine_apply (sub_add_cancel 1 r)
    have hcpt : IsCompact (solutionSet A ℓ) :=
      hd.convexHull_range ▸ (finite_range v).isCompact_convexHull ℝ
    refine ⟨haff, fun y hy z hz r => ?_, hcpt, fun j => (hmem j).1,
      fun j i hi => (hd.mem_iff i j).1 hi, fun j i hi => ((hmem j).2 i).lt_of_ne fun h0 =>
        hi ((hd.mem_iff i j).2 h0.symm), fun y hy hy0 => ?_, hT⟩
    · have := AffineMap.lineMap_mem r hy hz
      rwa [AffineMap.lineMap_apply_module] at this
    · have hyP : y ∈ convexHull ℝ (range v) := hd.convexHull_range ▸ ⟨hy, hy0⟩
      obtain ⟨w, hw, rfl⟩ := mem_convexHull_range_iff.1 hyP
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.2.trans_ne one_ne_zero)
      refine ⟨k, fun i hi => (hd.mem_iff i k).2 ?_⟩
      rw [(haff i).map_sum _ hw.2, Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hw.1 j) ((hmem j).2 i)] at hi
      exact (mul_eq_zero.1 (hi k (Finset.mem_univ k))).resolve_left hk

end Faces

/-- A corner model may have a corner that is not a vertex: the midpoint of an interval. -/
theorem exists_isCornerModel_not_convexIndependent :
    ∃ (T : Fin 3 → Finset (Fin 2)) (H : Fin 2 → ℝ → ℝ) (v : Fin 3 → ℝ),
      IsCornerModel T H univ v ∧ ¬ ConvexIndependent ℝ v := by
  refine ⟨![{0}, {1}, ∅], ![fun x => x, fun x => 1 - x], ![0, 1, 1 / 2],
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => ?_⟩
  · intro i
    fin_cases i <;> intro y z r <;> simp
    ring
  · exact fun _ _ _ _ _ => mem_univ _
  · convert isCompact_Icc (a := (0 : ℝ)) (b := 1) using 1
    ext x
    simp [Fin.forall_fin_two]
  · exact fun _ => mem_univ _
  · simp [Fin.forall_fin_succ]
  · intro j i hi
    fin_cases j <;> fin_cases i <;> simp at hi ⊢
    norm_num
  · intro y _ _
    by_cases h0 : y = 0
    · exact ⟨0, by simp [Fin.forall_fin_two, h0]⟩
    by_cases h1 : 1 - y = 0
    · exact ⟨1, by simp [Fin.forall_fin_two, h0]⟩
    · exact ⟨2, by simp [Fin.forall_fin_two, h0, h1]⟩
  · decide
  · have h1 := h {0, 1} 2 (by
      rw [image_pair, convexHull_pair]
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩)
    simp at h1

end Published3.Links.CornerModel
