import Canon.Lemmas.Knot.ClosedBraidMeridianSphere
import Canon.Published3.Topology.FlatChart

/-!
# Flat charts of a curve in a 3-manifold: two versions that agree

A proof in the library has charts of a pair `(X, B)` with values in `ℂ × ℝ` that carry `B` onto the
axis `z = 0`, defined on the domain alone and onto all of `ℂ × ℝ`.  They are the official flat
charts of `B`, as a curve in a 3-manifold, whose image is all of `ℝ³`, in the coordinates
`(z, t) ↦ (t, re z, im z)`.  The transport along an open embedding is the same for both.

## Main definitions and results

In the namespace `Published3.Links.FlatChart`:

* `toBranched Φ h`: the chart of the proof given by an official flat chart `Φ` onto `ℝ³`.
* `exists_toBranched_eq`: every chart of the proof is of this form.
* `toBranched_map`: the two versions of the transport along an open embedding agree.
-/

open Set Topology

noncomputable section

namespace Published3.Links.FlatChart

/-- The coordinates `(t, re z, im z)` of a point `(z, t)` of `ℂ × ℝ`. -/
def coordinates : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.2, p.1.re, p.1.im]
  invFun y := (⟨y 1, y 2⟩, y 0)
  left_inv p := by simp
  right_inv y := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun :=
    have h : Continuous fun y : EuclideanSpace ℝ (Fin 3) => (y 1, y 2) := by fun_prop
    (Complex.equivRealProdCLM.symm.continuous.comp h).prodMk (by fun_prop)

/-- The points of the axis `z = 0` are those that the coordinates send to the line of the first
coordinate. -/
theorem coordinates_symm_fst_eq_zero_iff (y : EuclideanSpace ℝ (Fin 3)) :
    (coordinates.symm y).1 = 0 ↔ y ∈ TopManifold.coordPlane 3 1 := by
  change (⟨y 1, y 2⟩ : ℂ) = 0 ↔ _
  rw [Complex.ext_iff]
  simp [TopManifold.coordPlane, Fin.forall_fin_succ]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {B : Set X}

/-- A point of the domain of an official flat chart lies in `B` exactly when its image lies in the
plane. -/
theorem mem_iff {n k : ℕ} (Φ : FlatChart n k B) {x : X} (hx : x ∈ Φ.source) :
    x ∈ B ↔ Φ.toFun x ∈ TopManifold.coordPlane n k := by
  have h := Φ.toOpenPartialHomeomorph.injOn.mem_image_iff (inter_subset_left (t := B)) hx
  rw [← and_iff_right (a := x ∈ Φ.source) (b := x ∈ B) hx, ← mem_inter_iff, ← h]
  refine (Set.ext_iff.1 Φ.isFlatChart _).trans ?_
  exact and_iff_right (Φ.map_source' hx)

/-- The chart of the proof given by an official flat chart whose image is all of `ℝ³`. -/
def toBranched (Φ : FlatChart 3 1 B) (h : Φ.target = univ) : BranchedCover.FlatChart X B where
  source := Φ.source
  isOpen_source := Φ.open_source
  toHomeomorph := Φ.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr h).trans ((Homeomorph.Set.univ _).trans coordinates.symm))
  mem_iff x := (mem_iff Φ x.2).trans (coordinates_symm_fst_eq_zero_iff (Φ.toFun x)).symm

/-- Two charts of the proof are equal when they have the same domain and the same values. -/
theorem ext {c d : BranchedCover.FlatChart X B} (hs : c.source = d.source)
    (h : ∀ x (hc : x ∈ c.source) (hd : x ∈ d.source),
      c.toHomeomorph ⟨x, hc⟩ = d.toHomeomorph ⟨x, hd⟩) : c = d := by
  obtain ⟨s, hs', φ, hφ⟩ := c
  obtain ⟨t, ht', ψ, hψ⟩ := d
  obtain rfl : s = t := hs
  obtain rfl : φ = ψ := Homeomorph.ext fun x => h x x.2 x.2
  rfl

/-- The two versions of the transport of a flat chart along an open embedding agree. -/
theorem toBranched_map (Φ : FlatChart 3 1 B) (h : Φ.target = univ) {f : X → Y}
    (hf : IsOpenEmbedding f) :
    toBranched (Φ.map hf) h = (toBranched Φ h).image hf := by
  refine ext rfl ?_
  rintro _ ⟨x, hx, rfl⟩ hd
  have h₁ : (hf.isEmbedding.homeomorphImage Φ.source).symm ⟨f x, hd⟩ = ⟨x, hx⟩ :=
    (hf.isEmbedding.homeomorphImage Φ.source).symm_apply_apply ⟨x, hx⟩
  have h₂ := Φ.toOpenPartialHomeomorph.lift_openEmbedding_apply hf (x := x)
  exact (congrArg coordinates.symm h₂).trans (congrArg (toBranched Φ h).toHomeomorph h₁.symm)

/-- Every chart of the proof is given by an official flat chart. -/
theorem exists_toBranched_eq (c : BranchedCover.FlatChart X B) :
    ∃ (Φ : FlatChart 3 1 B) (h : Φ.target = univ), toBranched Φ h = c := by
  have hv := c.isOpen_source.isOpenEmbedding_subtypeVal
  let e := (c.toHomeomorph.trans coordinates).toOpenPartialHomeomorph.lift_openEmbedding hv
  have he (x : c.source) : e x = coordinates (c.toHomeomorph x) :=
    OpenPartialHomeomorph.lift_openEmbedding_apply _ hv
  have hB (x : c.source) : (x : X) ∈ B ↔ e x ∈ TopManifold.coordPlane 3 1 := by
    rw [c.mem_iff, ← coordinates_symm_fst_eq_zero_iff, he, Homeomorph.symm_apply_apply]
  have hs : e.source = c.source := (image_univ (f := Subtype.val)).trans Subtype.range_coe
  refine ⟨⟨e, ?_⟩, rfl, ext hs fun x _ hx => ?_⟩
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨_, ⟨⟨x, _, rfl⟩, hx⟩, rfl⟩
      exact ⟨mem_univ _, (hB x).1 hx⟩
    · have hy' : e (c.toHomeomorph.symm (coordinates.symm y)) = y := by simp [he]
      exact ⟨_, ⟨mem_image_of_mem _ (mem_univ _), (hB _).2 (hy'.symm ▸ hy.2)⟩, hy'⟩
  · exact (congrArg coordinates.symm (he ⟨x, hx⟩)).trans (coordinates.symm_apply_apply _)

end Published3.Links.FlatChart
