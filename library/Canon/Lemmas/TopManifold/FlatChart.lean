/-
Submanifold charts: transport along open embeddings and homeomorphisms, slices of products,
bicollared subsets.
-/
import Canon.TopManifold.Submanifold
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Constructing submanifold charts

Lemmas producing the submanifold charts of `Canon.TopManifold.Submanifold`.

* `TopManifold.exists_chart_of_isOpenEmbedding`: a chart of `M` adapted to the preimage of a set
  under an open embedding `f : M → N` gives a chart of `N` adapted to the set.
* `TopManifold.HasFlatChartAt.of_isOpenEmbedding`, `TopManifold.HasFlatChartAt.image_homeomorph`,
  `TopManifold.IsSubmanifold.image_homeomorph`, `TopManifold.IsProperSubmanifold.image_homeomorph`:
  the notions are invariant under homeomorphisms of the ambient space.
* `TopManifold.hasFlatChartAt_prod_singleton`, `TopManifold.isProperSubmanifold_prod_singleton`:
  a slice `Y × {p}` of a product is a proper submanifold.
* `TopManifold.hasFlatChartAt_of_bicollar`, `TopManifold.isProperSubmanifold_of_bicollar`: a
  bicollared subset is locally flat.
-/

open Set Topology

namespace TopManifold

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Transport of an adapted chart along an open embedding `f : M → N`: a chart `Φ` of `M` at `x`
which carries the preimage of `S` onto the slice of its image by a set `T` yields a chart of `N`
at `f x`, with the same value at that point and the same image, which carries `S` onto the slice
by `T`. -/
theorem exists_chart_of_isOpenEmbedding {H : Type*} [TopologicalSpace H] {f : M → N}
    (hf : IsOpenEmbedding f) {S : Set N} {x : M} {T : Set H} (Φ : OpenPartialHomeomorph M H)
    (hx : x ∈ Φ.source) (hΦ : Φ '' (Φ.source ∩ f ⁻¹' S) = Φ.target ∩ T) :
    ∃ Φ' : OpenPartialHomeomorph N H, f x ∈ Φ'.source ∧ Φ' (f x) = Φ x ∧ Φ'.target = Φ.target ∧
      Φ' '' (Φ'.source ∩ S) = Φ'.target ∩ T := by
  have : Nonempty M := ⟨x⟩
  let e := hf.toOpenPartialHomeomorph f
  have he : ∀ y, e.symm (f y) = y := fun y => by
    have := e.left_inv (x := y) (by simp [e])
    simpa [e] using this
  have hsource : ∀ z, z ∈ (e.symm.trans Φ).source ↔ ∃ w, w ∈ Φ.source ∧ f w = z := by
    intro z
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
      mem_preimage]
    constructor
    · rintro ⟨hz1, hz2⟩
      have : z ∈ range f := by simpa [e] using hz1
      obtain ⟨w, rfl⟩ := this
      rw [he] at hz2
      exact ⟨w, hz2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨by simp [e], ?_⟩
      rw [he]
      exact hw
  have htarget : (e.symm.trans Φ).target = Φ.target := by
    simp [e]
  refine ⟨e.symm.trans Φ, (hsource _).2 ⟨x, hx, rfl⟩, by simp [he], htarget, ?_⟩
  rw [htarget, ← hΦ]
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hzS⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (hsource z).1 hz
    exact ⟨w, ⟨hw, hzS⟩, by simp [he]⟩
  · rintro ⟨w, ⟨hw, hwS⟩, rfl⟩
    exact ⟨f w, ⟨(hsource _).2 ⟨w, hw, rfl⟩, hwS⟩, by simp [he]⟩

/-- A flat chart of the preimage of a set under an open embedding gives a flat chart of the set
at the image point. -/
theorem HasFlatChartAt.of_isOpenEmbedding {n k : ℕ} {f : M → N} (hf : IsOpenEmbedding f)
    {S : Set N} {x : M} (h : HasFlatChartAt n k (f ⁻¹' S) x) : HasFlatChartAt n k S (f x) := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  obtain ⟨Φ', hx', -, -, hΦ'⟩ := exists_chart_of_isOpenEmbedding hf Φ hx hΦ
  exact ⟨Φ', hx', hΦ'⟩

/-- A boundary chart of the preimage of a set under an open embedding gives a boundary chart of
the set at the image point. -/
theorem HasBoundaryChartAt.of_isOpenEmbedding {n k : ℕ} [NeZero n] {f : M → N}
    (hf : IsOpenEmbedding f) {S : Set N} {x : M} (h : HasBoundaryChartAt n k (f ⁻¹' S) x) :
    HasBoundaryChartAt n k S (f x) := by
  obtain ⟨hk, Φ, hx, h0, hΦ⟩ := h
  obtain ⟨Φ', hx', hval, -, hΦ'⟩ := exists_chart_of_isOpenEmbedding hf Φ hx hΦ
  exact ⟨hk, Φ', hx', by rw [hval]; exact h0, hΦ'⟩

/-- An interior boundary chart of the preimage of a set under an open embedding gives an interior
boundary chart of the set at the image point. -/
theorem HasInteriorBoundaryChartAt.of_isOpenEmbedding {n k : ℕ} [NeZero n] {f : M → N}
    (hf : IsOpenEmbedding f) {S : Set N} {x : M}
    (h : HasInteriorBoundaryChartAt n k (f ⁻¹' S) x) :
    HasInteriorBoundaryChartAt n k S (f x) := by
  obtain ⟨hk, Φ, hx, h0, hΦ⟩ := h
  obtain ⟨Φ', hx', hval, -, hΦ'⟩ := exists_chart_of_isOpenEmbedding hf Φ hx hΦ
  exact ⟨hk, Φ', hx', by rw [hval]; exact h0, hΦ'⟩

/-- Flat charts are carried along homeomorphisms of the ambient space. -/
theorem HasFlatChartAt.image_homeomorph {n k : ℕ} {S : Set M} {x : M}
    (h : HasFlatChartAt n k S x) (e : M ≃ₜ N) : HasFlatChartAt n k (e '' S) (e x) := by
  apply HasFlatChartAt.of_isOpenEmbedding e.isOpenEmbedding
  rwa [e.injective.preimage_image]

/-- The image of a submanifold under a homeomorphism of the ambient space is a submanifold. -/
theorem IsSubmanifold.image_homeomorph {n k : ℕ} {S : Set M}
    (h : IsSubmanifold n k S) (e : M ≃ₜ N) : IsSubmanifold n k (e '' S) := by
  obtain ⟨⟨hsc, ht2, hcharts⟩, hkn, hS⟩ := h
  refine ⟨⟨e.symm.isEmbedding.secondCountableTopology, e.symm.isEmbedding.t2Space, fun y => ?_⟩,
    hkn, ?_⟩
  · rcases hcharts (e.symm y) with ⟨Φ, hΦ⟩ | ⟨hn, Φ, hΦ, h0⟩
    · exact Or.inl ⟨e.symm.transOpenPartialHomeomorph Φ, by simpa using hΦ⟩
    · exact Or.inr ⟨hn, e.symm.transOpenPartialHomeomorph Φ, by simpa using hΦ, by simpa using h0⟩
  rintro _ ⟨x, hx, rfl⟩
  have hpre : e ⁻¹' (e '' S) = S := e.injective.preimage_image S
  rcases hS x hx with h1 | ⟨hn, h1 | h1⟩
  · exact Or.inl (HasFlatChartAt.of_isOpenEmbedding e.isOpenEmbedding (by rwa [hpre]))
  · exact Or.inr ⟨hn, Or.inl
      (HasBoundaryChartAt.of_isOpenEmbedding e.isOpenEmbedding (by rwa [hpre]))⟩
  · exact Or.inr ⟨hn, Or.inr
      (HasInteriorBoundaryChartAt.of_isOpenEmbedding e.isOpenEmbedding (by rwa [hpre]))⟩

/-- The image of a proper submanifold under a homeomorphism of the ambient space is a proper
submanifold. -/
theorem IsProperSubmanifold.image_homeomorph {n k : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n k S) (e : M ≃ₜ N) : IsProperSubmanifold n k (e '' S) := by
  refine ⟨h.1, (e.isClosed_image).2 h.2.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hpre : e ⁻¹' (e '' S) = S := e.injective.preimage_image S
  rcases h.2.2 x hx with h1 | h1
  · exact Or.inl (HasFlatChartAt.of_isOpenEmbedding e.isOpenEmbedding (by rwa [hpre]))
  · exact Or.inr (HasBoundaryChartAt.of_isOpenEmbedding e.isOpenEmbedding (by rwa [hpre]))

/-- The homeomorphism `ℝᵏ × ℝᵐ ≃ₜ ℝᵏ⁺ᵐ` that writes the coordinates of the second vector after
those of the first. -/
noncomputable def euclideanAppend (k m : ℕ) :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin (k + m)) :=
  ((PiLp.homeomorph 2 _).prodCongr (PiLp.homeomorph 2 _)).trans
    ((Fin.appendHomeomorph k m).trans (PiLp.homeomorph 2 _).symm)

/-- The coordinates of `euclideanAppend k m (a, b)` are those of `a` followed by those of `b`. -/
theorem euclideanAppend_apply {k m : ℕ} (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin (k + m)) :
    euclideanAppend k m (a, b) i = Fin.append a.ofLp b.ofLp i := rfl

/-- The concatenation of `a` and `b` lies in the coordinate `k`-plane exactly when `b = 0`. -/
theorem euclideanAppend_mem_coordPlane {k m : ℕ} (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin m)) :
    euclideanAppend k m (a, b) ∈ coordPlane (k + m) k ↔ b = 0 := by
  have hmem : euclideanAppend k m (a, b) ∈ coordPlane (k + m) k ↔
      ∀ i : Fin (k + m), k ≤ (i : ℕ) → Fin.append a.ofLp b.ofLp i = 0 := Iff.rfl
  rw [hmem]
  constructor
  · intro h
    ext j
    have := h (Fin.natAdd k j) (by simp)
    simpa using this
  · rintro rfl i hi
    obtain ⟨j, rfl⟩ : ∃ j : Fin m, i = Fin.natAdd k j :=
      ⟨⟨i - k, by omega⟩, by ext; simp; omega⟩
    simp

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

/-- A slice `Y × {p}` of a product has a flat chart at each of its points, as soon as `Y` has a
chart into `ℝᵏ` at the point and `X` has a chart into `ℝᵐ` that sends `p` to `0`. -/
theorem hasFlatChartAt_prod_singleton {k m : ℕ}
    (ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin k)))
    (φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m))) {y : Y} {p : X}
    (hy : y ∈ ψ.source) (hp : p ∈ φ.source) (h0 : φ p = 0) :
    HasFlatChartAt (k + m) k (univ ×ˢ {p} : Set (Y × X)) (y, p) := by
  refine ⟨(ψ.prod φ).trans (euclideanAppend k m).toOpenPartialHomeomorph, ?_, ?_⟩
  · simp [hy, hp]
  · ext v
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, mem_image, mem_inter_iff,
      mem_prod, mem_univ, mem_singleton_iff, true_and, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_apply, Function.comp_apply,
      OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, univ_inter, mem_preimage,
      OpenPartialHomeomorph.prod_target, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp [ψ.map_source ha, φ.map_source hb]
      · rw [h0]
        exact (euclideanAppend_mem_coordPlane _ _).2 rfl
    · rintro ⟨hv, hvP⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := (euclideanAppend k m).surjective v
      rw [euclideanAppend_mem_coordPlane] at hvP
      subst hvP
      simp only [Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.symm_apply_apply] at hv
      refine ⟨ψ.symm a, p, ⟨⟨ψ.map_target hv.1, hp⟩, rfl⟩, ?_⟩
      rw [ψ.right_inv hv.1, h0]

/-- A chart at `p` can be recentred so that it sends `p` to `0`. -/
theorem exists_chart_eq_zero {m : ℕ} (φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)))
    {p : X} (hp : p ∈ φ.source) :
    ∃ φ' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), p ∈ φ'.source ∧ φ' p = 0 :=
  ⟨φ.trans (Homeomorph.addRight (-φ p)).toOpenPartialHomeomorph, by simp [hp], by simp⟩

/-- In a product `Y × X` in which `Y` has charts into `ℝᵏ`, and the `T₁` space `X` has a chart
into `ℝᵐ` at `p`, the slice `Y × {p}` is a proper `k`-dimensional submanifold. -/
theorem isProperSubmanifold_prod_singleton {k m : ℕ} [NeZero (k + m)] [T1Space X]
    (hY : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin k)), y ∈ ψ.source)
    {p : X} (hX : ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), p ∈ φ.source) :
    IsProperSubmanifold (k + m) k (univ ×ˢ {p} : Set (Y × X)) := by
  refine ⟨Nat.le_add_right k m, isClosed_univ.prod isClosed_singleton, ?_⟩
  rintro ⟨y, q⟩ hq
  obtain rfl : q = p := by simpa using hq
  obtain ⟨ψ, hy⟩ := hY y
  obtain ⟨φ, hp⟩ := hX
  obtain ⟨φ', hp', h0⟩ := exists_chart_eq_zero φ hp
  exact Or.inl (hasFlatChartAt_prod_singleton ψ φ' hy hp' h0)

/-- In a product of two charted spaces with models `ℝᵏ` and `ℝᵐ`, every slice `Y × {p}` is a
proper `k`-dimensional submanifold. -/
theorem isProperSubmanifold_univ_prod_singleton {k m : ℕ} [NeZero (k + m)]
    (Y X : Type*) [TopologicalSpace Y] [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
    [T1Space X] (p : X) : IsProperSubmanifold (k + m) k (univ ×ˢ {p} : Set (Y × X)) :=
  isProperSubmanifold_prod_singleton
    (fun y => ⟨chartAt (EuclideanSpace ℝ (Fin k)) y, mem_chart_source _ y⟩)
    ⟨chartAt (EuclideanSpace ℝ (Fin m)) p, mem_chart_source _ p⟩

/-- In a product of two charted spaces with models `ℝᵐ` and `ℝᵏ`, every slice `{p} × Y` is a
proper `k`-dimensional submanifold. -/
theorem isProperSubmanifold_singleton_prod_univ {k m : ℕ} [NeZero (k + m)]
    (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
    [T1Space X] (p : X) : IsProperSubmanifold (k + m) k ({p} ×ˢ univ : Set (X × Y)) := by
  have h := (isProperSubmanifold_univ_prod_singleton (k := k) (m := m) Y X p).image_homeomorph
    (Homeomorph.prodComm Y X)
  have himage : (Homeomorph.prodComm Y X) '' (univ ×ˢ {p}) = ({p} ×ˢ univ : Set (X × Y)) := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨y, q⟩, hq, hyq⟩
      have hq' : q = p := by simpa using hq
      have h1 : q = a := congrArg Prod.fst hyq
      simp [← h1, hq']
    · intro hab
      have ha : a = p := by simpa using hab
      exact ⟨(b, p), by simp, by simp [ha]⟩
  rwa [himage] at h

/-- The real line as the Euclidean space of dimension one. -/
noncomputable def realEuclidean : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ => t)
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i
    rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The identification of the line with `ℝ¹` sends `0` to `0`. -/
theorem realEuclidean_zero : realEuclidean 0 = 0 := rfl

/-- A bicollared subset is locally flat: if `c : Y × ℝ → M` is an open embedding and `Y` has
charts into `ℝᵏ`, then the image of `Y × {0}` has a flat chart at each of its points. -/
theorem hasFlatChartAt_of_bicollar {k : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
    {c : Y × ℝ → M} (hc : IsOpenEmbedding c) (y : Y) :
    HasFlatChartAt (k + 1) k (range fun y => c (y, 0)) (c (y, 0)) := by
  apply HasFlatChartAt.of_isOpenEmbedding hc
  have hpre : c ⁻¹' (range fun y => c (y, 0)) = univ ×ˢ {(0 : ℝ)} := by
    ext ⟨z, t⟩
    simp only [mem_preimage, mem_range, mem_prod, mem_univ, mem_singleton_iff, true_and]
    constructor
    · rintro ⟨w, hw⟩
      exact (Prod.ext_iff.1 (hc.injective hw)).2.symm
    · rintro rfl
      exact ⟨z, rfl⟩
  rw [hpre]
  exact hasFlatChartAt_prod_singleton (chartAt (EuclideanSpace ℝ (Fin k)) y)
    realEuclidean.toOpenPartialHomeomorph (mem_chart_source _ y) (by simp) realEuclidean_zero

/-- A closed bicollared subset is a proper submanifold: if `c : Y × ℝ → M` is an open embedding,
`Y` has charts into `ℝᵏ` and the image of `Y × {0}` is closed in `M`, then that image is a proper
`k`-dimensional submanifold of `M`. -/
theorem isProperSubmanifold_of_bicollar {k : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
    {c : Y × ℝ → M} (hc : IsOpenEmbedding c) (hclosed : IsClosed (range fun y => c (y, 0))) :
    IsProperSubmanifold (k + 1) k (range fun y => c (y, 0)) := by
  refine ⟨Nat.le_add_right k 1, hclosed, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact Or.inl (hasFlatChartAt_of_bicollar hc y)

end TopManifold
