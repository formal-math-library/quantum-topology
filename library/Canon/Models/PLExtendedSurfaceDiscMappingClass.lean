/-
The mapping classes of the disc: every homeomorphism fixed on the boundary is isotopic to the
identity.
-/
import Canon.Lemmas.SimplicialComplex.TriangleAlexander
import Canon.Models.PLExtendedSurface

/-!
# The mapping class of the disc

* `DiscMappingClass.isotopic_refl`: a homeomorphism of the extended surface `(D², 0)` is isotopic
  to the identity, by shrinking it about the centre.
* `DiscMappingClass.ofFixed`: a piecewise linear homeomorphism of the triangle that fixes the
  edges is a homeomorphism of extended surfaces.
* `DiscMappingClass.tentHomeo`: one that moves the centre.
-/

noncomputable section

namespace DiscMappingClass

open Geometry Geometry.SimplicialComplex Set Topology Given_8f384dc2 PLExtendedSurfaceModel
open PLExtendedSurface
open TriangleAlexander hiding centre

open scoped Classical

/-- The triangle as a complex. -/
abbrev K : SimplicialComplex ℝ V := Cap.canon (Cap.TD.map Cap.tri)

theorem space_eq : K.space = Δ := by
  rw [Cap.canon_space]
  ext x
  simp [Cap.TD, Cap.tri, show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ from by decide,
    Cap.hullSet, Δ]

/-- A self map of the triangle, extended by the identity. -/
def extend (h : K.space → K.space) (x : V) : V :=
  if hx : x ∈ K.space then (h ⟨x, hx⟩ : V) else x

theorem mem_of_space {x : V} (hx : x ∈ K.space) : x ∈ Δ := space_eq.le hx

theorem mem_space {x : V} (hx : x ∈ Δ) : x ∈ K.space := space_eq.ge hx

theorem extend_coe (h : K.space → K.space) (x : K.space) : extend h (x : V) = (h x : V) :=
  dif_pos x.2

variable {h : K.space → K.space}

theorem extend_eq_self (hfix : ∀ x : K.space, (∃ k, (x : V) k ≤ 0) → h x = x) (x : V)
    (hx : ∃ k, x k ≤ 0) : extend h x = x := by
  unfold extend
  split
  · rw [hfix _ hx]
  · rfl

theorem extend_mem (x : V) (hx : x ∈ Δ) : extend h x ∈ Δ := by
  rw [← space_eq] at hx ⊢
  rw [extend, dif_pos hx]
  exact (h _).2

theorem exists_faces (hpl : IsPL disc disc h) :
    ∃ T : SimplicialComplex ℝ V, T.faces.Finite ∧ T.space = Δ ∧
      ∀ s ∈ T.faces, ∃ g : V →ᵃ[ℝ] V, ∀ x ∈ convexHull ℝ (s : Set V), extend h x = g x := by
  obtain ⟨-, T, hT, hsp, hg⟩ := hpl
  refine ⟨T, hT, (hsp.trans space_eq :), fun s hs => ?_⟩
  obtain ⟨g, hg⟩ := hg s hs
  refine ⟨g, fun x hx => ?_⟩
  have hxK : x ∈ K.space := hsp ▸ T.convexHull_subset_space hs hx
  exact (extend_coe h ⟨x, hxK⟩).trans (hg ⟨x, hxK⟩ hx)

section Slice

variable (e : K.space ≃ₜ K.space) (hfix : ∀ x : K.space, (∃ k, (x : V) k ≤ 0) → e x = x)

include hfix in
theorem symm_fixed (x : K.space) (hx : ∃ k, (x : V) k ≤ 0) : e.symm x = x :=
  e.symm_apply_eq.2 (hfix x hx).symm

/-- The slice of the Alexander isotopy of `e` at a time. -/
def slice (hfix : ∀ x : K.space, (∃ k, (x : V) k ≤ 0) → e x = x) (t : unitInterval)
    (x : K.space) : K.space :=
  ⟨cone (extend e) t x,
    mem_space (cone_mem (extend_eq_self hfix) extend_mem t.2 (mem_of_space x.2))⟩

theorem slice_zero (x : K.space) : slice e hfix 0 x = x := Subtype.ext (cone_zero _ _)

theorem slice_one (x : K.space) : slice e hfix 1 x = e x :=
  Subtype.ext ((cone_one _ _).trans (extend_coe _ x))

variable (hpl : IsPL disc disc e) (hpl' : IsPL disc disc e.symm)

include hpl in
theorem continuous_slice : Continuous fun p : unitInterval × K.space => slice e hfix p.1 p.2 := by
  obtain ⟨T, hT, hTΔ, hg⟩ := exists_faces hpl
  refine Continuous.subtype_mk ?_ _
  exact (continuousOn_cone hT hTΔ (extend_eq_self hfix) hg).comp_continuous
    (f := fun p : unitInterval × K.space => ((p.2 : V), (p.1 : ℝ))) (by fun_prop)
    fun p => ⟨mem_of_space p.2.2, p.1.2⟩

theorem slice_symm (t : unitInterval) (x : K.space) :
    slice e.symm (symm_fixed e hfix) t (slice e hfix t x) = x := by
  refine Subtype.ext (cone_cone _ (fun y => ?_) _)
  by_cases hy : y ∈ K.space
  · rw [show extend e y = (e ⟨y, hy⟩ : V) from dif_pos hy, extend_coe, e.symm_apply_apply]
  · simp [extend, hy]

theorem slice_symm' (t : unitInterval) (x : K.space) :
    slice e hfix t (slice e.symm (symm_fixed e hfix) t x) = x := by
  refine Subtype.ext (cone_cone _ (fun y => ?_) _)
  by_cases hy : y ∈ K.space
  · rw [show extend e.symm y = (e.symm ⟨y, hy⟩ : V) from dif_pos hy, extend_coe,
      e.apply_symm_apply]
  · simp [extend, hy]

/-- The slice as a homeomorphism. -/
def sliceEquiv (t : unitInterval) : K.space ≃ₜ K.space where
  toFun := slice e hfix t
  invFun := slice e.symm (symm_fixed e hfix) t
  left_inv := slice_symm e hfix t
  right_inv := slice_symm' e hfix t
  continuous_toFun := (continuous_slice e hfix hpl).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_slice e.symm (symm_fixed e hfix) hpl').comp
    (continuous_const.prodMk continuous_id)

include hpl in
theorem isPL_slice (t : unitInterval) : IsPL disc disc (slice e hfix t) := by
  obtain ⟨T, hT, hTΔ, hg⟩ := exists_faces hpl
  obtain ⟨T', hT', hsp, hg'⟩ := exists_subdivision_cone hT hTΔ (extend_eq_self hfix) hg
    (Cap.canon_faces_finite _) space_eq t
  refine ⟨Cap.canon_faces_finite _, T', hT', hsp, fun s hs => ?_⟩
  obtain ⟨g, hg'⟩ := hg' s hs
  exact ⟨g, fun x hx => hg' _ hx⟩

theorem isEmbedding_chart {c : C(stdPLTriangle, disc.carrier)} (hc : disc.IsPositiveChart c) :
    IsEmbedding c := by
  obtain ⟨v, hv, hx⟩ := hc
  obtain ⟨g, rfl, hg⟩ := Cap.oFun_ne_zero (L := Cap.TD.map Cap.tri) (pz := Cap.posD) (f := v)
    (by rw [show Cap.oFun _ _ v = 1 from hv]; norm_num)
  rw [show Cap.oFun (Cap.TD.map Cap.tri) Cap.posD (Cap.bv ∘ g) = 1 from hv] at hg
  unfold Cap.sgn at hg
  rw [Cap.sgn3_eq_sgnB] at hg
  have hinj : g 0 ≠ g 1 ∧ g 0 ≠ g 2 ∧ g 1 ≠ g 2 :=
    (show ∀ a b c : Fin 3, Cap.sgnB Cap.TD Cap.posD a b c = 1 → a ≠ b ∧ a ≠ c ∧ b ≠ c by
      decide +kernel) _ _ _ hg
  refine (c.continuous.isClosedEmbedding fun x y hxy => ?_).isEmbedding
  have e : (∑ i, (x : Fin (2 + 1) → ℝ) i • Cap.bv (g i) : Cap.E 3) =
      ∑ i, (y : Fin (2 + 1) → ℝ) i • Cap.bv (g i) := by
    refine (hx x).symm.trans (Eq.trans ?_ (hx y))
    rw [hxy]
  refine Subtype.ext (funext fun j => ?_)
  have ej := congrArg (fun z : Cap.E 3 => z (g j)) e
  fin_cases j <;>
    simp [Fin.sum_univ_three, Cap.bv_apply, hinj.1, hinj.2.1, hinj.2.2, hinj.1.symm,
      hinj.2.1.symm, hinj.2.2.symm] at ej <;> exact ej

include hfix in
theorem apply_param (i : disc.boundaryIndex) (s : stdPLCircle) :
    (e (disc.param i s : K.space) : K.space) = (disc.param i s : K.space) := by
  obtain ⟨-, -, k, hk⟩ := (Cap.mem_stdBoundary2 _).1 s.2
  refine hfix _ ⟨Cap.circD i k, le_of_eq ?_⟩
  show (Cap.Pm (Cap.circD i) _) _ = 0
  rw [Cap.Pm_coord _ (by revert i; decide) _ k, hk]

/-- The time that runs from `t` back to zero. -/
def backTime (t u : unitInterval) : unitInterval :=
  ⟨(t : ℝ) * (1 - u), mul_nonneg t.2.1 (sub_nonneg.2 u.2.2),
    mul_le_one₀ t.2.2 (sub_nonneg.2 u.2.2) (sub_le_self _ u.2.1)⟩

theorem continuous_backTime (t : unitInterval) : Continuous (backTime t) :=
  Continuous.subtype_mk (by fun_prop) _

/-- The slice as a homeomorphism of extended surfaces. -/
def sliceHomeo (t : unitInterval) : Homeo disc disc :=
  ⟨sliceEquiv e hfix hpl hpl' t, isPL_slice e hfix hpl t,
    isPL_slice e.symm (symm_fixed e hfix) hpl' t,
    fun i => ⟨i, fun s => apply_param (sliceEquiv e hfix hpl hpl' t) (fun x hx => by
      obtain ⟨k, hk⟩ := hx
      exact Subtype.ext (cone_eq_self_of_boundary (extend_eq_self hfix) t.2 hk)) i s⟩,
    fun c hc => ⟨c, hc, .single
      ⟨⟨fun p => slice e hfix (backTime t p.1) (c p.2),
          (continuous_slice e hfix hpl).comp
            (((continuous_backTime t).comp continuous_fst).prodMk
              (c.continuous.comp continuous_snd))⟩,
        fun u => (sliceEquiv e hfix hpl hpl' (backTime t u)).isEmbedding.comp
          (isEmbedding_chart hc),
        fun x => congrArg (slice e hfix · (c x)) (Subtype.ext (by simp [backTime])),
        fun x => by
          refine Eq.trans ?_ (slice_zero e hfix (c x))
          exact congrArg (slice e hfix · (c x)) (Subtype.ext (by simp [backTime]))⟩⟩⟩

/-- A piecewise linear homeomorphism of the triangle that fixes the edges, as a homeomorphism of
extended surfaces. -/
def ofFixed : Homeo disc disc :=
  ⟨e, hpl, hpl', fun i => ⟨i, apply_param e hfix i⟩, by
    have h := (sliceHomeo e hfix hpl hpl' 1).2.2.2.2
    intro c hc
    obtain ⟨c', hc', hr⟩ := h c hc
    refine ⟨c', hc', ?_⟩
    convert hr using 2
    exact ContinuousMap.ext fun x => (slice_one e hfix x).symm⟩

end Slice

theorem fixed (f : Homeo disc disc) (x : K.space) (hx : ∃ k, (x : V) k ≤ 0) :
    (f.toHomeomorph : K.space ≃ₜ K.space) x = x := by
  obtain ⟨h0, h1⟩ : (x : V) ∈ Δ := space_eq ▸ x.2
  obtain ⟨k, hk⟩ := hx
  let s : stdPLCircle := ⟨Finsupp.equivFunOnFinite.symm fun i => (x : V) i,
    (Cap.mem_stdBoundary2 _).2 ⟨h0, h1, k, le_antisymm hk (h0 k)⟩⟩
  have hs : x = disc.param 0 s := Subtype.ext (PiLp.ext fun i => by
    show (x : V) i = (Cap.Pm (Cap.circD 0) _) i
    rw [show i = Cap.circD 0 i from by fin_cases i <;> rfl, Cap.Pm_coord _ (by decide) _ i]
    simp [s, show Cap.circD 0 i = i from by fin_cases i <;> rfl])
  obtain ⟨j, hj⟩ := f.2.2.2.1 0
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
  rw [hs]
  exact hj s

/-- A homeomorphism of the disc is isotopic to the identity. -/
theorem isotopic_refl (f : Homeo disc disc) : Isotopic (Homeo.refl disc) f := by
  let e : K.space ≃ₜ K.space := f.toHomeomorph
  have hfix : ∀ x : K.space, (∃ k, (x : V) k ≤ 0) → e x = x := fixed f
  obtain ⟨T, hT, hTΔ, hg⟩ := exists_faces (h := e) f.2.1
  obtain ⟨S, hS, hSg⟩ := exists_cover_cone hT hTΔ (extend_eq_self hfix) hg
  refine ⟨⟨fun p => slice e hfix p.1 p.2, continuous_slice e hfix f.2.1⟩, ⟨S, ?_, fun p hp => ?_⟩,
    slice_zero e hfix, slice_one e hfix,
    fun t => ⟨sliceHomeo e hfix f.2.1 f.2.2.1 t, fun _ => rfl⟩, fun t i s => ?_⟩
  · rw [hS]
    show _ = K.space ×ˢ _
    rw [space_eq]
  · obtain ⟨g, hg⟩ := hSg p hp
    exact ⟨g, fun _ _ hxt => hg _ hxt⟩
  · obtain ⟨-, -, k, hk⟩ := (Cap.mem_stdBoundary2 _).1 s.2
    refine Subtype.ext (cone_eq_self_of_boundary (extend_eq_self hfix) t.2 (k := Cap.circD i k) ?_)
    show (Cap.Pm (Cap.circD i) _) _ ≤ 0
    rw [Cap.Pm_coord _ (by revert i; decide) _ k, hk]

theorem continuous_tent : Continuous tent :=
  continuous_id.add (((continuous_height.max continuous_const).div_const 4).smul continuous_const)

/-- The tent map on the triangle. -/
def tentEquiv : K.space ≃ₜ K.space :=
  haveI : CompactSpace K.space := isCompact_iff_compactSpace.1 (by
    rw [SimplicialComplex.space]
    exact (Cap.canon_faces_finite _).isCompact_biUnion
      fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x : K.space => ⟨tent x, mem_space
        (tent_mapsTo (mem_of_space x.2))⟩)
      ⟨fun x y h => Subtype.ext (bijOn_tent.injOn (mem_of_space x.2) (mem_of_space y.2)
          (congrArg Subtype.val h)),
        fun y => by
          obtain ⟨x, hx, hxy⟩ := bijOn_tent.surjOn (mem_of_space y.2)
          exact ⟨⟨x, mem_space hx⟩, Subtype.ext hxy⟩⟩)
    ((continuous_tent.comp continuous_subtype_val).subtype_mk _)

theorem isPL_tent : IsPL disc disc tentEquiv ∧ IsPL disc disc tentEquiv.symm := by
  obtain ⟨T, hT, hsp, hg⟩ := exists_subdivision_tent (Cap.canon_faces_finite _) space_eq
  have hT' : ∀ s ∈ T.faces, ∃ a : V →ᵃ[ℝ] V, ∀ x : K.space,
      (x : V) ∈ convexHull ℝ (s : Set V) → (tentEquiv x : V) = a x := fun s hs => by
    obtain ⟨g, hg⟩ := hg s hs
    exact ⟨g, fun x hx => hg _ hx⟩
  refine ⟨⟨Cap.canon_faces_finite _, T, hT, hsp, hT'⟩, Cap.canon_faces_finite _, ?_⟩
  exact exists_subdivision_inverse (K := K) (L := K) tentEquiv.toEquiv ⟨T, hT, hsp, hT'⟩

/-- The tent map as a homeomorphism of extended surfaces. -/
def tentHomeo : Homeo disc disc :=
  ofFixed tentEquiv (fun _ hx => Subtype.ext (tent_eq_self hx)) isPL_tent.1 isPL_tent.2

theorem tentHomeo_ne : ∃ y, tentHomeo.toHomeomorph y ≠ y :=
  ⟨⟨TriangleAlexander.centre, mem_space centre_mem⟩,
    fun h => tent_centre (congrArg Subtype.val h)⟩

end DiscMappingClass

end
