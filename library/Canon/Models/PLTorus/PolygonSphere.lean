import Canon.Models.PLTorus.Header
import Canon.Lemmas.SimplicialComplex.HexagonSubdivision


open Geometry Geometry.SimplicialComplex Set

noncomputable section

namespace PLTorusModel.PolygonSphere

section Hexagon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure IsHexagon (K : SimplicialComplex ℝ E) (p : Fin 6 → E) : Prop where
  indep : AffineIndependent ℝ p
  mem_space : ∀ x, x ∈ K.space ↔
    ∃ j t, t ∈ Icc (0 : ℝ) 1 ∧ x = AffineMap.lineMap (p j) (p (j + 1)) t
  face_sub : ∀ s ∈ K.faces, ∃ j, ∀ x ∈ s, x = p j ∨ x = p (j + 1)
  finite : K.faces.Finite

variable {K : SimplicialComplex ℝ E} {p : Fin 6 → E}

def fwd (hK : IsHexagon K p) (x : K.space) : Fin 3 →₀ ℝ :=
  AffineMap.lineMap (hexPt ((hK.mem_space x).1 x.2).choose)
    (hexPt (((hK.mem_space x).1 x.2).choose + 1)) ((hK.mem_space x).1 x.2).choose_spec.choose

theorem fwd_eq (hK : IsHexagon K p) (x : K.space) {j : Fin 6} {t : ℝ}
    (hx : (x : E) = AffineMap.lineMap (p j) (p (j + 1)) t) :
    fwd hK x = AffineMap.lineMap (hexPt j) (hexPt (j + 1)) t := by
  have h := ((hK.mem_space x).1 x.2).choose_spec.choose_spec
  rw [fwd, lineMap_eq_sum hexPt, lineMap_eq_sum hexPt,
    wt_eq_of_lineMap_eq hK.indep (h.2.symm.trans hx)]

def hexEquiv (hK : IsHexagon K p) : K.space ≃ (stdSimplexBoundary 2).space where
  toFun x := ⟨fwd hK x, by
    obtain ⟨j, t, ht, hx⟩ := (hK.mem_space x).1 x.2
    rw [fwd_eq hK x hx]
    exact mem_bdry_space.2 ⟨j, t, ht, rfl⟩⟩
  invFun y := ⟨bwd p y, by
    obtain ⟨j, t, ht, hy⟩ := mem_bdry_space.1 y.2
    rw [bwd_eq p ht hy]
    exact (hK.mem_space _).2 ⟨j, t, ht, rfl⟩⟩
  left_inv x := by
    obtain ⟨j, t, ht, hx⟩ := (hK.mem_space x).1 x.2
    exact Subtype.ext ((bwd_eq p ht (fwd_eq hK x hx)).trans hx.symm)
  right_inv y := by
    obtain ⟨j, t, ht, hy⟩ := mem_bdry_space.1 y.2
    exact Subtype.ext ((fwd_eq hK _ (bwd_eq p ht hy)).trans hy.symm)

def psi (a b : E) : E →ᵃ[ℝ] ℝ :=
  ((‖b - a‖ ^ 2)⁻¹ • innerₛₗ ℝ (b - a)).toAffineMap -
    AffineMap.const ℝ E ((‖b - a‖ ^ 2)⁻¹ * inner ℝ (b - a) a)

theorem psi_lineMap {a b : E} (hab : a ≠ b) (t : ℝ) :
    psi a b (AffineMap.lineMap a b t) = t := by
  have hn : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hab.symm))
  simp only [psi, AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
    LinearMap.smul_apply, innerₛₗ_apply_apply, AffineMap.const_apply, smul_eq_mul,
    AffineMap.lineMap_apply_module', inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hn' : ‖b - a‖⁻¹ ^ 2 * ‖b - a‖ ^ 2 = 1 := by rw [inv_pow]; exact inv_mul_cancel₀ hn
  linear_combination t * hn'

theorem ne_succ (hK : IsHexagon K p) (j : Fin 6) : p j ≠ p (j + 1) := by
  have hne : ∀ i : Fin 6, i ≠ i + 1 := by decide
  exact hK.indep.injective.ne (hne j)

theorem isPLMap_fwd (hK : IsHexagon K p) :
    K.IsPLMap fun x => ((hexEquiv hK x : (stdSimplexBoundary 2).space) : Fin 3 →₀ ℝ) := by
  refine ⟨hK.finite, K, hK.finite, rfl, fun s hs => ?_⟩
  obtain ⟨j, hj⟩ := hK.face_sub s hs
  refine ⟨(AffineMap.lineMap (hexPt j) (hexPt (j + 1))).comp (psi (p j) (p (j + 1))),
    fun x hx => ?_⟩
  have hx' : (x : E) ∈ segment ℝ (p j) (p (j + 1)) := by
    rw [← convexHull_pair]
    exact convexHull_mono (fun y hy => hj y hy) hx
  rw [segment_eq_image_lineMap] at hx'
  obtain ⟨t, -, he⟩ := hx'
  show fwd hK x = _
  rw [fwd_eq hK x he.symm, AffineMap.comp_apply, ← he, psi_lineMap (ne_succ hK j) t]

theorem isPLMap_bwd (hK : IsHexagon K p) :
    (stdSimplexBoundary 2).IsPLMap fun y => (((hexEquiv hK).symm y : K.space) : E) := by
  refine ⟨(Set.toFinite _).image _, subTri, subTri_finite,
    Set.ext fun y => mem_subTri_space.trans mem_bdry_space.symm, fun s hs => ?_⟩
  obtain ⟨j, hj⟩ := subset_side hs
  refine ⟨(AffineMap.lineMap (p j) (p (j + 1))).comp (phi j), fun y hy => ?_⟩
  have hy' := convexHull_mono (Finset.coe_subset.2 hj) hy
  rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap] at hy'
  obtain ⟨t, ht, he⟩ := hy'
  show bwd p y = _
  rw [bwd_eq p ht he.symm, AffineMap.comp_apply, ← he, phi_lineMap]

def hexPLEquiv (hK : IsHexagon K p) : PLEquiv K (stdSimplexBoundary 2) where
  toEquiv := hexEquiv hK
  isPLMap_toFun := isPLMap_fwd hK
  isPLMap_invFun := isPLMap_bwd hK

end Hexagon

section Cycle

variable {N : ℕ} (v : Fin 6 → EuclideanSpace ℝ (Fin N))

theorem cycle_face_sub {s : Finset (EuclideanSpace ℝ (Fin N))}
    (hs : s ∈ ((AbstractSimplicialComplex.ofSimpleGraph
      (SimpleGraph.cycleGraph 6)).toPreAbstractSimplicialComplex.map v).faces) :
    ∃ j, ∀ x ∈ s, x = v j ∨ x = v (j + 1) := by
  obtain ⟨u, hu, rfl⟩ := hs
  rcases hu with ⟨a, rfl⟩ | ⟨e, he, rfl⟩
  · refine ⟨a, fun x hx => Or.inl ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_singleton.1 hi]
  · induction e using Sym2.ind with
    | h a b =>
      have hab : a - b = 1 ∨ b - a = 1 :=
        SimpleGraph.cycleGraph_adj (n := 4) |>.1 ((SimpleGraph.mem_edgeSet _).1 he)
      rcases hab with h | h
      · have ha : a = b + 1 := by rw [← h]; abel
        refine ⟨b, fun x hx => ?_⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 hi) with rfl | rfl
        · exact Or.inr (by rw [ha])
        · exact Or.inl rfl
      · have hb : b = a + 1 := by rw [← h]; abel
        refine ⟨a, fun x hx => ?_⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 hi) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by rw [hb])

theorem cycle_side_mem (j : Fin 6) :
    ({j, j + 1} : Finset (Fin 6)).image v ∈ ((AbstractSimplicialComplex.ofSimpleGraph
      (SimpleGraph.cycleGraph 6)).toPreAbstractSimplicialComplex.map v).faces := by
  refine ⟨{j, j + 1}, Or.inr ⟨s(j, j + 1), ?_, Sym2.toFinset_mk_eq⟩, rfl⟩
  exact (SimpleGraph.mem_edgeSet _).2 (SimpleGraph.cycleGraph_adj (n := 4) |>.2 (Or.inr (by abel)))

abbrev cycleVerts : Set (EuclideanSpace ℝ (Fin N)) :=
  ⋃ s ∈ ((AbstractSimplicialComplex.ofSimpleGraph
    (SimpleGraph.cycleGraph 6)).toPreAbstractSimplicialComplex.map v).faces,
    (s : Set (EuclideanSpace ℝ (Fin N)))

theorem mem_cycleVerts (i : Fin 6) : v i ∈ cycleVerts v :=
  mem_iUnion₂.2 ⟨_, cycle_side_mem v i,
    Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_insert_self _ _))⟩

theorem cycle_indep (hv : Function.Injective v)
    (hind : AffineIndependent ℝ (Subtype.val : cycleVerts v → EuclideanSpace ℝ (Fin N))) :
    AffineIndependent ℝ v :=
  AffineIndependent.of_set_of_injective
    (hind.mono (Set.range_subset_iff.2 (mem_cycleVerts v))) hv

theorem cycle_finite : ((AbstractSimplicialComplex.ofSimpleGraph
    (SimpleGraph.cycleGraph 6)).toPreAbstractSimplicialComplex.map v).faces.Finite :=
  (Set.toFinite _).image _

theorem isHexagon_cycle (hv : Function.Injective v)
    (hind : AffineIndependent ℝ (Subtype.val : cycleVerts v → EuclideanSpace ℝ (Fin N))) :
    IsHexagon (SimplicialComplex.ofAffineIndependent _ hind) v := by
  refine ⟨cycle_indep v hv hind, fun x => ?_, fun s hs => cycle_face_sub v hs, cycle_finite v⟩
  rw [SimplicialComplex.space, mem_iUnion₂]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨j, hj⟩ := cycle_face_sub v hs
    have hx' : x ∈ segment ℝ (v j) (v (j + 1)) := by
      rw [← convexHull_pair]
      exact convexHull_mono (fun y hy => hj y hy) hx
    rw [segment_eq_image_lineMap] at hx'
    obtain ⟨t, ht, rfl⟩ := hx'
    exact ⟨j, t, ht, rfl⟩
  · rintro ⟨j, t, ht, rfl⟩
    exact ⟨_, cycle_side_mem v j, lineMap_mem_hull ht _
      (fun _ => Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_insert_self _ _)))
      fun _ => Finset.mem_coe.2 (Finset.mem_image_of_mem v
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩

end Cycle

end PLTorusModel.PolygonSphere

namespace PLTorusModel

theorem polygonSphereGoal_six : PolygonSphereGoal 6 := fun _ v hv hind =>
  ⟨PolygonSphere.hexPLEquiv (PolygonSphere.isHexagon_cycle v hv hind)⟩

end PLTorusModel
