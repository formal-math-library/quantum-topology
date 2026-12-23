/-
Triangulations of manifolds without boundary by glued tetrahedra cut off no vertex.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# A triangulated manifold without boundary has no truncated vertex

In a triangulation by glued tetrahedra the truncation triangles are glued to nothing, so they are
boundary points of the space.  By invariance of domain a space in which every point has a chart in
`ℝ³` has no such points: no vertex of the triangulation is ideal.

## Main results

* `TuraevViro.GluedTetrahedra.not_ideal_of_forall_exists_chart`.
* `TuraevViro.GluedTetrahedra.not_ideal_of_univ`: the same for the whole space as a subspace.
-/

open Set Function Topology

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- A point that lies on no side of its tetrahedron is glued to no other point. -/
theorem eq_of_mk_eq_of_pos {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (hp : ∀ b, 0 < (p.2 : Fin 4 → ℝ) b)
    (h : (Quot.mk _ p : GluedSpace T.side T.perm T.ideal) = Quot.mk _ q) : p = q := by
  refine (QuotInvariant.mk_eq_mk_iff_of_isolated ?_ ?_).1 h
  · rintro r ⟨f, -, h0, -, -⟩
    exact (hp _).ne' h0
  · rintro r ⟨f, -, h0, -, h1⟩
    refine (hp (T.perm f (T.side (f, false)).2)).ne' ?_
    rw [h1, comp_apply, Equiv.symm_apply_apply, h0]

/-- **A triangulation of a 3-manifold without boundary cuts off no vertex.** -/
theorem not_ideal_of_forall_exists_chart
    (hM : ∀ y : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), y ∈ e.source)
    (t : T.Tet) (a : Fin 4) : ¬ T.ideal t a := fun hI => by
  let π : (Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) → M := fun p => T.homeo (Quot.mk _ p)
  have hπ : IsQuotientMap π := T.homeo.isQuotientMap.comp isQuotientMap_quot_mk
  let q : truncatedTetrahedron (T.ideal t) → M := fun x => π ⟨t, x⟩
  let U : Set (truncatedTetrahedron (T.ideal t)) := {x | ∀ b, 0 < (x : Fin 4 → ℝ) b}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun b =>
      isOpen_lt continuous_const ((continuous_apply b).comp continuous_subtype_val)
  have heq {x : truncatedTetrahedron (T.ideal t)} (hx : x ∈ U)
      {p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)} (h : π ⟨t, x⟩ = π p) :
      ⟨t, x⟩ = p := T.eq_of_mk_eq_of_pos hx (T.homeo.injective h)
  have hopen {W : Set (truncatedTetrahedron (T.ideal t))} (hW : IsOpen W) :
      IsOpen (q '' (W ∩ U)) := by
    refine hπ.isOpen_preimage.1 ?_
    convert isOpenMap_sigmaMk (σ := fun t => truncatedTetrahedron (T.ideal t)) _ (hW.inter hU)
      using 1
    ext p
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, heq hx.2 h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, congrArg π h⟩⟩
  -- the middle of the truncation triangle at `a`
  have hp₀ : (fun b => if b = a then 2 / 3 else 1 / 9 : Fin 4 → ℝ) ∈
      truncatedTetrahedron (T.ideal t) := by
    refine ⟨⟨fun b => by dsimp only; split_ifs <;> norm_num, ?_⟩, fun b _ => by
      dsimp only; split_ifs <;> norm_num⟩
    fin_cases a <;> simp [Fin.sum_univ_four] <;> norm_num
  let p₀ : truncatedTetrahedron (T.ideal t) := ⟨_, hp₀⟩
  have : Nonempty (truncatedTetrahedron (T.ideal t)) := ⟨p₀⟩
  have hp₀U : p₀ ∈ U := fun b => by
    simp only [p₀]
    split_ifs <;> norm_num
  have hinj : InjOn q U := fun x hx y _ h => eq_of_heq (Sigma.mk.inj (heq hx h)).2
  have hr : ContinuousOn (invFunOn q U) (q '' U) := by
    refine continuousOn_iff'.2 fun W hW => ⟨q '' (W ∩ U), hopen hW, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      rw [mem_preimage, hinj.leftInvOn_invFunOn hx] at hy
      exact ⟨⟨x, ⟨hy, hx⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, hx, rfl⟩, -⟩
      exact ⟨by rw [mem_preimage, hinj.leftInvOn_invFunOn hx.2]; exact hx.1, x, hx.2, rfl⟩
  -- three of the barycentric coordinates, that at `a` among them
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hb.symm
  let c : truncatedTetrahedron (T.ideal t) → EuclideanSpace ℝ (Fin 3) := fun x =>
    WithLp.toLp 2 fun j => (x : Fin 4 → ℝ) (b.succAbove j)
  have hc : Continuous c := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (continuous_apply _).comp continuous_subtype_val)
  have hci : Injective c := fun x y h => Subtype.ext (funext fun d => by
    have h' (j : Fin 3) : (x : Fin 4 → ℝ) (b.succAbove j) = (y : Fin 4 → ℝ) (b.succAbove j) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h
    rcases eq_or_ne d b with rfl | hd
    · have hx := x.2.1.2
      have hy := y.2.1.2
      rw [Fin.sum_univ_succAbove _ d] at hx hy
      simp only [h'] at hx
      linarith
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hd
      exact h' j)
  obtain ⟨e, he⟩ := hM (q p₀)
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' (q '' U)) :=
    e.isOpen_inter_preimage_symm (by simpa using hopen isOpen_univ)
  have himage := Brouwer.isOpen_image_of_injOn hV (f := fun v => c (invFunOn q U (e.symm v)))
    (hc.comp_continuousOn (hr.comp (e.continuousOn_symm.mono inter_subset_left) fun v hv => hv.2))
    (fun v hv w hw h => e.symm.injOn hv.1 hw.1 (by
      obtain ⟨x, hx, hx'⟩ := hv.2
      obtain ⟨y, hy, hy'⟩ := hw.2
      have := hci h
      rw [← hx', ← hy', hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy] at this
      rw [← hx', ← hy', this]))
  have hline : Continuous fun s : ℝ => c p₀ + s • EuclideanSpace.single i (1 : ℝ) := by fun_prop
  have hmem := (himage.preimage hline).mem_nhds (x := 0) ⟨e (q p₀),
    ⟨e.map_source he, p₀, hp₀U, (e.left_inv he).symm⟩, by
      simp only [e.left_inv he, hinj.leftInvOn_invFunOn hp₀U, zero_smul, add_zero]⟩
  obtain ⟨s, ⟨v, -, hv⟩, hs⟩ :=
    ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hmem).and self_mem_nhdsWithin :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), _ ∧ _).exists
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hv
  have h' := (invFunOn q U (e.symm v)).2.2 a hI
  have hs' : (0 : ℝ) < s := hs
  simp only [c, hi, p₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
    smul_eq_mul, mul_one] at h
  linarith

/-- A triangulation of the whole of a 3-manifold without boundary, as one of a subspace, cuts off
no vertex. -/
theorem not_ideal_of_univ {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (T : GluedTetrahedra ↥(univ : Set M)) (t : T.Tet)
    (a : Fin 4) : ¬ T.ideal t a :=
  T.not_ideal_of_forall_exists_chart (fun y =>
    ⟨(Homeomorph.Set.univ M).toOpenPartialHomeomorph.trans
      (chartAt (EuclideanSpace ℝ (Fin 3)) (y : M)), by simp⟩) t a

end TuraevViro.GluedTetrahedra
