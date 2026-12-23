import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Seamed
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The glued line surfaces form a surface

Two line surfaces that match along the seam with equal speeds make up a properly embedded
two-sided surface. Their common part is a family of arcs, one on each line. If every component of
either side meets the torus, every component of the whole meets the outer torus.

## Main results

* `Canon.ConnectedSumSurface.SeamedLines.isProperlyEmbeddedSurface_glued`
* `Canon.ConnectedSumSurface.SeamedLines.connectedComponentIn_glued_meets_outer`
* `Canon.ConnectedSumSurface.SeamedLines.isBoundaryPi1Injective_glued`
-/

noncomputable section

open Set Topology
open scoped Real
open Canon.TorusExamples (expPair continuous_expPair)

namespace Canon.ConnectedSumSurface

variable {X : Type} [TopologicalSpace X]

namespace LineSurface

variable (P : LineSurface X)

/-- The carrier is two-sided. -/
theorem isTwoSided : IsTwoSided P.carrier := ⟨P.width, P.isOpenEmbedding_width, P.width_zero⟩

variable {P} (hP : IsTopologicalManifoldWithBoundary 2 P.carrier)
  (hbd : manifoldBoundary 3 X = range P.torus)

include hP hbd in
/-- The boundary of the carrier is its trace on the torus. -/
theorem mem_manifoldBoundary_iff (a : P.carrier) :
    a ∈ manifoldBoundary 2 P.carrier ↔ (a : X) ∈ range P.torus := by
  rw [← hbd, P.isTwoSided.isLocallyBicollared.mem_manifoldBoundary_iff hP]

include hP hbd in
/-- The product neighbourhood reaches the torus only over the trace. -/
theorem mem_range_torus_of_width (a : P.carrier) (t : Ioo (-1 : ℝ) 1)
    (h : P.width (a, t) ∈ range P.torus) : (a : X) ∈ range P.torus := by
  rw [← hbd, mem_manifoldBoundary_iff_of_isOpenEmbedding P.isOpenEmbedding_width,
    OpenPartialHomeomorph.mem_manifoldBoundary_iff ((Homeomorph.refl P.carrier).prodCongr
      (orderIsoIooNegOneOne ℝ).toHomeomorph.symm).toOpenPartialHomeomorph (mem_univ _)] at h
  exact (mem_manifoldBoundary_iff hP hbd a).1 (hP.mem_manifoldBoundary_prod_real_iff.1 h)

end LineSurface

namespace SeamedLines

variable {M : Bool → Type} [∀ s, TopologicalSpace (M s)] [T2Space X] (S : SeamedLines M X)

/-- The glued surface is closed. -/
theorem isClosed_glued : IsClosed S.glued :=
  (((S.surface true).isCompact_carrier.image (S.incl true).continuous).union
    ((S.surface false).isCompact_carrier.image (S.incl false).continuous)).isClosed

/-- A side of the glued surface, as a subset of its half. -/
def sideHomeomorph (s : Bool) :
    (S.surface s).carrier ≃ₜ (Subtype.val ⁻¹' S.glued : Set (range (S.incl s))) :=
  ((S.isClosedEmbedding_incl s).isEmbedding.toHomeomorph.image _).trans
    (Homeomorph.setCongr (by
      ext ⟨y, x, rfl⟩
      constructor
      · rintro ⟨a, ha, e⟩
        show S.incl s x ∈ S.glued
        exact (show S.incl s a = S.incl s x from congrArg Subtype.val e) ▸
          (S.toGlued s ⟨a, ha⟩).2
      · exact fun h => ⟨x, S.mem_carrier_of_mem_glued s h, rfl⟩))

omit [T2Space X] in
/-- A side is included by the inclusion of that side. -/
@[simp]
theorem sideHomeomorph_apply (s : Bool) (a : (S.surface s).carrier) :
    ((S.sideHomeomorph s a : range (S.incl s)) : X) = S.incl s a := rfl

/-- The glued surface meets the seam in one arc of each line. -/
theorem isTopologicalManifoldWithBoundary_glued_inter_seam :
    IsTopologicalManifoldWithBoundary 1 ↥(S.glued ∩ S.seam) := by
  set P := S.surface true
  let f : Icc (-(π / 2)) (π / 2) × Fin P.num → X := fun w =>
    S.incl true (P.plane (P.linePoint (w.2 : ℕ) w.1))
  have hfc : Continuous f := continuous_prod_of_discrete_right.2 fun k => by fun_prop
  have hf : IsEmbedding f := (hfc.isClosedEmbedding fun w w' h => by
    have h' := P.isEmbedding_torus.injective ((S.isClosedEmbedding_incl true).injective h)
    obtain ⟨u, k⟩ := w
    obtain ⟨u', k'⟩ := w'
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h')
    change (u : ℝ) = u' + m * (2 * π) at hm
    have hm0 : m = 0 := by
      have h1 : |(m : ℝ)| * (2 * π) < 1 * (2 * π) := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, abs_lt]
        constructor <;> linarith [u.2.1, u.2.2, u'.2.1, u'.2.2, Real.pi_pos]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le)
    obtain rfl : u = u' := Subtype.ext (by simpa [hm0] using hm)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h')
    simp only [LineSurface.linePoint, ContinuousMap.coe_mk, Int.cast_natCast] at hn
    have hk : ((k : ℕ) : ℤ) = (k' : ℕ) + n * (P.num : ℤ) := by
      have hN : (P.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.num_pos.ne'
      have : (((k : ℕ) : ℝ) - (k' : ℕ) - n * P.num) * (2 * π / P.num) = 0 := by
        rw [sub_mul, sub_mul, show (n : ℝ) * P.num * (2 * π / P.num) = n * (2 * π) by
          field_simp]
        linarith
      have := (mul_eq_zero.1 this).resolve_right P.gap_pos.ne'
      have h2 : (((k : ℕ) : ℤ) : ℝ) = (((k' : ℕ) + n * P.num : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h2
    refine Prod.ext rfl (Fin.ext ?_)
    have := congrArg (fun z : ℤ => z % (P.num : ℤ)) hk
    simp only [Int.add_mul_emod_self_right] at this
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.2),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k'.2)] at this
    exact_mod_cast this).isEmbedding
  have hr : range f = S.glued ∩ S.seam := by
    refine subset_antisymm (range_subset_iff.2 fun w =>
      ⟨(S.toGlued true (P.line (w.2 : ℕ) w.1)).2,
      (S.incl_mem_seam_iff true _).2 ⟨_, ?_, rfl⟩⟩) ?_
    · show 0 ≤ seamSign true (expPair _)
      rw [seamSign_expPair]
      simpa [SeamPaths.sideSign, LineSurface.linePoint] using Real.cos_nonneg_of_mem_Icc w.1.2
    · rintro y ⟨hy, hys⟩
      obtain ⟨x, rfl⟩ := hys.1
      obtain ⟨z, hz, rfl⟩ := (S.incl_mem_seam_iff true x).1 hys
      have hze : expPair ((z.1 : ℂ).arg, (z.2 : ℂ).arg) = z :=
        Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)
      have hc := S.mem_carrier_of_mem_glued true hy
      rw [← hze] at hc ⊢
      obtain ⟨k, hk⟩ := (P.mem_iff _).1 hc
      have hre : 0 ≤ (z.1 : ℂ).re := by simpa [seamSign, SeamPaths.sideSign] using hz
      have hN : (P.num : ℤ) ≠ 0 := by exact_mod_cast P.num_pos.ne'
      obtain ⟨i, hi⟩ : ∃ i : Fin P.num, ((i : ℕ) : ℤ) = k % P.num :=
        ⟨⟨(k % P.num).toNat, by
          have := Int.emod_lt_of_pos k (Int.natCast_pos.2 P.num_pos)
          omega⟩, Int.toNat_of_nonneg (Int.emod_nonneg _ hN)⟩
      refine ⟨(⟨(z.1 : ℂ).arg, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre)⟩, i),
        congrArg (fun q => S.incl true (P.torus q)) (Prod.ext rfl ?_)⟩
      refine Circle.exp_eq_exp.2 ⟨-(k / P.num), ?_⟩
      show P.shape (z.1 : ℂ).arg + ((i : ℕ) : ℤ) * (2 * π / P.num) = _
      rw [hi, hk, Int.emod_def]
      have hN' : (P.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.num_pos.ne'
      push_cast
      field_simp
      ring
  have : Fact (-(π / 2) < π / 2) := ⟨by linarith [Real.pi_pos]⟩
  have hI : IsTopologicalManifoldWithBoundary 1 (Icc (-(π / 2)) (π / 2)) :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  exact hI.prod_discrete.of_homeomorph (hf.toHomeomorph.trans (Homeomorph.setCongr hr))

section

variable (hsurf : ∀ s, IsTopologicalManifoldWithBoundary 2 (S.surface s).carrier)
  (hbd : ∀ s, manifoldBoundary 3 (M s) = range (S.surface s).torus)

omit [T2Space X] in
include hsurf hbd in
/-- The seam meets a side of the surface in its boundary. -/
theorem sideHomeomorph_symm_mem_manifoldBoundary (s : Bool)
    (y : (Subtype.val ⁻¹' S.glued : Set (range (S.incl s))))
    (hy : ((y : range (S.incl s)) : X) ∈ S.seam) :
    y ∈ manifoldBoundary 2 (Subtype.val ⁻¹' S.glued : Set (range (S.incl s))) := by
  obtain ⟨a, rfl⟩ := (S.sideHomeomorph s).surjective y
  rw [← image_manifoldBoundary (S.sideHomeomorph s)]
  obtain ⟨z, -, hz⟩ := (S.incl_mem_seam_iff s _).1 hy
  exact mem_image_of_mem _ ((LineSurface.mem_manifoldBoundary_iff (hsurf s) (hbd s) a).2
    ⟨z, hz.symm⟩)

variable (hreach : ∀ s, 1 ≤ (S.surface s).reach)

omit [T2Space X] in
include hsurf hbd hreach in
/-- The product neighbourhood of a side reaches the seam only over it. -/
theorem incl_mem_seam_of_width (s : Bool) (a : (S.surface s).carrier) (t : Ioo (-1 : ℝ) 1)
    (h : S.incl s ((S.surface s).width (a, t)) ∈ S.seam) : S.incl s a ∈ S.seam := by
  obtain ⟨z', hz', he⟩ := (S.incl_mem_seam_iff s _).1 h
  obtain ⟨z, hz⟩ := LineSurface.mem_range_torus_of_width (hsurf s) (hbd s) a t ⟨z', he.symm⟩
  refine (S.incl_mem_seam_iff s _).2 ⟨z, ?_, hz.symm⟩
  obtain ⟨a, ha⟩ := a
  subst hz
  rw [(S.surface s).width_torus z ha t ((abs_lt.2 t.2).trans_le (hreach s))] at he
  rw [seamSign] at hz' ⊢
  rwa [← (S.surface s).isEmbedding_torus.injective he] at hz'

variable (hspeed : ∀ z, 0 ≤ seamSign true z →
  (S.surface true).torus z ∈ (S.surface true).carrier →
  (S.surface true).speed z = (S.surface false).speed (seamFlip z))

include hsurf hbd hreach hspeed in
/-- The glued surface is properly embedded and two-sided, and flat in charts of the space. -/
theorem isProperlyEmbeddedSurface_glued :
    IsProperlyEmbeddedSurface S.glued ∧ IsTwoSided S.glued ∧ ∀ p ∈ S.glued,
      ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace 3),
        p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S.glued ↔ (e x).1 2 = 0 := by
  let c : ∀ s, (Subtype.val ⁻¹' S.glued : Set (range (S.incl s))) × Ioo (-1 : ℝ) 1 →
      range (S.incl s) := fun s q => (S.isClosedEmbedding_incl s).isEmbedding.toHomeomorph
    ((S.surface s).width ((S.sideHomeomorph s).symm q.1, q.2))
  have hc : ∀ s, IsOpenEmbedding (c s) := fun s =>
    (S.isClosedEmbedding_incl s).isEmbedding.toHomeomorph.isOpenEmbedding.comp
      ((S.surface s).isOpenEmbedding_width.comp
        ((S.sideHomeomorph s).symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding)
  have hc₀ : ∀ s x, c s (x, ⟨0, by simp⟩) = x := fun s x => by
    obtain ⟨a, rfl⟩ := (S.sideHomeomorph s).surjective x
    refine Subtype.ext ?_
    simp [c, (S.surface s).width_zero]
  have hseam : ∀ s x t, (c s (x, t) : X) ∈ S.seam →
      ((x : range (S.incl s)) : X) ∈ S.seam := by
    intro s x t h
    obtain ⟨a, rfl⟩ := (S.sideHomeomorph s).surjective x
    simp only [c, Homeomorph.symm_apply_apply, IsEmbedding.toHomeomorph_apply_coe] at h
    exact S.incl_mem_seam_of_width hsurf hbd hreach s a t h
  refine isProperlyEmbeddedSurface_seamUnion (S.isClosedEmbedding_incl true).isClosed_range
    (S.isClosedEmbedding_incl false).isClosed_range S.range_union S.isClosed_glued
    ((hsurf true).of_homeomorph (S.sideHomeomorph true))
    ((hsurf false).of_homeomorph (S.sideHomeomorph false))
    (fun y hy => S.sideHomeomorph_symm_mem_manifoldBoundary hsurf hbd true y ⟨y.1.2, hy⟩)
    (fun y hy => S.sideHomeomorph_symm_mem_manifoldBoundary hsurf hbd false y ⟨hy, y.1.2⟩)
    S.isTopologicalManifoldWithBoundary_glued_inter_seam (hc true) (hc₀ true) (hc false)
    (hc₀ false) (fun x y t e => ?_) (fun x t h => (hseam true x t ⟨(c true (x, t)).2, h⟩).2)
    (fun x t h => (hseam false x t ⟨h, (c false (x, t)).2⟩).1)
  obtain ⟨⟨a, ha⟩, rfl⟩ := (S.sideHomeomorph true).surjective x
  obtain ⟨⟨b, hb⟩, rfl⟩ := (S.sideHomeomorph false).surjective y
  simp only [sideHomeomorph_apply] at e
  obtain ⟨z, hz, rfl, rfl⟩ := (S.eq_iff a b).1 e
  simp only [c, Homeomorph.symm_apply_apply, IsEmbedding.toHomeomorph_apply_coe]
  rw [(S.surface true).width_torus z ha t ((abs_lt.2 t.2).trans_le (hreach true)),
    (S.surface false).width_torus _ hb t ((abs_lt.2 t.2).trans_le (hreach false)),
    ← hspeed z hz ha]
  exact (S.eq_iff _ _).2 ⟨(z.1, z.2 * Circle.exp ((S.surface true).speed z * t)), hz, rfl, rfl⟩

variable (hX : manifoldBoundary 3 X = range S.outer)

include hsurf hbd hreach hspeed hX in
/-- The boundary of the glued surface is its trace on the outer torus. -/
theorem mem_manifoldBoundary_glued_iff (x : S.glued) :
    x ∈ manifoldBoundary 2 S.glued ↔ (x : X) ∈ range S.outer := by
  have h := (S.isProperlyEmbeddedSurface_glued hsurf hbd hreach hspeed).1
  rw [← hX, h.isLocallyBicollared.mem_manifoldBoundary_iff h.isSurface]

include hsurf hbd hreach hspeed hX in
/-- If paths of the glued surface that are homotopic into the outer torus slide into it, the glued
surface is boundary π₁-injective. -/
theorem isBoundaryPi1Injective_glued
    (h : ∀ ⦃a b : S.glued⦄ (α : Path a b) (β : Path (a : X) b),
      (∀ t, β t ∈ range S.outer) →
      (α.map continuous_subtype_val).Homotopic β →
      ∃ δ : Path a b, (∀ t, (δ t : X) ∈ range S.outer) ∧ α.Homotopic δ) :
    IsBoundaryPi1Injective S.glued := by
  rintro a b - - α ⟨β, hβ, hαβ⟩
  obtain ⟨δ, hδ, hαδ⟩ := h α β (fun t => hX ▸ hβ t) hαβ
  exact ⟨δ, fun t => (S.mem_manifoldBoundary_glued_iff hsurf hbd hreach hspeed hX _).2 (hδ t),
    hαδ⟩

end

omit [T2Space X] in
/-- If every component of each side meets its torus, every component of the glued surface meets
the outer torus. -/
theorem connectedComponentIn_glued_meets_outer
    (hmeet : ∀ s, ∀ a ∈ (S.surface s).carrier,
      ∃ z, (S.surface s).torus z ∈ connectedComponentIn (S.surface s).carrier a)
    {x : X} (hx : x ∈ S.glued) : (connectedComponentIn S.glued x ∩ range S.outer).Nonempty := by
  obtain ⟨s, a, ha, rfl⟩ : ∃ s, ∃ a ∈ (S.surface s).carrier, S.incl s a = x := by
    rcases hx with ⟨a, ha, e⟩ | ⟨a, ha, e⟩
    exacts [⟨true, a, ha, e⟩, ⟨false, a, ha, e⟩]
  set P := S.surface s
  obtain ⟨z, hz⟩ := hmeet s a ha
  have hze : expPair ((z.1 : ℂ).arg, (z.2 : ℂ).arg) = z :=
    Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)
  rw [← hze] at hz
  obtain ⟨k, hk⟩ := (P.mem_iff _).1 (connectedComponentIn_subset _ _ hz)
  -- go along the line to the end of the seam
  have hline : P.plane (P.linePoint k (π / 2)) ∈ connectedComponentIn P.carrier a := by
    rw [connectedComponentIn_eq hz]
    refine (isPreconnected_range
      (P.plane.comp (P.linePoint k)).continuous).subset_connectedComponentIn
      ⟨(z.1 : ℂ).arg, ?_⟩ (range_subset_iff.2 (P.plane_linePoint_mem k)) ⟨π / 2, rfl⟩
    exact congrArg (fun q => P.torus (expPair q)) (Prod.ext rfl hk.symm)
  refine ⟨S.incl s (P.plane (P.linePoint k (π / 2))), ?_, ?_⟩
  · exact ((isPreconnected_connectedComponentIn.image _ (S.incl s).continuous.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn ha))
      (image_subset_iff.2 fun b hb =>
        (S.toGlued s ⟨b, connectedComponentIn_subset _ _ hb⟩).2)) (mem_image_of_mem _ hline)
  · refine (S.incl_mem_outer_iff s _).2 ⟨_, le_of_eq ?_, rfl⟩
    show seamSign s (expPair _) = 0
    rw [seamSign_expPair]
    simp [LineSurface.linePoint]

end SeamedLines

end Canon.ConnectedSumSurface

end
