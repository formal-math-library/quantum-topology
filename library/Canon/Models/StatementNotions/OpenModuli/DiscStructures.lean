/-
Complex structures on the closed disc.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.RiemannSurface.CayleyDisc
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Implant
import Canon.Lemmas.StatementNotions.OpenModuli.FreeSurface
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Complex structures on the closed disc

The closed disc has two different complex structures with the same orientation.  As surfaces without
open and closed boundaries they are isomorphic by the identity, which is not holomorphic.

## Main definitions

* `StatementNotions.OpenModuli.DiscStructures.disc`: the closed disc with a complex structure.
-/

open Set Manifold Canon.Models.CayleyDisc TopologicalSpace
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.DiscStructures

/-- The disc without one boundary point, which one chart covers. -/
def chartDisc : Opens Surface := ⟨{z | val z ≠ 1}, isOpen_ne.preimage continuous_val⟩

/-- A complex structure of the plane. -/
def stretchedI : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[2 * v 1, -(v 0 / 2)]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a v => by ext i; fin_cases i <;> simp <;> ring }

theorem stretchedI_stretchedI (v : Plane) : stretchedI (stretchedI v) = -v := by
  ext i
  fin_cases i <;> simp [stretchedI]
  ring

theorem exists_stretchedI_eq (v : Plane) :
    ∃ s t : ℝ, 0 < t ∧ stretchedI v = s • v + t • planeI v := by
  by_cases h : v = 0
  · exact ⟨0, 1, one_pos, by simp [h]⟩
  have hv : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra h'
    refine h ?_
    ext i
    fin_cases i
    · simpa using (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)] : v 0 ^ 2 = 0)
    · simpa using (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)] : v 1 ^ 2 = 0)
  refine ⟨3 / 2 * (v 0 * v 1) / (v 0 ^ 2 + v 1 ^ 2),
    (v 0 ^ 2 / 2 + 2 * v 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2),
    div_pos (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]) hv, ?_⟩
  ext i
  fin_cases i <;> simp [stretchedI, planeI] <;> field_simp <;> ring

theorem isComplexFamily_stretchedI :
    IsComplexFamily (n := 0) fun _ (_ : chartDisc) => stretchedI := by
  refine ⟨fun _ _ v => stretchedI_stretchedI v, fun p => (contMDiffAt_hom_bundle _).2
    ⟨contMDiffAt_snd, (contMDiffAt_const (c := stretchedI)).congr_of_eventuallyEq
      (.of_forall fun q => ?_)⟩⟩
  have hc : ∀ x : chartDisc, chartAt (EuclideanHalfSpace 2) x.1 = chart true := fun x =>
    congrArg chart (decide_eq_true x.2)
  have hc' : ∀ x y : chartDisc,
      achart (EuclideanHalfSpace 2) x = achart (EuclideanHalfSpace 2) y := fun x y =>
    Subtype.ext (by
      show (chartAt (EuclideanHalfSpace 2) x.1).subtypeRestr ⟨x⟩ =
        (chartAt (EuclideanHalfSpace 2) y.1).subtypeRestr ⟨y⟩
      rw [hc, hc])
  have hs : ∀ x y : chartDisc, x ∈ (chartAt (EuclideanHalfSpace 2) y).source := fun x y => by
    have h := mem_chart_source (EuclideanHalfSpace 2) x
    rwa [show chartAt (EuclideanHalfSpace 2) x = chartAt (EuclideanHalfSpace 2) y from
      congrArg Subtype.val (hc' x y)] at h
  refine (inTangentCoordinates_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (N := ExtendedSimplex 0 × chartDisc)
    Prod.snd Prod.snd (fun _ => stretchedI) (x₀ := p) (x := q) (hs _ _) (hs _ _)).trans ?_
  rw [hc' q.2 p.2]
  have h := (tangentBundleCore (𝓡∂ 2) chartDisc).coordChange_self
    (achart (EuclideanHalfSpace 2) p.2) q.2 (hs _ _)
  exact ContinuousLinearMap.ext fun v => (h _).trans (congrArg stretchedI (h v))

/-- The closed disc has another complex structure with the same orientation. -/
theorem exists_isComplexFamily : ∃ J : Surface → Plane →L[ℝ] Plane,
    IsComplexFamily (n := 0) (M := Surface) (fun _ => J) ∧
      (∀ x v, ∃ s t : ℝ, 0 < t ∧ J x v = s • v + t • planeI v) ∧ ∃ x v, J x v ≠ planeI v := by
  have := borderedRiemannSurface_opens chartDisc
  let f : SmoothBumpFunction (𝓡∂ 2) (pole false) := Classical.arbitrary _
  have hp : val (pole false) ≠ 1 := by
    rw [val_pole]
    norm_num [centre]
  have hf : tsupport f ⊆ {z | val z ≠ 1} := fun z hz => by
    have h := f.tsupport_subset_chartAt_source hz
    rwa [show chartAt (EuclideanHalfSpace 2) (pole false) = chart true from
      congrArg chart (decide_eq_true hp)] at h
  obtain ⟨T, hT, hT', hT0, hT1⟩ := exists_interpolation (M := chartDisc) (I := fun _ => planeI)
    (K := fun _ => stretchedI) (isComplexFamily_of_borderedRiemannSurface _ 0)
    isComplexFamily_stretchedI (fun _ v => exists_stretchedI_eq v) (χ := fun x => f x.1)
    (f.contMDiff.comp contMDiff_subtype_val)
  have hC : ⋃ _ : Unit, Subtype.val '' {p : chartDisc | p.1 ∈ tsupport f} = tsupport f := by
    rw [iUnion_const]
    refine Subset.antisymm ?_ fun z hz => ⟨⟨z, hf hz⟩, hz, rfl⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  obtain ⟨J, hJ, hJ0, hJ1⟩ := exists_implant (M := Surface) (I := fun _ => planeI)
    (isComplexFamily_of_borderedRiemannSurface _ 0) (ι := Unit) (P := chartDisc)
    (f := fun _ => Subtype.val) (fun _ => isLocalDiffeomorph_subtype_val _)
    (fun _ _ _ _ h => ⟨rfl, Subtype.ext h⟩) (T := fun _ => T) (fun _ => hT)
    (C := {p | p.1 ∈ tsupport f}) (hC.symm ▸ isClosed_tsupport f) (fun _ p hp v => by
      rw [mfderiv_opens_subtype_val, hT0 p (image_eq_zero_of_notMem_tsupport hp)]
      rfl)
  have key : ∀ (p : chartDisc) (v : Plane), T p v = J p.1 v := fun p v => by
    have h := hJ1 () p v
    rw [mfderiv_opens_subtype_val] at h
    exact h
  refine ⟨J, hJ, fun x v => ?_, pole false, !₂[1, 0], fun h' => ?_⟩
  · by_cases hx : val x = 1
    · refine ⟨0, 1, one_pos, ?_⟩
      rw [hJ0 x fun h => hf (hC.le h) hx, zero_smul, zero_add, one_smul]
    · obtain ⟨s, t, ht, e⟩ := hT' ⟨x, hx⟩ v
      exact ⟨s, t, ht, (key ⟨x, hx⟩ v).symm.trans e⟩
  · have h := key ⟨pole false, hp⟩ !₂[1, 0]
    rw [hT1 _ f.eq_one] at h
    have h1 : -((1 : ℝ) / 2) = -1 := congrArg (fun v : Plane => v 1) (h.trans h')
    norm_num at h1

variable {L : Type u}

/-- The closed disc with a complex structure and the label `a`, without open and closed
boundaries. -/
def disc {J : Surface → Plane →L[ℝ] Plane} (hJ : IsComplexFamily (n := 0) (M := Surface) fun _ => J)
    (a : L) : OpenClosedFamily (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L)
      ⟨0, 0, Fin.elim0, Fin.elim0⟩ 0 where
  carrier := Surface
  J _ := J
  isComplexFamily := hJ
  incoming i := isEmptyElim i
  isCollar_incoming i := isEmptyElim i
  tendsto_incoming i := isEmptyElim i
  incoming_ne i := isEmptyElim i
  outgoing i := isEmptyElim i
  isCollar_outgoing i := isEmptyElim i
  tendsto_outgoing i := isEmptyElim i
  outgoing_ne i := isEmptyElim i
  radius_le_radius i := isEmptyElim i
  isCompact_core _ := by
    refine IsClosed.isCompact (isClosed_compl_iff.2 ?_)
    convert isOpen_empty
    simp only [union_empty_iff, iUnion_eq_empty]
    exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  nonempty_boundary _ x := by
    rw [PreconnectedSpace.connectedComponent_eq_univ, univ_inter]
    exact .inl ⟨pole true, (mem_boundary_iff _).2 (norm_centre true)⟩
  label _ := a
  isLocallyConstant_label := IsLocallyConstant.const _
  label_incoming i := i.elim0
  label_outgoing i := i.elim0

variable {J I : Surface → Plane →L[ℝ] Plane}
  (hJ : IsComplexFamily (n := 0) (M := Surface) fun _ => J)
  (hI : IsComplexFamily (n := 0) (M := Surface) fun _ => I) (a : L)

theorem mfderiv_id_apply (x : Surface) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : Surface => x) x v = v := by
  rw [show mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : Surface => x) x =
    ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 2) x) from mfderiv_id]
  rfl

/-- Complex structures with the same orientation give isomorphic discs. -/
theorem isIso_disc (h : ∀ x v, ∃ s t : ℝ, 0 < t ∧ J x v = s • v + t • I x v) :
    OpenClosedFamily.IsIso (disc hJ a) (disc hI a) fun _ x => x := by
  refine ⟨⟨.refl _, fun _ x v => ?_, fun _ _ _ _ => rfl⟩, fun _ => Function.surjective_id,
    fun _ x hx => absurd (.inl ⟨?_⟩) hx, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  · obtain ⟨s, t, ht, e⟩ := h x v
    exact ⟨s, t, ht, (mfderiv_id_apply x _).trans (e.trans
      (congrArg₂ (fun v w => s • v + t • I x w) (mfderiv_id_apply x v)
        (mfderiv_id_apply x v)).symm)⟩
  · exact (Homeomorph.setCongr
      (PreconnectedSpace.connectedComponent_eq_univ (X := Surface) x)).trans
        (Homeomorph.Set.univ Surface)

/-- The identity is holomorphic only where the complex structures agree. -/
theorem eq_of_isHolomorphicAt {b : ExtendedSimplex 0} {x : Surface}
    (h : (disc hJ a).IsHolomorphicAt (disc hI a) (fun _ x => x) b x) (v : Plane) :
    J x v = I x v :=
  (mfderiv_id_apply x _).symm.trans ((h v).trans (congrArg (I x) (mfderiv_id_apply x v)))

end StatementNotions.OpenModuli.DiscStructures

end
