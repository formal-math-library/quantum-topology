/-
The half-edges at a vertex of a web passed over each other.
-/
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Skein.SLnCut.Diffeotopy
import Canon.Lemmas.Skein.SLnWeb.LooseWebs
import Canon.Lemmas.Skein.SLnWeb.Passage
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Passing the half-edges at a vertex of a web over each other

Near a vertex of an `n`-web every half-edge is moved by an isotopy of its own.  The isotopies come
from `Skein.exists_passage` in a chart in which the framing at the vertex is vertical.

## Main definitions and results

* `Skein.fromEnd`: the time of an edge counted from one of its ends.
* `Skein.exists_verticalChart`: a chart about a point of a thickened surface in which a given
  tangent vector is vertical.
* `Skein.IsWebParam.exists_vertexPassage`: the isotopies.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- Around a point over the interior of a surface there is a chart of the thickened surface onto
`ℂ × ℝ` in which a given tangent vector is vertical. -/
theorem exists_verticalChart (hE : Module.finrank ℝ E = 2) {p : S × ℝ} (hp : p.1 ∈ I.interior S)
    {f : E × ℝ} (hf : f ≠ 0) {U : Set (S × ℝ)} (hU : U ∈ 𝓝 p) :
    ∃ (κ : OpenPartialHomeomorph (S × ℝ) (ℂ × ℝ)) (D : (E × ℝ) ≃L[ℝ] ℂ × ℝ),
      p ∈ κ.source ∧ κ p = 0 ∧ κ.source ⊆ U ∧ κ.target = univ ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ κ κ.source ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ κ.symm ∧
      HasMFDerivAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ p (D : (E × ℝ) →L[ℝ] ℂ × ℝ) ∧
      HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (I.prod 𝓘(ℝ, ℝ)) κ.symm 0 (D.symm : (ℂ × ℝ) →L[ℝ] E × ℝ) ∧
      D f = (0, 1) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by lia)
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (E × ℝ) := by
    simp [hE]
  have h3' : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (ℂ × ℝ) := by
    simp [Complex.finrank_real_complex]
  have hint : (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint p := by
    show p ∈ (I.prod 𝓘(ℝ, ℝ)).interior (S × ℝ)
    rw [ModelWithCorners.interior_prod]
    exact ⟨hp, BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨κ, hpκ, hκ0, hκU, hκt, hκs, hκi, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := I.prod 𝓘(ℝ, ℝ))
      (ContinuousLinearEquiv.ofFinrankEq h3) hint hU
  have hκd : κ.MDifferentiable (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) :=
    ⟨hκs.mdifferentiableOn (by simp), (hκi.mdifferentiable (by simp)).mdifferentiableOn⟩
  let D₀ : (E × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := hκd.mfderiv hpκ
  have hD₀ : HasMFDerivAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) κ p
      (D₀ : (E × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := (hκd.mdifferentiableAt hpκ).hasMFDerivAt
  have hD₀' : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) κ.symm 0
      (D₀.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] E × ℝ) := by
    rw [← hκ0]
    exact (hκd.mdifferentiableAt_symm (κ.map_source hpκ)).hasMFDerivAt
  let L := ContinuousLinearEquiv.ofFinrankEq h3'
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (x := L (D₀ f)) (y := ((0 : ℂ), (1 : ℝ))) (by simpa using hf) (by simp)
  let B := L.trans A
  refine ⟨κ.transHomeomorph B.toHomeomorph, D₀.trans B, hpκ, ?_, hκU, ?_,
    B.contDiff.contMDiff.comp_contMDiffOn hκs, fun z => ?_, ?_, ?_, hA⟩
  · show B (κ p) = 0
    rw [hκ0, map_zero]
  · simp [hκt]
  · have hB : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B.symm z :=
      B.symm.toDiffeomorph.isLocalDiffeomorph z
    have hκ' : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ∞ κ.symm
        (B.symm z) :=
      ⟨⟨κ.symm.toPartialEquiv, κ.open_target, κ.open_source, hκi.contMDiffOn, hκs⟩,
        show _ ∈ κ.target from hκt.symm ▸ mem_univ _, fun _ _ => rfl⟩
    exact IsLocalDiffeomorphAt.comp _ _ hB hκ'
  · exact B.hasFDerivAt.hasMFDerivAt.comp p hD₀
  · have hB0 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) κ.symm (B.symm 0)
        (D₀.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] E × ℝ) := by rwa [map_zero]
    exact hB0.comp 0 B.symm.hasFDerivAt.hasMFDerivAt

/-- The time of an edge counted from one of its ends. -/
def fromEnd : Bool → ℝ → ℝ
  | false, t => t
  | true, t => 1 - t

/-- Counting from an end is an involution. -/
theorem fromEnd_fromEnd (b : Bool) (t : ℝ) : fromEnd b (fromEnd b t) = t := by
  cases b <;> simp [fromEnd]

/-- The end itself has the time `0`. -/
theorem fromEnd_zero (b : Bool) : fromEnd b 0 = endTime b := by
  cases b <;> simp [fromEnd, endTime]

/-- The times from an end are those of the edge. -/
theorem fromEnd_mem (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : fromEnd b t ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact ht
  · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩

/-- The time from an end depends smoothly on the time. -/
theorem contDiff_fromEnd (b : Bool) : ContDiff ℝ ∞ (fromEnd b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- The time from an end depends continuously on the time. -/
theorem continuous_fromEnd (b : Bool) : Continuous (fromEnd b) :=
  (contDiff_fromEnd b).continuous

/-- The direction in which the time from an end runs. -/
def fromEndSign : Bool → ℝ
  | false => 1
  | true => -1

/-- The derivative of the time from an end. -/
theorem hasDerivAt_fromEnd (b : Bool) (t : ℝ) : HasDerivAt (fromEnd b) (fromEndSign b) t := by
  cases b
  · exact hasDerivAt_id t
  · exact (hasDerivAt_id t).const_sub 1

/-- About a vertex of a loose web there is a neighbourhood which no circle meets, and which the
edges meet only near their ends at the vertex. -/
theorem IsLooseWebParam.exists_nhds_vertex [T2Space S] (h : IsLooseWebParam n c e)
    (x₀ : Fin nE × Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 (endFrame e x₀).proj, (∀ i t, (c i t).proj ∉ U) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ U →
        ∃ b, (endFrame e (j, b)).proj = (endFrame e x₀).proj ∧ fromEnd b t < δ := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  have hcirc : ∀ i, IsCompact (range fun t => (c i t).proj) := fun i => by
    have hp : Function.Periodic (fun t => (c i t).proj) 1 := fun t => by
      show (c i (t + 1)).proj = _
      rw [(h1 i).2.1]
    have hc : Continuous fun t => (c i t).proj := continuousOn_univ.1 (h1 i).1.1.continuousOn
    rw [← hp.image_Icc one_pos 0]
    exact isCompact_Icc.image hc
  have hedge : ∀ j, IsCompact ((fun t => (e j t).proj) '' (Icc (0 : ℝ) 1 \
      ⋃ b ∈ {b | (endFrame e (j, b)).proj = (endFrame e x₀).proj}, fromEnd b ⁻¹' Iio δ)) :=
    fun j => (isCompact_Icc.diff (isOpen_biUnion fun b _ =>
      isOpen_Iio.preimage (continuous_fromEnd b))).image_of_continuousOn
        ((h2 j).1.1.continuousOn.mono sdiff_subset)
  have hend : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  refine ⟨((⋃ i, range fun t => (c i t).proj) ∪ ⋃ j, (fun t => (e j t).proj) '' (Icc (0 : ℝ) 1 \
      ⋃ b ∈ {b | (endFrame e (j, b)).proj = (endFrame e x₀).proj}, fromEnd b ⁻¹' Iio δ))ᶜ,
    ((isCompact_iUnion hcirc).union (isCompact_iUnion hedge)).isClosed.isOpen_compl.mem_nhds ?_,
    fun i t hm => hm (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩)), fun j t ht hm => ?_⟩
  · rintro (hm | hm)
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
      exact h4 i x₀.1 t (endTime x₀.2) (hend _) ht
    · obtain ⟨j, t, ⟨ht, hn⟩, heq⟩ := mem_iUnion.1 hm
      have hb : ∃ b, t = endTime b ∧ (endFrame e (j, b)).proj = (endFrame e x₀).proj := by
        have htb : ∃ b, t = endTime b := by
          rcases h5 j x₀.1 t ht (endTime x₀.2) (hend _) heq with h' | h'
          · exact ⟨x₀.2, h'.2⟩
          · rcases h'.1 with h' | h'
            · exact ⟨false, h'⟩
            · exact ⟨true, h'⟩
        obtain ⟨b, rfl⟩ := htb
        exact ⟨b, rfl, heq⟩
      obtain ⟨b, rfl, hb⟩ := hb
      refine hn (mem_biUnion hb ?_)
      show fromEnd b (endTime b) < δ
      rwa [← fromEnd_zero, fromEnd_fromEnd]
  · by_contra hcon
    refine hm (Or.inr (mem_iUnion.2 ⟨j, t, ⟨ht, fun hu => hcon ?_⟩, rfl⟩))
    obtain ⟨b, hb, hlt⟩ := mem_iUnion₂.1 hu
    exact ⟨b, hb, hlt⟩

/-- The half-edges at a vertex begin in any neighbourhood of it. -/
theorem IsLooseWebParam.exists_initialSegment (h : IsLooseWebParam n c e) {p : S × ℝ}
    {U : Set (S × ℝ)} (hU : U ∈ 𝓝 p) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ x, (endFrame e x).proj = p → ∀ t ∈ Icc 0 δ,
      (e x.1 (fromEnd x.2 t)).proj ∈ U := by
  have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ x, (endFrame e x).proj = p →
      (e x.1 (fromEnd x.2 t)).proj ∈ U := by
    refine Filter.eventually_all.2 fun x => ?_
    by_cases hx : (endFrame e x).proj = p
    · have hc : ContinuousWithinAt (fun t => (e x.1 (fromEnd x.2 t)).proj) (Icc 0 1) 0 :=
        (h.2.1 x.1).1.1.continuousOn.comp (continuous_fromEnd x.2).continuousOn
          (fun t ht => fromEnd_mem x.2 ht) 0 (left_mem_Icc.2 zero_le_one)
      have h0 : U ∈ 𝓝 (e x.1 (fromEnd x.2 0)).proj := by
        rw [fromEnd_zero]
        exact hx ▸ hU
      have hmem := hc.eventually_mem h0
      rw [nhdsWithin_Icc_eq_nhdsGE one_pos] at hmem
      exact hmem.mono fun t ht _ => ht
    · exact .of_forall fun t h' => absurd h' hx
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
  exact ⟨min u (1 / 3), lt_min hu (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun x hx t ht => hsub ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ x hx⟩

/-- The derivative of an edge at one of its ends, read in a chart and counted from the end. -/
theorem IsWebParam.hasDerivWithinAt_chart (h : IsWebParam n c e) {κ : S × ℝ → ℂ × ℝ}
    {D : (E × ℝ) →L[ℝ] ℂ × ℝ} {p : S × ℝ} (hκ : HasMFDerivAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ p D)
    {x : Fin nE × Bool} (hx : (endFrame e x).proj = p) {δ : ℝ} (hδ : δ ≤ 1) :
    HasDerivWithinAt (fun t => κ (e x.1 (fromEnd x.2 t)).proj)
      (fromEndSign x.2 • D (endVelocity e x)) (Icc 0 δ) 0 := by
  subst hx
  have hend : endTime x.2 ∈ Icc (0 : ℝ) 1 := by cases x.2 <;> simp [endTime]
  have hg := (((h.2.1 x.1).1.1 _ hend).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h1 : HasDerivWithinAt (fun t => κ (e x.1 t).proj) (D (endVelocity e x)) (Icc 0 1)
      (fromEnd x.2 0) := by
    rw [fromEnd_zero]
    have h2 : HasFDerivWithinAt (fun t => κ (e x.1 t).proj)
        (D.comp (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (e x.1 t).proj) (Icc 0 1)
          (endTime x.2) : ℝ →L[ℝ] E × ℝ)) (Icc 0 1) (endTime x.2) :=
      (hκ.comp_hasMFDerivWithinAt (endTime x.2) hg).hasFDerivWithinAt
    exact h2.hasDerivWithinAt
  exact h1.scomp 0 (hasDerivAt_fromEnd x.2 0).hasDerivWithinAt
    fun t ht => fromEnd_mem x.2 ⟨ht.1, ht.2.trans hδ⟩

/-- The sign is not zero. -/
theorem fromEndSign_ne_zero (b : Bool) : fromEndSign b ≠ 0 := by
  cases b <;> simp [fromEndSign]

omit [IsManifold I ∞ S] in
/-- A map which fixes the base point of a tangent vector, and whose differential fixes the vector,
fixes it in the tangent bundle. -/
theorem tangentMap_eq_self {Φ : S × ℝ → S × ℝ} {F : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h0 : Φ F.proj = F.proj)
    (h1 : (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ F.proj F.2 : E × ℝ) = F.2) :
    tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ F = F :=
  Bundle.TotalSpace.ext h0 (heq_of_eq h1)

omit [IsManifold I ∞ S] in
/-- The differentials of maps with the same germ agree. -/
theorem tangentMap_congr {Φ Φ' : S × ℝ → S × ℝ} {F : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : Φ =ᶠ[𝓝 F.proj] Φ') : tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ F =
      tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ' F :=
  Bundle.TotalSpace.ext h.eq_of_nhds
    (heq_of_eq (congrArg (fun L : (E × ℝ) →L[ℝ] E × ℝ => L F.2) h.mfderiv_eq))

/-- **Passing the half-edges at a vertex over each other.**  In any neighbourhood of a vertex of a
web there are isotopies, one for every half-edge, which fix the vertex and its framing, never let
two half-edges meet, and at the end have permuted the directions of the half-edges, seen along the
framing, as prescribed. -/
theorem IsWebParam.exists_vertexPassage [T2Space S] (hE : Module.finrank ℝ E = 2)
    (h : IsWebParam n c e) (σ : Equiv.Perm (Fin nE × Bool))
    (hσ : ∀ x, (endFrame e (σ x)).proj = (endFrame e x).proj) {p : S × ℝ}
    (hp : p.1 ∈ I.interior S) {x₀ : Fin nE × Bool} (hx₀ : (endFrame e x₀).proj = p)
    {U : Set (S × ℝ)} (hU : U ∈ 𝓝 p) :
    ∃ (B : Set (S × ℝ))
      (Ξ : Fin nE × Bool → ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)),
      B ⊆ U ∧ IsClosed B ∧
      (∀ x, ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        fun q : ℝ × S × ℝ => Ξ x q.1 q.2) ∧
      (∀ x m, Ξ x 0 m = m) ∧ (∀ x u, ∀ m ∉ B, Ξ x u m = m) ∧ (∀ i t, (c i t).proj ∉ B) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ B →
        ∃ b, (endFrame e (j, b)).proj = p) ∧
      ∀ x, (endFrame e x).proj = p →
        (∀ u, tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ξ x u) (endFrame e x) =
          endFrame e x) ∧
        (∀ y, y ≠ x → (endFrame e y).proj = p → ∀ u ∈ Icc (0 : ℝ) 1,
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
            Ξ x u (e x.1 t).proj = Ξ y u (e y.1 t').proj → (e x.1 t).proj = (e y.1 t').proj) ∧
        ∃ a r : ℝ, 0 < a ∧ (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ξ x 1)
          (endFrame e x).proj (endVelocity e x) : E × ℝ) =
            a • endVelocity e (σ x) + r • endFraming e x := by
  have hend : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hvert : ∀ y, (endFrame e y).proj = p → endFrame e y = endFrame e x₀ := fun y hy =>
    ((h.2.2.2.2.2.2.2 x₀ (hx₀ ▸ hp)).2 y (hy.trans hx₀.symm)).2.1
  have hbool : ∀ y, (endFrame e y).proj = p → y.2 = x₀.2 := fun y hy =>
    ((h.2.2.2.2.2.2.2 x₀ (hx₀ ▸ hp)).2 y (hy.trans hx₀.symm)).1
  set f : E × ℝ := endFraming e x₀ with hfdef
  have hfr : ∀ y, (endFrame e y).proj = p → endFraming e y = f := fun y hy => by
    rw [hfdef]
    unfold endFraming
    rw [hvert y hy]
  have hlin : ∀ x, LinearIndependent ℝ ![endVelocity e x, endFraming e x] := fun x =>
    (h.2.1 x.1).1.2.2 _ (hend x.2)
  have hf : f ≠ 0 := (hlin x₀).ne_zero 1
  obtain ⟨κ, D, hpκ, hκ0, hκU, hκt, -, hκi, hκD, hκD', hDf⟩ :=
    exists_verticalChart hE hp hf hU
  have hfst : ∀ a b : E × ℝ, (D a).1 = (D b).1 → ∃ r : ℝ, a = b + r • f := fun a b hab => by
    refine ⟨(D a).2 - (D b).2, D.injective ?_⟩
    rw [map_add, map_smul, hDf]
    refine Prod.ext ?_ ?_
    · simpa using hab
    · simp
  obtain ⟨δ, hδ, hδ1, hδs⟩ := (isWebParam_iff_isLooseWebParam.1 h).1.exists_initialSegment
    (κ.open_source.mem_nhds hpκ)
  replace hδ1 : δ < 1 := hδ1.trans (by norm_num)
  obtain ⟨U', hU', hcU', heU'⟩ :=
    (isWebParam_iff_isLooseWebParam.1 h).1.exists_nhds_vertex x₀ hδ
  obtain ⟨r, hr, hrU'⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (0 : ℂ × ℝ) r, κ.symm z ∈ U' := by
    have h0 : κ.symm 0 = p := by rw [← hκ0, κ.left_inv hpκ]
    exact Metric.mem_nhds_iff.1 (hκi.contMDiff.continuous.continuousAt (by
      rw [h0]
      exact hx₀ ▸ hU'))
  let X := {x : Fin nE × Bool // (endFrame e x).proj = p}
  let γ : X → ℝ → ℂ × ℝ := fun x t => κ (e x.1.1 (fromEnd x.1.2 t)).proj
  let v : X → ℂ × ℝ := fun x => fromEndSign x.1.2 • D (endVelocity e x.1)
  have hγ0 : ∀ x, γ x 0 = 0 := fun x => by
    show κ (e x.1.1 (fromEnd x.1.2 0)).proj = 0
    rw [fromEnd_zero]
    show κ (endFrame e x.1).proj = 0
    rw [x.2, hκ0]
  have hγ : ∀ x, ContinuousOn (γ x) (Icc 0 δ) := fun x =>
    κ.continuousOn.comp ((h.2.1 x.1.1).1.1.continuousOn.comp (continuous_fromEnd _).continuousOn
      fun t ht => fromEnd_mem _ ⟨ht.1, ht.2.trans hδ1.le⟩) fun t ht => hδs x.1 x.2 t ht
  have hv : ∀ x, HasDerivWithinAt (γ x) (v x) (Icc 0 δ) 0 := fun x =>
    h.hasDerivWithinAt_chart hκD x.2 hδ1.le
  have hne : ∀ x, (v x).1 ≠ 0 := fun x hx => by
    have hx' : (D (endVelocity e x.1)).1 = 0 :=
      (smul_eq_zero.1 hx).resolve_left (fromEndSign_ne_zero _)
    obtain ⟨s, hs⟩ := hfst (endVelocity e x.1) 0 (by rw [hx', map_zero]; rfl)
    refine one_ne_zero (LinearIndependent.pair_iff.1 (hlin x.1) 1 (-s) ?_).1
    rw [hfr x.1 x.2, one_smul, hs, zero_add, neg_smul, add_neg_cancel]
  have hIoo : ∀ b, ∀ t ∈ Ioc 0 δ, fromEnd b t ≠ 0 ∧ fromEnd b t ≠ 1 := by
    rintro (_ | _) t ht <;> constructor <;> intro h' <;> simp only [fromEnd] at h' <;>
      linarith [ht.1, ht.2]
  have hpos : ∀ x, ∀ t ∈ Ioc 0 δ, γ x t ≠ 0 := fun x t ht h0 => by
    have h1 : (e x.1.1 (fromEnd x.1.2 t)).proj = (e x.1.1 (endTime x.1.2)).proj :=
      (κ.injOn (hδs x.1 x.2 t ⟨ht.1.le, ht.2⟩) hpκ (h0.trans hκ0.symm)).trans x.2.symm
    rcases h.2.2.2.2.1 _ _ _ (fromEnd_mem _ ⟨ht.1.le, ht.2.trans hδ1.le⟩) _ (hend _) h1 with
      h2 | h2
    · rw [← fromEnd_zero] at h2
      have := congrArg (fromEnd x.1.2) h2.2
      rw [fromEnd_fromEnd, fromEnd_fromEnd] at this
      exact ht.1.ne' this
    · exact h2.1.elim (hIoo _ t ht).1 (hIoo _ t ht).2
  have hX : ∀ x y : X, x.1.1 = y.1.1 → x = y := fun x y hxy =>
    Subtype.ext (Prod.ext hxy ((hbool x.1 x.2).trans (hbool y.1 y.2).symm))
  have hdis : ∀ x y, x ≠ y → ∀ t ∈ Ioc 0 δ, ∀ t' ∈ Ioc 0 δ, γ x t ≠ γ y t' :=
    fun x y hxy t ht t' ht' heq => by
      have h1 := κ.injOn (hδs x.1 x.2 t ⟨ht.1.le, ht.2⟩) (hδs y.1 y.2 t' ⟨ht'.1.le, ht'.2⟩) heq
      rcases h.2.2.2.2.1 _ _ _ (fromEnd_mem _ ⟨ht.1.le, ht.2.trans hδ1.le⟩) _
        (fromEnd_mem _ ⟨ht'.1.le, ht'.2.trans hδ1.le⟩) h1 with h2 | h2
      · exact hxy (hX x y h2.1)
      · exact h2.1.elim (hIoo _ t ht).1 (hIoo _ t ht).2
  have hdir : ∀ x y, x ≠ y → ∀ a : ℝ, 0 < a → (v y).1 ≠ a • (v x).1 := fun x y hxy a ha heq => by
    have hs : fromEndSign y.1.2 = fromEndSign x.1.2 := by rw [hbool x.1 x.2, hbool y.1 y.2]
    have h1 : (D (endVelocity e y.1)).1 = (D (a • endVelocity e x.1)).1 := by
      refine smul_right_injective ℂ (fromEndSign_ne_zero y.1.2) ?_
      rw [map_smul]
      show (v y).1 = fromEndSign y.1.2 • a • (D (endVelocity e x.1)).1
      rw [heq, hs, smul_comm]
      rfl
    obtain ⟨s, hs'⟩ := hfst _ _ h1
    have hxp : (endFrame e x.1).proj.1 ∈ I.interior S := by rwa [x.2]
    refine ((((h.2.2.2.2.2.2.2 x.1 hxp).2 y.1 (y.2.trans x.2.symm)).2.2).resolve_left
      fun h' => hxy (Subtype.ext h'.symm)) a s ha ?_
    rw [hfr x.1 x.2]
    exact hs'
  obtain ⟨C, φ, hCr, hφ, hφ0, hφd, hφ1⟩ := exists_passage γ v hδ hr hγ hγ0 hv hne hpos hdis
    hdir (σ.subtypePerm fun x => by rw [hσ])
  -- the isotopies implanted in the chart
  have hinj : Function.Injective κ.symm := fun a b hab => by
    rw [← κ.right_inv (show a ∈ κ.target from hκt ▸ mem_univ a), hab,
      κ.right_inv (hκt ▸ mem_univ b)]
  have himp : ∀ x : Fin nE × Bool,
      ∃ Ξ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun q : ℝ × S × ℝ => Ξ q.1 q.2) ∧
        (∀ m, Ξ 0 m = m) ∧ (∀ u, ∀ m ∉ κ.symm '' C, Ξ u m = m) ∧
        ∀ hx : (endFrame e x).proj = p, ∀ u z, Ξ u (κ.symm z) = κ.symm (φ ⟨x, hx⟩ u z) := by
    intro x
    by_cases hx : (endFrame e x).proj = p
    · have hsm : ∀ {k : ℝ → ℂ × ℝ → ℂ × ℝ}, CompactFamily.IsIsotopy C k →
          ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ × ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ fun q : ℝ × ℂ × ℝ => k q.1 q.2 := by
        intro k hk
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hk.contDiff.contMDiff
      have hφx := hφ ⟨x, hx⟩
      obtain ⟨Ξ, h1, h2, h3, h4⟩ := Manifold.exists_diffeomorph_family_implant hinj hκi
        hφx.isCompact (hsm hφx) (hsm hφx.inverse)
        (fun u => Function.rightInverse_invFun (hφx.bijective u).2)
        (fun u => Function.leftInverse_invFun (hφx.bijective u).1) hφx.zero hφx.eq_self
      exact ⟨Ξ, h1, h2, h4, fun _ => h3⟩
    · exact ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
        fun h => absurd h hx⟩
  choose Ξ hΞs hΞ0 hΞB hΞφ using himp
  have hBcl : IsClosed (κ.symm '' C) :=
    ((hφ ⟨x₀, hx₀⟩).isCompact.image hκi.contMDiff.continuous).isClosed
  have hκp : κ.symm 0 = p := by rw [← hκ0, κ.left_inv hpκ]
  have hBU' : κ.symm '' C ⊆ U' := by
    rintro _ ⟨z, hz, rfl⟩
    exact hrU' z (hCr hz)
  have hder : ∀ x (hx : (endFrame e x).proj = p) u,
      HasMFDerivAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ξ x u) p
        ((D.symm : (ℂ × ℝ) →L[ℝ] E × ℝ).comp
          ((fderiv ℝ (φ ⟨x, hx⟩ u) 0).comp (D : (E × ℝ) →L[ℝ] ℂ × ℝ))) := fun x hx u => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (φ ⟨x, hx⟩ u) (κ p)
        (fderiv ℝ (φ ⟨x, hx⟩ u) 0) := by
      rw [hκ0]
      exact (((hφ _).contDiff_apply u).differentiable (by simp) 0).hasFDerivAt.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (I.prod 𝓘(ℝ, ℝ)) κ.symm (φ ⟨x, hx⟩ u (κ p))
        (D.symm : (ℂ × ℝ) →L[ℝ] E × ℝ) := by
      rw [hκ0, (hφ0 _ u).1]
      exact hκD'
    refine (h2.comp p (h1.comp p hκD)).congr_of_eventuallyEq ?_
    filter_upwards [κ.open_source.mem_nhds hpκ] with m hm
    show Ξ x u m = κ.symm (φ ⟨x, hx⟩ u (κ m))
    rw [← hΞφ, κ.left_inv hm]
  have hpres : ∀ x u m, Ξ x u m ∈ κ.symm '' C ↔ m ∈ κ.symm '' C := fun x u m => by
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · by_contra hn
      rw [hΞB x u m hn] at hm
      exact hn hm
    · by_contra hn
      have h2 : Ξ x u m = m := (Ξ x u).injective (hΞB x u _ hn)
      rw [h2] at hn
      exact hn hm
  have hseg : ∀ x (hx : (endFrame e x).proj = p), ∀ t ∈ Icc (0 : ℝ) 1,
      (e x.1 t).proj ∈ κ.symm '' C → ∃ s ∈ Icc 0 δ, (e x.1 t).proj = κ.symm (γ ⟨x, hx⟩ s) := by
    intro x hx t ht hm
    obtain ⟨b, hb, hlt⟩ := heU' x.1 t ht (hBU' hm)
    have hbx : b = x.2 := (hbool (x.1, b) (hb.trans hx₀)).trans (hbool x hx).symm
    subst hbx
    have hs : fromEnd x.2 t ∈ Icc 0 δ := ⟨(fromEnd_mem _ ht).1, hlt.le⟩
    refine ⟨fromEnd x.2 t, hs, ?_⟩
    show _ = κ.symm (κ (e x.1 (fromEnd x.2 (fromEnd x.2 t))).proj)
    rw [κ.left_inv (hδs x hx _ hs), fromEnd_fromEnd]
  refine ⟨κ.symm '' C, Ξ, ?_, hBcl, hΞs, hΞ0, hΞB, fun i t hm => hcU' i t (hBU' hm),
    fun j t ht hm => ?_, fun x hx => ⟨fun u => ?_, fun y hyx hy u hu t ht t' ht' heq => ?_, ?_⟩⟩
  · rintro _ ⟨z, -, rfl⟩
    exact hκU (κ.map_target (hκt ▸ mem_univ z))
  · obtain ⟨b, hb, -⟩ := heU' j t ht (hBU' hm)
    exact ⟨b, hb.trans hx₀⟩
  · refine tangentMap_eq_self ?_ ?_
    · rw [hx, ← hκp, hΞφ x hx, (hφ0 _ u).1]
    · have h1 : ∀ q, q = p →
          (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ξ x u) q f : E × ℝ) = f := by
        rintro q rfl
        rw [(hder x hx u).mfderiv]
        show D.symm (fderiv ℝ (φ ⟨x, hx⟩ u) 0 (D f)) = f
        rw [hDf, (hφ0 _ u).2, ← hDf, D.symm_apply_apply]
      have h2 := h1 _ hx
      rw [← hfr x hx] at h2
      exact h2
  · by_cases ha : (e x.1 t).proj ∈ κ.symm '' C
    · have ha' : (e y.1 t').proj ∈ κ.symm '' C := by
        rwa [← hpres y u, ← heq, hpres x u]
      obtain ⟨s, hs, hxs⟩ := hseg x hx t ht ha
      obtain ⟨s', hs', hys⟩ := hseg y hy t' ht' ha'
      rw [hxs, hys, hΞφ x hx, hΞφ y hy] at heq
      have heq' := hinj heq
      rw [hxs, hys]
      congr 1
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0, hγ0, (hφ0 _ u).1] at heq'
        rw [← h0, hγ0]
        exact ((hφ ⟨y, hy⟩).bijective u).1 ((hφ0 _ u).1.trans heq')
      rcases hs'.1.eq_or_lt with h0' | h0'
      · rw [← h0', hγ0, (hφ0 _ u).1] at heq'
        rw [← h0', hγ0]
        exact ((hφ ⟨x, hx⟩).bijective u).1 (heq'.trans (hφ0 _ u).1.symm)
      · exact absurd heq' (hφd ⟨x, hx⟩ ⟨y, hy⟩ (fun h' => hyx (congrArg Subtype.val h').symm)
          u hu s ⟨h0, hs.2⟩ s' ⟨h0', hs'.2⟩)
    · have ha' : (e y.1 t').proj ∉ κ.symm '' C := by
        rwa [← hpres y u, ← heq, hpres x u]
      rwa [hΞB x u _ ha, hΞB y u _ ha'] at heq
  · obtain ⟨a, ha, heq⟩ := hφ1 ⟨x, hx⟩
    have hσx : (endFrame e (σ x)).proj = p := (hσ x).trans hx
    have hs : fromEndSign (σ x).2 = fromEndSign x.2 := by rw [hbool x hx, hbool _ hσx]
    have h1 : (D (D.symm (fderiv ℝ (φ ⟨x, hx⟩ 1) 0 (D (endVelocity e x))))).1 =
        (D (a • endVelocity e (σ x))).1 := by
      refine smul_right_injective ℂ (fromEndSign_ne_zero x.2) ?_
      rw [D.apply_symm_apply, map_smul]
      have h2 : (fderiv ℝ (φ ⟨x, hx⟩ 1) 0 (fromEndSign x.2 • D (endVelocity e x))).1 =
        a • (fromEndSign (σ x).2 • D (endVelocity e (σ x))).1 := heq
      rw [map_smul, hs] at h2
      show fromEndSign x.2 • _ = fromEndSign x.2 • a • (D (endVelocity e (σ x))).1
      rw [smul_comm]
      exact h2
    obtain ⟨s, hs'⟩ := hfst _ _ h1
    refine ⟨a, s, ha, ?_⟩
    rw [hfr x hx, ← hs']
    have h3 : ∀ q, q = p → (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ξ x 1) q
        (endVelocity e x) : E × ℝ) =
          D.symm (fderiv ℝ (φ ⟨x, hx⟩ 1) 0 (D (endVelocity e x))) := by
      rintro q rfl
      rw [(hder x hx 1).mfderiv]
      rfl
    exact h3 _ hx

end Skein
