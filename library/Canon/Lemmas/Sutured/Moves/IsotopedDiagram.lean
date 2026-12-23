/-
An isotopy of the upper circles of a balanced diagram gives a balanced diagram.
-/
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.DiagramOfField.Push
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Sutured.DiagramMove

/-!
# Isotopic diagrams

An isotopy of compact support of the surface of a balanced diagram, applied to the upper circles,
is carried out by the gradient-like field.  If the moved circles still cross the lower ones
transversally they form a balanced diagram, isotopic to the given one.

## Main results

* `Sutured.IsGradientLike.abs_lt_one_of_zero`: no zero is at an extreme height.
* `Sutured.BalancedDiagram.pushedDiagram`: the diagram of a pushed field.
* `Sutured.BalancedDiagram.exists_diagram_of_pushedField`: it is isotopic to the given one.
* `Sutured.BalancedDiagram.exists_isotoped_upper`: the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Manifold3 (circleSet IsAdmissibleDiagram)

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}
  {a b : Fin d → M}

/-- The zeros of a gradient-like field are saddles, so none of them is at an extreme height: along
the first axis the height is greater at the zero, along the last one smaller. -/
theorem IsGradientLike.abs_lt_one_of_zero (hgl : IsGradientLike γ w f a b) {p : M}
    (hp : w p = 0) : |f p| < 1 := by
  obtain ⟨-, hf, -, hzero, hlz, huz, ⟨hlev, -, -, -⟩, hinc, -⟩ := id hgl
  obtain ⟨k, hk, hk', hz⟩ : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ HasStandardZero w p k := by
    rcases (hzero p).1 hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [⟨1, le_rfl, one_le_two, (hlz i).1⟩, ⟨2, one_le_two, le_rfl, (huz j).1⟩]
  obtain ⟨Φ, hpΦ, hΦp, hΦi, hΦs, hΦs', hread⟩ := hz.exists_centred_reading isOpen_univ (mem_univ p)
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => f (Φ.symm x) with hg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target 0 (hΦp ▸ Φ.map_source hpΦ)
  have hgd : ∀ x ∈ Φ.target, HasFDerivAt g (fderiv ℝ g x) x := fun x hx => by
    have h : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞ g x :=
      (hf _).comp x (hΦs'.contMDiffAt (Φ.open_target.mem_nhds hx))
    exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hg0 : g 0 = f p := by simp only [hg, ← hΦp, Φ.left_inv hpΦ]
  have hlin : ∀ i : Fin 3, (fun s : ℝ => (EuclideanSpace.single i s : EuclideanSpace ℝ (Fin 3))) =
      fun s => s • EuclideanSpace.single i (1 : ℝ) := fun i => funext fun s => PiLp.ext fun l => by
    by_cases hl : l = i <;> simp [hl]
  -- the sign of the derivative along an axis
  have key : ∀ (i : Fin 3) (ε : ℝ), (if (i : ℕ) < k then (-1 : ℝ) else 1) = ε → ∀ t ∈ Ioo 0 r,
      0 < ε * t * deriv (fun s : ℝ => g (EuclideanSpace.single i s)) t := by
    intro i ε hε t ht
    set x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i t with hx
    have hxt : x ∈ Φ.target := hball (by simp [hx, abs_of_pos ht.1, ht.2])
    set q := Φ.symm x
    have hq : q ∈ Φ.source := Φ.map_target hxt
    have hqx : Φ q = x := Φ.right_inv hxt
    have hmem : q ∉ {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)} := by
      rintro ⟨i, z, he⟩
      refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hΦi hq).1 ?_
      rcases he with he | he <;> exact he ▸ γ.collar_subset i ⟨_, rfl⟩
    have hdir : (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ q (w q)) =
        (ε * t) • EuclideanSpace.single i (1 : ℝ) := by
      rw [hread q hq, hqx]
      refine PiLp.ext fun l => ?_
      by_cases hl : l = i
      · subst hl
        simp [hx, hε]
      · simp [hx, hl]
    have hwq : w q ≠ 0 := fun h0 => by
      rw [h0] at hdir
      have h2 : ((ε * t) • EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 :=
        hdir.symm.trans (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ q).map_zero
      exact mul_ne_zero (show ε ≠ 0 by rw [← hε]; split_ifs <;> norm_num) ht.1.ne'
        (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h2)
    have heq : f =ᶠ[𝓝 q] g ∘ Φ := by
      filter_upwards [Φ.open_source.mem_nhds hq] with y hy
      simp [hg, Φ.left_inv hy]
    have hchain : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) =
        fderiv ℝ g x ((ε * t) • EuclideanSpace.single i (1 : ℝ)) := by
      have h1 : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ q
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Φ q) :=
        ((hΦs.contMDiffAt (Φ.open_source.mem_nhds hq)).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [heq.mfderiv_eq,
        ((hqx.symm ▸ (hgd x hxt).hasMFDerivAt :
          HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) g (Φ q) (fderiv ℝ g x)).comp q
            h1).mfderiv, ← hdir]
      rfl
    have hline : HasDerivAt (fun s : ℝ => g (EuclideanSpace.single i s))
        (fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) t := by
      have h1 : HasDerivAt (fun s : ℝ => (EuclideanSpace.single i s : EuclideanSpace ℝ (Fin 3)))
          (EuclideanSpace.single i (1 : ℝ)) t := by
        rw [hlin i]
        simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))
      exact (hgd x hxt).comp_hasDerivAt t h1
    have := hinc q hmem hwq
    rw [hchain, map_smul, smul_eq_mul] at this
    rwa [hline.deriv]
  have hcont : ∀ i : Fin 3,
      ContinuousOn (fun s : ℝ => g (EuclideanSpace.single i s)) (Icc 0 (r / 2)) := fun i s hs => by
    have hst : (EuclideanSpace.single i s : EuclideanSpace ℝ (Fin 3)) ∈ Φ.target :=
      hball (by
        simp only [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
          abs_of_nonneg hs.1]
        linarith [hs.2])
    exact ((hgd _ hst).continuousAt.comp (by
      exact (show Continuous fun s : ℝ => (EuclideanSpace.single i s : EuclideanSpace ℝ (Fin 3)) by
        rw [hlin i]; fun_prop).continuousAt)).continuousWithinAt
  have hsingle : ∀ i : Fin 3, (EuclideanSpace.single i (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 :=
    fun i => by simp
  have hr2 : (0 : ℝ) < r / 2 := by linarith
  rw [abs_lt]
  refine ⟨lt_of_le_of_lt (hlev (Φ.symm (EuclideanSpace.single 0 (r / 2)))).1 ?_,
    lt_of_lt_of_le ?_ (hlev (Φ.symm (EuclideanSpace.single 2 (r / 2)))).2⟩
  · have h := strictAntiOn_of_deriv_neg (convex_Icc 0 (r / 2)) (hcont 0) fun t ht => by
      rw [interior_Icc] at ht
      have := key 0 (-1) (if_pos (show ((0 : Fin 3) : ℕ) < k from hk)) t ⟨ht.1, by linarith [ht.2]⟩
      nlinarith [ht.1]
    have := h (left_mem_Icc.2 hr2.le) (right_mem_Icc.2 hr2.le) hr2
    simp only [hsingle, hg0] at this
    exact this
  · have h := strictMonoOn_of_deriv_pos (convex_Icc 0 (r / 2)) (hcont 2) fun t ht => by
      rw [interior_Icc] at ht
      have := key 2 1 (if_neg (show ¬ ((2 : Fin 3) : ℕ) < k from not_lt.2 hk')) t
        ⟨ht.1, by linarith [ht.2]⟩
      nlinarith [ht.1]
    have := h (left_mem_Icc.2 hr2.le) (right_mem_Icc.2 hr2.le) hr2
    simp only [hsingle, hg0] at this
    exact this

namespace BalancedDiagram

variable (D : BalancedDiagram γ) {L : Set D.Surface}

/-- Circles whose complement reaches the boundary of the surface still do so when moved by a
diffeomorphism of compact support of the surface. -/
theorem reaches_diffeomorph {n : ℕ} (c : Fin n → Circle → D.Surface)
    (hc : ∀ p ∉ circleSet c, (closure (D.inclusion '' connectedComponentIn (circleSet c)ᶜ p) ∩
      (𝓡∂ 3).boundary M).Nonempty)
    (hL : IsCompact L) (g : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    (hg : ∀ y ∉ L, g y = y) {p : D.Surface} (hp : p ∉ circleSet fun j => g ∘ c j) :
    (closure (D.inclusion '' connectedComponentIn (circleSet fun j => g ∘ c j)ᶜ p) ∩
      (𝓡∂ 3).boundary M).Nonempty := by
  have hcs : circleSet (fun j => g ∘ c j) = g '' circleSet c := by
    simp only [circleSet, image_iUnion, range_comp]
  obtain ⟨z, rfl⟩ := g.surjective p
  have hz : z ∈ (circleSet c)ᶜ := fun h => hp (hcs ▸ mem_image_of_mem _ h)
  obtain ⟨q, hq, hqb⟩ := hc z hz
  refine ⟨q, mem_closure_iff.2 fun U hU hqU => ?_, hqb⟩
  have hqL : q ∉ D.inclusion '' L := fun ⟨x, _, hx⟩ =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
      (hx ▸ (D.range_inclusion.subset (mem_range_self x)).1) hqb
  obtain ⟨_, ⟨hyU, hyL⟩, y, hy, rfl⟩ := mem_closure_iff.1 hq _
    (hU.inter (hL.image D.isEmbedding.continuous).isClosed.isOpen_compl) ⟨hqU, hqL⟩
  refine ⟨_, hyU, y, ?_, rfl⟩
  rw [hcs, show (g '' circleSet c)ᶜ = g '' (circleSet c)ᶜ from (image_compl_eq g.bijective).symm]
  refine (g.toHomeomorph.image_connectedComponentIn hz).subset ?_
  exact ⟨y, hy, hg y fun h => hyL (mem_image_of_mem _ h)⟩

/-- The upper circles moved by an isotopy of compact support still let every component of their
complement reach the boundary of the surface. -/
theorem reaches_isotoped (hL : IsCompact L)
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) {p : D.Surface}
    (hp : p ∉ circleSet (fun j => Φ.map 1 ∘ D.upper j)) :
    (closure (D.inclusion '' connectedComponentIn
      (circleSet fun j => Φ.map 1 ∘ D.upper j)ᶜ p) ∩ (𝓡∂ 3).boundary M).Nonempty :=
  D.reaches_diffeomorph D.upper D.upper_reaches hL (Φ.map 1) (fun y hy => Φ.map_eq_self 1 y hy) hp

/-- The balanced diagram of a field that follows an isotopy of compact support of the surface,
with the same surface and lower circles and the moved upper circles. -/
def pushedDiagram (hL : IsCompact L)
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ)
    (hcr : HeegaardFloer.CurveFamily.Crosses D.lower (fun j => Φ.map 1 ∘ D.upper j))
    {w' : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hgl : IsGradientLike γ w' D.height D.lowerZero D.upperZero)
    (hlow : ∀ q, D.height q ≤ 0 → w' q = D.field q)
    (hA : ∀ i, ascendingTrace w' D.height (D.lowerZero i) =
      ascendingTrace D.field D.height (D.lowerZero i))
    (hB : ∀ j, ascendingTrace (fun q => -w' q) (fun q => -D.height q) (D.upperZero j) =
      D.inclusion '' (Φ.map 1 '' (D.inclusion ⁻¹'
        ascendingTrace (fun q => -D.field q) (fun q => -D.height q) (D.upperZero j)))) :
    BalancedDiagram γ :=
  have hι0 : ∀ z, D.inclusion z ∈ (𝓡∂ 3).interior M ∧ D.height (D.inclusion z) = 0 := fun z =>
    D.range_inclusion.subset (mem_range_self z)
  have hTB : ∀ j, D.inclusion '' range (D.upper j) =
      ascendingTrace (fun q => -D.field q) (fun q => -D.height q) (D.upperZero j) := fun j => by
    rw [D.range_upper, D.range_inclusion]
    exact Set.ext fun q => and_assoc.trans mem_ascendingTrace_neg.symm
  { D with
    upper := fun j => Φ.map 1 ∘ D.upper j
    field := w'
    isGradientLike := hgl
    positive := fun z => by rw [hlow _ (hι0 z).2.le]; exact D.positive z
    upper_isSmoothEmbedding := fun j => (D.upper_isSmoothEmbedding j).diffeomorph_comp (Φ.map 1)
    range_lower := fun i => by
      rw [D.range_lower, D.range_inclusion]
      exact Set.ext fun q => and_assoc.trans ((Set.ext_iff.1 (hA i).symm q).trans and_assoc.symm)
    range_upper := fun j => by
      rw [range_comp, ← preimage_image_eq (range (D.upper j)) D.isEmbedding.injective, hTB,
        ← hB, D.range_inclusion]
      exact Set.ext fun q => mem_ascendingTrace_neg.trans and_assoc.symm
    transverse := fun i j s t hst => hcr i j s t hst
    upper_reaches := fun p hp => D.reaches_isotoped hL Φ hp }

/-- **The diagram of a pushed field.**  A field that follows an isotopy of compact support of the
surface, applied to the upper circles, is the field of a balanced diagram isotopic to the given
one, if the moved circles cross the lower ones transversally. -/
theorem exists_diagram_of_pushedField (hL : IsCompact L)
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ)
    (hcr : HeegaardFloer.CurveFamily.Crosses D.lower (fun j => Φ.map 1 ∘ D.upper j))
    {w' : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hgl : IsGradientLike γ w' D.height D.lowerZero D.upperZero)
    (hlow : ∀ q, D.height q ≤ 0 → w' q = D.field q)
    (hA : ∀ i, ascendingTrace w' D.height (D.lowerZero i) =
      ascendingTrace D.field D.height (D.lowerZero i))
    (hB : ∀ j, ascendingTrace (fun q => -w' q) (fun q => -D.height q) (D.upperZero j) =
      D.inclusion '' (Φ.map 1 '' (D.inclusion ⁻¹'
        ascendingTrace (fun q => -D.field q) (fun q => -D.height q) (D.upperZero j)))) :
    ∃ E : BalancedDiagram γ, IsIsotopy D E ∧ ∃ h : E.size = D.size,
      range E.inclusion = range D.inclusion ∧
      (∀ i, range (E.lowerInM i) = range (D.lowerInM (Fin.cast h i))) ∧
      (∀ j, range (E.upperInM j) =
        D.inclusion '' (Φ.map 1 '' range (D.upper (Fin.cast h j)))) ∧
      (IsAdmissibleDiagram univ D.lower (fun j => Φ.map 1 ∘ D.upper j)
        {p | p ∉ circleSet D.lower ∪ circleSet (fun j => Φ.map 1 ∘ D.upper j) ∧
          (closure (D.inclusion '' connectedComponentIn
            (circleSet D.lower ∪ circleSet fun j => Φ.map 1 ∘ D.upper j)ᶜ p) ∩
              (𝓡∂ 3).boundary M).Nonempty} → E.IsAdmissible) ∧
      E.height = D.height ∧ E.field = w' ∧ ∀ j, E.upperZero j = D.upperZero (Fin.cast h j) := by
  let E : BalancedDiagram γ := D.pushedDiagram hL Φ hcr hgl hlow hA hB
  refine ⟨E, ⟨rfl, rfl, ?_, ?_⟩, rfl, rfl, fun i => rfl, fun j => ?_, fun h => h, rfl, rfl,
    fun _ => rfl⟩
  · refine ⟨fun i p => D.lowerInM i p.2,
      fun i => (D.isEmbedding.continuous.comp
        (D.lower_isSmoothEmbedding i).isEmbedding.continuous).comp continuous_snd,
      fun i => rfl, fun i => rfl, fun t => ⟨fun i =>
        ⟨D.isEmbedding.comp (D.lower_isSmoothEmbedding i).isEmbedding, ?_⟩, fun i j hij => ?_⟩⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨mem_range_self _, notMem_empty _⟩
    · show Disjoint (range (D.inclusion ∘ D.lower i)) (range (D.inclusion ∘ D.lower j))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective D.isEmbedding.injective (D.lower_pairwise_disjoint hij)
  · refine ⟨fun j p => D.inclusion (Φ.map (p.1 : ℝ) (D.upper j p.2)), fun j => ?_,
      fun j => ?_, fun j => ?_, fun t => ⟨fun j => ⟨?_, ?_⟩, fun i j hij => ?_⟩⟩
    · exact D.isEmbedding.continuous.comp (Φ.contMDiff_map.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          ((D.upper_isSmoothEmbedding j).isEmbedding.continuous.comp continuous_snd)))
    · simp [Φ.map_zero, upperInM, comp_def]
    · simp [upperInM, comp_def, E, pushedDiagram]
    · exact D.isEmbedding.comp ((Φ.map t).toHomeomorph.isEmbedding.comp
        (D.upper_isSmoothEmbedding j).isEmbedding)
    · rintro _ ⟨u, rfl⟩
      exact ⟨mem_range_self _, notMem_empty _⟩
    · show Disjoint (range (D.inclusion ∘ Φ.map t ∘ D.upper i))
        (range (D.inclusion ∘ Φ.map t ∘ D.upper j))
      simp only [range_comp]
      exact disjoint_image_of_injective D.isEmbedding.injective
        (disjoint_image_of_injective (Φ.map t).injective (D.upper_pairwise_disjoint hij))
  · show range (D.inclusion ∘ Φ.map 1 ∘ D.upper j) = _
    rw [range_comp, range_comp]
    rfl

/-- **An isotopy of the upper circles is a move of diagrams.**  When the upper circles moved by
an isotopy of compact support cross the lower ones transversally, there is a balanced diagram
isotopic to the given one with the same surface, the lower circles and the moved upper circles;
it is admissible when these two families are, relative to the regions that reach the boundary. -/
theorem exists_isotoped_upper (hL : IsCompact L)
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ)
    (hcr : HeegaardFloer.CurveFamily.Crosses D.lower (fun j => Φ.map 1 ∘ D.upper j)) :
    ∃ E : BalancedDiagram γ, IsIsotopy D E ∧ ∃ h : E.size = D.size,
      range E.inclusion = range D.inclusion ∧
      (∀ i, range (E.lowerInM i) = range (D.lowerInM (Fin.cast h i))) ∧
      (∀ j, range (E.upperInM j) =
        D.inclusion '' (Φ.map 1 '' range (D.upper (Fin.cast h j)))) ∧
      (IsAdmissibleDiagram univ D.lower (fun j => Φ.map 1 ∘ D.upper j)
        {p | p ∉ circleSet D.lower ∪ circleSet (fun j => Φ.map 1 ∘ D.upper j) ∧
          (closure (D.inclusion '' connectedComponentIn
            (circleSet D.lower ∪ circleSet fun j => Φ.map 1 ∘ D.upper j)ᶜ p) ∩
              (𝓡∂ 3).boundary M).Nonempty} → E.IsAdmissible) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨w', hgl, hlow, hA, hB⟩ := D.isGradientLike.exists_push D.tori_eq_empty
    (fun _ hq => D.isGradientLike.abs_lt_one_of_zero hq) D.contMDiff D.isEmbedding
    D.range_inclusion
    (fun z => Manifold.exists_localRetraction D.contMDiff (D.injective_mfderiv z)) hL Φ
  obtain ⟨E, hiso, h, hr, hl, hu, ha, -⟩ :=
    D.exists_diagram_of_pushedField hL Φ hcr hgl hlow hA hB
  exact ⟨E, hiso, h, hr, hl, hu, ha⟩

end BalancedDiagram

end Sutured
