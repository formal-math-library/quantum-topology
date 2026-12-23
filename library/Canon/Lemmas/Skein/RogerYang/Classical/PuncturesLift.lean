/-
Generalized framed links as boundary tangles of a lifted thickened surface.
-/
import Canon.Lemmas.Skein.TangleStack
import Canon.Skein.RogerYang.Link
import Canon.Skein.Module
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Separation.Connected

/-!
# Links of a punctured surface as tangles with ends on a boundary

A smooth function of the surface which is nonnegative and vanishes exactly at the punctures puts
the thickened surface into `(Sbar × [0, ∞)) × ℝ`, so that exactly the lines over the punctures
land on the boundary.  There a generalized framed link is a boundary tangle with ends over the
punctures, and conversely, so the surgery of boundary tangles applies to links.

## Main definitions and statements

* `Skein.RogerYang.IsPunctureDepth`, `Skein.RogerYang.punctureLift`, `punctureProj`.
* `Skein.RogerYang.IsLinkParam.isTangleParam_punctureLift`: links give tangles.
* `Skein.RogerYang.isLinkParam_punctureProj`: tangles on the lifted surface give links.
* `Skein.RogerYang.exists_isPunctureDepth`: depths exist.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang

/-- The model of the surface times the closed half line. -/
abbrev punctureModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
  (𝓡 2).prod (𝓡∂ 1)

/-- The point of the half line at the distance `max x 0` from its end. -/
def halfLine (x : ℝ) : EuclideanHalfSpace 1 :=
  (𝓡∂ 1).symm (WithLp.toLp 2 fun _ => x)

/-- The coordinate of a point of the half line given by a nonnegative number. -/
theorem coe_halfLine {x : ℝ} (hx : 0 ≤ x) : (halfLine x).1 0 = x := by
  rw [halfLine, modelWithCornersEuclideanHalfSpace_symm_apply]
  simp [hx]

/-- Composing with the half line keeps smoothness of a nonnegative function. -/
theorem contMDiff_halfLine_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (h0 : ∀ x, 0 ≤ g x) :
    ContMDiff I (𝓡∂ 1) ∞ fun x => halfLine (g x) := by
  have h1 : ContDiff ℝ ∞ fun r : ℝ => (WithLp.toLp 2 fun _ => r : EuclideanSpace ℝ (Fin 1)) := by
    fun_prop
  exact ((𝓡∂ 1).contMDiffOn_symm).comp_contMDiff (h1.contMDiff.comp hg) fun x => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact h0 x

/-- The end of the half line is the only boundary point. -/
theorem mem_boundary_halfLine_iff {x : ℝ} (hx : 0 ≤ x) :
    halfLine x ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) ↔ x = 0 := by
  change (𝓡∂ 1).IsBoundaryPoint (halfLine x) ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [chartAt_self_eq, mem_ofPred_eq, mfld_simps]
  change 0 = (halfLine x).1 0 ↔ _
  rw [coe_halfLine hx]
  exact eq_comm

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- The function `g` is a depth for the punctures `V`: smooth, nonnegative, zero exactly there. -/
structure IsPunctureDepth (V : Set Sbar) (g : Sbar → ℝ) : Prop where
  /-- A depth is smooth. -/
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g
  /-- A depth is nonnegative. -/
  nonneg : ∀ x, 0 ≤ g x
  /-- A depth vanishes exactly at the punctures. -/
  eq_zero_iff : ∀ x, g x = 0 ↔ x ∈ V

/-- The thickened surface put into the lifted one by a depth. -/
def punctureLift (g : Sbar → ℝ) (p : Sbar × ℝ) : (Sbar × EuclideanHalfSpace 1) × ℝ :=
  ((p.1, halfLine (g p.1)), p.2)

/-- The projection of the lifted thickened surface. -/
def punctureProj (q : (Sbar × EuclideanHalfSpace 1) × ℝ) : Sbar × ℝ :=
  (q.1.1, q.2)

/-- The end locus: the punctures at depth zero. -/
def punctureEnds (V : Set Sbar) : Set (Sbar × EuclideanHalfSpace 1) :=
  V ×ˢ {halfLine 0}

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- Projecting a lift gives the point back. -/
@[simp]
theorem punctureProj_punctureLift (g : Sbar → ℝ) (p : Sbar × ℝ) :
    punctureProj (punctureLift g p) = p :=
  rfl

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- A lifted point is the lift of its projection. -/
theorem punctureLift_punctureProj {g : Sbar → ℝ} {q : (Sbar × EuclideanHalfSpace 1) × ℝ}
    (hq : q ∈ range (punctureLift g)) : punctureLift g (punctureProj q) = q := by
  obtain ⟨p, rfl⟩ := hq
  rfl

/-- The projection is smooth. -/
theorem contMDiff_punctureProj : ContMDiff (punctureModel.prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
    (punctureProj : (Sbar × EuclideanHalfSpace 1) × ℝ → Sbar × ℝ) :=
  (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd

variable {V : Set Sbar} {g : Sbar → ℝ}

/-- The lift is smooth. -/
theorem IsPunctureDepth.contMDiff_punctureLift (hg : IsPunctureDepth V g) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctureModel.prod 𝓘(ℝ, ℝ)) ∞ (punctureLift g) :=
  (contMDiff_fst.prodMk ((contMDiff_halfLine_comp hg.contMDiff hg.nonneg).comp
    contMDiff_fst)).prodMk contMDiff_snd

/-- A lifted point is on the boundary exactly over a puncture. -/
theorem IsPunctureDepth.mem_boundary_punctureLift (hg : IsPunctureDepth V g) {p : Sbar × ℝ} :
    punctureLift g p ∈ (punctureModel.prod 𝓘(ℝ, ℝ)).boundary
      ((Sbar × EuclideanHalfSpace 1) × ℝ) ↔ p.1 ∈ V := by
  rw [TangleStack.mem_boundary_prod_real_iff, ModelWithCorners.boundary_of_boundaryless_left]
  exact ⟨fun h => (hg.eq_zero_iff _).1 ((mem_boundary_halfLine_iff (hg.nonneg _)).1 h.2),
    fun h => ⟨mem_univ _, (mem_boundary_halfLine_iff (hg.nonneg _)).2 ((hg.eq_zero_iff _).2 h)⟩⟩

/-- The first coordinate of a lift over a puncture is an end point. -/
theorem IsPunctureDepth.fst_punctureLift_mem (hg : IsPunctureDepth V g) {p : Sbar × ℝ}
    (hp : p.1 ∈ V) : (punctureLift g p).1 ∈ punctureEnds V :=
  ⟨hp, by rw [mem_singleton_iff, punctureLift, (hg.eq_zero_iff _).2 hp]⟩

/-- A map whose composite with a smooth map has an injective differential has one. -/
theorem injective_mfderivWithin_of_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H' M'] {f : M → M'} {S : ℝ × ℝ → M} {T : ℝ × ℝ → M'} {s : Set (ℝ × ℝ)}
    {z : ℝ × ℝ} (hf : ContMDiff I I' ∞ f) (hS : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I S s z)
    (hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) s z) (hz : z ∈ s) (hT : EqOn T (f ∘ S) s)
    (h : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I' T s z)) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I S s z) := by
  have hc : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I' (f ∘ S) s z =
      (mfderiv I I' f (S z)).comp (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I S s z) :=
    mfderiv_comp_mfderivWithin _ (hf.mdifferentiableAt (by simp)) hS hu
  intro v w hvw
  apply h
  have key : ∀ v, (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I' T s z v : E') =
      mfderiv I I' f (S z) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I S s z v) := fun v => by
    rw [mfderivWithin_congr_of_mem (fun x hx => hT hx) hz]
    exact congrFun (congrArg DFunLike.coe hc) v
  exact (key v).trans ((congrArg (mfderiv I I' f (S z)) hvw).trans (key w).symm)

/-- The rectangle of a band with ends has unique derivatives. -/
theorem uniqueMDiffWithinAt_bandRect {z : ℝ × ℝ} (hz : z ∈ bandRect) :
    UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect z :=
  ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn z hz

variable {n m : ℕ}

/-- **A link gives a boundary tangle.** -/
theorem IsLinkParam.isTangleParam_punctureLift {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a) (hg : IsPunctureDepth V g) [T1Space Sbar]
    (hV : V.Finite) :
    IsTangleParam punctureModel (punctureEnds V) (fun i => punctureLift g ∘ c i)
      (fun j => punctureLift g ∘ a j) := by
  obtain ⟨⟨hs, hper, himm, heq, -⟩, hcV, has, haimm, haeq, haV, hvert, hmono, hdisj⟩ := h
  have hG := hg.contMDiff_punctureLift
  have hGinj : Injective (punctureLift g) := fun p q e => by
    rw [← punctureProj_punctureLift g p, e, punctureProj_punctureLift]
  have hcore : ∀ i s t, |t| ≤ 1 → (c i (s, t)).1 ∉ V := fun i s t ht => hcV _ ⟨i, s, t, ht, rfl⟩
  have hset : bandSet (fun i => punctureLift g ∘ c i) = punctureLift g '' bandSet c :=
    TangleStack.bandSet_comp (punctureLift g) c
  have haset : arcBandSet (fun j => punctureLift g ∘ a j) = punctureLift g '' arcBandSet a :=
    TangleStack.arcBandSet_comp (punctureLift g) a
  refine ⟨⟨⟨fun i => hG.comp (hs i), fun i s t => congrArg (punctureLift g) (hper i s t),
      fun i s t ht => ?_, fun i i' s t s' t' ht ht' e => heq i i' s t s' t' ht ht' (hGinj e),
      fun i s t ht => ?_⟩, fun j => hG.comp_contMDiffOn (has j), fun j z hz => ?_,
      fun j j' z hz z' hz' e => haeq j j' z hz z' hz' (hGinj e), fun j z hz => ?_, ?_⟩,
    fun j t ht s hs' => ?_, fun j t ht => hmono j t ht, ?_⟩
  · rw [← mfderivWithin_univ]
    refine injective_mfderivWithin_of_comp (S := punctureLift g ∘ c i) (T := c i)
      contMDiff_punctureProj ((hG.comp (hs i)).mdifferentiable (by simp) _).mdifferentiableWithinAt
      (uniqueMDiffWithinAt_univ _) (mem_univ _) (fun x _ => rfl) ?_
    rw [mfderivWithin_univ]
    exact himm i s t ht
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hb => hcore i s t ht (hg.mem_boundary_punctureLift.1 hb)
  · exact injective_mfderivWithin_of_comp (S := punctureLift g ∘ a j) (T := a j)
      contMDiff_punctureProj
      ((hG.comp_contMDiffOn (has j)) z hz |>.mdifferentiableWithinAt (by simp))
      (uniqueMDiffWithinAt_bandRect hz) hz (fun x _ => rfl) (haimm j z hz)
  · exact hg.mem_boundary_punctureLift.trans (haV j z hz)
  · rw [hset, haset]
    exact disjoint_image_of_injective hGinj hdisj
  · have hmem : (t, s) ∈ bandRect := ⟨by rcases ht with rfl | rfl <;> norm_num, hs'⟩
    refine ⟨hg.fst_punctureLift_mem ((haV j _ hmem).2 ht), ?_⟩
    simp only [punctureLift, Function.comp_apply, hvert j t ht s hs']
  · rintro p hp q hq hpb hqb hcomp hpq
    have hlift : ∀ x ∈ bandSystemSet (fun i => punctureLift g ∘ c i)
        (fun j => punctureLift g ∘ a j), x ∈ (punctureModel.prod 𝓘(ℝ, ℝ)).boundary
          ((Sbar × EuclideanHalfSpace 1) × ℝ) → x.1 ∈ punctureEnds V := by
      intro x hx hxb
      obtain ⟨y, rfl⟩ : ∃ y, punctureLift g y = x := by
        rw [bandSystemSet, hset, haset] at hx
        rcases hx with ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩ <;> exact ⟨y, rfl⟩
      exact hg.fst_punctureLift_mem (hg.mem_boundary_punctureLift.1 hxb)
    have hpX := hlift p hp hpb
    have hqX := hlift q hq hqb
    refine Prod.ext ?_ hpq
    have : T1Space (EuclideanHalfSpace 1) := inferInstanceAs (T1Space (Subtype _))
    have hfin : (punctureEnds V).Finite := hV.prod (finite_singleton _)
    have h1 : q.1 ∈ connectedComponentIn (punctureEnds V) p.1 :=
      hcomp ▸ mem_connectedComponentIn hqX
    exact not_nontrivial_iff.1 (fun hn => IsPreconnected.infinite_of_nontrivial
      isPreconnected_connectedComponentIn
      hn (hfin.subset (connectedComponentIn_subset _ _))) (mem_connectedComponentIn hpX) h1

/-- **A tangle on the lifted thickened surface gives a link.** -/
theorem isLinkParam_punctureProj {c : Fin n → ℝ × ℝ → (Sbar × EuclideanHalfSpace 1) × ℝ}
    {a : Fin m → ℝ × ℝ → (Sbar × EuclideanHalfSpace 1) × ℝ}
    (h : IsTangleParam punctureModel (punctureEnds V) c a) (hg : IsPunctureDepth V g)
    (hr : bandSystemSet c a ⊆ range (punctureLift g)) :
    IsLinkParam V (fun i => punctureProj ∘ c i) (fun j => punctureProj ∘ a j) ∧
      bandSystemSet (fun i => punctureProj ∘ c i) (fun j => punctureProj ∘ a j) =
        punctureProj '' bandSystemSet c a := by
  obtain ⟨⟨⟨hs, hper, himm, heq, hint⟩, has, haimm, haeq, habd, hdisj⟩, hvert, hmono, -⟩ := h
  have hP := contMDiff_punctureProj (Sbar := Sbar)
  have hPinj : InjOn punctureProj (range (punctureLift g)) := fun p hp q hq e => by
    rw [← punctureLift_punctureProj hp, e, punctureLift_punctureProj hq]
  have hc : ∀ i s t, |t| ≤ 1 → c i (s, t) ∈ range (punctureLift g) :=
    fun i s t ht => hr (Or.inl ⟨i, s, t, ht, rfl⟩)
  have ha : ∀ j, ∀ z ∈ bandRect, a j z ∈ range (punctureLift g) :=
    fun j z hz => hr (Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hz⟩))
  have hV' : ∀ x ∈ range (punctureLift g), ((punctureProj x).1 ∈ V ↔
      x ∈ (punctureModel.prod 𝓘(ℝ, ℝ)).boundary ((Sbar × EuclideanHalfSpace 1) × ℝ)) := by
    rintro _ ⟨y, rfl⟩
    exact hg.mem_boundary_punctureLift.symm
  have hcs : bandSet (fun i => punctureProj ∘ c i) = punctureProj '' bandSet c :=
    TangleStack.bandSet_comp punctureProj c
  have has' : arcBandSet (fun j => punctureProj ∘ a j) = punctureProj '' arcBandSet a :=
    TangleStack.arcBandSet_comp punctureProj a
  refine ⟨⟨⟨fun i => hP.comp (hs i), fun i s t => congrArg punctureProj (hper i s t),
      fun i s t ht => ?_, fun i i' s t s' t' ht ht' e =>
        heq i i' s t s' t' ht ht' (hPinj (hc i s t ht) (hc i' s' t' ht') e),
      fun i s t _ => BoundarylessManifold.isInteriorPoint⟩, ?_,
    fun j => hP.comp_contMDiffOn (has j), fun j z hz => ?_,
    fun j j' z hz z' hz' e => haeq j j' z hz z' hz' (hPinj (ha j z hz) (ha j' z' hz') e),
    fun j z hz => (hV' _ (ha j z hz)).trans (habd j z hz),
    fun j t ht s hs' =>
      congrArg (fun x : Sbar × EuclideanHalfSpace 1 => x.1) (hvert j t ht s hs').2,
    fun j t ht => hmono j t ht, ?_⟩, ?_⟩
  · have hun : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (-1 : ℝ) 1) (s, t) :=
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn _
        ⟨mem_univ _, abs_le.1 ht⟩
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctureProj ∘ c i) (s, t) :=
      (hP.comp (hs i)).mdifferentiable (by simp) _
    rw [← mfderivWithin_eq_mfderiv hun hd]
    refine injective_mfderivWithin_of_comp hg.contMDiff_punctureLift hd.mdifferentiableWithinAt
      hun ⟨mem_univ _, abs_le.1 ht⟩
      (fun x hx => (punctureLift_punctureProj (hc i x.1 x.2 (abs_le.2 hx.2))).symm) ?_
    rw [mfderivWithin_eq_mfderiv hun ((hs i).mdifferentiable (by simp) _)]
    exact himm i s t ht
  · rintro _ ⟨i, s, t, ht, rfl⟩ hp
    exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint i s t ht))
      ((hV' _ (hc i s t ht)).1 hp)
  · exact injective_mfderivWithin_of_comp hg.contMDiff_punctureLift
      ((hP.comp_contMDiffOn (has j)) z hz |>.mdifferentiableWithinAt (by simp))
      (uniqueMDiffWithinAt_bandRect hz) hz
      (fun x hx => (punctureLift_punctureProj (ha j x hx)).symm) (haimm j z hz)
  · rw [hcs, has', disjoint_iff_inter_eq_empty,
      ← hPinj.image_inter (fun x hx => hr (Or.inl hx)) fun x hx => hr (Or.inr hx),
      disjoint_iff_inter_eq_empty.1 hdisj, image_empty]
  · rw [bandSystemSet, bandSystemSet, hcs, has', image_union]

/-- The chart of a ball moved to depth one. -/
def punctureBall (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    (Sbar × EuclideanHalfSpace 1) × ℝ :=
  (((φ q).1, halfLine 1), (φ q).2)

/-- The moved chart is a chart off the boundary. -/
theorem punctureBall_isBall {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ φ)
    (himm : ∀ q, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ q))
    (hinj : InjOn φ standardBall) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (punctureModel.prod 𝓘(ℝ, ℝ)) ∞ (punctureBall φ) ∧
    (∀ q, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (punctureModel.prod 𝓘(ℝ, ℝ))
      (punctureBall φ) q)) ∧ InjOn (punctureBall φ) standardBall ∧
    Disjoint (range (punctureBall φ))
      ((punctureModel.prod 𝓘(ℝ, ℝ)).boundary ((Sbar × EuclideanHalfSpace 1) × ℝ)) := by
  have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (punctureModel.prod 𝓘(ℝ, ℝ)) ∞
      (punctureBall φ) :=
    ((contMDiff_fst.comp hφ).prodMk contMDiff_const).prodMk (contMDiff_snd.comp hφ)
  refine ⟨hsm, fun q v w hvw => himm q ?_,
    fun p hp q hq e => hinj hp hq (congrArg punctureProj e), disjoint_left.2 ?_⟩
  · have hc : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (punctureProj ∘ punctureBall φ) q =
          (mfderiv (punctureModel.prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) punctureProj
            (punctureBall φ q)).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (punctureModel.prod 𝓘(ℝ, ℝ)) (punctureBall φ) q) :=
      mfderiv_comp q (contMDiff_punctureProj.mdifferentiable (by simp) _)
        (hsm.mdifferentiable (by simp) _)
    have h : ∀ u, _ := fun u => congrFun (congrArg DFunLike.coe hc) u
    exact (h v).trans ((congrArg (mfderiv (punctureModel.prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      punctureProj (punctureBall φ q)) hvw).trans (h w).symm)
  · rintro _ ⟨q, rfl⟩ hb
    rw [TangleStack.mem_boundary_prod_real_iff,
      ModelWithCorners.boundary_of_boundaryless_left] at hb
    exact one_ne_zero ((mem_boundary_halfLine_iff zero_le_one).1 hb.2)

/-- **Depths exist**, equal to `1` on a compact set without punctures. -/
theorem exists_isPunctureDepth [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [SigmaCompactSpace Sbar]
    (hV : V.Finite) {K : Set Sbar} (hK : IsCompact K) (hd : Disjoint K V) :
    ∃ g : Sbar → ℝ, IsPunctureDepth V g ∧ ∀ x ∈ K, g x = 1 := by
  obtain ⟨f, hf, hrange, hsupp, hone⟩ := exists_contMDiff_support_eq_eq_one_iff (𝓡 2)
    (n := ⊤) hV.isClosed.isOpen_compl hK.isClosed hd.subset_compl_right
  refine ⟨f, ⟨hf, fun x => (hrange (mem_range_self x)).1, fun x => ?_⟩, fun x hx => (hone x).1 hx⟩
  rw [← notMem_support, hsupp, notMem_compl_iff]

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- Where the depth is `1` the moved chart is the lifted chart. -/
theorem punctureBall_eqOn {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    {A : Set (EuclideanSpace ℝ (Fin 3))} (h : ∀ q ∈ A, g (φ q).1 = 1) :
    EqOn (punctureBall φ) (punctureLift g ∘ φ) A := fun q hq => by
  simp [punctureBall, punctureLift, h q hq]

end Skein.RogerYang

end
