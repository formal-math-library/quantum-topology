/-
Principal bundles glued from a cocycle, and the bundle twisted around a locus of codimension two.
-/
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.FiberBundle.Basic

/-!
# The principal bundle twisted around a locus with trivial normal bundle

A fibre bundle core whose changes of coordinates commute with right multiplication gives a
principal bundle.  With two charts, one off a closed subset `L` and one on an open product
`L × ℂ` about it, a loop in the group gives a principal bundle with a section off `L` that runs
through this loop along the boundary of every normal disc.

## Main definitions and results

* `FiberBundleCore.principalBundle`: the principal bundle of a core.
* `PrincipalBundle.exists_twistedAlong`: the bundle twisted around a locus by a loop.
-/

open Bundle MulOpposite Set Topology

universe u v w

namespace FiberBundleCore

variable {ι : Type w} {B : Type u} {G : Type v} [TopologicalSpace B] [TopologicalSpace G] [Group G]
  (Z : FiberBundleCore ι B G)

/-- Right multiplication on the fibres of the total space of a core with fibre a group. -/
@[reducible] def rightAction : MulAction Gᵐᵒᵖ Z.TotalSpace where
  smul a p := ⟨p.1, (show G from p.2) * a.unop⟩
  one_smul p := congrArg (TotalSpace.mk p.1) (mul_one (show G from p.2))
  mul_smul a b p := congrArg (TotalSpace.mk p.1) (mul_assoc (show G from p.2) b.unop a.unop).symm

attribute [local instance] rightAction

variable {Z} in
/-- If the changes of coordinates commute with right multiplication, the local trivialisations are
equivariant. -/
theorem localTriv_smul_snd (hZ : ∀ i j b v g, Z.coordChange i j b (v * g) =
    Z.coordChange i j b v * g) (i : ι) (a : Gᵐᵒᵖ) (p : Z.TotalSpace) :
    (Z.localTriv i (a • p)).2 = (Z.localTriv i p).2 * a.unop :=
  hZ _ _ _ _ _

variable [ContinuousMul G]

/-- The principal bundle of a core with fibre a group whose changes of coordinates commute with
right multiplication. -/
def principalBundle (hZ : ∀ i j b v g, Z.coordChange i j b (v * g) =
    Z.coordChange i j b v * g) : PrincipalBundle.{max u v} G B where
  E := Z.TotalSpace
  continuousSMul := ⟨by
    refine continuous_iff_continuousAt.2 fun q => ?_
    set t := Z.localTrivAt q.2.1
    refine t.continuousAt_of_comp_left ?_ (Z.mem_baseSet_at q.2.1) ?_
    · exact (Z.continuous_proj.comp continuous_snd).continuousAt
    · have hq : q.2 ∈ t.source := Z.mem_baseSet_at q.2.1
      have h2 : ContinuousAt (fun r : Gᵐᵒᵖ × Z.TotalSpace => t r.2) q :=
        (t.continuousAt hq).comp continuousAt_snd
      exact (h2.fst.prodMk (h2.snd.mul
        (continuous_unop.continuousAt.comp continuousAt_fst))).congr
        (Filter.Eventually.of_forall fun r =>
          Prod.ext rfl (localTriv_smul_snd hZ _ r.1 r.2).symm)⟩
  proj := Z.proj
  proj_smul _ _ := rfl
  exists_trivialization b := ⟨Z.localTrivAt b, Z.mem_baseSet_at b,
    fun p _ a => localTriv_smul_snd hZ _ (op a) p⟩

end FiberBundleCore

namespace PrincipalBundle

variable {X : Type u} [TopologicalSpace X] {G : Type v} [TopologicalSpace G] [Group G]
  [IsTopologicalGroup G]

/-- **The bundle twisted around a locus.**  Let `L` be a closed subset of `X` with a trivial normal
bundle: an open embedding `e` of `L × ℂ` that is the inclusion on `L × 0`.  For every map `u` of the
punctured plane into `G` there is a principal `G`-bundle over `X` with a section `σ` off `L` and a
section `τ` over the image of `e`, where `σ = τ u`. -/
theorem exists_twistedAlong {L : Set X} (hL : IsClosed L) {e : L × ℂ → X} (he : IsOpenEmbedding e)
    (h0 : ∀ y : L, e (y, 0) = y) (h1 : ∀ q, e q ∈ L → q.2 = 0) {u : ℂ → G}
    (hu : ContinuousOn u {0}ᶜ) :
    ∃ (P : PrincipalBundle.{max u v} G X) (σ : X → P.E) (τ : L × ℂ → P.E), ContinuousOn σ Lᶜ ∧
      (∀ x ∉ L, P.proj (σ x) = x) ∧ Continuous τ ∧ (∀ q, P.proj (τ q) = e q) ∧
      ∀ q, q.2 ≠ 0 → σ (e q) = op (u q.2) • τ q := by
  classical
  let w : X → ℂ := fun x => if h : ∃ q, e q = x then h.choose.2 else 0
  have hw : ∀ q, w (e q) = q.2 := fun q => by
    have h : ∃ q', e q' = e q := ⟨q, rfl⟩
    simp only [w, dif_pos h]
    exact congrArg Prod.snd (he.injective h.choose_spec)
  have hwc : ∀ q, ContinuousAt w (e q) := fun q => he.continuousAt_iff.1 <|
    continuous_snd.continuousAt.congr (Filter.Eventually.of_forall fun q => (hw q).symm)
  let c : Bool → Bool → X → G := fun i j x =>
    match i, j with
    | true, true => 1
    | false, false => 1
    | true, false => u (w x)
    | false, true => (u (w x))⁻¹
  have hcu : ∀ x ∈ range e, x ∉ L → ContinuousAt (fun x => u (w x)) x := by
    rintro _ ⟨q, rfl⟩ hq
    have hq0 : q.2 ≠ 0 := fun h => hq (by
      have h2 := h0 q.1
      rw [← h, Prod.mk.eta] at h2
      exact h2 ▸ q.1.2)
    refine ContinuousAt.comp (g := u) ?_ (hwc q)
    rw [hw]
    exact hu.continuousAt (isOpen_compl_singleton.mem_nhds hq0)
  have hcu' : ∀ (x : X) (v : G), x ∈ range e → x ∉ L →
      ContinuousAt (fun p : X × G => u (w p.1)) (x, v) := fun x v hx hx' =>
    ContinuousAt.comp (g := fun x => u (w x)) (f := Prod.fst) (hcu x hx hx') continuousAt_fst
  let Z : FiberBundleCore Bool X G :=
    { baseSet := fun b => bif b then Lᶜ else range e
      isOpen_baseSet := by
        rintro (_ | _)
        exacts [he.isOpen_range, hL.isOpen_compl]
      indexAt := fun x => decide (x ∉ L)
      mem_baseSet_at := fun x => by
        by_cases hx : x ∈ L
        · simpa only [hx, not_true_eq_false, decide_false, cond_false] using
            mem_range.2 ⟨_, h0 ⟨x, hx⟩⟩
        · simp [hx]
      coordChange := fun i j x v => c i j x * v
      coordChange_self := by
        rintro (_ | _) x - v <;> exact one_mul v
      continuousOn_coordChange := by
        rintro (_ | _) (_ | _) ⟨x, v⟩ ⟨⟨hx, hx'⟩, -⟩
        · exact (continuous_const.mul continuous_snd).continuousWithinAt
        · exact ((hcu' x v hx hx').inv.mul continuousAt_snd).continuousWithinAt
        · exact ((hcu' x v hx' hx).mul continuousAt_snd).continuousWithinAt
        · exact (continuous_const.mul continuous_snd).continuousWithinAt
      coordChange_comp := by
        rintro (_ | _) (_ | _) (_ | _) x - v <;> simp [c] }
  have hZ : ∀ i j b v g, Z.coordChange i j b (v * g) = Z.coordChange i j b v * g :=
    fun i j b v g => (mul_assoc _ _ _).symm
  have hq : ∀ q : L × ℂ, e q ∈ (Z.localTriv false).baseSet := fun q => mem_range_self q
  refine ⟨Z.principalBundle hZ, fun x => (Z.localTriv true).toOpenPartialHomeomorph.symm (x, 1),
    fun q => (Z.localTriv false).toOpenPartialHomeomorph.symm (e q, 1), ?_, fun x hx => ?_, ?_,
    fun q => ?_, fun q hq0 => ?_⟩
  · exact (Z.localTriv true).toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx =>
        (Z.localTriv true).mem_target.2 hx
  · exact (Z.localTriv true).proj_symm_apply' (x := 1) hx
  · exact (Z.localTriv false).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (he.continuous.prodMk continuous_const) fun q => (Z.localTriv false).mem_target.2 (hq q)
  · exact (Z.localTriv false).proj_symm_apply' (x := 1) (hq q)
  · have hidx : decide (e q ∉ L) = true := decide_eq_true fun h => hq0 (h1 q h)
    have h2 : c true (decide (e q ∉ L)) (e q) * 1 =
        c false (decide (e q ∉ L)) (e q) * 1 * u q.2 := by
      rw [hidx]
      simp only [c, hw, mul_one, inv_mul_cancel]
    exact congrArg (TotalSpace.mk (F := G) (E := Z.Fiber) (e q)) h2

end PrincipalBundle
