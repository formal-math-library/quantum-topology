import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Manifold.PuncturedTangentBundle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tangent sections over a closed curve on an oriented surface

A regular closed curve on a surface has many sections over it of the bundle of nonzero tangent
vectors, and they can turn around the fibres any number of times.  Fock and Goncharov lift a loop by
vectors that are tangent to it.  On an oriented surface any two such lifts are homotopic, also those
by vectors of opposite directions.  Their homotopy class is that of the velocity vectors.

## Main results

* `Manifold.PuncturedTangentBundle.exists_linearIndependent_field`: complementary vectors along a
  loop of an oriented surface.
* `Manifold.PuncturedTangentBundle.homotopicWith_tangentLift`: the lifts of a closed curve by
  tangent vectors are homotopic to `Manifold.PuncturedTangentBundle.tangentLift`.
-/

open scoped Manifold Topology ContDiff Bundle
open Module Bundle

noncomputable section

namespace Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- A linear combination of two continuous fields of tangent vectors along a map is continuous. -/
theorem continuous_smul_add_smul {X : Type*} [TopologicalSpace X] {f : X → M}
    {v w : ∀ x, TangentSpace I (f x)} {a b : X → ℝ}
    (hv : Continuous fun x => (⟨f x, v x⟩ : TangentBundle I M))
    (hw : Continuous fun x => (⟨f x, w x⟩ : TangentBundle I M)) (ha : Continuous a)
    (hb : Continuous b) :
    Continuous fun x => (⟨f x, a x • v x + b x • w x⟩ : TangentBundle I M) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hv' := (FiberBundle.continuousAt_totalSpace _ _).1 (hv.continuousAt (x := x₀))
  have hw' := (FiberBundle.continuousAt_totalSpace _ _).1 (hw.continuousAt (x := x₀))
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hv'.1, ((ha.continuousAt.smul hv'.2).add (hb.continuousAt.smul hw'.2)).congr ?_⟩
  set e := trivializationAt E (TangentSpace I : M → Type _) (f x₀)
  filter_upwards [hv'.1 (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))]
    with x hx
  have hl := e.linear ℝ hx
  exact ((hl.map_add _ _).trans (congrArg₂ _ (hl.map_smul _ _) (hl.map_smul _ _))).symm

/-- Continuous fields of tangent vectors along a loop, with values in given convex sets, are found
locally. -/
theorem exists_continuous_field_of_local (f : C(Circle, M)) {t : ∀ z, Set (TangentSpace I (f z))}
    (ht : ∀ z, Convex ℝ (t z))
    (hloc : ∀ z₀, ∃ U ∈ 𝓝 z₀, ∃ s : ∀ z, TangentSpace I (f z),
      ContinuousOn (fun z => (⟨f z, s z⟩ : TangentBundle I M)) U ∧ ∀ z ∈ U, s z ∈ t z) :
    ∃ w : ∀ z, TangentSpace I (f z), (Continuous fun z => (⟨f z, w z⟩ : TangentBundle I M)) ∧
      ∀ z, w z ∈ t z := by
  let : TopologicalSpace (TotalSpace E fun z => TangentSpace I (f z)) :=
    Pullback.TotalSpace.topologicalSpace E (TangentSpace I : M → Type _) f
  let : FiberBundle E fun z => TangentSpace I (f z) :=
    FiberBundle.pullback (E := (TangentSpace I : M → Type _)) f
  have : VectorBundle ℝ E fun z => TangentSpace I (f z) :=
    VectorBundle.pullback ℝ (E := (TangentSpace I : M → Type _)) f
  obtain ⟨w, hw⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 1) (n := 0)
    (F_fiber := E) (fun z => TangentSpace I (f z)) t ht fun z₀ => by
      obtain ⟨U, hU, s, hs, hst⟩ := hloc z₀
      refine ⟨U, hU, s, ?_, hst⟩
      have h : ContinuousOn
          (fun z => (⟨z, s z⟩ : TotalSpace E (f *ᵖ (TangentSpace I : M → Type _)))) U :=
        (inducing_pullbackTotalSpaceEmbedding E (TangentSpace I : M → Type _) f).continuousOn_iff.2
          (continuousOn_id.prodMk hs)
      exact contMDiffOn_zero_iff.2 h
  exact ⟨w, (Pullback.continuous_lift E (TangentSpace I : M → Type _) f).comp
    w.contMDiff.continuous, hw⟩

/-- Along a loop on an oriented surface, a nonvanishing continuous field of tangent vectors has a
continuous field of complementary vectors. -/
theorem exists_linearIndependent_field (hE : finrank ℝ E = 2) (o : Manifold.Orientation I M)
    (f : C(Circle, M)) {v : ∀ z, TangentSpace I (f z)}
    (hv : Continuous fun z => (⟨f z, v z⟩ : TangentBundle I M)) (hv₀ : ∀ z, v z ≠ 0) :
    ∃ w : ∀ z, TangentSpace I (f z), (Continuous fun z => (⟨f z, w z⟩ : TangentBundle I M)) ∧
      ∀ z, LinearIndependent ℝ ![v z, w z] := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let b : Basis (Fin 2) ℝ E := finBasisOfFinrankEq ℝ E hE
  let r : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := (finBasis ℝ E).orientation
  let D (x : E) : E →ₗ[ℝ] ℝ := b.det.toMultilinearMap.toLinearMap ![x, 0] 1
  have hD (x y : E) : D x y = b.det ![x, y] :=
    congrArg b.det (by ext i; fin_cases i <;> rfl)
  let t (z : Circle) : Set (TangentSpace I (f z)) := {w | 0 < o.sign r (f z) * D (v z) w}
  have ht z : Convex ℝ (t z) :=
    (convex_Ioi (0 : ℝ)).linear_preimage (o.sign r (f z) • D (v z))
  suffices hloc : ∀ z₀, ∃ U ∈ 𝓝 z₀, ∃ s : ∀ z, TangentSpace I (f z),
      ContinuousOn (fun z => (⟨f z, s z⟩ : TangentBundle I M)) U ∧ ∀ z ∈ U, s z ∈ t z by
    obtain ⟨w, hw, hwt⟩ := exists_continuous_field_of_local f ht hloc
    refine ⟨w, hw, fun z => ?_⟩
    by_contra h
    exact (hwt z).ne' (mul_eq_zero_of_right _ ((hD _ _).trans (b.det.map_linearDependent _ h)))
  intro z₀
  set e := trivializationAt E (TangentSpace I : M → Type _) (f z₀)
  have hmem := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) (f z₀)
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : E, 0 < o.sign r (f z₀) * D (v z₀) w₀ := by
    have hx : @Ne E (v z₀) 0 := hv₀ z₀
    obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (by omega) hx
    have hd : o.sign r (f z₀) * D (v z₀) y ≠ 0 :=
      mul_ne_zero (by unfold Orientation.sign; split_ifs <;> norm_num) ((hD _ _).trans_ne
        (b.is_basis_iff_det.1 ⟨hy, hy.span_eq_top_of_card_eq_finrank (by simp [hE])⟩).ne_zero)
    refine ⟨(o.sign r (f z₀) * D (v z₀) y) • y, ?_⟩
    rw [map_smul, smul_eq_mul, mul_left_comm]
    exact mul_self_pos.2 hd
  have hv' := (FiberBundle.continuousAt_totalSpace _ _).1 (hv.continuousAt (x := z₀))
  have h1 : ∀ᶠ z in 𝓝 z₀, 0 < o.sign r (f z₀) * D (e ⟨f z, v z⟩).2 w₀ := by
    have hc : Continuous fun x : E => o.sign r (f z₀) * D x w₀ := by
      simp only [hD]
      exact continuous_const.mul ((continuous_basis_det b).comp (continuous_pi fun i => by
        fin_cases i
        exacts [continuous_id, continuous_const]))
    refine (hc.continuousAt.comp hv'.2).eventually (lt_mem_nhds ?_)
    have h : (e ⟨f z₀, v z₀⟩).2 = v z₀ := tangentCoordChange_self (mem_extChartAt_source _)
    exact hw₀.trans_eq (congrArg (fun x => o.sign r (f z₀) * D x w₀) h.symm)
  have h2 := f.continuous.continuousAt.eventually (o.eventually_sign_mul_det_pos r (f z₀))
  have h3 := f.continuous.continuousAt.eventually (e.open_baseSet.mem_nhds hmem)
  refine ⟨_, h1.and (h2.and h3), fun z => e.symm (f z) w₀, ?_, fun z hz => ?_⟩
  · exact e.continuousOn_symm.comp (f := fun z => (f z, w₀)) (by fun_prop) fun z hz =>
      ⟨hz.2.2, trivial⟩
  · obtain ⟨hz1, hz2, hz3⟩ := hz
    set A : E →L[ℝ] E := tangentCoordChange I (f z) (f z₀) (f z)
    have hA (x y : E) : D (A x) (A y) = A.det * D x y := by
      rw [hD, hD]
      exact (congrArg b.det (by ext i; fin_cases i <;> rfl)).trans (b.det_comp A ![x, y])
    have hw : A (e.symm (f z) w₀) = w₀ := congrArg Prod.snd (e.apply_mk_symm hz3 w₀)
    have h1 : D (A (v z)) w₀ = A.det * D (v z) (e.symm (f z) w₀) :=
      (congrArg (D (A (v z))) hw.symm).trans (hA _ _)
    have h2 : 0 < (o.sign r (f z₀) * A.det) ^ 2 * (o.sign r (f z) * D (v z) (e.symm (f z) w₀)) :=
      (mul_pos hz2 (hz1.trans_eq (congrArg _ h1))).trans_eq (by ring)
    exact pos_of_mul_pos_right h2 (sq_nonneg _)

/-- **The homotopy class of a tangent section is well defined.**  Let `γ` be a smooth regular closed
curve on an oriented surface.  Every nowhere vanishing continuous field `σ` of tangent vectors along
`γ` whose vectors are tangent to the curve is homotopic to the tangent lift of `γ`, through nowhere
vanishing fields of tangent vectors along `γ`. -/
theorem homotopicWith_tangentLift (hE : finrank ℝ E = 2) (o : Manifold.Orientation I M)
    (γ : Circle → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (σ : C(Circle, PuncturedTangentBundle I M))
    (hσ : ∀ z, ∃ c : ℝ, (σ z).1 = ⟨γ z, c • (circleVelocity γ z).2⟩) :
    ContinuousMap.HomotopicWith σ (tangentLift γ hγ hreg) fun f => ∀ z, proj (f z) = γ z := by
  choose c hc using hσ
  let v (z : Circle) : TangentSpace I (γ z) := (circleVelocity γ z).2
  have hv : Continuous fun z => (⟨γ z, v z⟩ : TangentBundle I M) :=
    continuous_subtype_val.comp (tangentLift γ hγ hreg).continuous
  have hs : Continuous fun z => (⟨γ z, c z • v z⟩ : TangentBundle I M) :=
    (continuous_subtype_val.comp σ.continuous).congr hc
  have hc₀ z : c z ≠ 0 := fun h => (σ z).2 (by rw [hc, h]; exact zero_smul ℝ _)
  obtain ⟨w, hw, hvw⟩ : ∃ w : ∀ z, TangentSpace I (γ z),
      (Continuous fun z => (⟨γ z, w z⟩ : TangentBundle I M)) ∧
        ∀ z, LinearIndependent ℝ ![v z, w z] :=
    exists_linearIndependent_field hE o (proj.comp (tangentLift γ hγ hreg)) hv
      fun z => (tangentLift γ hγ hreg z).2
  have hne (t : ℝ) (z : Circle) :
      (1 - t) • (c z • v z) + t • ((1 : ℝ) • v z + (1 - t) • w z) ≠ 0 := fun h => by
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hvw z) ((1 - t) * c z + t) (t * (1 - t))
      (Eq.trans (by module) h)
    rcases mul_eq_zero.1 h2 with rfl | h2
    · exact hc₀ z (by linarith)
    · obtain rfl : t = 1 := by linarith
      norm_num at h1
  refine ⟨⟨⟨⟨fun x => ⟨⟨γ x.2, (1 - x.1 : ℝ) • (c x.2 • v x.2) +
    (x.1 : ℝ) • ((1 : ℝ) • v x.2 + (1 - x.1 : ℝ) • w x.2)⟩, hne _ _⟩, ?_⟩,
      fun z => ?_, fun z => ?_⟩, fun _ _ => rfl⟩⟩
  · exact (continuous_smul_add_smul (hs.comp continuous_snd) (continuous_smul_add_smul
      (hv.comp continuous_snd) (hw.comp continuous_snd) continuous_const (by fun_prop))
      (by fun_prop) (by fun_prop)).subtype_mk _
  · have h : (1 - 0 : ℝ) • (c z • v z) + (0 : ℝ) • ((1 : ℝ) • v z + (1 - 0 : ℝ) • w z) =
        c z • v z := by module
    exact Subtype.ext ((congrArg (TotalSpace.mk (γ z)) h).trans (hc z).symm)
  · have h : (1 - 1 : ℝ) • (c z • v z) + (1 : ℝ) • ((1 : ℝ) • v z + (1 - 1 : ℝ) • w z) = v z := by
      module
    exact Subtype.ext (congrArg (TotalSpace.mk (γ z)) h)

end Manifold.PuncturedTangentBundle
