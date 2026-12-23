import Canon.Topology.Stratified.LocallyConical
import Canon.Topology.Stratified.OpenCone
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The open cone is its own local model

The coordinates of the strata of `StratifiedSpace.openCone S` are the products of those of `S`
with the height, so the whole cone is a neighbourhood of each of its points isomorphic to the
product of no Euclidean factor and one open cone on `S`.

## Main results

* `StratifiedSpace.contMDiff_toStratum`, `StratifiedSpace.contMDiff_stratumHomeomorph`: the
  strata of positive dimension of the cone are diffeomorphic to the products.
* `StratifiedSpace.hasProductConeNhdAt_openCone`: the cone is its own model.
* `StratifiedSpace.isLocallyConical_openCone`: the cone on a nonempty locally conical space is
  locally conical.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace StratifiedSpace

open PointedOpenCone

theorem contMDiff_id_coneCharted (k : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin k)) ℝ) M]
    [IsManifold ((𝓡 k).prod 𝓘(ℝ, ℝ)) ∞ M] :
    letI := coneCharted k M
    ContMDiff ((𝓡 k).prod 𝓘(ℝ, ℝ)) (𝓡 (k + 1)) ∞ (id : M → M) := by
  let _ := coneCharted k M
  intro x
  refine contMDiffAt_iff_target.2 ⟨continuousAt_id, ?_⟩
  exact ((coneCoord k).contDiff.contMDiff (n := ∞)).contMDiffAt.comp x contMDiffAt_extChartAt

theorem contMDiff_id_coneCharted_symm (k : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin k)) ℝ) M]
    [IsManifold ((𝓡 k).prod 𝓘(ℝ, ℝ)) ∞ M] :
    letI := coneCharted k M
    ContMDiff (𝓡 (k + 1)) ((𝓡 k).prod 𝓘(ℝ, ℝ)) ∞ (id : M → M) := by
  let _ := coneCharted k M
  have := isManifold_coneCharted k M
  intro x
  refine contMDiffAt_iff_target.2 ⟨continuousAt_id, ?_⟩
  refine (((coneCoord k).symm.contDiff.contMDiff (n := ∞)).contMDiffAt.comp x
    contMDiffAt_extChartAt).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact ((coneCoord k).symm_apply_apply _).symm

variable {X : Type u} [TopologicalSpace X] {n : ℕ} (S : StratifiedSpace X n) (k : ℕ)

/-- Placing a stratum of the base at a height is smooth into the stratum of the cone. -/
theorem contMDiff_toStratum :
    letI := S.chartedSpace k
    letI : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1)))
        (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) (k + 1)) :=
      (openCone S).chartedSpace (k + 1)
    ContMDiff ((𝓡 k).prod 𝓘(ℝ, ℝ)) (𝓡 (k + 1)) ∞ (toStratum S.skeleton k) := by
  let _ := S.chartedSpace k
  have := S.isManifold k
  let _ := coneCharted k (Set.filtrationStratum S.skeleton k × Ioo (0 : ℝ) 1)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1)))
      (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) (k + 1)) :=
    (openCone S).chartedSpace (k + 1)
  exact contMDiffOn_univ.1 (Homeomorph.contMDiffOn_pullback (𝓡 (k + 1))
    ((𝓡 k).prod 𝓘(ℝ, ℝ)) (stratumHomeomorph S.skeleton k)
    ((contMDiff_id_coneCharted k _).contMDiffOn.congr fun p _ =>
      (stratumHomeomorph S.skeleton k).apply_symm_apply p))

/-- Base point and height are smooth on the stratum of the cone. -/
theorem contMDiff_stratumHomeomorph :
    letI := S.chartedSpace k
    letI : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1)))
        (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) (k + 1)) :=
      (openCone S).chartedSpace (k + 1)
    ContMDiff (𝓡 (k + 1)) ((𝓡 k).prod 𝓘(ℝ, ℝ)) ∞ (stratumHomeomorph S.skeleton k) := by
  let _ := S.chartedSpace k
  have := S.isManifold k
  let _ := coneCharted k (Set.filtrationStratum S.skeleton k × Ioo (0 : ℝ) 1)
  have := isManifold_coneCharted k (Set.filtrationStratum S.skeleton k × Ioo (0 : ℝ) 1)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1)))
      (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) (k + 1)) :=
    (openCone S).chartedSpace (k + 1)
  have : IsManifold (𝓡 (k + 1)) ∞
      (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) (k + 1)) :=
    (openCone S).isManifold (k + 1)
  intro q
  have h : ContMDiffAt (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (stratumHomeomorph S.skeleton k) q := by
    refine contMDiffAt_iff_target.2 ⟨(stratumHomeomorph S.skeleton k).continuous.continuousAt, ?_⟩
    exact contMDiffAt_extChartAt (I := 𝓡 (k + 1)) (x := q)
  exact (contMDiff_id_coneCharted_symm k _ _).comp q h

/-- In coordinates `(height, chart of the base)` a point of the cone has invertible
differential. -/
theorem smooth_coneParam {J : ℕ} (hJ : J = k + 1) (c : Set.filtrationStratum S.skeleton k)
    (g : (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ) →
      Set.filtrationStratum (openCone S).skeleton J)
    (z : (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ)) (hz : z.2 0 0 ∈ Ioo (0 : ℝ) 1)
    (hc : letI := S.chartedSpace k
      WithLp.toLp 2 (Fin.tail (z.2 0)) ∈ (chartAt (EuclideanSpace ℝ (Fin k)) c).target)
    (hg : letI := S.chartedSpace k
      ∀ᶠ w in 𝓝 z, ∃ h : w.2 0 0 ∈ Ioo (0 : ℝ) 1, (g w : PointedOpenCone X) =
        interiorPoint ((((chartAt (EuclideanSpace ℝ (Fin k)) c).symm
          (WithLp.toLp 2 (Fin.tail (w.2 0)))) : X), ⟨w.2 0 0, h⟩)) :
    letI := (openCone S).chartedSpace J
    ContMDiffAt 𝓘(ℝ, (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ)) (𝓡 J) ∞ g z ∧
      Function.Injective
        (mfderiv 𝓘(ℝ, (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ)) (𝓡 J) g z) := by
  subst hJ
  let _ := S.chartedSpace k
  have := S.isManifold k
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1)))
      (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) (k + 1)) :=
    (openCone S).chartedSpace (k + 1)
  have : IsManifold (𝓡 (k + 1)) ∞
      (Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) (k + 1)) :=
    (openCone S).isManifold (k + 1)
  change (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ) →
    Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) (k + 1) at g
  show ContMDiffAt _ (𝓡 (k + 1)) ∞ g z ∧ _
  set ψ := chartAt (EuclideanSpace ℝ (Fin k)) c with hψ
  let base : (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ) → EuclideanSpace ℝ (Fin k) :=
    fun w => WithLp.toLp 2 (Fin.tail (w.2 0))
  have hbase : ContDiff ℝ ∞ base :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i =>
      (contDiff_apply ℝ ℝ i.succ).comp ((contDiff_apply ℝ (Fin (k + 1) → ℝ) 0).comp contDiff_snd))
  have hheight : ContDiff ℝ ∞ fun w : (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ) => w.2 0 0 :=
    (contDiff_apply ℝ ℝ (0 : Fin (k + 1))).comp
      ((contDiff_apply ℝ (Fin (k + 1) → ℝ) 0).comp contDiff_snd)
  classical
  let height : (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ) → Ioo (0 : ℝ) 1 := fun w =>
    if h : w.2 0 0 ∈ Ioo (0 : ℝ) 1 then ⟨_, h⟩ else ⟨_, hz⟩
  have hnear : ∀ᶠ w : (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ) in 𝓝 z, w.2 0 0 ∈ Ioo (0 : ℝ) 1 :=
    hheight.continuous.continuousAt (isOpen_Ioo.mem_nhds hz)
  have hpair : ContMDiffAt 𝓘(ℝ, (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ))
      ((𝓡 k).prod 𝓘(ℝ, ℝ)) ∞ (fun w => (ψ.symm (base w), height w)) z := by
    refine ContMDiffAt.prodMk ?_ ?_
    · exact ((contMDiffOn_chart_symm (I := 𝓡 k) (n := ∞) (x := c)).contMDiffAt
        (ψ.open_target.mem_nhds hc)).comp z hbase.contMDiff.contMDiffAt
    · have hval : ContMDiffAt 𝓘(ℝ, (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ)) 𝓘(ℝ, ℝ) ∞
          (Subtype.val ∘ height) z := hheight.contMDiff.contMDiffAt.congr_of_eventuallyEq
        (hnear.mono fun w hw => by simp only [Function.comp_apply, height, dif_pos hw])
      exact contMDiffAt_iff_target.2
        ⟨IsInducing.subtypeVal.continuousAt_iff.2 hval.continuousAt, hval⟩
  have hgeq : g =ᶠ[𝓝 z] fun w => toStratum S.skeleton k (ψ.symm (base w), height w) :=
    hg.mono fun w hw => Subtype.ext (by
      obtain ⟨h, hw⟩ := hw
      simp only [hw, toStratum, height, dif_pos h, base])
  have hsm : ContMDiffAt 𝓘(ℝ, (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ)) (𝓡 (k + 1)) ∞ g z :=
    ((contMDiff_toStratum S k _).comp z hpair).congr_of_eventuallyEq hgeq
  refine ⟨hsm, ?_⟩
  let L : EuclideanSpace ℝ (Fin k) × ℝ → (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ) :=
    fun p => (0, fun _ => (coneCoord k p).ofLp)
  have hL : ContDiff ℝ ∞ L := contDiff_const.prodMk (contDiff_pi.2 fun _ =>
    (EuclideanSpace.equiv (Fin (k + 1)) ℝ).contDiff.comp (coneCoord k).contDiff)
  let h : Set.filtrationStratum (PointedOpenCone.skeleton S.skeleton) (k + 1) →
      (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ) := fun q =>
    L (ψ (stratumHomeomorph S.skeleton k q).1, ((stratumHomeomorph S.skeleton k q).2 : ℝ))
  have hmem : ψ.symm (base z) ∈ ψ.source := ψ.map_target hc
  have hh : ContMDiffAt (𝓡 (k + 1)) 𝓘(ℝ, (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ)) ∞ h (g z) := by
    have h1 : (stratumHomeomorph S.skeleton k (g z)).1 ∈ ψ.source := by
      rw [hgeq.self_of_nhds]
      simp only [← stratumHomeomorph_symm_apply, Homeomorph.apply_symm_apply]
      exact hmem
    have hs := contMDiff_stratumHomeomorph S k (g z)
    exact hL.contMDiff.contMDiffAt.comp (g z)
      ((((contMDiffOn_chart (I := 𝓡 k) (n := ∞) (x := c)).contMDiffAt
          (ψ.open_source.mem_nhds h1)).comp (g z) hs.fst).prodMk_space
        ((contMDiff_subtype_val (U := OpenInterval.opens 0 1) _).comp (g z) hs.snd))
  have hid : h ∘ g =ᶠ[𝓝 z] id := by
    filter_upwards [hgeq, hnear,
      hbase.continuous.continuousAt (ψ.open_target.mem_nhds hc)] with w hw hw' hw''
    show L (ψ (stratumHomeomorph S.skeleton k (g w)).1,
      ((stratumHomeomorph S.skeleton k (g w)).2 : ℝ)) = w
    rw [hw, ← stratumHomeomorph_symm_apply, Homeomorph.apply_symm_apply, ψ.right_inv hw'']
    refine Prod.ext (Subsingleton.elim _ _) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    ext j
    have hhw : (height w : ℝ) = w.2 0 0 := by simp only [height, dif_pos hw']
    simp only [L, hhw]
    cases j using Fin.cases <;> simp [base, coneCoord_apply]
  intro a b hab
  have hcomp := mfderiv_comp z (hh.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
  rw [hid.mfderiv_eq, mfderiv_id] at hcomp
  have e : ∀ v, v = mfderiv (𝓡 (k + 1)) 𝓘(ℝ, (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ)) h (g z)
      (mfderiv 𝓘(ℝ, (Fin 0 → ℝ) × (Fin 1 → Fin (k + 1) → ℝ)) (𝓡 (k + 1)) g z v) :=
    fun v => DFunLike.congr_fun hcomp v
  exact (e a).trans ((congrArg _ hab).trans (e b).symm)

/-- The identity of the cone, as a map to the model with one cone and no Euclidean factor. -/
def coneModelHomeomorph (X : Type u) [TopologicalSpace X] :
    (univ : Set (PointedOpenCone X)) ≃ₜ (Fin 0 → ℝ) × (Fin 1 → PointedOpenCone X) where
  toFun v := (0, fun _ => v)
  invFun w := ⟨w.2 0, mem_univ _⟩
  left_inv _ := rfl
  right_inv w := Prod.ext (Subsingleton.elim _ _)
    (funext fun i => congrArg w.2 (Subsingleton.elim 0 i))
  continuous_toFun := continuous_const.prodMk (continuous_pi fun _ => continuous_subtype_val)
  continuous_invFun := ((continuous_apply 0).comp continuous_snd).subtype_mk _

/-- The whole cone is isomorphic to the model given by one cone on the base. -/
theorem hasProductConeNhdAt_openCone (x : PointedOpenCone X) :
    (openCone S).HasProductConeNhdAt x 0 (dim := fun _ : Fin 1 => n)
      (P := fun _ : Fin 1 => X) (fun _ => S) := by
  refine ⟨univ, isOpen_univ, mem_univ x, coneModelHomeomorph X, fun j v => ?_,
    fun (d : Fin 1 → ℕ) c z hz => ?_⟩
  · constructor
    · exact fun hv => ⟨fun _ => j, (by simp : 0 + ∑ _i : Fin 1, j ≤ j), fun _ => hv⟩
    · rintro ⟨d, hd, hd'⟩
      change 0 + ∑ i : Fin 1, d i ≤ j at hd
      refine (openCone S).monotone_skeleton ?_ (hd' (0 : Fin 1))
      simpa using hd
  · obtain ⟨a, rfl⟩ : ∃ a, d = fun _ => a :=
      ⟨d 0, funext fun i => congrArg d (Subsingleton.elim i 0)⟩
    show ∃ g : (Fin 0 → ℝ) × (Fin 1 → Fin a → ℝ) →
      Set.filtrationStratum (openCone S).skeleton (0 + ∑ _i : Fin 1, a), _
    have hJ : (0 + ∑ _i : Fin 1, a) = a := by simp
    rcases a with _ | a
    · refine ⟨fun _ => ⟨apex, ?_⟩, Eventually.of_forall fun w => rfl, ?_⟩
      · rw [hJ]; exact apex_mem_skeleton S.skeleton 0
      let _ := (openCone S).chartedSpace (0 + ∑ _i : Fin 1, 0)
      exact ⟨contMDiffAt_const, fun v w _ => Subsingleton.elim
        (α := (Fin 0 → ℝ) × (Fin 1 → Fin 0 → ℝ)) v w⟩
    · classical
      let _ := S.chartedSpace a
      let c0 : Set.filtrationStratum S.skeleton a := c (0 : Fin 1) a rfl
      obtain ⟨hz0, hzc⟩ := hz (0 : Fin 1)
      let g : (Fin 0 → ℝ) × (Fin 1 → Fin (a + 1) → ℝ) →
          Set.filtrationStratum (openCone S).skeleton (0 + ∑ _i : Fin 1, (a + 1)) := fun w =>
        if h : w.2 0 0 ∈ Ioo (0 : ℝ) 1 then
          ⟨interiorPoint ((((chartAt (EuclideanSpace ℝ (Fin a)) c0).symm
              (WithLp.toLp 2 (Fin.tail (w.2 0)))) : X), ⟨w.2 0 0, h⟩), by
            rw [hJ]; exact (interiorPoint_mem_stratum_iff _ _ _).2 (Subtype.prop _)⟩
        else ⟨interiorPoint ((c0 : X), ⟨z.2 0 0, hz0⟩), by
            rw [hJ]; exact (interiorPoint_mem_stratum_iff _ _ _).2 c0.2⟩
      have hnear : ∀ᶠ w : (Fin 0 → ℝ) × (Fin 1 → Fin (a + 1) → ℝ) in 𝓝 z,
          w.2 0 0 ∈ Ioo (0 : ℝ) 1 :=
        ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_snd)).continuousAt
          (isOpen_Ioo.mem_nhds hz0)
      refine ⟨g, hnear.mono fun w hw => ?_, smooth_coneParam S a hJ c0 g z hz0 hzc
        (hnear.mono fun w hw => ⟨hw, by simp only [g, dif_pos hw]⟩)⟩
      show (g w : PointedOpenCone X) = stratumParam S (a + 1) (c (0 : Fin 1)) (w.2 0)
      refine (congrArg Subtype.val (dif_pos hw)).trans ?_
      exact (dif_pos (t := fun h => Quotient.mk (PointedOpenCone.setoid X)
        (Sum.inr ((((chartAt (EuclideanSpace ℝ (Fin a)) c0).symm
          (WithLp.toLp 2 (Fin.tail (w.2 0)))) : X), ⟨w.2 0 0, h.1.le, h.2⟩)))
        (e := fun _ => PointedOpenCone.apex) hw).symm

/-- The model given by one cone on a nonempty locally conical space. -/
def coneConicalModel [Nonempty X] (h : S.IsLocallyConical) : ConicalModel.{u} (n + 1) where
  k := 0
  m := 1
  dim _ := n
  base _ := X
  stratified _ := S
  nonempty_base _ := inferInstance
  isLocallyConical _ := h
  dim_eq := by simp

theorem isLocallyConicalWith_openCone [Nonempty X] (h : S.IsLocallyConical) :
    (openCone S).IsLocallyConicalWith {coneConicalModel S h} :=
  fun x => ⟨_, mem_insert_of_mem _ rfl, hasProductConeNhdAt_openCone S x⟩

/-- The open cone on a nonempty locally conical space is locally conical. -/
theorem isLocallyConical_openCone [Nonempty X] (h : S.IsLocallyConical) :
    (openCone S).IsLocallyConical := by
  rw [IsLocallyConical]
  exact fun x => ⟨0, 1, fun _ => n, fun _ => X, fun _ => inferInstance, fun _ => S, by simp,
    fun _ => inferInstance, fun _ => ⟨n.lt_succ_self, h⟩, hasProductConeNhdAt_openCone S x⟩

end StratifiedSpace
