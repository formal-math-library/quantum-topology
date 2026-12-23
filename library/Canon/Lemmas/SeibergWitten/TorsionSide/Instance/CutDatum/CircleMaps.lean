/-
Maps to the circle of a cut manifold with constant forms on the collars of the seams.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Admissible
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Neck

/-!
# Circle maps of a cut manifold

On the collar of a seam a map to the circle is the turn of a linear function up to a periodic one,
which can be cut off.  The linear functions of the coordinates of first homology have, combined by
a real class which pulls back to the classes of the data of the pieces, the first coordinate of the
collar as their sum, as on the ends of the data.  So the form of the class is the direction of the
field along the seams.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_endPeriods`: the class of a datum on a
  torus.
* `SeibergWitten.TorsionSide.TorusCut.IsMatched.exists_circleMaps`: the maps.
* `SeibergWitten.TorsionSide.TorusCut.Neck.sum_angularForm_eq_direction`: in the frame of the
  necks.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Manifold AlgebraicTopology CircleLattice SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

attribute [local instance] finrank_real_complex_fact'

/-- Classes of the two circles of the torus and their windings. -/
theorem exists_torusClasses :
    ∃ (p q : integralH1 Torus →+ ℤ) (c c' : integralH1 Torus),
      IsWindingHom (fun z : Torus => (z.1 : ℂ)) p ∧ IsWindingHom (fun z : Torus => (z.2 : ℂ)) q ∧
        p c = 1 ∧ q c = 0 ∧ p c' = 0 ∧ q c' = 1 := by
  obtain ⟨γ, hγ⟩ := exists_addEquiv_isWindingHom_circle
  have hp := hγ.comp_continuousMap (⟨Prod.fst, continuous_fst⟩ : C(Torus, Circle))
  have hq := hγ.comp_continuousMap (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle))
  let inl : C(Circle, Torus) := ⟨fun z => (z, 1), by fun_prop⟩
  let inr : C(Circle, Torus) := ⟨fun z => (1, z), by fun_prop⟩
  have hmap : ∀ (u : C(Torus, Circle)) (e : C(Circle, Torus)),
      γ (integralH1.map u (integralH1.map e (γ.symm 1))) =
        γ (integralH1.map (u.comp e) (γ.symm 1)) := fun u e => by
    rw [integralH1.map_comp_apply]
  refine ⟨_, _, integralH1.map inl (γ.symm 1), integralH1.map inr (γ.symm 1), hp, hq, ?_, ?_, ?_,
    ?_⟩
  · show γ (integralH1.map _ _) = 1
    rw [hmap, show (⟨Prod.fst, continuous_fst⟩ : C(Torus, Circle)).comp inl =
      ContinuousMap.id _ from rfl, integralH1.map_id]
    simp
  · show γ (integralH1.map _ _) = 0
    rw [hmap, show (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle)).comp inl =
      ContinuousMap.const _ 1 from rfl, integralH1.map_const]
    simp
  · show γ (integralH1.map _ _) = 0
    rw [hmap, show (⟨Prod.fst, continuous_fst⟩ : C(Torus, Circle)).comp inr =
      ContinuousMap.const _ 1 from rfl, integralH1.map_const]
    simp
  · show γ (integralH1.map _ _) = 1
    rw [hmap, show (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle)).comp inr =
      ContinuousMap.id _ from rfl, integralH1.map_id]
    simp

namespace TorusManifold

/-- A map to the circle on an end is a monomial up to the turn of a function. -/
theorem exists_monomial_of_isWindingHom (P : TorusManifold) {F : P.carrier → ℂ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) {α : integralH1 P.carrier →+ ℤ} (hw : IsWindingHom F α)
    (i : Fin P.numEnds) :
    ∃ (m k : ℤ) (g : Torus × ℝ → ℝ), ContMDiff endModel 𝓘(ℝ) ∞ g ∧
      (∀ y, F (P.endCollar i y) = turn (m * y 0 + k * y 1 + g (torusCover y))) ∧
      ∀ (p q : integralH1 Torus →+ ℤ), IsWindingHom (fun z : Torus => (z.1 : ℂ)) p →
        IsWindingHom (fun z : Torus => (z.2 : ℂ)) q → ∀ c : integralH1 Torus,
          α (integralH1.map (P.torus i) c) = m * p c + k * q c := by
  obtain ⟨m, k, g, hg, hR⟩ := exists_monomial_mul_turn
    (hF.comp (P.isLocalDiffeomorph_torusEnd i).contMDiff) fun q => hw.2.1 (P.torusEnd i q)
  refine ⟨m, k, g, hg, fun y => ?_, fun p q hp hq c => ?_⟩
  · have hturn : ∀ (t : ℝ) (l : ℤ), turn t ^ l = turn (l * t) := fun t l => by
      simp only [turn, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    show (F ∘ P.torusEnd i) (torusCover y) = _
    rw [hR, (coe_torusCover_fst y).1, (coe_torusCover_fst y).2, hturn, hturn, ← turn_add,
      ← turn_add]
  · have h := hw.comp_continuousMap (P.torus i)
    have hgc : Continuous fun z : Torus => -g (z, 0) :=
      (hg.continuous.comp (continuous_id.prodMk continuous_const)).neg
    have hprod := isWindingHom_mul h (FrameHodge.isWindingHom_turn hgc)
    have he : (fun z : Torus => F (P.torus i z) * turn (-g (z, 0))) =
        fun z => (z.1 : ℂ) ^ m * (z.2 : ℂ) ^ k := funext fun z => by
      show (F ∘ P.torusEnd i) (z, 0) * _ = _
      rw [hR, mul_assoc, ← turn_add, add_neg_cancel, show turn 0 = 1 by simp [turn], mul_one]
    rw [he, add_zero] at hprod
    exact winding_monomial_eq hprod hp hq c

namespace Data

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- **The class of a datum on the torus of an end** has the first of the linear coordinates as its
linear function. -/
theorem exists_endPeriods (i : Fin P.numEnds) :
    ∃ X X' : ℝ, (∀ (p q : integralH1 Torus →+ ℤ), IsWindingHom (fun z : Torus => (z.1 : ℂ)) p →
        IsWindingHom (fun z : Torus => (z.2 : ℂ)) q → ∀ c : integralH1 Torus,
          ∑ j, d.periods j * (b.coord j (P.classMap (integralH1.map (P.torus i) c)) : ℝ) =
            X * p c + X' * q c) ∧
      ∀ y : Fin 3 → ℝ, y 2 = 0 → X * d.endCoord i y 0 + X' * d.endCoord i y 1 = y 0 := by
  choose a ha₂ ha using d.exists_angularForm_eq i
  choose m k g hg hturn hclass using d.exists_monomial i
  set A := d.endCoord i with hA
  refine ⟨∑ j, d.periods j * (m j : ℝ), ∑ j, d.periods j * (k j : ℝ), fun p q hp hq c => ?_,
    fun y hy => ?_⟩
  · simp only [hclass _ p q hp hq c, Int.cast_add, Int.cast_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- the lift of each map along the periods
  have hlin : ∀ (p q : ℤ) (j : Fin n), (m j * p + k j * q : ℝ) =
      ∑ l, A.symm ![(p : ℝ), q, 0] l * a j l := by
    intro p q j
    set v := A.symm ![(p : ℝ), q, 0] with hv
    set h : (Fin 3 → ℝ) → ℝ := fun z => m j * A z 0 + k j * A z 1 + g j (torusCover (A z)) with hh
    have hA' : ∀ l, ContDiff ℝ ∞ fun z => A z l := fun l =>
      (contDiff_apply ℝ ℝ l).comp A.contDiff
    have hhs : ContDiff ℝ ∞ h :=
      ((contDiff_const.mul (hA' 0)).add (contDiff_const.mul (hA' 1))).add
        (contMDiff_iff_contDiff.1 (((hg j).comp contMDiff_torusCover).comp A.contDiff.contMDiff))
    set L : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ l, a j l • ContinuousLinearMap.proj l
    have hL : ∀ z, L z = ∑ l, z l * a j l := fun z => by
      simp [L, mul_comm]
    have hderiv : ∀ z : Fin 3 → ℝ, 0 < z 2 → fderiv ℝ h z = L := fun z hz => by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [pi_eq_sum_univ' w]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun l _ => congrArg (w l • ·) ?_
      have hΦ : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i A) z :=
        (((P.isLocalDiffeomorph_torusEnd i).contMDiff.comp contMDiff_torusCover).comp
          A.contDiff.contMDiff).mdifferentiableAt (by simp)
      have e1 := angularForm_comp_mfderiv ((d.contMDiff_circleMap j).mdifferentiableAt (by simp))
        hΦ (Pi.single l 1 : Fin 3 → ℝ)
      rw [show d.circleMap j ∘ P.endMap i A = fun z => turn (h z) from
        funext fun z => hturn j (A z)] at e1
      have e2 := Manifold.angularForm_exp_apply 𝓘(ℝ, Fin 3 → ℝ)
        (g := h) (x := z) (hhs.contMDiff.mdifferentiableAt (by simp))
        ![(Pi.single l 1 : Fin 3 → ℝ)]
      rw [mfderiv_eq_fderiv] at e2
      refine e2.symm.trans (e1.symm.trans ?_)
      refine Eq.trans ?_ ((ha j z hz l).trans ?_)
      · congr 1
        funext s
        fin_cases s
        exact d.mfderiv_endMap i z hz l
      · rw [hL, Finset.sum_eq_single l]
        · simp
        · intro s _ hs
          simp [hs]
        · simp
    have hconv : IsPreconnected {z : Fin 3 → ℝ | 0 < z 2} :=
      ((convex_Ioi (0 : ℝ)).linear_preimage
        (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)).isPreconnected
    obtain ⟨c, hc⟩ := (isOpen_lt continuous_const (continuous_apply 2)).exists_is_const_of_fderiv_eq_zero
      hconv (f := fun z => h z - L z)
      ((hhs.differentiable (by simp)).sub L.differentiable).differentiableOn
      fun z hz => by
        rw [fderiv_fun_sub ((hhs.differentiable (by simp)) z) L.differentiableAt, L.fderiv,
          hderiv z hz, sub_self]
        rfl
    set y₀ : Fin 3 → ℝ := Pi.single 2 1
    have hv2 : v 2 = 0 := by
      rw [← d.endCoord_two i v, hv, hA, ContinuousLinearEquiv.apply_symm_apply]
      simp
    have e0 := hc y₀ (by simp [y₀])
    have e1 := hc (y₀ + v) (by simp [y₀, hv2])
    have hAv : A v = ![(p : ℝ), q, 0] := A.apply_symm_apply _
    have hper : torusCover (A (y₀ + v)) = torusCover (A y₀) := by
      have hexp : ∀ (l : ℤ) (t : ℝ),
          Circle.exp (2 * Real.pi * (t + l)) = Circle.exp (2 * Real.pi * t) :=
        fun l t => Circle.exp_eq_exp.2 ⟨l, by ring⟩
      simp [torusCover, map_add, hAv, hexp]
    simp only [hh, hper] at e1
    simp only [hh] at e0
    have e2 := e1.trans e0.symm
    rw [← hL]
    simp [map_add, hAv] at e2 ⊢
    linarith
  have hx : ∀ l, ∑ j, d.periods j * a j l = (Pi.single 0 1 : Fin 3 → ℝ) l := fun l => by
    set y₀ : Fin 3 → ℝ := Pi.single 2 1 with hy₀
    have hy₀2 : 0 < y₀ 2 := by simp [hy₀]
    have hx₀ : 0 < d.exhaustion (P.endMap i A y₀) := by
      rw [d.exhaustion_endMap i hy₀2]
      exact hy₀2
    set x₀ := P.endMap i A y₀
    have e1 : ∀ j, a j l = ∑ s, axisTurn (direction d.isFrame d.endField x₀) l s *
        angularForm (𝓡 3) (d.circleMap j) x₀ (fun _ => d.frame s x₀) := fun j => by
      rw [← ha j y₀ hy₀2 l]
      set η := angularForm (𝓡 3) (d.circleMap j) x₀
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
        (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm η
      have hL : ∀ w, η (fun _ => w) = L w := fun w => rfl
      rw [hL]
      simp only [hL, flatField]
      exact (map_sum L _ _).trans (Finset.sum_congr rfl fun s _ =>
        (map_smul L _ _).trans (smul_eq_mul _ _))
    simp only [e1, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (d.periods _), ← Finset.mul_sum, d.angularForm_eq x₀ hx₀]
    exact congrFun (axisTurn_mulVec (d.isRotatedFlatRegion.direction_two x₀ hx₀)
      (d.isRotatedFlatRegion.sum_direction_sq x₀ hx₀)) l
  have hunit : ∀ p q : ℤ, (∑ j, d.periods j * (m j : ℝ)) * p +
      (∑ j, d.periods j * (k j : ℝ)) * q = A.symm ![(p : ℝ), q, 0] 0 := fun p q => by
    calc _ = ∑ j, d.periods j * (m j * p + k j * q : ℝ) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      _ = ∑ l, A.symm ![(p : ℝ), q, 0] l * ∑ j, d.periods j * a j l := by
          simp only [hlin, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by simp [hx, Fin.sum_univ_three]
  have h10 := hunit 1 0
  have h01 := hunit 0 1
  simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero, zero_add] at h10 h01
  have hy' : A y = A y 0 • ![(1 : ℝ), 0, 0] + A y 1 • ![(0 : ℝ), 1, 0] := funext fun l => by
    have h2 := (d.endCoord_two i y).trans hy
    fin_cases l <;> simp [hA, h2]
  have h := congrFun (congrArg A.symm hy') 0
  simp only [A.symm_apply_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← h10, ← h01] at h
  rw [h]
  ring

end Data

end TorusManifold

namespace TorusCut

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

/-- **The circle maps of a cut manifold**: on the collar of every seam their forms are constant and
horizontal, and their combination by a class pulling back to those of the data is the first
coordinate. -/
theorem IsMatched.exists_circleMaps (h : C.IsMatched d r) {nM : ℕ} (bM : Basis (Fin nM) ℤ M.H)
    (x : Fin nM → ℝ)
    (hx : ∀ a l, (d a).periods l = bM.constr ℤ x (TorusManifold.mapH (C.incl a) (b a l))) :
    ∃ F : Fin nM → M.carrier → ℂ, (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (F j)) ∧
      (∀ j, IsWindingHom (F j) ((bM.coord j).toAddMonoidHom.comp M.classMap)) ∧
      (∀ k j, ∃ w : Fin 3 → ℝ, w 2 = 0 ∧ ∀ y ∈ slab 1, ∀ v : Fin 3 → ℝ,
        angularForm (𝓡 3) (F j) (C.seamCollar d k y)
          ![mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y v] = ∑ l, w l * v l) ∧
      ∀ k, ∀ y ∈ slab 1, ∀ v : Fin 3 → ℝ,
        ∑ j, x j * angularForm (𝓡 3) (F j) (C.seamCollar d k y)
          ![mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y v] = v 0 := by
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : LocallyCompactSpace M.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  choose F₀ hF₀ hw₀ using fun j =>
    exists_contMDiff_isWindingHom (𝓡 3) ((bM.coord j).toAddMonoidHom.comp M.classMap)
  -- on the first side of each seam
  choose m q g hg hFg hclass using fun j (k : Fin C.numSeams) =>
    (P (C.side (k, false)).1).exists_monomial_of_isWindingHom
      ((hF₀ j).comp (C.isLocalDiffeomorph_incl (C.side (k, false)).1).contMDiff)
      ((hw₀ j).comp_continuousMap (C.incl (C.side (k, false)).1)) (C.side (k, false)).2
  let A : ∀ k : Fin C.numSeams, (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := fun k =>
    (d (C.side (k, false)).1).endCoord (C.side (k, false)).2
  have hA2 : ∀ k y, A k y 2 = y 2 := fun k y => (d _).endCoord_two _ y
  let lin : Fin nM → Fin C.numSeams → (Fin 3 → ℝ) → ℝ := fun j k y =>
    m j k * A k y 0 + q j k * A k y 1
  let w : Fin nM → Fin C.numSeams → Fin 3 → ℝ := fun j k l =>
    if l = 2 then 0 else lin j k (Pi.single l 1)
  let γ : Fin nM → Fin C.numSeams → (Fin 3 → ℝ) → ℝ := fun j k y =>
    lin j k y + g j k (torusCover (A k y)) - ∑ l, w j k l * y l
  have hFΦ : ∀ j k y, F₀ j (C.seamCollar d k y) =
      turn ((∑ l, w j k l * y l) + γ j k y) := fun j k y => by
    rw [show (∑ l, w j k l * y l) + γ j k y = lin j k y + g j k (torusCover (A k y)) from
      by simp only [γ]; ring]
    exact hFg j k (A k y)
  have hlinh : ∀ j k (l : Fin 3 → ℝ), l 2 = 0 → lin j k l = ∑ s, w j k s * l s := by
    intro j k l hl
    have hl' : l = l 0 • Pi.single 0 1 + l 1 • Pi.single 1 1 := funext fun s => by
      fin_cases s <;> simp [hl]
    conv_lhs => rw [hl']
    simp only [lin, w, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, hl]
    simp
    ring
  have hγper : ∀ j k, ∀ y ∈ slab 3, ∀ l ∈ C.seamPeriods d k, γ j k (y + l) = γ j k y := by
    intro j k y hy l hl
    have hΨ := (P (C.side (k, false)).1).isTorusCollar_endMap (C.side (k, false)).2 (A k) (hA2 k) 3
    have hl2 : l 2 = 0 := hΨ.horizontal l hl
    have hy' : y + l ∈ slab 3 := by simpa [mem_slab, hl2] using hy
    have he := (hΨ.eq_iff y hy (y + l) hy').2 (by rw [add_sub_cancel_left]; exact hl)
    have he' : torusCover (A k y) = torusCover (A k (y + l)) :=
      ((P _).isOpenEmbedding_torusEnd _).injective he
    simp only [γ, ← he', Pi.add_apply, mul_add, Finset.sum_add_distrib, ← hlinh j k l hl2]
    simp only [lin, map_add, Pi.add_apply]
    ring
  have hγs : ∀ j k, ContDiff ℝ ∞ (γ j k) := fun j k => by
    have hA' : ∀ l, ContDiff ℝ ∞ fun y => A k y l := fun l =>
      (contDiff_apply ℝ ℝ l).comp (A k).contDiff
    refine (((contDiff_const.mul (hA' 0)).add (contDiff_const.mul (hA' 1))).add
      (contMDiff_iff_contDiff.1 (((hg j k).comp contMDiff_torusCover).comp
        (A k).contDiff.contMDiff))).sub ?_
    exact ContDiff.sum fun l _ => contDiff_const.mul (contDiff_apply ℝ ℝ l)
  -- the periodic parts cut off
  let s : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let G : Fin nM → M.carrier → ℝ := fun j z =>
    ∑ k, collarExtend (C.seamCollar d k) 3 (fun _ => 0) (fun y => s (y 2) * γ j k y) z
  have hGs : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (G j) := fun j =>
    contMDiff_finsetSum fun k _ => (isTorusCollar_seamCollar k 3).contMDiff_collarExtend
      contMDiff_const
      (fun y hy l hl => by
        rw [hγper j k y hy l hl, Pi.add_apply,
          (isTorusCollar_seamCollar k 3).horizontal l hl, add_zero])
      (fun y _ => ((s.contDiff.comp (contDiff_apply ℝ ℝ 2)).mul (hγs j k)).contDiffAt)
      (ℓ' := 2) (by norm_num) fun y _ hy2 => by
        rw [s.zero_of_le_dist (le_of_le_of_eq hy2.le (by simp)), zero_mul]
  have hGΦ : ∀ j k, ∀ y ∈ slab 1, G j (C.seamCollar d k y) = γ j k y := fun j k y hy => by
    have hy3 : y ∈ slab 3 := lt_of_lt_of_le hy (show (1 : ℝ) ≤ 3 by norm_num)
    simp only [G]
    rw [Finset.sum_eq_single k]
    · rw [(isTorusCollar_seamCollar k 3).collarExtend_apply (fun z hz l hl => by
        rw [hγper j k z hz l hl, Pi.add_apply,
          (isTorusCollar_seamCollar k 3).horizontal l hl, add_zero]) hy3,
        s.one_of_mem_closedBall (by simpa [Real.dist_eq] using le_of_lt hy), one_mul]
    · intro l _ hl
      exact collarExtend_of_notMem _ _ fun ⟨z, _, hz⟩ => hl (h.eq_of_seamCollar_eq hz)
    · exact fun hk => absurd (Finset.mem_univ k) hk
  let F : Fin nM → M.carrier → ℂ := fun j z => F₀ j z * turn (-G j z)
  have hFs : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (F j) := fun j =>
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff
      ((hF₀ j).prodMk_space (contDiff_turn.comp_contMDiff (hGs j).neg))
  have hFw : ∀ j, IsWindingHom (F j) ((bM.coord j).toAddMonoidHom.comp M.classMap) := fun j => by
    have hm := isWindingHom_mul (hw₀ j) (FrameHodge.isWindingHom_turn (hGs j).neg.continuous)
    rwa [add_zero] at hm
  have hform : ∀ k j, ∀ y ∈ slab 1, ∀ v : Fin 3 → ℝ,
      angularForm (𝓡 3) (F j) (C.seamCollar d k y)
        ![mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y v] = ∑ l, w j k l * v l := by
    intro k j y hy v
    set L : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ l, w j k l • ContinuousLinearMap.proj l
    have hL : ∀ z, L z = ∑ l, w j k l * z l := fun z => by simp [L]
    rw [angularForm_comp_mfderiv ((hFs j).mdifferentiableAt (by simp))
      (((isTorusCollar_seamCollar k 1).contMDiffAt hy).mdifferentiableAt (by simp)) v]
    have hev : F j ∘ C.seamCollar d k =ᶠ[𝓝 y]
        fun z => Complex.exp (2 * Real.pi * L z * Complex.I) := by
      filter_upwards [(isOpen_slab 1).mem_nhds hy] with z hz
      show F₀ j (C.seamCollar d k z) * turn (-G j (C.seamCollar d k z)) = _
      rw [hFΦ, hGΦ j k z hz, ← turn_add, add_neg_cancel_right, hL]
      rfl
    have hcongr : angularForm 𝓘(ℝ, Fin 3 → ℝ) (F j ∘ C.seamCollar d k) y =
        angularForm 𝓘(ℝ, Fin 3 → ℝ) (fun z => Complex.exp (2 * Real.pi * L z * Complex.I)) y := by
      unfold angularForm
      rw [hev.mfderiv_eq, hev.eq_of_nhds]
    rw [hcongr]
    refine (Manifold.angularForm_exp_apply 𝓘(ℝ, Fin 3 → ℝ) (g := fun z => L z)
      L.differentiableAt.mdifferentiableAt ![v]).trans ?_
    rw [mfderiv_eq_fderiv, ← hL]
    exact congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] ℝ => T v) L.fderiv
  refine ⟨F, hFs, hFw, fun k j => ⟨w j k, by simp [w], hform k j⟩, fun k y hy v => ?_⟩
  simp only [hform k _ y hy v]
  obtain ⟨p, p', c, c', hp, hp', e1, e2, e3, e4⟩ := exists_torusClasses
  obtain ⟨X, X', hX, hXy⟩ := (d (C.side (k, false)).1).exists_endPeriods (C.side (k, false)).2
  -- the class on the torus seen in the manifold
  have hcls : ∀ u : integralH1 Torus, ∑ j, x j * (m j k * p u + q j k * p' u : ℝ) =
      X * p u + X' * p' u := fun u => by
    rw [← hX p p' hp hp' u]
    set z := (P (C.side (k, false)).1).classMap
      (integralH1.map ((P (C.side (k, false)).1).torus (C.side (k, false)).2) u)
    have hz : ∀ j, bM.coord j (TorusManifold.mapH (C.incl (C.side (k, false)).1) z) =
        m j k * p u + q j k * p' u := fun j => hclass j k p p' hp hp' u
    calc _ = bM.constr ℤ x (TorusManifold.mapH (C.incl (C.side (k, false)).1) z) := by
          rw [Basis.constr_apply_fintype]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [zsmul_eq_mul, Basis.equivFun_apply, ← Basis.coord_apply, hz]
          push_cast
          ring
      _ = _ := by
          conv_lhs => rw [← (b (C.side (k, false)).1).sum_repr z]
          simp only [map_sum, map_zsmul, ← hx, zsmul_eq_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Basis.coord_apply, mul_comm]
  have hm := hcls c
  have hq := hcls c'
  simp only [e1, e2, e3, e4, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero,
    zero_add] at hm hq
  -- on the horizontal part
  set v₀ : Fin 3 → ℝ := Function.update v 2 0 with hv₀
  have hv : ∀ j, ∑ l, w j k l * v l = lin j k v₀ := fun j => by
    rw [hlinh j k v₀ (by simp [v₀])]
    simp [v₀, w, Fin.sum_univ_three]
  simp only [hv, lin]
  calc _ = X * A k v₀ 0 + X' * A k v₀ 1 := by
        rw [← hm, ← hq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = v₀ 0 := hXy v₀ (by simp [v₀])
    _ = v 0 := by simp [v₀]

/-- **In the frame of the necks** the form of the class is the direction of the field. -/
theorem Neck.sum_angularForm_eq_direction (N : C.Neck d) {nM : ℕ} {x : Fin nM → ℝ}
    {F : Fin nM → M.carrier → ℂ}
    (hsum : ∀ k, ∀ y ∈ slab 1, ∀ v : Fin 3 → ℝ,
      ∑ j, x j * angularForm (𝓡 3) (F j) (C.seamCollar d k y)
        ![mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y v] = v 0)
    {z : M.carrier} (hz : z ∈ C.seamRegion d 1) (i : Fin 3) :
    ∑ j, x j * angularForm (𝓡 3) (F j) z (fun _ => N.frame i z) =
      direction N.isFrame N.field z i := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz
  obtain ⟨y, hy, rfl⟩ := hk
  set v : Fin 3 → ℝ := ∑ l, axisRotation (N.angle k y) i l • Pi.single l 1
  have he : (N.frame i (C.seamCollar d k y) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y v := by
    rw [(N.isAdaptedFrame k).apply_eq y hy i]
    exact ((map_sum (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y) _ _).trans
      (Finset.sum_congr rfl fun l _ => map_smul _ _ _)).symm
  refine (Finset.sum_congr rfl fun j _ => ?_).trans ((hsum k y hy v).trans ?_)
  · refine congrArg (fun t => x j * angularForm (𝓡 3) (F j) (C.seamCollar d k y) t) (funext fun l => ?_)
    fin_cases l
    exact he
  · rw [N.direction_seamCollar k hy]
    fin_cases i <;> simp [v, axisRotation_eq, Fin.sum_univ_three]

end TorusCut

end SeibergWitten.TorsionSide

end
