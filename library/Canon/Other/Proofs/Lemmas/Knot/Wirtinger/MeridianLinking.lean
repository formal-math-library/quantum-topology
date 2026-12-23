import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.Linking.VerticalPole
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Meridian
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom

/-!
# The linking numbers of meridians

A meridian of component `j` of a link in general position links that component once, positively,
and links no other. Among the points seen from above the upward pole computes the solid angle of
every component; below the strand the downward pole takes over, and the change is the jump of the
angle that the shadow sweeps out.

## Main results

* `Canon.Link.IsLinkingHom.map_meridian`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

/-- The turns of the image of an edge loop, from lifts on the cut set and on the crossed set. -/
lemma IsEdgeLoop.turns_map {X : Type*} [TopologicalSpace X] {R N : Set X} {x₀ a b : X}
    {γ : FundamentalGroup X x₀} (h : IsEdgeLoop R N a b γ) (ha : a ∈ N ∩ R) (hb : b ∈ N ∩ R)
    (f : C(X, AddCircle (1 : ℝ))) (e : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {f x₀}) {u v : X → ℝ}
    (hu : ContinuousOn u R) (hv : ContinuousOn v N)
    (hu' : ∀ y ∈ R, ((u y : ℝ) : AddCircle (1 : ℝ)) = f y)
    (hv' : ∀ y ∈ N, ((v y : ℝ) : AddCircle (1 : ℝ)) = f y) :
    ((turns e (FundamentalGroup.map f x₀ γ)).toAdd : ℝ) = (u a - v a) - (u b - v b) := by
  obtain ⟨pa, p, pb, hpa, hp, hpb, rfl⟩ := h
  set c : ℝ := (e : ℝ) - u x₀
  set k : ℝ := u a - v a
  set l : ℝ := v b + k - u b
  have hc : ((c : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, hu' _ (hpa ⟨0, pa.source⟩), show ((e : ℝ) : AddCircle (1 : ℝ)) = f x₀
      from e.2, sub_self]
  have hk : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, hu' _ ha.2, hv' _ ha.1, sub_self]
  have hl : ((l : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, hk, add_zero, hu' _ hb.2, hv' _ hb.1, sub_self]
  let A : Path (u x₀ + c) (u a + c) :=
    { toFun := fun t => u (pa t) + c
      continuous_toFun := (hu.comp_continuous pa.continuous fun t => hpa ⟨t, rfl⟩).add
        continuous_const
      source' := by simp
      target' := by simp }
  let B : Path (u a + c) (v b + k + c) :=
    { toFun := fun t => v (p t) + k + c
      continuous_toFun := ((hv.comp_continuous p.continuous fun t => hp ⟨t, rfl⟩).add
        continuous_const).add continuous_const
      source' := by simp [k]
      target' := by simp }
  let C : Path (v b + k + c) (u x₀ + l + c) :=
    { toFun := fun t => u (pb t) + l + c
      continuous_toFun := ((hu.comp_continuous pb.continuous fun t => hpb ⟨t, rfl⟩).add
        continuous_const).add continuous_const
      source' := by simp [l]
      target' := by simp }
  let Θ := (A.trans B).trans C
  have hΘ : ∀ t, ((Θ t : ℝ) : AddCircle (1 : ℝ)) = ((pa.trans p).trans pb).map f.continuous t := by
    intro t
    simp only [Θ, Path.trans_apply, Path.map_coe, Function.comp_apply]
    split_ifs <;>
      simp [A, B, C, hc, hk, hl, hu' _ (hpa ⟨_, rfl⟩), hv' _ (hp ⟨_, rfl⟩), hu' _ (hpb ⟨_, rfl⟩)]
  have := turns_eq e (((pa.trans p).trans pb).map f.continuous) Θ.toContinuousMap hΘ
    (by simp [c])
  simp only [Path.coe_toContinuousMap, Θ.source, Θ.target] at this
  refine this.trans ?_
  simp only [l, k]
  ring

namespace Link

open GaussIntegral

variable {L : Link} {x₀ : ↥L.complement} {i j : Fin L.numComponents}

/-- The vertical unit vector. -/
private abbrev zAxis : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

private lemma norm_ez : ‖zAxis‖ = 1 := by simp

private lemma curve_ne (q : ↥L.complement) (s : ℝ) : L.curve i s ≠ q.1 :=
  fun e => q.2 (mem_iUnion.2 ⟨i, s, e⟩)

/-- The upward pole is usable for a component that does not lie over the point. -/
private lemma isPole_ez_of_not_overlies {q : ↥L.complement}
    (h : ∀ s, ¬ L.Overlies i s q.1) : IsPole (L.curve i) (fun _ => q.1) zAxis 0 :=
  isPole_ez fun s e0 e1 => not_le.1 fun hle => h s ⟨Prod.ext e0 e1, hle⟩

/-- A lift of the angle of a component among the points at which a pole is usable. -/
private lemma lift_of_isPole {a : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) {N : Set ↥L.complement}
    (h : ∀ q ∈ N, IsPole (L.curve i) (fun _ => q.1) a 0) :
    ContinuousOn (fun q : ↥L.complement => potential (L.curve i) a q.1 / (4 * Real.pi)) N ∧
      ∀ q ∈ N, ((potential (L.curve i) a q.1 / (4 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
        (L.componentAngle i).comp L.complementMap q := by
  have hc : ContDiff ℝ 1 (L.curve i) := (L.smooth i).of_le (by simp)
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · exact (((continuousAt_potential hc (L.periodic i) (curve_ne q) (h q hq)).comp
      continuousAt_subtype_val).div_const _).continuousWithinAt
  · rw [ContinuousMap.comp_apply, componentAngle_complementMap,
      solidAngle_eq hc (L.periodic i) (curve_ne q) ha (h q hq)]

private lemma angleHom_map_apply (γ : FundamentalGroup ↥L.complement x₀) :
    (L.angleHom (L.complementMap x₀) (FundamentalGroup.map L.complementMap x₀ γ)).toAdd i =
      (turns (L.angleLift (L.complementMap x₀) i)
        (FundamentalGroup.map ((L.componentAngle i).comp L.complementMap) x₀ γ)).toAdd := by
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  rfl

/-- A loop that crosses below component `j` alone does not link the other components. -/
private lemma angleHom_meridianLoop_of_ne (S : L.SimpleBox j)
    {γ : FundamentalGroup ↥L.complement x₀}
    (hγ : S.IsMeridianLoop γ) (hij : i ≠ j) :
    (L.angleHom (L.complementMap x₀) (FundamentalGroup.map L.complementMap x₀ γ)).toAdd i = 0 := by
  obtain ⟨a, b, -, -, h⟩ := hγ
  have hR := lift_of_isPole (i := i) (L := L) norm_ez (N := L.upperRegion) fun q hq =>
    isPole_ez_of_not_overlies fun s => hq i s
  have hS := lift_of_isPole (i := i) (L := L) norm_ez (N := S.carrier) fun q hq =>
    isPole_ez_of_not_overlies fun s hs => hij ((S.overlies_iff q hq i s).1 hs).2.1
  have := h.turns_map h.left_mem h.right_mem ((L.componentAngle i).comp L.complementMap)
    (L.angleLift (L.complementMap x₀) i) hR.1 hS.1 hR.2 hS.2
  rw [sub_self, sub_self, sub_self] at this
  rw [angleHom_map_apply]
  exact_mod_cast this

/-- At a parameter that is no double point the meridian links its component once. -/
private lemma angleHom_meridian_self (hx₀ : x₀ ∈ L.upperRegion) (hL : L.IsGeneric) {t : ℝ}
    {q : ↥L.complement} (hq : L.OnlyUnder j t q.1) (hd : ¬ L.IsDoublePoint (j, t)) :
    (L.angleHom (L.complementMap x₀)
      (FundamentalGroup.map L.complementMap x₀ (L.meridian hx₀ hL j t))).toAdd j = 1 := by
  set c := L.curve j
  have hc : ContDiff ℝ 1 c := (L.smooth j).of_le (by simp)
  have hper : ∀ s, c (s + 1) = c s := L.periodic j
  -- nothing else of the component is on the vertical line
  have honly : ∀ s, L.shadow j s = groundPoint q.1 → ∃ k : ℤ, s = t + k := fun s hs => by
    by_contra hn
    refine hd ⟨(j, Int.fract s), ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_, ?_⟩
    · rintro ⟨-, k, hk⟩
      exact hn ⟨⌊s⌋ - k, by push_cast; linarith [Int.fract_add_floor s]⟩
    · show L.shadow j (Int.fract s) = L.shadow j t
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int, hs, hq.1.1]
  have hlow : IsPole c (fun _ => q.1) (-zAxis) 0 := isPole_neg_ez fun s e0 e1 => by
    obtain ⟨k, rfl⟩ := honly s (Prod.ext e0 e1)
    simpa [c, L.curve_add_int] using hq.1.lt q.2
  set O : Set ↥L.complement := {y | IsPole c (fun _ => y.1) (-zAxis) 0}
  have hO : O ∈ 𝓝 q := ((continuous_subtype_val.tendsto q).eventually
    (eventually_isPole_nhds hc hper (curve_ne q) hlow)).mono fun _ h => h.2
  obtain ⟨S, hqS, hSO, hSt, hSs⟩ := exists_simpleBox hL hq hO
  rw [meridian_eq' hx₀ hL S hqS hq]
  set m := (L.angleHom (L.complementMap x₀)
    (FundamentalGroup.map L.complementMap x₀ (S.meridian hx₀))).toAdd j with hm
  -- the shadow and the way across it
  let g : ℝ → ℂ := fun s => ⟨c s 0, c s 1⟩
  set n := turnLeft (deriv (L.shadow j) t) with hn
  let d : ℝ → ℂ := fun h => ⟨q.1 0 + h * n.1, q.1 1 + h * n.2⟩
  have hadd : ∀ a b : ℝ, (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := fun a b => by
    simp [Complex.ext_iff]
  have hsh : ∀ s, HasDerivAt g ⟨(deriv (L.shadow j) s).1, (deriv (L.shadow j) s).2⟩ s := by
    intro s
    have h := ((L.contDiff_shadow_infty j).differentiable (by simp) s).hasDerivAt
    simp only [g, hadd]
    have h1 : HasDerivAt (fun u => (L.shadow j u).1) (deriv (L.shadow j) s).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
    have h2 : HasDerivAt (fun u => (L.shadow j u).2) (deriv (L.shadow j) s).2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
    exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const _)
  have hg : ContDiff ℝ 1 g := by
    have hs : ContDiff ℝ 1 (L.shadow j) := (L.contDiff_shadow_infty j).of_le (by simp)
    have : g = fun s => Complex.equivRealProdCLM.symm (L.shadow j s) := funext fun s => by
      apply Complex.ext <;> simp [g, c, shadow]
    rw [this]
    exact Complex.equivRealProdCLM.symm.contDiff.comp hs
  have hdd : HasDerivAt d ⟨n.1, n.2⟩ 0 := by
    simp only [d, hadd]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const n.1).const_add _).congr_deriv (one_mul _)
      |>.ofReal_comp).add (((((hasDerivAt_id (0 : ℝ)).mul_const n.2).const_add _).congr_deriv
        (one_mul _)).ofReal_comp.mul_const _)
  have hq0 := Prod.ext_iff.1 hq.1.1
  simp only [groundPoint] at hq0
  obtain ⟨hoff, hlim⟩ := sweptAngle_jump (g := g) (d := d) (s₀ := t) hg
    (fun s => by simp only [g, hper]) hdd
    (Complex.ext (by simpa [g, d, c, shadow] using hq0.1)
      (by simpa [g, d, c, shadow] using hq0.2))
    (fun s hs => honly s <| Prod.ext
      (by simpa [g, d, c, shadow, groundPoint] using congrArg Complex.re hs)
      (by simpa [g, d, c, shadow, groundPoint] using congrArg Complex.im hs))
    (by
      have := planeCross_turnLeft_pos (hL.immersed j t)
      rw [(hsh t).deriv]
      simpa [hn, planeCross, turnLeft, Complex.mul_im] using this)
  simp only [zero_add, zero_sub] at hoff hlim
  -- for small moves across, the jump is the linking number
  obtain ⟨u, hu, hlr⟩ := S.exists_left_right hqS hSs (O := univ) univ_mem
  have hjump : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      sweptAngle g (d h) - sweptAngle g (d (-h)) = 2 * Real.pi * m := by
    filter_upwards [hoff, Ioo_mem_nhdsGT hu] with h hh hI
    obtain ⟨hb, ⟨hbS, -⟩, hsb⟩ := hlr h (by rw [abs_of_pos hI.1]; exact hI.2.le) hI.1.ne'
    obtain ⟨ha, ⟨haS, -⟩, hsa⟩ := hlr (-h) (by rw [abs_neg, abs_of_pos hI.1]; exact hI.2.le)
      (neg_ne_zero.2 hI.1.ne')
    set a : ↥L.complement := ⟨_, ha⟩
    set b : ↥L.complement := ⟨_, hb⟩
    have hsa' : S.side a < 0 := by nlinarith [hI.1]
    have hsb' : 0 < S.side b := by nlinarith [hI.1]
    obtain ⟨γ, hγ⟩ := IsEdgeLoop.exists_of_simplyConnected L.isPathConnected_upperRegion
      S.isSimplyConnected.isPathConnected hx₀ ⟨haS, (S.mem_upperRegion_iff haS).2 hsa'.ne⟩
      ⟨hbS, (S.mem_upperRegion_iff hbS).2 hsb'.ne'⟩
    have hγS : S.IsMeridianLoop γ := ⟨a, b, hsa', hsb', hγ⟩
    have hR := lift_of_isPole (i := j) (L := L) norm_ez (N := L.upperRegion) fun y hy =>
      isPole_ez_of_not_overlies fun s => hy j s
    have hS := lift_of_isPole (i := j) (L := L) (a := -zAxis) (by rw [norm_neg, norm_ez])
      (N := S.carrier) fun y hy => hSO hy
    have hturn := hγ.turns_map hγ.left_mem hγ.right_mem ((L.componentAngle j).comp L.complementMap)
      (L.angleLift (L.complementMap x₀) j) hR.1 hS.1 hR.2 hS.2
    rw [← angleHom_map_apply, hγS.unique (S.isMeridianLoop_meridian hx₀), ← hm] at hturn
    have hd' : ∀ v, (⟨L.push j (S.param q) v q.1 0, L.push j (S.param q) v q.1 1⟩ : ℂ) = d v :=
      fun v => by
        have := Prod.ext_iff.1 (L.groundPoint_push j (S.param q) v q.1)
        simp only [groundPoint, hSt] at this
        apply Complex.ext <;> simp [d, hn, hSt, this, smul_eq_mul]
    have e1 : potential c zAxis a.1 - potential c (-zAxis) a.1 = -2 * sweptAngle g (d (-h)) := by
      rw [← hd']
      exact primitive_ez_sub (δ := fun _ => a.1) (t := 0) hc fun s e =>
        (hh s).2 (by rw [← hd']; exact Complex.ext e.1 e.2)
    have e2 : potential c zAxis b.1 - potential c (-zAxis) b.1 = -2 * sweptAngle g (d h) := by
      rw [← hd']
      exact primitive_ez_sub (δ := fun _ => b.1) (t := 0) hc fun s e =>
        (hh s).1 (by rw [← hd']; exact Complex.ext e.1 e.2)
    rw [← sub_div, ← sub_div, ← sub_div, e1, e2] at hturn
    rw [hturn]
    field_simp
    ring
  have h2 : Tendsto (fun h => sweptAngle g (d h) - sweptAngle g (d (-h))) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * m)) := tendsto_const_nhds.congr' (hjump.mono fun _ h => h.symm)
  have := tendsto_nhds_unique hlim h2
  have hm1 : (m : ℝ) = 1 := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by linarith)
  exact_mod_cast hm1

/-- A meridian of component `j` links that component once and no other. -/
theorem angleHom_meridian (hx₀ : x₀ ∈ L.upperRegion) (hL : L.IsGeneric) (j : Fin L.numComponents)
    {t : ℝ} (ht : ∃ q : ↥L.complement, L.OnlyUnder j t q.1) :
    (L.angleHom (L.complementMap x₀)
      (FundamentalGroup.map L.complementMap x₀ (L.meridian hx₀ hL j t))).toAdd = Pi.single j 1 := by
  obtain ⟨q, hq⟩ := ht
  obtain ⟨D, hD⟩ := hL.exists_isProjectionOf
  obtain ⟨V⟩ := hD.nonempty_visits
  obtain ⟨u, ⟨hu, hud⟩, -⟩ := ((((V.isArcFunction_meridian hx₀).eventually_eq j t
    (V.not_isUnder_of_onlyUnder hq)).filter_mono nhdsWithin_le_nhds).and
      (V.eventually_not_isDoublePoint j t) |>.and
        (self_mem_nhdsWithin : ({t}ᶜ : Set ℝ) ∈ 𝓝[≠] t)).exists
  obtain ⟨r, hr⟩ := V.exists_onlyUnder fun h => hud h.isDoublePoint
  funext i
  by_cases hij : i = j
  · subst hij
    rw [← hu, angleHom_meridian_self hx₀ hL hr hud, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hij, ← hu]
    obtain ⟨S, hS, -⟩ := exists_simpleBox hL hr (O := univ) univ_mem
    rw [meridian_eq' hx₀ hL S hS hr]
    exact angleHom_meridianLoop_of_ne S (S.isMeridianLoop_meridian hx₀) hij

/-- A linking homomorphism sends a meridian of component `j` to the `j`-th basis vector. -/
theorem IsLinkingHom.map_meridian
    {φ : knotGroup L.sphereImage (L.complementMap x₀) →*
      Multiplicative (Fin L.numComponents → ℤ)}
    (hφ : L.IsLinkingHom x₀ φ) (hx₀ : x₀ ∈ L.upperRegion) (hL : L.IsGeneric)
    (j : Fin L.numComponents) {t : ℝ} (ht : ∃ q : ↥L.complement, L.OnlyUnder j t q.1) :
    (φ (FundamentalGroup.map L.complementMap x₀ (L.meridian hx₀ hL j t))).toAdd =
      Pi.single j 1 := by
  rw [hφ.unique L (L.isLinkingHom_angleHom x₀)]
  exact angleHom_meridian hx₀ hL j ht

end Link

end Canon
