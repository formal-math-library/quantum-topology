/-
The winding of pushed projections is that of their lifts.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.CircleMap
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CrossingMap
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushedRun

/-!
# The winding of pushes

The map of the exterior of the knot to the circle winds on one solid torus a fixed number of times
the winding there. The flow takes a pushed point to the level off the knot, so on the level the map
has a real lift at the pushed projections of the lifts, and the translations of the cover add
multiples of that number of turns to it. Hence homotopic pushes have lifts translated equally.

## Main results

* `Manifold3.SeifertIsotopy.IsStripSide.exists_pushLift`: the real lift.
* `Manifold3.SeifertIsotopy.IsStripSide.eq_of_homotopic_push`: homotopic pushes turn equally.
* `Manifold3.SeifertIsotopy.exists_lift_trans`: lifts of consecutive pushes fit.
* `Manifold3.SeifertIsotopy.IsPushed.exists_runLift`: the lift of a run.
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin Bruschlinsky

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {h : M → ℝ} {γ : ℝ → M} {α : ℕ} {Θ : ℝ → M → M} {a : ℝ × ℝ → M} {U U' : Set M}
  {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {q q' t₀ t₀' : ℤ}
  {c d t : ℝ} {η : I}

/-- **The real lift at the pushes.** A map of the level off the knot to the circle has a real lift
at the pushed projections into one side, to which a translation adds `q` turns. -/
theorem IsStripSide.exists_pushLift (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀') (B : IsBandMap γ α a)
    (hS : IsStripSide a U Φ ψ δ q t₀) (hUU : Disjoint U U') (hcompl : U ∪ U' = (a '' strip)ᶜ)
    (hh : Continuous h) (hΘ : IsKnotFlow h γ Θ c d) (ht : t ∈ Icc c d) (hη : 0 < η) :
    ∃ (f : C(LevelOff h γ t, Circle)) (L : C(↥(pushDomain h Φ' c d η), ℝ)),
      (∀ (x : ↥(pushDomain h Φ' c d η)) (y : LevelOff h γ t),
        ((y : {y : M // h y = t}) : M) = pushProj h Θ t Φ' η x → Circle.exp (L x) = f y) ∧
      ∀ (z : ℤ) (x : ↥(pushDomain h Φ' c d η)),
        L ⟨shift z x, shift_mem_pushDomain_iff.2 x.2⟩ = L x + q * z * (2 * π) := by
  obtain ⟨g, R, hg, hR, hgR⟩ :=
    hS'.exists_circleMap B hS hUU.symm (by rw [union_comm, hcompl])
  have hoff : ∀ x ∈ openSolidTorus, Φ' x ∉ range γ := fun x hx ⟨s, hs⟩ => by
    refine hcompl.subset (Or.inr (hS'.image_eq.subset (mem_image_of_mem Φ' hx)))
      ⟨(-1, s / α), by simp [strip], ?_⟩
    rw [B.left_edge, mul_div_cancel₀ _ (by exact_mod_cast (by have := B.two_le; omega : α ≠ 0)), hs]
  -- the flow of a pushed point to the level keeps off the knot
  let S := ↥(pushDomain h Φ' c d η)
  let P : C(S, M) := (pushPoint Φ' η).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hP : ∀ x, P x ∉ range γ := fun x => pushPoint_notMem hoff hη x
  have hPh : ∀ x : S, h (P x) ∈ Icc c d := fun x => x.2 η le_rfl
  have hmid : ∀ (r : I) (x : S), h (P x) + r * (t - h (P x)) ∈ Icc c d := fun r x => by
    have h1 := (convex_Icc c d) (hPh x) ht (by linarith [r.2.2] : (0 : ℝ) ≤ 1 - r) r.2.1 (by ring)
    convert h1 using 1
    simp only [smul_eq_mul]
    ring
  have hflow : ∀ (r : I) (x : S), Θ (r * (t - h (P x))) (P x) ∈ (range γ)ᶜ := fun r x hm => by
    refine hP x ((hΘ.levelProj_mem_range_iff (hmid r x) (hPh x)).1 ?_)
    rwa [levelProj, add_sub_cancel_left]
  let G : C(I × S, Circle) := ⟨fun p => g (Θ (p.1 * (t - h (P p.2))) (P p.2)),
    hg.comp_continuous (hΘ.smooth.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.sub (hh.comp (P.continuous.comp continuous_snd)))).prodMk
          (P.continuous.comp continuous_snd))) fun p => hflow p.1 p.2⟩
  -- its lift from the solid torus
  let L₀ : C(S, ℝ) := ⟨fun x => q * (x : Cover).1 + R (coverMap (shrinkCover η x)),
    ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).add
      (hR.comp_continuous (coverMap.continuous.comp
        ((shrinkCover η).continuous.comp continuous_subtype_val)) fun x =>
          hoff _ (coverMap_shrinkCover_mem hη _)))⟩
  have hL₀ : ∀ x, G (0, x) = Circle.exp (L₀ x) := fun x => by
    show g (Θ (((0 : I) : ℝ) * (t - h (P x))) (P x)) = _
    rw [Icc.coe_zero, zero_mul, hΘ.map_zero]
    show g (Φ' (coverMap (shrinkCover η x))) = _
    rw [hgR _ (coverMap_shrinkCover_mem hη _), sideCircle_coverMap]
    rfl
  set cov := Circle.isCoveringMap_exp
  set H := cov.liftHomotopy G L₀ hL₀
  let L : C(S, ℝ) := H.comp ((ContinuousMap.const S (1 : I)).prodMk (ContinuousMap.id S))
  let f : C(LevelOff h γ t, Circle) := ⟨fun y => g ((y : {y : M // h y = t}) : M),
    hg.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2⟩
  refine ⟨f, L, fun x y hy => ?_, fun z x => ?_⟩
  · have hl := congr_fun (cov.liftHomotopy_lifts G L₀ hL₀) (1, x)
    refine hl.trans ?_
    show g (Θ (((1 : I) : ℝ) * (t - h (P x))) (P x)) = g ((y : {y : M // h y = t}) : M)
    rw [hy, Icc.coe_one, one_mul]
    rfl
  · -- the lifts over one path with starts that differ by whole turns
    set x' : S := ⟨shift z x, shift_mem_pushDomain_iff.2 x.2⟩
    have hPx : P x' = P x := pushPoint_shift Φ' η z x
    have hG : ∀ r, G (r, x') = G (r, x) := fun r => by
      show g _ = g _
      rw [hPx]
    have h0 : G (0, x') = Circle.exp (L₀ x') := hL₀ x'
    let A : C(I, ℝ) := H.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I x'))
    let A' : C(I, ℝ) :=
      ⟨fun r => H (r, x) + q * z * (2 * π), by fun_prop⟩
    let Γ : C(I, Circle) := G.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I x'))
    have hA : A = cov.liftPath Γ (L₀ x') h0 := (cov.eq_liftPath_iff' _).2
      ⟨funext fun r => congr_fun (cov.liftHomotopy_lifts G L₀ hL₀) (r, x'),
        cov.liftHomotopy_zero G L₀ hL₀ x'⟩
    have hA' : A' = cov.liftPath Γ (L₀ x') h0 := by
      refine (cov.eq_liftPath_iff' _).2 ⟨funext fun r => ?_, ?_⟩
      · show Circle.exp (H (r, x) + q * z * (2 * π)) = G (r, x')
        have hl : Circle.exp (H (r, x)) = G (r, x) :=
          congr_fun (cov.liftHomotopy_lifts G L₀ hL₀) (r, x)
        rw [hG, ← hl]
        exact Circle.exp_eq_exp.2 ⟨q * z, by push_cast; ring⟩
      · show H (0, x) + q * z * (2 * π) = L₀ x'
        rw [show H (0, x) = L₀ x from cov.liftHomotopy_zero G L₀ hL₀ x]
        show q * (x : Cover).1 + R (coverMap (shrinkCover η x)) + q * z * (2 * π) =
          q * (shift z (x : Cover)).1 + R (coverMap (shrinkCover η (shift z x)))
        rw [shrinkCover_shift, coverMap_shift, shift_apply]
        ring
    exact DFunLike.congr_fun (hA.trans hA'.symm) 1

variable {f : C(LevelOff h γ t, Circle)} {L : C(↥(pushDomain h Φ' c d η), ℝ)}

section

variable (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀') (B : IsBandMap γ α a)
  (hS : IsStripSide a U Φ ψ δ q t₀) (hUU : Disjoint U U') (hcompl : U ∪ U' = (a '' strip)ᶜ)
  (hh : Continuous h) (hΘ : IsKnotFlow h γ Θ c d) (ht : t ∈ Icc c d) (hη : 0 < η)
include hS' B hS hUU hcompl hh hΘ ht hη

/-- **Homotopic pushes turn equally.** Lifts that start over one point and end over one, and have
homotopic pushed projections, are translated by the same number of turns. -/
theorem IsStripSide.eq_of_homotopic_push (hq : q ≠ 0) {x x' : Cover} {u₁ u₂ z₁ z₂ : ℤ}
    (Z₁ Z₂ : C(I, Cover)) (hZ₁ : ∀ s, Z₁ s ∈ pushDomain h Φ' c d η)
    (hZ₂ : ∀ s, Z₂ s ∈ pushDomain h Φ' c d η) (h₁₀ : Z₁ 0 = shift u₁ x) (h₁₁ : Z₁ 1 = shift z₁ x')
    (h₂₀ : Z₂ 0 = shift u₂ x) (h₂₁ : Z₂ 1 = shift z₂ x') {y y' : LevelOff h γ t}
    (Y₁ Y₂ : Path y y') (hY₁ : ∀ s, ((Y₁ s : {y : M // h y = t}) : M) = pushProj h Θ t Φ' η (Z₁ s))
    (hY₂ : ∀ s, ((Y₂ s : {y : M // h y = t}) : M) = pushProj h Θ t Φ' η (Z₂ s))
    (hhom : Y₁.Homotopic Y₂) : z₁ - u₁ = z₂ - u₂ := by
  obtain ⟨f, L, hL, hLs⟩ := hS'.exists_pushLift B hS hUU hcompl hh hΘ ht hη
  have hxD : x ∈ pushDomain h Φ' c d η := shift_mem_pushDomain_iff.1 (h₁₀ ▸ hZ₁ 0)
  have hx'D : x' ∈ pushDomain h Φ' c d η := shift_mem_pushDomain_iff.1 (h₁₁ ▸ hZ₁ 1)
  have hval : ∀ {Z : C(I, Cover)} (hZ : ∀ s, Z s ∈ pushDomain h Φ' c d η) (s : I) (u : ℤ)
      (w : ↥(pushDomain h Φ' c d η)), Z s = shift u w →
      L ⟨Z s, hZ s⟩ = L w + q * u * (2 * π) := fun hZ s u w e => by
    rw [← hLs u w]
    exact congrArg L (Subtype.ext e)
  -- the two lifts from one start
  let p₁ : C(I, ℝ) := ⟨fun s => L ⟨Z₁ s, hZ₁ s⟩, L.continuous.comp (Z₁.continuous.subtype_mk _)⟩
  let p₂ : C(I, ℝ) := ⟨fun s => L ⟨Z₂ s, hZ₂ s⟩ + ((u₁ - u₂ : ℤ) : ℝ) * q * (2 * π),
    (L.continuous.comp (Z₂.continuous.subtype_mk _)).add continuous_const⟩
  have hl₁ : ∀ s, Circle.exp (p₁ s) = f (Y₁ s) := fun s => hL _ _ (hY₁ s)
  have hl₂ : ∀ s, Circle.exp (p₂ s) = f (Y₂ s) := fun s => by
    rw [← hL ⟨Z₂ s, hZ₂ s⟩ _ (hY₂ s)]
    exact Circle.exp_eq_exp.2
      ⟨(u₁ - u₂) * q, by simp only [p₂, ContinuousMap.coe_mk]; push_cast; ring⟩
  have h0 : p₂ 0 = p₁ 0 := by
    show L ⟨Z₂ 0, hZ₂ 0⟩ + _ = L ⟨Z₁ 0, hZ₁ 0⟩
    rw [hval hZ₂ 0 u₂ ⟨x, hxD⟩ h₂₀, hval hZ₁ 0 u₁ ⟨x, hxD⟩ h₁₀, Int.cast_sub]
    ring
  have e₁ : f.comp Y₁.toContinuousMap 0 = Circle.exp (p₁ 0) := (hl₁ 0).symm
  have e₂ : f.comp Y₂.toContinuousMap 0 = Circle.exp (p₁ 0) :=
    (show f (Y₂ 0) = f (Y₁ 0) by rw [Y₁.source, Y₂.source]).trans (hl₁ 0).symm
  have hend := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    (γ₀ := f.comp Y₁.toContinuousMap) (γ₁ := f.comp Y₂.toContinuousMap)
    (Nonempty.map (fun F => ContinuousMap.HomotopyRel.compContinuousMap F f) hhom)
    (p₁ 0) e₁ e₂
  rw [← (Circle.isCoveringMap_exp.eq_liftPath_iff' e₁).2 ⟨funext hl₁, rfl⟩,
    ← (Circle.isCoveringMap_exp.eq_liftPath_iff' e₂).2 ⟨funext hl₂, h0⟩] at hend
  simp only [p₁, p₂, ContinuousMap.coe_mk, hval hZ₁ 1 z₁ ⟨x', hx'D⟩ h₁₁,
    hval hZ₂ 1 z₂ ⟨x', hx'D⟩ h₂₁, Int.cast_sub] at hend
  have hmul : ((q : ℝ) * (2 * π)) * ((z₁ : ℝ) - u₁) = (q * (2 * π)) * ((z₂ : ℝ) - u₂) := by
    linear_combination hend
  have hne : (q : ℝ) * (2 * π) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.2 hq) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  exact_mod_cast mul_left_cancel₀ hne hmul

end

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] in
/-- **Lifts of consecutive pushes fit** after a translation of the second. -/
theorem exists_lift_trans (Z₁ Z₂ : C(I, Cover)) {z : ℤ}
    (hZ₁ : ∀ s, Z₁ s ∈ pushDomain h Φ' c d η) (hZ₂ : ∀ s, Z₂ s ∈ pushDomain h Φ' c d η)
    (hz : Z₁ 1 = shift z (Z₂ 0)) {y y' y'' : LevelOff h γ t} (Y₁ : Path y y') (Y₂ : Path y' y'')
    (hY₁ : ∀ s, ((Y₁ s : {y : M // h y = t}) : M) = pushProj h Θ t Φ' η (Z₁ s))
    (hY₂ : ∀ s, ((Y₂ s : {y : M // h y = t}) : M) = pushProj h Θ t Φ' η (Z₂ s)) :
    ∃ Z : C(I, Cover), (∀ s, Z s ∈ pushDomain h Φ' c d η) ∧ Z 0 = Z₁ 0 ∧
      Z 1 = shift z (Z₂ 1) ∧
      ∀ s, (((Y₁.trans Y₂) s : {y : M // h y = t}) : M) = pushProj h Θ t Φ' η (Z s) := by
  let P : Path (Z₁ 0) (shift z (Z₂ 0)) := ⟨Z₁, rfl, hz⟩
  let T : Path (shift z (Z₂ 0)) (shift z (Z₂ 1)) :=
    ⟨⟨fun s => shift z (Z₂ s), (shift z).continuous.comp Z₂.continuous⟩, rfl, rfl⟩
  refine ⟨(P.trans T).toContinuousMap, fun s => ?_, (P.trans T).source, (P.trans T).target,
    fun s => ?_⟩
  · show (P.trans T) s ∈ _
    rw [Path.trans_apply]
    split_ifs with hs
    exacts [hZ₁ _, shift_mem_pushDomain_iff.2 (hZ₂ _)]
  · show _ = pushProj h Θ t Φ' η ((P.trans T) s)
    simp only [Path.trans_apply]
    split_ifs with hs
    · exact hY₁ _
    · exact (hY₂ _).trans (congrArg (levelProj h Θ t) (pushPoint_shift Φ' η _ _)).symm

omit [T2Space M] in
/-- **The lift of a run**: it ends at the lift of the next beginning, turned once for each arc. -/
theorem IsPushed.exists_runLift {b : ℤ → C(I, Cover)} {sh t' : ℤ}
    (hp : IsPushed h γ Θ c d t Φ' b sh t' η) (l : ℤ) :
    ∀ k : ℕ, ∃ Z : C(I, Cover), (∀ s, Z s ∈ pushDomain h Φ' c d η) ∧ Z 0 = b l 0 ∧
      Z 1 = shift (k * t') (b (l + k * sh) 0) ∧
      ∀ s, ((hp.run l k s : {y : M // h y = t}) : M) = pushProj h Θ t Φ' η (Z s) := by
  intro k
  induction k with
  | zero =>
    refine ⟨ContinuousMap.const I (b l 0), fun s η' hη' => hp.height η' hη' l 0, rfl,
      by simp [shift_zero], fun s => ?_⟩
    rfl
  | succ k ih =>
    obtain ⟨Z, hZ, hZ0, hZ1, hZp⟩ := ih
    let T : C(I, Cover) := b (l + k * sh)
    obtain ⟨W, hW, hW0, hW1, hWp⟩ := exists_lift_trans Z T hZ
      (fun s η' hη' => hp.height η' hη' _ s) hZ1 (hp.run l k) (hp.arc (l + k * sh)) hZp fun _ => rfl
    refine ⟨W, hW, hW0.trans hZ0, hW1.trans ?_, hWp⟩
    show shift _ (b _ 1) = _
    rw [hp.glue, shift_shift, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, add_assoc]

end Manifold3.SeifertIsotopy

end
