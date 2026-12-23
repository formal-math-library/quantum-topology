import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.EulerCount
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The parts off the beta circles are planar

In a system with polygon regions on a surface of genus `g`, with `m` circles in each family and a
base point in each part off beta, where `m + 1 = g + k`, the cochain complex of the parts off
beta, capped along the sides of the beta circles, has no first cohomology mod 2: the sides, alpha
edges and regions are `2 m`, `V` and `F` in number, the two differentials have kernels of
dimension at most `k`, and `F - V = 2 - 2 g`.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.isPlanar_toSquareMap`: the map is planar.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- If the regions are polygons, each part off beta has one of the `k` base points and
`m + 1 = g + k`, the map is planar off beta. -/
theorem isPlanar_toSquareMap (hpoly : H.HasPolygonRegions o) [Finite H.Region]
    (hdense : closure H.complement = univ) {g : ℕ} (hS : IsSurfaceOfType g 0 S)
    (hmk : m + 1 = g + k) (hw : ∀ i, H.base i ∈ H.complement)
    (hbase : ∀ z ∉ H.betaUnion, ∃ i, H.base i ∈ connectedComponentIn H.betaUnionᶜ z) :
    F.toSquareMap.IsPlanar := by
  classical
  have := F.finite_crossings.fintype
  have := Fintype.ofFinite H.Region
  set reg : H.Dart → H.Region := dartRegion F.isTransverse
  set e : H.crossings → H.Dart := F.startDart true
  set sA : H.Dart → H.Dart := F.edgeStep true
  set fA : H.Dart → H.Dart := H.flipDart true
  set L : H.Dart → Fin m × Bool := F.sideOf false
  have hLfA : ∀ x, L (fA x) = L x := fun x => sideOf_flipDart (F := F) false x
  have hLsB : ∀ x, L (F.edgeStep false x) = L x := fun x => sideOf_edgeStep (F := F) false x
  have hregA : ∀ x, reg (sA x) = reg x := fun x => dartRegion_edgeStep true x
  have hfAA : ∀ x, fA (fA x) = x := fun x => F.toSquareMap.fA_fA x
  have hsfA : ∀ x, sA (fA x) = fA (sA x) := fun x => edgeStep_flipDart true x
  have hsAA : ∀ x, sA (sA x) = x := F.involutive_edgeStep true
  have hcases : ∀ x, ∃ p, x = e p ∨ x = sA (e p) ∨ x = fA (e p) ∨ x = fA (sA (e p)) := by
    intro x
    obtain ⟨⟨p, s, f⟩, rfl⟩ := (F.dartEquiv true).surjective x
    refine ⟨p, ?_⟩
    cases s <;> cases f
    exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl),
      Or.inr (Or.inr (Or.inr rfl))]
  let bev : Fin k → H.Region := fun i => ConnectedComponents.mk ⟨H.base i, hw i⟩
  let dR : H.Region → H.Dart := fun R => (exists_dartRegion_eq (F := F) hpoly R).choose
  have hdR : ∀ R, reg (dR R) = R := fun R => (exists_dartRegion_eq (F := F) hpoly R).choose_spec
  -- the two differentials, the second transposed
  let δ : (Fin m × Bool → ZMod 2) →ₗ[ZMod 2] (H.crossings → ZMod 2) :=
    LinearMap.funLeft _ _ (fun p => L (e p)) + LinearMap.funLeft _ _ (fun p => L (sA (e p)))
  let γ : (H.Region → ZMod 2) →ₗ[ZMod 2] (H.crossings → ZMod 2) :=
    LinearMap.funLeft _ _ (fun p => reg (e p)) + LinearMap.funLeft _ _ (fun p => reg (fA (e p)))
  have hker : ∀ c, γ c = 0 → (∀ i, c (bev i) = 0) → c = 0 := by
    intro c hc hb
    have hflip : ∀ x, c (reg (fA x)) = c (reg x) := by
      intro x
      obtain ⟨p, hp⟩ := hcases x
      have h0 : c (reg (e p)) = c (reg (fA (e p))) := CharTwo.add_eq_zero.1 (congrFun hc p)
      rcases hp with rfl | rfl | rfl | rfl
      · exact h0.symm
      · rw [← hsfA, hregA, hregA, h0]
      · rw [hfAA, h0]
      · rw [hfAA, hregA, ← hsfA, hregA, h0]
    funext R
    by_contra hR
    obtain ⟨x, hx, i, hi⟩ := F.exists_based_dart false hdense (fun R _ => hpoly.isDisc R) hw hbase
      {x | c (reg x) ≠ 0} ⟨dR R, show c (reg (dR R)) ≠ 0 by rwa [hdR]⟩
      (fun b x hx => show c (reg (F.edgeStep b x)) ≠ 0 by
        simp only [reg, dartRegion_edgeStep]; exact hx)
      (fun x hx => show c (reg (fA x)) ≠ 0 by rw [hflip]; exact hx)
    exact hx (by
      rw [show reg x = bev i from eq_of_mem_regionSet hi (mem_regionSet.2 ⟨hw i, rfl⟩)]
      exact hb i)
  have hγdim : finrank (ZMod 2) (LinearMap.ker γ) ≤ k := by
    have h := LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.funLeft (ZMod 2) (ZMod 2) bev).comp (LinearMap.ker γ).subtype) ?_
    · simpa using h
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, hc⟩ h
    exact Subtype.ext (hker c hc fun i => congrFun h i)
  have hδdim : finrank (ZMod 2) (LinearMap.ker δ) ≤ k := by
    have h := LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.funLeft (ZMod 2) (ZMod 2) fun i => L (dR (bev i))).comp
        (LinearMap.ker δ).subtype) ?_
    · simpa using h
    rw [injective_iff_map_eq_zero]
    rintro ⟨col, hcol⟩ h
    have hsA : ∀ x, col (L (sA x)) = col (L x) := by
      intro x
      obtain ⟨p, hp⟩ := hcases x
      have h0 : col (L (e p)) = col (L (sA (e p))) :=
        CharTwo.add_eq_zero.1 (congrFun (LinearMap.mem_ker.1 hcol) p)
      rcases hp with rfl | rfl | rfl | rfl
      · exact h0.symm
      · rw [hsAA, h0]
      · rw [hsfA, hLfA, hLfA, h0]
      · rw [hsfA, hsAA, hLfA, hLfA, h0]
    have hface : ∀ x, col (L (dR (reg x))) = col (L x) := fun x =>
      ((F.sameFace_of_isDisc (hpoly.isDisc _) (hdR (reg x))).mem_iff
        (T := {y | col (L y) = col (L x)}) fun b y hy => by
          cases b
          · exact (congrArg col (hLsB y)).trans hy
          · exact (hsA y).trans hy).1 rfl
    have hc := hker (fun R => col (L (dR R))) (funext fun p => by
      show col (L (dR (reg (e p)))) + col (L (dR (reg (fA (e p))))) = 0
      rw [hface, hface, hLfA, CharTwo.add_self_eq_zero]) fun i => congrFun h i
    refine Subtype.ext (funext fun s => ?_)
    obtain ⟨x, hx⟩ := F.exists_sideOf_eq (times_nonempty (F := F) hpoly hdense false s.1) s.2
    show col s = 0
    rw [show s = L x from hx.symm, ← hface x]
    exact congrFun hc _
  -- the count: the image of the first differential is all that is orthogonal to the second
  have heuler := F.card_region_sub_card_crossings hS hpoly.isDisc
    (times_nonempty (F := F) hpoly hdense)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at heuler
  let Φ := dotProductEquiv (ZMod 2) H.crossings
  have hle : LinearMap.range (Φ.toLinearMap.comp δ) ≤ (LinearMap.range γ).dualAnnihilator := by
    rintro _ ⟨col, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨c, rfl⟩
    let h : H.Dart → ZMod 2 := fun x => col (L x) * c (reg x)
    have hzero : ∑ x, h x = 0 :=
      Finset.sum_involution (fun x _ => F.edgeStep false x)
        (fun x _ => by
          simp only [h, hLsB, reg, dartRegion_edgeStep]
          exact CharTwo.add_self_eq_zero _)
        (fun x _ _ => edgeStep_ne (F := F) false x) (fun x _ => Finset.mem_univ _)
        fun x _ => F.involutive_edgeStep false x
    rw [← hzero, ← Equiv.sum_comp (F.dartEquiv true) h, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    show (col (L (e p)) + col (L (sA (e p)))) * (c (reg (e p)) + c (reg (fA (e p)))) =
      h (fA (sA (e p))) + h (sA (e p)) + (h (fA (e p)) + h (e p))
    simp only [h, hLfA, hregA, ← hsfA]
    rw [hsfA, hLfA]
    ring
  have heq : LinearMap.range (Φ.toLinearMap.comp δ) = (LinearMap.range γ).dualAnnihilator := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker (Φ.toLinearMap.comp δ)
    rw [LinearEquiv.ker_comp] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker γ
    have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range γ)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin] at h1 h2 h3
    omega
  suffices key : ∀ z : Set H.Dart, (∀ x, sA x ∈ z ↔ x ∈ z) → (∀ x, fA x ∈ z ↔ x ∈ z) →
      (∀ x : H.Dart, {y : H.Dart | F.toSquareMap.SameFace x y ∧ y ∈ z}.ncard = 0 ∨
        {y : H.Dart | F.toSquareMap.SameFace x y ∧ y ∈ z}.ncard = 4) →
      ∃ col : H.Dart → Bool, (∀ x, col (F.edgeStep false x) = col x) ∧ (∀ x, col (fA x) = col x) ∧
        ∀ x, x ∈ z ↔ col (sA x) ≠ col x from fun z => key z
  intro z hzA hzfA hz
  set f : H.crossings → ZMod 2 := fun p => if e p ∈ z then 1 else 0 with hf
  have hmem : Φ f ∈ (LinearMap.range γ).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨c, rfl⟩
    let n : H.Region → ℕ := fun R => ∑ p, if e p ∈ z then
      (if reg (e p) = R then 1 else 0) + (if reg (fA (e p)) = R then 1 else 0) else 0
    have hn : ∀ R, (n R : ZMod 2) = 0 := by
      intro R
      have hset : {y : H.Dart | F.toSquareMap.SameFace (dR R) y ∧ y ∈ z} =
          ↑(Finset.univ.filter fun y : H.Dart => reg y = R ∧ y ∈ z) := by
        ext y
        simp only [mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
        refine and_congr_left fun _ => ?_
        rw [sameFace_toSquareMap_iff hpoly]
        exact ⟨fun h => h.symm.trans (hdR R), fun h => (hdR R).trans h.symm⟩
      have hcard : (Finset.univ.filter fun y : H.Dart => reg y = R ∧ y ∈ z).card = 2 * n R := by
        rw [Finset.card_filter, ← Equiv.sum_comp (F.dartEquiv true), Fintype.sum_prod_type,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        show (if reg (fA (sA (e p))) = R ∧ fA (sA (e p)) ∈ z then 1 else 0) +
          (if reg (sA (e p)) = R ∧ sA (e p) ∈ z then 1 else 0) +
          ((if reg (fA (e p)) = R ∧ fA (e p) ∈ z then 1 else 0) +
            if reg (e p) = R ∧ e p ∈ z then 1 else 0) = _
        have m1 : sA (e p) ∈ z ↔ e p ∈ z := hzA (e p)
        have m2 : fA (e p) ∈ z ↔ e p ∈ z := hzfA (e p)
        have m3 : fA (sA (e p)) ∈ z ↔ e p ∈ z := (hzfA (sA (e p))).trans m1
        simp only [hregA, m1, m2, m3, show reg (fA (sA (e p))) = reg (fA (e p)) by
          rw [← hsfA, hregA]]
        by_cases hp : e p ∈ z
        · simp [hp]
          ring
        · simp [hp]
      have := hz (dR R)
      rw [hset, Set.ncard_coe_finset, hcard] at this
      obtain h | h : n R = 0 ∨ n R = 2 := by omega
      · simp [h]
      · rw [h]; rfl
    show ∑ p, f p * (c (reg (e p)) + c (reg (fA (e p)))) = 0
    calc ∑ p, f p * (c (reg (e p)) + c (reg (fA (e p))))
        = ∑ p, ∑ R, c R * ((if e p ∈ z then
            (if reg (e p) = R then 1 else 0) + (if reg (fA (e p)) = R then 1 else 0)
            else 0 : ℕ) : ZMod 2) := Finset.sum_congr rfl fun p _ => by
          by_cases hp : e p ∈ z <;> simp [hf, hp, mul_add, Finset.sum_add_distrib]
      _ = ∑ R, c R * (n R : ZMod 2) := by
          rw [Finset.sum_comm]
          simp [n, Finset.mul_sum]
      _ = 0 := by simp [hn]
  obtain ⟨col, hcol⟩ : Φ f ∈ LinearMap.range (Φ.toLinearMap.comp δ) := heq ▸ hmem
  replace hcol : δ col = f := Φ.injective hcol
  refine ⟨fun x => decide (col (L x) = 1), fun x => ?_, fun x => ?_, fun x => ?_⟩
  · show decide (col (L (F.edgeStep false x)) = 1) = _
    rw [hLsB]
  · show decide (col (L (fA x)) = 1) = _
    rw [hLfA]
  have hstart : ∀ p, e p ∈ z ↔
      decide (col (L (sA (e p))) = 1) ≠ decide (col (L (e p)) = 1) := by
    intro p
    have hp : col (L (e p)) + col (L (sA (e p))) = if e p ∈ z then 1 else 0 := congrFun hcol p
    have key : ∀ (a b : ZMod 2) (P : Prop) [Decidable P],
        a + b = (if P then 1 else 0) → (P ↔ decide (b = 1) ≠ decide (a = 1)) := by
      intro a b P _
      by_cases hP : P <;> simp only [hP, if_true, if_false, true_iff, false_iff] <;>
        revert a b <;> decide
    exact key _ _ _ hp
  obtain ⟨p, hp⟩ := hcases x
  show x ∈ z ↔ decide (col (L (sA x)) = 1) ≠ decide (col (L x) = 1)
  have hA : sA (e p) ∈ z ↔ e p ∈ z := hzA (e p)
  have hB : fA (e p) ∈ z ↔ e p ∈ z := hzfA (e p)
  have hAB : fA (sA (e p)) ∈ z ↔ e p ∈ z := (hzfA (sA (e p))).trans hA
  rcases hp with rfl | rfl | rfl | rfl
  · exact hstart p
  · rw [hA, hsAA, hstart p, ne_comm]
  · rw [hB, hsfA, hLfA, hLfA, hstart p]
  · rw [hAB, hsfA, hsAA, hLfA, hLfA, hstart p, ne_comm]

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
