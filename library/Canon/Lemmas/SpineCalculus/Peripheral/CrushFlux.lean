/-
The displacement of peripheral cycles along a crushing of a 0–2 move.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.Angles
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Coordinates
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Identifies
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Peripheral cycles before and after a 0–2 move

The two new tetrahedra of a 0–2 move contribute nothing to the displacement of a peripheral cycle
along a map of the boundary to the circle that takes equal values at their equally named boundary
points: the angles of the map then differ by a constant on every triangle, and the fluxes are
opposite.  So two cycles that agree on the old truncation triangles have the same displacement.

## Main results

* `SpineCalculus.ZeroTwo.sum_pillow_eq_zero`: the new tetrahedra contribute nothing.
* `SpineCalculus.ZeroTwo.displacementOn_eq`: the comparison of displacements.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology Simplicial Opposite CategoryTheory
open Finset Equiv

universe u

namespace SpineCalculus

variable {M : Type u} [TopologicalSpace M] {T T' : GluedTetrahedra M} {S : Set M}

/-- A function on the surface has sum zero over the midpoints of the sides, with the fluxes of a
cycle. -/
theorem sum_flux_mul_eq_zero (δ : M → ℝ) (φ : T.peripheralCycles) :
    ∑ t, ∑ a, ∑ b, (φ.1 t a b : ℝ) * δ (surfaceMap T ⟨(t, a), midDot a b⟩) = 0 := by
  let L : singularChain M 0 →ₗ[ℤ] ℝ :=
    Finsupp.linearCombination ℤ fun σ => δ (SingularSimplex.toMap σ (stdSimplex.vertex 0))
  have h := congrArg L (boundary_spokes_eq_zero φ)
  rw [map_zero] at h
  rw [← h]
  simp only [map_sum, map_smul, map_sub]
  refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => ?_
  have h0 : ∑ b, (φ.1 t a b : ℝ) * δ (surfaceMap T ⟨(t, a), centreDot a⟩) = 0 := by
    rw [← sum_mul, ← Int.cast_sum, φ.2.2.1, Int.cast_zero, zero_mul]
  rw [← sub_zero (∑ b, _ * δ _), ← h0, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp [L, zsmul_eq_mul, mul_sub, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]

/-- Points of truncation triangles with the same coordinates are the same. -/
theorem surfaceMap_congr {t t' : T.Tet} {a a' : Fin 4} {x : trianglePoints a}
    {x' : trianglePoints a'} (ht : t = t') (hx : x.1 = x'.1) :
    surfaceMap T ⟨(t, a), x⟩ = surfaceMap T ⟨(t', a'), x'⟩ := by
  subst ht
  exact congrArg (fun z => T.homeo (Quot.mk _ (Sigma.mk t z))) (Subtype.ext hx)

/-- Glued points of truncation triangles are the same. -/
theorem surfaceMap_across (t : T.Tet) (b : Fin 4) {t' : T.Tet} {a a' : Fin 4} {x : trianglePoints a}
    {x' : trianglePoints a'} (h0 : x.1 b = 0) (ht : t' = (T.neighbourSide t b).1)
    (hx : x'.1 = x.1 ∘ (T.gluingPerm t b).symm) :
    surfaceMap T ⟨(t, a), x⟩ = surfaceMap T ⟨(t', a'), x'⟩ := by
  have hy : x'.1 ∈ trianglePoints (T.gluingPerm t b a) := ⟨x'.2.1, by
    rw [hx, Function.comp_apply, symm_apply_apply]
    exact x.2.2⟩
  exact (surfaceMap_gluing t b a x ⟨x'.1, hy⟩ h0 hx).trans (surfaceMap_congr ht.symm rfl)

/-- A truncation triangle with renamed vertices. -/
def renameDot (g : Perm (Fin 4)) (a : Fin 4) : C(trianglePoints a, trianglePoints (g a)) where
  toFun x := ⟨x.1 ∘ g.symm, ⟨fun d => x.2.1.1 _, (Equiv.sum_comp g.symm x.1).trans x.2.1.2⟩, by
    rw [Function.comp_apply, symm_apply_apply]
    exact x.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun d => ?_) _
    exact (continuous_apply (g.symm d)).comp continuous_subtype_val

namespace ZeroTwo

variable (m : ZeroTwoMove T T')

/-- A map that carries the old tetrahedra after a 0–2 move to those before it takes the same values
on the boundaries of the two new tetrahedra. -/
theorem map_pillow_eq {X : Type*} (c : M → X)
    (hc : ∀ t a (x : trianglePoints a) u b (y : trianglePoints b),
      surfaceMap T ⟨(t, a), x⟩ = surfaceMap T ⟨(u, b), y⟩ →
        c (surfaceMap T' ⟨((m.keep t).1, a), x⟩) = c (surfaceMap T' ⟨((m.keep u).1, b), y⟩))
    {v w : Fin 4} (y : trianglePoints v) (hw : y.1 w = 0) :
    c (surfaceMap T' ⟨(m.pillow 0, m.label 0 v), renameDot (m.label 0) v y⟩) =
      c (surfaceMap T' ⟨(m.pillow 1, m.label 1 v), renameDot (m.label 1) v y⟩) := by
  rcases ZeroTwoMove.apex_cases w with ho | ⟨i, rfl⟩
  · obtain ⟨h1, h2⟩ := m.glue_pillow_inner 0 w ho
    refine congrArg c (surfaceMap_across (m.pillow 0) (m.label 0 w) ?_ (by rw [h1]; rfl) ?_)
    · simpa [renameDot] using hw
    · rw [h2]
      exact funext fun d => congrArg y.1 ((m.label 0).symm_apply_apply _).symm
  · have key (p : Fin 2) : surfaceMap T' ⟨(m.pillow p, m.label p v), renameDot (m.label p) v y⟩ =
        surfaceMap T' ⟨((m.keep (m.cutSide p i).1).1, m.cutMap p i v),
          renameDot (m.cutMap p i) v y⟩ := by
      obtain ⟨h1, h2⟩ := m.glue_pillow_outer p i
      refine surfaceMap_across (m.pillow p) (m.label p (cavityApex i)) ?_ (by rw [h1]) ?_
      · simpa [renameDot] using hw
      · rw [h2]
        exact funext fun d => congrArg y.1 ((m.label p).symm_apply_apply _).symm
    rw [key, key]
    refine hc _ _ _ _ _ _ (surfaceMap_across (m.cutSide 0 i).1 (m.cutSide 0 i).2 ?_
      (by rw [m.neighbourSide_cutSide]; rfl) ?_)
    · rw [← m.cutMap_apex]
      simpa [renameDot] using hw
    · show y.1 ∘ (m.cutMap (0 + 1) i).symm = _
      rw [← m.gluingPerm_cutSide 0 i]
      rfl

/-- There is a fourth vertex. -/
theorem exists_other : ∀ v w w' : Fin 4, ∃ u, u ≠ v ∧ u ≠ w ∧ u ≠ w' := by decide

/-- Angles of a map on the two new tetrahedra: the difference is the same at all sides of a
truncation triangle. -/
theorem exists_sub_eq (c : M → Circle)
    (hc : ∀ t a (x : trianglePoints a) u b (y : trianglePoints b),
      surfaceMap T ⟨(t, a), x⟩ = surfaceMap T ⟨(u, b), y⟩ →
        c (surfaceMap T' ⟨((m.keep t).1, a), x⟩) = c (surfaceMap T' ⟨((m.keep u).1, b), y⟩))
    (ψ : ∀ (_ : T'.Tet) (a : Fin 4), C(trianglePoints a, ℝ))
    (hψ : ∀ t a x, Circle.exp (ψ t a x) = c (surfaceMap T' ⟨(t, a), x⟩)) (v : Fin 4) :
    ∃ d : ℝ, ∀ w ≠ v,
      ψ (m.pillow 0) (m.label 0 v) (midDot (m.label 0 v) (m.label 0 w)) -
        ψ (m.pillow 1) (m.label 1 v) (midDot (m.label 1 v) (m.label 1 w)) = d := by
  have hmid (p : Fin 2) (w : Fin 4) : midDot (m.label p v) (m.label p w) =
      renameDot (m.label p) v (midDot v w) := Subtype.ext (midDot_map _ _ _)
  let D (y : trianglePoints v) : ℝ :=
    ψ (m.pillow 0) (m.label 0 v) (renameDot (m.label 0) v y) -
      ψ (m.pillow 1) (m.label 1 v) (renameDot (m.label 1) v y)
  have hside {w : Fin 4} {x y : trianglePoints v} (hx : x.1 w = 0) (hy : y.1 w = 0) :
      D x = D y := by
    let A : Set (Fin 4 → ℝ) := {z | z ∈ trianglePoints v ∧ z w = 0}
    have hA : Convex ℝ A := (convex_trianglePoints v).inter fun a (ha : a w = 0) b (hb : b w = 0)
      s t _ _ _ => show (s • a + t • b) w = 0 by simp [ha, hb]
    have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1 hA.isPreconnected
    let ι : C(A, trianglePoints v) := ⟨fun z => ⟨z.1, z.2.1⟩, continuous_subtype_val.subtype_mk _⟩
    have h := sub_eq_sub_of_lifts
      (((ψ (m.pillow 0) (m.label 0 v)).comp (renameDot (m.label 0) v)).comp ι)
      (((ψ (m.pillow 1) (m.label 1 v)).comp (renameDot (m.label 1) v)).comp ι)
      (fun z => (hψ _ _ _).trans ((map_pillow_eq m c hc (ι z) z.2.2).trans (hψ _ _ _).symm))
      ⟨x.1, x.2, hx⟩ ⟨y.1, y.2, hy⟩
    simp only [ContinuousMap.comp_apply] at h
    change ψ (m.pillow 0) (m.label 0 v) (renameDot (m.label 0) v y) -
        ψ (m.pillow 0) (m.label 0 v) (renameDot (m.label 0) v x) =
      ψ (m.pillow 1) (m.label 1 v) (renameDot (m.label 1) v y) -
        ψ (m.pillow 1) (m.label 1 v) (renameDot (m.label 1) v x) at h
    simp only [D]
    linarith
  have htwo {w w' : Fin 4} (hw : w ≠ v) (hw' : w' ≠ v) : D (midDot v w) = D (midDot v w') := by
    obtain ⟨u, huv, huw, huw'⟩ := exists_other v w w'
    exact (hside (midDot_apply_apex hw) (cornerDot_apply_other huv hw huw.symm)).trans
      (hside (cornerDot_apply_other huv hw' huw'.symm) (midDot_apply_apex hw'))
  obtain ⟨w₀, h₀, -⟩ := exists_other v v v
  exact ⟨D (midDot v w₀), fun w hw => by rw [hmid, hmid]; exact htwo hw h₀⟩

/-- The fluxes through equally named sides of the two new tetrahedra are opposite. -/
theorem flux_pillow {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    {φ' : T'.Tet → Fin 4 → Fin 4 → ℤ} (hφ' : φ' ∈ T'.peripheralCycles)
    (h : ∀ t a b, φ' (m.keep t).1 a b = φ t a b) (v w : Fin 4) :
    φ' (m.pillow 1) (m.label 1 v) (m.label 1 w) =
      -φ' (m.pillow 0) (m.label 0 v) (m.label 0 w) := by
  rcases eq_or_ne v w with rfl | hvw
  · rw [hφ'.1, hφ'.1, neg_zero]
  rcases ZeroTwoMove.apex_cases w with ho | ⟨i, rfl⟩
  · obtain ⟨h1, h2⟩ := m.glue_pillow_inner 0 w ho
    have := flux_neighbourSide hφ' (m.pillow 0) ((m.label 0).injective.ne hvw)
    rw [h1, h2] at this
    simpa using this
  · have key (p : Fin 2) : φ' (m.pillow p) (m.label p v) (m.label p (cavityApex i)) =
        -φ (m.cutSide p i).1 (m.cutMap p i v) (m.cutSide p i).2 := by
      obtain ⟨h1, h2⟩ := m.glue_pillow_outer p i
      have := flux_neighbourSide hφ' (m.pillow p) ((m.label p).injective.ne hvw)
      rw [h1, h2, h] at this
      rw [← neg_eq_iff_eq_neg.2 this.symm.symm]
      simp
    rw [key, key, m.flux_cutSide hφ, m.flux_cutSide hφ]
    simp

/-- **The new tetrahedra contribute nothing** to the displacement of a cycle. -/
theorem sum_pillow_eq_zero {c : M → Circle}
    (hc : ∀ t a (x : trianglePoints a) u b (y : trianglePoints b),
      surfaceMap T ⟨(t, a), x⟩ = surfaceMap T ⟨(u, b), y⟩ →
        c (surfaceMap T' ⟨((m.keep t).1, a), x⟩) = c (surfaceMap T' ⟨((m.keep u).1, b), y⟩))
    {ψ : ∀ (_ : T'.Tet) (a : Fin 4), C(trianglePoints a, ℝ)}
    (hψ : ∀ t a x, Circle.exp (ψ t a x) = c (surfaceMap T' ⟨(t, a), x⟩))
    {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    {φ' : T'.Tet → Fin 4 → Fin 4 → ℤ} (hφ' : φ' ∈ T'.peripheralCycles)
    (h : ∀ t a b, φ' (m.keep t).1 a b = φ t a b) :
    ∑ p, ∑ a, ∑ b, (φ' (m.pillow p) a b : ℝ) * ψ (m.pillow p) a (midDot a b) = 0 := by
  have hre (p : Fin 2) : ∑ a, ∑ b, (φ' (m.pillow p) a b : ℝ) * ψ (m.pillow p) a (midDot a b) =
      ∑ v, ∑ w, (φ' (m.pillow p) (m.label p v) (m.label p w) : ℝ) *
        ψ (m.pillow p) (m.label p v) (midDot (m.label p v) (m.label p w)) := by
    rw [← Equiv.sum_comp (m.label p)]
    exact sum_congr rfl fun v _ => (Equiv.sum_comp (m.label p) _).symm
  rw [Fin.sum_univ_two, hre, hre, ← sum_add_distrib]
  refine sum_eq_zero fun v _ => ?_
  obtain ⟨d, hd⟩ := exists_sub_eq m c hc ψ hψ v
  have hsum : ∑ w, (φ' (m.pillow 0) (m.label 0 v) (m.label 0 w) : ℝ) * d = 0 := by
    rw [← sum_mul, Equiv.sum_comp (m.label 0) fun b => (φ' (m.pillow 0) (m.label 0 v) b : ℝ),
      ← Int.cast_sum, hφ'.2.1, Int.cast_zero, zero_mul]
  rw [← sum_add_distrib, ← hsum]
  refine sum_congr rfl fun w _ => ?_
  rw [flux_pillow m hφ hφ' h]
  rcases eq_or_ne w v with rfl | hw
  · rw [hφ'.1]
    simp
  · rw [← hd w hw]
    push_cast
    ring

/-- **Cycles that agree on the old triangles have the same displacements**, for a map to the circle
that a function of the surface changes to the map before the move. -/
theorem displacementOn_eq (hI : ∀ t a, T.ideal t a) (hI' : ∀ t a, T'.ideal t a)
    (hS : T.truncationSurface = S) (hS' : T'.truncationSurface = S) {ℓ : C(S, Circle)}
    {δ : C(S, ℝ)} (hδ : ∀ (t : T.Tet) (a : Fin 4) (x : trianglePoints a) (h h'),
      ℓ ⟨surfaceMap T' ⟨((m.keep t).1, a), x⟩, h'⟩ *
        Circle.exp (δ ⟨surfaceMap T' ⟨((m.keep t).1, a), x⟩, h'⟩) =
          ℓ ⟨surfaceMap T ⟨(t, a), x⟩, h⟩)
    {φ : T.peripheralCycles} {φ' : T'.peripheralCycles}
    (h : ∀ t a b, φ'.1 (m.keep t).1 a b = φ.1 t a b) :
    displacementOn ℓ (chainClass S (T'.peripheralChain (ContinuousMap.id M) φ'.1)) =
      displacementOn ℓ (chainClass S (T.peripheralChain (ContinuousMap.id M) φ.1)) := by
  classical
  have hm (p) : surfaceMap T p ∈ S := hS ▸ surfaceMap_mem p (hI _ _)
  have hm' (p) : surfaceMap T' p ∈ S := hS' ▸ surfaceMap_mem p (hI' _ _)
  let ι (t : T'.Tet) (a : Fin 4) : C(trianglePoints a, S) :=
    ⟨fun x => ⟨surfaceMap T' ⟨(t, a), x⟩, hm' _⟩, (triangleMap T' t a).continuous.subtype_mk _⟩
  choose θ hθ using fun (t : T'.Tet) (a : Fin 4) => exists_lift_trianglePoints a (ℓ.comp (ι t a))
  let ψ (t : T'.Tet) (a : Fin 4) : C(trianglePoints a, ℝ) := θ t a + δ.comp (ι t a)
  let c (y : M) : Circle := if hy : y ∈ S then ℓ ⟨y, hy⟩ * Circle.exp (δ ⟨y, hy⟩) else 1
  have hψ (t a x) : Circle.exp (ψ t a x) = c (surfaceMap T' ⟨(t, a), x⟩) := by
    simp only [c, dif_pos (hm' _)]
    exact (Circle.exp_add _ _).trans (congrArg (· * _) (hθ t a x))
  have hc (t a x) : c (surfaceMap T' ⟨((m.keep t).1, a), x⟩) =
      ℓ ⟨surfaceMap T ⟨(t, a), x⟩, hm _⟩ := by
    simp only [c, dif_pos (hm' _)]
    exact hδ t a x _ _
  rw [displacementOn_peripheralChain hI' hm' hS' ℓ θ hθ,
    displacementOn_peripheralChain hI hm hS ℓ (fun t a => ψ (m.keep t).1 a)
      fun t a x => (hψ _ _ _).trans (hc t a x)]
  have h0 := sum_flux_mul_eq_zero (fun y => if hy : y ∈ S then δ ⟨y, hy⟩ else 0) φ'
  have h1 := sum_pillow_eq_zero m (c := c) (fun t a x u b y e => by
    rw [hc, hc]
    exact congrArg ℓ (Subtype.ext e)) hψ φ.2 φ'.2 h
  simp only [dif_pos (hm' _)] at h0
  simp only [← mul_div_assoc, ← sum_div]
  congr 1
  have h2 : ∑ t, ∑ a, ∑ b, (φ'.1 t a b : ℝ) * θ t a (midDot a b) =
      ∑ t, ∑ a, ∑ b, (φ'.1 t a b : ℝ) * ψ t a (midDot a b) := by
    rw [← add_zero (∑ t, _), ← h0, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b _ => (mul_add _ _ _).symm
  rw [h2, ← m.newTetEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [ZeroTwoMove.newTetEquiv_inl, ZeroTwoMove.newTetEquiv_inr, h1, add_zero, h]

end ZeroTwo

end SpineCalculus
