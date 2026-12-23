/-
Fluxes of the chains of the dual cells of the cusps.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.CuspChains
import Canon.Lemmas.ThreeDIndex.Homology.CuspDarts
import Canon.Lemmas.ThreeDIndex.PeripheralRank
import Canon.SpineCalculus.NeumannZagier

/-!
# Fluxes of chains

A chain of segments of the dual cells gives every side of every truncation triangle its flux.
This identifies the cycles among the chains with the cycles of the peripheral homology and the
circles around the vertices with its boundaries, and it commutes with changes of coefficients.

## Main results

* `SpineCalculus.OneLoop.sum_chainFlux`: the total flux out of a triangle is minus the boundary.
* `SpineCalculus.OneLoop.chainFlux_sum_smul_cuspCircle`: circles give boundaries.
* `SpineCalculus.OneLoop.sum_cuspCircle_eq_zero`: the circles at one cusp add up to zero.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {R : Type*} [CommRing R]

/-- The cusp of a segment of the dual cells. -/
def cornerCusp (x : FaceCorner T) : T.Cusp :=
  T.cuspAt (T.side (x.1.1, false)).1 x.1.2

/-- The flux of a chain through the sides of the truncation triangles. -/
def chainFlux : (FaceCorner T → R) →ₗ[R] T.Tet → Fin 4 → Fin 4 → R :=
  LinearMap.pi fun t => LinearMap.pi fun a => LinearMap.pi fun b =>
    Fintype.linearCombination R (crossOut T R t b a)

/-- The flux is the pairing with the crossing out through the side. -/
theorem chainFlux_apply (c : FaceCorner T → R) (t : T.Tet) (a b : Fin 4) :
    chainFlux c t a b = ∑ x, c x * crossOut T R t b a x := by
  simp [chainFlux, Fintype.linearCombination_apply]

open Classical in
/-- The flux of one segment is the crossing out at that segment. -/
theorem chainFlux_single (x : FaceCorner T) (t : T.Tet) (a b : Fin 4) :
    chainFlux (Pi.single x (1 : R)) t a b = crossOut T R t b a x := by
  simp [chainFlux_apply, Pi.single_apply]

open Classical in
/-- The crossings out are the signed sides of the faces. -/
theorem crossOut_apply (t : T.Tet) (b a : Fin 4) (x : FaceCorner T) :
    crossOut T R t b a x = ((sideDelta x.1 t a b : ℤ) : R) := by
  obtain ⟨⟨g, c⟩, hc⟩ := x
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
  have key : ∀ j k, ((T.side (f, j)).1, (T.side (f, j)).2) =
      ((T.side (g, k)).1, (T.side (g, k)).2) → f = g ∧ j = k := fun j k e =>
    Prod.ext_iff.1 (T.side.injective e)
  have hc' : T.perm g c ≠ (T.side (g, true)).2 := (T.perm_apex g) ▸ (T.perm g).injective.ne hc
  rcases eq_or_ne a (T.side (f, i)).2 with rfl | ha
  · rw [crossOut_self, Pi.zero_apply, sideDelta]
    simp only [Prod.mk.injEq]
    rw [if_neg fun e => hc (e.2.1.symm.trans e.2.2),
      if_neg fun e => hc' (e.2.1.symm.trans e.2.2)]
    simp
  cases i
  · rw [crossOut_side_false f ha, sideDelta]
    simp only [Prod.mk.injEq]
    rw [if_neg (c := (T.side (f, false)).1 = (T.side (g, true)).1 ∧ _)
      (fun e => by simpa using (key false true (Prod.ext e.1 e.2.2)).2)]
    by_cases hfg : f = g
    · subst hfg
      by_cases hac : a = c <;> simp [hac, eq_comm]
    · rw [if_neg fun e => hfg (key false false (Prod.ext e.1 e.2.2)).1]
      simp [Ne.symm hfg]
  · have ha' : (T.perm f).symm a ≠ (T.side (f, false)).2 := fun e =>
      ha (by rw [← T.perm_apex, ← e, Equiv.apply_symm_apply])
    conv_lhs => rw [← Equiv.apply_symm_apply (T.perm f) a, crossOut_side_true f ha']
    rw [sideDelta]
    simp only [Prod.mk.injEq]
    rw [if_neg (fun e => by simpa using (key true false (Prod.ext e.1 e.2.2)).2)]
    by_cases hfg : f = g
    · subst hfg
      by_cases hac : a = T.perm f c <;> simp [hac, eq_comm,
        Equiv.eq_symm_apply]
    · rw [if_neg fun e => hfg (key true true (Prod.ext e.1 e.2.2)).1]
      simp [Ne.symm hfg]

/-- Crossings out commute with changes of coefficients. -/
theorem intCast_crossOut (t : T.Tet) (b a : Fin 4) (x : FaceCorner T) :
    ((crossOut T ℤ t b a x : ℤ) : R) = crossOut T R t b a x := by
  simp [crossOut_apply]

/-- The circles commute with changes of coefficients. -/
theorem intCast_cuspCircle (v : T.CuspVertex) :
    (fun x => ((cuspCircle T ℤ v x : ℤ) : R)) = cuspCircle T R v := by
  funext x
  simp [cuspCircle, Finset.sum_apply, intCast_crossOut]

/-- Fluxes commute with changes of coefficients. -/
theorem intCast_chainFlux (c : FaceCorner T → ℤ) (t : T.Tet) (a b : Fin 4) :
    ((chainFlux c t a b : ℤ) : R) = chainFlux (fun x => (c x : R)) t a b := by
  simp [chainFlux_apply, intCast_crossOut]

/-- A vertex carries no flux to itself. -/
theorem chainFlux_self (c : FaceCorner T → R) (t : T.Tet) (a : Fin 4) :
    chainFlux c t a a = 0 := by
  simp [chainFlux_apply, crossOut_self]

/-- The fluxes on glued sides are opposite. -/
theorem chainFlux_neighbourSide (c : FaceCorner T → R) (t : T.Tet) (a b : Fin 4) :
    chainFlux c (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 =
      -chainFlux c t a b := by
  simp [chainFlux_apply, crossOut_neighbourSide]

/-- The flux through the first side of a face is the coefficient of its segment. -/
theorem chainFlux_side_false (c : FaceCorner T → R) (x : FaceCorner T) :
    chainFlux c (T.side (x.1.1, false)).1 x.1.2 (T.side (x.1.1, false)).2 = c x := by
  classical
  rw [chainFlux_apply, crossOut_side_false x.1.1 x.2]
  simp [Pi.single_apply]

/-- A chain is determined by its flux. -/
theorem chainFlux_injective : Function.Injective (chainFlux (T := T) (R := R)) := fun c c' h => by
  funext x
  rw [← chainFlux_side_false c x, h, chainFlux_side_false]

open Classical in
/-- **The total flux out of a triangle is minus the boundary** there. -/
theorem sum_chainFlux (c : FaceCorner T → R) (t : T.Tet) (a : Fin 4) :
    ∑ b, chainFlux c t a b = -cornerBoundary T R c (t, a) := by
  simp only [chainFlux_apply, cornerBoundary, Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, ← mul_neg]
  congr 1
  simp only [crossOut_apply, sideDelta, Int.cast_sub, sum_sub_distrib, Pi.single_apply,
    Prod.mk.injEq, neg_sub]
  congr 1 <;> simp [ite_and]

/-- Boundaries commute with changes of coefficients. -/
theorem intCast_cornerBoundary (c : FaceCorner T → ℤ) :
    cornerBoundary T R (fun x => (c x : R)) = fun y => ((cornerBoundary T ℤ c y : ℤ) : R) := by
  funext ⟨t, a⟩
  rw [← neg_inj, ← sum_chainFlux, ← Int.cast_neg, ← sum_chainFlux, Int.cast_sum]
  simp [intCast_chainFlux]

/-- The flux of an integral chain without boundary is a cycle. -/
theorem chainFlux_mem_peripheralCycles (hI : ∀ t a, T.ideal t a) {c : FaceCorner T → ℤ}
    (hc : cornerBoundary T ℤ c = 0) : chainFlux c ∈ T.peripheralCycles := by
  refine ⟨chainFlux_self c, fun t a => by rw [sum_chainFlux, hc]; simp, fun f a _ => ?_,
    fun t a b hn => absurd (hI t a) hn⟩
  have := chainFlux_neighbourSide c (T.side (f, false)).1 a (T.side (f, false)).2
  rwa [T.neighbourSide_side_false, T.gluingPerm_side_false] at this

/-- The segments' coefficients of a flux. -/
def chainOfFlux (φ : T.Tet → Fin 4 → Fin 4 → R) (x : FaceCorner T) : R :=
  φ (T.side (x.1.1, false)).1 x.1.2 (T.side (x.1.1, false)).2

/-- The chain of a cycle has the cycle as its flux. -/
theorem chainFlux_chainOfFlux {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles) :
    chainFlux (chainOfFlux φ) = φ := by
  funext t a b
  rcases eq_or_ne a b with rfl | hab
  · rw [chainFlux_self, hφ.1]
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
  cases i
  · exact chainFlux_side_false _ ⟨(f, a), hab⟩
  · obtain ⟨a, rfl⟩ := (T.perm f).surjective a
    have ha : a ≠ (T.side (f, false)).2 := fun e => hab (by rw [e, T.perm_apex])
    have := chainFlux_neighbourSide (chainOfFlux φ) (T.side (f, false)).1 a (T.side (f, false)).2
    rw [T.neighbourSide_side_false, T.gluingPerm_side_false] at this
    rw [this, hφ.2.2.1 f a ha, chainFlux_side_false _ ⟨(f, a), ha⟩]
    rfl

/-- The chain of a cycle has no boundary. -/
theorem cornerBoundary_chainOfFlux {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.peripheralCycles) : cornerBoundary T ℤ (chainOfFlux φ) = 0 := by
  funext ⟨t, a⟩
  rw [← neg_inj, ← sum_chainFlux, chainFlux_chainOfFlux hφ, hφ.2.1]
  simp

/-- A chain on one cusp has its flux there. -/
theorem chainFlux_eq_zero_of_cusp {c : FaceCorner T → R} {k : T.Cusp}
    (hc : ∀ x, cornerCusp x ≠ k → c x = 0) {t : T.Tet} {a : Fin 4} (hta : T.cuspAt t a ≠ k)
    (b : Fin 4) : chainFlux c t a b = 0 := by
  classical
  rw [chainFlux_apply]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : cornerCusp x = k
  · rw [crossOut_apply, sideDelta]
    simp only [Prod.mk.injEq]
    rw [if_neg fun e => hta (by rw [e.1, e.2.1]; exact hx),
      if_neg fun e => hta (by rw [e.1, e.2.1]; exact (cuspAt_perm x.2).trans hx)]
    simp
  · rw [hc x hx, zero_mul]

open Classical in
/-- The flux of one crossing: out of its side and into the side glued to it. -/
theorem chainFlux_crossOut {t' : T.Tet} {b' a' : Fin 4} (h : a' ≠ b') (t : T.Tet) (a b : Fin 4) :
    chainFlux (crossOut T R t' b' a') t a b =
      (if (t, a, b) = (t', a', b') then 1 else 0) -
        if (t, a, b) =
          ((T.neighbourSide t' b').1, T.gluingPerm t' b' a', (T.neighbourSide t' b').2) then 1
        else 0 := by
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t', b')
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t' ∧ (T.side (f, i)).2 = b' := by simp [hf]
  cases i
  · rw [crossOut_side_false f h, chainFlux_single, crossOut_apply,
      T.neighbourSide_side_false, T.gluingPerm_side_false]
    simp [sideDelta, apply_ite Int.cast]
  · obtain ⟨a', rfl⟩ := (T.perm f).surjective a'
    have ha : a' ≠ (T.side (f, false)).2 := fun e => h (by rw [e, T.perm_apex])
    rw [crossOut_side_true f ha, map_neg]
    simp [chainFlux_single, crossOut_apply, sideDelta, apply_ite Int.cast,
      T.neighbourSide_side_true, T.gluingPerm_side_true]

open Classical in
/-- **Combinations of circles have boundaries as fluxes**: the weight at the second corner less
that at the first. -/
theorem chainFlux_sum_smul_cuspCircle (h : T.IsOrientedIdeal) (u : T.CuspVertex → R) (t : T.Tet)
    (π : Perm (Fin 4)) (hπ : Perm.sign π = 1) :
    chainFlux (∑ v, u v • cuspCircle T R v) t (π 0) (π 1) =
      u (T.vertexAt ⟨(t, π 0, π 3), π.injective.ne (by decide : (0 : Fin 4) ≠ 3)⟩) -
        u (T.vertexAt ⟨(t, π 0, π 2), π.injective.ne (by decide : (0 : Fin 4) ≠ 2)⟩) := by
  have e (s : T.Wedge) : chainFlux (crossOut T R s.1 (s.2.1 2) (s.2.1 0)) t (π 0) (π 1) =
      (if (t, π 0, π 1) = (s.1, s.2.1 0, s.2.1 2) then 1 else 0) -
        if (t, π 0, π 1) = ((nextWedge h s).1, (nextWedge h s).2.1 0, (nextWedge h s).2.1 3)
          then 1 else 0 := by
    rw [chainFlux_crossOut (s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 2))]
    simp [nextWedge, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
      show swap (2 : Fin 4) 3 3 = 2 by decide, T.gluingPerm_apply_self]
  have hcirc (v : T.CuspVertex) : chainFlux (cuspCircle T R v) t (π 0) (π 1) =
      ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = v,
        ((if (t, π 0, π 1) = (s.1, s.2.1 0, s.2.1 2) then 1 else 0) -
          if (t, π 0, π 1) = (s.1, s.2.1 0, s.2.1 3) then 1 else 0) := by
    simp only [cuspCircle, map_sum, Finset.sum_apply, e, sum_sub_distrib]
    rw [sum_nextWedge h v fun s : T.Wedge =>
      if (t, π 0, π 1) = (s.1, s.2.1 0, s.2.1 3) then (1 : R) else 0]
  let w₂ : T.Wedge := (t, ⟨π * turnCycle * turnCycle, by
    rw [Perm.sign_mul, Perm.sign_mul, hπ]; decide⟩)
  let w₃ : T.Wedge := (t, ⟨π * turnCycle, by rw [Perm.sign_mul, hπ]; decide⟩)
  have hex : ∀ (π σ : Perm (Fin 4)), Perm.sign π = 1 → Perm.sign σ = 1 → π 0 = σ 0 →
      (π 1 = σ 2 → σ 1 = π 3) ∧ (π 1 = σ 3 → σ 1 = π 2) := by decide +kernel
  have h₂ (s : T.Wedge) : (t, π 0, π 1) = (s.1, s.2.1 0, s.2.1 2) ↔ s = w₂ := by
    refine ⟨fun he => ?_, fun he => by subst he; simp [w₂, Perm.mul_apply]⟩
    simp only [Prod.mk.injEq] at he
    refine Prod.ext he.1.symm (Subtype.ext (eq_of_sign_eq_one _ _ s.2.2 w₂.2.2 ?_ ?_))
    · simp [w₂, Perm.mul_apply, he.2.1]
    · simp [w₂, Perm.mul_apply, (hex π s.2.1 hπ s.2.2 he.2.1).1 he.2.2]
  have h₃ (s : T.Wedge) : (t, π 0, π 1) = (s.1, s.2.1 0, s.2.1 3) ↔ s = w₃ := by
    refine ⟨fun he => ?_, fun he => by subst he; simp [w₃, Perm.mul_apply]⟩
    simp only [Prod.mk.injEq] at he
    refine Prod.ext he.1.symm (Subtype.ext (eq_of_sign_eq_one _ _ s.2.2 w₃.2.2 ?_ ?_))
    · simp [w₃, Perm.mul_apply, he.2.1]
    · simp [w₃, Perm.mul_apply, (hex π s.2.1 hπ s.2.2 he.2.1).2 he.2.2]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hcirc, h₂, h₃, smul_eq_mul,
    sum_sub_distrib, mul_sub, mul_sum, mul_ite, mul_one, mul_zero]
  have hfib (w : T.Wedge) : ∑ v, ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = v,
      (if s = w then u v else 0) = u (T.vertexAt (Wedge.corner T w)) := by
    rw [Finset.sum_eq_single (T.vertexAt (Wedge.corner T w))
      (fun (v : T.CuspVertex) _ hv => sum_eq_zero fun (s : T.Wedge) hs => if_neg fun he => hv
        ((mem_filter.1 hs).2.symm.trans (congrArg (fun x => T.vertexAt (Wedge.corner T x)) he)))
      (fun hn => absurd (mem_univ _) hn)]
    simp
  rw [hfib, hfib]
  simp [w₂, w₃, Wedge.corner, Perm.mul_apply]

/-- Combinations of circles have the boundaries of the negated weights as fluxes. -/
theorem chainFlux_sum_smul_cuspCircle_eq_sideFlux (h : T.IsOrientedIdeal)
    (u : T.CuspVertex → ℤ) :
    chainFlux (∑ v, u v • cuspCircle T ℤ v) = T.sideFlux (T.vertexWeight (-u)) := by
  funext t a b
  rcases eq_or_ne a b with rfl | hab
  · rw [chainFlux_self]
    exact (Finset.sum_eq_zero fun π hπ => absurd
      (π.injective ((mem_filter.1 hπ).2.2.1.trans (mem_filter.1 hπ).2.2.2.symm)) (by decide)).symm
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
  rw [chainFlux_sum_smul_cuspCircle h u t π hπ, sideFlux_eq _ t π hπ, vertexWeight, vertexWeight,
    dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
    dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 3))]
  simp only [Pi.neg_apply]
  ring

open Classical in
/-- **The circles at one cusp add up to zero.** -/
theorem sum_cuspCircle_eq_zero (h : T.IsOrientedIdeal) (k : T.Cusp) :
    ∑ v : T.CuspVertex with CuspVertex.cusp T v = k, cuspCircle T R v = 0 := by
  have e : ∑ v : T.CuspVertex with CuspVertex.cusp T v = k, cuspCircle T R v =
      ∑ v, (if CuspVertex.cusp T v = k then (1 : R) else 0) • cuspCircle T R v := by
    simp [Finset.sum_filter, ite_smul]
  refine chainFlux_injective ?_
  rw [e, map_zero]
  funext t a b
  rcases eq_or_ne a b with rfl | hab
  · simp [chainFlux_self]
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
  rw [chainFlux_sum_smul_cuspCircle h _ t π hπ]
  simp [CuspVertex.cusp, vertexAt]
  exact sub_self _

variable (T R) in
/-- The chain of the crossings of a cusp loop. -/
def loopCrossings (L : T.CuspLoop) : FaceCorner T → R :=
  ∑ i, crossOut T R (L.step i).1 ((L.step i).2 3) ((L.step i).2 0)

/-- The crossings of loops commute with changes of coefficients. -/
theorem intCast_loopCrossings (L : T.CuspLoop) :
    (fun x => ((loopCrossings T ℤ L x : ℤ) : R)) = loopCrossings T R L := by
  funext x
  simp [loopCrossings, Finset.sum_apply, intCast_crossOut]

open Classical in
/-- The flux of the crossings of a loop: at each step one out and one into the triangle. -/
theorem chainFlux_loopCrossings (L : T.CuspLoop) :
    chainFlux (loopCrossings T ℤ L) = loopFlux L := by
  funext t a b
  simp only [loopCrossings, map_sum, Finset.sum_apply, loopFlux, sum_sub_distrib]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1)))
    (fun i => if entrySide L i = (t, a, b) then (1 : ℤ) else 0), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [chainFlux_crossOut ((L.step i).2.injective.ne (by decide : (0 : Fin 4) ≠ 3)),
    Equiv.coe_addRight, entrySide_succ]
  simp [exitSide, gluedTriangleSide, eq_comm]

/-- The crossings of a loop have no boundary. -/
theorem cornerBoundary_loopCrossings (L : T.CuspLoop) :
    cornerBoundary T R (loopCrossings T R L) = 0 := by
  have h0 : cornerBoundary T ℤ (loopCrossings T ℤ L) = 0 := by
    funext ⟨t, a⟩
    rw [← neg_inj, ← sum_chainFlux, chainFlux_loopCrossings,
      (loopFlux_mem_peripheralCycles L).2.1]
    simp
  rw [← intCast_loopCrossings, intCast_cornerBoundary, h0]
  funext y
  simp

end SpineCalculus.OneLoop

end
