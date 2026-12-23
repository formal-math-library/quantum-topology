/-
The outer sides of the bipyramid of a 2–3 move between quasi-regular triangulations.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.Corners
import Canon.ThreeDIndex.Moves

/-!
# The outer sides of a bipyramid

In a 2–3 move between quasi-regular triangulations no two outer sides of the bipyramid are glued
to each other. Two vertices of one tetrahedron are distinct points, so such a gluing would have to
identify the two poles; but it survives the move, and afterwards the poles are the ends of the new
edge. So every outer side faces a tetrahedron which the move keeps, and the maps of these
tetrahedra determine the maps on the outer sides.

## Main results

* `SpineCalculus.exists_outerSide`: an old tetrahedron has an outer side at each equatorial name.
* `SpineCalculus.outerNeighbour_notMem_range`: the outer sides face kept tetrahedra.
* `SpineCalculus.tetrahedronMap_eq_of_sidesCorrespond`: the maps of the kept tetrahedra fix those
  of the outer sides.
-/

open TuraevViro TuraevViro.GluedTetrahedra
open Equiv (Perm)

noncomputable section

namespace SpineCalculus

/-- The gluing map of the library is the gluing of vertices from a side. -/
theorem gluingPerm_eq_sideGluing {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (t : T.Tet) (a : Fin 4) : T.gluingPerm t a = sideGluing T (t, a) := by
  unfold GluedTetrahedra.gluingPerm sideGluing
  cases (T.side.symm (t, a)).2 <;> rfl

/-- The neighbouring side of the library is the side glued to a side. -/
theorem neighbourSide_eq_otherSide {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (t : T.Tet) (a : Fin 4) : T.neighbourSide t a = otherSide T (t, a) :=
  rfl

/-- A swap of the two missed vertices matches the positions in an old tetrahedron of a bipyramid
with those in a new one by a permutation of known sign. -/
theorem exists_swap_missed (j : Fin 2) (k : Fin 3) :
    ∃ sw : Perm (Fin 4), Perm.sign sw = (if k = 1 then -1 else 1) ∧ ∀ i,
      (missedNew k).succAbove (sw i) =
        Equiv.swap (missedOld j) (missedNew k) ((missedOld j).succAbove i) := by
  revert j k
  decide

/-- A vertex of the bipyramid that is not a pole is missed by one of the new tetrahedra. -/
theorem exists_missedNew_eq : ∀ l : Fin 5, l ≠ 0 → l ≠ 4 → ∃ k, missedNew k = l := by
  decide

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')

/-- Each old tetrahedron has, at each vertex of the equator, an outer side, which becomes a side
of a new tetrahedron by an even map of the vertices. -/
theorem exists_outerSide (j : Fin 2) (k : Fin 3) :
    ∃ (a : Fin 4) (φ : Perm (Fin 4)), Perm.sign φ = 1 ∧ m.oldLabel j a = missedNew k ∧
      SidesCorrespond m.oldTet m.newTet m.keep m.oldOrder m.newOrder (m.oldTet j, a)
        (m.newTet k, φ a) φ ∧
      ∀ v, v ≠ a → m.newLabel k (φ v) = m.oldLabel j v := by
  obtain ⟨sw, hsw, hswl⟩ := exists_swap_missed j k
  obtain ⟨i, hi⟩ : ∃ i, (missedOld j).succAbove i = missedNew k :=
    Fin.exists_succAbove_eq ((show ∀ j k, missedNew k ≠ missedOld j by decide) j k)
  set a := (m.oldOrder j).symm i
  have hφ : ∀ v, m.newLabel k (((m.newOrder k).symm * sw * m.oldOrder j) v) =
      Equiv.swap (missedOld j) (missedNew k) (m.oldLabel j v) := fun v => by
    simp [TwoThreeMove.newLabel, TwoThreeMove.oldLabel, Equiv.Perm.mul_def, hswl]
  have ha : m.oldLabel j a = missedNew k := by simp [TwoThreeMove.oldLabel, a, hi]
  have hv : ∀ v, v ≠ a → m.newLabel k (((m.newOrder k).symm * sw * m.oldOrder j) v) =
      m.oldLabel j v := fun v hv => by
    rw [hφ]
    refine Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _) fun h => hv ?_
    exact (m.oldOrder j).injective (Fin.succAbove_right_injective (h.trans ha.symm))
  refine ⟨a, _, ?_, ha, Or.inr ⟨j, k, rfl, ha, rfl, ?_, rfl, hv⟩, hv⟩
  · rw [map_mul, map_mul, Equiv.Perm.sign_symm, hsw, m.sign_newOrder, m.sign_oldOrder, mul_one,
      Int.units_mul_self]
  · exact (hφ a).trans (by rw [ha, Equiv.swap_apply_right])

/-- An outer side of the first old tetrahedron is not glued to the second. -/
theorem outerNeighbour_zero_ne (hT : T.IsQuasiRegular) (hT' : T'.IsQuasiRegular) {a : Fin 4}
    (ha : m.oldLabel 0 a ≠ 0) : (T.neighbourSide (m.oldTet 0) a).1 ≠ m.oldTet 1 := by
  intro h
  obtain ⟨i, hi⟩ : ∃ i, (missedOld 0).succAbove i = 0 := ⟨0, rfl⟩
  set v := (m.oldOrder 0).symm i
  have hv : m.oldLabel 0 v = 0 := by simp [TwoThreeMove.oldLabel, v, hi]
  have hva : v ≠ a := fun e => ha (e ▸ hv)
  have hglue := cornerPoint_neighbourSide hT (t := m.oldTet 0) hva
  rw [h] at hglue
  set g := T.gluingPerm (m.oldTet 0) a with hg
  set b := (T.neighbourSide (m.oldTet 0) a).2
  have hy : T.neighbourSide (m.oldTet 0) a = (m.oldTet 1, b) := Prod.ext h rfl
  have hgb : g a = b := by
    rw [hg, gluingPerm_eq_sideGluing, sideGluing_apex, ← neighbourSide_eq_otherSide, hy]
  rcases eq_or_ne (m.oldLabel 1 (g v)) 4 with hw | hw
  · -- the gluing identifies the poles and survives the move
    have hb4 : m.oldLabel 1 b ≠ 4 := fun e => hva (g.injective
      (((m.oldOrder 1).injective (Fin.succAbove_right_injective (hw.trans e.symm))).trans hgb.symm))
    obtain ⟨k, hk⟩ := exists_missedNew_eq _ ha (Fin.succAbove_ne _ _)
    obtain ⟨l, hl⟩ := exists_missedNew_eq _ (Fin.succAbove_ne _ _) hb4
    obtain ⟨a₀, φ, -, ha₀, hx, hφ⟩ := exists_outerSide m 0 k
    obtain ⟨b₀, ψ, -, hb₀, hx', hψ⟩ := exists_outerSide m 1 l
    obtain rfl : a₀ = a :=
      (m.oldOrder 0).injective (Fin.succAbove_right_injective (ha₀.trans hk))
    obtain rfl : b₀ = b :=
      (m.oldOrder 1).injective (Fin.succAbove_right_injective (hb₀.trans hl))
    obtain ⟨hn, hp⟩ := m.glue_outer _ _ _ hx (m.newTet l, ψ b) ψ (hy ▸ hx')
    have hφv : m.newLabel k (φ v) = 0 := (hφ v hva).trans hv
    have hψw : m.newLabel l (ψ (g v)) = 4 :=
      (hψ _ fun e => hva (g.injective (e.trans hgb.symm))).trans hw
    have hpole := cornerPoint_neighbourSide hT' (t := m.newTet k) (φ.injective.ne hva)
    rw [hn, hp] at hpole
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hpole
    change cornerPoint hT' (m.newTet l) (ψ (g v)) = _ at hpole
    rcases eq_or_ne l k with rfl | hlk
    · rw [cornerPoint_injective hT' _ hpole, hφv] at hψw
      exact absurd hψw (by decide)
    obtain ⟨i', hi'⟩ : ∃ i', (missedNew k).succAbove i' = missedNew l :=
      Fin.exists_succAbove_eq ((show ∀ k l, k ≠ l → missedNew l ≠ missedNew k by decide) k l
        hlk.symm)
    set c := (m.newOrder k).symm i'
    have hc : m.newLabel k c = missedNew l := by simp [TwoThreeMove.newLabel, c, hi']
    have hφc : φ v ≠ c := fun e => by
      rw [e, hc] at hφv
      exact absurd hφv ((show ∀ l, missedNew l ≠ 0 by decide) l)
    obtain ⟨hnl, hlab⟩ := m.glue_new k l hlk.symm c hc
    have hinner := cornerPoint_neighbourSide hT' (t := m.newTet k) hφc
    rw [hnl, ← hpole] at hinner
    have h0 : m.newLabel l (T'.gluingPerm (m.newTet k) c (φ v)) = m.newLabel k (φ v) :=
      hlab _ hφc
    rw [cornerPoint_injective hT' _ hinner, hψw, hφv] at h0
    exact absurd h0 (by decide)
  -- otherwise two vertices of the first tetrahedron are one point
  obtain ⟨i', hi'⟩ : ∃ i', (missedOld 0).succAbove i' = m.oldLabel 1 (g v) :=
    Fin.exists_succAbove_eq hw
  set u := (m.oldOrder 0).symm i'
  have hu : m.oldLabel 0 u = m.oldLabel 1 (g v) := by simp [TwoThreeMove.oldLabel, u, hi']
  have huv : u ≠ v := fun e => by
    rw [e, hv] at hu
    exact absurd hu.symm (Fin.succAbove_ne (missedOld 1) (m.oldOrder 1 (g v)))
  obtain ⟨hn, hlab⟩ := m.glue_old v hv
  have hcentral := cornerPoint_neighbourSide hT (t := m.oldTet 0) huv
  rw [hn] at hcentral
  have hwu : T.gluingPerm (m.oldTet 0) v u = g v :=
    (m.oldOrder 1).injective (Fin.succAbove_right_injective ((hlab u huv).trans hu))
  rw [hwu, hglue] at hcentral
  exact huv (cornerPoint_injective hT _ hcentral).symm

/-- The outer sides of the bipyramid face kept tetrahedra. -/
theorem outerNeighbour_notMem_range (hT : T.IsQuasiRegular) (hT' : T'.IsQuasiRegular) {j : Fin 2}
    {k : Fin 3} {a : Fin 4} (ha : m.oldLabel j a = missedNew k) :
    (T.neighbourSide (m.oldTet j) a).1 ∉ Set.range m.oldTet := by
  rintro ⟨j', hj'⟩
  have hne := otherSide_fst_ne hT (m.oldTet j, a)
  rw [← neighbourSide_eq_otherSide, ← hj'] at hne
  have h0 : ∀ {b}, (T.neighbourSide (m.oldTet 0) b).1 = m.oldTet 1 → m.oldLabel 0 b = 0 :=
    fun h => by_contra fun hb => outerNeighbour_zero_ne m hT hT' hb h
  have hk : missedNew k ≠ 0 ∧ missedNew k ≠ missedOld 0 :=
    (show ∀ k, missedNew k ≠ 0 ∧ missedNew k ≠ missedOld 0 by decide) k
  fin_cases j <;> fin_cases j' <;> simp only [Fin.zero_eta, Fin.mk_one] at ha hj' hne
  · exact hne rfl
  · exact absurd ((h0 hj'.symm).symm.trans ha) hk.1.symm
  · obtain ⟨b, hb⟩ : ∃ b, T.neighbourSide (m.oldTet 1) a = (m.oldTet 0, b) :=
      ⟨_, Prod.ext hj'.symm rfl⟩
    have hback : T.neighbourSide (m.oldTet 0) b = (m.oldTet 1, a) := by
      rw [neighbourSide_eq_otherSide, ← hb, neighbourSide_eq_otherSide, otherSide_otherSide]
    obtain ⟨-, hlab⟩ := m.glue_old b (h0 (congrArg Prod.fst hback))
    -- the apex of the equatorial triangle is sent to the pole
    obtain ⟨i', hi'⟩ : ∃ i', (missedOld 0).succAbove i' = m.oldLabel 1 a :=
      Fin.exists_succAbove_eq (by rw [ha]; exact hk.2)
    set u := (m.oldOrder 0).symm i'
    have hu : m.oldLabel 0 u = m.oldLabel 1 a := by simp [TwoThreeMove.oldLabel, u, hi']
    have hub : u ≠ b := fun e => by
      rw [e, h0 (congrArg Prod.fst hback), ha] at hu
      exact hk.1 hu.symm
    have h1 : T.gluingPerm (m.oldTet 0) b u = a :=
      (m.oldOrder 1).injective (Fin.succAbove_right_injective ((hlab u hub).trans hu))
    have h2 : T.gluingPerm (m.oldTet 0) b b = a := by
      rw [gluingPerm_eq_sideGluing, sideGluing_apex, ← neighbourSide_eq_otherSide, hback]
    exact hub ((T.gluingPerm (m.oldTet 0) b).injective (h1.trans h2.symm))
  · exact hne rfl

end SpineCalculus

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T T' : GluedTetrahedra M} (m : TwoThreeMove T T')

/-- When the kept tetrahedra keep their maps, so do the outer sides of the bipyramid. -/
theorem tetrahedronMap_eq_of_sidesCorrespond (hT : T.IsQuasiRegular) (hT' : T'.IsQuasiRegular)
    (hkeep : ∀ (t : {t : T.Tet // t ∉ Set.range m.oldTet})
      (p : TuraevViro.truncatedTetrahedron (T.ideal t))
      (p' : TuraevViro.truncatedTetrahedron (T'.ideal (m.keep t))),
        (p' : Fin 4 → ℝ) = p → T'.tetrahedronMap (m.keep t) p' = T.tetrahedronMap t p)
    {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Perm (Fin 4)}
    (hx : SidesCorrespond m.oldTet m.newTet m.keep m.oldOrder m.newOrder x x' φ)
    (p : TuraevViro.truncatedTetrahedron (T.ideal x.1))
    (p' : TuraevViro.truncatedTetrahedron (T'.ideal x'.1)) (hp : (p : Fin 4 → ℝ) x.2 = 0)
    (hpp : ∀ a, (p' : Fin 4 → ℝ) (φ a) = (p : Fin 4 → ℝ) a) :
    T'.tetrahedronMap x'.1 p' = T.tetrahedronMap x.1 p := by
  rcases hx with ⟨h, rfl, rfl⟩ | ⟨j, k, hxj, hla, hxk, hlb, hφ, hlab⟩
  · exact hkeep ⟨x.1, h⟩ p p' (funext hpp)
  obtain ⟨t, a⟩ := x
  obtain ⟨t', a'⟩ := x'
  obtain rfl : t = m.oldTet j := hxj
  obtain rfl : t' = m.newTet k := hxk
  have hy : (otherSide T (m.oldTet j, a)).1 ∉ Set.range m.oldTet :=
    outerNeighbour_notMem_range m hT hT' hla
  obtain ⟨hn, hg⟩ := m.glue_outer _ _ _ (Or.inr ⟨j, k, rfl, hla, rfl, hlb, hφ, hlab⟩)
    ((m.keep ⟨_, hy⟩).1, (T.neighbourSide (m.oldTet j) a).2) 1 (Or.inl ⟨hy, rfl, rfl⟩)
  rw [neighbourSide_eq_otherSide] at hn
  rw [gluingPerm_eq_sideGluing, gluingPerm_eq_sideGluing, one_mul] at hg
  dsimp only at hn hg
  let q : stdSimplex ℝ (Fin 4) := ⟨(p : Fin 4 → ℝ) ∘ (sideGluing T (m.oldTet j, a)).symm,
    fun _ => p.2.1.1 _, (Equiv.sum_comp _ (p : Fin 4 → ℝ)).trans p.2.1.2⟩
  have h1 := tetrahedronMap_sideGluing T (m.oldTet j, a) p (simplexPoint hT _ q) hp rfl
  rw [← h1, ← hkeep ⟨_, hy⟩ (simplexPoint hT _ q) (simplexPoint hT' _ q) rfl]
  have hcast : ∀ (u w : T'.Tet), u = w → T'.tetrahedronMap u (simplexPoint hT' u q) =
      T'.tetrahedronMap w (simplexPoint hT' w q) := by
    rintro u w rfl
    rfl
  have ha' : (p' : Fin 4 → ℝ) a' = 0 := by
    rw [← show φ a = a' from hφ, hpp]
    exact hp
  rw [← hcast _ _ (congrArg Prod.fst hn)]
  refine (tetrahedronMap_sideGluing T' (m.newTet k, a') p' _ ha' (funext fun c => ?_)).symm
  change (p : Fin 4 → ℝ) ((sideGluing T (m.oldTet j, a)).symm c) =
    (p' : Fin 4 → ℝ) ((sideGluing T' (m.newTet k, a')).symm c)
  rw [hg, ← hpp]
  simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]

end SpineCalculus

end
