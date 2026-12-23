/-
A map of complexes of flasque sheaves that is bijective on the cohomology of the sections over an
interleaved tower of open sets is bijective on the union.
-/
import Canon.Lemmas.MicrolocalSheaf.Restriction
import Canon.Lemmas.MicrolocalSheaf.SectionsSystem

/-!
# Comparisons along increasing unions

Let `u : F ⟶ g_* G` be a map of complexes of flasque sheaves and `U n`, `D n` increasing
sequences of open sets with `D n ≤ g⁻¹ (U n)`. If classes killed on `D (n + 1)` are killed on `U n`
and classes on `D (n + 1)` come from `U n` after restriction to `D n`, then the comparison is
bijective between the unions. The proof is the limit of the mapping cones.

## Main results

* `TopCat.SheafComplex.bijective_of_tower`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Function

noncomputable section

namespace TopCat.SheafComplex

variable {R : Type u} [Ring R] {X X' : TopCat.{u}} {g : X' ⟶ X}
variable {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ}
  {G : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X') ℤ}
  (u : F ⟶ ((Sheaf.pushforward (ModuleCat.{u} R) g).mapHomologicalComplex _).obj G)

/-- The map on sections over `U`, restricted to `D`. -/
def sectionsMapRes {U : Opens X} {D : Opens X'} (h : D ≤ Opens.comap g.hom U) (i : ℤ) :
    sec F i U →ₗ[R] sec G i D :=
  (res G h).comp (sectionsMap u i U)

/-- It commutes with the differentials. -/
theorem sectionsMapRes_diff {U : Opens X} {D : Opens X'} (h : D ≤ Opens.comap g.hom U) {i j : ℤ}
    (s : sec F i U) :
    sectionsMapRes u h j (diff F i j U s) = diff G i j D (sectionsMapRes u h i s) := by
  simp only [sectionsMapRes, LinearMap.comp_apply, sectionsMap_diff, res_diff]

/-- It commutes with restriction. -/
theorem res_sectionsMapRes {U U' : Opens X} {D D' : Opens X'} (h : D ≤ Opens.comap g.hom U)
    (h' : D' ≤ Opens.comap g.hom U') (hU : U' ≤ U) (hD : D' ≤ D) {i : ℤ} (s : sec F i U) :
    res G hD (sectionsMapRes u h i s) = sectionsMapRes u h' i (res F hU s) := by
  simp only [sectionsMapRes, LinearMap.comp_apply, sectionsMap_res, res_res]

/-- A cocycle of the mapping cone over `(U, D)`. -/
def IsConeCocycle {U : Opens X} {D : Opens X'} (h : D ≤ Opens.comap g.hom U) {j : ℤ}
    (a : sec F j U) (b : sec G (j - 1) D) : Prop :=
  (∀ l, diff F j l U a = 0) ∧ sectionsMapRes u h j a = diff G (j - 1) j D b

/-- A coboundary of the mapping cone over `(U, D)`. -/
def IsConeCoboundary {U : Opens X} {D : Opens X'} (h : D ≤ Opens.comap g.hom U) {j : ℤ}
    (a : sec F j U) (b : sec G (j - 1) D) : Prop :=
  ∃ (x : sec F (j - 1) U) (y : sec G (j - 1 - 1) D),
    a = diff F (j - 1) j U x ∧ b = sectionsMapRes u h (j - 1) x + diff G (j - 1 - 1) (j - 1) D y

variable (hflF : ∀ i, (F.X i).IsFlasque) {n₀ : ℤ} (hbF : ∀ i < n₀, IsZero (F.X i))
  (hflG : ∀ i, (G.X i).IsFlasque) {m₀ : ℤ} (hbG : ∀ i < m₀, IsZero (G.X i))

/-- Interleaving makes cocycles of the cones coboundaries two steps lower. -/
theorem isConeCoboundary_of_interleaved {U U₁ U₂ : Opens X} {D D₁ D₂ : Opens X'}
    (h : D ≤ Opens.comap g.hom U) (h₁ : D₁ ≤ Opens.comap g.hom U₁)
    (h₂ : D₂ ≤ Opens.comap g.hom U₂) (hU₁ : U₁ ≤ U₂) (hU : U ≤ U₁) (hD₁ : D₁ ≤ D₂) (hD : D ≤ D₁)
    (hinj : ∀ i (a : (sectionsSystem F hflF hbF).H i U₂),
      (sectionsSystem G hflG hbG).res i h₂ ((sectionsComparison u hflF hbF hflG hbG).app i U₂ a) = 0 →
        (sectionsSystem F hflF hbF).res i hU₁ a = 0)
    (hsurj : ∀ i (b : (sectionsSystem G hflG hbG).H i D₁),
      ∃ a : (sectionsSystem F hflF hbF).H i U, (sectionsSystem G hflG hbG).res i h
        ((sectionsComparison u hflF hbF hflG hbG).app i U a) =
          (sectionsSystem G hflG hbG).res i hD b)
    {j : ℤ} {a : sec F j U₂} {b : sec G (j - 1) D₂} (hab : IsConeCocycle u h₂ a b) :
    IsConeCoboundary u h (res F (hU.trans hU₁) a) (res G (hD.trans hD₁) b) := by
  obtain ⟨x, -, hx⟩ := (cohomologyClass_eq_zero_iff F (cocyclesRes F hU₁ ⟨a, hab.1⟩)).1
    (hinj j (cohomologyClass F ⟨a, hab.1⟩) ((cohomologyClass_eq_zero_iff G
      (cocyclesRes G h₂ (cocyclesMap u j U₂ ⟨a, hab.1⟩))).2 ⟨b, isRel_bot _, hab.2.symm⟩))
  change diff F (j - 1) j U₁ x = res F hU₁ a at hx
  let c : sec G (j - 1) D₁ := res G hD₁ b - sectionsMapRes u h₁ (j - 1) x
  have hc : ∀ l, diff G (j - 1) l D₁ c = 0 := fun l => by
    by_cases hl : j - 1 + 1 = l
    · obtain rfl : j = l := by omega
      rw [map_sub, ← res_diff, ← hab.2, ← sectionsMapRes_diff, hx,
        res_sectionsMapRes u h₂ h₁ hU₁ hD₁, sub_self]
    · exact diff_of_ne hl _
  obtain ⟨a', ha'⟩ := hsurj (j - 1) (cohomologyClass G ⟨c, hc⟩)
  obtain ⟨z, rfl⟩ := cohomologyClass_surjective F a'
  obtain ⟨y, -, hy⟩ := (cohomologyClass_eq_iff G (cocyclesRes G h (cocyclesMap u (j - 1) U z))
    (cocyclesRes G hD ⟨c, hc⟩)).1 ha'
  change diff G (j - 1 - 1) (j - 1) D y = sectionsMapRes u h (j - 1) z.1 - res G hD c at hy
  refine ⟨res F hU x + z.1, -y, ?_, ?_⟩
  · rw [map_add, z.2, add_zero, ← res_diff, hx, res_res]
  · rw [map_add, map_neg, hy, map_sub, res_res, res_sectionsMapRes u h₁ h hU hD]
    abel

variable {V : Opens X} {D : Opens X'} {U : ℕ → Opens X} {Ds : ℕ → Opens X'}

/-- If cocycles of the cones along a tower are coboundaries on lower terms, every cocycle of the
cone on the union is a coboundary. -/
theorem isConeCoboundary_of_tower (hUD : D ≤ Opens.comap g.hom V) (hU : Monotone U)
    (hUV : ∀ n, U n ≤ V) (hVU : V ≤ ⨆ n, U n) (hDs : Monotone Ds) (hDD : ∀ n, Ds n ≤ D)
    (hcov : D ≤ ⨆ n, Ds n) (hn : ∀ n, Ds n ≤ Opens.comap g.hom (U n))
    (hflF : ∀ i, (F.X i).IsFlasque) (hflG : ∀ i, (G.X i).IsFlasque)
    (hex : ∀ (n : ℕ) {j : ℤ} (a : sec F j (U (n + 1))) (b : sec G (j - 1) (Ds (n + 1))),
      IsConeCocycle u (hn (n + 1)) a b →
        IsConeCoboundary u (hn n) (res F (hU n.le_succ) a) (res G (hDs n.le_succ) b))
    {j : ℤ} {a : sec F j V} {b : sec G (j - 1) D} (hab : IsConeCocycle u hUD a b) :
    IsConeCoboundary u hUD a b := by
  have := hflF (j - 1)
  have := hflF (j - 1 - 1)
  have := hflG (j - 1 - 1)
  have := hflG (j - 1 - 1 - 1)
  have hcoc : ∀ n, IsConeCocycle u (hn n) (res F (hUV n) a) (res G (hDD n) b) := fun n =>
    ⟨fun l => by rw [← res_diff, hab.1, map_zero],
      by rw [← res_sectionsMapRes u hUD (hn n) (hUV n) (hDD n), hab.2, res_diff]⟩
  let P := fun n => {p : sec F (j - 1) (U n) × sec G (j - 1 - 1) (Ds n) //
    res F (hUV n) a = diff F (j - 1) j (U n) p.1 ∧ res G (hDD n) b =
      sectionsMapRes u (hn n) (j - 1) p.1 + diff G (j - 1 - 1) (j - 1) (Ds n) p.2}
  have hne : ∀ n, Nonempty (P n) := fun n => by
    obtain ⟨x, y, hx, hy⟩ := hex n _ _ (hcoc (n + 1))
    simp only [res_res] at hx hy
    exact ⟨⟨(x, y), hx, hy⟩⟩
  have hstep : ∀ (n : ℕ) (p : P (n + 1)), ∃ q : P (n + 2),
      res F (hU (show n ≤ n + 2 by omega)) q.1.1 = res F (hU n.le_succ) p.1.1 ∧
        res G (hDs (show n ≤ n + 2 by omega)) q.1.2 = res G (hDs n.le_succ) p.1.2 := by
    rintro n ⟨⟨x, y⟩, hx, hy⟩
    obtain ⟨⟨⟨x', y'⟩, hx', hy'⟩⟩ := hne (n + 2)
    have h12 : n + 1 ≤ n + 2 := Nat.le_succ _
    have hcyc : IsConeCocycle u (hn (n + 1)) (res F (hU h12) x' - x)
        (y - res G (hDs h12) y') := by
      refine ⟨fun l => ?_, ?_⟩
      · by_cases hl : j - 1 + 1 = l
        · obtain rfl : j = l := by omega
          rw [map_sub, ← res_diff, ← hx', ← hx, res_res, sub_self]
        · exact diff_of_ne hl _
      · have h2 := congrArg (res G (hDs h12)) hy'
        rw [map_add, res_res, res_sectionsMapRes u (hn (n + 2)) (hn (n + 1)) (hU h12) (hDs h12),
          res_diff, hy] at h2
        rw [map_sub, map_sub]
        exact sub_eq_sub_iff_add_eq_add.2 (h2.symm.trans (add_comm _ _))
    obtain ⟨z, w, hz, hw⟩ := hex n _ _ hcyc
    obtain ⟨z', rfl⟩ := res_surjective (F := F) (hU (show n ≤ n + 2 by omega)) z
    obtain ⟨w', rfl⟩ := res_surjective (F := G) (hDs (show n ≤ n + 2 by omega)) w
    refine ⟨⟨(x' - diff F (j - 1 - 1) (j - 1) _ z',
      y' + sectionsMapRes u (hn (n + 2)) (j - 1 - 1) z' +
        diff G (j - 1 - 1 - 1) (j - 1 - 1) _ w'), ?_, ?_⟩, ?_, ?_⟩
    · rw [map_sub, diff_diff, sub_zero, hx']
    · rw [map_sub, map_add, map_add, diff_diff, add_zero, sectionsMapRes_diff, hy']
      abel
    · rw [map_sub, res_res] at hz
      simp only [map_sub, res_diff]
      rw [← hz]
      abel
    · rw [map_sub, res_res] at hw
      simp only [map_add, res_diff]
      rw [res_sectionsMapRes u (hn (n + 2)) (hn n) (hU (show n ≤ n + 2 by omega))
        (hDs (show n ≤ n + 2 by omega))]
      rw [sub_eq_iff_eq_add] at hw
      rw [hw]
      abel
  choose next hnext₁ hnext₂ using hstep
  obtain ⟨p₀⟩ := hne 1
  let Q : ∀ n, P (n + 1) := fun n => Nat.rec p₀ (fun m p => next m p) n
  obtain ⟨x, hx⟩ := exists_glue_of_monotone hU hUV hVU
    (fun n => res F (hU n.le_succ) (Q n).1.1) fun n => by
      rw [res_res]
      exact hnext₁ n (Q n)
  obtain ⟨y, hy⟩ := exists_glue_of_monotone hDs hDD hcov
    (fun n => res G (hDs n.le_succ) (Q n).1.2) fun n => by
      rw [res_res]
      exact hnext₂ n (Q n)
  refine ⟨x, y, eq_of_cover hUV hVU fun n => ?_, eq_of_cover hDD hcov fun n => ?_⟩
  · rw [res_diff, hx, ← res_diff, ← (Q n).2.1, res_res]
  · rw [map_add, res_diff, hy, res_sectionsMapRes u hUD (hn n) (hUV n) (hDD n), hx,
      ← res_sectionsMapRes u (hn (n + 1)) (hn n) (hU n.le_succ) (hDs n.le_succ), ← res_diff,
      ← map_add, ← (Q n).2.2, res_res]

/-- A comparison that is interleaved bijective along a tower is bijective on the union. -/
theorem bijective_of_tower (hUD : D ≤ Opens.comap g.hom V) (hU : Monotone U)
    (hUV : ∀ n, U n ≤ V) (hVU : V ≤ ⨆ n, U n) (hDs : Monotone Ds) (hDD : ∀ n, Ds n ≤ D)
    (hcov : D ≤ ⨆ n, Ds n) (hn : ∀ n, Ds n ≤ Opens.comap g.hom (U n))
    (hinj : ∀ (n : ℕ) i (a : (sectionsSystem F hflF hbF).H i (U (n + 1))),
      (sectionsSystem G hflG hbG).res i (hn (n + 1))
        ((sectionsComparison u hflF hbF hflG hbG).app i (U (n + 1)) a) = 0 →
          (sectionsSystem F hflF hbF).res i (hU n.le_succ) a = 0)
    (hsurj : ∀ (n : ℕ) i (b : (sectionsSystem G hflG hbG).H i (Ds (n + 1))),
      ∃ a : (sectionsSystem F hflF hbF).H i (U n), (sectionsSystem G hflG hbG).res i (hn n)
        ((sectionsComparison u hflF hbF hflG hbG).app i (U n) a) =
          (sectionsSystem G hflG hbG).res i (hDs n.le_succ) b)
    (i : ℤ) :
    Bijective fun a => (sectionsSystem G hflG hbG).res i hUD
      ((sectionsComparison u hflF hbF hflG hbG).app i V a) := by
  have h2 : Monotone fun n : ℕ => 2 * n := fun m n h => Nat.mul_le_mul_left 2 h
  have key : ∀ {j : ℤ} {a : sec F j V} {b : sec G (j - 1) D}, IsConeCocycle u hUD a b →
      IsConeCoboundary u hUD a b :=
    fun {j a b} hab => isConeCoboundary_of_tower u (U := fun n => U (2 * n))
      (Ds := fun n => Ds (2 * n)) hUD (hU.comp h2) (fun n => hUV _)
      (hVU.trans (iSup_le fun n => (hU (show n ≤ 2 * n by omega)).trans
        (le_iSup (fun n => U (2 * n)) n)))
      (hDs.comp h2) (fun n => hDD _)
      (hcov.trans (iSup_le fun n => (hDs (show n ≤ 2 * n by omega)).trans
        (le_iSup (fun n => Ds (2 * n)) n)))
      (fun n => hn _) hflF hflG
      (fun n _ _ _ h => isConeCoboundary_of_interleaved u hflF hbF hflG hbG (hn (2 * n))
        (hn (2 * n + 1)) (hn (2 * n + 2)) (hU (Nat.le_succ _)) (hU (Nat.le_succ _))
        (hDs (Nat.le_succ _)) (hDs (Nat.le_succ _)) (hinj (2 * n + 1)) (hsurj (2 * n)) h) hab
  constructor
  · show Injective (((sectionsSystem G hflG hbG).res i hUD).comp
      ((sectionsComparison u hflF hbF hflG hbG).app i V))
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    obtain ⟨b, -, hb⟩ := (cohomologyClass_eq_zero_iff G
      (cocyclesRes G hUD (cocyclesMap u i V c))).1 ha
    obtain ⟨x, y, hx, -⟩ := key (a := c.1) (b := b) ⟨c.2, hb.symm⟩
    exact (cohomologyClass_eq_zero_iff F c).2 ⟨x, isRel_bot _, hx.symm⟩
  · intro b
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective G b
    obtain ⟨j, rfl⟩ : ∃ j, i = j - 1 := ⟨i + 1, by omega⟩
    obtain ⟨x, y, hx, hy⟩ := key (a := (0 : sec F j V)) (b := c.1)
      ⟨fun l => map_zero _, by rw [map_zero, c.2]⟩
    refine ⟨cohomologyClass F ⟨x, fun l => ?_⟩, (cohomologyClass_eq_iff G
      (cocyclesRes G hUD (cocyclesMap u (j - 1) V ⟨x, _⟩)) c).2 ⟨-y, isRel_bot _, ?_⟩⟩
    · by_cases hl : j - 1 + 1 = l
      · obtain rfl : j = l := by omega
        exact hx.symm
      · exact diff_of_ne hl _
    · show diff G _ _ D (-y) = sectionsMapRes u hUD (j - 1) x - c.1
      rw [map_neg, hy]
      abel

end TopCat.SheafComplex
