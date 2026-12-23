/-
The values of the homeomorphism of a 2–3 move.
-/
import Canon.Lemmas.SpineCalculus.Moves.TwoThreeForward

/-!
# The spaces before and after a 2–3 move

The homeomorphism of the glued spaces before and after a 2–3 move between ideal triangulations is
the identity on the tetrahedra that are kept.  It maps the cones on the outer faces of the bipyramid
linearly.

## Main results

* `SpineCalculus.TwoThree.spaceHomeomorph_keep`: the points of the kept tetrahedra.
* `SpineCalculus.TwoThree.spaceHomeomorph_cone`: the points of the cones on the outer faces.
* `SpineCalculus.Bipyramid.subdivide_keep`, `SpineCalculus.Bipyramid.subdivide_cone`: the same when
  two tetrahedra are replaced by three in one space.
-/

open TuraevViro TuraevViro.GluedTetrahedra AffineMap

namespace TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid

/-- The slide maps the cones on the outer sides linearly. -/
theorem bend_lineMap {y : Fin 5 → ℝ} (h : IsOldPoint y) (hk : y 1 = 0 ∨ y 2 = 0 ∨ y 3 = 0) {s : ℝ}
    (hs : 0 ≤ s) : bend (lineMap oldCentre y s) = lineMap newCentre y s := by
  have hc (c v : Fin 5 → ℝ) (r : ℝ) : lineMap c v r = slide c r v := by
    funext i
    simp [slide, lineMap_apply, add_comm]
  have h1 : oldGauge y = 1 := by
    refine le_antisymm (oldGauge_mem h).2 ?_
    rcases hk with e | e | e <;> simp [oldGauge, e]
  have h2 : newGauge y = 1 := by rw [← h1, ← newGauge_bend h, bend_eq_self h hk]
  have h3 : toNew y = y := by
    have h3 : middle y = 0 := le_antisymm (by have := middle_le y; grind)
      (le_min (h.2.1 1).1 (le_min (h.2.1 2).1 (h.2.1 3).1))
    funext i
    fin_cases i <;> simp [toNew, h3]
  rw [hc, hc, bend, toNew_slide hs, oldGauge_slide hs, newGauge_slide hs, h3, h1, h2]
  funext i
  rcases eq_or_ne s 0 with rfl | h0 <;> simp [slide, *]

end TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid

namespace SpineCalculus.TwoThree

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : TwoThreeMove T T') (hT : ∀ t a, T.ideal t a)

variable {m} in
/-- Weights that vanish at the missed name are barycentric coordinates in the old tetrahedron. -/
theorem comp_oldLabel_mem {j : Fin 2} {v : Fin 5 → ℝ} (hv : v ∈ stdSimplex ℝ (Fin 5))
    (hj : v (missedOld j) = 0) {I : Fin 4 → Prop} (hI : ∀ a, I a → v (m.oldLabel j a) ≤ 2 / 3) :
    v ∘ m.oldLabel j ∈ truncatedTetrahedron I :=
  ⟨⟨fun _ => hv.1 _, (sum_oldLabel m j hj).trans hv.2⟩, hI⟩

variable {m} in
/-- Weights that vanish at the missed name are barycentric coordinates in the new tetrahedron. -/
theorem comp_newLabel_mem {k : Fin 3} {v : Fin 5 → ℝ} (hv : v ∈ stdSimplex ℝ (Fin 5))
    (hk : v (missedNew k) = 0) {I : Fin 4 → Prop} (hI : ∀ a, I a → v (m.newLabel k a) ≤ 2 / 3) :
    v ∘ m.newLabel k ∈ truncatedTetrahedron I :=
  ⟨⟨fun _ => hv.1 _, (sum_newLabel m k hk).trans hv.2⟩, hI⟩

/-- The points of the kept tetrahedra stay where they are. -/
theorem spaceHomeomorph_keep (t : {t : T.Tet // t ∉ Set.range m.oldTet}) (x : Fin 4 → ℝ) (hx hx') :
    spaceHomeomorph m hT (Quot.mk _ ⟨t.1, x, hx⟩) = Quot.mk _ ⟨(m.keep t).1, x, hx'⟩ :=
  (forth_keep m t.2 _).trans rfl

/-- The cones on the outer faces of the bipyramid are mapped linearly. -/
theorem spaceHomeomorph_cone (j : Fin 2) (k : Fin 3) (y : Fin 5 → ℝ) (hj : y (missedOld j) = 0)
    (hk : y (missedNew k) = 0) (hy : y ∘ m.oldLabel j ∈ truncatedTetrahedron (T.ideal (m.oldTet j)))
    {s : ℝ} (hs : 0 ≤ s) (hx hx') :
    spaceHomeomorph m hT
        (Quot.mk _ ⟨m.oldTet j, lineMap ![0, 1 / 3, 1 / 3, 1 / 3, 0] y s ∘ m.oldLabel j, hx⟩) =
      Quot.mk _ ⟨m.newTet k, lineMap ![1 / 2, 0, 0, 0, 1 / 2] y s ∘ m.newLabel k, hx'⟩ := by
  let p (v : Fin 5 → ℝ) (hv : v ∘ m.oldLabel j ∈ truncatedTetrahedron (T.ideal (m.oldTet j))) :
      IdealPiece := ⟨v ∘ m.oldLabel j, hv.1, fun a _ => hv.2 a (hT _ a)⟩
  have hw (v hv) (h0 : v (missedOld j) = 0) : oldWeight m j (p v hv) = v := by
    funext i
    obtain rfl | ⟨a, rfl⟩ := eq_missedOld_or_exists_oldLabel m j i
    · rw [oldWeight_missed, h0]
    · exact oldWeight_oldLabel m j _ a
  have hb : IndexExamples.Bipyramid.bend (oldWeight m j (p _ hx)) =
      lineMap ![1 / 2, 0, 0, 0, 1 / 2] y s := by
    rw [hw _ hx]
    · refine IndexExamples.Bipyramid.bend_lineMap (hw y hy hj ▸ isOldPoint_oldWeight m j _) ?_ hs
      fin_cases k
      exacts [.inl hk, .inr (.inl hk), .inr (.inr hk)]
    · have h0 : (![0, 1 / 3, 1 / 3, 1 / 3, 0] : Fin 5 → ℝ) (missedOld j) = 0 := by
        fin_cases j <;> rfl
      rw [pi_lineMap_apply, h0, hj, lineMap_same_apply]
  have h0 : (![1 / 2, 0, 0, 0, 1 / 2] : Fin 5 → ℝ) (missedNew k) = 0 := by fin_cases k <;> rfl
  refine (forth_oldTet m j (p _ hx)).trans ?_
  rw [landNew_eq m _ k ((congrFun hb _).trans (by
    rw [pi_lineMap_apply, h0, hk, lineMap_same_apply]))]
  exact congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => congrFun hb _))

end SpineCalculus.TwoThree

namespace SpineCalculus.Bipyramid

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (B : Bipyramid T)
  (hT : ∀ t a, T.ideal t a)

/-- The kept tetrahedra have the same points in the space. -/
theorem subdivide_keep (t : {t : T.Tet // t ∉ Set.range (B.twoThreeMove hT).oldTet})
    (x : Fin 4 → ℝ) (hx hx') : T.homeo (Quot.mk _ ⟨t.1, x, hx⟩) =
      (B.subdivide hT).homeo (Quot.mk _ ⟨((B.twoThreeMove hT).keep t).1, x, hx'⟩) :=
  congrArg T.homeo ((Homeomorph.eq_symm_apply _).2
    (TwoThree.spaceHomeomorph_keep (B.patternMove hT) hT t x hx hx'))

/-- The cones on the outer faces of the bipyramid have the same points in the space. -/
theorem subdivide_cone (j : Fin 2) (k : Fin 3) (y : Fin 5 → ℝ) (hj : y (missedOld j) = 0)
    (hk : y (missedNew k) = 0)
    (hy : y ∘ (B.twoThreeMove hT).oldLabel j ∈
      truncatedTetrahedron (T.ideal ((B.twoThreeMove hT).oldTet j)))
    {s : ℝ} (hs : 0 ≤ s) (hx hx') :
    T.homeo (Quot.mk _ ⟨(B.twoThreeMove hT).oldTet j,
        lineMap ![0, 1 / 3, 1 / 3, 1 / 3, 0] y s ∘ (B.twoThreeMove hT).oldLabel j, hx⟩) =
      (B.subdivide hT).homeo (Quot.mk _ ⟨(B.twoThreeMove hT).newTet k,
        lineMap ![1 / 2, 0, 0, 0, 1 / 2] y s ∘ (B.twoThreeMove hT).newLabel k, hx'⟩) :=
  congrArg T.homeo ((Homeomorph.eq_symm_apply _).2
    (TwoThree.spaceHomeomorph_cone (B.patternMove hT) hT j k y hj hk hy hs hx hx'))

end SpineCalculus.Bipyramid
