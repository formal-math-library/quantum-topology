import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryPathWord

/-!
# A path round one marked point turns round it

A path through the faces whose lift to the word covering has, up to sliding in the two boundary
sides, the ends of a short path in the boundary through one marked point crosses the sides of the
fan at this point: it turns to the same hand in every face.

## Main results

* `Canon.IdealTriangulation.CrossesAlong.forall_turns_of_fan`: the turns along a fan.
* `Canon.IdealTriangulation.IsBoundaryPathLift.exists_turns`: the turns round one marked point.
-/

noncomputable section

open Set Filter Relation
open scoped Topology

namespace Canon.IdealTriangulation

open TriangleGluing

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- A fan gives the sides crossed on turning through it, and a path that crosses these sides turns
in every face from a side to the side before it. -/
lemma exists_fan_turns {z : (Fin T.numFaces × Fin 3) × FreeGroup (Fin T.numEdges)}
    {l : Fin T.numFaces × Fin 3} {y : FreeGroup (Fin T.numEdges)}
    (h : ReflTransGen T.FanStep z (l, y)) :
    ∃ H, T.CrossesTo (fun _ => 1) (nextSide z.1) H l ∧ T.sidesWord H * z.2 = y ∧
      ∀ (γ : ℝ → S.carrier) (c : Fin T.numFaces × Fin 3 → ℕ) (a e : ℝ)
        (t : Fin T.numFaces × Fin 3), T.CrossesAlong γ c a (nextSide z.1) H e t → t = l →
        ∀ u ∈ Ioo a e, γ u ∉ T.skeleton →
          ∃ a' b' d, u ∈ Ioo a' b' ∧ T.TurnsAcross γ a' b' (nextSide d) d := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨[], .last rfl (nextSide_ne _) one_pos, ?_, fun γ c a e t hc ht u hu _ => ?_⟩
    · simp [sidesWord, ← FreeGroup.one_eq_mk]
    · subst ht
      cases hc with
      | last hr _ => exact ⟨a, e, _, hu, hr⟩
  | @head z w hzw _ ih =>
    obtain ⟨H, hto, hword, hturn⟩ := ih
    refine ⟨z.1 :: H,
      .cross (s' := nextSide w.1) rfl (nextSide_ne _) one_pos hzw.1.1 hzw.1.2 hto, ?_,
      fun γ c a e t hc ht u hu hus => ?_⟩
    · rw [T.sidesWord_cons, mul_assoc, ← hzw.2, hword]
    · cases hc with
      | @cross _ b _ _ _ s' _ _ hr _ he hne hrest =>
        obtain rfl : s' = nextSide w.1 := T.gluing.eq_of_side_eq he hzw.1.1 hne hzw.1.2
        rcases lt_trichotomy u b with hub | rfl | hub
        · exact ⟨a, b, _, ⟨hu.1, hub⟩, hr⟩
        · exact absurd (.inr (mem_iUnion.2 ⟨_, hr.right_mem⟩)) hus
        · exact hturn γ c b e t hrest ht u ⟨hub, hu.2⟩ hus

/-- **A path with the word of a fan turns through it**: in every face it runs from a side to the
side before it. -/
theorem CrossesAlong.forall_turns_of_fan {γ : ℝ → S.carrier}
    {c : Fin T.numFaces × Fin 3 → ℕ} {a e : ℝ} {r l : Fin T.numFaces × Fin 3}
    {H : List (Fin T.numFaces × Fin 3)} {x y : FreeGroup (Fin T.numEdges)}
    (hc : T.CrossesAlong γ c a (nextSide r) H e l) (hfan : ReflTransGen T.FanStep (r, x) (l, y))
    (hw : T.sidesWord H * x = y) {u : ℝ} (hu : u ∈ Ioo a e) (hus : γ u ∉ T.skeleton) :
    ∃ a' b' d, u ∈ Ioo a' b' ∧ T.TurnsAcross γ a' b' (nextSide d) d := by
  obtain ⟨H', hto, hw', hturn⟩ := exists_fan_turns hfan
  obtain rfl := hc.crossesTo.eq_of_sidesWord_eq hto (mul_right_cancel (hw.trans hw'.symm))
  exact hturn γ c a e l hc rfl u hu hus

section Lift

variable {A : Type*} {w : Fin T.numFaces → Fin 3 → Equiv.Perm A} [TopologicalSpace A]
  [DiscreteTopology A]

/-- On a convex set a map to the surface less the marked points lifts to a crossing covering,
through any point over one of its values. -/
lemma exists_lift_on_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hP : Convex ℝ P) {F : E → S.carrier} (hF : ContinuousOn F P)
    (hm : ∀ x ∈ P, F x ∉ S.marked) {x₀ : E} (hx₀ : x₀ ∈ P) {e : T.CrossingSpace w}
    (he : (T.crossingProj w e).1 = F x₀) :
    ∃ L : E → T.CrossingSpace w,
      ContinuousOn L P ∧ (∀ x ∈ P, (T.crossingProj w (L x)).1 = F x) ∧ L x₀ = e := by
  classical
  have := hP.contractibleSpace ⟨x₀, hx₀⟩
  have : LocallyPathConnectedSpace P := hP.locallyPathConnectedSpace
  let F₀ : C(P, S.punctured) := ⟨fun x => ⟨F x, hm x x.2⟩,
    Continuous.subtype_mk hF.domRestrict _⟩
  obtain ⟨L, ⟨hL₀, hL⟩, -⟩ := (T.isCoveringMap_crossingProj w).existsUnique_continuousMap_lifts
    F₀ ⟨x₀, hx₀⟩ e (Subtype.ext he)
  refine ⟨fun x => if h : x ∈ P then L ⟨x, h⟩ else e, ?_, fun x hx => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun q =>
      (dif_pos (c := (q : E) ∈ P) (t := fun h => L ⟨q, h⟩) (e := fun _ => e) q.2).symm
  · simp only [dif_pos hx]
    exact congrArg Subtype.val (congrFun hL ⟨x, hx⟩)
  · simp only [dif_pos hx₀]
    exact hL₀

/-- A lifted path in the boundary stays in one boundary side and on one sheet there. -/
lemma sheet_eq_of_mem_boundary {X : Type*} [TopologicalSpace X] {J : Set X}
    (hJ : IsPreconnected J) {L : X → T.CrossingSpace w} (hL : ContinuousOn L J)
    (hb : ∀ x ∈ J, (T.crossingProj w (L x)).1 ∈ S.boundary) {x y : X} (hx : x ∈ J) (hy : y ∈ J)
    {k : Fin T.numFaces × Fin 3} (hk : (T.edge (T.side k.1 k.2)).IsBoundary)
    (hin : (T.crossingProj w (L x)).1 ∈ (T.edge (T.side k.1 k.2)).inner) :
    (T.crossingProj w (L y)).1 ∈ (T.edge (T.side k.1 k.2)).inner ∧
      T.sheet w (.inr (T.side k.1 k.2)) (L x) = T.sheet w (.inr (T.side k.1 k.2)) (L y) := by
  have hc : ContinuousOn (fun z => (T.crossingProj w (L z)).1) J :=
    (continuous_subtype_val.comp (T.isCoveringMap_crossingProj w).continuous).comp_continuousOn hL
  obtain ⟨k', hk', hsub⟩ := T.exists_boundarySide (Set.Nonempty.image _ ⟨x, hx⟩) (hJ.image _ hc)
    (image_subset_iff.2 hb) (forall_mem_image.2 fun z _ => (T.crossingProj w (L z)).2)
  obtain rfl := T.eq_of_isBoundarySide hk hin (hsub (mem_image_of_mem _ hx))
  exact ⟨hsub (mem_image_of_mem _ hy), T.sheet_eq_of_isPreconnected (c := .inr _) w hJ hL
    (fun z hz => show (T.crossingProj w (L z)).1 ∈ T.edgeStar _ from
      .inl (hsub (mem_image_of_mem _ hz))) hx hy⟩

end Lift

namespace IsBoundaryPathLift

variable [TopologicalSpace (FreeGroup (Fin T.numEdges))]
  [DiscreteTopology (FreeGroup (Fin T.numEdges))] {g : ℝ → S.carrier}
  {G : ℝ → T.CrossingSpace T.freeSheets} {γ : ℝ → S.carrier} {p : ℝ}
  {Γ : ℝ → T.CrossingSpace T.freeSheets} {c : Fin T.numFaces × Fin 3 → ℕ}
  {s t : Fin T.numFaces × Fin 3} {H : List (Fin T.numFaces × Fin 3)}

/-- When the only marked point of a boundary path is passed in the direction of the path, an arc
that runs like the path from its last point to its first turns to the side before in each face. -/
lemma turns_of_good (hB : T.IsBoundaryPathLift g G) (hp : p ∈ Icc (-1 : ℝ) 1)
    (hpm : g p ∈ S.marked) (huniq : ∀ x ∈ Icc (-1 : ℝ) 1, g x ∈ S.marked → x = p)
    (hgood : Good g T p) (hc : T.CrossesAlong γ c 0 s H 1 t) (hΓ : ContinuousOn Γ (Icc 0 1))
    (hΓp : ∀ u ∈ Icc (0 : ℝ) 1, (T.crossingProj T.freeSheets (Γ u)).1 = γ u)
    (h₀ : ∀ k : Fin T.numFaces × Fin 3, (T.edge (T.side k.1 k.2)).IsBoundary →
      g 1 ∈ (T.edge (T.side k.1 k.2)).inner → γ 0 ∈ (T.edge (T.side k.1 k.2)).inner ∧
        T.sheet T.freeSheets (.inr (T.side k.1 k.2)) (G 1) =
          T.sheet T.freeSheets (.inr (T.side k.1 k.2)) (Γ 0))
    (h₁ : ∀ k : Fin T.numFaces × Fin 3, (T.edge (T.side k.1 k.2)).IsBoundary →
      g (-1) ∈ (T.edge (T.side k.1 k.2)).inner → γ 1 ∈ (T.edge (T.side k.1 k.2)).inner ∧
        T.sheet T.freeSheets (.inr (T.side k.1 k.2)) (G (-1)) =
          T.sheet T.freeSheets (.inr (T.side k.1 k.2)) (Γ 1))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hus : γ u ∉ T.skeleton) :
    ∃ a b d, u ∈ Ioo a b ∧ T.TurnsAcross γ a b (nextSide d) d := by
  obtain ⟨h, h', n, n', ε, hε, hεl, hεr, -, hb, hb', hh, hh', htl, -, hor⟩ := hB.exists_tails hp hpm
  obtain ⟨k, hk, htk⟩ := hgood
  obtain ⟨rfl, e⟩ := htl.unique htk hb
  obtain ⟨-, -, hfan⟩ := hor.resolve_right
    fun h => (show ∀ j : Fin 3, j + 1 ≠ j by decide) _ (e.trans h.1)
  obtain ⟨hp₁, hp₂⟩ := hB.mem_Ioo_of_marked hp hpm
  obtain ⟨x, hx⟩ : (Ioo (p - ε) p).Nonempty := nonempty_Ioo.2 (by linarith)
  obtain ⟨y, hy⟩ : (Ioo p (p + ε)).Nonempty := nonempty_Ioo.2 (by linarith)
  have hxI : x ∈ Ico (-1 : ℝ) p := ⟨hεl.trans hx.1.le, hx.2⟩
  have hyI : y ∈ Ioc p 1 := ⟨hy.1, hy.2.le.trans hεr⟩
  -- the sheets are constant on both parts of the path
  obtain ⟨l, hl, hlmem, hlc⟩ := hB.exists_side isPreconnected_Ico (nonempty_Ico.2 hp₁)
    (fun z hz => ⟨hz.1, hz.2.le.trans hp.2⟩)
    fun z hz hzm => hz.2.ne (huniq z ⟨hz.1, hz.2.le.trans hp.2⟩ hzm)
  obtain rfl := T.eq_of_isBoundarySide hb (hh hx) (hlmem hxI)
  obtain ⟨r, hr, hrmem, hrc⟩ := hB.exists_side isPreconnected_Ioc (nonempty_Ioc.2 hp₂)
    (fun z hz => ⟨hp.1.trans hz.1.le, hz.2⟩)
    fun z hz hzm => hz.1.ne' (huniq z ⟨hp.1.trans hz.1.le, hz.2⟩ hzm)
  obtain rfl := T.eq_of_isBoundarySide hb' (hh' hy) (hrmem hyI)
  obtain ⟨hs₀, he₀⟩ := h₀ _ hr (hrmem (right_mem_Ioc.2 hp₂))
  obtain ⟨ht₁, he₁⟩ := h₁ _ hl (hlmem (left_mem_Ico.2 hp₁))
  obtain ⟨hs, ht⟩ := hc.ends_mem
  obtain rfl := T.eq_of_isBoundarySide hr hs₀ hs
  obtain rfl := T.eq_of_isBoundarySide hl ht₁ ht
  have hsheet := CrossesAlong.sheet_eq T hc hΓ hΓp
  rw [T.sideWeight_of_isBoundary hr, T.sideWeight_of_isBoundary hl, inv_one, one_mul, one_mul,
    ← he₀, ← he₁, hlc _ (left_mem_Ico.2 hp₁) _ hxI,
    hrc _ (right_mem_Ioc.2 hp₂) _ hyI] at hsheet
  exact CrossesAlong.forall_turns_of_fan (r := prevSide s) (by rwa [nextSide_prevSide])
    (hfan x hx y hy) hsheet.symm hu hus

/-- **An arc that runs like a boundary path through one marked point turns round it**: to the same
hand in every face. -/
theorem exists_turns (hB : T.IsBoundaryPathLift g G) (hp : p ∈ Icc (-1 : ℝ) 1)
    (hpm : g p ∈ S.marked) (huniq : ∀ x ∈ Icc (-1 : ℝ) 1, g x ∈ S.marked → x = p)
    (hc : T.CrossesAlong γ c 0 s H 1 t) (hΓ : ContinuousOn Γ (Icc 0 1))
    (hΓp : ∀ u ∈ Icc (0 : ℝ) 1, (T.crossingProj T.freeSheets (Γ u)).1 = γ u)
    (h₀ : ∀ k : Fin T.numFaces × Fin 3, (T.edge (T.side k.1 k.2)).IsBoundary →
      g (-1) ∈ (T.edge (T.side k.1 k.2)).inner → γ 0 ∈ (T.edge (T.side k.1 k.2)).inner ∧
        T.sheet T.freeSheets (.inr (T.side k.1 k.2)) (G (-1)) =
          T.sheet T.freeSheets (.inr (T.side k.1 k.2)) (Γ 0))
    (h₁ : ∀ k : Fin T.numFaces × Fin 3, (T.edge (T.side k.1 k.2)).IsBoundary →
      g 1 ∈ (T.edge (T.side k.1 k.2)).inner → γ 1 ∈ (T.edge (T.side k.1 k.2)).inner ∧
        T.sheet T.freeSheets (.inr (T.side k.1 k.2)) (G 1) =
          T.sheet T.freeSheets (.inr (T.side k.1 k.2)) (Γ 1)) :
    ∃ back : Bool, ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ T.skeleton → ∃ a b d, u ∈ Ioo a b ∧
      T.TurnsAcross γ a b (if back then d else nextSide d) (if back then nextSide d else d) := by
  by_cases hgood : Good g T p
  · obtain ⟨H', hc'⟩ := hc.reverse
    rw [sub_self, sub_zero] at hc'
    have hm : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) :=
      fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ⟨true, fun u hu hus => ?_⟩
    obtain ⟨a, b, d, hd, hturn⟩ := hB.turns_of_good hp hpm huniq hgood hc'
      (hΓ.comp (by fun_prop) hm : ContinuousOn (fun u => Γ (1 - u)) _) (fun u hu => hΓp _ (hm hu))
      (by simpa using h₁) (by simpa using h₀) (u := 1 - u)
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by simpa using hus)
    refine ⟨1 - b, 1 - a, d, ⟨by linarith [hd.2], by linarith [hd.1]⟩, ?_⟩
    simpa using hturn.reverse
  · have hneg : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → -x ∈ Icc (-1 : ℝ) 1 := fun hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hgood' : Good (fun x => g (-x)) T (-p) := by
      obtain ⟨h, h', n, n', ε, -, -, -, -, hb, hb', -, -, ht, ht', hor⟩ := hB.exists_tails hp hpm
      rcases hor with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact absurd ⟨h, hb, ht⟩ hgood
      · refine ⟨h', hb', fun δ hδ => ?_⟩
        exact (tendsto_nhdsWithin_iff.2
          ⟨((continuous_neg.tendsto' (-p) p (neg_neg p)).mono_left nhdsWithin_le_nhds),
          eventually_mem_nhdsWithin.mono fun x (hx : x < -p) => show p < -x by linarith⟩).eventually
          (ht' δ hδ)
    refine ⟨false, fun u hu hus => ?_⟩
    exact hB.comp_neg.turns_of_good (hneg hp) (by simpa using hpm)
      (fun x hx hxm => by linarith [huniq _ (hneg hx) hxm]) hgood' hc hΓ hΓp (by simpa using h₀)
      (by simpa using h₁) hu hus

end IsBoundaryPathLift

end Canon.IdealTriangulation

end
