/-
The cocycles of the lakes of the first stage are changed to vanish on the short edges.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeLoop
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.CornerValue
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.ExteriorData
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.FaceCocycle
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.Invariants
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.LongDarts

/-!
# Lake cocycles of the first stage on the short edges

A cocycle on the lakes of the first stage is changed at the vertices until it is zero across the
strips and then, as the links of the vertices have trivial cocycles, until it is zero on the short
edges about the triangles.

## Main definitions

* `Stage.HasLinkPotentials`: cocycles on the links of the vertices are changes at their vertices.

## Main results

* `IsStageData.exists_zero_back`.
* `IsStageData.exists_zero_short`.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function TruncatedTetrahedron PatternedComplex Stage

namespace Stage

variable {V : Type*} {n : ℕ}

/-- Values on the pairs of other vertices in the tetrahedra at a vertex that add up round each
triangle of its link are changes of values at these vertices. -/
def HasLinkPotentials (v : Fin n → Fin 4 → V) : Prop :=
  ∀ (a : V) (φ : V → V → ZMod 2),
    (∀ i k, v i k = a → ∀ x, x ≠ k → ∀ y, y ≠ k → ∀ z, z ≠ k →
      φ (v i x) (v i y) + φ (v i y) (v i z) = φ (v i x) (v i z)) →
    ∃ G : V → ZMod 2, ∀ i k, v i k = a → ∀ x, x ≠ k → ∀ y, y ≠ k →
      φ (v i x) (v i y) = G (v i x) + G (v i y)

end Stage

/-- Changes at the vertices keep a cocycle of the lakes. -/
theorem PatternedComplex.IsLakeCocycle.add_vertexValues {C : PatternedComplex}
    {z g : Fin C.size → ZMod 2} (hz : C.IsLakeCocycle z)
    (hg : ∀ d e, C.vertexSetoid d e → g e = g d) :
    C.IsLakeCocycle fun d => z d + (g d + g (C.next d)) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · have hne : C.kind d ≠ .glued := by simp [hd]
    have h₁ := hg _ _ (vertexSetoid_next_boundaryMate (C := C) hne)
    have h₂ := hg _ _ (vertexSetoid_next_boundaryMate (C := C) (kind_boundaryMate_ne hne))
    rw [boundaryMate_boundaryMate] at h₂
    rw [hz.mate d hd, h₁, h₂, add_comm (g d)]
  · rw [Finset.sum_add_distrib, hz.rim d hd, Finset.sum_add_distrib,
      Finset.sum_equiv C.next (t := C.regionDarts d) (g := g)
        (f := fun e => g (C.next e)) (fun e => by simp [SameRegion, -next_apply]) (fun e _ => rfl),
      CharTwo.add_self_eq_zero, add_zero]

namespace IsStageData

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

omit [DecidableEq V] in
/-- The far end at the end of the next dart along an old rim. -/
theorem farVertex_rim (d : Fin (n * 36)) :
    farVertex v (turn n (reverse n d)) = farVertex v (reverse n d) :=
  (ends_turn (reverse n d)).2

/-- Iterated rim steps in coordinates. -/
theorem dartEquiv_rim_iterate (k : ℕ) (d : Fin (n * 36)) :
    dartEquiv n ((fun e => turn n (reverse n e))^[k] d) =
      ((dartEquiv n d).1,
        (fun y => TruncatedTetrahedron.rot (TruncatedTetrahedron.flip y))^[k]
          (dartEquiv n d).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', dartEquiv_lift, dartEquiv_lift, ih]

/-- A sum round the rim of an old dart, when the back sides of the strips count nothing. -/
theorem sum_regionDarts_oldDart (Z : Fin h.start.size → ZMod 2)
    (hZ : ∀ b, Z (truncEquiv (C := stage v h) (boundaryBridge v) (.back b)) = 0)
    (d : Fin (n * 36)) (m : ℕ) (hm : 0 < m)
    (hper : (fun y => TruncatedTetrahedron.rot (TruncatedTetrahedron.flip y))^[m]
      (dartEquiv n d).2 = (dartEquiv n d).2)
    (hinj : ∀ i < m, ∀ j < m,
      (fun y => TruncatedTetrahedron.rot (TruncatedTetrahedron.flip y))^[i] (dartEquiv n d).2 =
        (fun y => TruncatedTetrahedron.rot (TruncatedTetrahedron.flip y))^[j] (dartEquiv n d).2 →
      i = j) :
    ∑ e ∈ h.start.regionDarts (h.oldDart d), Z e =
      ∑ k ∈ Finset.range m, Z (h.oldDart ((fun e => turn n (reverse n e))^[k] d)) := by
  set N := fun e => turn n (reverse n e) with hN
  have hstep : ∀ k, h.start.SameRegion (h.oldDart d) (h.oldDart (N^[k] d)) := by
    intro k
    induction k with
    | zero => exact Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [iterate_succ_apply']
      exact ih.trans (h.sameRegion_oldDart_next _)
  have hmd : N^[m] d = d := (dartEquiv n).injective (by
    rw [dartEquiv_rim_iterate, hper])
  rw [← Finset.sum_image (g := fun k => h.oldDart (N^[k] d)) (f := Z) fun i hi j hj e =>
    hinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) (by
      have := congrArg (dartEquiv n) (TruncDart.old.inj ((truncEquiv _).injective e))
      rw [dartEquiv_rim_iterate, dartEquiv_rim_iterate] at this
      exact congrArg Prod.snd this)]
  refine (Finset.sum_subset (fun e he => ?_) fun e he hne => ?_).symm
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
    exact mem_regionDarts.2 (hstep k)
  · obtain ⟨j, rfl⟩ := (mem_regionDarts.1 he).exists_nat_pow_eq
    suffices key : ∀ j, (∃ k, (h.start.next ^ j) (h.oldDart d) = h.oldDart (N^[k] d)) ∨
        ∃ b k, (h.start.next ^ j) (h.oldDart d) =
            truncEquiv (C := stage v h) (boundaryBridge v) (.back b) ∧
          turn n (turn n b.1) = N^[k] d by
      rcases key j with ⟨k, hk⟩ | ⟨b, -, hb, -⟩
      · refine absurd (Finset.mem_image.2 ⟨k % m, Finset.mem_range.2 (Nat.mod_lt _ hm), ?_⟩) hne
        rw [hk]
        exact congrArg h.oldDart (IsPeriodicPt.iterate_mod_apply hmd k)
      · rw [hb, hZ]
    intro j
    induction j with
    | zero => exact Or.inl ⟨0, rfl⟩
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with ⟨k, hk⟩ | ⟨b, k, hb, hbk⟩
      · rw [hk, show h.start.next (h.oldDart (N^[k] d)) = truncEquiv (C := stage v h)
          (boundaryBridge v) (truncNext (isTruncatable_boundaryBridge h) (.old (N^[k] d))) from
          truncate_next _ _]
        by_cases hb : boundaryBridge v (turn n (N (N^[k] d))) = true
        · refine Or.inr ⟨⟨turn n (N (N^[k] d)), hb⟩, k + 1, ?_, ?_⟩
          · exact congrArg _ (dif_pos hb)
          · rw [turn_turn_turn, iterate_succ_apply']
        · refine Or.inl ⟨k + 1, ?_⟩
          rw [iterate_succ_apply']
          exact congrArg _ (dif_neg hb)
      · refine Or.inl ⟨k, ?_⟩
        rw [hb, show h.start.next (truncEquiv (C := stage v h) (boundaryBridge v) (.back b)) =
          truncEquiv (C := stage v h) (boundaryBridge v)
            (truncNext (isTruncatable_boundaryBridge h) (.back b)) from truncate_next _ _, ← hbk]
        rfl

/-- The back side of a strip is a lake, and its mate is the other side of the cut. -/
theorem boundaryMate_back (b : {d : Fin (stage v h).size // boundaryBridge v d = true}) :
    h.start.kind (truncEquiv (C := stage v h) (boundaryBridge v) (.back b)) = .lake ∧
      h.start.boundaryMate (truncEquiv (C := stage v h) (boundaryBridge v) (.back b)) =
        truncEquiv (C := stage v h) (boundaryBridge v) (.across b) := by
  obtain ⟨e, he⟩ := b
  have hk : h.start.kind (truncEquiv (C := stage v h) (boundaryBridge v) (.back ⟨e, he⟩)) =
      .lake := by
    rw [show h.start.kind (truncEquiv _ _) = _ from truncate_kind _ _]
    exact kindOf_third_of_boundaryBridge h he
  have hf : h.start.flip (truncEquiv (C := stage v h) (boundaryBridge v) (.back ⟨e, he⟩)) =
      truncEquiv (C := stage v h) (boundaryBridge v) (.across ⟨e, he⟩) := truncate_flip _ _
  refine ⟨hk, ?_⟩
  exact (boundaryMate_eq_flip (by rw [hk]; simp) (by
    rw [hf, show h.start.kind (truncEquiv _ _) = _ from truncate_kind _ _]; simp [truncKind])).trans
    hf

/-- **Cocycles of the lakes are changed at the vertices to vanish across the strips.** -/
theorem exists_zero_back (hopen : h.HasOpenEdges) (z : Fin h.start.size → ZMod 2) :
    ∃ g : Fin h.start.size → ZMod 2, (∀ d e, h.start.vertexSetoid d e → g e = g d) ∧
      ∀ b, let u := truncEquiv (C := stage v h) (boundaryBridge v) (.back b)
        z u + (g u + g (h.start.next u)) = 0 := by
  classical
  let β : Fin (n * 36) → ZMod 2 := fun d => if hb : boundaryBridge v d = true then
    z (truncEquiv (C := stage v h) (boundaryBridge v) (.back ⟨d, hb⟩)) else 0
  have hβ : ∀ d, boundaryBridge v d = false → β d = 0 := fun d hd => dif_neg (by simp [hd])
  obtain ⟨φ, hφ⟩ := exists_orbit_potential (fun e => reverse n (gluePerm h e))
    (fun d => ¬ (IsLong n d ∧ OnBoundaryEdge v (dartEquiv n d) ∧
      kindOf v (dartEquiv n d) = .glued))
    (fun d => Multiplicative.ofAdd (β (reverse n (gluePerm h d)))) (fun _ => 1) fun x hx => by
      obtain ⟨hl, hb, -⟩ := not_not.1 (hx 0)
      obtain ⟨k, hk⟩ := hopen x hl hb
      exact absurd (not_not.1 (hx k)).2.2 hk
  let φ' : Fin (n * 36) → ZMod 2 := fun d =>
    if OnBoundaryEdge v (dartEquiv n d) then Multiplicative.toAdd (φ d) else 0
  have hφ' : ∀ d, IsLong n d → kindOf v (dartEquiv n d) = .glued →
      φ' d = φ' (reverse n (gluePerm h d)) + β (reverse n (gluePerm h d)) := by
    intro d hl hk
    have hb : OnBoundaryEdge v (dartEquiv n (reverse n (gluePerm h d))) ↔
        OnBoundaryEdge v (dartEquiv n d) :=
      (h.onBoundaryEdge_reverse (h.isLong_gluePerm hk hl)).1.trans
        ((h.onBoundaryEdge_reverse hl).2 hk)
    simp only [φ', hb]
    by_cases ho : OnBoundaryEdge v (dartEquiv n d)
    · rw [if_pos ho, if_pos ho, hφ d (not_not.2 ⟨hl, ho, hk⟩), toAdd_mul, toAdd_ofAdd, add_comm]
    · rw [if_neg ho, if_neg ho, hβ _ (Bool.eq_false_iff.2 fun hbb => ho (hb.1 ?_)), add_zero]
      simp only [boundaryBridge, decide_eq_true_eq] at hbb
      exact hbb.2.2
  refine ⟨h.cornerValue φ' β, fun d e he => h.cornerValue_eq_of_vertexSetoid hβ hφ' he,
    fun b => ?_⟩
  obtain ⟨e, he⟩ := b
  revert e
  show ∀ (e : Fin (n * 36)) (he : boundaryBridge v e = true), _
  intro e he
  show z _ + (h.cornerValue φ' β _ + h.cornerValue φ' β (h.start.next _)) = 0
  rw [show h.start.next (truncEquiv (C := stage v h) (boundaryBridge v) (.back ⟨e, he⟩)) =
    h.oldDart (turn n (turn n e)) from truncate_next _ _, cornerValue_oldDart,
    (oldValue_of_long (h.isLong_of_boundaryBridge he)).2.2]
  simp only [cornerValue, symm_apply_apply]
  show z _ + (φ' e + β e + φ' e) = 0
  rw [show β e = z _ from dif_pos he]
  exact (by decide : ∀ a c : ZMod 2, a + (c + a + c) = 0) _ _

include h in
/-- A dart round a triangle is known by its tetrahedron, its vertex and the two far ends. -/
theorem eq_of_triangleDart {d d' : Fin (n * 36)} {a : V} {s : Finset V}
    (hr : region (dartEquiv n d).2 = .triangle (dartEquiv n d).2.1)
    (hr' : region (dartEquiv n d').2 = .triangle (dartEquiv n d').2.1)
    (ha : tailVertex v d = a) (ha' : tailVertex v d' = a)
    (hs : {farVertex v d, farVertex v (reverse n d)} = s)
    (hs' : {farVertex v d', farVertex v (reverse n d')} = s)
    (hc : (dartEquiv n d').1 = (dartEquiv n d).1) : d' = d := by
  refine (dartEquiv n).injective (Prod.ext hc (triangle_unique _ _ ⟨hr', hr, ?_⟩ ?_))
  · rw [← ha] at ha'
    simp only [tailVertex, oldVertex, hc] at ha'
    exact h.injective _ ha'
  · rw [← hs] at hs'
    simp only [farVertex, dartEquiv_lift, hc] at hs'
    set X := (dartEquiv n d).2
    set Y := (dartEquiv n d').2
    obtain ⟨-, -, -, -, hne⟩ := triangle_rim X _ hr
    obtain ⟨-, -, -, -, hne'⟩ := triangle_rim Y _ hr'
    have m₁ : v (dartEquiv n d).1 (farEnd Y) ∈ ({v (dartEquiv n d).1 (farEnd X),
        v (dartEquiv n d).1 (farEnd (TruncatedTetrahedron.flip X))} : Finset V) :=
      hs' ▸ Finset.mem_insert_self _ _
    have m₂ : v (dartEquiv n d).1 (farEnd (TruncatedTetrahedron.flip Y)) ∈
        ({v (dartEquiv n d).1 (farEnd X),
          v (dartEquiv n d).1 (farEnd (TruncatedTetrahedron.flip X))} : Finset V) :=
      hs' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, (h.injective _).eq_iff] at m₁ m₂
    rcases m₁ with e₁ | e₁ <;> rcases m₂ with e₂ | e₂
    · exact absurd (e₁.trans e₂.symm) hne'
    · exact Or.inl ⟨e₁, e₂⟩
    · exact Or.inr ⟨e₁, e₂⟩
    · exact absurd (e₁.trans e₂.symm) hne'

include h in
/-- A dart of a triangle next to a hexagon spans with its far ends the face of the hexagon. -/
theorem faceSet_eq_of_triangleDart {e : Fin (n * 36)} {c : Fin 4}
    (hc : region (TruncatedTetrahedron.flip (dartEquiv n e).2) = .hexagon c)
    (he : region (dartEquiv n e).2 = .triangle (dartEquiv n e).2.1) :
    insert (tailVertex v e) {farVertex v e, farVertex v (reverse n e)} =
      faceSet v ((dartEquiv n e).1, c) := by
  obtain ⟨hne₁, hne₂, -⟩ := ne_of_region_eq_hexagon _ _ hc
  obtain ⟨-, hfst, hf₁, hf₂, hf₃⟩ := triangle_rim _ _ he
  rw [hfst] at hne₁
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, tailVertex, oldVertex,
      farVertex, dartEquiv_lift, faceSet]
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hne₁, Finset.mem_univ _⟩),
      Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩),
      Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hne₂, Finset.mem_univ _⟩)⟩
    exact farEnd_ne_of_short _ c hc he
  · rw [faceSet, Finset.card_image_of_injective _ (h.injective _),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_insert_of_notMem,
      Finset.card_pair]
    · simp
    · simp only [farVertex, dartEquiv_lift]
      exact fun e' => hf₃ (h.injective _ e')
    · simp only [Finset.mem_insert, Finset.mem_singleton, tailVertex, oldVertex, farVertex,
        dartEquiv_lift, (h.injective _).eq_iff, not_or]
      exact ⟨hf₁.symm, hf₂.symm⟩

/-- **A lake cocycle has one value at a side of a lake triangle**, seen from all tetrahedra. -/
theorem value_eq_of_triangleDart {z : Fin h.start.size → ZMod 2} (hz : h.start.IsLakeCocycle z)
    {d d' : Fin (n * 36)} {a : V} {s : Finset V}
    (hr : region (dartEquiv n d).2 = .triangle (dartEquiv n d).2.1)
    (hr' : region (dartEquiv n d').2 = .triangle (dartEquiv n d').2.1)
    (ha : OnBoundary v a) (hta : tailVertex v d = a) (hta' : tailVertex v d' = a)
    (hs : {farVertex v d, farVertex v (reverse n d)} = s)
    (hs' : {farVertex v d', farVertex v (reverse n d')} = s) :
    z (h.oldDart d') = z (h.oldDart d) := by
  by_cases hc : (dartEquiv n d').1 = (dartEquiv n d).1
  · rw [h.eq_of_triangleDart hr hr' hta hta' hs hs' hc]
  have hk : h.start.kind (h.oldDart d) = .lake := by
    rw [kind_oldDart]
    simp only [kindOf, hr]
    exact if_pos (show OnBoundary v (tailVertex v d) from hta.symm ▸ ha)
  set i := (dartEquiv n d).1
  set X := (dartEquiv n d).2 with hX
  obtain ⟨hshort, hfst, hf₁, hf₂, -⟩ := triangle_rim X _ hr
  obtain ⟨hshort', hfst', -, -, -⟩ := triangle_rim _ _ hr'
  obtain ⟨b, hb, hba⟩ := hexagon_of_flip_triangle (TruncatedTetrahedron.flip X) X.1 (by
    rw [show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip X) = X from flipFun_flipFun _]
    exact hr)
  obtain ⟨b', hb', -⟩ := hexagon_of_flip_triangle
    (TruncatedTetrahedron.flip (dartEquiv n d').2) (dartEquiv n d').2.1 (by
    rw [show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip _) = _ from flipFun_flipFun _]
    exact hr')
  have hm : Matched v (i, b) ((dartEquiv n d').1, b') :=
    ⟨hc, by rw [← h.faceSet_eq_of_triangleDart hb' hr', ← h.faceSet_eq_of_triangleDart hb hr,
      hta, hta', hs, hs']⟩
  set y := reverse n d with hy
  have hyd : dartEquiv n y = (i, TruncatedTetrahedron.flip X) := dartEquiv_lift _ _
  obtain ⟨hyk, hyg, hgr⟩ := glueFun_of_matched h (d := dartEquiv n y) (a := b)
    (q := ((dartEquiv n d').1, b')) (by rw [hyd]; exact hb) (by rw [hyd]; exact hm)
  have hyl : ¬ IsLong n y := fun hl => hshort (by
    have := isLong_reverse hl
    rwa [hy, reverse_reverse] at this)
  have hgl : ¬ IsLong n (gluePerm h y) := fun hl => hyl (by
    have := h.isLong_gluePerm (((stage v h).kind_glue y).trans hyk) hl
    exact (show gluePerm h (gluePerm h y) = y from (stage v h).glue_glue y) ▸ this)
  have hnb : ∀ e, ¬ IsLong n e → boundaryBridge v e = false := fun e he =>
    Bool.eq_false_iff.2 fun hb => he (h.isLong_of_boundaryBridge hb)
  have hflip : h.start.flip (h.oldDart d) = h.oldDart y :=
    h.flip_oldDart (hnb d hshort)
  have hmate : h.start.boundaryMate (h.oldDart d) = h.oldDart (reverse n (gluePerm h y)) := by
    rw [h.hasSteadyBridges_start.boundaryMate_eq_flip_glue_flip (by rw [hk]; simp)
      (by rw [hflip, kind_oldDart]; exact hyk), hflip, glue_oldDart, h.flip_oldDart (hnb _ hgl)]
  rw [← hz.mate _ hk, hmate]
  congr 2
  -- the mate is the dart of the other tetrahedron
  suffices key : (region (dartEquiv n (reverse n (gluePerm h y))).2 =
        .triangle (dartEquiv n (reverse n (gluePerm h y))).2.1 ∧ OnBoundary v a ∧
      tailVertex v (reverse n (gluePerm h y)) = a ∧ {farVertex v (reverse n (gluePerm h y)),
        farVertex v (reverse n (reverse n (gluePerm h y)))} = s) ∧
      (dartEquiv n d').1 = (dartEquiv n (reverse n (gluePerm h y))).1 from
    h.eq_of_triangleDart key.1.1 hr' key.1.2.2.1 hta' key.1.2.2.2 hs' key.2
  refine ⟨?_, ?_⟩
  · obtain ⟨-, hy₂⟩ := long_glueFun h hyk
    have hgt : tailVertex v (gluePerm h y) = a := by
      simp only [tailVertex, oldVertex, dartEquiv_gluePerm]
      rw [hy₂ fun e => hyl e, hyd, ← hta]
      exact congrArg (v i) hfst
    obtain ⟨hy₃, hy₄, -⟩ := ne_of_region_eq_hexagon _ _ hb
    obtain ⟨g₁, g₂, -⟩ := ends_mapDart (matchPerm h hm) X
    obtain ⟨g₃, g₄, -⟩ :=
      ends_mapDart (matchPerm h hm) (TruncatedTetrahedron.flip (TruncatedTetrahedron.flip X))
    have hD : dartEquiv n (gluePerm h y) =
        ((dartEquiv n d').1, mapDart (matchPerm h hm) X) := by
      rw [dartEquiv_gluePerm, hyg]
      simp only [hyd, show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip X) = X from
        flipFun_flipFun _]
    have hD' : dartEquiv n (reverse n (gluePerm h y)) =
        ((dartEquiv n d').1, mapDart (matchPerm h hm) (TruncatedTetrahedron.flip X)) := by
      rw [dartEquiv_lift, hD, mapDart_flip]
    have hX₂ : farEnd X ≠ b := farEnd_ne_of_short _ b hb hr
    refine ⟨?_, ha, ?_, ?_⟩
    · rw [hD', region_mapDart _ (sign_matchPerm h hm), hr]
      refine congrArg Region.triangle ?_
      rw [(ends_mapDart _ _).1, hfst]
    · rw [← hgt]
      simp only [tailVertex, oldVertex, hD', hD, g₁, (ends_mapDart _ _).1, hfst]
    · rw [← hs, Finset.pair_comm]
      simp only [farVertex, dartEquiv_lift, hD', ← mapDart_flip, (ends_mapDart _ _).2.1,
        show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip X) = X from flipFun_flipFun _]
      rw [show v _ (matchPerm h hm (farEnd X)) = v i (farEnd X) from (matchFun_spec h hm hX₂).2,
        show v _ (matchPerm h hm (farEnd (TruncatedTetrahedron.flip X))) =
          v i (farEnd (TruncatedTetrahedron.flip X)) from (matchFun_spec h hm hy₄).2]
      rw [hyd]
  · rw [dartEquiv_lift, dartEquiv_gluePerm, hyg]

/-- Values at the darts round the lake triangles, read at the far ends of their edges, add up to
nothing round each triangle. -/
theorem linkValue_add {z : Fin h.start.size → ZMod 2} (hz : h.start.IsLakeCocycle z)
    (hback : ∀ b, z (truncEquiv (C := stage v h) (boundaryBridge v) (.back b)) = 0)
    {φ : V → V → V → ZMod 2}
    (hφd : ∀ d a (s : Finset V),
      (region (dartEquiv n d).2 = .triangle (dartEquiv n d).2.1 ∧ OnBoundary v a ∧
        tailVertex v d = a ∧ {farVertex v d, farVertex v (reverse n d)} = s) →
        ∀ u w, s = {u, w} → φ a u w = z (h.oldDart d))
    (hφs : ∀ a u w, φ a u w = φ a w u) (hφ0 : ∀ a u, φ a u u = 0)
    (hno : ∀ a, ¬ OnBoundary v a → ∀ u w, φ a u w = 0)
    {a : V} {i : Fin n} {k : Fin 4} (hk : v i k = a) {x : Fin 4} (hx : x ≠ k) {y : Fin 4}
    (hy : y ≠ k) {w : Fin 4} (hw : w ≠ k) :
    φ a (v i x) (v i y) + φ a (v i y) (v i w) = φ a (v i x) (v i w) := by
  classical
  let T : Fin (n * 36) → V → Finset V → Prop := fun d a s =>
    region (dartEquiv n d).2 = .triangle (dartEquiv n d).2.1 ∧ OnBoundary v a ∧
      tailVertex v d = a ∧ {farVertex v d, farVertex v (reverse n d)} = s
  have hlake : ∀ {d a s}, T d a s → h.start.kind (h.oldDart d) = .lake := by
    rintro d a s ⟨hr, ha, rfl, -⟩
    rw [kind_oldDart]
    simp only [kindOf, hr]
    exact if_pos ha
  rcases eq_or_ne x y with rfl | hxy
  · rw [hφ0, zero_add]
  rcases eq_or_ne y w with rfl | hyw
  · rw [hφ0, add_zero]
  rcases eq_or_ne x w with rfl | hxw
  · rw [hφs a (v i y), CharTwo.add_self_eq_zero, hφ0]
  by_cases hb : OnBoundary v a
  swap
  · simp [hno _ hb]
  obtain ⟨X, hX, hends⟩ := exists_triangle_ends k x y w
    (by simp [hx.symm, hy.symm, hw.symm, hxy, hyw, hxw])
  have hX1 : X.1 = k := fst_eq_of_region_eq_triangle _ _ hX
  obtain ⟨hper, hinj⟩ := triangle_cycle X k hX
  set d := (dartEquiv n).symm (i, X) with hd
  have hdd : dartEquiv n d = (i, X) := apply_symm_apply _ _
  have hT : ∀ j, T ((fun e => turn n (reverse n e))^[j] d) a
      {farVertex v ((fun e => turn n (reverse n e))^[j] d),
        farVertex v (reverse n ((fun e => turn n (reverse n e))^[j] d))} := by
    intro j
    have hrj : ∀ j, region ((fun y => TruncatedTetrahedron.rot
        (TruncatedTetrahedron.flip y))^[j] X) = .triangle k := by
      intro j
      induction j with
      | zero => exact hX
      | succ j ih => rw [iterate_succ_apply', region_rot_flip, ih]
    have h1 := fst_eq_of_region_eq_triangle _ _ (hrj j)
    refine ⟨?_, hb, ?_, rfl⟩
    · rw [dartEquiv_rim_iterate, hdd, hrj, h1]
    · simp only [tailVertex, oldVertex, dartEquiv_rim_iterate, hdd, h1, hk]
  have hlk : kindOf v (dartEquiv n d) = .lake := by
    have := hlake (hT 0)
    rwa [kind_oldDart] at this
  have hrim := hz.rim _ ((h.kind_oldDart d).trans hlk)
  rw [h.sum_regionDarts_oldDart z hback d 3 (by norm_num) (by rw [hdd]; exact hper)
    (by rw [hdd]; exact hinj)] at hrim
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iterate_zero, id_eq,
    iterate_succ, comp_apply] at hrim
  have hv₀ : ∀ j, φ a (farVertex v ((fun e => turn n (reverse n e))^[j] d))
      (farVertex v ((fun e => turn n (reverse n e))^[j + 1] d)) =
      z (h.oldDart ((fun e => turn n (reverse n e))^[j] d)) := fun j => by
    refine hφd _ _ _ (hT j) _ _ ?_
    rw [iterate_succ_apply', farVertex_rim]
  have e₀ := hv₀ 0
  have e₁ := hv₀ 1
  have e₂ := hv₀ 2
  have hper' : (fun e => turn n (reverse n e))^[3] d = d := (dartEquiv n).injective (by
    rw [dartEquiv_rim_iterate, hdd, hper])
  rw [hper'] at e₂
  simp only [farVertex, dartEquiv_lift, hdd, iterate_succ, iterate_zero, comp_apply,
    id_eq] at e₀ e₁ e₂
  simp only [(long_turn _).2.2] at e₀ e₁ e₂
  rw [← e₀, ← e₁, ← e₂] at hrim
  rcases hends with ⟨q₁, q₂, q₃⟩ | ⟨q₁, q₂, q₃⟩
  · rw [q₁, q₂, q₃, hφs a (v i w) (v i x)] at hrim
    exact CharTwo.add_eq_zero.1 hrim
  · rw [q₁, q₂, q₃, hφs a (v i w) (v i y), hφs a (v i y) (v i x)] at hrim
    rw [add_comm (φ a (v i x) (v i y))]
    exact CharTwo.add_eq_zero.1 hrim

/-- A cocycle that vanishes at the sides of the lake triangles vanishes at the short darts across
from them. -/
theorem eq_zero_of_flip_triangle {z : Fin h.start.size → ZMod 2} (hz : h.start.IsLakeCocycle z)
    (htri : ∀ d, region (dartEquiv n d).2 = .triangle (dartEquiv n d).2.1 →
      OnBoundary v (tailVertex v d) → z (h.oldDart d) = 0)
    {d : Fin (n * 36)} (hd : ¬ IsLong n d) (hk : kindOf v (dartEquiv n d) = .lake)
    (hr : region (TruncatedTetrahedron.flip (dartEquiv n d).2) =
      .triangle (dartEquiv n d).2.1) :
    z (h.oldDart d) = 0 := by
  have hrd : region (dartEquiv n (reverse n d)).2 =
      .triangle (dartEquiv n (reverse n d)).2.1 := by
    obtain ⟨-, hfst, -⟩ := triangle_rim _ _ hr
    rw [show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip (dartEquiv n d).2) =
      (dartEquiv n d).2 from flipFun_flipFun _] at hfst
    rw [dartEquiv_lift]
    rwa [← hfst]
  obtain ⟨a, ha, -⟩ := hexagon_of_flip_triangle _ _ hr
  have hp : partner v ((dartEquiv n d).1, a) = none := by
    simp only [kindOf, ha] at hk
    by_contra hp
    simp [Option.isSome_iff_ne_none.2 hp] at hk
  obtain ⟨hne, -, -⟩ := ne_of_region_eq_hexagon _ _ ha
  have hb : OnBoundary v (tailVertex v (reverse n d)) := by
    refine ⟨_, hp, ?_⟩
    simp only [tailVertex, oldVertex, dartEquiv_lift, ends_flip]
    rw [if_neg (show ¬ (dartEquiv n d).2.2.1 = (dartEquiv n d).2.2.2 from hd)]
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
  have hflip : h.start.flip (h.oldDart d) = h.oldDart (reverse n d) :=
    h.flip_oldDart (Bool.eq_false_iff.2 fun hb => hd (h.isLong_of_boundaryBridge hb))
  have hkd : h.start.kind (h.oldDart d) = .lake := (h.kind_oldDart d).trans hk
  have hm : h.start.boundaryMate (h.oldDart d) = h.oldDart (reverse n d) := by
    rw [boundaryMate_eq_flip (by rw [hkd]; simp) (by
      rw [hflip, kind_oldDart]
      simp only [kindOf, hrd]
      split <;> simp), hflip]
  have h1 := hz.mate _ hkd
  rw [hm] at h1
  rw [← h1]
  exact htri _ hrd hb

/-- **Cocycles that vanish across the strips are changed to vanish on all short edges**, the
links of the vertices having potentials. -/
theorem exists_zero_short (hlink : HasLinkPotentials v) {z : Fin h.start.size → ZMod 2}
    (hz : h.start.IsLakeCocycle z)
    (hback : ∀ b, z (truncEquiv (C := stage v h) (boundaryBridge v) (.back b)) = 0) :
    ∃ g : Fin h.start.size → ZMod 2, (∀ d e, h.start.vertexSetoid d e → g e = g d) ∧
      (∀ b, let u := truncEquiv (C := stage v h) (boundaryBridge v) (.back b)
        z u + (g u + g (h.start.next u)) = 0) ∧
      ∀ d, ¬ IsLong n d → kindOf v (dartEquiv n d) = .lake →
        z (h.oldDart d) + (g (h.oldDart d) + g (h.start.next (h.oldDart d))) = 0 := by
  classical
  -- the darts round the lake triangles
  let T : Fin (n * 36) → V → Finset V → Prop := fun d a s =>
    region (dartEquiv n d).2 = .triangle (dartEquiv n d).2.1 ∧ OnBoundary v a ∧
      tailVertex v d = a ∧ {farVertex v d, farVertex v (reverse n d)} = s
  have hval : ∀ d d' a s, T d a s → T d' a s → z (h.oldDart d') = z (h.oldDart d) :=
    fun d d' a s ⟨hr, ha, hta, hs⟩ ⟨hr', _, hta', hs'⟩ =>
      h.value_eq_of_triangleDart hz hr hr' ha hta hta' hs hs'
  -- the cocycles on the links
  let φ : V → V → V → ZMod 2 := fun a u w =>
    if hp : ∃ d, T d a {u, w} then z (h.oldDart hp.choose) else 0
  have hφd : ∀ d a s, T d a s → ∀ u w, s = {u, w} → φ a u w = z (h.oldDart d) := by
    rintro d a s hd u w rfl
    have hp : ∃ d, T d a {u, w} := ⟨d, hd⟩
    simp only [φ, dif_pos hp]
    exact hval _ _ _ _ hd hp.choose_spec
  have hφs : ∀ a u w, φ a u w = φ a w u := fun a u w => by
    simp only [φ, Finset.pair_comm u w]
  have hφ0 : ∀ a u, φ a u u = 0 := fun a u => by
    refine dif_neg fun ⟨d, hd⟩ => ?_
    obtain ⟨hr, -, -, hs⟩ := hd
    have := congrArg Finset.card hs
    rw [Finset.card_pair fun e => (triangle_rim _ _ hr).2.2.2.2 (by
      simp only [farVertex, dartEquiv_lift] at e
      exact h.injective _ e)] at this
    simp at this
  have hG : ∀ a, ∃ G : V → ZMod 2, ∀ i k, v i k = a → ∀ x, x ≠ k → ∀ y, y ≠ k →
      φ a (v i x) (v i y) = G (v i x) + G (v i y) := by
    exact fun a => hlink a _ fun i k hk x hx y hy w hw => h.linkValue_add hz hback hφd hφs hφ0
      (fun a hb u w => dif_neg fun ⟨_, hd⟩ => hb hd.2.1) hk hx hy hw
  choose G hG using hG
  set ψ : Fin (n * 36) → ZMod 2 := fun d => G (tailVertex v d) (farVertex v d) with hψ
  have hβ : ∀ d, boundaryBridge v d = false → (fun _ : Fin (n * 36) => (0 : ZMod 2)) d = 0 :=
    fun _ _ => rfl
  have hψg : ∀ d, IsLong n d → kindOf v (dartEquiv n d) = .glued →
      ψ d = ψ (reverse n (gluePerm h d)) + (fun _ => (0 : ZMod 2)) (reverse n (gluePerm h d)) := by
    intro d hl hk
    obtain ⟨e₁, e₂⟩ := ends_reverse (v := v) (h.isLong_gluePerm hk hl)
    obtain ⟨e₃, e₄⟩ := h.ends_gluePerm hk hl
    simp only [hψ, add_zero, e₁, e₂, e₃, e₄]
  have hold : ∀ d, h.cornerValue ψ (fun _ => 0) (h.oldDart d) =
      G (tailVertex v d) (farVertex v d) := fun d => by
    rw [cornerValue_oldDart, oldValue_ends G (fun _ => rfl) fun _ => rfl]
  have hnext : ∀ d, h.cornerValue ψ (fun _ => 0) (h.start.next (h.oldDart d)) =
      G (tailVertex v (reverse n d)) (farVertex v (reverse n d)) := fun d => by
    rw [h.cornerValue_next_oldDart hβ, oldValue_ends G (fun _ => rfl) fun _ => rfl, add_zero,
      (ends_turn (reverse n d)).1, (ends_turn (reverse n d)).2]
  set g := h.cornerValue ψ (fun _ => 0) with hg
  have hinv : ∀ d e, h.start.vertexSetoid d e → g e = g d := fun d e he =>
    h.cornerValue_eq_of_vertexSetoid hβ hψg he
  have htri : ∀ d, region (dartEquiv n d).2 = .triangle (dartEquiv n d).2.1 →
      OnBoundary v (tailVertex v d) →
      z (h.oldDart d) + (g (h.oldDart d) + g (h.start.next (h.oldDart d))) = 0 := by
    intro d hr hb
    obtain ⟨-, hfst, hf₁, hf₂, -⟩ := triangle_rim _ _ hr
    have ht : tailVertex v (reverse n d) = tailVertex v d := by
      simp only [tailVertex, oldVertex, dartEquiv_lift, hfst]
    rw [hold, hnext, ht, ← hφd d _ _ ⟨hr, hb, rfl, rfl⟩ _ _ rfl]
    simp only [tailVertex, oldVertex, farVertex, dartEquiv_lift]
    rw [hG _ _ _ rfl _ hf₁ _ hf₂, CharTwo.add_self_eq_zero]
  refine ⟨g, hinv, fun b => ?_, fun d hd hk => ?_⟩
  · obtain ⟨e, he⟩ := b
    revert e
    show ∀ (e : Fin (n * 36)) (he : boundaryBridge v e = true), _
    intro e he
    show z _ + (g _ + g (h.start.next _)) = 0
    rw [hback, show h.start.next (truncEquiv (C := stage v h) (boundaryBridge v) (.back ⟨e, he⟩)) =
      h.oldDart (turn n (turn n e)) from truncate_next _ _, hold, (ends_turn (turn n e)).1,
      (ends_turn (turn n e)).2, (ends_turn e).1, (ends_turn e).2]
    simp only [hg, cornerValue, symm_apply_apply]
    show 0 + (ψ e + 0 + ψ e) = 0
    rw [zero_add, add_zero, CharTwo.add_self_eq_zero]
  · rcases short_regions _ hd with hr | hr
    · refine htri d hr ?_
      simp only [kindOf, hr] at hk
      by_contra hb
      simp [show ¬ OnBoundary v (v (dartEquiv n d).1 (dartEquiv n d).2.1) from hb] at hk
    · exact h.eq_zero_of_flip_triangle (hz.add_vertexValues hinv) htri hd hk hr

end IsStageData

end NormalSurfaces.Knottedness
