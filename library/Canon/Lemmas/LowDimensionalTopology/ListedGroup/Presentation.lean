/-
Finite presentations of the loops of a listed complex, without and with mirrors.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Words
import Canon.Lemmas.LowDimensionalTopology.Presentation.Basic

/-!
# The presentation of a listed complex and its mirrors

A certificate lists a walk from a base label to every label.  The generators are the numbers of
the pairs of labels, the relators the face words, the pairs of no member and the walks of the
certificate.  A sublist adds a mirror at each of its labels, an involution which slides along the
steps of the sublist; so along a loop in the sublist a mirror commutes with the loop.

## Main definitions

* `LowDimensionalTopology.ListedGroup.treeTest`, `listPresentation`, `toListed`, `fromListed`.
* `LowDimensionalTopology.ListedGroup.mirrorPresentation`, `mirrorIncl`, `mirrorVal`.

## Main results

* `LowDimensionalTopology.ListedGroup.toListed_treeHom`, `fromListed_toListed`: the presentation is that of
  the closed walks.
* `LowDimensionalTopology.ListedGroup.exists_mirrorHom`, `mirrorHom_ext`: the universal property.
* `LowDimensionalTopology.ListedGroup.mirrorVal_walk`: mirrors slide along walks of the sublist.
-/

open NormalSurfaces.Conjugacy (GenWord wordGroup wordVal walkVal relatorSet)

namespace LowDimensionalTopology.ListedGroup

variable {c : ℕ × List (List ℕ)} {P : List (List ℕ)} {L : List (List ℕ)} {a b : ℕ}

/-- A number above those of all pairs of labels up to the bound. -/
def pairBound (c : ℕ × List (List ℕ)) : ℕ := (c.1 + 1) * (c.1 + 1)

theorem pair_lt_pairBound {x y : ℕ} (hx : x ≤ c.1) (hy : y ≤ c.1) :
    Nat.pair x y < pairBound c := by
  refine (Nat.pair_lt_max_add_one_sq x y).trans_le ?_
  rw [pairBound, ← sq]
  exact Nat.pow_le_pow_left (by omega) 2

theorem lt_pairBound_of_sameMember {k : ℕ} (h : SameMember c k.unpair.1 k.unpair.2) :
    k < pairBound c :=
  Nat.pair_unpair k ▸ pair_lt_pairBound h.1 h.2.1

/-- The relators of the pairs of no member. -/
def pairWords (c : ℕ × List (List ℕ)) : List GenWord :=
  (List.range (pairBound c)).flatMap fun k =>
    bif decide (SameMember c k.unpair.1 k.unpair.2) then [] else [[(k, true)]]

/-- The relators of the walks of the certificate. -/
def treeWords (c : ℕ × List (List ℕ)) (P : List (List ℕ)) : List GenWord :=
  (List.range (c.1 + 1)).flatMap fun v =>
    bif decide (SameMember c v v) then [walkWord (P.getD v [])] else []

/-- The certificate lists walks from `a` to all labels, the standing one to `a`. -/
def treeTest (c : ℕ × List (List ℕ)) (a : ℕ) (P : List (List ℕ)) : Bool :=
  decide (P.getD a [] = [a]) && decide (SameMember c a a) &&
    (List.range (c.1 + 1)).all fun v =>
      !decide (SameMember c v v) || isWalk c a v (P.getD v [])

theorem treeTest_iff : treeTest c a P = true ↔ P.getD a [] = [a] ∧ SameMember c a a ∧
    ∀ v, SameMember c v v → isWalk c a v (P.getD v []) := by
  simp only [treeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.lt_succ_iff, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h v hv => (h v hv.1).resolve_left (not_not.2 hv),
      fun h v _ => (em (SameMember c v v)).symm.imp id (h v)⟩

/-- **The presentation of a listed complex along a certificate of connectedness.** -/
def listPresentation (c : ℕ × List (List ℕ)) (P : List (List ℕ)) : Presentation :=
  (pairBound c, faceWords c ++ pairWords c ++ treeWords c P)

/-- A member of the pair relators. -/
theorem mem_pairWords {r : GenWord} : r ∈ pairWords c ↔
    ∃ k < pairBound c, ¬ SameMember c k.unpair.1 k.unpair.2 ∧ r = [(k, true)] := by
  simp only [pairWords, List.mem_flatMap, List.mem_range]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  by_cases h : SameMember c k.unpair.1 k.unpair.2 <;> simp [h]

/-- A member of the walk relators. -/
theorem mem_treeWords {r : GenWord} : r ∈ treeWords c P ↔
    ∃ v, SameMember c v v ∧ r = walkWord (P.getD v []) := by
  simp only [treeWords, List.mem_flatMap, List.mem_range]
  refine ⟨fun ⟨v, _, h⟩ => ?_, fun ⟨v, hv, h⟩ => ⟨v, Nat.lt_succ_of_le hv.1, by simp [hv, h]⟩⟩
  by_cases hv : SameMember c v v <;> simp [hv] at h
  exact ⟨v, hv, h⟩

variable (c P) in
/-- The pairs in the presented group. -/
def toListed : wordGroup (faceWords c) →* listedGroup (listPresentation c P) :=
  PresentedGroup.toGroup (f := fun k => listedVal (listPresentation c P) [(k, true)]) fun r hr => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    rw [show FreeGroup.lift (fun k => listedVal (listPresentation c P) [(k, true)]) =
      PresentedGroup.mk (relations (listPresentation c P)) from
        FreeGroup.ext_hom _ _ fun k => FreeGroup.lift_apply_of]
    exact listedVal_relator (P := listPresentation c P) (List.mem_append_left _
      (List.mem_append_left _ hw))

theorem toListed_of (k : ℕ) :
    toListed c P (PresentedGroup.of k) = listedVal (listPresentation c P) [(k, true)] :=
  PresentedGroup.toGroup.of _

/-- The value of a word in the presented group. -/
theorem toListed_wordVal (w : GenWord) :
    toListed c P (wordVal (faceWords c) w) = listedVal (listPresentation c P) w :=
  DFunLike.congr_fun (show (toListed c P).comp (PresentedGroup.mk _) =
    PresentedGroup.mk (relations (listPresentation c P)) from
      FreeGroup.ext_hom _ _ fun k => toListed_of k) (FreeGroup.mk w)

/-- The values of the certified walks. -/
def treePath (c : ℕ × List (List ℕ)) (P : List (List ℕ)) (v : ℕ) : wordGroup (faceWords c) :=
  walkVal (stepVal c) (P.getD v [])

variable (c P) in
/-- Closing up every pair along the certified walks. -/
noncomputable def closeHom : wordGroup (faceWords c) →* wordGroup (faceWords c) :=
  treeHom (treePath c P) (S := Set.univ) fun _ _ _ _ => Set.mem_univ _

theorem closeHom_of (k : ℕ) :
    closeHom c P (PresentedGroup.of k) = treeVal c (treePath c P) Set.univ k := by
  rw [closeHom, treeHom, PresentedGroup.toGroup.of]

/-- The presented group in the pairs, along the certified walks. -/
noncomputable def fromListed (h : treeTest c a P = true) :
    listedGroup (listPresentation c P) →* wordGroup (faceWords c) :=
  PresentedGroup.toGroup (f := treeVal c (treePath c P) Set.univ) fun r hr => by
    rcases hr with hm | ⟨k, hk, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hm
      have hlift : FreeGroup.lift (treeVal c (treePath c P) Set.univ) (FreeGroup.mk w) =
          closeHom c P
            (wordVal (faceWords c) w) :=
        DFunLike.congr_fun (FreeGroup.ext_hom _ ((closeHom c P).comp (PresentedGroup.mk _))
          fun k => by
            rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply]
            exact (closeHom_of k).symm) (FreeGroup.mk w)
      rcases List.mem_append.1 hw with hw' | hw'
      · rcases List.mem_append.1 hw' with hw'' | hw''
        · rw [hlift, show wordVal (faceWords c) w = 1 from
            PresentedGroup.one_of_mem (List.mem_map.2 ⟨w, hw'', rfl⟩), map_one]
        · obtain ⟨k, -, hno, rfl⟩ := mem_pairWords.1 hw''
          rw [show FreeGroup.mk [(k, true)] = FreeGroup.of k from rfl, FreeGroup.lift_apply_of,
            treeVal, if_neg fun hh => hno hh.1]
      · obtain ⟨v, hv, rfl⟩ := mem_treeWords.1 hw'
        obtain ⟨hPa, -, hP⟩ := treeTest_iff.1 h
        rw [hlift, wordVal_walkWord, closeHom, treeHom_walkVal _ _ (hP v hv) (Set.mem_univ a),
          treePath, treePath, hPa]
        simp [walkVal]
    · rw [FreeGroup.lift_apply_of, treeVal, if_neg fun hh => ?_]
      exact (lt_pairBound_of_sameMember hh.1).not_ge hk

/-- Back and forth closes up along the certified walks. -/
theorem fromListed_toListed (h : treeTest c a P = true) (g : wordGroup (faceWords c)) :
    fromListed h (toListed c P g) =
      closeHom c P g :=
  DFunLike.congr_fun (PresentedGroup.ext fun k => by
    rw [MonoidHom.comp_apply, toListed_of]
    exact (PresentedGroup.toGroup.of _).trans (closeHom_of k).symm :
    (fromListed h).comp (toListed c P) = closeHom c P) g

/-- The presented group does not see the closing up. -/
theorem toListed_treeHom (h : treeTest c a P = true) (g : wordGroup (faceWords c)) :
    toListed c P (closeHom c P g) =
      toListed c P g := by
  obtain ⟨-, -, hP⟩ := treeTest_iff.1 h
  refine DFunLike.congr_fun (PresentedGroup.ext fun k => ?_ :
    (toListed c P).comp (closeHom c P) = toListed c P) g
  rw [MonoidHom.comp_apply, closeHom_of, toListed_of, treeVal]
  by_cases hk : SameMember c k.unpair.1 k.unpair.2
  · have hone : ∀ v, SameMember c v v → toListed c P (treePath c P v) = 1 := fun v hv => by
      rw [treePath, ← wordVal_walkWord, toListed_wordVal]
      exact listedVal_relator (P := listPresentation c P)
        (List.mem_append_right _ (mem_treeWords.2 ⟨v, hv, rfl⟩))
    rw [if_pos ⟨hk, trivial⟩]
    simp [hone _ hk.left, hone _ hk.right, toListed_of]
  · rw [if_neg fun hh => hk hh.1, map_one]
    rcases lt_or_ge k (pairBound c) with hlt | hle
    · exact (listedVal_relator (P := listPresentation c P) (List.mem_append_left _
        (List.mem_append_right _ (mem_pairWords.2 ⟨k, hlt, hk, rfl⟩)))).symm
    · exact (listedVal_of_le (P := listPresentation c P) hle).symm

section Mirror

/-- The generator of the mirror at a label. -/
def mirrorGen (c : ℕ × List (List ℕ)) (v : ℕ) : ℕ := pairBound c + v

/-- The relators of the mirrors at the labels: involutions in the sublist, trivial off it. -/
def mirrorSquares (c : ℕ × List (List ℕ)) (L : List (List ℕ)) : List GenWord :=
  (List.range (c.1 + 1)).map fun v =>
    bif decide (SameMember (c.1, L) v v) then [(mirrorGen c v, true), (mirrorGen c v, true)]
    else [(mirrorGen c v, true)]

/-- The relators by which the mirrors slide along the steps of the sublist. -/
def mirrorSlides (c : ℕ × List (List ℕ)) (L : List (List ℕ)) : List GenWord :=
  (List.range (pairBound c)).flatMap fun k =>
    bif decide (SameMember (c.1, L) k.unpair.1 k.unpair.2) then
      [[(mirrorGen c k.unpair.1, true), (k, true), (mirrorGen c k.unpair.2, false), (k, false)]]
    else []

/-- **The presentation with a mirror at each label of a sublist.** -/
def mirrorPresentation (c : ℕ × List (List ℕ)) (P L : List (List ℕ)) : Presentation :=
  (pairBound c + (c.1 + 1), (listPresentation c P).2 ++ mirrorSquares c L ++ mirrorSlides c L)

variable (c P L) in
/-- The mirror at a label. -/
def mirrorVal (v : ℕ) : listedGroup (mirrorPresentation c P L) :=
  listedVal _ [(mirrorGen c v, true)]

/-- The generators of the pairs in the mirrored group. -/
def inclGen (c : ℕ × List (List ℕ)) (P L : List (List ℕ)) (k : ℕ) :
    listedGroup (mirrorPresentation c P L) :=
  if k < pairBound c then listedVal _ [(k, true)] else 1

theorem lift_inclGen {w : GenWord} (hw : ∀ p ∈ w, p.1 < pairBound c) :
    FreeGroup.lift (inclGen c P L) (FreeGroup.mk w) =
      listedVal (mirrorPresentation c P L) w := by
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons p t ih =>
    rw [show FreeGroup.mk (p :: t) = FreeGroup.mk [p] * FreeGroup.mk t from
      (FreeGroup.mul_mk (L₁ := [p]) (L₂ := t)).symm, map_mul,
      ih fun q hq => hw q (List.mem_cons_of_mem _ hq), show p :: t = [p] ++ t from rfl,
      listedVal_append]
    congr 1
    obtain ⟨k, _ | _⟩ := p <;>
      simp [FreeGroup.lift_mk, inclGen, (hw _ List.mem_cons_self : k < pairBound c)]
    rw [← listedVal_invRev]
    rfl

/-- The letters of a walk word are pairs below the bound. -/
theorem lt_pairBound_of_mem_walkWord {l : List ℕ} (hl : ∀ v ∈ l, v ≤ c.1) {p : ℕ × Bool}
    (hp : p ∈ walkWord l) : p.1 < pairBound c := by
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.1 hp
  obtain ⟨hx, hy⟩ := List.of_mem_zip hxy
  exact pair_lt_pairBound (hl x hx) (hl y (List.mem_of_mem_tail hy))

/-- The labels of a walk are up to the bound. -/
theorem le_of_isWalk {l : List ℕ} (h : isWalk c a b l) : ∀ v ∈ l, v ≤ c.1 := by
  induction h using walk_induction with
  | base hb => simpa using (sameMember_left hb).1
  | step a x r hw hax hr ih => exact List.forall_mem_cons.2 ⟨hax.1, ih⟩

/-- The letters of the relators are pairs below the bound. -/
theorem lt_pairBound_of_mem_relators (h : treeTest c a P = true) {r : GenWord}
    (hr : r ∈ (listPresentation c P).2) {p : ℕ × Bool} (hp : p ∈ r) : p.1 < pairBound c := by
  rcases List.mem_append.1 hr with hr' | hr'
  · rcases List.mem_append.1 hr' with hr'' | hr''
    · obtain ⟨m, -, x, -, y, -, z, -, ⟨hx, hy, hz⟩, rfl⟩ := mem_faceWords.1 hr''
      simp only [faceWord, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> apply pair_lt_pairBound <;> assumption
    · obtain ⟨k, hk, -, rfl⟩ := mem_pairWords.1 hr''
      obtain rfl := List.mem_singleton.1 hp
      exact hk
  · obtain ⟨v, hv, rfl⟩ := mem_treeWords.1 hr'
    exact lt_pairBound_of_mem_walkWord (le_of_isWalk ((treeTest_iff.1 h).2.2 v hv)) hp

/-- The inclusion of the presented group in the mirrored one. -/
def mirrorIncl (h : treeTest c a P = true) (L : List (List ℕ)) :
    listedGroup (listPresentation c P) →* listedGroup (mirrorPresentation c P L) :=
  PresentedGroup.toGroup (f := inclGen c P L) fun r hr => by
    rcases hr with hm | ⟨k, hk, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hm
      rw [lift_inclGen fun p hp => lt_pairBound_of_mem_relators h hw hp]
      exact listedVal_relator (List.mem_append_left _ (List.mem_append_left _ hw))
    · exact FreeGroup.lift_apply_of.trans (if_neg (not_lt.2 hk))

theorem mirrorIncl_pair (h : treeTest c a P = true) {k : ℕ} (hk : k < pairBound c) :
    mirrorIncl h L (listedVal (listPresentation c P) [(k, true)]) =
      listedVal (mirrorPresentation c P L) [(k, true)] :=
  (PresentedGroup.toGroup.of _).trans (if_pos hk)

/-- A mirror is an involution. -/
theorem mirrorVal_sq (v : ℕ) (hv : v ≤ c.1) :
    mirrorVal c P L v * mirrorVal c P L v = 1 := by
  have hrel := listedVal_relator (P := mirrorPresentation c P L)
    (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨v, List.mem_range.2 (Nat.lt_succ_of_le hv), rfl⟩)))
  by_cases hm : SameMember (c.1, L) v v
  · rw [decide_eq_true hm, cond_true] at hrel
    rw [mirrorVal, ← listedVal_append]
    exact hrel
  · rw [decide_eq_false hm, cond_false] at hrel
    rw [mirrorVal, hrel, one_mul]

/-- A mirror off the sublist is trivial. -/
theorem mirrorVal_eq_one {v : ℕ} (hv : v ≤ c.1) (hm : ¬ SameMember (c.1, L) v v) :
    mirrorVal c P L v = 1 := by
  have hrel := listedVal_relator (P := mirrorPresentation c P L)
    (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨v, List.mem_range.2 (Nat.lt_succ_of_le hv), rfl⟩)))
  rwa [decide_eq_false hm, cond_false] at hrel

/-- A mirror slides along a step of the sublist. -/
theorem mirrorVal_step (h : treeTest c a P = true) {x y : ℕ} (hxy : SameMember (c.1, L) x y) :
    mirrorVal c P L x * mirrorIncl h L (toListed c P (stepVal c x y)) =
      mirrorIncl h L (toListed c P (stepVal c x y)) * mirrorVal c P L y := by
  have hk : Nat.pair x y < pairBound c := pair_lt_pairBound hxy.1 hxy.2.1
  have hrel : listedVal (mirrorPresentation c P L) [(mirrorGen c x, true), (Nat.pair x y, true),
      (mirrorGen c y, false), (Nat.pair x y, false)] = 1 := by
    refine listedVal_relator (List.mem_append_right _ (List.mem_flatMap.2
      ⟨Nat.pair x y, List.mem_range.2 hk, ?_⟩))
    simp [hxy]
  rw [show [(mirrorGen c x, true), (Nat.pair x y, true), (mirrorGen c y, false),
      (Nat.pair x y, false)] = [(mirrorGen c x, true)] ++ [(Nat.pair x y, true)] ++
        FreeGroup.invRev ([(Nat.pair x y, true)] ++ [(mirrorGen c y, true)]) from rfl,
    listedVal_append, listedVal_append, listedVal_invRev, listedVal_append,
    mul_inv_eq_one] at hrel
  rw [stepVal, toListed_of, mirrorIncl_pair h hk]
  exact hrel

/-- **A mirror slides along a walk of the sublist.** -/
theorem mirrorVal_walk (h : treeTest c a P = true) {x y : ℕ} {l : List ℕ}
    (hl : isWalk (c.1, L) x y l) :
    mirrorVal c P L x * mirrorIncl h L (toListed c P (walkVal (stepVal c) l)) =
      mirrorIncl h L (toListed c P (walkVal (stepVal c) l)) * mirrorVal c P L y := by
  induction hl using walk_induction with
  | base hb => simp [walkVal]
  | step x z r hw hxz hr ih =>
    simp only [walkVal, map_mul, ← mul_assoc, mirrorVal_step h hxz]
    rw [mul_assoc _ (mirrorVal c P L z), ih, mul_assoc]

/-- **The universal property**: a homomorphism and compatible involutions give one. -/
theorem exists_mirrorHom {G : Type*} [Group G] (h : treeTest c a P = true)
    (f : listedGroup (listPresentation c P) →* G) (s : ℕ → G)
    (hsq : ∀ v, SameMember (c.1, L) v v → s v * s v = 1)
    (hoff : ∀ v, v ≤ c.1 → ¬ SameMember (c.1, L) v v → s v = 1)
    (hslide : ∀ x y, SameMember (c.1, L) x y →
      s x * f (toListed c P (stepVal c x y)) = f (toListed c P (stepVal c x y)) * s y) :
    ∃ F : listedGroup (mirrorPresentation c P L) →* G,
      F.comp (mirrorIncl h L) = f ∧ ∀ v, v ≤ c.1 → F (mirrorVal c P L v) = s v := by
  let g : ℕ → G := fun k => if k < pairBound c then f (listedVal _ [(k, true)])
    else if k - pairBound c ≤ c.1 then s (k - pairBound c) else 1
  have hpair : ∀ w : GenWord, (∀ p ∈ w, p.1 < pairBound c) →
      FreeGroup.lift g (FreeGroup.mk w) = f (listedVal (listPresentation c P) w) := by
    intro w hw
    induction w with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons p t ih =>
      rw [show FreeGroup.mk (p :: t) = FreeGroup.mk [p] * FreeGroup.mk t from
        (FreeGroup.mul_mk (L₁ := [p]) (L₂ := t)).symm, map_mul,
        ih fun q hq => hw q (List.mem_cons_of_mem _ hq), show p :: t = [p] ++ t from rfl,
        listedVal_append, map_mul]
      congr 1
      obtain ⟨k, _ | _⟩ := p <;>
        simp [FreeGroup.lift_mk, g, (hw _ List.mem_cons_self : k < pairBound c)]
      rw [← map_inv, ← listedVal_invRev]
      rfl
  have hgen : ∀ v, v ≤ c.1 → g (mirrorGen c v) = s v := fun v hv => by
    simp only [g, mirrorGen, Nat.add_sub_cancel_left]
    rw [if_neg (by omega), if_pos hv]
  have hrel : ∀ r ∈ relations (mirrorPresentation c P L), FreeGroup.lift g r = 1 := by
    rintro r (hm | ⟨k, hk, rfl⟩)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hm
      rcases List.mem_append.1 hw with hw' | hw'
      · rcases List.mem_append.1 hw' with hw'' | hw''
        · rw [hpair w fun p hp => lt_pairBound_of_mem_relators h hw'' hp,
            listedVal_relator hw'', map_one]
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw''
          rw [List.mem_range, Nat.lt_succ_iff] at hv
          by_cases hvm : SameMember (c.1, L) v v
          · simp [hvm, FreeGroup.lift_mk, hgen v hv, hsq v hvm]
          · simp [hvm, FreeGroup.lift_mk, hgen v hv, hoff v hv hvm]
      · obtain ⟨k, hk, hin⟩ := List.mem_flatMap.1 hw'
        rw [List.mem_range] at hk
        by_cases hkm : SameMember (c.1, L) k.unpair.1 k.unpair.2
        · rw [decide_eq_true hkm, cond_true, List.mem_singleton] at hin
          subst hin
          have hgk : g k = f (toListed c P (stepVal c k.unpair.1 k.unpair.2)) := by
            simp [g, hk, stepVal, toListed_of]
          simp only [FreeGroup.lift_mk, List.map_cons, List.map_nil, cond_true, cond_false,
            List.prod_cons, List.prod_nil, mul_one, hgen _ hkm.1, hgen _ hkm.2.1, hgk]
          rw [← mul_assoc, hslide _ _ hkm]
          group
        · rw [decide_eq_false hkm, cond_false] at hin
          exact absurd hin List.not_mem_nil
    · change pairBound c + (c.1 + 1) ≤ k at hk
      rw [FreeGroup.lift_apply_of]
      simp only [g]
      rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨PresentedGroup.toGroup hrel, PresentedGroup.ext fun k => ?_, fun v hv => ?_⟩
  · rw [MonoidHom.comp_apply, mirrorIncl, PresentedGroup.toGroup.of, inclGen]
    split_ifs with hk
    · exact (PresentedGroup.toGroup.of _).trans (if_pos hk)
    · rw [map_one]
      exact ((map_one f).symm.trans (congrArg f
        (listedVal_of_le (P := listPresentation c P) (not_lt.1 hk)).symm))
  · exact (PresentedGroup.toGroup.of _).trans (hgen v hv)

/-- A homomorphism is known by the pairs and the mirrors. -/
theorem mirrorHom_ext {G : Type*} [Group G] (h : treeTest c a P = true)
    {F F' : listedGroup (mirrorPresentation c P L) →* G}
    (hincl : F.comp (mirrorIncl h L) = F'.comp (mirrorIncl h L))
    (hs : ∀ v, v ≤ c.1 → F (mirrorVal c P L v) = F' (mirrorVal c P L v)) : F = F' := by
  refine PresentedGroup.ext fun k => ?_
  change F (listedVal _ [(k, true)]) = F' (listedVal _ [(k, true)])
  rcases lt_or_ge k (pairBound c) with hk | hk
  · rw [← mirrorIncl_pair h hk]
    exact DFunLike.congr_fun hincl _
  · rcases le_or_gt (k - pairBound c) c.1 with hv | hv
    · have hkv : mirrorGen c (k - pairBound c) = k := by
        simp only [mirrorGen]
        omega
      simpa only [mirrorVal, hkv] using hs _ hv
    · rw [listedVal_of_le (show (mirrorPresentation c P L).1 ≤ k by
        simp only [mirrorPresentation]; omega), map_one, map_one]

end Mirror

section Primrec

open Primrec

/-- The bound of the pairs is primitive recursive. -/
theorem primrec_pairBound : Primrec pairBound :=
  nat_mul.comp (succ.comp fst) (succ.comp fst)

/-- The presentation of a list along a certificate is primitive recursive. -/
theorem primrec_listPresentation : Primrec₂ listPresentation := by
  let D := (ℕ × List (List ℕ)) × List (List ℕ)
  have hpair : Primrec fun q : D => pairWords q.1 := by
    refine list_flatMap (list_range.comp (primrec_pairBound.comp fst)) ?_
    exact (Primrec.cond (primrecPred_sameMember (fst.comp fst) (fst.comp (unpair.comp snd))
      (snd.comp (unpair.comp snd))).decide (const []) (list_cons.comp
        (list_cons.comp (snd.pair (const true)) (const [])) (const []))).to₂
  have htree : Primrec fun q : D => treeWords q.1 q.2 := by
    refine list_flatMap (list_range.comp (succ.comp (fst.comp fst))) ?_
    exact (Primrec.cond (primrecPred_sameMember (fst.comp fst) snd snd).decide (list_cons.comp
      (primrec_walkWord.comp ((list_getD []).comp (snd.comp fst) snd)) (const []))
      (const [])).to₂
  exact ((primrec_pairBound.comp fst).pair
    (list_append.comp (list_append.comp (primrec_faceWords.comp fst) hpair) htree)).to₂

/-- The test of certificates is primitive recursive. -/
theorem primrec_treeTest : Primrec fun q : (ℕ × List (List ℕ)) × ℕ × List (List ℕ) =>
    treeTest q.1 q.2.1 q.2.2 := by
  have ha : Primrec fun q : (ℕ × List (List ℕ)) × ℕ × List (List ℕ) => q.2.1 := fst.comp snd
  refine Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.comp ((list_getD []).comp (snd.comp snd) ha)
      (list_cons.comp ha (const []))).decide
    (primrecPred_sameMember fst ha ha).decide)
    (NormalSurfaces.Conjugacy.primrec_all_range (succ.comp (fst.comp fst)) ?_)
  exact (Primrec.or.comp (Primrec.not.comp (primrecPred_sameMember (fst.comp fst) snd snd).decide)
    (primrec_isWalk.comp ((fst.comp fst).pair (((ha.comp fst).pair snd).pair
      ((list_getD []).comp (snd.comp (snd.comp fst)) snd))))).to₂

/-- The presentation with mirrors is primitive recursive. -/
theorem primrec_mirrorPresentation :
    Primrec fun q : (ℕ × List (List ℕ)) × List (List ℕ) × List (List ℕ) =>
      mirrorPresentation q.1 q.2.1 q.2.2 := by
  let D := (ℕ × List (List ℕ)) × List (List ℕ) × List (List ℕ)
  have hsub : Primrec fun q : D × ℕ => (q.1.1.1, q.1.2.2) :=
    (fst.comp (fst.comp fst)).pair (snd.comp (snd.comp fst))
  have hgen : ∀ {v : D × ℕ → ℕ}, Primrec v →
      Primrec fun q => (mirrorGen q.1.1 (v q), true) := fun hv =>
    (nat_add.comp (primrec_pairBound.comp (fst.comp fst)) hv).pair (const true)
  have hsq : Primrec fun q : D => mirrorSquares q.1 q.2.2 := by
    refine list_map (list_range.comp (succ.comp (fst.comp fst))) ?_
    exact (Primrec.cond (primrecPred_sameMember hsub snd snd).decide
      (list_cons.comp (hgen snd) (list_cons.comp (hgen snd) (const [])))
      (list_cons.comp (hgen snd) (const []))).to₂
  have hsl : Primrec fun q : D => mirrorSlides q.1 q.2.2 := by
    refine list_flatMap (list_range.comp (primrec_pairBound.comp fst)) ?_
    have hx : Primrec fun q : D × ℕ => q.2.unpair.1 := fst.comp (unpair.comp snd)
    have hy : Primrec fun q : D × ℕ => q.2.unpair.2 := snd.comp (unpair.comp snd)
    exact (Primrec.cond (primrecPred_sameMember hsub hx hy).decide
      (list_cons.comp (list_cons.comp (hgen hx) (list_cons.comp (snd.pair (const true))
        (list_cons.comp ((fst.comp (hgen hy)).pair (const false))
          (list_cons.comp (snd.pair (const false)) (const []))))) (const []))
      (const [])).to₂
  have hlist : Primrec fun q : D => (listPresentation q.1 q.2.1).2 :=
    snd.comp (primrec_listPresentation.comp fst (fst.comp snd))
  exact (nat_add.comp (primrec_pairBound.comp fst) (succ.comp (fst.comp fst))).pair
    (list_append.comp (list_append.comp hlist hsq) hsl)

end Primrec

end LowDimensionalTopology.ListedGroup
