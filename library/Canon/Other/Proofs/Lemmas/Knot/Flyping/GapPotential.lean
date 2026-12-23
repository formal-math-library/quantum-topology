import Canon.Other.Proofs.Lemmas.Knot.Flyping.FacePotential
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination

/-!
# Functions on the gaps of a state

When a face is cut along chords that do not cross, a function on the gaps of its boundary whose
jumps at the two ends of each chord are opposite is constant on each piece. A function that is
unchanged along the seams of a sphere and at every point is constant.

## Main results

* `Canon.Flyping.ArcSystem.eq_of_faceStep`, `Canon.Flyping.State.eq_of_holeStep`
* `Canon.Flyping.Marks.eq_of_top_invariant`, `Canon.Flyping.Marks.eq_of_bottom_invariant`
-/

namespace Canon.Flyping

open Module

variable {C : Type*} {F : Frame C}

/-- A pairing of a finite type picks one of each pair: half of all its members. -/
theorem exists_half {I : Type*} [Fintype I] (mate : I → I) (hinv : mate.Involutive)
    (hne : ∀ p, mate p ≠ p) :
    ∃ s : Finset I, (∀ p, p ∈ s ∨ mate p ∈ s) ∧ 2 * s.card = Fintype.card I := by
  classical
  let num := Fintype.equivFin I
  refine ⟨Finset.univ.filter fun q => num q < num (mate q), fun p => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv p]
    exact lt_or_gt_of_ne fun e => hne p (num.injective e).symm
  · have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
      (fun q => num q < num (mate q))
    have h2 : (Finset.univ.filter fun q => ¬ num q < num (mate q)).card =
        (Finset.univ.filter fun q => num q < num (mate q)).card := by
      refine Finset.card_bij' (fun q _ => mate q) (fun q _ => mate q) ?_ ?_ ?_ ?_
      all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv _, implies_true]
      · exact fun q hq => lt_of_le_of_ne (not_lt.1 hq) fun e => hne q (num.injective e)
      · exact fun q hq => lt_asymm hq
    rw [Finset.card_univ] at h1
    omega

/-- A sum over all members is a sum over one of each pair. -/
theorem sum_half {I K : Type*} [Fintype I] [CommRing K] (mate : I → I) (hinv : mate.Involutive)
    {s : Finset I} (hs : ∀ p, p ∈ s ∨ mate p ∈ s)
    (hcard : 2 * s.card = Fintype.card I) (c g : I → K) (hc : ∀ p, c (mate p) = c p) :
    ∑ p, g p * c p = ∑ p ∈ s, c p * (g p + g (mate p)) := by
  classical
  have himage : s.image mate = sᶜ := by
    refine (Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_).symm
    · exact Finset.mem_image.2 ⟨mate p, (hs p).resolve_left (Finset.mem_compl.1 hp), hinv p⟩
    · rw [Finset.card_image_of_injective _ hinv.injective, Finset.card_compl]
      omega
  rw [← Finset.sum_add_sum_compl s, ← himage,
    Finset.sum_image fun p _ q _ h => hinv.injective h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [hc]; ring

/-- A function with opposite jumps at the two ends of each chord is unchanged across each chord,
when the chords cut the faces into one piece more than there are chords and a function without
jumps is constant on each face. -/
theorem eq_of_antisymm_jump {G I Φ K : Type*} [Finite G] [Fintype I] [Finite Φ] [Field K]
    (seam : G → G → Prop) (before after : I → G) (mate : I → I) (hinv : mate.Involutive)
    (hne : ∀ p, mate p ≠ p) (face : G → Φ) (hface : ∀ p, face (before p) = face (after (mate p)))
    (hconst : ∀ f : G → K, (∀ g g', seam g g' → f g = f g') →
      (∀ p, f (before p) = f (after p)) → ∀ g g', face g = face g' → f g = f g')
    (hcard : 2 * classCount (fun g g' => seam g g' ∨ ∃ p, g = before p ∧ g' = after (mate p)) =
      Nat.card I + 2 * Nat.card Φ)
    (h : G → K) (hseam : ∀ g g', seam g g' → h g = h g')
    (hjump : ∀ p, h (after (mate p)) - h (before (mate p)) = -(h (after p) - h (before p)))
    (p : I) : h (before p) = h (after (mate p)) := by
  classical
  have : Nonempty G := ⟨before p⟩
  set r := fun g g' => seam g g' ∨ ∃ p, g = before p ∧ g' = after (mate p)
  let Q := Quotient (Relation.EqvGen.setoid r)
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite Φ
  let cls : G → Q := fun g => Quotient.mk _ g
  have hcls : ∀ {g g'}, r g g' → cls g = cls g' := fun h => Quotient.sound (.rel _ _ h)
  have hmate : ∀ q, cls (before q) = cls (after (mate q)) := fun q => hcls (.inr ⟨q, rfl, rfl⟩)
  obtain ⟨half, hhalf, hcard2⟩ := exists_half mate hinv hne
  let J : (Q → K) →ₗ[K] half → K :=
    { toFun := fun c q => c (cls (after q.1)) - c (cls (before q.1))
      map_add' := fun c c' => funext fun q => by simp; ring
      map_smul' := fun a c => funext fun q => by simp; ring }
  have hall : ∀ f : G → K, (∀ q, f (after (mate q)) - f (before (mate q)) =
      -(f (after q) - f (before q))) → (∀ q : half, f (after q.1) = f (before q.1)) →
      ∀ q, f (before q) = f (after q) := by
    intro f hf hz q
    rcases hhalf q with hq | hq
    · exact (hz ⟨q, hq⟩).symm
    · have := hf q
      rw [hz ⟨mate q, hq⟩, sub_self, zero_eq_neg, sub_eq_zero] at this
      exact this.symm
  have hantisymm : ∀ c : Q → K, ∀ q, c (cls (after (mate q))) - c (cls (before (mate q))) =
      -(c (cls (after q)) - c (cls (before q))) := fun c q => by
    rw [← hmate q, hmate (mate q), hinv q]
    ring
  let onFace : LinearMap.ker J →ₗ[K] Φ → K :=
    (LinearMap.funLeft K K fun φ => cls (Function.invFun face φ)).comp (LinearMap.ker J).subtype
  have honFace : Function.Injective onFace := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, hc⟩ h0
    refine Subtype.ext (funext fun x => ?_)
    induction x using Quotient.inductionOn with | _ g => ?_
    refine (hconst (fun g => c (cls g)) (fun a b hab => congrArg c (hcls (.inl hab)))
      (hall (fun g => c (cls g)) (hantisymm c) fun q =>
        sub_eq_zero.1 (congrFun (LinearMap.mem_ker.1 hc) q)) g
      (Function.invFun face (face g)) (Function.invFun_eq ⟨g, rfl⟩).symm).trans ?_
    exact congrFun h0 (face g)
  have h1 := LinearMap.finrank_le_finrank_of_injective honFace
  have h2 := LinearMap.finrank_range_add_finrank_ker J
  simp only [finrank_fintype_fun_eq_card] at h1 h2
  have hQ : classCount r = Fintype.card Q := Nat.card_eq_fintype_card
  rw [hQ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  have hsurj : LinearMap.range J = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  obtain ⟨c, hc⟩ := (LinearMap.range_eq_top.1 hsurj) fun q => h (after q.1) - h (before q.1)
  let f : G → K := fun g => h g - c (cls g)
  have hf := hconst f (fun a b hab => by simp only [f, hseam a b hab, hcls (.inl hab)])
    (hall f (fun q => by simp only [f]; linear_combination hjump q - hantisymm c q) fun q => by
      have : c (cls (after q.1)) - c (cls (before q.1)) = h (after q.1) - h (before q.1) :=
        congrFun hc q
      simp only [f]
      linear_combination -this) _ _ (hface p)
  simp only [f, hmate p] at hf
  linear_combination hf

namespace Marks

variable (S : Marks F)

/-- The gaps of a state are finitely many. -/
instance [Finite C] : Finite S.Gap := by
  have := Fintype.ofFinite C
  refine Finite.of_surjective (α := ((k : C × Bool) × Fin (S.numEvents k.1 + 1)) ⊕
    ((e : C × Bool) × Fin (S.numEnds e + 1)) ⊕ ((e : C × Bool) × Fin (S.numLetters e + 1)))
    (Sum.elim (fun x => .corner x.1 x.2)
      (Sum.elim (fun x => .whiteSide x.1 x.2) fun x => .blackSide x.1 x.2)) ?_
  rintro (⟨k, i⟩ | ⟨e, i⟩ | ⟨e, i⟩)
  exacts [⟨.inl ⟨k, i⟩, rfl⟩, ⟨.inr (.inl ⟨e, i⟩), rfl⟩, ⟨.inr (.inr ⟨e, i⟩), rfl⟩]

/-- The white corner at whose face a gap lies. -/
def gapWhiteCorner : S.Gap → C × Bool
  | .corner k _ => k
  | .whiteSide e _ | .blackSide e _ => F.under e

/-- The black corner at whose face a gap lies. -/
def gapBlackCorner : S.Gap → C × Bool
  | .corner k _ => k
  | .whiteSide e _ | .blackSide e _ => e

/-- A function of consecutive places that does not jump is constant. -/
theorem eq_zero_of_eq_succ {α : Sort*} {n : ℕ} (a : Fin (n + 1) → α)
    (h : ∀ j : Fin n, a j.succ = a j.castSucc) (i : Fin (n + 1)) : a i = a 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih => exact (h j).trans ih

/-- Without jumps at face items, a function is constant on each corner and white side. -/
theorem eq_zero_of_face_jumps {α : Sort*} (h : S.Gap → α)
    (hjump : ∀ p, h (S.faceBefore p) = h (S.faceAfter p)) :
    (∀ k i, h (.corner k i) = h (.corner k 0)) ∧
      ∀ e i, h (.whiteSide e i) = h (.whiteSide e 0) :=
  ⟨fun k => eq_zero_of_eq_succ _ fun j => (hjump (.inr ⟨k, j⟩)).symm,
    fun e => eq_zero_of_eq_succ _ fun j => hjump (.inl ⟨e, j⟩)⟩

/-- A function of the gaps that is unchanged along the seams of the upper sphere and at every
point is constant. -/
theorem eq_of_top_invariant [Fintype C] (hF : F.IsSpherical) {α : Sort*} (h : S.Gap → α)
    (hface : ∀ g g', S.FaceSeam g g' → h g = h g') (hhole : ∀ g g', S.HoleSeam g g' → h g = h g')
    (hjump : ∀ p, h (S.faceBefore p) = h (S.faceAfter p))
    (hjump' : ∀ p, h (S.holeBefore p) = h (S.holeAfter p)) (g g' : S.Gap) : h g = h g' := by
  obtain ⟨hc, hw⟩ := S.eq_zero_of_face_jumps h hjump
  have hb : ∀ e i, h (.blackSide e i) = h (.blackSide e 0) := fun e =>
    eq_zero_of_eq_succ _ fun j => (hjump' (.inl ⟨e, j⟩)).symm
  have hu : ∀ e, h (.corner (F.under e) 0) = h (.corner e 0) := fun e => by
    rw [hhole _ _ (.over e), ← hb e (Fin.last _), hhole _ _ (.under e), hc (F.under e) (Fin.last _)]
  have hw' : ∀ e, h (.whiteSide e 0) = h (.corner (Frame.flip e) 0) := fun e => by
    have := hface _ _ (.over (Frame.flip e))
    rwa [Frame.flip_flip] at this
  have hf : ∀ e, h (.corner (Frame.flip e) 0) = h (.corner e 0) := fun e => by
    have := hface _ _ (.under (F.under e))
    rw [F.under.symm_apply_apply] at this
    rw [← hw', ← hw e (Fin.last _), ← this, hc (F.under e) (Fin.last _), hu]
  obtain ⟨k₀⟩ := hF.nonempty
  have key : ∀ g, h g = h (.corner k₀ 0) := fun g => by
    rcases g with ⟨k, i⟩ | ⟨e, i⟩ | ⟨e, i⟩
    · rw [hc]; exact Frame.eq_of_invariant hF (fun k => h (.corner k 0)) hu hf k k₀
    · rw [hw, hw', hf]; exact Frame.eq_of_invariant hF (fun k => h (.corner k 0)) hu hf e k₀
    · rw [hb, ← hhole _ _ (.over e)]
      exact Frame.eq_of_invariant hF (fun k => h (.corner k 0)) hu hf e k₀
  exact (key g).trans (key g').symm

/-- A function of the gaps, the black corners aside, that is unchanged along the seams of the
lower sphere and at every point is constant. -/
theorem eq_of_bottom_invariant [Fintype C] (hF : F.IsSpherical) {α : Sort*} (h : S.Gap → α)
    (hface : ∀ g g', S.FaceSeam g g' → h g = h g')
    (hfirst : ∀ e, h (.blackSide e 0) = h (.corner (Frame.flip e) 0))
    (hlast : ∀ e, h (.blackSide e (Fin.last _)) =
      h (.corner (Frame.flip (F.under e)) (Fin.last _)))
    (hjump : ∀ p, h (S.faceBefore p) = h (S.faceAfter p))
    (hjump' : ∀ l, h (S.holeBefore (.inl l)) = h (S.holeAfter (.inl l))) (g g' : S.Gap) :
    h g = h g' := by
  obtain ⟨hc, hw⟩ := S.eq_zero_of_face_jumps h hjump
  have hb : ∀ e i, h (.blackSide e i) = h (.blackSide e 0) := fun e =>
    eq_zero_of_eq_succ _ fun j => (hjump' ⟨e, j⟩).symm
  have hw' : ∀ e, h (.whiteSide e 0) = h (.corner (Frame.flip e) 0) := fun e => by
    have := hface _ _ (.over (Frame.flip e))
    rwa [Frame.flip_flip] at this
  have h1 : ∀ e, h (.corner (F.under e) 0) = h (.corner (Frame.flip e) 0) := fun e => by
    have := hface _ _ (.under (F.under e))
    rw [F.under.symm_apply_apply] at this
    rw [← hw', ← hw e (Fin.last _), ← this, hc (F.under e) (Fin.last _)]
  have h2 : ∀ e, h (.corner (Frame.flip (F.under e)) 0) = h (.corner (Frame.flip e) 0) :=
    fun e => by rw [← hfirst e, ← hb e (Fin.last _), hlast,
      hc (Frame.flip (F.under e)) (Fin.last _)]
  have hf : ∀ e, h (.corner (Frame.flip e) 0) = h (.corner e 0) := fun e => by
    rw [← F.under.apply_symm_apply e, h2, h1]
  have hu : ∀ e, h (.corner (F.under e) 0) = h (.corner e 0) := fun e => by rw [h1, hf]
  obtain ⟨k₀⟩ := hF.nonempty
  have key : ∀ g, h g = h (.corner k₀ 0) := fun g => by
    rcases g with ⟨k, i⟩ | ⟨e, i⟩ | ⟨e, i⟩
    · rw [hc]; exact Frame.eq_of_invariant hF (fun k => h (.corner k 0)) hu hf k k₀
    · rw [hw, hw', hf]; exact Frame.eq_of_invariant hF (fun k => h (.corner k 0)) hu hf e k₀
    · rw [hb, hfirst, hf]
      exact Frame.eq_of_invariant hF (fun k => h (.corner k 0)) hu hf e k₀
  exact (key g).trans (key g').symm

/-- A function of the gaps that is unchanged along the seams of the black faces and at their
points depends only on the black face. -/
theorem eq_of_hole_invariant {α : Sort*} (h : S.Gap → α)
    (hseam : ∀ g g', S.HoleSeam g g' → h g = h g')
    (hjump : ∀ p, h (S.holeBefore p) = h (S.holeAfter p)) :
    (∀ k i, h (.corner k i) = h (.corner k 0)) ∧
      (∀ e i, h (.blackSide e i) = h (.corner e 0)) ∧
      ∀ k l, F.blackFace k = F.blackFace l → h (.corner k 0) = h (.corner l 0) := by
  have hc : ∀ k i, h (.corner k i) = h (.corner k 0) := fun k =>
    eq_zero_of_eq_succ _ fun j => hjump (.inr ⟨k, j⟩)
  have hb : ∀ e i, h (.blackSide e i) = h (.corner e 0) := fun e i => by
    rw [hseam _ _ (.over e)]
    exact eq_zero_of_eq_succ (fun i => h (.blackSide e i))
      (fun j => (hjump (.inl ⟨e, j⟩)).symm) i
  have hnext : ∀ k, h (.corner (F.under k) 0) = h (.corner k 0) := fun k => by
    rw [← hb k (Fin.last _), hseam _ _ (.under k), hc (F.under k) (Fin.last _)]
  exact ⟨hc, hb, fun k l hkl =>
    congrArg (Quot.lift (fun k => h (.corner k 0)) fun a b (hab : F.under a = b) => by
      rw [← hab, hnext]) (Quot.eqvGen_sound (Quotient.exact hkl))⟩

end Marks

namespace ArcSystem

variable [Fintype C] {S : ArcSystem F}

/-- On a white face cut along chords that do not cross a function with opposite jumps at the two
ends of each chord is constant on each piece. -/
theorem eq_of_faceStep (hS : S.IsNonCrossing) {R : Type*} [CommRing R] [IsDomain R]
    (h : S.Gap → R) (hseam : ∀ g g', S.FaceSeam g g' → h g = h g')
    (hjump : ∀ p, h (S.faceAfter (S.faceMate p)) - h (S.faceBefore (S.faceMate p)) =
      -(h (S.faceAfter p) - h (S.faceBefore p))) {g g' : S.Gap} (hgg : S.FaceStep g g') :
    h g = h g' := by
  classical
  rcases hgg with hgg | ⟨p, rfl, rfl⟩
  · exact hseam _ _ hgg
  let G := {g : S.Gap // S.IsFaceGap g}
  let before : S.FaceItem → G := fun p => ⟨S.faceBefore p, by cases p <;> trivial⟩
  let after : S.FaceItem → G := fun p => ⟨S.faceAfter p, by cases p <;> trivial⟩
  refine IsFractionRing.injective R (FractionRing R) ?_
  refine eq_of_antisymm_jump (K := FractionRing R) (fun g g' : G => S.FaceSeam g.1 g'.1) before
    after S.faceMate S.faceMate_mate S.faceMate_ne
    (fun g => F.whiteFace (S.gapWhiteCorner g.1)) (fun p => ?_) (fun f hf hf' => ?_) ?_
    (fun g => algebraMap R (FractionRing R) (h g.1))
    (fun g g' h' => congrArg _ (hseam _ _ h')) (fun p => ?_) p
  · have hb : ∀ q, S.gapWhiteCorner (S.faceBefore q) = S.faceCorner q := fun q => by
      cases q <;> rfl
    have ha : ∀ q, S.gapWhiteCorner (S.faceAfter q) = S.faceCorner q := fun q => by
      cases q <;> rfl
    simp only [before, after, hb, ha]
    exact Quotient.sound (S.faceMate_same p)
  · let f' : S.Gap → FractionRing R := fun g => if hg : S.IsFaceGap g then f ⟨g, hg⟩ else 0
    have hpos : ∀ g : G, f' g.1 = f g := fun g => dif_pos g.2
    have hf₁ : ∀ g g', S.FaceSeam g g' → f' g = f' g' := by
      intro g g' hgg
      have hg : S.IsFaceGap g ∧ S.IsFaceGap g' := by cases hgg <;> exact ⟨trivial, trivial⟩
      exact (hpos ⟨g, hg.1⟩).trans ((hf _ _ hgg).trans (hpos ⟨g', hg.2⟩).symm)
    obtain ⟨hc, hw⟩ := S.eq_zero_of_face_jumps f' fun q => by
      exact (hpos (before q)).trans ((hf' q).trans (hpos (after q)).symm)
    have hend : ∀ k, f' (.whiteSide (F.under.symm k) 0) = f' (.corner k 0) := fun k => by
      rw [← hw _ (Fin.last _), ← hf₁ _ _ (.under k), hc]
    have hnext : ∀ k, f' (.corner (F.whiteNext k) 0) = f' (.corner k 0) := fun k => by
      rw [← hend k, ← hf₁ _ _ (.over (F.whiteNext k))]
      exact congrArg (fun e => f' (.whiteSide e 0)) (Frame.flip_flip (F.under.symm k))
    have hval : ∀ g : G, f g = f' (.corner (S.gapWhiteCorner g.1) 0) := by
      intro g
      have h₀ : f g = f' g.1 := (hpos g).symm
      rcases g with ⟨⟨k, i⟩ | ⟨e, i⟩ | ⟨e, i⟩, hg⟩
      · rw [h₀, hc]; rfl
      · rw [h₀, hw]
        have := hend (F.under e)
        rwa [F.under.symm_apply_apply] at this
      · exact hg.elim
    intro g g' hgg
    rw [hval, hval]
    exact congrArg (Quot.lift (fun k => f' (.corner k 0)) fun a b (hab : F.whiteNext a = b) => by
      rw [← hab, hnext]) (Quot.eqvGen_sound (Quotient.exact hgg))
  · refine Eq.trans ?_ hS
    congr 2
    exact funext fun g => funext fun g' => propext (or_congr_right
      ⟨fun ⟨q, h1, h2⟩ => ⟨q, congrArg Subtype.val h1, congrArg Subtype.val h2⟩,
        fun ⟨q, h1, h2⟩ => ⟨q, Subtype.ext h1, Subtype.ext h2⟩⟩)
  · simp only [← map_sub, ← map_neg]
    exact congrArg _ (hjump p)

end ArcSystem

namespace State

variable [Fintype C] {S : State F}

/-- On a black face cut along chords that do not cross a function with opposite jumps at the two
ends of each chord is constant on each piece. -/
theorem eq_of_holeStep (hS : S.IsNonCrossing) {R : Type*} [CommRing R] [IsDomain R]
    (h : S.Gap → R) (hseam : ∀ g g', S.HoleSeam g g' → h g = h g')
    (hjump : ∀ p, h (S.holeAfter (S.holeMate p)) - h (S.holeBefore (S.holeMate p)) =
      -(h (S.holeAfter p) - h (S.holeBefore p))) {g g' : S.Gap} (hgg : S.HoleStep g g') :
    h g = h g' := by
  classical
  rcases hgg with hgg | ⟨p, rfl, rfl⟩
  · exact hseam _ _ hgg
  let G := {g : S.Gap // S.IsHoleGap g}
  let before : S.HoleItem → G := fun p => ⟨S.holeBefore p, by cases p <;> trivial⟩
  let after : S.HoleItem → G := fun p => ⟨S.holeAfter p, by cases p <;> trivial⟩
  refine IsFractionRing.injective R (FractionRing R) ?_
  refine eq_of_antisymm_jump (K := FractionRing R) (fun g g' : G => S.HoleSeam g.1 g'.1) before
    after S.holeMate S.holeMate_mate S.holeMate_ne
    (fun g => F.blackFace (S.gapBlackCorner g.1)) (fun p => ?_) (fun f hf hf' => ?_) ?_
    (fun g => algebraMap R (FractionRing R) (h g.1))
    (fun g g' h' => congrArg _ (hseam _ _ h')) (fun p => ?_) p
  · have hb : ∀ q, S.gapBlackCorner (S.holeBefore q) = S.holeCorner q := fun q => by
      cases q <;> rfl
    have ha : ∀ q, S.gapBlackCorner (S.holeAfter q) = S.holeCorner q := fun q => by
      cases q <;> rfl
    simp only [before, after, hb, ha]
    exact Quotient.sound (S.holeMate_same p)
  · let f' : S.Gap → FractionRing R := fun g => if hg : S.IsHoleGap g then f ⟨g, hg⟩ else 0
    have hpos : ∀ g : G, f' g.1 = f g := fun g => dif_pos g.2
    have hf₁ : ∀ g g', S.HoleSeam g g' → f' g = f' g' := by
      intro g g' hgg
      have hg : S.IsHoleGap g ∧ S.IsHoleGap g' := by cases hgg <;> exact ⟨trivial, trivial⟩
      exact (hpos ⟨g, hg.1⟩).trans ((hf _ _ hgg).trans (hpos ⟨g', hg.2⟩).symm)
    have hj : ∀ q, f' (S.holeBefore q) = f' (S.holeAfter q) := fun q =>
      (hpos (before q)).trans ((hf' q).trans (hpos (after q)).symm)
    obtain ⟨hc, hw, hk⟩ := S.eq_of_hole_invariant f' hf₁ hj
    have hval : ∀ g : G, f g = f' (.corner (S.gapBlackCorner g.1) 0) := by
      intro g
      have h₀ : f g = f' g.1 := (hpos g).symm
      rcases g with ⟨⟨k, i⟩ | ⟨e, i⟩ | ⟨e, i⟩, hg⟩
      · rw [h₀, hc]; rfl
      · exact hg.elim
      · rw [h₀, hw]; rfl
    intro g g' hgg
    rw [hval, hval]
    exact hk _ _ hgg
  · refine Eq.trans ?_ hS.2
    congr 2
    exact funext fun g => funext fun g' => propext (or_congr_right
      ⟨fun ⟨q, h1, h2⟩ => ⟨q, congrArg Subtype.val h1, congrArg Subtype.val h2⟩,
        fun ⟨q, h1, h2⟩ => ⟨q, Subtype.ext h1, Subtype.ext h2⟩⟩)
  · simp only [← map_sub, ← map_neg]
    exact congrArg _ (hjump p)

end State

end Canon.Flyping
