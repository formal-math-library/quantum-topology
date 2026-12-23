/-
Classes of two maps on a set that extends another one.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleProductSet
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeTests

/-!
# Counting the classes of an extended base

The base of a group inside the parallelity bundle is that of some components of the bundle with
the cells of plates glued to some of their sides. Its classes of two maps are those of the bundle,
together with the new ones, less what changes on a small closed set.

## Main results

* `classesCount_eq_card`: what the count on lists counts.
* `numCircles_eq_add_off`, `numCircles_add_eq_of_agree_off`: classes of an extension.
* `PatternedComplex.Pattern.IsBundleClosed.sum_chiWeight`: the weights of a closed set add to the
  Euler characteristic of its base.
-/

namespace NormalSurfaces.Knottedness

open Function Relation StateCircles Finset

section Count

variable {α X : Type*} [DecidableEq α]

/-- **The count of classes on a list counts classes**, when the list holds every member once and
the lists of the classes are right on it. -/
theorem classesCount_eq_card {l : List α} (hl : l.Nodup) {cls : α → List α} {f : X → α}
    (hf : Injective f) (s : Setoid X) (hmem : ∀ a, a ∈ l ↔ ∃ x, f x = a)
    (hcls : ∀ x y, f y ∈ cls (f x) ↔ s x y) :
    classesCount cls l = Nat.card (Quotient s) := by
  classical
  set first := l.filter fun x => !(l.take (l.idxOf x)).any fun y => decide (y ∈ cls x) with hfirst
  have hsel : ∀ x, f x ∈ first ↔
      ∀ y, s x y → l.idxOf (f x) ≤ l.idxOf (f y) := by
    intro x
    simp only [hfirst, List.mem_filter, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
    constructor
    · rintro ⟨-, hx⟩ y hxy
      by_contra hlt
      refine hx (f y) ?_ ((hcls x y).2 hxy)
      exact List.mem_take_iff_idxOf_lt ((hmem _).2 ⟨y, rfl⟩) |>.2 (not_le.1 hlt)
    · intro hx
      refine ⟨(hmem _).2 ⟨x, rfl⟩, fun a ha hc => ?_⟩
      have hal := List.mem_of_mem_take ha
      obtain ⟨y, rfl⟩ := (hmem a).1 hal
      have := (List.mem_take_iff_idxOf_lt hal).1 ha
      exact absurd (hx y ((hcls x y).1 hc)) (not_le.2 this)
  have hnd : first.Nodup := hl.filter _
  rw [classesCount, ← hfirst, ← List.toFinset_card_of_nodup hnd, ← Nat.card_eq_finsetCard]
  have hpre : ∀ a : first.toFinset, ∃ x, f x = a.1 := fun a =>
    (hmem _).1 (List.mem_of_mem_filter (List.mem_toFinset.1 a.2))
  choose g hg using hpre
  refine Nat.card_eq_of_bijective (fun a => Quotient.mk s (g a)) ⟨fun a b e => ?_, fun q => ?_⟩
  · have hab : s (g a) (g b) := Quotient.exact e
    have ha := (hsel (g a)).1 ((hg a).symm ▸ List.mem_toFinset.1 a.2) _ hab
    have hb := (hsel (g b)).1 ((hg b).symm ▸ List.mem_toFinset.1 b.2) _ (s.symm' hab)
    rw [hg, hg] at ha hb
    exact Subtype.ext ((List.idxOf_inj (List.mem_of_mem_filter (List.mem_toFinset.1 a.2))).1
      (le_antisymm ha hb))
  · induction q using Quotient.inductionOn with
    | h x =>
      have hex : ∃ n, ∃ y, s x y ∧ l.idxOf (f y) = n := ⟨_, x, s.refl' x, rfl⟩
      obtain ⟨y, hxy, hy⟩ := Nat.find_spec hex
      have hyf : f y ∈ first := (hsel y).2 fun z hyz =>
        hy ▸ Nat.find_min' hex ⟨z, s.trans' hxy hyz, rfl⟩
      refine ⟨⟨f y, List.mem_toFinset.2 hyf⟩, Quotient.sound ?_⟩
      rw [hf (hg ⟨f y, List.mem_toFinset.2 hyf⟩)]
      exact s.symm' hxy

end Count

section Extend

variable {X B : Type*} [Finite X] [Finite B]

/-- Classes of an extension that keeps the old ones apart: those and the ones off the old set. -/
theorem card_quotient_eq_add_off (s : Setoid X) (r : Setoid B) (ι : B → X)
    (hι : ∀ a b, s (ι a) (ι b) ↔ r a b) :
    Nat.card (Quotient s) = Nat.card (Quotient r) + Nat.card (Quotient
      (s.comap (Subtype.val : {x // ∀ b, ¬ s x (ι b)} → X))) := by
  rw [← Nat.card_sum]
  let F : Quotient r ⊕ Quotient (s.comap (Subtype.val : {x // ∀ b, ¬ s x (ι b)} → X)) →
      Quotient s :=
    Sum.elim (Quotient.map ι fun a b h => (hι a b).2 h) (Quotient.map Subtype.val fun _ _ h => h)
  refine (Nat.card_eq_of_bijective F ⟨?_, fun q => ?_⟩).symm
  · rintro (p | p) (q | q) e <;> induction p using Quotient.inductionOn <;>
      induction q using Quotient.inductionOn <;> rename_i x y
    · exact congrArg Sum.inl (Quotient.sound ((hι x y).1 (Quotient.exact e)))
    · exact absurd (s.symm' (Quotient.exact e)) (y.2 x)
    · exact absurd (Quotient.exact e) (x.2 y)
    · exact congrArg Sum.inr (Quotient.sound (Quotient.exact e :))
  · induction q using Quotient.inductionOn with
    | h x =>
      by_cases hx : ∀ b, ¬ s x (ι b)
      · exact ⟨.inr (Quotient.mk _ ⟨x, hx⟩), rfl⟩
      · simp only [not_forall, not_not] at hx
        obtain ⟨b, hb⟩ := hx
        exact ⟨.inl (Quotient.mk _ b), Quotient.sound (s.symm' hb)⟩

variable {a b : B → B} {a' b' : X → X} {ι : B → X}

/-- **Classes of maps that extend two maps**: those of the old maps, and those off the image. -/
theorem numCircles_eq_add_off (hι : Injective ι) (ha : ∀ x, a' (ι x) = ι (a x))
    (hb : ∀ x, b' (ι x) = ι (b x)) (hao : ∀ v, a' v ∈ Set.range ι → v ∈ Set.range ι)
    (hbo : ∀ v, b' v ∈ Set.range ι → v ∈ Set.range ι) :
    numCircles a' b' = numCircles a b + Nat.card (Quotient ((circleSetoid a' b').comap
      (Subtype.val : {v // v ∉ Set.range ι} → X))) := by
  have key : ∀ u v, circleSetoid a' b' u v → (u ∈ Set.range ι ↔ v ∈ Set.range ι) ∧
      ∀ x y, ι x = u → ι y = v → circleSetoid a b x y := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · refine ⟨⟨?_, hao u⟩, fun x y ex ey => ?_⟩
        · rintro ⟨x, rfl⟩
          exact ⟨a x, (ha x).symm⟩
        · subst ex
          rw [ha] at ey
          rw [hι ey]
          exact circleSetoid_left a b x
      · refine ⟨⟨?_, hbo u⟩, fun x y ex ey => ?_⟩
        · rintro ⟨x, rfl⟩
          exact ⟨b x, (hb x).symm⟩
        · subst ex
          rw [hb] at ey
          rw [hι ey]
          exact circleSetoid_right a b x
    | refl u => exact ⟨Iff.rfl, fun x y ex ey => hι (ex.trans ey.symm) ▸ Setoid.refl' _ x⟩
    | symm u v _ ih => exact ⟨ih.1.symm, fun x y ex ey => Setoid.symm' _ (ih.2 y x ey ex)⟩
    | trans u v w _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun x y ex ey => ?_⟩
      obtain ⟨z, hz⟩ := ih.1.1 ⟨x, ex⟩
      exact Setoid.trans' _ (ih.2 x z ex hz) (ih'.2 z y hz ey)
  have hmap : ∀ x y, circleSetoid a b x y → circleSetoid a' b' (ι x) (ι y) := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact ha x ▸ circleSetoid_left a' b' _
      · exact hb x ▸ circleSetoid_right a' b' _
    | refl x => exact Setoid.refl' _ _
    | symm x y _ ih => exact Setoid.symm' _ ih
    | trans x y z _ _ ih ih' => exact Setoid.trans' _ ih ih'
  rw [numCircles, card_quotient_eq_add_off (circleSetoid a' b') (circleSetoid a b) ι
    fun x y => ⟨fun h => (key _ _ h).2 x y rfl rfl, hmap x y⟩, numCircles]
  refine congrArg _ (Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun v =>
    ⟨fun hv hr => ?_, fun hv x h => hv ((key _ _ h).1.2 ⟨x, rfl⟩)⟩) fun _ _ => Iff.rfl))
  obtain ⟨x, rfl⟩ := hr
  exact hv x (Setoid.refl' _ _)

/-- **Classes of maps that agree with two maps off a closed set**: only the classes in the set
change. -/
theorem numCircles_add_eq_of_agree_off (hι : Injective ι) {K : Set X}
    (hKa : ∀ v, a' v ∈ K ↔ v ∈ K) (hKb : ∀ v, b' v ∈ K ↔ v ∈ K)
    (hKa₀ : ∀ x, ι (a x) ∈ K ↔ ι x ∈ K) (hKb₀ : ∀ x, ι (b x) ∈ K ↔ ι x ∈ K)
    (hout : ∀ v ∉ K, v ∈ Set.range ι) (ha : ∀ x, ι x ∉ K → a' (ι x) = ι (a x))
    (hb : ∀ x, ι x ∉ K → b' (ι x) = ι (b x)) :
    numCircles a' b' + Nat.card (Quotient ((circleSetoid a b).comap
        (Subtype.val : {x // ι x ∈ K} → B))) =
      numCircles a b + Nat.card (Quotient ((circleSetoid a' b').comap
        (Subtype.val : K → X))) := by
  have hs : (circleSetoid a' b').IsSaturated K := fun u v e hu => cast
    (circleSetoid_le (r := Setoid.ker fun w => w ∈ K) (fun w => propext (hKa w).symm)
      (fun w => propext (hKb w).symm) e) hu
  have hr : (circleSetoid a b).IsSaturated {x | ι x ∈ K} := fun u v e hu => cast
    (circleSetoid_le (r := Setoid.ker fun w => ι w ∈ K) (fun w => propext (hKa₀ w).symm)
      (fun w => propext (hKb₀ w).symm) e) hu
  have key : ∀ u v, circleSetoid a' b' u v →
      (u ∈ K ↔ v ∈ K) ∧ ∀ x y, ι x = u → ι y = v → ι x ∉ K → circleSetoid a b x y := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · refine ⟨(hKa u).symm, fun x y ex ey hx => ?_⟩
        subst ex
        rw [ha x hx] at ey
        rw [hι ey]
        exact circleSetoid_left a b x
      · refine ⟨(hKb u).symm, fun x y ex ey hx => ?_⟩
        subst ex
        rw [hb x hx] at ey
        rw [hι ey]
        exact circleSetoid_right a b x
    | refl u => exact ⟨Iff.rfl, fun x y ex ey _ => hι (ex.trans ey.symm) ▸ Setoid.refl' _ x⟩
    | symm u v _ ih =>
      exact ⟨ih.1.symm, fun x y ex ey hx => Setoid.symm' _ (ih.2 y x ey ex fun hy =>
        hx (ex ▸ ih.1.1 (ey ▸ hy)))⟩
    | trans u v w _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun x y ex ey hx => ?_⟩
      have hv : v ∉ K := fun h => hx (ex ▸ ih.1.2 h)
      obtain ⟨z, hz⟩ := hout v hv
      exact Setoid.trans' _ (ih.2 x z ex hz hx) (ih'.2 z y hz ey (hz ▸ hv))
  have hmap : ∀ x y, circleSetoid a b x y → (ι x ∈ K ↔ ι y ∈ K) ∧
      (ι x ∉ K → circleSetoid a' b' (ι x) (ι y)) := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact ⟨(hKa₀ x).symm, fun hx => ha x hx ▸ circleSetoid_left a' b' _⟩
      · exact ⟨(hKb₀ x).symm, fun hx => hb x hx ▸ circleSetoid_right a' b' _⟩
    | refl x => exact ⟨Iff.rfl, fun _ => Setoid.refl' _ _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy => Setoid.symm' _ (ih.2 (hy ∘ ih.1.1))⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx => Setoid.trans' _ (ih.2 hx) (ih'.2 (hx ∘ ih.1.2))⟩
  have hcompl : Nat.card (Quotient ((circleSetoid a b).comap
      (Subtype.val : ({x | ι x ∈ K}ᶜ : Set B) → B))) =
      Nat.card (Quotient ((circleSetoid a' b').comap (Subtype.val : (Kᶜ : Set X) → X))) := by
    refine Nat.card_eq_of_bijective (Quotient.map (fun x => ⟨ι x.1, x.2⟩)
      fun x y h => (hmap x.1 y.1 h).2 x.2) ⟨?_, fun q => ?_⟩
    · intro p q e
      induction p using Quotient.inductionOn
      induction q using Quotient.inductionOn
      rename_i x y
      exact Quotient.sound ((key _ _ (Quotient.exact e :)).2 x.1 y.1 rfl rfl x.2)
    · induction q using Quotient.inductionOn with
      | h v =>
        obtain ⟨x, hx⟩ := hout v.1 v.2
        exact ⟨Quotient.mk _ ⟨x, fun h => v.2 (hx ▸ h)⟩, congrArg _ (Subtype.ext hx)⟩
  rw [numCircles, numCircles, card_quotient_eq_add_of_isSaturated _ hs,
    card_quotient_eq_add_of_isSaturated _ hr, hcompl]
  change _ + Nat.card (Quotient ((circleSetoid a b).comap
    (Subtype.val : ({x | ι x ∈ K} : Set B) → B))) = _
  omega

end Extend

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern}

/-- **The weights of a closed set of parallel gaps add to the Euler characteristic of its base.** -/
theorem IsBundleClosed.sum_chiWeight {s : Finset (Place P.count)} (h : P.IsBundleClosed s)
    (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) :
    ∑ x ∈ s, P.chiWeight x = P.baseEuler s := by
  classical
  have closed : ∀ (a b : Place P.count → Place P.count), (∀ z, z ∈ s ↔ a z ∈ s) →
      (∀ z, z ∈ s ↔ b z ∈ s) → ∀ z ∈ s, ∀ w, circleSetoid a b z w → w ∈ s :=
    fun a b ha hb z hz w hzw => cast (circleSetoid_le (r := Setoid.ker fun u => u ∈ s)
      (fun u => propext (ha u)) (fun u => propext (hb u)) hzw) hz
  have hV := card_classes_eq_card_least (a := P.flipGap) (b := P.glueIn) Sigma.fst s
    (closed _ _ h.mem_flipGap_iff h.mem_glueIn_iff)
    (fun z _ w h' e => eq_of_circleSetoid_glueIn h' e)
  have hE := card_classes_eq_card_least (a := P.mateIn) (b := P.glueIn) Sigma.fst s
    (closed _ _ h.mem_mateIn_iff h.mem_glueIn_iff)
    (fun z hz w h' e => eq_of_circleSetoid_mateIn_glueIn hedge (h.parallel z hz) h' e)
  have hF := card_classes_eq_card_least (a := P.flipGap) (b := P.mateIn) Sigma.fst s
    (closed _ _ h.mem_flipGap_iff h.mem_mateIn_iff)
    (fun z _ w h' e => eq_of_circleSetoid_mateIn hedge h' e)
  rw [baseEuler, hV, hE, hF, card_filter, card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun z hz => by rw [chiWeight, if_pos (h.parallel z hz)]

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
