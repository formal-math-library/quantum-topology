import Canon.Other.Proofs.Lemmas.Knot.Flyping.ChordContraction
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Chords
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedSystem

/-!
# The chords of the pushed system do not cross

Round a white face the points of the pushed system come in the order of the points from which
they come. The chords of the pushed system are those of the state with the chords of the curve
deleted and the joined ends, which then follow each other, connected. So they do not cross.

## Main results

* `Canon.Flyping.ArcSystem.isNonCrossing_iff_faceTurn`: not crossing, counted on points alone.
* `Canon.Flyping.Leaf.isFirstReturn_faceTurn_origin`: the origin keeps the cyclic orders.
* `Canon.Flyping.Leaf.isNonCrossing_pushedSystem`
-/

namespace Canon.Flyping

open Function Relation

variable {C : Type} {F : Frame C}

/-- The placed points come in the order that a map of subdivided circles keeps. -/
theorem isFirstReturn_of_map {P Q κ : Type} {τ : Equiv.Perm P} {τ' : Equiv.Perm Q} {pos : κ → Q}
    {f : κ → P} {g : Equiv.Perm κ} (hg : IsFirstReturn τ' pos g) (hf : Injective f) (φ : Q → P)
    (hφ : ∀ x, φ (pos x) = f x)
    (hitem : ∀ x, ∃ n, τ^[n] (τ (f x)) = φ (τ' (pos x)) ∧
      ∀ i < n, τ^[i] (τ (f x)) ∉ Set.range f)
    (hfree : ∀ q ∉ Set.range pos, ∃ n, τ^[n] (φ q) = φ (τ' q) ∧
      ∀ i < n, τ^[i] (φ q) ∉ Set.range f) :
    IsFirstReturn τ f g := by
  refine ⟨hf, fun x => ?_⟩
  obtain ⟨k, hk, hk', hj⟩ := hg.exists_iterate x
  have key : ∀ l, l + 1 ≤ k → ∃ n, τ^[n] (τ (f x)) = φ (τ'^[l + 1] (pos x)) ∧
      ∀ i < n, τ^[i] (τ (f x)) ∉ Set.range f := fun l hl => by
    induction l with
    | zero => exact hitem x
    | succ l ih =>
      obtain ⟨n, hn, hn'⟩ := ih (by omega)
      obtain ⟨n', hn₁, hn₁'⟩ := hfree _ (hj (l + 1) l.succ_pos (by omega))
      refine ⟨n' + n, by rw [iterate_add_apply, hn, hn₁, ← iterate_succ_apply' τ'], fun i hi => ?_⟩
      rcases Nat.lt_or_ge i n with h | h
      · exact hn' i h
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + n := ⟨i - n, by omega⟩
        rw [iterate_add_apply, hn]
        exact hn₁' i (by omega)
  obtain ⟨n, hn, hn'⟩ := key (k - 1) (by omega)
  rw [Nat.sub_add_cancel hk, hk', hφ] at hn
  refine ⟨n + 1, n.succ_pos, by rwa [iterate_succ_apply], fun j hj0 hjk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [iterate_succ_apply]
  exact hn' j (by omega)

/-- A permutation leads from one point to another past no point of a set. -/
def Reaches {P : Type} (τ : Equiv.Perm P) (K : Set P) (a b : P) : Prop :=
  ∃ n, τ^[n] a = b ∧ ∀ i < n, τ^[i] a ∉ K

theorem Reaches.refl {P : Type} (τ : Equiv.Perm P) (K : Set P) (a : P) : Reaches τ K a a :=
  ⟨0, rfl, fun _ h => by omega⟩

theorem Reaches.step {P : Type} (τ : Equiv.Perm P) {K : Set P} {a : P} (h : a ∉ K) :
    Reaches τ K a (τ a) :=
  ⟨1, rfl, fun i hi => by obtain rfl : i = 0 := by omega
                          exact h⟩

theorem Reaches.trans {P : Type} {τ : Equiv.Perm P} {K : Set P} {a b c : P}
    (h : Reaches τ K a b) (h' : Reaches τ K b c) : Reaches τ K a c := by
  obtain ⟨n, hn, hn'⟩ := h
  obtain ⟨l, hl, hl'⟩ := h'
  refine ⟨l + n, by rw [iterate_add_apply, hn, hl], fun i hi => ?_⟩
  rcases Nat.lt_or_ge i n with h | h
  · exact hn' i h
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + n := ⟨i - n, by omega⟩
    rw [iterate_add_apply, hn]
    exact hl' i (by omega)

theorem Reaches.mono {P : Type} {τ : Equiv.Perm P} {K K' : Set P} {a b : P}
    (h : Reaches τ K a b) (hK : K' ⊆ K) : Reaches τ K' a b :=
  h.imp fun _ h => ⟨h.1, fun i hi hm => h.2 i hi (hK hm)⟩

/-- Along a path of a permutation without points of a set. -/
theorem Reaches.path {P : Type} {τ : Equiv.Perm P} {K : Set P} (γ : ℕ → P) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → τ (γ i) = γ (i + 1) ∧ γ i ∉ K) :
    Reaches τ K (γ a) (γ b) := by
  induction b with
  | zero => rw [Nat.le_zero.1 hab]; exact .refl _ _ _
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact .refl _ _ _
    obtain ⟨h1, h2⟩ := h b (by omega) (by omega)
    exact (ih (by omega) fun i hi hi' => h i hi (by omega)).trans (h1 ▸ .step _ h2)

theorem Reaches.iterate {P κ : Type} {τ : Equiv.Perm P} {K : Set P} {pos : κ → P}
    {ρ : Equiv.Perm κ} {x y : κ} (h : Reaches τ K (τ (pos x)) (pos y))
    (hρ : IsFirstReturn τ pos ρ) :
    ∃ l, ρ^[l + 1] x = y ∧ ∀ i < l, pos (ρ^[i + 1] x) ∉ K := by
  obtain ⟨n, hn, hn'⟩ := h
  obtain ⟨l, hl, hl', hli⟩ := exists_iterate_between hρ n.succ_pos
    (by rwa [iterate_succ_apply])
  refine ⟨l - 1, by rwa [Nat.sub_add_cancel hl], fun i hi => ?_⟩
  obtain ⟨j, hj, hjn, hj'⟩ := hli (i + 1) i.succ_pos (by omega)
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [← hj', iterate_succ_apply]
  exact hn' j (by omega)

namespace ArcSystem

variable [Finite C] (S : ArcSystem F)

/-- The gaps round white faces. -/
noncomputable def facePerm : Equiv.Perm {g // S.IsFaceGap g} :=
  have : Finite S.Gap := Finite.of_equiv _ S.gapEquiv.symm
  Equiv.ofBijective S.faceNext (Finite.injective_iff_bijective.1 S.faceNext_injective)

theorem facePerm_apply (g : {g // S.IsFaceGap g}) : S.facePerm g = S.faceNext g := rfl

theorem exists_faceTurn : ∃ g, IsFirstReturn S.facePerm S.beforeGap g :=
  have : Finite S.Gap := Finite.of_equiv _ S.gapEquiv.symm
  exists_isFirstReturn _ S.beforeGap_injective

/-- The next point round a white face. -/
noncomputable def faceTurn : Equiv.Perm S.FaceItem := S.exists_faceTurn.choose

theorem isFirstReturn_faceTurn : IsFirstReturn S.facePerm S.beforeGap S.faceTurn :=
  S.exists_faceTurn.choose_spec

/-- The chords do not cross exactly when the points alone give as many pieces as faces and
chords. -/
theorem isNonCrossing_iff_faceTurn :
    S.IsNonCrossing ↔ 2 * classCount (fun a b => (S.faceTurn * S.faceMate) a = b) =
      Nat.card S.FaceItem + 2 * classCount (fun a b => S.faceTurn a = b) := by
  have : Finite S.Gap := Finite.of_equiv _ S.gapEquiv.symm
  have hseam : ∀ g g' : {g // S.IsFaceGap g}, S.FaceSeam g.1 g'.1 ↔
      S.facePerm g = g' ∧ ∀ p, S.beforeGap p ≠ g := fun g g' =>
    ⟨fun h => ⟨S.faceNext_of_faceSeam h, fun p hp => S.beforeGap_ne_of_faceSeam p (hp ▸ h)⟩,
      fun ⟨hg', hg⟩ => hg' ▸ (S.faceSeam_faceNext g).resolve_left fun ⟨p, hp⟩ => hg p hp⟩
  have hstep : (fun g g' : {g // S.IsFaceGap g} => S.FaceStep g.1 g'.1) = fun g g' =>
      S.FaceSeam g.1 g'.1 ∨
        ∃ p, g = S.beforeGap p ∧ g' = S.facePerm (S.beforeGap (S.faceMate p)) := by
    ext g g'
    refine or_congr Iff.rfl (exists_congr fun p => and_congr ?_ ?_)
    · rw [← S.beforeGap_val, Subtype.ext_iff]
    · rw [Subtype.ext_iff, facePerm_apply, S.faceNext_beforeGap]
  have key := classCount_step_add S.isFirstReturn_faceTurn S.faceMate_mate hseam
  have hV : classCount (fun a b => S.facePerm a = b) = F.numWhite := S.classCount_faceNext
  unfold IsNonCrossing
  rw [hstep]
  omega

end ArcSystem

namespace Leaf

open ArcSystem

variable [Finite C] {S : State F} (L : Leaf S)

/-- The origin of the side `k.2` of a pushed event, as an event. -/
noncomputable def stayingOrigin (k : C × Bool) (i : Fin (L.pushedSystem.numEvents k.1)) :
    Fin (S.numEvents k.1) :=
  L.eventOrigin k (L.stayingEvent k.1 i)

theorem origin_inr (k : C × Bool) (i : Fin (L.pushedSystem.numEvents k.1)) :
    L.origin (.inr ⟨k, i⟩) = .inr ⟨k, L.stayingOrigin k i⟩ := rfl

theorem origin_inl_back {e : C × Bool} {i : Fin (L.pushedSystem.numEnds e)}
    {j : Fin (S.numEvents (F.under e).1)} (hp : (L.place e i : ℕ) = S.numEnds e + 1)
    (hj : L.lastEnd (F.under e).1 = some j) :
    L.origin (.inl ⟨e, i⟩) = .inr ⟨F.under e, j⟩ := by
  simp [origin, hp, hj]

/-- The event at which the run from the over point at the corner `k` stops, when its survivor is
in that corner. -/
def IsFrontEnd (k : C × Bool) (l : Fin (S.numEvents k.1)) : Prop :=
  L.firstEnd k.1 = some l ∧ L.InRun k.1 0 ∧ L.survivor k.1 l = k.2

/-- The event at which the run to the under point at the corner `k` starts, when its survivor is
in that corner. -/
def IsBackEnd (k : C × Bool) (l : Fin (S.numEvents k.1)) : Prop :=
  L.lastEnd k.1 = some l ∧ L.InRun k.1 (Fin.last _) ∧ L.survivor k.1 l = k.2

omit [Finite C] in
/-- An event inside a run that is no end of it is on the curve. -/
theorem curve_of_inRun {k : C × Bool} {x : Fin (S.numEvents k.1)} (hx : ¬ L.IsRunEnd k.1 x)
    (hin : L.InRun k.1 x.castSucc) : L.Curve (.inl (.inr ⟨k, x⟩)) := by
  by_contra hc
  refine L.not_inRun_of_not_onCurve ?_ ?_ hin <;>
  · intro h
    simp only [IsRunEnd, not_not] at hx
    obtain ⟨c, _ | _⟩ := k <;> first | exact hc h | exact hc (hx.1 h) | exact hc (hx.2 h)

omit [Finite C] in
/-- Between the ends of a run all events are on the curve. -/
theorem curve_between {k : C × Bool} {j j' x : Fin (S.numEvents k.1)}
    (hs : L.IsRunStart k.1 j) (hn : L.nextEnd k.1 j = some j') (hjx : j < x) (hxj : x < j') :
    L.Curve (.inl (.inr ⟨k, x⟩)) := by
  obtain ⟨-, -, hmin⟩ := L.nextEnd_spec hn
  refine L.curve_of_inRun (fun h => ((hmin x h hjx).trans_lt hxj).false)
    ((L.inRun_iff_of_no_end k.1 (Fin.succ_le_castSucc_iff.2 hjx) fun y hy hy' he => ?_).2 hs.2)
  exact ((hmin y he (Fin.succ_le_castSucc_iff.1 hy)).trans_lt
    ((Fin.succ_le_castSucc_iff.1 hy').trans hxj)).false

/-- Along a corner the origins of the pushed events increase. -/
theorem stayingOrigin_strictMono (k : C × Bool) : StrictMono (L.stayingOrigin k) := by
  intro i i' h
  set a := L.stayingEvent k.1 i
  set b := L.stayingEvent k.1 i'
  have hab : a < b := ((L.stayingEvents k.1).orderEmbOfFin rfl).strictMono h
  have hle : b ≤ L.stayingOrigin k i' := by
    unfold stayingOrigin eventOrigin
    split_ifs with hc
    · cases hn : L.nextEnd k.1 b with
      | none => simp [b]
      | some j => simpa [b, hn] using (L.nextEnd_spec hn).2.1.le
    · exact le_rfl
  refine lt_of_lt_of_le ?_ hle
  unfold stayingOrigin eventOrigin
  split_ifs with hc
  · cases hn : L.nextEnd k.1 a with
    | none => simpa [a, hn] using hab
    | some j =>
      obtain ⟨hje, haj, hmin⟩ := L.nextEnd_spec hn
      have hstop := L.isRunStop_nextEnd hc.1 hn
      simp only [a] at hn ⊢
      simp only [Option.getD_some]
      rcases L.staysEvent_stayingEvent k.1 i' with ⟨hf, ht⟩ | ⟨hs, -⟩
      · refine lt_of_not_ge fun hbj => L.not_inRun_of_not_onCurve hf ht ?_
        refine (L.inRun_iff_of_no_end k.1 (Fin.succ_le_castSucc_iff.2 hab)
          fun l hl hl' he => ?_).2 hc.1.2
        exact absurd ((hmin l he (Fin.succ_le_castSucc_iff.1 hl)).trans_lt
          (Fin.succ_le_castSucc_iff.1 hl')) (not_lt.2 hbj)
      · refine lt_of_le_of_ne (hmin b hs.1 hab) fun e => ?_
        exact L.not_isRunStart_and_isRunStop _ _ ⟨hs, by rw [e] at hstop; exact hstop⟩
  · exact hab

/-- The front comes before every pushed event of its corner. -/
theorem IsFrontEnd.lt_stayingOrigin {k : C × Bool} {l : Fin (S.numEvents k.1)}
    (h : L.IsFrontEnd k l) (i : Fin (L.pushedSystem.numEvents k.1)) :
    l < L.stayingOrigin k i := by
  obtain ⟨hl, hr, -⟩ := h
  have hmin := (L.firstEnd_spec hl).2
  have hstop := L.isRunStop_firstEnd hl hr
  obtain ⟨j, ho, hc⟩ := L.origin_inr_cases k i
  rw [origin_inr] at ho
  cases ho
  rcases hc with ⟨he, hne, -⟩ | ⟨-, hs, -⟩ | ⟨hs, hn, -⟩
  · refine lt_of_not_ge fun hjl => ?_
    rw [he] at hjl hne
    rcases L.staysEvent_stayingEvent k.1 i with ⟨hf, ht⟩ | ⟨hs, -⟩
    · refine L.not_inRun_of_not_onCurve hf ht ((L.inRun_iff_of_no_end k.1 (Fin.zero_le _)
        fun x _ hx hxe => ?_).2 hr)
      exact absurd ((hmin x hxe).trans_lt (Fin.succ_le_castSucc_iff.1 hx)) (not_lt.2 hjl)
    · exact hne hs.1
  · exact lt_of_le_of_ne (hmin _ hs.1) fun e =>
      L.not_isRunStart_and_isRunStop _ _ ⟨hs, e ▸ hstop⟩
  · exact (hmin _ hs.1).trans_lt (L.nextEnd_spec hn).2.1

/-- The back comes after every pushed event of its corner. -/
theorem IsBackEnd.stayingOrigin_lt {k : C × Bool} {l : Fin (S.numEvents k.1)}
    (h : L.IsBackEnd k l) (i : Fin (L.pushedSystem.numEvents k.1)) :
    L.stayingOrigin k i < l := by
  obtain ⟨hl, hr, -⟩ := h
  obtain ⟨hle, hmax⟩ := L.lastEnd_spec hl
  obtain ⟨hstart, hnone⟩ := L.isRunStart_lastEnd hl hr
  obtain ⟨j, ho, hc⟩ := L.origin_inr_cases k i
  rw [origin_inr] at ho
  cases ho
  rcases hc with ⟨he, hne, -⟩ | ⟨-, hs, -, j', hn, -⟩ | ⟨hs, hn, -⟩
  · refine lt_of_not_ge fun hjl => ?_
    rw [he] at hjl hne
    rcases L.staysEvent_stayingEvent k.1 i with ⟨hf, ht⟩ | ⟨hs, -⟩
    · refine L.not_inRun_of_not_onCurve hf ht ((L.inRun_iff_of_no_end k.1 (Fin.le_last _)
        fun x hx _ hxe => ?_).1 hr)
      rcases eq_or_lt_of_le hjl with e | hlt
      · exact hne (e ▸ hle)
      · exact absurd ((hlt.trans_le (Fin.castSucc_le_castSucc_iff.1 hx))) (not_lt.2 (hmax x hxe))
    · exact hne hs.1
  · refine lt_of_le_of_ne (hmax _ hs.1) fun e => ?_
    rw [e, hnone] at hn
    cases hn
  · exact lt_of_le_of_ne (hmax _ (L.nextEnd_spec hn).1) fun e =>
      L.not_isRunStart_and_isRunStop _ _ ⟨hstart, e ▸ L.isRunStop_nextEnd hs hn⟩

omit [Finite C] in
/-- The front comes before the back. -/
theorem IsFrontEnd.lt_back {k : C × Bool} {l l' : Fin (S.numEvents k.1)}
    (h : L.IsFrontEnd k l) (h' : L.IsBackEnd k l') : l < l' :=
  lt_of_le_of_ne ((L.firstEnd_spec h.1).2 _ (L.lastEnd_spec h'.1).1) fun e =>
    L.not_isRunStart_and_isRunStop _ _
      ⟨(L.isRunStart_lastEnd h'.1 h'.2.1).1, e ▸ L.isRunStop_firstEnd h.1 h.2.1⟩

omit [Finite C] in
/-- Below the front all sides of events are on the curve. -/
theorem IsFrontEnd.curve_below {k : C × Bool} {l x : Fin (S.numEvents k.1)}
    (h : L.IsFrontEnd k l) (b : Bool) (hx : x < l) : L.Curve (.inl (.inr ⟨(k.1, b), x⟩)) :=
  L.curve_of_inRun (fun he => (((L.firstEnd_spec h.1).2 x he).trans_lt hx).false)
    ((L.inRun_iff_of_no_end k.1 (Fin.zero_le _) fun y _ hy he =>
      (((L.firstEnd_spec h.1).2 y he).trans_lt
        ((Fin.succ_le_castSucc_iff.1 hy).trans hx)).false).2 h.2.1)

omit [Finite C] in
/-- Above the back all sides of events are on the curve. -/
theorem IsBackEnd.curve_above {k : C × Bool} {l x : Fin (S.numEvents k.1)}
    (h : L.IsBackEnd k l) (b : Bool) (hx : l < x) : L.Curve (.inl (.inr ⟨(k.1, b), x⟩)) :=
  L.curve_of_inRun (fun he => (((L.lastEnd_spec h.1).2 x he).trans_lt' hx).false)
    ((L.inRun_iff_of_no_end k.1 (Fin.le_last _) fun y hy _ he =>
      ((((Fin.castSucc_le_castSucc_iff.1 hy).trans ((L.lastEnd_spec h.1).2 y he))).trans_lt
        hx).false).1 h.2.1)

/-- The kept points of a corner are the front, the back and the pushed events. -/
theorem kept_cases {k : C × Bool} {l : Fin (S.numEvents k.1)}
    (h : (.inr ⟨k, l⟩ : S.FaceItem) ∈ Set.range L.origin) :
    L.IsFrontEnd k l ∨ L.IsBackEnd k l ∨ ∃ i, L.stayingOrigin k i = l := by
  obtain ⟨⟨e, i⟩ | ⟨k', i⟩, h⟩ := h
  · rcases L.origin_inl_cases e i with
      ⟨j, -, hj, hr, hσ, ho⟩ | ⟨j, -, hj, hr, hσ, ho⟩ | ⟨p, -, -, ho⟩ <;> rw [ho] at h <;> cases h
    · exact .inl ⟨hj, hr, hσ⟩
    · exact .inr (.inl ⟨hj, hr, hσ⟩)
  · change (.inr ⟨k', L.stayingOrigin k' i⟩ : S.FaceItem) = _ at h
    cases h
    exact .inr (.inr ⟨i, rfl⟩)

/-- One gap reaches another round a white face past no kept point. -/
abbrev Reach (a b : {g // S.IsFaceGap g}) : Prop :=
  Reaches S.facePerm (Set.range (S.beforeGap ∘ L.origin)) a b

theorem reach_next {a : {g // S.IsFaceGap g}} (h : a ∉ Set.range (S.beforeGap ∘ L.origin)) :
    L.Reach a (S.faceNext a) :=
  Reaches.step _ h

omit [Finite C] in
/-- A seam is no gap before a point. -/
theorem seam_free {a : {g // S.IsFaceGap g}} (h : S.FaceSeam a.1 (S.faceNext a).1) :
    a ∉ Set.range (S.beforeGap ∘ L.origin) := fun ⟨_, hx⟩ =>
  S.beforeGap_ne_of_faceSeam _ (hx ▸ h)

/-- The gap at a height on a corner. -/
abbrev cornerGap (k : C × Bool) (a : Fin (S.numEvents k.1 + 1)) : {g // S.IsFaceGap g} :=
  ⟨.corner k a, trivial⟩

/-- The gap at a height on the white side of an edge. -/
abbrev sideGap (e : C × Bool) (a : Fin (S.numEnds e + 1)) : {g // S.IsFaceGap g} :=
  ⟨.whiteSide e a, trivial⟩

/-- Across the seam at an over end. -/
theorem reach_seam_over (e : C × Bool) :
    L.Reach (sideGap e 0) (cornerGap (Frame.flip e) 0) := by
  have en : S.faceNext (sideGap e 0) = cornerGap (Frame.flip e) 0 := by simp [faceNext]
  refine en ▸ L.reach_next (L.seam_free ?_)
  rw [en]
  have h := Marks.FaceSeam.over (S := S.toMarks) (Frame.flip e)
  rwa [S.whiteSide_flip_flip] at h

/-- Across the seam at an under end. -/
theorem reach_seam_under (e : C × Bool) :
    L.Reach (cornerGap (F.under e) (Fin.last _)) (sideGap e (Fin.last _)) := by
  have en : S.faceNext (cornerGap (F.under e) (Fin.last _)) = sideGap e (Fin.last _) := by
    refine Subtype.ext ?_
    simp only [faceNext, Fin.lastCases_last]
    exact S.whiteSide_symm_under e
  refine en ▸ L.reach_next (L.seam_free ?_)
  rw [en]
  have h := Marks.FaceSeam.under (S := S.toMarks) (F.under e)
  rwa [S.whiteSide_symm_under] at h

/-- Along a corner without kept points between. -/
theorem reach_corner (k : C × Bool) {a b : Fin (S.numEvents k.1 + 1)} (hab : a ≤ b)
    (h : ∀ l : Fin (S.numEvents k.1), a ≤ l.castSucc → l.succ ≤ b →
      (.inr ⟨k, l⟩ : S.FaceItem) ∉ Set.range L.origin) :
    L.Reach (cornerGap k a) (cornerGap k b) := by
  induction b using Fin.induction with
  | zero => rw [Fin.le_zero_iff.1 hab]; exact Reaches.refl _ _ _
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact Reaches.refl _ _ _
    have hb : a ≤ b.castSucc := Fin.le_castSucc_iff.2 hlt
    refine (ih hb fun l hl hl' => h l hl (hl'.trans Fin.castSucc_lt_succ.le)).trans ?_
    have e : S.faceNext (cornerGap k b.castSucc) = cornerGap k b.succ := by simp [faceNext]
    rw [← e]
    refine L.reach_next fun ⟨x, hx⟩ => h b hb le_rfl ⟨x, ?_⟩
    exact S.beforeGap_injective (hx.trans (Subtype.ext rfl))

/-- Along a white side without kept points between. -/
theorem reach_side (e : C × Bool) {a b : Fin (S.numEnds e + 1)} (hab : b ≤ a)
    (h : ∀ p : Fin (S.numEnds e), b ≤ p.castSucc → p.succ ≤ a →
      (.inl ⟨e, p⟩ : S.FaceItem) ∉ Set.range L.origin) :
    L.Reach (sideGap e a) (sideGap e b) := by
  induction a using Fin.induction with
  | zero => rw [Fin.le_zero_iff.1 hab]; exact Reaches.refl _ _ _
  | succ a ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact Reaches.refl _ _ _
    have ha : b ≤ a.castSucc := Fin.le_castSucc_iff.2 hlt
    refine Reaches.trans ?_ (ih ha fun p hp hp' => h p hp (hp'.trans Fin.castSucc_lt_succ.le))
    have e' : S.faceNext (sideGap e a.succ) = sideGap e a.castSucc := by simp [faceNext]
    rw [← e']
    refine L.reach_next fun ⟨x, hx⟩ => h a ha le_rfl ⟨x, ?_⟩
    exact S.beforeGap_injective (hx.trans (Subtype.ext rfl))

open Classical in
/-- The place in the state of a gap of the pushed system. -/
noncomputable def gapOrigin :
    {g // L.pushedSystem.IsFaceGap g} → {g // S.IsFaceGap g}
  | ⟨.corner k i, _⟩ =>
    Fin.lastCases
      (if h : ∃ l, L.IsBackEnd k l then cornerGap k h.choose.castSucc
        else cornerGap k (Fin.last _))
      (fun i => S.beforeGap (L.origin (.inr ⟨k, i⟩))) i
  | ⟨.whiteSide e i, _⟩ =>
    i.cases
      (if h : ∃ l, L.IsFrontEnd (Frame.flip e) l then cornerGap (Frame.flip e) h.choose.succ
        else sideGap e 0)
      fun i => S.beforeGap (L.origin (.inl ⟨e, i⟩))
  | ⟨.blackSide _ _, h⟩ => False.elim h

theorem gapOrigin_corner_castSucc (k : C × Bool) (i : Fin (L.pushedSystem.numEvents k.1)) :
    L.gapOrigin ⟨.corner k i.castSucc, trivial⟩ = cornerGap k (L.stayingOrigin k i).castSucc := by
  exact (Fin.lastCases_castSucc (motive := fun _ => {g // S.IsFaceGap g}) ..).trans (by rfl)

theorem gapOrigin_corner_last {k : C × Bool} :
    (∀ l, L.IsBackEnd k l →
      L.gapOrigin ⟨.corner k (Fin.last _), trivial⟩ = cornerGap k l.castSucc) ∧
    ((∀ l, ¬ L.IsBackEnd k l) →
      L.gapOrigin ⟨.corner k (Fin.last _), trivial⟩ = cornerGap k (Fin.last _)) := by
  refine ⟨fun l hl => ?_, fun h => ?_⟩
  · have he : ∃ l, L.IsBackEnd k l := ⟨l, hl⟩
    simp only [gapOrigin, Fin.lastCases_last, dif_pos he]
    rw [Option.some_injective _ (he.choose_spec.1.symm.trans hl.1)]
  · simp only [gapOrigin, Fin.lastCases_last]
    exact dif_neg fun ⟨l, hl⟩ => h l hl

theorem gapOrigin_side_zero {e : C × Bool} :
    (∀ l, L.IsFrontEnd (Frame.flip e) l →
      L.gapOrigin ⟨.whiteSide e 0, trivial⟩ = cornerGap (Frame.flip e) l.succ) ∧
    ((∀ l, ¬ L.IsFrontEnd (Frame.flip e) l) →
      L.gapOrigin ⟨.whiteSide e 0, trivial⟩ = sideGap e 0) := by
  refine ⟨fun l hl => ?_, fun h => ?_⟩
  · have he : ∃ l, L.IsFrontEnd (Frame.flip e) l := ⟨l, hl⟩
    simp only [gapOrigin, Fin.cases_zero, dif_pos he]
    rw [Option.some_injective _ (he.choose_spec.1.symm.trans hl.1)]
  · simp only [gapOrigin, Fin.cases_zero]
    exact dif_neg fun ⟨l, hl⟩ => h l hl

/-- Up a corner from a height to the place of a gap of the pushed system. -/
theorem reach_up (k : C × Bool) {a : Fin (S.numEvents k.1 + 1)}
    {i : Fin (L.pushedSystem.numEvents k.1 + 1)}
    (hi : ∀ i', (L.stayingOrigin k i').castSucc < a ↔ i'.castSucc < i)
    (hfront : ∀ l, L.IsFrontEnd k l → l.castSucc < a)
    (hback : ∀ l, L.IsBackEnd k l → a ≤ l.castSucc) :
    L.Reach (cornerGap k a) (L.gapOrigin ⟨.corner k i, trivial⟩) := by
  induction i using Fin.lastCases with
  | last =>
    have hst : ∀ i', (L.stayingOrigin k i').castSucc < a := fun i' =>
      (hi i').2 (Fin.castSucc_lt_last i')
    by_cases h : ∃ l, L.IsBackEnd k l
    · obtain ⟨l, hl⟩ := h
      rw [L.gapOrigin_corner_last.1 l hl]
      refine L.reach_corner k (hback l hl) fun x hx hx' hk => ?_
      rcases L.kept_cases hk with h | h | ⟨i', rfl⟩
      · exact (hx.trans_lt (hfront x h)).false
      · obtain rfl := Option.some_injective _ (h.1.symm.trans hl.1)
        exact (hx'.trans_lt (Fin.castSucc_lt_succ (i := x))).false
      · exact (hx.trans_lt (hst i')).false
    · rw [L.gapOrigin_corner_last.2 fun l hl => h ⟨l, hl⟩]
      refine L.reach_corner k (Fin.le_last _) fun x hx _ hk => ?_
      rcases L.kept_cases hk with h' | h' | ⟨i', rfl⟩
      · exact (hx.trans_lt (hfront x h')).false
      · exact h ⟨x, h'⟩
      · exact (hx.trans_lt (hst i')).false
  | cast i =>
    rw [L.gapOrigin_corner_castSucc]
    refine L.reach_corner k (not_lt.1 fun h => lt_irrefl _ ((hi i).1 h)) fun x hx hx' hk => ?_
    have hxi : x < L.stayingOrigin k i := Fin.succ_le_castSucc_iff.1 hx'
    rcases L.kept_cases hk with h | h | ⟨i', rfl⟩
    · exact (hx.trans_lt (hfront x h)).false
    · exact (hxi.trans (h.stayingOrigin_lt L i)).false
    · exact (hx.trans_lt ((hi i').2 (Fin.castSucc_lt_castSucc_iff.2
        ((L.stayingOrigin_strictMono k).lt_iff_lt.1 hxi)))).false

/-- Down a side from a height to the place of a gap of the pushed system. -/
theorem reach_down (e : C × Bool) {a : Fin (S.numEnds e + 1)}
    {i : Fin (L.pushedSystem.numEnds e + 1)}
    (hi : ∀ i' : Fin (L.pushedSystem.numEnds e), (L.place e i' : ℕ) ≤ a ↔ i'.castSucc < i) :
    L.Reach (sideGap e a) (L.gapOrigin ⟨.whiteSide e i, trivial⟩) := by
  have hp : ∀ p : Fin (S.numEnds e), (.inl ⟨e, p⟩ : S.FaceItem) ∈ Set.range L.origin →
      ∃ i', (L.place e i' : ℕ) = p + 1 := by
    rintro p ⟨⟨e', i'⟩ | ⟨k', i'⟩, h⟩
    · rcases L.origin_inl_cases e' i' with
        ⟨j, -, -, -, -, ho⟩ | ⟨j, -, -, -, -, ho⟩ | ⟨p', hp', -, ho⟩ <;> rw [ho] at h <;> cases h
      exact ⟨i', hp'⟩
    · change (.inr ⟨k', L.stayingOrigin k' i'⟩ : S.FaceItem) = _ at h
      cases h
  induction i using Fin.cases with
  | zero =>
    have hno : ∀ i', ¬ (L.place e i' : ℕ) ≤ a := fun i' h => by
      exact Fin.not_lt_zero _ ((hi i').1 h)
    rw [L.gapOrigin_side_zero.2 fun l hl => ?_]
    · refine L.reach_side e (Fin.zero_le _) fun p _ hp' hk => ?_
      obtain ⟨i', hi'⟩ := hp p hk
      exact hno i' (hi' ▸ Fin.le_def.1 hp')
    · obtain ⟨i', hi'⟩ := L.exists_place (e := e) (n := 0)
        (.inl ⟨rfl, l, hl.1, hl.2.1, hl.2.2⟩)
      exact hno i' (by simp [hi'])
  | succ i =>
    have hia : (L.place e i : ℕ) ≤ a := (hi i).2 Fin.castSucc_lt_succ
    have hbelow : ∀ i', (L.place e i' : ℕ) ≤ a → (L.place e i' : ℕ) ≤ L.place e i := fun i' h =>
      Fin.le_def.1 ((L.place_strictMono e).monotone (Fin.castSucc_lt_succ_iff.1 ((hi i').1 h)))
    have hg : L.gapOrigin ⟨.whiteSide e i.succ, trivial⟩ = S.beforeGap (L.origin (.inl ⟨e, i⟩)) :=
      by simp [gapOrigin]
    rw [hg]
    rcases L.origin_inl_cases e i with
      ⟨j, h0, hj, hr, hσ, ho⟩ | ⟨j, h0, -, -, -, -⟩ | ⟨p, h0, -, ho⟩
    · rw [ho]
      refine (L.reach_side e (Fin.zero_le _) fun p _ hp' hk => ?_).trans ?_
      · obtain ⟨i', hi'⟩ := hp p hk
        have := hbelow i' (hi' ▸ Fin.le_def.1 hp')
        omega
      refine (L.reach_seam_over e).trans ?_
      refine L.reach_corner (Frame.flip e) (b := j.castSucc) (Fin.zero_le _) fun x _ hx hk => ?_
      have hxj : x < j := Fin.succ_le_castSucc_iff.1 hx
      have hfr : L.IsFrontEnd (Frame.flip e) j := ⟨hj, hr, hσ⟩
      rcases L.kept_cases hk with h | h | ⟨i', rfl⟩
      · obtain rfl := Option.some_injective _ (h.1.symm.trans hj)
        exact hxj.false
      · exact (hxj.trans (hfr.lt_back L h)).false
      · exact (hxj.trans (hfr.lt_stayingOrigin L i')).false
    · have := a.isLt
      omega
    · rw [ho]
      refine L.reach_side e (b := p.succ) (Fin.le_def.2 (by rw [h0] at hia; simpa using hia))
        fun p' hp₁ hp₂ hk => ?_
      obtain ⟨i', hi'⟩ := hp p' hk
      have := hbelow i' (hi' ▸ Fin.le_def.1 hp₂)
      have := Fin.le_def.1 hp₁
      simp at this
      omega

/-- **The origin keeps the cyclic orders.** Round the white faces of the state the origins of the
points of the pushed system come in their order. -/
theorem isFirstReturn_faceTurn_origin :
    IsFirstReturn S.facePerm (S.beforeGap ∘ L.origin) L.pushedSystem.faceTurn := by
  refine isFirstReturn_of_map L.pushedSystem.isFirstReturn_faceTurn
    (S.beforeGap_injective.comp L.origin_injective) L.gapOrigin ?_ ?_ ?_
  · rintro (⟨e, i⟩ | ⟨k, i⟩)
    · rfl
    · exact L.gapOrigin_corner_castSucc k i
  · -- from a point to the next gap
    rintro (⟨e, i⟩ | ⟨k, i⟩)
    · change Fin (L.pushedSystem.numEnds e) at i
      have hn : L.pushedSystem.facePerm (L.pushedSystem.beforeGap (.inl ⟨e, i⟩)) =
          ⟨.whiteSide e i.castSucc, trivial⟩ :=
        Subtype.ext (L.pushedSystem.faceNext_beforeGap _)
      show L.Reach (S.facePerm (S.beforeGap (L.origin (.inl ⟨e, i⟩)))) (L.gapOrigin _)
      refine (congrArg (L.Reach _) (congrArg L.gapOrigin hn)).mpr ?_
      rcases L.origin_inl_cases e i with
        ⟨j, h0, hj, hr, hσ, ho⟩ | ⟨j, h0, hj, hr, hσ, ho⟩ | ⟨p, h0, -, ho⟩
      · have hi0 : i.castSucc = 0 := by
          refine Fin.ext ?_
          show (i : ℕ) = 0
          by_contra h
          have := L.place_strictMono e (show (⟨0, i.pos⟩ : Fin _) < i from Nat.pos_of_ne_zero h)
          rw [Fin.lt_def] at this
          omega
        rw [ho, facePerm_apply, hi0, L.gapOrigin_side_zero.1 j ⟨hj, hr, hσ⟩]
        convert Reaches.refl _ _ _ using 1
        exact Subtype.ext (S.faceNext_beforeGap (.inr ⟨(e.1, !e.2), j⟩)).symm
      · rw [ho]
        have e₁ : S.facePerm (S.beforeGap (.inr ⟨F.under e, j⟩)) = cornerGap (F.under e) j.succ :=
          Subtype.ext (S.faceNext_beforeGap _)
        rw [e₁]
        refine (L.reach_corner _ (Fin.le_last _) fun x hx _ hk => ?_).trans ?_
        · have hjx : j < x := Fin.succ_le_castSucc_iff.1 hx
          have hb : L.IsBackEnd (F.under e) j := ⟨hj, hr, hσ⟩
          rcases L.kept_cases hk with h | h | ⟨i', rfl⟩
          · exact (hjx.trans (h.lt_back L hb)).false
          · obtain rfl := Option.some_injective _ (h.1.symm.trans hj)
            exact hjx.false
          · exact (hjx.trans (hb.stayingOrigin_lt L i')).false
        refine (L.reach_seam_under e).trans (L.reach_down e fun i' => ?_)
        · refine Iff.trans ?_ ((L.place_strictMono e).lt_iff_lt.trans
            Fin.castSucc_lt_castSucc_iff.symm)
          rw [Fin.lt_def, h0]
          simp
      · rw [ho]
        have e₁ : S.facePerm (S.beforeGap (.inl ⟨e, p⟩)) = sideGap e p.castSucc :=
          Subtype.ext (S.faceNext_beforeGap _)
        rw [e₁]
        refine L.reach_down e fun i' => ?_
        refine Iff.trans ?_ ((L.place_strictMono e).lt_iff_lt.trans
          Fin.castSucc_lt_castSucc_iff.symm)
        rw [Fin.lt_def, h0]
        simp
    · change Fin (L.pushedSystem.numEvents k.1) at i
      have hn : L.pushedSystem.facePerm (L.pushedSystem.beforeGap (.inr ⟨k, i⟩)) =
          ⟨.corner k i.succ, trivial⟩ :=
        Subtype.ext (L.pushedSystem.faceNext_beforeGap _)
      show L.Reach (S.facePerm (S.beforeGap (L.origin (.inr ⟨k, i⟩)))) (L.gapOrigin _)
      refine (congrArg (L.Reach _) (congrArg L.gapOrigin hn)).mpr ?_
      have e₁ : S.facePerm (S.beforeGap (L.origin (.inr ⟨k, i⟩))) =
          cornerGap k (L.stayingOrigin k i).succ :=
        Subtype.ext (S.faceNext_beforeGap _)
      rw [e₁]
      refine L.reach_up k (fun i' => ?_) (fun l hl => ?_) fun l hl => ?_
      · rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_succ_iff,
          (L.stayingOrigin_strictMono k).le_iff_le]
      · exact Fin.castSucc_lt_succ_iff.2 (hl.lt_stayingOrigin L i).le
      · exact Fin.succ_le_castSucc_iff.2 (hl.stayingOrigin_lt L i)
  · -- across the seams
    rintro ⟨g, hg⟩ hfree
    show L.Reach (L.gapOrigin ⟨g, hg⟩) (L.gapOrigin _)
    cases g with
    | blackSide _ _ => exact hg.elim
    | corner k i =>
      induction i using Fin.lastCases with
      | cast i => exact absurd ⟨.inr ⟨k, i⟩, rfl⟩ hfree
      | last =>
        obtain ⟨e, rfl⟩ := F.under.surjective k
        have hn : L.pushedSystem.facePerm ⟨.corner (F.under e) (Fin.last _), hg⟩ =
            ⟨.whiteSide e (Fin.last _), trivial⟩ := by
          refine Subtype.ext ?_
          simp only [facePerm_apply, faceNext, Fin.lastCases_last]
          exact L.pushedSystem.whiteSide_symm_under e
        rw [hn]
        by_cases h : ∃ l, L.IsBackEnd (F.under e) l
        · obtain ⟨l, hl⟩ := h
          obtain ⟨i, hi⟩ := L.exists_place (e := e) (n := Fin.last _)
            (.inr (.inl ⟨rfl, l, hl.1, hl.2.1, hl.2.2⟩))
          change Fin (L.pushedSystem.numEnds e) at i
          have hlast : Fin.last (L.pushedSystem.numEnds e) = i.succ := by
            refine le_antisymm (not_lt.1 fun h => ?_) (Fin.le_last _)
            have := L.place_strictMono e (show i < ⟨i + 1, by simpa [Fin.lt_def] using h⟩ from
              Nat.lt_succ_self _)
            rw [hi] at this
            exact not_lt.2 (Fin.le_last _) this
          have hb : L.gapOrigin ⟨.whiteSide e (Fin.last _), trivial⟩ =
              cornerGap (F.under e) l.castSucc := by
            rw [hlast]
            exact congrArg S.beforeGap (L.origin_inl_back (by simp [hi]) hl.1)
          refine (congrArg (L.Reach _) hb).mpr ?_
          rw [L.gapOrigin_corner_last.1 l hl]
          exact Reaches.refl _ _ _
        · rw [L.gapOrigin_corner_last.2 fun l hl => h ⟨l, hl⟩]
          refine (L.reach_seam_under e).trans (L.reach_down e fun i' => ?_)
          · refine iff_of_true ?_ (Fin.castSucc_lt_last i')
            rcases L.place_cases e i' with ⟨h', -⟩ | ⟨-, j, hj, hr, hσ⟩ | ⟨p, h', -⟩
            · simp [h']
            · exact absurd ⟨j, hj, hr, hσ⟩ h
            · simp [h']
    | whiteSide e i =>
      induction i using Fin.cases with
      | succ i => exact absurd ⟨.inl ⟨e, i⟩, rfl⟩ hfree
      | zero =>
        have hn : L.pushedSystem.facePerm ⟨.whiteSide e 0, hg⟩ =
            ⟨.corner (Frame.flip e) 0, trivial⟩ := by
          simp [facePerm_apply, faceNext]
        rw [hn]
        by_cases h : ∃ l, L.IsFrontEnd (Frame.flip e) l
        · obtain ⟨l, hl⟩ := h
          rw [L.gapOrigin_side_zero.1 l hl]
          refine L.reach_up _ (fun i' => ?_) (fun l' hl' => ?_) fun l' hl' => ?_
          · refine iff_of_false (fun h => ?_) (Fin.not_lt_zero _)
            exact absurd (Fin.castSucc_lt_succ_iff.1 h) (not_le.2 (hl.lt_stayingOrigin L i'))
          · obtain rfl := Option.some_injective _ (hl'.1.symm.trans hl.1)
            exact Fin.castSucc_lt_succ
          · exact Fin.succ_le_castSucc_iff.2 (hl.lt_back L hl')
        · rw [L.gapOrigin_side_zero.2 fun l hl => h ⟨l, hl⟩]
          exact (L.reach_seam_over e).trans
            (L.reach_up _ (fun i' => iff_of_false (Fin.not_lt_zero _) (Fin.not_lt_zero _))
              (fun l' hl' => absurd ⟨l', hl'⟩ h)
              fun _ _ => Fin.zero_le _)

/-- **The pushed system is planar:** its chords in white faces do not cross. -/
theorem isNonCrossing_pushedSystem (hS : S.toArcSystem.IsNonCrossing) :
    L.pushedSystem.IsNonCrossing := by
  rw [isNonCrossing_iff_faceTurn] at hS ⊢
  refine le_antisymm (two_mul_classCount_mul_le _ L.pushedSystem.faceMate_mate
    L.pushedSystem.faceMate_ne) ?_
  refine two_mul_classCount_contract (f := L.origin) (J := L.joinPerm)
    (D := {p | L.Curve (.inl p)}) S.faceMate_mate S.faceMate_ne L.partner_partner
    (fun p hp => (L.curve_faceMate p).2 hp) (fun p hp => L.partner_of_not fun ⟨q, hq⟩ => ?_)
    (fun p hp => ?_) (fun p => ?_)
    (S.isFirstReturn_faceTurn.of_comp L.isFirstReturn_faceTurn_origin)
    L.isFirstReturn_pushedMate hS.ge
  · rcases hq with hq | hq
    exacts [(L.not_curve_of_isJoin hq).1 hp, (L.not_curve_of_isJoin hq).2 hp]
  · -- between joined sides all is on the curve
    have hp' : ∃ q, L.Joined p q := not_not.1 fun h => hp (L.partner_of_not h)
    obtain ⟨a, b, hab, hJ⟩ : ∃ a b, ((a = p ∧ b = L.joinPerm p) ∨ (a = L.joinPerm p ∧ b = p)) ∧
        L.IsJoin a b := by
      rcases L.joined_partner hp' with h | h
      exacts [⟨_, _, .inl ⟨rfl, rfl⟩, h⟩, ⟨_, _, .inr ⟨rfl, rfl⟩, h⟩]
    obtain ⟨k, j, j', rfl, rfl, hs, hn, -, -⟩ := hJ
    obtain ⟨hje', hlt, hmin⟩ := L.nextEnd_spec hn
    have walk : ∀ i, ∀ x : Fin (S.numEvents k.1 + 1), (x : ℕ) = j + i → x ≤ j'.castSucc →
        S.facePerm^[i] (cornerGap k j.castSucc) = cornerGap k x := by
      intro i
      induction i with
      | zero =>
        intro x hx _
        rw [show x = j.castSucc from Fin.ext hx]
        rfl
      | succ i ih =>
        intro x hx hxj
        obtain ⟨y, rfl⟩ : ∃ y : Fin _, x = y.succ :=
          ⟨x.pred (fun h => by simp [h] at hx), (Fin.succ_pred _ _).symm⟩
        rw [iterate_succ_apply', ih y.castSucc (by simp at hx ⊢; omega)
          (Fin.castSucc_lt_succ.le.trans hxj), facePerm_apply]
        simp [faceNext]
    have hgap : ∀ l : Fin (S.numEvents k.1),
        S.beforeGap (.inr ⟨k, l⟩) = cornerGap k l.castSucc := fun l => rfl
    have hjj : (j : ℕ) < j' := hlt
    obtain ⟨l, hl, hl', hli⟩ := exists_iterate_between S.isFirstReturn_faceTurn
      (n := (j' : ℕ) - j) (x := .inr ⟨k, j⟩) (y := .inr ⟨k, j'⟩) (by omega)
      (by rw [hgap, hgap]; exact walk _ _ (by simp; omega) le_rfl)
    refine ⟨_, _, l - 1, hab, by rwa [Nat.sub_add_cancel hl], fun i hi => ?_⟩
    obtain ⟨d, hd, hdn, hd'⟩ := hli (i + 1) i.succ_pos (by omega)
    let x : Fin (S.numEvents k.1) := ⟨j + d, by omega⟩
    rw [hgap, walk d x.castSucc rfl (Fin.castSucc_le_castSucc_iff.2
      (show (j : ℕ) + d ≤ j' by omega)), ← hgap] at hd'
    show L.Curve (.inl _)
    rw [← S.beforeGap_injective hd']
    exact L.curve_between hs hn (show (j : ℕ) < j + d by omega) (show (j : ℕ) + d < j' by omega)
  · refine ⟨?_, fun ⟨h1, h2⟩ => L.exists_origin h1 h2⟩
    rintro ⟨x, rfl⟩
    exact L.origin_spec x

end Leaf

end Canon.Flyping
