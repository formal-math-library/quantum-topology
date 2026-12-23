import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ArcPlanarity
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PathEnd

/-!
# Filling the holes of an arc diagram with pairings

Pairings of the points inside each hole and on its boundary are joined along the holes to the arcs
of an arc diagram. The paths so formed pair the points inside the holes and on the rim, and the
rest are loops. If every cycle on each piece bounds faces, so does every cycle on the result.
-/

namespace Canon.ArcCode

open Function Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : Fin d → Type*}

/-- The points of the pieces in the holes and the marked points of the arc diagram. -/
abbrev GluePlace (k : Fin d → ℕ) (l : ℕ) (A : Fin d → Type*) : Type _ :=
  (Σ i, A i ⊕ Fin (k i)) ⊕ Point k l

/-- The points that remain: those inside the holes and those of the rim. -/
abbrev Remaining (l : ℕ) (A : Fin d → Type*) : Type _ := (Σ i, A i) ⊕ Fin l

/-- A remaining point as a point of the pieces. -/
def remainingIncl (k : Fin d → ℕ) : Remaining l A → GluePlace k l A :=
  Sum.elim (fun a => inl ⟨a.1, inl a.2⟩) fun o => inr (inr o)

theorem remainingIncl_injective : Injective (remainingIncl (l := l) (A := A) k) := by
  rintro (⟨i, a⟩ | o) (⟨i', a'⟩ | o') h <;> simp [remainingIncl] at h <;>
    (try obtain ⟨rfl, h⟩ := h) <;> simp_all

/-- Step from a hole boundary point of a piece to the same point of the arc diagram and back. -/
def glueSwap : GluePlace k l A → GluePlace k l A
  | inl ⟨i, inr j⟩ => inr (inl ⟨i, j⟩)
  | inr (inl y) => inl ⟨y.1, inr y.2⟩
  | x => x

theorem glueSwap_involutive : Involutive (glueSwap (k := k) (l := l) (A := A)) := by
  rintro (⟨i, a | j⟩ | ⟨i, j⟩ | o) <;> rfl

theorem glueSwap_eq_self_iff {x : GluePlace k l A} :
    glueSwap x = x ↔ ∃ a, remainingIncl k a = x := by
  rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o
  · exact iff_of_true rfl ⟨inl ⟨i, a⟩, rfl⟩
  · exact iff_of_false (fun h => by simp [glueSwap] at h) fun ⟨b, hb⟩ => by
      rcases b with b | b <;> simp [remainingIncl] at hb
      obtain ⟨rfl, h⟩ := hb
      simp at h
  · exact iff_of_false (fun h => by simp [glueSwap] at h) fun ⟨b, hb⟩ => by
      rcases b with b | b <;> simp [remainingIncl] at hb
  · exact iff_of_true rfl ⟨inr o, rfl⟩

/-- Follow a pairing of a piece or an arc of the diagram. -/
def glueArc (D : ArcCode k l) (e : ∀ i, Equiv.Perm (A i ⊕ Fin (k i))) :
    GluePlace k l A → GluePlace k l A :=
  Sum.map (fun x => ⟨x.1, e x.1 x.2⟩) D.arc

variable (D : ArcCode k l) {e : ∀ i, Equiv.Perm (A i ⊕ Fin (k i))}
  (he : ∀ i x, e i (e i x) = x) (hne : ∀ i x, e i x ≠ x)

include he in
theorem glueArc_involutive : Involutive (D.glueArc e) := by
  rintro (⟨i, x⟩ | x) <;> simp [glueArc, he, D.arc_arc]

include hne in
theorem glueArc_ne (x : GluePlace k l A) : D.glueArc e x ≠ x := by
  rcases x with ⟨i, x⟩ | x <;> simp [glueArc, hne, D.arc_ne]

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

variable (e) in
/-- The path or loop through a point. -/
def glueClass (x : GluePlace k l A) : Finset (GluePlace k l A) :=
  closureUnder (D.glueArc e) glueSwap x

variable (e) in
/-- Two remaining points are the two ends of one path. -/
def PathJoins (a b : Remaining l A) : Prop :=
  a ≠ b ∧ remainingIncl k b ∈ D.glueClass e (remainingIncl k a)

instance (a : Remaining l A) : DecidablePred (D.PathJoins e a) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

variable (e) in
/-- The relation whose classes are the paths and loops. -/
abbrev glueSetoid : Setoid (GluePlace k l A) :=
  generatedSetoid (D.glueArc e) glueSwap

include he in
theorem mem_glueClass_iff {x y : GluePlace k l A} :
    y ∈ D.glueClass e x ↔ D.glueSetoid e x y :=
  mem_closureUnder_iff (D.glueArc_involutive he).injective glueSwap_involutive.injective

include he hne in
theorem existsUnique_pathJoins (a : Remaining l A) : ∃! b, D.PathJoins e a b := by
  obtain ⟨y, ⟨hya, hend, hy⟩, huniq⟩ := Gluing.existsUnique_end (D.glueArc_involutive he)
    glueSwap_involutive (fun x h => absurd h (D.glueArc_ne hne x))
    (x := remainingIncl k a) (.inr (glueSwap_eq_self_iff.2 ⟨a, rfl⟩))
  obtain ⟨b, rfl⟩ := glueSwap_eq_self_iff.1 (hend.resolve_left (D.glueArc_ne hne y))
  refine ⟨b, ⟨fun h => hya (by rw [h]), (D.mem_glueClass_iff he).2 hy⟩, fun c ⟨hac, hc⟩ => ?_⟩
  exact remainingIncl_injective (huniq _ ⟨fun h => hac (remainingIncl_injective h).symm,
    .inr (glueSwap_eq_self_iff.2 ⟨c, rfl⟩), (D.mem_glueClass_iff he).1 hc⟩)

/-- The other end of the path at a remaining point. -/
def pathPartner (a : Remaining l A) : Remaining l A :=
  Fintype.choose (D.PathJoins e a) (D.existsUnique_pathJoins he hne a)

theorem pathJoins_pathPartner (a : Remaining l A) :
    D.PathJoins e a (D.pathPartner he hne a) :=
  Fintype.choose_spec _ (D.existsUnique_pathJoins he hne a)

theorem pathPartner_eq_iff {a b : Remaining l A} :
    D.pathPartner he hne a = b ↔ D.PathJoins e a b :=
  ⟨fun h => h ▸ D.pathJoins_pathPartner he hne a,
    fun h => (D.existsUnique_pathJoins he hne a).unique (D.pathJoins_pathPartner he hne a) h⟩

theorem pathPartner_ne (a : Remaining l A) : D.pathPartner he hne a ≠ a :=
  (D.pathJoins_pathPartner he hne a).1.symm

theorem pathPartner_pathPartner (a : Remaining l A) :
    D.pathPartner he hne (D.pathPartner he hne a) = a := by
  obtain ⟨hab, h⟩ := D.pathJoins_pathPartner he hne a
  exact (D.pathPartner_eq_iff he hne).2
    ⟨hab.symm, (D.mem_glueClass_iff he).2 (.symm _ _ ((D.mem_glueClass_iff he).1 h))⟩

/-- The pairing of the remaining points by paths. -/
def pathPerm : Equiv.Perm (Remaining l A) :=
  Involutive.toPerm (D.pathPartner he hne) (D.pathPartner_pathPartner he hne)

variable (e) in
/-- The loops: classes without remaining points. -/
def loops : Finset (Finset (GluePlace k l A)) :=
  (Finset.univ.image (D.glueClass e)).filter fun S => ∀ a, remainingIncl k a ∉ S

/-- A quantity that each step along a path changes by the same amount has changed by that amount
at the other end. -/
theorem apply_pathPartner (a : Remaining l A) (F : GluePlace k l A → ZMod 2) (c : ZMod 2)
    (hp : ∀ x, D.glueSetoid e (remainingIncl k a) x → F (D.glueArc e x) = F x + c)
    (hq : ∀ x, D.glueSetoid e (remainingIncl k a) x → glueSwap x ≠ x →
      F (glueSwap x) = F x + c) :
    F (remainingIncl k (D.pathPartner he hne a)) = F (remainingIncl k a) + c := by
  obtain ⟨b, hba, hb, hab, hF⟩ := Gluing.exists_path_end (D.glueArc_involutive he)
    (D.glueArc_ne hne) glueSwap_involutive (a := remainingIncl k a)
    (glueSwap_eq_self_iff.2 ⟨a, rfl⟩)
  obtain ⟨b, rfl⟩ := glueSwap_eq_self_iff.1 hb
  rw [(D.pathPartner_eq_iff he hne).2
    ⟨fun h => hba (by rw [h]), (D.mem_glueClass_iff he).2 hab⟩]
  exact hF F c hp hq

/-- If every cycle on each piece bounds faces, so does every cycle on the glued pairing. -/
theorem exists_faceFunction_pathPartner (turnIn : ∀ i, A i → A i)
    (C : ∀ i, (A i → ZMod 2) → Prop) (hC : ∀ i f, C i f → ∑ a, f a = 0)
    (hpiece : ∀ i (g : A i ⊕ Fin (k i) → ZMod 2), (∀ x, g (e i x) = g x) →
      C i (fun a => g (inl a)) → ∑ j, g (inr j) = 0 →
      ∃ F : A i ⊕ Fin (k i) → ZMod 2,
        (∀ a, F (inl (turnIn i a)) = F (inl a) + g (inl a)) ∧
        (∀ j, F (inr ((finRotate (k i)).symm j)) = F (inr j) + g (inr j)) ∧
        ∀ x, F (e i x) = F x + g x)
    {g : Remaining l A → ZMod 2} (hg : ∀ a, g (D.pathPartner he hne a) = g a)
    (hin : ∀ i, C i fun a => g (inl ⟨i, a⟩)) (hrim : ∑ o, g (inr o) = 0) :
    ∃ F : Remaining l A → ZMod 2,
      (∀ i a, F (inl ⟨i, turnIn i a⟩) = F (inl ⟨i, a⟩) + g (inl ⟨i, a⟩)) ∧
      (∀ o, F (inr ((finRotate l).symm o)) = F (inr o) + g (inr o)) ∧
      ∀ a, F (D.pathPartner he hne a) = F a + g a := by
  classical
  -- the cycle on all points: constant on each path, zero on loops
  let G : GluePlace k l A → ZMod 2 := fun x =>
    if ∃ a, g a = 1 ∧ D.glueSetoid e (remainingIncl k a) x then 1 else 0
  have hGR : ∀ x y, D.glueSetoid e x y → G x = G y := fun x y h =>
    if_congr (exists_congr fun a => and_congr_right fun _ =>
      ⟨fun h' => .trans _ _ _ h' h, fun h' => .trans _ _ _ h' (.symm _ _ h)⟩) rfl rfl
  have hGarc : ∀ x, G (D.glueArc e x) = G x := fun x =>
    (hGR _ _ (.rel _ _ (.inl rfl))).symm
  have hGswap : ∀ x, G (glueSwap x) = G x := fun x => (hGR _ _ (.rel _ _ (.inr rfl))).symm
  have hbool : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hGg : ∀ a, G (remainingIncl k a) = g a := by
    intro a
    rcases hbool (g a) with h | h
    · rw [h]
      refine if_neg fun ⟨b, hb, hba⟩ => ?_
      by_cases hab : b = a
      · simp [hab, h] at hb
      · have := (D.pathPartner_eq_iff he hne).2
          ⟨hab, (D.mem_glueClass_iff he).2 hba⟩
        rw [← this, hg, hb] at h
        exact one_ne_zero h
    · rw [h]
      exact if_pos ⟨a, h, .refl _⟩
  have hinner : ∀ i, (fun a => G (inl ⟨i, inl a⟩)) = fun a => g (inl ⟨i, a⟩) :=
    fun i => funext fun a => hGg (inl ⟨i, a⟩)
  have hedge : ∀ i, ∑ j, G (inl ⟨i, inr j⟩) = 0 := by
    intro i
    have h : ∑ x : A i ⊕ Fin (k i), G (inl ⟨i, x⟩) = 0 :=
      Gluing.sum_eq_zero_of_invariant (p := e i) (he i) (hne i) fun x => hGarc (inl ⟨i, x⟩)
    rwa [Fintype.sum_sum_type, hinner i |> congrArg (fun f => ∑ a, f a), hC i _ (hin i),
      zero_add] at h
  choose FT hFT₁ hFT₂ hFT₃ using fun i => hpiece i (fun x => G (inl ⟨i, x⟩))
    (fun x => hGarc (inl ⟨i, x⟩)) ((hinner i).symm ▸ hin i) (hedge i)
  obtain ⟨FD, hFD₁, hFD₂⟩ := D.exists_faceFunction (g := fun x => G (inr x))
    (fun x => hGarc (inr x))
    (fun i => (Finset.sum_congr rfl fun j _ => hGswap (inl ⟨i, inr j⟩)).trans (hedge i))
    ((Finset.sum_congr rfl fun o _ => hGg (inr o)).trans hrim)
  -- shift the functions of the pieces to match that of the diagram along the holes
  let shift : Fin d → ZMod 2 := fun i =>
    if h : 0 < k i then
      FD (inl ⟨i, ⟨0, h⟩⟩) + G (inl ⟨i, inr ⟨0, h⟩⟩) + FT i (inr ⟨0, h⟩)
    else 0
  let F : GluePlace k l A → ZMod 2 :=
    Sum.elim (fun x => FT x.1 x.2 + shift x.1) FD
  have hmatch : ∀ i (j : Fin (k i)),
      F (inl ⟨i, inr j⟩) = FD (inl ⟨i, j⟩) + G (inl ⟨i, inr j⟩) := by
    intro i j
    obtain ⟨n, hn⟩ := j
    induction n with
    | zero =>
      simp only [F, shift, Sum.elim_inl, dif_pos hn]
      rw [add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    | succ n ih =>
      have hrot : finRotate (k i) ⟨n, by omega⟩ = ⟨n + 1, hn⟩ := by
        have : NeZero (k i) := ⟨by omega⟩
        apply Fin.ext
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        exact Nat.mod_eq_of_lt hn
      have hD := hFD₁ (inl ⟨i, ⟨n, by omega⟩⟩)
      simp only [turn, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sigmaCongrRight_apply] at hD
      rw [hrot] at hD
      have hT := hFT₂ i ⟨n + 1, hn⟩
      rw [show (finRotate (k i)).symm ⟨n + 1, hn⟩ = ⟨n, by omega⟩ from
        (finRotate (k i)).symm_apply_eq.2 hrot.symm] at hT
      have h := ih (by omega)
      have hs : G (inr (inl ⟨i, (⟨n, by omega⟩ : Fin (k i))⟩)) = G (inl ⟨i, inr ⟨n, by omega⟩⟩) :=
        hGswap (inl ⟨i, inr ⟨n, by omega⟩⟩)
      simp only [F, Sum.elim_inl] at h ⊢
      grind
  have hFarc : ∀ x, F (D.glueArc e x) = F x + G x := by
    rintro (⟨i, x⟩ | x)
    · show FT i (e i x) + shift i = FT i x + shift i + _
      rw [hFT₃]
      grind
    · exact hFD₂ x
  have hFswap : ∀ x, glueSwap x ≠ x → F (glueSwap x) = F x + G x := by
    rintro (⟨i, a | j⟩ | ⟨i, j⟩ | o) hx
    · exact absurd rfl hx
    · show FD (inl ⟨i, j⟩) = F (inl ⟨i, inr j⟩) + _
      rw [hmatch, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · show F (inl ⟨i, inr j⟩) = FD (inl ⟨i, j⟩) + G (inr (inl ⟨i, j⟩))
      rw [hmatch]
      exact congrArg (FD (inl ⟨i, j⟩) + ·) (hGswap (inl ⟨i, inr j⟩)).symm
    · exact absurd rfl hx
  refine ⟨fun a => F (remainingIncl k a), fun i a => ?_, fun o => ?_, fun a => ?_⟩
  · show FT i (inl (turnIn i a)) + shift i = FT i (inl a) + shift i + g (inl ⟨i, a⟩)
    rw [hFT₁, ← hGg]
    simp only [remainingIncl, Sum.elim_inl]
    grind
  · show FD (inr _) = FD (inr o) + g (inr o)
    rw [← hGg]
    exact hFD₁ (inr o)
  · rw [← hGg a]
    exact D.apply_pathPartner he hne a F _ (fun x hx => (hFarc x).trans (by rw [hGR _ _ hx]))
      fun x hx h => (hFswap x h).trans (by rw [hGR _ _ hx])

end Canon.ArcCode
