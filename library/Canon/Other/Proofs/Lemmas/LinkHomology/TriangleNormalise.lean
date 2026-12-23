import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Triangle
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketModel
import Canon.Other.Proofs.Lemmas.LinkHomology.Invariance.Renumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Normalise
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleContraction

/-!
# Normal form of a third Reidemeister move

Renumbering the crossings brings a third move into standard position when the slot of the third
corner on the side from the second is under. In the other configuration the move between the
mirror images is of that kind, with the corners named cyclically.
-/

namespace Canon

namespace UnorientedDiagram

/-- The slide commutes with relabelling crossings. -/
theorem triangleSlide_map {D D' : UnorientedDiagram}
    {f : Fin D.numCrossings → Fin D'.numCrossings} (hf : Function.Injective f)
    (a b c : Fin D.numCrossings) (s t u : Fin 4) (x : Fin D.numCrossings × Fin 4) :
    D'.triangleSlide (f a) (f b) (f c) s t u (Prod.map f id x) =
      Prod.map f id (D.triangleSlide a b c s t u x) := by
  have key : ∀ (i j : Fin D.numCrossings) (v w : Fin 4) y,
      Equiv.swap (f i, v) (f j, w) (Prod.map f id y) =
        Prod.map f id (Equiv.swap (i, v) (j, w) y) := fun i j v w y =>
    (hf.prodMap Function.injective_id).swap_apply (i, v) (j, w) y
  simp only [triangleSlide, Equiv.Perm.mul_apply, key]

/-- After a rotation of all crossings the slide is that of the same triangle with the corners
named cyclically. -/
theorem triangleSlide_rotate (D : UnorientedDiagram) (k : Fin D.numCrossings → Fin 4)
    {a b c : Fin D.numCrossings} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (s t u : Fin 4)
    (x : Fin D.numCrossings × Fin 4) :
    (D.rotate k).triangleSlide c a b (u + 1 - k c) (s + 3 - k a) (t - k b)
        (x.1, x.2 - k x.1) =
      ((D.triangleSlide a b c s t u x).1,
        (D.triangleSlide a b c s t u x).2 - k (D.triangleSlide a b c s t u x).1) := by
  obtain ⟨x, v⟩ := x
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
    D.triangleSlide_apply s t u hab hbc hca
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12⟩ :=
    (D.rotate k).triangleSlide_apply (u + 1 - k c) (s + 3 - k a) (t - k b) hca hab hbc
  have hC : ∀ u k : Fin 4, u + 1 - k + 1 = u + 2 - k ∧ u + 1 - k + 2 = u + 3 - k ∧
      u + 1 - k + 3 = u - k := by decide
  have hA : ∀ u k : Fin 4, u + 3 - k + 1 = u - k ∧ u + 3 - k + 2 = u + 1 - k ∧
      u + 3 - k + 3 = u + 2 - k := by decide
  have hB : ∀ u k : Fin 4, u - k + 1 = u + 1 - k ∧ u - k + 2 = u + 2 - k ∧
      u - k + 3 = u + 3 - k := by decide
  rw [(hC u (k c)).1] at E9 E12
  rw [(hC u (k c)).2.1] at E2 E3
  rw [(hC u (k c)).2.2] at E10 E11
  rw [(hA s (k a)).1] at E5 E8
  rw [(hA s (k a)).2.1] at E1 E4
  rw [(hA s (k a)).2.2] at E6 E7
  rw [(hB t (k b)).1] at E9 E12
  rw [(hB t (k b)).2.1] at E5 E8
  rw [(hB t (k b)).2.2] at E10 E11
  have hv : ∀ w v : Fin 4, v = w ∨ v = w + 1 ∨ v = w + 2 ∨ v = w + 3 := by decide
  by_cases hxa : x = a
  · subst hxa
    rcases hv s v with rfl | rfl | rfl | rfl
    · rw [e1]; exact E5
    · rw [e12]; exact E4
    · rw [e2]; exact E6
    · rw [e11]; exact E3
  by_cases hxb : x = b
  · subst hxb
    rcases hv t v with rfl | rfl | rfl | rfl
    · rw [e3]; exact E7
    · rw [e5]; exact E9
    · rw [e4]; exact E8
    · rw [e6]; exact E10
  by_cases hxc : x = c
  · subst hxc
    rcases hv u v with rfl | rfl | rfl | rfl
    · rw [e7]; exact E11
    · rw [e9]; exact E1
    · rw [e8]; exact E12
    · rw [e10]; exact E2
  rw [D.triangleSlide_apply_of_ne (x := (x, v)) s t u hxa hxb hxc]
  exact (D.rotate k).triangleSlide_apply_of_ne (x := (x, v - k x)) _ _ _ hxc hxa hxb

end UnorientedDiagram

namespace LinkDiagram

variable {D : LinkDiagram}

/-- The rotation of each crossing in the mirror image. -/
def mirrorShift (D : LinkDiagram) (c : Fin D.numCrossings) : Fin 4 :=
  if D.isPositive c then 3 else 1

theorem mirrorShift_mod (c : Fin D.numCrossings) : (D.mirrorShift c : ℕ) % 2 = 1 := by
  unfold mirrorShift
  cases D.isPositive c <;> rfl

theorem mirror_edge_sub (x : Fin D.numCrossings × Fin 4) :
    D.mirror.edge (x.1, x.2 - D.mirrorShift x.1) =
      ((D.edge x).1, (D.edge x).2 - D.mirrorShift (D.edge x).1) := by
  show ((D.rotateSlots D.mirrorShift).symm (D.edge (D.rotateSlots D.mirrorShift
    ((D.rotateSlots D.mirrorShift).symm x)))) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Renumbering commutes with taking mirror images. -/
theorem mirror_renumber (D : LinkDiagram) {m : ℕ} (σ : Fin D.numCrossings ≃ Fin m) :
    (D.renumber σ).mirror = D.mirror.renumber (m := m) σ := by
  have hE : (D.renumber σ).mirror.edge = (D.mirror.renumber (m := m) σ).edge :=
    Equiv.ext fun x => by
      set y := D.edge (σ.symm x.1, x.2 + D.mirrorShift (σ.symm x.1))
      show (σ y.1, y.2 - D.mirrorShift (σ.symm (σ y.1))) = (σ y.1, y.2 - D.mirrorShift y.1)
      rw [Equiv.symm_apply_apply]
  have key : ∀ {n k : ℕ} {f f' : Equiv.Perm (Fin n × Fin 4)} {h₁ h₂ h₁' h₂'} {p : Fin n → Bool}
      {h₃ h₃'}, f = f' →
      (⟨⟨n, k, f, h₁, h₂⟩, p, h₃⟩ : LinkDiagram) = ⟨⟨n, k, f', h₁', h₂'⟩, p, h₃'⟩ :=
    fun h => by subst h; rfl
  exact key hE

end LinkDiagram

namespace LinkHomology

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}

theorem slidSlot_map {D D₁ D₂ : UnorientedDiagram} (h : D₁.numCrossings = D₂.numCrossings)
    (h3 : 3 ≤ D₁.numCrossings) {f : Fin D.numCrossings → Fin D₁.numCrossings}
    (hf : Function.Injective f) {a b c : Fin D.numCrossings} (ha : f a = lastThreeCrossing h3 0)
    (hb : f b = lastThreeCrossing h3 1) (hc : f c = lastThreeCrossing h3 2) {s : Fin 4}
    (hs : (s : ℕ) % 2 = 1) (t u : Fin 4) (z : Fin D.numCrossings × Fin 4) :
    slidSlot h h3 s t u (Prod.map f id z) =
      (Fin.cast h (Equiv.swap (f a) (f b) (f (D.triangleSlide a b c s t u z).1)),
        (D.triangleSlide a b c s t u z).2) := by
  simp only [slidSlot, if_pos hs]
  show (Fin.cast h (Equiv.swap (lastThreeCrossing h3 0) (lastThreeCrossing h3 1)
      (D₁.triangleSlide (lastThreeCrossing h3 0) (lastThreeCrossing h3 1) (lastThreeCrossing h3 2)
        s t u (Prod.map f id z)).1),
    (D₁.triangleSlide (lastThreeCrossing h3 0) (lastThreeCrossing h3 1) (lastThreeCrossing h3 2)
      s t u (Prod.map f id z)).2) = _
  rw [← ha, ← hb, ← hc, UnorientedDiagram.triangleSlide_map hf]
  generalize D.triangleSlide a b c s t u z = w
  rfl

/-- A third move in which the slot of the third corner on the side from the second is under is
brought into standard position by renumbering. -/
theorem exists_renumber_of_triangle {a b c : Fin D.numCrossings} {s t u : Fin 4}
    (hu : (u : ℕ) % 2 = 0) (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (ht : D.IsTriangle a b c s t u) (hsign : ∀ x, D'.isPositive (e x) = D.isPositive x)
    (hedge : ∀ x, Prod.map e id (D.triangleSlide a b c s t u (D.edge x)) =
      D'.edge (Prod.map e id (D.triangleSlide a b c s t u x)))
    (hfree : D'.numFreeCircles = D.numFreeCircles) :
    ∃ (σ : Fin D.numCrossings ≃ Fin D.numCrossings) (ρ : Fin D'.numCrossings ≃ Fin D.numCrossings),
      Nonempty (ReidemeisterThreeData (D.renumber σ) (D'.renumber ρ)) := by
  obtain ⟨hab, hbc, hca, h₁, h₂, h₃, hs, ht'⟩ := ht
  have h3 : 3 ≤ D.numCrossings := by
    have h := ({a, b, c} : Finset (Fin D.numCrossings)).card_le_univ
    rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hca.symm, hbc, rfl⟩, Fintype.card_fin] at h
    exact h
  set A := lastThreeCrossing h3 0
  set B := lastThreeCrossing h3 1
  set C := lastThreeCrossing h3 2
  have hne : A ≠ B ∧ A ≠ C ∧ B ≠ C := by
    simp [A, B, C, lastThreeCrossing, Fin.ext_iff]
  -- a renumbering that puts the corners last
  obtain ⟨σ, hσa, hσb, hσc⟩ : ∃ σ : Equiv.Perm (Fin D.numCrossings),
      σ a = A ∧ σ b = B ∧ σ c = C := by
    set σ₁ := Equiv.swap a A
    set σ₂ := Equiv.swap (σ₁ b) B
    set σ₃ := Equiv.swap (σ₂ (σ₁ c)) C
    have ha : σ₁ a = A := Equiv.swap_apply_left _ _
    have hb' : σ₁ b ≠ A := ha ▸ σ₁.injective.ne hab.symm
    have hb : σ₂ (σ₁ b) = B := Equiv.swap_apply_left _ _
    have ha₂ : σ₂ A = A := Equiv.swap_apply_of_ne_of_ne hb'.symm hne.1
    have hc₁ : σ₂ (σ₁ c) ≠ A := by
      rw [← ha₂, ← ha]
      exact σ₂.injective.ne (σ₁.injective.ne hca)
    have hc₂ : σ₂ (σ₁ c) ≠ B := hb ▸ σ₂.injective.ne (σ₁.injective.ne hbc.symm)
    refine ⟨σ₁.trans (σ₂.trans σ₃), ?_, ?_, ?_⟩ <;> simp only [Equiv.trans_apply]
    · rw [ha, ha₂]
      exact Equiv.swap_apply_of_ne_of_ne hc₁.symm hne.2.1
    · rw [hb]
      exact Equiv.swap_apply_of_ne_of_ne hc₂.symm hne.2.2
    · exact Equiv.swap_apply_left _ _
  set ρ : Fin D'.numCrossings ≃ Fin D.numCrossings := e.symm.trans (σ.trans (Equiv.swap A B))
  have hρ : ∀ x, ρ (e x) = Equiv.swap A B (σ x) := fun x => by simp [ρ]
  let M : ReidemeisterThreeData (D.renumber σ) (D'.renumber ρ) :=
    { numCrossings_eq := rfl
      three_le := h3
      numFreeCircles_eq := hfree.symm
      s := s
      t := t
      u := u
      t_parity := ht'.trans hs.symm
      u_parity := by rw [hu, hs]; decide
      edge_ab := by
        show (D.renumber σ).edge (A, s) = (B, t)
        rw [← hσa, ← hσb]
        exact (LinkDiagram.renumber_edge σ (a, s)).trans (by rw [h₁]; rfl)
      edge_bc := by
        show (D.renumber σ).edge (B, t + cornerTurn s) = (C, u)
        rw [← hσb, ← hσc, cornerTurn, if_pos hs]
        exact (LinkDiagram.renumber_edge σ (b, t + 1)).trans (by rw [h₂]; rfl)
      edge_ca := by
        show (D.renumber σ).edge (C, u + cornerTurn s) = (A, s - cornerTurn s)
        rw [← hσa, ← hσc, cornerTurn, if_pos hs,
          (by decide : ∀ v : Fin 4, v - 1 = v + 3) s]
        exact (LinkDiagram.renumber_edge σ (c, u + 1)).trans (by rw [h₃]; rfl)
      edge_eq := fun x => by
        obtain ⟨y, rfl⟩ : ∃ y, Prod.map σ id y = x :=
          ⟨(σ.symm x.1, x.2), Prod.ext (σ.apply_symm_apply _) rfl⟩
        have key : ∀ z, slidSlot (D := (D.renumber σ).toUnorientedDiagram)
            (D' := (D'.renumber ρ).toUnorientedDiagram) rfl h3 s t u (Prod.map σ id z) =
              Prod.map ρ id (Prod.map e id (D.triangleSlide a b c s t u z)) := fun z => by
          have h := slidSlot_map (D := D.toUnorientedDiagram)
            (D₁ := (D.renumber σ).toUnorientedDiagram)
            (D₂ := (D'.renumber ρ).toUnorientedDiagram) (a := a) (b := b) (c := c) rfl h3
            (f := fun x => σ x) σ.injective hσa hσb hσc hs t u z
          generalize D.triangleSlide a b c s t u z = w at h ⊢
          refine h.trans (Prod.ext ?_ rfl)
          simp only [Prod.map, hρ, hσa, hσb]
          rfl
        refine (congrArg (slidSlot (D := (D.renumber σ).toUnorientedDiagram)
            (D' := (D'.renumber ρ).toUnorientedDiagram) rfl h3 s t u)
            (LinkDiagram.renumber_edge σ y)).trans ((key _).trans ?_)
        exact (congrArg (Prod.map ρ id) (hedge y)).trans
          ((LinkDiagram.renumber_edge ρ _).symm.trans (congrArg _ (key y).symm))
      isPositive_eq := fun x => by
        show D'.isPositive (ρ.symm (Equiv.swap A B x)) = D.isPositive (σ.symm x)
        have : Equiv.swap A B x = ρ (e (σ.symm x)) :=
          ((hρ _).trans (congrArg _ (σ.apply_symm_apply x))).symm
        rw [this, Equiv.symm_apply_apply, hsign] }
  exact ⟨σ, ρ, ⟨M⟩⟩

/-- The slot match of a mirror image with the diagram. -/
def SlotMatch.ofMirror (D : LinkDiagram) :
    SlotMatch D.mirror.toUnorientedDiagram D.toUnorientedDiagram :=
  .ofRotate D.toUnorientedDiagram D.mirrorShift true
    (LinkDiagram.mirrorShift_mod (D := D))

/-- Up to renumbering, a third move, or the move between the mirror images, is in standard
position. -/
theorem exists_standard_of_isReidemeisterThree (h : D.IsReidemeisterThree D') :
    ∃ E E' : LinkDiagram, D.IsIso E ∧ D'.IsIso E' ∧
      (Nonempty (ReidemeisterThreeData E E') ∨
        Nonempty (ReidemeisterThreeData E.mirror E'.mirror)) := by
  obtain ⟨hfree, a, b, c, s, t, u, e, ht, hsign, hedge⟩ := h
  by_cases hu : (u : ℕ) % 2 = 0
  · obtain ⟨σ, ρ, hM⟩ := exists_renumber_of_triangle hu e ht hsign hedge hfree
    exact ⟨_, _, LinkDiagram.isIso_renumber σ, LinkDiagram.isIso_renumber ρ, Or.inl hM⟩
  -- in the other configuration the mirror images differ by a move of the first kind
  obtain ⟨hab, hbc, hca, h₁, h₂, h₃, hs, ht'⟩ := ht
  set k := D.mirrorShift
  set s₁ := u + 1 - k c
  set t₁ := s + 3 - k a
  set u₁ := t - k b
  have f1 : ∀ u k : Fin 4, u - k + 1 = u + 1 - k := by decide
  have f2 : ∀ u k : Fin 4, u + 3 - k + 1 = u - k := by decide
  have f3 : ∀ u k : Fin 4, u + 1 - k + 3 = u - k := by decide
  have hpar : ∀ v w : Fin 4, ((v : ℕ) % 2 = 0 ↔ ¬ (w : ℕ) % 2 = 0) →
      ((v - w : Fin 4) : ℕ) % 2 = 1 := by decide
  have hpar' : ∀ v w : Fin 4, (v : ℕ) % 2 = 1 → (w : ℕ) % 2 = 1 →
      ((v - w : Fin 4) : ℕ) % 2 = 0 := by decide
  have hu₁ : (u₁ : ℕ) % 2 = 0 := hpar' _ _ ht' (LinkDiagram.mirrorShift_mod b)
  have hu1 : ((u + 1 : Fin 4) : ℕ) % 2 = 0 :=
    (by decide : ∀ u : Fin 4, ¬ (u : ℕ) % 2 = 0 → ((u + 1 : Fin 4) : ℕ) % 2 = 0) u hu
  have hs3 : ((s + 3 : Fin 4) : ℕ) % 2 = 0 :=
    (by decide : ∀ s : Fin 4, (s : ℕ) % 2 = 1 → ((s + 3 : Fin 4) : ℕ) % 2 = 0) s hs
  have htri : D.mirror.IsTriangle c a b s₁ t₁ u₁ := by
    refine ⟨hca, hab, hbc, ?_, ?_, ?_, hpar _ _ (iff_of_true hu1 ?_), hpar _ _ (iff_of_true hs3 ?_)⟩
    · exact (D.mirror_edge_sub (c, u + 1)).trans (by rw [h₃]; rfl)
    · show D.mirror.edge (a, t₁ + 1) = _
      rw [f2]
      exact (D.mirror_edge_sub (a, s)).trans (by rw [h₁]; rfl)
    · show D.mirror.edge (b, u₁ + 1) = _
      rw [f1, f3]
      exact (D.mirror_edge_sub (b, t + 1)).trans (by rw [h₂]; rfl)
    all_goals simp [k, LinkDiagram.mirrorShift_mod]
  have hslide : ∀ x, D.mirror.triangleSlide c a b s₁ t₁ u₁ (x.1, x.2 - k x.1) =
      ((D.triangleSlide a b c s t u x).1,
        (D.triangleSlide a b c s t u x).2 - k (D.triangleSlide a b c s t u x).1) :=
    D.toUnorientedDiagram.triangleSlide_rotate k hab hbc hca s t u
  have hk : ∀ x, D'.mirrorShift (e x) = k x := fun x => by
    simp [k, LinkDiagram.mirrorShift, hsign]
  suffices hedge' : ∀ x, Prod.map e id (D.mirror.triangleSlide c a b s₁ t₁ u₁ (D.mirror.edge x)) =
      D'.mirror.edge (Prod.map e id (D.mirror.triangleSlide c a b s₁ t₁ u₁ x)) by
    obtain ⟨σ, ρ, hM⟩ := exists_renumber_of_triangle (D := D.mirror) (D' := D'.mirror) hu₁ e htri
      (fun x => congrArg (! ·) (hsign x)) hedge' hfree
    exact ⟨D.renumber σ, D'.renumber ρ, LinkDiagram.isIso_renumber (D := D) σ,
      LinkDiagram.isIso_renumber (D := D') ρ,
      Or.inr (D.mirror_renumber σ ▸ D'.mirror_renumber ρ ▸ hM)⟩
  intro x
  obtain ⟨y, rfl⟩ : ∃ y : Fin D.numCrossings × Fin 4, (y.1, y.2 - k y.1) = x :=
    ⟨(x.1, x.2 + k x.1), Prod.ext rfl ((by decide : ∀ v w : Fin 4, v + w - w = v) _ _)⟩
  have hφ : ∀ z : Fin D.numCrossings × Fin 4,
      Prod.map e id (D.mirror.triangleSlide c a b s₁ t₁ u₁ (z.1, z.2 - k z.1)) =
        ((Prod.map e id (D.triangleSlide a b c s t u z)).1,
          (Prod.map e id (D.triangleSlide a b c s t u z)).2 -
            D'.mirrorShift (Prod.map e id (D.triangleSlide a b c s t u z)).1) := fun z => by
    refine (congrArg (Prod.map e id) (hslide z)).trans ?_
    generalize D.triangleSlide a b c s t u z = w
    exact Prod.ext rfl (congrArg (w.2 - ·) (hk w.1).symm)
  exact (congrArg (fun z => Prod.map e id (D.mirror.triangleSlide c a b s₁ t₁ u₁ z))
    (D.mirror_edge_sub y)).trans <| (hφ (D.edge y)).trans <|
      (congrArg (fun z => (z.1, z.2 - D'.mirrorShift z.1)) (hedge y)).trans <|
        (D'.mirror_edge_sub _).symm.trans (congrArg D'.mirror.edge (hφ y).symm)

/-- The brackets of the diagrams of a third move are equivalent. -/
theorem bracketEquivalent_of_isReidemeisterThree (h : D.IsReidemeisterThree D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) :
    BracketEquivalent R D.toUnorientedDiagram D'.toUnorientedDiagram := by
  obtain ⟨E, E', hi, hi', hM⟩ := exists_standard_of_isReidemeisterThree h
  have hE := hi.toUnoriented.isPlanar_iff.1 hD
  have hE' := hi'.toUnoriented.isPlanar_iff.1 hD'
  suffices h : BracketEquivalent R E.toUnorientedDiagram E'.toUnorientedDiagram by
    simpa using ((bracketEquivalent_of_isIso hi.toUnoriented hD).trans h).trans
      (bracketEquivalent_of_isIso hi'.toUnoriented hD').symm
  obtain ⟨⟨M⟩⟩ | ⟨⟨M⟩⟩ := hM
  · exact M.bracketEquivalent hE hE'
  have hm : E.mirror.IsPlanar := (E.isPlanar_rotate_iff _).2 hE
  have hm' : E'.mirror.IsPlanar := (E'.isPlanar_rotate_iff _).2 hE'
  obtain ⟨U, hU, hUd⟩ := (SlotMatch.ofMirror E).exists_transpose (R := R) rfl strictMono_id hm hE
  obtain ⟨V, hV, hVd⟩ :=
    (SlotMatch.ofMirror E').exists_transpose (R := R) rfl strictMono_id hm' hE'
  have hn : E'.mirror.numCrossings = E.mirror.numCrossings := M.numCrossings_eq.symm
  simpa [hn] using (M.bracketEquivalent hm hm').of_transpose U V _ _ hU hV hUd hVd

end LinkHomology

end Canon
