import Canon.Other.Proofs.Lemmas.Knot.StateSurface.LobeSplit
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.SideSplit

/-!
# Band paths of an adequate diagram inject

If every circle has its bands on one side and no face meets a circle at two places with bands
between on both ways, the runs on the band sides read reduced words, as the others read trivially.
Any other set of bands splits, and induction on the number of bands gives the result.
-/

noncomputable section

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram} {S : Finset (Fin D.numCrossings)}

/-- No face is met twice on a side with bands between on both ways. -/
def NoDoubleFace (D : UnorientedDiagram) (S : Finset (Fin D.numCrossings)) : Prop :=
  ∀ a w : Fin D.numCrossings × Fin 4, ∀ j k, 1 ≤ j → j ≤ k →
    D.FacesBand (D.nextSlot^[j] a) → (D.nextSlot^[j] a).1 ∈ S → D.side w = D.side a →
    D.FacesBand w → w.1 ∈ S → (∀ i, 1 ≤ i → i ≤ k → D.nextSlot^[i] a ≠ w) →
      D.leftFace S (D.nextSlot^[k] a) ≠ D.leftFace S a

/-- An iterate that reaches a slot first does not come back to its start before. -/
theorem iterate_ne_self {a b : Fin D.numCrossings × Fin 4} {k p : ℕ}
    (hk : D.nextSlot^[k] a = b) (hmin : ∀ i < k, D.nextSlot^[i] a ≠ b) (hp : 1 ≤ p) (hpk : p ≤ k) :
    D.nextSlot^[p] a ≠ a := fun h => hmin (k - p) (by omega) <| by
  conv_lhs => rw [← h, ← Function.iterate_add_apply, Nat.sub_add_cancel hpk, hk]

/-- Two bands on one side have different faces on the left. -/
theorem NoDoubleFace.left_ne (h : D.NoDoubleFace S) {a b : Fin D.numCrossings × Fin 4}
    (ha : D.FacesBand a) (hb : D.FacesBand b) (haS : a.1 ∈ S) (hbS : b.1 ∈ S)
    (hab : D.side a = D.side b) (hne : a ≠ b) : D.leftFace S a ≠ D.leftFace S b := by
  obtain ⟨k, hk, hmin⟩ := exists_least_iterate hab
  have hk0 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h0 => hne (by rw [← hk, h0]; rfl)
  have := h a a k k hk0 le_rfl (hk ▸ hb) (hk ▸ hbS) rfl ha haS
    fun i hi hik => iterate_ne_self hk hmin hi hik
  rw [hk] at this
  exact this.symm

/-- Two bands that leave one side away from it have different faces behind. -/
theorem NoDoubleFace.back_ne (h : D.NoDoubleFace S) {e e' : Fin D.numCrossings × Fin 4}
    (he : ¬ D.FacesBand e) (he' : ¬ D.FacesBand e') (heS : e.1 ∈ S) (he'S : e'.1 ∈ S)
    (hs : D.side e = D.side e') (hne : e ≠ e') :
    D.leftFace S (D.arcPartner true e) ≠ D.leftFace S (D.arcPartner true e') := by
  have hleft : ∀ x, ¬ D.FacesBand x →
      D.leftFace S (D.arcPartner true x) = D.leftFace S (D.edge x) := fun x hx => by
    rw [leftFace_bandPartner hx, leftFace_eq_edge S (D.edge x), D.edge_edge]
  rw [hleft e he, hleft e' he']
  obtain ⟨k, hk, hmin⟩ := exists_least_iterate (side_edge_congr hs)
  have hk0 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h0 => hne <| D.edge.injective <| by
    rw [← hk, h0]; rfl
  have h1 : D.nextSlot^[1] (D.edge e) = D.arcPartner false e := by
    rw [Function.iterate_one, nextSlot_edge]
  have h2 : D.nextSlot^[k + 1] (D.edge e) = D.arcPartner false e' := by
    rw [Function.iterate_succ_apply', hk, nextSlot_edge]
  have := h (D.edge e) (D.arcPartner false e') 1 k le_rfl hk0
    (by rw [h1]; exact (facesBand_arcPartner e).2 he) (by rw [h1]; exact heS)
    ((side_arcPartner e').trans (side_edge_congr hs).symm) ((facesBand_arcPartner e').2 he')
    he'S fun i hi hik hcon => by
      rw [← h2, show k + 1 = i + (k + 1 - i) from by omega, Function.iterate_add_apply] at hcon
      exact iterate_ne_self hk hmin (by omega) (by omega)
        ((Function.Injective.iterate D.nextSlot.injective i hcon).symm)
  rw [hk] at this
  exact this.symm

/-- A product that begins by `a b⁻¹` and goes on by another face begins by `a`. -/
theorem head?_toWord_mul {α : Type*} [DecidableEq α] {a b : α} {g : FreeGroup α} (hab : a ≠ b)
    (hg : g = 1 ∨ ∃ c, c ≠ b ∧ g.toWord.head? = some (c, true)) :
    (FreeGroup.of a * (FreeGroup.of b)⁻¹ * g).toWord.head? = some (a, true) := by
  have hr : FreeGroup.IsReduced ([(a, true), (b, false)] ++ g.toWord) := by
    refine FreeGroup.isReduced_cons_cons.2 ⟨fun h => absurd h hab, ?_⟩
    rcases hg with rfl | ⟨c, hc, hl⟩
    · simp
    · obtain ⟨t, ht⟩ : ∃ t, g.toWord = (c, true) :: t := by
        rcases hw : g.toWord with _ | ⟨x, t⟩ <;> simp [hw] at hl
        exact ⟨t, by rw [hl]⟩
      rw [ht]
      exact FreeGroup.isReduced_cons_cons.2 ⟨fun h => absurd h hc.symm,
          ht ▸ FreeGroup.isReduced_toWord⟩
  have he : FreeGroup.of a * (FreeGroup.of b)⁻¹ * g =
      FreeGroup.mk ([(a, true), (b, false)] ++ g.toWord) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := g)]
    simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk]
  rw [he, FreeGroup.toWord_mk, hr.reduce_eq]
  rfl

/-- Of the slots of a path without double faces every second one turns towards its band. -/
theorem facesBand_step (h1 : D.OneSided S) {x y : Fin D.numCrossings × Fin 4} (hx : x.1 ∈ S)
    (hy : y.1 ∈ S) (hs : D.side (D.arcPartner true x) = D.side y) :
    D.FacesBand y ↔ ¬ D.FacesBand x := by
  rw [← facesBand_bandPartner x]
  constructor
  · intro hf
    exact h1.facesBand hf hy (by rwa [arcPartner_fst]) hs
  · intro hf
    exact h1.facesBand hf (by rwa [arcPartner_fst]) hy hs.symm

/-- A run along a side turned away from its bands reads trivially. -/
theorem transfer_eq_one_of_not_facesBand (h1 : D.OneSided S) {a b : Fin D.numCrossings × Fin 4}
    (ha : ¬ D.FacesBand a) (haS : a.1 ∈ S) {u : Fin D.numCrossings × Fin 4}
    (hu : D.side u = D.side a) (hb : D.side u = D.side b) : D.transfer S u b = 1 := by
  refine transfer_eq_one_iff.2 (leftFace_eq_of_side_eq hb fun z hz hzf hzS => ?_)
  exact ha (h1.facesBand hzf hzS haS (hz.trans hu).symm)

open scoped Classical in
/-- From a run on a band side a reading begins by the face there, unless it is trivial. -/
theorem reading_facing (h1 : D.OneSided S) (h2 : D.NoDoubleFace S)
    {k' : Fin D.numCrossings × Fin 4} :
    ∀ (n : ℕ) (L : List (Fin D.numCrossings × Fin 4)) (y : Fin D.numCrossings × Fin 4),
      L.length ≤ n → ¬ D.FacesBand y → y.1 ∈ S → D.SidesJoin (D.arcPartner true y) L k' →
      D.NoBacktrack (y :: L) → (∀ x ∈ L, x.1 ∈ S) →
        (L = [] ∧ D.leftFace S (D.arcPartner true y) = D.leftFace S k' ∧
            D.reading S (D.arcPartner true y) L k' = 1) ∨
          (D.reading S (D.arcPartner true y) L k').toWord.head? =
            some (D.leftFace S (D.arcPartner true y), true) := by
  intro n
  induction n with
  | zero =>
    intro L y hl _ _ hj _ _
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    by_cases he : D.leftFace S (D.arcPartner true y) = D.leftFace S k'
    · exact Or.inl ⟨rfl, he, transfer_eq_one_iff.2 he⟩
    · refine Or.inr ?_
      have := head?_toWord_mul (g := 1) he (Or.inl rfl)
      simpa [reading, transfer] using this
  | succ n ih =>
    intro L y hl hy hyS hj hnb hS
    have hQy : D.FacesBand (D.arcPartner true y) := (facesBand_bandPartner y).2 hy
    rcases L with _ | ⟨z, L⟩
    · exact ih [] y (Nat.zero_le n) hy hyS hj hnb hS
    obtain ⟨hz, hj⟩ := hj
    have hzS := hS z (by simp)
    have hzf : D.FacesBand z := (facesBand_step h1 hyS hzS hz).2 hy
    have hzy : z ≠ D.arcPartner true y := hnb.rel
    have hne : D.leftFace S (D.arcPartner true y) ≠ D.leftFace S z :=
      h2.left_ne hQy hzf (by rwa [arcPartner_fst]) hzS hz hzy.symm
    have hQz : ¬ D.FacesBand (D.arcPartner true z) := fun h => (facesBand_bandPartner z).1 h hzf
    refine Or.inr ?_
    rw [reading, transfer]
    refine head?_toWord_mul hne ?_
    rcases L with _ | ⟨y', L⟩
    · refine Or.inl ?_
      exact transfer_eq_one_of_not_facesBand h1 hQz (by rwa [arcPartner_fst]) rfl hj
    obtain ⟨hy', hj⟩ := hj
    have hy'S := hS y' (by simp)
    have hy'f : ¬ D.FacesBand y' := fun h => (facesBand_step h1 hzS hy'S hy').1 h hzf
    have htr : D.transfer S (D.arcPartner true z) y' = 1 :=
      transfer_eq_one_of_not_facesBand h1 hy'f hy'S hy' hy'
    rw [reading, htr, one_mul]
    have hb : D.leftFace S (D.arcPartner true y') ≠ D.leftFace S z := by
      have := h2.back_ne hy'f hQz hy'S (by rwa [arcPartner_fst]) hy'.symm hnb.tail.rel
      rwa [arcPartner_arcPartner] at this
    rcases ih L y' (by simp at hl; omega) hy'f hy'S hj hnb.tail.tail
      (fun x hx => hS x (by simp [hx])) with ⟨-, -, h⟩ | h
    · exact Or.inl h
    · exact Or.inr ⟨_, hb, h⟩

open scoped Classical in
/-- Without circles of two sides and double faces band paths inject. -/
theorem IsAAdequate.pathsInject_of_simple (hA : D.IsAAdequate) (h1 : D.OneSided S)
    (h2 : D.NoDoubleFace S) : D.PathsInject S := by
  intro k L k' hL hj hnb hS hc hr
  obtain ⟨x, L, rfl⟩ := List.exists_cons_of_ne_nil hL
  obtain ⟨hk, hj⟩ := hj
  have hxS := hS x (by simp)
  rcases L with _ | ⟨y, L⟩
  · exact absurd ((circleAt_eq_of_side_eq hj).trans (hc.symm.trans (circleAt_eq_of_side_eq hk)))
      (hA.circleAt_ne x)
  obtain ⟨hy, hjy⟩ := hj
  have hyS := hS y (by simp)
  rw [reading, reading] at hr
  have hne : ∀ {g : FreeGroup (D.GluedFace S)} {l}, g.toWord.head? = some l → g ≠ 1 := by
    rintro g l h rfl
    simp at h
  by_cases hxf : D.FacesBand x
  · have hyf : ¬ D.FacesBand y := fun h => (facesBand_step h1 hxS hyS hy).1 h hxf
    rw [transfer_eq_one_of_not_facesBand h1 hyf hyS hy hy, one_mul] at hr
    have hb : D.leftFace S (D.arcPartner true y) ≠ D.leftFace S x := by
      have := h2.back_ne hyf (fun h => (facesBand_bandPartner x).1 h hxf) hyS
        (by rwa [arcPartner_fst]) hy.symm hnb.rel
      rwa [arcPartner_arcPartner] at this
    by_cases hkx : D.leftFace S k = D.leftFace S x
    · rw [transfer_eq_one_iff.2 hkx, one_mul] at hr
      rcases reading_facing h1 h2 L.length L y le_rfl hyf hyS hjy hnb.tail
        (fun z hz => hS z (by simp [hz])) with ⟨rfl, he, -⟩ | h
      · refine ⟨?_, fun h => hb (he.trans (h.symm.trans hkx))⟩
        replace hjy : D.side (D.arcPartner true y) = D.side k' := hjy
        rw [hk, ← hjy]
        exact h1 x _ hxf ((facesBand_bandPartner y).2 hyf) hxS (by rwa [arcPartner_fst])
          ((circleAt_eq_of_side_eq hk).symm.trans (hc.trans (circleAt_eq_of_side_eq hjy).symm))
      · exact absurd hr (hne h)
    · refine absurd hr (hne (l := (D.leftFace S k, true)) ?_)
      refine head?_toWord_mul hkx ?_
      rcases reading_facing h1 h2 L.length L y le_rfl hyf hyS hjy hnb.tail
        (fun z hz => hS z (by simp [hz])) with ⟨-, -, h⟩ | h
      · exact Or.inl h
      · exact Or.inr ⟨_, hb, h⟩
  · rw [transfer_eq_one_of_not_facesBand h1 hxf hxS hk hk, one_mul] at hr
    rcases reading_facing h1 h2 (y :: L).length (y :: L) x le_rfl hxf hxS ⟨hy, hjy⟩ hnb
      (fun z hz => hS z (by simp [hz])) with ⟨h, -⟩ | h
    · simp at h
    · exact absurd hr (hne h)

/-- The bands of a band path reach one another. -/
theorem reaches_of_sidesJoin {k' : Fin D.numCrossings × Fin 4} :
    ∀ (L : List (Fin D.numCrossings × Fin 4)) (k : Fin D.numCrossings × Fin 4),
      D.SidesJoin k L k' → (∀ x ∈ L, x.1 ∈ S) → ∀ x ∈ L, D.Reaches S k x := by
  intro L
  induction L with
  | nil => simp
  | cons y L ih =>
    intro k hj hS x hx
    have hky : D.Reaches S k y := .rel _ _ (.inl (circleAt_eq_of_side_eq hj.1))
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hky
    · exact .trans _ _ _ hky (.trans _ _ _ (.rel _ _ (.inr ⟨rfl, hS y (by simp)⟩))
        (ih _ hj.2 (fun z hz => hS z (by simp [hz])) x hx))

/-- The slots of a band reach one another. -/
theorem reaches_of_fst_eq {x y : Fin D.numCrossings × Fin 4} (h : x.1 = y.1) (hy : y.1 ∈ S) :
    D.Reaches S y x := by
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := y
  obtain rfl : c = c' := h
  have hb : D.Reaches S (c, s') (D.arcPartner true (c, s')) := .rel _ _ (.inr ⟨rfl, hy⟩)
  have hc : D.circleAt (c, s) = D.circleAt (c, s') ∨
      D.circleAt (c, s) = D.circleAt (D.arcPartner true (c, s')) := by
    have h01 := circleAt_arcPartner (D := D) (c, 0)
    have h23 := circleAt_arcPartner (D := D) (c, 2)
    rw [arcPartner_false_apply] at h01 h23
    simp at h01 h23
    fin_cases s <;> fin_cases s' <;> simp [arcPartner_true_apply, h01, h23]
  rcases hc with h | h
  · exact .rel _ _ (.inl h.symm)
  · exact .trans _ _ _ hb (.rel _ _ (.inl h.symm))

/-- Band paths inject, for every set of bands of an `A`-adequate planar code. -/
theorem IsPlanar.pathsInject (hD : D.IsPlanar) (hA : D.IsAAdequate)
    (S : Finset (Fin D.numCrossings)) : D.PathsInject S := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    intro k L k' hL hj hnb hS hc hr
    by_cases huse : ∃ c ∈ S, ∀ x ∈ L, x.1 ≠ c
    · obtain ⟨c, hcS, hcL⟩ := huse
      exact (ih _ (Finset.card_erase_lt_of_mem hcS) (S.erase c) rfl).of_subset
        (Finset.erase_subset _ _) hL hj hnb
        (fun x hx => Finset.mem_erase.2 ⟨hcL x hx, hS x hx⟩) hc hr
    push Not at huse
    have hconn : ∀ y z, y.1 ∈ S → z.1 ∈ S → D.Reaches S y z := by
      intro y z hy hz
      have key : ∀ u : Fin D.numCrossings × Fin 4, u.1 ∈ S → D.Reaches S k u := fun u hu => by
        obtain ⟨x, hx, hxu⟩ := huse u.1 hu
        exact .trans _ _ _ (reaches_of_sidesJoin L k hj hS x hx)
          (reaches_of_fst_eq hxu.symm (hS x hx))
      exact .trans _ _ _ (.symm _ _ (key y hy)) (key z hz)
    by_cases h1 : D.OneSided S
    swap
    · simp only [OneSided, not_forall] at h1
      obtain ⟨a, b, ha, hb, haS, hbS, hab, hne⟩ := h1
      obtain ⟨σ, hσ⟩ := hD.exists_sideSplit ha hb haS hbS
        ((circleAt_eq_iff.1 hab).resolve_left (Ne.symm hne))
      exact σ.pathsInject (fun P => ih _ (hσ P) _ rfl) k L k' hL hj hnb hS hc hr
    by_cases h2 : D.NoDoubleFace S
    · exact hA.pathsInject_of_simple h1 h2 k L k' hL hj hnb hS hc hr
    simp only [NoDoubleFace, not_forall, not_not] at h2
    obtain ⟨a, w, j, m, hj1, hjm, hif, hiS, hw, hwf, hwS, hwI, hf⟩ := h2
    obtain ⟨σ, hσ⟩ := hD.exists_lobeSplit hA h1 hj1 hjm hif hiS
      (fun x hx => hconn _ x hiS hx) hf hw hwf hwS hwI
    exact σ.pathsInject (fun P => ih _ (hσ P) _ rfl) k L k' hL hj hnb hS hc hr

end Canon.UnorientedDiagram

end
