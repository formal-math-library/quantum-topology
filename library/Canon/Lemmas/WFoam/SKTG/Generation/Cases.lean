import Canon.Lemmas.WFoam.SKTG.Generation.Shape

/-!
# A loop, a bigon and a flip in normal form

A connected net whose last two vertices carry a loop, a bigon or two edges of a path has the
property when the smaller or flipped connected nets have it.

## Main results

* `WFoamB.SKTG.Seeded.admits_tadpole`, `WFoamB.SKTG.Seeded.admits_bigon`,
  `WFoamB.SKTG.Seeded.admits_flip`.
-/

namespace WFoamB

namespace SKTG

open Diagram

variable {P : Skeleton → Prop}

namespace Net

/-- The legs of the last two vertices. -/
def IsHigh (M : ℕ) (e : End) : Prop :=
  ∃ l, e = End.leg M l ∨ e = End.leg (M + 1) l

theorem not_isHigh_of_bound {k M n : ℕ} {fs : List Bool} {L : List (End × End)}
    (hT : WF ⟨k, fs, L, n⟩) (hM : fs.length = M) {e : End} (he : e ∈ ports L) :
    ¬IsHigh M e := by
  rintro ⟨l, h⟩
  rcases hT.bound he with ⟨i, -, rfl⟩ | ⟨v, hv, m, rfl⟩
  · rcases h with h | h <;> exact Sum.inl_ne_inr h
  · rcases h with h | h <;> · have := (leg_inj.1 h).1; simp only at hv; omega

/-- Replacing the part of a connected net at the last two vertices by a connected one. -/
theorem Connected.replace {M : ℕ} {W T : Net} (h : W.Connected) (rep : End)
    {E R : List (End × End)} (hW : (W.pairs.map edge).Perm ((E ++ R).map edge))
    (hrep : ∃ x ∈ ports W.pairs, IsHigh M x)
    (hR : ∀ p ∈ R, edge p ∈ T.pairs.map edge ∧ ¬IsHigh M p.1 ∧ ¬IsHigh M p.2)
    (hE : ∀ p ∈ E,
      (IsHigh M p.1 ∨ Linked T.pairs p.1 rep) ∧ (IsHigh M p.2 ∨ Linked T.pairs p.2 rep))
    (hT : ∀ e ∈ ports T.pairs, (e ∈ ports W.pairs ∧ ¬IsHigh M e) ∨ Linked T.pairs rep e) :
    T.Connected := by
  classical
  set φ : End → End := fun e => if IsHigh M e then rep else e with hφ
  refine h.map φ (if_neg fun h => ?_) (fun a b hab => ?_) fun e he => ?_
  · obtain ⟨l, e | e⟩ := h <;> exact Sum.inl_ne_inr e
  · rcases hab with hab | ⟨v, l, l', rfl, rfl⟩
    · obtain ⟨p, hp, e⟩ := List.mem_map.1 (hW.mem_iff.1 hab)
      suffices Linked T.pairs (φ p.1) (φ p.2) by
        rcases Sym2.eq_iff.1 (show s(p.1, p.2) = s(a, b) from e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [this, this.symm]
      rcases List.mem_append.1 hp with hp | hp
      · have key : ∀ z, (IsHigh M z ∨ Linked T.pairs z rep) → Linked T.pairs (φ z) rep :=
          fun z hz => by
            by_cases hh : IsHigh M z
            · rw [hφ]; simp only [if_pos hh]; exact Relation.ReflTransGen.refl
            · rw [hφ]; simp only [if_neg hh]; exact hz.resolve_left hh
        exact (key _ (hE p hp).1).trans (key _ (hE p hp).2).symm
      · obtain ⟨h1, h2, h3⟩ := hR p hp
        simp only [hφ, if_neg h2, if_neg h3]
        exact linked_edge h1
    · by_cases hv : v = M ∨ v = M + 1
      · have hh : ∀ m, IsHigh M (End.leg v m) := fun m => ⟨m, hv.imp (by rintro rfl; rfl)
          (by rintro rfl; rfl)⟩
        simp only [hφ, if_pos (hh l), if_pos (hh l')]
        exact Relation.ReflTransGen.refl
      · have hh : ∀ m, ¬IsHigh M (End.leg v m) := fun m ⟨_, h⟩ =>
          hv (h.imp (fun h => (leg_inj.1 h).1) fun h => (leg_inj.1 h).1)
        simp only [hφ, if_neg (hh l), if_neg (hh l')]
        exact linked_vertex v l l'
  · rcases hT e he with ⟨h1, h2⟩ | hl
    · exact ⟨e, h1, by simp only [hφ, if_neg h2]; exact Relation.ReflTransGen.refl⟩
    · obtain ⟨x, hx, hx'⟩ := hrep
      exact ⟨x, hx, by simp only [hφ, if_pos hx']; exact hl⟩

/-- The derivation of the net with one vertex whose loop is at its legs `0` and `1`. -/
def sideLoop : Derivation :=
  .unzip (.unzip (.insert (.unzip (.stick false (.unzip (.unzip (.insert (.insert .noose .bubble
    (End.leg 0 2)) .associator (End.leg 0 0)) 0 3) 1 2) .balloon (End.leg 2 0)) 2 4) .bubble
    (End.leg 2 2)) 1 2) 2 0

/-- The connected nets of one size have the property. -/
def AdmitsSize (P : Skeleton → Prop) (k M : ℕ) : Prop :=
  ∀ (fs : List Bool) (L : List (End × End)), fs.length = M → WF ⟨k, fs, L, 0⟩ →
    Connected ⟨k, fs, L, 0⟩ → Admits P ⟨k, fs, L, 0⟩

end Net

open Net

/-- The net with one vertex whose loop is at its legs `0` and `1`. -/
theorem Seeded.admits_sideLoop (hP : Seeded P) :
    Admits P ⟨1, [false], [(End.leg 0 2, End.tangle 0), (End.leg 0 0, End.leg 0 1)], 0⟩ :=
  ⟨by decide, Derivation.holds hP (d := sideLoop) (by decide +kernel)⟩

section

variable {k M : ℕ} {fs : List Bool} {R : List (End × End)} {a b x₁ x₂ y r : End}

/-- A loop whose vertex is joined to the other vertex by its leg `2`. -/
theorem Seeded.admits_tadpole (hP : Seeded P) (ih : AdmitsSize P k M) (hfs : fs.length = M)
    {L : List (End × End)} (hL : (L.map edge).Perm (((a, End.leg (M + 1) 1) ::
      (End.leg (M + 1) 0, b) :: (End.leg M 2, End.leg (M + 1) 2) ::
      (End.leg M 0, End.leg M 1) :: R).map edge))
    (hW : Net.WF ⟨k, fs ++ [false, true], L, 0⟩)
    (hc : Connected ⟨k, fs ++ [false, true], L, 0⟩) :
    Admits P ⟨k, fs ++ [false, true], L, 0⟩ := by
  have hT : Net.WF ⟨k, fs, (a, b) :: R, 0⟩ := by
    show (Net.ports _).Perm (skelEnds k fs.length 0)
    rw [hfs]
    refine perm_skelEnds_last (List.Perm.trans ?_
      (((ports_perm_edge hL).symm.trans hW).trans (List.Perm.of_eq (by simp [hfs]))))
    rw [List.perm_iff_count]
    intro z
    simp only [ports_cons, List.cons_append, List.nil_append, List.count_cons]
    omega
  have hlow := fun {e} => not_isHigh_of_bound (e := e) hT hfs
  have hcT : Connected ⟨k, fs, (a, b) :: R, 0⟩ := by
    refine hc.replace (M := M) a (E := [(a, End.leg (M + 1) 1), (End.leg (M + 1) 0, b),
      (End.leg M 2, End.leg (M + 1) 2), (End.leg M 0, End.leg M 1)]) (R := R) hL
      ⟨End.leg M 0, (ports_perm_edge hL).symm.subset (by simp), 0, Or.inl rfl⟩
      (fun p hp => ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem hp),
        hlow (by simp [mem_ports_fst hp]), hlow (by simp [mem_ports_snd hp])⟩) ?_
      fun e he => Or.inl ⟨(ports_perm_edge hL).symm.subset (by
        simp only [ports_cons, List.mem_cons] at he ⊢
        tauto), hlow he⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨Or.inr .refl, Or.inl ⟨1, Or.inr rfl⟩⟩, ⟨Or.inl ⟨0, Or.inr rfl⟩,
      Or.inr (linked_edge (by simp [edge, Sym2.eq_swap]))⟩, ⟨Or.inl ⟨2, Or.inl rfl⟩,
      Or.inl ⟨2, Or.inr rfl⟩⟩, Or.inl ⟨0, Or.inl rfl⟩, Or.inl ⟨1, Or.inl rfl⟩⟩
  have hs := Holds.stick hP.closed true (x := (0, 2)) hT hP.admits_sideLoop.1
    (ih fs _ hfs hT hcT).2 hP.admits_sideLoop.2
  have hs' : Admits P ⟨k, fs ++ [false] ++ [true], _, 0⟩ := hs
  rw [List.append_assoc] at hs'
  refine Admits.congr hP.closed ?_ hs'
  refine List.Perm.trans ?_ hL.symm
  rw [List.perm_iff_count]
  intro z
  simp only [List.map_cons, List.map_nil, List.map_append, List.count_cons, List.count_append,
    List.count_nil, edge, Prod.map, shiftV_leg, hfs, List.length_singleton, if_true, Nat.zero_add]
  omega

/-- A bigon. -/
theorem Seeded.admits_bigon (hP : Seeded P) (ih : AdmitsSize P k M) (hfs : fs.length = M)
    {L : List (End × End)} (hL : (L.map edge).Perm (((a, End.leg M 0) ::
      (End.leg (M + 1) 0, b) :: (End.leg M 2, End.leg (M + 1) 1) ::
      (End.leg M 1, End.leg (M + 1) 2) :: R).map edge))
    (hW : Net.WF ⟨k, fs ++ [false, true], L, 0⟩)
    (hc : Connected ⟨k, fs ++ [false, true], L, 0⟩) :
    Admits P ⟨k, fs ++ [false, true], L, 0⟩ := by
  have hT : Net.WF ⟨k, fs, (a, b) :: R, 0⟩ := by
    show (Net.ports _).Perm (skelEnds k fs.length 0)
    rw [hfs]
    refine perm_skelEnds_last (List.Perm.trans ?_
      (((ports_perm_edge hL).symm.trans hW).trans (List.Perm.of_eq (by simp [hfs]))))
    rw [List.perm_iff_count]
    intro z
    simp only [ports_cons, List.cons_append, List.nil_append, List.count_cons]
    omega
  have hlow := fun {e} => not_isHigh_of_bound (e := e) hT hfs
  have hcT : Connected ⟨k, fs, (a, b) :: R, 0⟩ := by
    refine hc.replace (M := M) a (E := [(a, End.leg M 0), (End.leg (M + 1) 0, b),
      (End.leg M 2, End.leg (M + 1) 1), (End.leg M 1, End.leg (M + 1) 2)]) (R := R) hL
      ⟨End.leg M 0, (ports_perm_edge hL).symm.subset (by simp), 0, Or.inl rfl⟩
      (fun p hp => ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem hp),
        hlow (by simp [mem_ports_fst hp]), hlow (by simp [mem_ports_snd hp])⟩) ?_
      fun e he => Or.inl ⟨(ports_perm_edge hL).symm.subset (by
        simp only [ports_cons, List.mem_cons] at he ⊢
        tauto), hlow he⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨Or.inr .refl, Or.inl ⟨0, Or.inl rfl⟩⟩, ⟨Or.inl ⟨0, Or.inr rfl⟩,
      Or.inr (linked_edge (by simp [edge, Sym2.eq_swap]))⟩, ⟨Or.inl ⟨2, Or.inl rfl⟩,
      Or.inl ⟨1, Or.inr rfl⟩⟩, Or.inl ⟨1, Or.inl rfl⟩, Or.inl ⟨2, Or.inr rfl⟩⟩
  have hs := Holds.insert hP.closed (x := (0, 0)) (y := (1, 0))
    (M := [(End.leg 0 2, End.leg 1 1), (End.leg 0 1, End.leg 1 2)]) (gs := [false, true]) (m := 0)
    hT ((by decide : bubbleNet.WF).of_perm rfl rfl (by decide))
    (ih fs _ hfs hT hcT).2 (Holds.congr hP.closed (L := bubbleNet.pairs) (by decide) (by decide)
      hP.bubble)
  refine Admits.congr hP.closed ?_ hs
  refine List.Perm.trans ?_ hL.symm
  rw [List.perm_iff_count]
  intro z
  simp only [List.map_cons, List.map_nil, List.map_append, List.count_cons, List.count_append,
    List.count_nil, edge, Prod.map, shiftV_leg, hfs, Nat.zero_add, Nat.add_comm 1 M]
  omega

/-- **The flip.** The vertices of a path are joined to each other in the other way. -/
theorem Seeded.admits_flip (hP : Seeded P) (hfs : fs.length = M)
    (hT : Admits P ⟨k, fs ++ [true, true], (x₁, End.leg M 1) :: (x₂, End.leg M 2) ::
      (End.leg M 0, End.leg (M + 1) 1) :: (y, End.leg (M + 1) 2) ::
      (End.leg (M + 1) 0, r) :: R, 0⟩)
    (hlow : ∀ e ∈ x₁ :: x₂ :: y :: r :: Net.ports R, ¬IsHigh M e) :
    Admits P ⟨k, fs ++ [true, true], (x₁, End.leg (M + 1) 1) :: (x₂, End.leg M 1) ::
      (y, End.leg M 2) :: (End.leg M 0, End.leg (M + 1) 2) :: (End.leg (M + 1) 0, r) :: R, 0⟩ := by
  classical
  have hlen : (fs ++ [true, true]).length = M + 2 := by simp [hfs]
  have hfix : ∀ e ∈ x₁ :: x₂ :: y :: r :: Net.ports R, ∀ v w, M ≤ v → M ≤ w →
      shift₂ v w e = e := fun e he v w hv hw => by
    rcases hT.1.bound (e := e) (by
      simp only [ports_cons, List.mem_cons] at he ⊢
      tauto) with ⟨i, -, rfl⟩ | ⟨u, hu, l, rfl⟩
    · rfl
    · have hu' : u < M := by
        simp only [hlen] at hu
        have h1 : u ≠ M := fun e => hlow _ he ⟨l, Or.inl (e ▸ rfl)⟩
        have h2 : u ≠ M + 1 := fun e => hlow _ he ⟨l, Or.inr (e ▸ rfl)⟩
        omega
      show End.leg (shiftDown [v, w] u) l = _
      rw [shiftDown_pair, if_neg (by omega), if_neg (by omega)]
      rfl
  have hR : ∀ v w, M ≤ v → M ≤ w → R.map (Prod.map (shift₂ v w) (shift₂ v w)) = R :=
    fun v w hv hw => (List.map_congr_left fun p hp => Prod.ext
      (hfix _ (by simp [mem_ports_fst hp]) v w hv hw)
      (hfix _ (by simp [mem_ports_snd hp]) v w hv hw)).trans (List.map_id' R)
  have hs : ∀ u v w l, shift₂ v w (End.leg u l) = End.leg (shiftDown [v, w] u) l :=
    fun _ _ _ _ => rfl
  have hT' := hT.congr hP.closed (M := (End.leg (M + 1) 0, r) :: (x₁, End.leg M 1) ::
      (x₂, End.leg M 2) :: (End.leg M 0, End.leg (M + 1) 1) :: (y, End.leg (M + 1) 2) :: R) (by
    rw [List.perm_iff_count]
    intro z
    simp only [List.map_cons, List.count_cons]
    omega)
  have hA : Admits P ⟨2, [false, false, true, true], (End.tangle 0, End.leg 0 0) ::
      (End.leg 3 0, End.tangle 1) :: [(End.leg 0 2, End.leg 1 0), (End.leg 0 1, End.leg 2 2),
        (End.leg 1 2, End.leg 3 1), (End.leg 1 1, End.leg 2 1), (End.leg 2 0, End.leg 3 2)], 0⟩ :=
    Admits.congr hP.closed (L := associatorNet.pairs) (by decide)
      ⟨by decide, hP.associator⟩
  have h₁ := Holds.insert hP.closed (x := (0, 0)) (y := (3, 0)) hT'.1 hA.1 hT'.2 hA.2
  have h₁' : Admits P _ := h₁
  have h₂ := Admits.congr hP.closed (M := (End.leg (M + 1) 0, End.leg (M + 2) 0) ::
      (End.leg M 0, End.leg (M + 1) 1) :: (y, End.leg (M + 1) 2) ::
      (End.leg (M + 2) 1, End.leg (M + 4) 2) :: (End.leg (M + 2) 2, End.leg (M + 3) 0) ::
      (x₁, End.leg M 1) :: (x₂, End.leg M 2) :: (End.leg (M + 5) 0, r) ::
      (End.leg (M + 3) 2, End.leg (M + 5) 1) :: (End.leg (M + 3) 1, End.leg (M + 4) 1) ::
      (End.leg (M + 4) 0, End.leg (M + 5) 2) :: R) (by
    rw [List.perm_iff_count]
    intro z
    simp only [List.map_cons, List.map_nil, List.map_append, List.count_cons, List.count_append,
      List.count_nil, edge, Prod.map, shiftV_leg, hlen, Nat.zero_add, Nat.add_comm _ (M + 2),
      Nat.add_assoc, Nat.reduceAdd]
    omega) h₁'
  have hv₂ : (fs ++ [true, true] ++ [false, false, true, true]).getD (M + 1) true = true := by
    simp [List.getD_eq_getElem?_getD, hfs]
  have hw₂ : (fs ++ [true, true] ++ [false, false, true, true]).getD (M + 2) true = false := by
    simp [List.getD_eq_getElem?_getD, hfs]
  have h₃ : Admits P _ :=
    ⟨(relisted_unzip h₂.1 hv₂ hw₂).1, Holds.unzip hP.closed h₂.1 hv₂ hw₂ h₂.2⟩
  have hd : drop₂ (fs ++ [true, true] ++ [false, false, true, true]) (M + 1) (M + 2) =
      fs ++ [true, false, true, true] := by
    simp [drop₂, List.eraseIdx_append_of_length_le, hfs]
  rw [hd] at h₃
  have h₄ := Admits.congr hP.closed (M := (End.leg M 0, End.leg (M + 1) 0) ::
      (x₁, End.leg M 1) :: (x₂, End.leg M 2) ::
      (End.leg (M + 1) 1, End.leg (M + 2) 1) :: (End.leg (M + 1) 2, End.leg (M + 3) 1) ::
      (y, End.leg (M + 2) 2) :: (End.leg (M + 3) 0, r) ::
      (End.leg (M + 2) 0, End.leg (M + 3) 2) :: R) (by
    rw [List.perm_iff_count]
    intro z
    have hh : ∀ e ∈ x₁ :: x₂ :: y :: r :: Net.ports R, shift₂ (M + 1) (M + 2) e = e :=
      fun e he => hfix e he _ _ (by omega) (by omega)
    simp only [List.map_cons, hR _ _ (Nat.le_add_right M 1) (Nat.le_add_right M 2), Prod.map,
      hh x₁ (by simp), hh x₂ (by simp), hh y (by simp), hh r (by simp), hs, shiftDown_pair,
      List.count_cons, edge]
    simp
    omega) h₃
  have hv₄ : (fs ++ [true, false, true, true]).getD M true = true := by
    simp [List.getD_eq_getElem?_getD, hfs]
  have hw₄ : (fs ++ [true, false, true, true]).getD (M + 1) true = false := by
    simp [List.getD_eq_getElem?_getD, hfs]
  have h₅ : Admits P _ :=
    ⟨(relisted_unzip h₄.1 hv₄ hw₄).1, Holds.unzip hP.closed h₄.1 hv₄ hw₄ h₄.2⟩
  have hd' : drop₂ (fs ++ [true, false, true, true]) M (M + 1) = fs ++ [true, true] := by
    simp [drop₂, List.eraseIdx_append_of_length_le, hfs]
  rw [hd'] at h₅
  refine Admits.congr hP.closed ?_ h₅
  rw [List.perm_iff_count]
  intro z
  have hh : ∀ e ∈ x₁ :: x₂ :: y :: r :: Net.ports R, shift₂ M (M + 1) e = e :=
    fun e he => hfix e he _ _ le_rfl (by omega)
  simp only [List.map_cons, hR _ _ (le_refl M) (Nat.le_add_right M 1), Prod.map,
    hh x₁ (by simp), hh x₂ (by simp), hh y (by simp), hh r (by simp), hs, shiftDown_pair,
    List.count_cons, edge]
  simp
  omega

end

end SKTG

end WFoamB
