/-
The turns of a slide from the rims of two bands.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandPoints
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideTurnsValues

/-!
# A slide seen on two subdivided rims

Two bands on one decomposition have rims along subdivided trees, and each spine is the union of
the two without one path of the other.  When these two paths and a third one close up to a
triangle with the turns of the union at its corners, the union carries the turns of a slide.

## Main results

* `exists_isSlideTurns_of_rims`: **the turns of the slide.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Rm₁ κ₁ Rm₂ κ₂ : Type t} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o p : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Y : F → Option (Center C)} {Γ Γ₁ Γ₂ : Set E}
  {S₁ : BandShape C Rm₁ κ₁} {j₁ : Rm₁ → D} {disc₁ : κ₁ → F} {pair₁ : Rm₁ → Rm₁}
  {S₂ : BandShape C Rm₂ κ₂} {j₂ : Rm₂ → D} {disc₂ : κ₂ → F} {pair₂ : Rm₂ → Rm₂}

/-- A side after the first of a run follows a side before the last. -/
theorem exists_next_of_isChain {R : Type t} {s : R → R} : ∀ {k : List R} {y b : R},
    (k ++ [y]).IsChain (fun a a' => s a = a') → b ∈ k ++ [y] →
      b = (k ++ [y]).head (by simp) ∨ ∃ a ∈ k, s a = b := by
  intro k
  induction k with
  | nil =>
    intro y b _ hb
    exact Or.inl (by simpa using hb)
  | cons a k ih =>
    intro y b hc hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Or.inl rfl
    have hc' : (k ++ [y]).IsChain (fun a a' => s a = a') := hc.of_cons
    rcases ih hc' hb with e | ⟨a', ha', e⟩
    · refine Or.inr ⟨a, List.mem_cons_self, ?_⟩
      rw [e]
      cases k with
      | nil => simpa using hc
      | cons c k => exact (List.isChain_cons_cons.1 hc).1
    · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', e⟩

/-- The darts of the two sides of a run are those of its points and its two ends. -/
theorem mem_pathDarts_iff {R : Type t} {s fl : R → R} {j : R → D} {tw : D → D} {k : List R} {y : R}
    (hc : (k ++ [y]).IsChain (fun a a' => s a = a'))
    (ht : ∀ a ∈ k, tw (j a) = M.flip (j (s a)))
    (hf : M.flip (j ((k ++ [y]).head (by simp))) = j (fl ((k ++ [y]).head (by simp)))) (x : D) :
    (∃ b ∈ k ++ [y], x = j b ∨ x = M.flip (j b)) ↔
      (∃ v ∈ k.map j, x = v ∨ x = tw v) ∨ x = j y ∨
        x = j (fl ((k ++ [y]).head (by simp))) := by
  constructor
  · rintro ⟨b, hb, rfl | rfl⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact Or.inl ⟨j b, List.mem_map_of_mem hb, Or.inl rfl⟩
      · exact Or.inr (Or.inl (by rw [List.mem_singleton.1 hb]))
    · rcases exists_next_of_isChain hc hb with rfl | ⟨a, ha, rfl⟩
      · exact Or.inr (Or.inr hf)
      · exact Or.inl ⟨j a, List.mem_map_of_mem ha, Or.inr (ht a ha).symm⟩
  · rintro (⟨v, hv, e⟩ | rfl | rfl)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      rcases e with rfl | rfl
      · exact ⟨a, List.mem_append_left _ ha, Or.inl rfl⟩
      · obtain ⟨u, w, e⟩ := List.append_of_mem ha
        refine ⟨s a, ?_, Or.inr (ht a ha)⟩
        rw [e, List.append_assoc, List.cons_append] at hc ⊢
        have := (List.isChain_append.1 hc).2.1
        cases w with
        | nil =>
          simp only [List.nil_append, List.isChain_cons_cons] at this
          simp [this.1]
        | cons c w =>
          simp only [List.cons_append, List.isChain_cons_cons] at this
          simp [this.1]
    · exact ⟨y, by simp, Or.inl rfl⟩
    · exact ⟨_, List.head_mem _, Or.inr hf.symm⟩

/-- A run read backwards turns at its points. -/
theorem isChain_turns_reverse {R : Type t} {s : R → R} {j : R → D} {Θ : Set E} {k : List R} {y : R}
    (hc : (k ++ [y]).IsChain (fun a a' => s a = a'))
    (hn : ∀ a ∈ k, IsNextIn M Θ (j a) (M.flip (j (s a)))) :
    (((k ++ [y]).reverse).map j).IsChain fun x y => IsNextIn M Θ y (M.flip x) := by
  rw [List.isChain_map, List.isChain_reverse]
  induction k with
  | nil => simp
  | cons a k ih =>
    have hc' : (k ++ [y]).IsChain (fun a a' => s a = a') := hc.of_cons
    rw [List.cons_append, List.isChain_cons] at hc ⊢
    refine ⟨fun b hb => ?_, ih hc' fun b hb => hn b (List.mem_cons_of_mem _ hb)⟩
    have := hn a List.mem_cons_self
    rwa [hc.1 b hb] at this

/-- A run read along the other sides turns at its points. -/
theorem isChain_turns_flip {R : Type t} {s : R → R} {j : R → D} {Θ : Set E} {k : List R} {y : R}
    (hc : (k ++ [y]).IsChain (fun a a' => s a = a'))
    (hn : ∀ a ∈ k, IsNextIn M Θ (M.flip (j (s a))) (j a)) :
    ((k ++ [y]).map fun b => M.flip (j b)).IsChain fun x y => IsNextIn M Θ y (M.flip x) := by
  rw [List.isChain_map]
  induction k with
  | nil => simp
  | cons a k ih =>
    have hc' : (k ++ [y]).IsChain (fun a a' => s a = a') := hc.of_cons
    rw [List.cons_append, List.isChain_cons] at hc ⊢
    refine ⟨fun b hb => ?_, ih hc' fun b hb => hn b (List.mem_cons_of_mem _ hb)⟩
    have := hn a List.mem_cons_self
    rw [hc.1 b hb] at this
    rwa [M.flip_flip]

open Classical in
/-- **The turns of a slide from two rims.**  The listed sides begin with the runs of `Q` and of
`L` and go on with the same points.  The spines leave out these two runs of the union; the third
run goes through common points to `P`, and at the corners of the triangle the turns of the union
are those of its cell. -/
theorem exists_isSlideTurns_of_rims (h₁ : IsBandIn S₁ M o base Y Γ₁ j₁ disc₁)
    (hp₁ : ∀ b, pair₁ b ≠ b → M.flip (j₁ b) = j₁ (pair₁ b))
    (hp₁' : ∀ b, pair₁ b = b → Y (M.face (M.flip (j₁ b))) ≠ none)
    {sgn₁ : Rm₁ → Bool} (hsgn₁ : ∀ b, p.1 (M.flip (j₁ b)) = sgn₁ b)
    (h₂ : IsBandIn S₂ M o base Y Γ₂ j₂ disc₂)
    (hp₂ : ∀ b, pair₂ b ≠ b → M.flip (j₂ b) = j₂ (pair₂ b))
    (hp₂' : ∀ b, pair₂ b = b → Y (M.face (M.flip (j₂ b))) ≠ none)
    {sgn₂ : Rm₂ → Bool} (hsgn₂ : ∀ b, p.1 (M.flip (j₂ b)) = sgn₂ b)
    {kQ kP r₁ : List Rm₁} {hQ hP b₁ : Rm₁} {T₁ : TreeShape} {σ₁ τ₁ : Rm₁ → Rm₁}
    {d₁ : Rm₁ → κ₁} (hS₁ : IsTreePathShape { S₁ with sign := sgn₁ } pair₁ (kQ ++ r₁) b₁ T₁
      σ₁ τ₁ d₁)
    {kL r₂ : List Rm₂} {hL b₂ : Rm₂} {T₂ : TreeShape} {σ₂ τ₂ : Rm₂ → Rm₂} {d₂ : Rm₂ → κ₂}
    (hS₂ : IsTreePathShape { S₂ with sign := sgn₂ } pair₂ (kL ++ r₂) b₂ T₂ σ₂ τ₂ d₂)
    (hr : r₁.map j₁ = r₂.map j₂)
    (hΓ : ∀ e, e ∈ Γ ↔ e ∈ Γ₁ ∨ e ∈ Γ₂)
    (hL₁ : ∀ x, M.edge x ∈ Γ →
      (M.edge x ∉ Γ₁ ↔ ∃ b ∈ kL ++ [hL], x = j₂ b ∨ x = M.flip (j₂ b)))
    (hQ₂ : ∀ x, M.edge x ∈ Γ →
      (M.edge x ∉ Γ₂ ↔ ∃ b ∈ kQ ++ [hQ], x = j₁ b ∨ x = M.flip (j₁ b)))
    (hcL : (kL ++ [hL]).IsChain fun a a' => S₂.next a = a')
    (hcQ : (kQ ++ [hQ]).IsChain fun a a' => S₁.next a = a')
    (hcP : (kP ++ [hP]).IsChain fun a a' => S₁.next a = a')
    (hkP : ∀ a ∈ kP, a ∈ r₁) (hkeep₁ : IsKeptSide S₁ pair₁ (kQ ++ r₁) hQ ∧
      IsKeptSide S₁ pair₁ (kQ ++ r₁) hP)
    (hkeep₂ : IsKeptSide S₂ pair₂ (kL ++ r₂) hL ∧
      IsKeptSide S₂ pair₂ (kL ++ r₂) (pair₂ ((kL ++ [hL]).head (by simp))))
    (hkeep₁' : IsKeptSide S₁ pair₁ (kQ ++ r₁) (pair₁ ((kQ ++ [hQ]).head (by simp))))
    (hne₂ : pair₂ ((kL ++ [hL]).head (by simp)) ≠ (kL ++ [hL]).head (by simp))
    (hne₁ : pair₁ ((kQ ++ [hQ]).head (by simp)) ≠ (kQ ++ [hQ]).head (by simp))
    (hoffL : ∀ a ∈ kL, ¬OnSpine M Γ₁ (M.vert (j₂ a)))
    (hoffQ : ∀ a ∈ kQ, ¬OnSpine M Γ₂ (M.vert (j₁ a)))
    (hendL : ∀ x ∈ [j₂ hL, j₂ (pair₂ ((kL ++ [hL]).head (by simp)))], ∀ a ∈ kQ ++ r₁,
      M.vert x ≠ M.vert (j₁ a))
    (hendQ : ∀ x ∈ [j₁ hQ, j₁ (pair₁ ((kQ ++ [hQ]).head (by simp)))], ∀ a ∈ kL ++ r₂,
      M.vert x ≠ M.vert (j₂ a))
    (hvL : M.vert (j₂ hL) ≠ M.vert (j₂ (pair₂ ((kL ++ [hL]).head (by simp)))))
    (hvQ : M.vert (j₁ hQ) ≠ M.vert (j₁ (pair₁ ((kQ ++ [hQ]).head (by simp)))))
    (hnd₂ : (kL ++ [hL]).Nodup) (hnd₁ : ((kP ++ [hP]) ++ (kQ ++ [hQ])).Nodup)
    (hPQ : pair₁ ((kQ ++ [hQ]).head (by simp)) ≠ hP)
    (hjP : IsNextIn M Γ (j₁ hP) (j₂ hL))
    (hjQ : IsNextIn M Γ (j₁ hQ) (M.flip (j₁ ((kP ++ [hP]).head (by simp)))))
    (hjL : IsNextIn M Γ (j₂ (pair₂ ((kL ++ [hL]).head (by simp))))
      (j₁ (pair₁ ((kQ ++ [hQ]).head (by simp))))) :
    ∃ (tw : D → D) (Δ : List D),
      IsSlideTurns M Γ p tw (kL.map j₂) (kQ.map j₁) (r₁.map j₁) (j₂ hL)
          (j₂ (pair₂ ((kL ++ [hL]).head (by simp)))) [j₁ hP] (j₁ hQ)
          (j₁ (pair₁ ((kQ ++ [hQ]).head (by simp)))) Δ ∧
        (∀ x, M.edge x ∈ Γ₁ ↔ M.edge x ∈ Γ ∧ (∀ v ∈ kL.map j₂, x ≠ v ∧ x ≠ tw v) ∧
          x ≠ j₂ (pair₂ ((kL ++ [hL]).head (by simp))) ∧ x ≠ j₂ hL) ∧
        ∀ x, M.edge x ∈ Γ₂ ↔ M.edge x ∈ Γ ∧ (∀ v ∈ kQ.map j₁, x ≠ v ∧ x ≠ tw v) ∧
          x ≠ j₁ hQ ∧ x ≠ j₁ (pair₁ ((kQ ++ [hQ]).head (by simp))) := by
  set xL := (kL ++ [hL]).head (by simp) with hxL
  set xQ := (kQ ++ [hQ]).head (by simp) with hxQ
  have hsub₁ : ∀ {x}, M.edge x ∈ Γ₁ → M.edge x ∈ Γ := fun hx => (hΓ _).2 (Or.inl hx)
  have hsub₂ : ∀ {x}, M.edge x ∈ Γ₂ → M.edge x ∈ Γ := fun hx => (hΓ _).2 (Or.inr hx)
  have hpt₁ : ∀ {a}, a ∈ kQ ++ r₁ → IsNextIn M Γ₁ (j₁ a) (M.flip (j₁ (S₁.next a))) ∧
      IsNextIn M Γ₁ (M.flip (j₁ (S₁.next a))) (j₁ a) ∧ M.flip (j₁ (S₁.next a)) ≠ j₁ a :=
    fun ha => h₁.isNextIn_point hp₁ hp₁' hS₁ ha
  have hpt₂ : ∀ {a}, a ∈ kL ++ r₂ → IsNextIn M Γ₂ (j₂ a) (M.flip (j₂ (S₂.next a))) ∧
      IsNextIn M Γ₂ (M.flip (j₂ (S₂.next a))) (j₂ a) ∧ M.flip (j₂ (S₂.next a)) ≠ j₂ a :=
    fun ha => h₂.isNextIn_point hp₂ hp₂' hS₂ ha
  -- a spine dart at a point of one band is in that spine
  have hat₁ : ∀ {a}, a ∈ kQ ++ r₁ → ∀ x, M.vert x = M.vert (j₁ a) → M.edge x ∈ Γ →
      M.edge x ∈ Γ₁ := fun {a} ha x hx hmem => by
    by_contra hn
    obtain ⟨b, hb, e⟩ := (hL₁ x hmem).1 hn
    have key : ∀ a' ∈ kL, M.vert (j₂ a') ≠ M.vert (j₁ a) := fun a' ha' e' =>
      hoffL a' ha' ⟨j₁ a, e'.symm, (h₁.edge_mem a).1⟩
    rcases e with rfl | rfl
    · rcases List.mem_append.1 hb with hb | hb
      · exact key b hb hx
      · exact hendL (j₂ hL) (by simp) a ha (by rw [← hx, List.mem_singleton.1 hb])
    · rcases exists_next_of_isChain hcL hb with rfl | ⟨a', ha', rfl⟩
      · exact hendL (j₂ (pair₂ xL)) (by simp) a ha (by rw [← hx, hp₂ _ hne₂])
      · exact key a' ha'
          (((hpt₂ (List.mem_append_left _ ha')).1.vert_eq).symm.trans hx)
  have hat₂ : ∀ {a}, a ∈ kL ++ r₂ → ∀ x, M.vert x = M.vert (j₂ a) → M.edge x ∈ Γ →
      M.edge x ∈ Γ₂ := fun {a} ha x hx hmem => by
    by_contra hn
    obtain ⟨b, hb, e⟩ := (hQ₂ x hmem).1 hn
    have key : ∀ a' ∈ kQ, M.vert (j₁ a') ≠ M.vert (j₂ a) := fun a' ha' e' =>
      hoffQ a' ha' ⟨j₂ a, e'.symm, (h₂.edge_mem a).1⟩
    rcases e with rfl | rfl
    · rcases List.mem_append.1 hb with hb | hb
      · exact key b hb hx
      · exact hendQ (j₁ hQ) (by simp) a ha (by rw [← hx, List.mem_singleton.1 hb])
    · rcases exists_next_of_isChain hcQ hb with rfl | ⟨a', ha', rfl⟩
      · exact hendQ (j₁ (pair₁ xQ)) (by simp) a ha (by rw [← hx, hp₁ _ hne₁])
      · exact key a' ha'
          (((hpt₁ (List.mem_append_left _ ha')).1.vert_eq).symm.trans hx)
  -- the other dart at a point
  let tw : D → D := fun z =>
    if hz : ∃ a ∈ kQ ++ r₁, j₁ a = z then M.flip (j₁ (S₁.next hz.choose))
    else if hz : ∃ a ∈ kL ++ r₂, j₂ a = z then M.flip (j₂ (S₂.next hz.choose)) else z
  have htw₁ : ∀ a ∈ kQ ++ r₁, tw (j₁ a) = M.flip (j₁ (S₁.next a)) := fun a ha => by
    have hz : ∃ a' ∈ kQ ++ r₁, j₁ a' = j₁ a := ⟨a, ha, rfl⟩
    simp only [tw, dif_pos hz]
    rw [h₁.cutRim.injective hz.choose_spec.2]
  have hlift₁ : ∀ {a}, a ∈ kQ ++ r₁ → IsNextIn M Γ (j₁ a) (M.flip (j₁ (S₁.next a))) ∧
      IsNextIn M Γ (M.flip (j₁ (S₁.next a))) (j₁ a) := fun {a} ha =>
    ⟨(hpt₁ ha).1.extend fun z hz hm => hat₁ ha z hz hm,
      (hpt₁ ha).2.1.extend fun z hz hm => hat₁ ha z (hz.trans (hpt₁ ha).1.vert_eq) hm⟩
  have hlift₂ : ∀ {a}, a ∈ kL ++ r₂ → IsNextIn M Γ (j₂ a) (M.flip (j₂ (S₂.next a))) ∧
      IsNextIn M Γ (M.flip (j₂ (S₂.next a))) (j₂ a) := fun {a} ha =>
    ⟨(hpt₂ ha).1.extend fun z hz hm => hat₂ ha z hz hm,
      (hpt₂ ha).2.1.extend fun z hz hm => hat₂ ha z (hz.trans (hpt₂ ha).1.vert_eq) hm⟩
  have htw₂ : ∀ a ∈ kL ++ r₂, tw (j₂ a) = M.flip (j₂ (S₂.next a)) := fun a ha => by
    by_cases hz : ∃ a' ∈ kQ ++ r₁, j₁ a' = j₂ a
    · obtain ⟨a', ha', e⟩ := hz
      rw [← e, htw₁ a' ha']
      exact IsNextIn.unique (hlift₁ ha').1 (e ▸ (hlift₂ ha).1) (hsub₁ (h₁.edge_mem _).2)
        (hsub₂ (h₂.edge_mem _).2)
    · have hz' : ∃ a' ∈ kL ++ r₂, j₂ a' = j₂ a := ⟨a, ha, rfl⟩
      simp only [tw, dif_neg hz, dif_pos hz']
      rw [h₂.cutRim.injective hz'.choose_spec.2]
  -- the spines
  have hd₂ := mem_pathDarts_iff (M := M) (fl := pair₂) hcL
    (fun a ha => htw₂ a (List.mem_append_left _ ha))
    (hp₂ _ hne₂)
  have hd₁ := mem_pathDarts_iff (M := M) (fl := pair₁) hcQ
    (fun a ha => htw₁ a (List.mem_append_left _ ha))
    (hp₁ _ hne₁)
  have hΓ₁ : ∀ x, M.edge x ∈ Γ₁ ↔ M.edge x ∈ Γ ∧ (∀ v ∈ kL.map j₂, x ≠ v ∧ x ≠ tw v) ∧
      x ≠ j₂ (pair₂ xL) ∧ x ≠ j₂ hL := fun x => by
    refine ⟨fun hx => ⟨hsub₁ hx, ?_⟩, fun ⟨hx, hn⟩ => ?_⟩
    · have hn : ¬∃ b ∈ kL ++ [hL], x = j₂ b ∨ x = M.flip (j₂ b) := fun e =>
        (hL₁ x (hsub₁ hx)).2 e hx
      simp only [hd₂, not_or, not_exists, not_and] at hn
      exact ⟨fun v hv => hn.1 v hv, hn.2.2, hn.2.1⟩
    · by_contra hc
      rcases (hd₂ x).1 ((hL₁ x hx).1 hc) with ⟨v, hv, e⟩ | e | e
      exacts [e.elim (hn.1 v hv).1 (hn.1 v hv).2, hn.2.2 e, hn.2.1 e]
  have hΓ₂ : ∀ x, M.edge x ∈ Γ₂ ↔ M.edge x ∈ Γ ∧ (∀ v ∈ kQ.map j₁, x ≠ v ∧ x ≠ tw v) ∧
      x ≠ j₁ hQ ∧ x ≠ j₁ (pair₁ xQ) := fun x => by
    refine ⟨fun hx => ⟨hsub₂ hx, ?_⟩, fun ⟨hx, hn⟩ => ?_⟩
    · have hn : ¬∃ b ∈ kQ ++ [hQ], x = j₁ b ∨ x = M.flip (j₁ b) := fun e =>
        (hQ₂ x (hsub₂ hx)).2 e hx
      simp only [hd₁, not_or, not_exists, not_and] at hn
      exact ⟨fun v hv => hn.1 v hv, hn.2⟩
    · by_contra hc
      rcases (hd₁ x).1 ((hQ₂ x hx).1 hc) with ⟨v, hv, e⟩ | e | e
      exacts [e.elim (hn.1 v hv).1 (hn.1 v hv).2, hn.2.1 e, hn.2.2 e]
  -- points and kept sides
  have hpts : ∀ v ∈ kL.map j₂ ++ kQ.map j₁ ++ r₁.map j₁,
      (∃ a ∈ kL, v = j₂ a) ∨ ∃ a ∈ kQ ++ r₁, v = j₁ a := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · rcases List.mem_append.1 hv with hv | hv <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exacts [Or.inl ⟨a, ha, rfl⟩, Or.inr ⟨a, List.mem_append_left _ ha, rfl⟩]
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact Or.inr ⟨a, List.mem_append_right _ ha, rfl⟩
  have hk₁ : ∀ {b}, IsKeptSide S₁ pair₁ (kQ ++ r₁) b →
      ∀ v ∈ kL.map j₂ ++ kQ.map j₁ ++ r₁.map j₁, j₁ b ≠ v ∧ j₁ b ≠ tw v := fun {b} hb v hv => by
    rcases hpts v hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact ((hΓ₁ _).1 (h₁.edge_mem b).1).2.1 _ (List.mem_map_of_mem ha)
    · rw [htw₁ a ha]
      exact h₁.kept_ne hp₁ hp₁' hb ha
  have hk₂ : ∀ {b}, IsKeptSide S₂ pair₂ (kL ++ r₂) b →
      ∀ v ∈ kL.map j₂ ++ kQ.map j₁ ++ r₁.map j₁, j₂ b ≠ v ∧ j₂ b ≠ tw v := fun {b} hb v hv => by
    rw [hr] at hv
    rcases List.mem_append.1 hv with hv' | hv'
    · rcases List.mem_append.1 hv' with hv'' | hv''
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv''
        rw [htw₂ a (List.mem_append_left _ ha)]
        exact h₂.kept_ne hp₂ hp₂' hb (List.mem_append_left _ ha)
      · exact ((hΓ₂ _).1 (h₂.edge_mem b).1).2.1 _ hv''
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv'
      rw [htw₂ a (List.mem_append_right _ ha)]
      exact h₂.kept_ne hp₂ hp₂' hb (List.mem_append_right _ ha)
  have hchainP : ∀ a ∈ kP, a ∈ kQ ++ r₁ := fun a ha => List.mem_append_right _ (hkP a ha)
  -- the cell of the triangle
  set BL := (kL ++ [hL]).map fun b => M.flip (j₂ b)
  set BP := ((kP ++ [hP]).reverse).map j₁
  set BQ := ((kQ ++ [hQ]).reverse).map j₁
  obtain ⟨Δ₀, hΔ₀⟩ : ∃ Δ₀, BL = j₂ (pair₂ xL) :: Δ₀ := by
    refine ⟨((kL ++ [hL]).tail).map fun b => M.flip (j₂ b), ?_⟩
    rw [← hp₂ _ hne₂, hxL]
    conv_lhs => rw [show BL = (kL ++ [hL]).map (fun b => M.flip (j₂ b)) from rfl,
      ← List.cons_head_tail (l := kL ++ [hL]) (by simp)]
    rfl
  refine ⟨tw, Δ₀ ++ BP ++ BQ, ⟨?valency, ?mem_spine, ?ends_mem, ?nodup, ?ends_ne, ?path_left,
    ?path_right, ?order, ⟨hvL.symm, hvQ⟩, ?outside, ?spine_cell, ?turn_cell,
    ?nodup_cell, ?cell⟩, hΓ₁, hΓ₂⟩
  case valency =>
    intro v hv
    rcases hpts v hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · have ha' := List.mem_append_left r₂ ha
      rw [htw₂ a ha']
      refine ⟨(hlift₂ ha').1, (hlift₂ ha').2, (hpt₂ ha').2.2, ?_⟩
      have e := p.2 (j₂ a)
      rw [hsgn₂] at e
      rw [hsgn₂, show sgn₂ (S₂.next a) = sgn₂ a from hS₂.sign_eq a ha', e]
    · rw [htw₁ a ha]
      refine ⟨(hlift₁ ha).1, (hlift₁ ha).2, (hpt₁ ha).2.2, ?_⟩
      have e := p.2 (j₁ a)
      rw [hsgn₁] at e
      rw [hsgn₁, show sgn₁ (S₁.next a) = sgn₁ a from hS₁.sign_eq a ha, e]
  case mem_spine =>
    intro v hv
    rcases hpts v hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [htw₂ a (List.mem_append_left _ ha)]
      exact ⟨hsub₂ (h₂.edge_mem a).1, hsub₂ (h₂.edge_mem _).2⟩
    · rw [htw₁ a ha]
      exact ⟨hsub₁ (h₁.edge_mem a).1, hsub₁ (h₁.edge_mem _).2⟩
  case ends_mem =>
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
    exact ⟨hsub₂ (h₂.edge_mem _).1, hsub₂ (h₂.edge_mem _).1, hsub₁ (h₁.edge_mem _).1,
      hsub₁ (h₁.edge_mem _).1, hsub₁ (h₁.edge_mem _).1, fun _ h => absurd h List.not_mem_nil⟩
  case nodup =>
    rw [List.append_assoc, List.map_append, List.map_map, ← List.map_append (f := j₁),
      List.map_map, List.nodup_append]
    refine ⟨(List.nodup_map_iff_inj_on hS₂.nodup.1.of_append_left).2 fun a ha a' ha' e =>
        h₂.point_injective hp₂ hp₂' hS₂ (List.mem_append_left _ ha') (List.mem_append_left _ ha) e,
      (List.nodup_map_iff_inj_on hS₁.nodup.1).2 fun a ha a' ha' e =>
        h₁.point_injective hp₁ hp₁' hS₁ ha' ha e, ?_⟩
    intro z hz z' hz'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hz'
    exact fun e => hoffL a ha ⟨j₁ a', e.symm, (h₁.edge_mem a').1⟩
  case ends_ne =>
    simp only [List.forall_mem_cons]
    exact ⟨hk₂ hkeep₂.1, hk₂ hkeep₂.2, hk₁ hkeep₁.1, hk₁ hkeep₁',
      fun _ h => absurd h List.not_mem_nil⟩
  case path_left =>
    refine Or.inl ?_
    cases kL with
    | nil =>
      show M.flip (j₂ (pair₂ hL)) = j₂ hL
      rw [← hp₂ hL hne₂, M.flip_flip]
    | cons a k =>
      exact isPathThrough_run hcL (by
        show M.flip (j₂ (pair₂ a)) = j₂ a
        rw [← hp₂ a hne₂, M.flip_flip]) fun b hb => htw₂ b (List.mem_append_left _ hb)
  case path_right =>
    refine Or.inr ?_
    cases kQ with
    | nil =>
      show M.flip (j₁ (pair₁ hQ)) = j₁ hQ
      rw [← hp₁ hQ hne₁, M.flip_flip]
    | cons a k =>
      exact isPathThrough_run hcQ (by
        show M.flip (j₁ (pair₁ a)) = j₁ a
        rw [← hp₁ a hne₁, M.flip_flip]) fun b hb => htw₁ b (List.mem_append_left _ hb)
  case order =>
    intro A v B hAB
    obtain ⟨A', B', hAB', rfl, hB'⟩ := List.map_eq_append_iff.1 hAB
    rcases B' with _ | ⟨a, B''⟩
    · simp at hB'
    obtain ⟨rfl, -⟩ := List.cons.inj hB'
    have har : a ∈ r₁ := by rw [hAB']; simp
    rcases hS₁.path (kQ ++ A') a B'' (by rw [hAB', List.append_assoc]) with
      ⟨a', ha', e⟩ | ⟨hno, hpair⟩
    · refine Or.inr ⟨j₁ a', List.mem_map_of_mem ?_, ?_⟩
      · rcases List.mem_append.1 ha' with hq | hq
        · exfalso
          obtain ⟨u, w, rfl⟩ := List.append_of_mem hq
          have hc := hcQ
          rw [List.append_assoc, List.cons_append] at hc
          have hc' := (List.isChain_append.1 hc).2.1
          have hdis := (List.nodup_append.1 hS₁.nodup.1).2.2
          change S₁.next a' = a at e
          cases w with
          | nil =>
            simp only [List.nil_append, List.isChain_cons_cons] at hc'
            exact hkeep₁.1.1 (List.mem_append_right _ (hc'.1 ▸ e ▸ har))
          | cons c w =>
            simp only [List.cons_append, List.isChain_cons_cons] at hc'
            exact hdis c (by simp) c (hc'.1 ▸ e ▸ har) rfl
        · exact hq
      · have hmem : a' ∈ kQ ++ r₁ := by
          rw [hAB']
          rcases List.mem_append.1 ha' with hq | hq <;> simp [hq]
        rw [htw₁ a' hmem]
        exact congrArg (fun b => M.flip (j₁ b)) e.symm
    · refine Or.inl fun u hu => ?_
      rcases hpts u hu with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · have hn : M.vert (M.flip (j₁ a)) ≠ M.vert (j₂ c) := fun e =>
          hoffL c hc ⟨_, e, (h₁.edge_mem a).2⟩
        exact ⟨fun e => hn (congrArg _ e), fun e => hn ((congrArg _ e).trans (by
          rw [htw₂ c (List.mem_append_left _ hc)]
          exact (hpt₂ (List.mem_append_left _ hc)).1.vert_eq))⟩
      · rw [htw₁ c hc]
        refine ⟨fun e => ?_, fun e => hno c hc (h₁.cutRim.injective (M.flip.injective e)).symm⟩
        by_cases hd : pair₁ a = a
        · exact h₁.side_ne_flip hp₁' hd e.symm
        · rw [hp₁ a hd] at e
          exact hpair hd (h₁.cutRim.injective e ▸ hc)
  case outside =>
    have hLn : M.edge (j₂ hL) ∉ Γ₁ := fun e => ((hΓ₁ _).1 e).2.2.2 rfl
    have hL'n : M.edge (j₂ (pair₂ xL)) ∉ Γ₁ := fun e => ((hΓ₁ _).1 e).2.2.1 rfl
    simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨fun e => hvL (congrArg _ e), fun e => hLn (e ▸ (h₁.edge_mem _).1),
      fun e => hLn (e ▸ (h₁.edge_mem _).1)⟩, fun e => hL'n (e ▸ (h₁.edge_mem _).1),
      fun e => hPQ (h₁.cutRim.injective e), fun e => hvQ (congrArg _ e).symm⟩
  case spine_cell =>
    intro x hx
    have hmem : x ∈ BL ++ BP ++ BQ := by
      rw [hΔ₀]
      exact List.mem_cons_of_mem _ hx
    rcases List.mem_append.1 hmem with hx | hx
    · rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exacts [hsub₂ (h₂.edge_mem b).2, hsub₁ (h₁.edge_mem b).1]
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact hsub₁ (h₁.edge_mem b).1
  case turn_cell =>
    rw [show j₂ (pair₂ xL) :: (Δ₀ ++ BP ++ BQ ++ [j₂ (pair₂ xL)]) =
      BL ++ (BP ++ (BQ ++ [j₂ (pair₂ xL)])) by simp [hΔ₀]]
    have hBL := isChain_turns_flip (j := j₂) hcL fun a ha =>
      (hlift₂ (List.mem_append_left _ ha)).2
    have hBP := isChain_turns_reverse (j := j₁) hcP fun a ha => (hlift₁ (hchainP a ha)).1
    have hBQ := isChain_turns_reverse (j := j₁) hcQ fun a ha =>
      (hlift₁ (List.mem_append_left _ ha)).1
    refine List.isChain_append.2 ⟨hBL, List.isChain_append.2 ⟨hBP, List.isChain_append.2
      ⟨hBQ, List.isChain_singleton _, ?_⟩, ?_⟩, ?_⟩
    all_goals
      intro x hx y hy
      simp only [BL, BP, BQ, List.getLast?_map, List.getLast?_reverse, List.head?_append,
        List.head?_map, List.head?_reverse, List.getLast?_concat, List.head?_cons,
        List.head?_eq_some_head (l := kP ++ [hP]) (by simp),
        List.head?_eq_some_head (l := kQ ++ [hQ]) (by simp),
        Option.map_some, Option.or_some, Option.some.injEq, Option.mem_def] at hx hy
      subst hx hy
    · rw [hp₁ _ hne₁]
      exact hjL
    · exact hjQ
    · rw [M.flip_flip]
      exact hjP
  case nodup_cell =>
    rw [show j₂ (pair₂ xL) :: (Δ₀ ++ BP ++ BQ) = BL ++ (BP ++ BQ) by simp [hΔ₀],
      List.nodup_append]
    refine ⟨hnd₂.map fun a b e => h₂.cutRim.injective (M.flip.injective e), ?_, ?_⟩
    · show (List.map j₁ _ ++ List.map j₁ _).Nodup
      rw [← List.map_append]
      exact (((List.reverse_perm _).append (List.reverse_perm _)).nodup_iff.2 hnd₁).map
        h₁.cutRim.injective
    · intro x hx y hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      have hy' : M.edge y ∈ Γ₁ := by
        rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy <;>
          exact (h₁.edge_mem c).1
      exact fun e => (hL₁ _ (hsub₂ (h₂.edge_mem b).2)).2 ⟨b, hb, Or.inr rfl⟩ (e ▸ hy')
  case cell =>
    rw [show j₂ (pair₂ xL) :: (Δ₀ ++ BP ++ BQ) = BL ++ BP ++ BQ by simp [hΔ₀],
      List.filter_append, List.filter_append]
    set keep := fun x : D =>
      decide (∀ v ∈ kL.map j₂ ++ kQ.map j₁ ++ r₁.map j₁, x ≠ v ∧ x ≠ tw v)
    have hrev : ∀ {k : List Rm₁} {y : Rm₁}, (∀ a ∈ k, a ∈ kQ ++ r₁) →
        IsKeptSide S₁ pair₁ (kQ ++ r₁) y →
        (((k ++ [y]).reverse).map j₁).filter keep = [j₁ y] := fun {k y} hk hy => by
      rw [List.reverse_concat, List.map_cons, List.filter_cons,
        if_pos (show keep (j₁ y) = true from decide_eq_true (hk₁ hy)),
        List.filter_eq_nil_iff.2 ?_]
      intro x hx hkeep
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      refine ((of_decide_eq_true hkeep) (j₁ a) ?_).1 rfl
      rw [List.append_assoc, ← List.map_append]
      exact List.mem_append_right _ (List.mem_map_of_mem (hk a (List.mem_reverse.1 ha)))
    rw [hrev hchainP hkeep₁.2, hrev (fun a ha => List.mem_append_left _ ha) hkeep₁.1, hΔ₀,
      List.filter_cons,
      if_pos (show keep (j₂ (pair₂ xL)) = true from decide_eq_true (hk₂ hkeep₂.2)),
      List.filter_eq_nil_iff.2 ?_]
    · rfl
    intro x hx hkeep
    have hx' : x ∈ (kL ++ [hL]).tail.map fun b => M.flip (j₂ b) := by
      have e : Δ₀ = BL.tail := by rw [hΔ₀, List.tail_cons]
      rwa [e, show BL.tail = (kL ++ [hL]).tail.map fun b => M.flip (j₂ b) from
        List.map_tail.symm] at hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx'
    rcases exists_next_of_isChain hcL (List.mem_of_mem_tail hb) with e | ⟨a, ha, rfl⟩
    · have := hnd₂
      rw [← List.cons_head_tail (l := kL ++ [hL]) (by simp)] at this
      exact (List.nodup_cons.1 this).1 (e ▸ hb)
    · exact ((of_decide_eq_true hkeep) (j₂ a) (by simp; exact Or.inl ⟨a, ha, rfl⟩)).2
        (htw₂ a (List.mem_append_left _ ha)).symm

end ShortProofs.TuraevViroExtended
