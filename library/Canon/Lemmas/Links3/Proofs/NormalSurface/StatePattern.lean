import Canon.Export.Knot.NormalPattern
import Canon.Lemmas.NormalSurfaces.Pattern.FaceArcs

/-!
# States without returning arcs are normal patterns

A state `NormalSurfaces.State` on a gluing of tetrahedra colours places on the edges and divides
each face into regions.  On the boundary of each tetrahedron its arcs form an official pattern of
arcs `Export.ArcPattern`: the points are the changes of colour along the edges, and two of them are
joined in a face when they are the two ends of an arc between two regions.  No arc of the state
returns to its edge exactly when all these patterns are normal.

## Main results

* `Published3.Links.StatePattern.arcPattern`: the pattern on a tetrahedron.
* `Published3.Links.StatePattern.hasNoReturn_iff`: the agreement.
-/

open Finset Export NormalSurfaces

noncomputable section

namespace Published3.Links.StatePattern

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}

/-- The simplicial complex of one tetrahedron. -/
def tetrahedronComplex : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ h => h⟩

/-- The edge of a crossing with its place there, read from the lower end. -/
theorem exists_mark (φ : Q.Crossing) : ∃ x : Finset (Fin 4) × ℤ, ∀ p q, p < q → φ.OnEdge p q →
    x = ({p, q}, (φ.position q : ℤ)) := by
  obtain ⟨p, q, h⟩ := φ.exists_onEdge
  wlog hpq : p < q generalizing p q
  · exact this q p h.symm (lt_of_le_of_ne (not_lt.1 hpq) h.1.symm)
  refine ⟨({p, q}, φ.position q), fun p' q' hpq' h' => ?_⟩
  rcases h.edge_eq h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd hpq (not_lt.2 hpq'.le)

/-- The point of a crossing: its edge, and its place there, read from the lower end. -/
def mark (φ : Q.Crossing) : Finset (Fin 4) × ℤ := (exists_mark φ).choose

/-- The value of the point of a crossing. -/
theorem mark_eq {φ : Q.Crossing} {p q : Fin 4} (hpq : p < q) (h : φ.OnEdge p q) :
    mark φ = ({p, q}, (φ.position q : ℤ)) :=
  (exists_mark φ).choose_spec p q hpq h

/-- Every crossing is on an edge, read from the lower end. -/
theorem exists_lt_onEdge (φ : Q.Crossing) : ∃ p q, p < q ∧ φ.OnEdge p q := by
  obtain ⟨p, q, h⟩ := φ.exists_onEdge
  rcases lt_or_gt_of_ne h.1 with hpq | hpq
  · exact ⟨p, q, hpq, h⟩
  · exact ⟨q, p, hpq, h.symm⟩

/-- Crossings of one face at one place are equal. -/
theorem eq_of_position {φ ψ : Q.Crossing} (ht : φ.tetrahedron = ψ.tetrahedron)
    (hf : φ.face = ψ.face) {p q : Fin 4} (h : φ.OnEdge p q) (h' : ψ.OnEdge p q)
    (e : φ.position q = ψ.position q) : φ = ψ :=
  h.eq_of_switchIndex h' ht hf (by
    rw [State.Crossing.switchIndex, State.Crossing.switchIndex, ht, e])

/-- The edges of two crossings agree when they have one end in common, and the other. -/
theorem onEdge_of_pair_eq {φ : Q.Crossing} {p q p' q' : Fin 4} (h : φ.OnEdge p q)
    (e : ({p, q} : Finset (Fin 4)) = {p', q'}) : φ.OnEdge p' q' := by
  have hpq := h.1
  have key : ∀ p q p' q' : Fin 4, p ≠ q → ({p, q} : Finset (Fin 4)) = {p', q'} →
      p' = p ∧ q' = q ∨ p' = q ∧ q' = p := by decide
  rcases key p q p' q' hpq e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

/-- Crossings of one face with one point are equal. -/
theorem eq_of_mark {φ ψ : Q.Crossing} (ht : φ.tetrahedron = ψ.tetrahedron)
    (hf : φ.face = ψ.face) (e : mark φ = mark ψ) : φ = ψ := by
  obtain ⟨p, q, hpq, h⟩ := exists_lt_onEdge φ
  obtain ⟨p', q', hpq', h'⟩ := exists_lt_onEdge ψ
  rw [mark_eq hpq h, mark_eq hpq' h', Prod.mk.injEq] at e
  have h'' := onEdge_of_pair_eq h' e.1.symm
  rcases h'.edge_eq h'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact eq_of_position ht hf h h' (by exact_mod_cast e.2)
  · exact absurd hpq (not_lt.2 hpq'.le)

/-- A tetrahedron has finitely many points of crossings. -/
theorem finite_points (Q : State g N) (t : τ) :
    {x | ∃ φ : Q.Crossing, φ.tetrahedron = t ∧ mark φ = x}.Finite := by
  refine ((Set.toFinite (Set.univ : Set (Finset (Fin 4)))).prod
    (Set.finite_Icc (0 : ℤ) N)).subset ?_
  rintro _ ⟨φ, -, rfl⟩
  obtain ⟨p, q, hpq, h⟩ := exists_lt_onEdge φ
  rw [mark_eq hpq h]
  exact ⟨trivial, Int.natCast_nonneg _, Int.ofNat_le.2 h.isSwitch.le⟩

/-- The points of a state on a tetrahedron. -/
def points (Q : State g N) (t : τ) : Finset (Finset (Fin 4) × ℤ) := (finite_points Q t).toFinset

/-- The points on the rim of a face are those of the crossings of the face. -/
theorem isRimPoint_iff {t : τ} {F : Finset (Fin 4)} {x : Finset (Fin 4) × ℤ} :
    IsRimPoint tetrahedronComplex (points Q t) F x ↔
      ∃ φ : Q.Crossing, φ.tetrahedron = t ∧ univ.erase φ.face = F ∧ mark φ = x := by
  rw [IsRimPoint, points, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨-, hF, ⟨φ, rfl, rfl⟩, hsub⟩
    obtain ⟨a, rfl⟩ := (by decide : ∀ F : Finset (Fin 4), F.card = 3 → ∃ a, univ.erase a = F) F hF
    obtain ⟨p, q, hpq, h⟩ := exists_lt_onEdge φ
    rw [mark_eq hpq h, insert_subset_iff, singleton_subset_iff, mem_erase, mem_erase] at hsub
    let ψ : Q.Crossing := { φ with
      face := a
      onFace_near := h.2.1.onFace hsub.1.1.symm hsub.2.1.symm
      onFace_far := h.2.2.onFace hsub.1.1.symm hsub.2.1.symm }
    exact ⟨ψ, rfl, rfl, (mark_eq (φ := ψ) hpq h).trans (mark_eq hpq h).symm⟩
  · rintro ⟨φ, rfl, rfl, rfl⟩
    obtain ⟨p, q, hpq, h⟩ := exists_lt_onEdge φ
    have hc : (univ.erase φ.face).card = 3 := by simp
    refine ⟨card_pos.1 (by omega), hc, ⟨φ, rfl, rfl⟩, ?_⟩
    rw [mark_eq hpq h, insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_erase.2 ⟨h.face_ne.1.symm, mem_univ _⟩, mem_erase.2 ⟨h.face_ne.2.symm, mem_univ _⟩⟩

open Classical in
/-- The other end of the arc at a point of a face. -/
def partner (Q : State g N) (t : τ) (F : Finset (Fin 4)) (x : Finset (Fin 4) × ℤ) :
    Finset (Fin 4) × ℤ :=
  if h : ∃ φ : Q.Crossing, φ.tetrahedron = t ∧ univ.erase φ.face = F ∧ mark φ = x then
    mark h.choose.endFlip
  else x

/-- The other end of the arc at the point of a crossing. -/
theorem partner_mark (φ : Q.Crossing) :
    partner Q φ.tetrahedron (univ.erase φ.face) (mark φ) = mark φ.endFlip := by
  have h : ∃ ψ : Q.Crossing, ψ.tetrahedron = φ.tetrahedron ∧
    univ.erase ψ.face = univ.erase φ.face ∧ mark ψ = mark φ := ⟨φ, rfl, rfl, rfl⟩
  rw [partner, dif_pos h]
  obtain ⟨ht, hf, hm⟩ := h.choose_spec
  rw [eq_of_mark ht ((by decide : ∀ a b : Fin 4, univ.erase a = univ.erase b → a = b) _ _ hf) hm]

/-- The sides of a face in order: the first two are read from their lower ends. -/
theorem side_order : ∀ (a : Fin 4) (s : Fin 3),
    (s ≠ 2 → a.succAbove s < a.succAbove (s + 1)) ∧
    (s = 2 → a.succAbove (s + 1) < a.succAbove s) ∧
    ((∀ v ∈ ({a.succAbove s, a.succAbove (s + 1)} : Finset (Fin 4)), ∃ w ∈ univ.erase a, v < w) ↔
      s = 0) ∧
    ((∀ v ∈ ({a.succAbove s, a.succAbove (s + 1)} : Finset (Fin 4)), ∃ w ∈ univ.erase a, w < v) ↔
      s = 1) := by
  decide

/-- The place of a crossing on the rim of its face. -/
theorem rimPlace_mark {φ : Q.Crossing} {s : Fin 3}
    (h : φ.OnEdge (φ.face.succAbove s) (φ.face.succAbove (s + 1))) :
    rimPlace (univ.erase φ.face) (mark φ) =
      toLex (s.val,
        (φ.position (φ.face.succAbove (s + 1)) : ℤ) - if s = 2 then (N : ℤ) else 0) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := side_order φ.face s
  by_cases hs : s = 2
  · have e₁ := h.2.1.add_eq h.1
    have e₂ := h.2.2.add_eq h.1
    have e₃ := h.step
    have hpos : φ.position (φ.face.succAbove s) + φ.position (φ.face.succAbove (s + 1)) = N := by
      unfold State.Crossing.position
      omega
    rw [mark_eq (h₂ hs) h.symm, rimPlace, pair_comm,
      if_neg fun e => absurd (h₃.1 e) (hs ▸ by decide), if_neg fun e => absurd (h₄.1 e) (hs ▸ by decide), if_pos hs]
    refine congrArg toLex (Prod.ext (congrArg Fin.val hs).symm ?_)
    dsimp only
    omega
  · rw [mark_eq (h₁ hs) h, rimPlace, if_neg hs, sub_zero]
    by_cases h0 : s = 0
    · rw [if_pos (h₃.2 h0), h0]
      rfl
    · have h1 : s = 1 := by omega
      rw [if_neg fun e => h0 (h₃.1 e), if_pos (h₄.2 h1), h1]
      rfl

/-- The order on the rim is that of the numbers round the face. -/
theorem rimPlace_lt_iff {φ ψ : Q.Crossing} (hf : φ.face = ψ.face) {s u : Fin 3}
    (h : φ.OnEdge (φ.face.succAbove s) (φ.face.succAbove (s + 1)))
    (h' : ψ.OnEdge (ψ.face.succAbove u) (ψ.face.succAbove (u + 1))) :
    rimPlace (univ.erase φ.face) (mark φ) < rimPlace (univ.erase φ.face) (mark ψ) ↔
      (N + 1) * s.val + φ.position (φ.face.succAbove (s + 1)) <
        (N + 1) * u.val + ψ.position (ψ.face.succAbove (u + 1)) := by
  have hx := h.isSwitch.le
  have hy := h'.isSwitch.le
  rw [rimPlace_mark h, hf, rimPlace_mark h', Prod.Lex.toLex_lt_toLex]
  rw [hf] at hx
  generalize φ.position _ = x at *
  generalize ψ.position _ = y at *
  obtain rfl | rfl | rfl := fin3_cases s <;> obtain rfl | rfl | rfl := fin3_cases u <;>
    simp <;> omega

/-- Different crossings of a face have different numbers round it. -/
theorem place_ne {φ ψ : Q.Crossing} (ht : φ.tetrahedron = ψ.tetrahedron) (hne : φ ≠ ψ) {a : Fin 4}
    (hf : φ.face = a) (hf' : ψ.face = a) {s u : Fin 3}
    (h : φ.OnEdge (a.succAbove s) (a.succAbove (s + 1)))
    (h' : ψ.OnEdge (a.succAbove u) (a.succAbove (u + 1))) :
    (N + 1) * s.val + φ.position (a.succAbove (s + 1)) ≠
      (N + 1) * u.val + ψ.position (a.succAbove (u + 1)) := by
  intro e
  have hx := h.isSwitch.le
  have hy := h'.isSwitch.le
  obtain rfl : s = u := by
    generalize φ.position _ = x at *
    generalize ψ.position _ = y at *
    obtain rfl | rfl | rfl := fin3_cases s <;> obtain rfl | rfl | rfl := fin3_cases u <;>
      simp at e ⊢ <;> omega
  exact hne (eq_of_position ht (hf.trans hf'.symm) h h' (Nat.add_left_cancel e))

/-- Two arcs of one face do not interleave on its rim. -/
theorem not_crossing {φ ψ : Q.Crossing} (ht : ψ.tetrahedron = φ.tetrahedron)
    (hf : ψ.face = φ.face)
    (h₁ : rimPlace (univ.erase φ.face) (mark φ) < rimPlace (univ.erase φ.face) (mark ψ))
    (h₂ : rimPlace (univ.erase φ.face) (mark ψ) < rimPlace (univ.erase φ.face) (mark φ.endFlip)) :
    rimPlace (univ.erase φ.face) (mark φ) < rimPlace (univ.erase φ.face) (mark ψ.endFlip) ∧
      rimPlace (univ.erase φ.face) (mark ψ.endFlip) <
        rimPlace (univ.erase φ.face) (mark φ.endFlip) := by
  obtain ⟨-, hφt, hφf, -, -⟩ := φ.isOtherEnd_endFlip
  obtain ⟨-, hψt, hψf, -, -⟩ := ψ.isOtherEnd_endFlip
  have hne₁ : ψ ≠ φ := fun e => (e ▸ h₁).ne rfl
  have hne₂ : ψ ≠ φ.endFlip := fun e => (e ▸ h₂).ne rfl
  have hne₃ : ψ.endFlip ≠ φ := fun e => hne₂ (by rw [← e, State.Crossing.endFlip_endFlip])
  have hne₄ : ψ.endFlip ≠ φ.endFlip := fun e => hne₁ (by
    rw [← ψ.endFlip_endFlip, e, State.Crossing.endFlip_endFlip])
  have hs : ∀ χ : Q.Crossing, χ.face = φ.face →
      ∃ s : Fin 3, χ.OnEdge (φ.face.succAbove s) (φ.face.succAbove (s + 1)) := fun χ h =>
    h ▸ χ.exists_side
  obtain ⟨i, hi⟩ := hs φ rfl
  obtain ⟨i', hi'⟩ := hs φ.endFlip hφf
  obtain ⟨j, hj⟩ := hs ψ hf
  obtain ⟨j', hj'⟩ := hs ψ.endFlip (hψf.trans hf)
  have d₁ := place_ne ht.symm hne₁.symm rfl hf hi hj
  have d₂ := place_ne (hψt.trans ht).symm hne₃.symm rfl (hψf.trans hf) hi hj'
  have d₃ := place_ne (hφt.trans ht.symm) hne₂.symm hφf hf hi' hj
  have d₄ := place_ne (hφt.trans (hψt.trans ht).symm) hne₄.symm hφf (hψf.trans hf) hi' hj'
  have key := State.Crossing.sameSide_places rfl rfl ht hf hne₁ hne₂ hi hi' hj hj' rfl rfl rfl rfl
    d₁ d₂ d₃ d₄
  have lt_iff : ∀ {χ ω : Q.Crossing} {s u : Fin 3}, χ.face = φ.face → ω.face = φ.face →
      χ.OnEdge (φ.face.succAbove s) (φ.face.succAbove (s + 1)) →
      ω.OnEdge (φ.face.succAbove u) (φ.face.succAbove (u + 1)) →
      (rimPlace (univ.erase φ.face) (mark χ) < rimPlace (univ.erase φ.face) (mark ω) ↔
        (N + 1) * s.val + χ.position (φ.face.succAbove (s + 1)) <
          (N + 1) * u.val + ω.position (φ.face.succAbove (u + 1))) := by
    intro χ ω s u hχ hω h h'
    rw [← hχ] at h ⊢
    rw [← hχ, hχ.trans hω.symm] at h'
    rw [rimPlace_lt_iff (hχ.trans hω.symm) h h', hχ.trans hω.symm]
  rw [lt_iff rfl hf hi hj] at h₁
  rw [lt_iff hf hφf hj hi'] at h₂
  rw [lt_iff rfl (hψf.trans hf) hi hj', lt_iff (hψf.trans hf) hφf hj' hi']
  unfold SameSide at key
  omega

/-- **The pattern of a state on a tetrahedron**: its points are the changes of colour along the
edges, joined in a face when they are the ends of one arc. -/
def arcPattern (Q : State g N) (t : τ) : ArcPattern tetrahedronComplex where
  points := points Q t
  edge_mem x hx := by
    obtain ⟨φ, -, rfl⟩ := (finite_points Q t).mem_toFinset.1 hx
    obtain ⟨p, q, hpq, h⟩ := exists_lt_onEdge φ
    rw [mark_eq hpq h]
    exact ⟨insert_nonempty _ _, card_pair hpq.ne⟩
  partner := partner Q t
  partner_mem F x h := by
    obtain ⟨φ, rfl, rfl, rfl⟩ := isRimPoint_iff.1 h
    obtain ⟨-, ht, hf, -, -⟩ := φ.isOtherEnd_endFlip
    exact isRimPoint_iff.2 ⟨φ.endFlip, ht, by rw [hf], (partner_mark φ).symm⟩
  partner_ne F x h := by
    obtain ⟨φ, rfl, rfl, rfl⟩ := isRimPoint_iff.1 h
    obtain ⟨hne, ht, hf, -, -⟩ := φ.isOtherEnd_endFlip
    exact fun e => hne (eq_of_mark ht hf ((partner_mark φ).symm.trans e))
  partner_partner F x h := by
    obtain ⟨φ, rfl, rfl, rfl⟩ := isRimPoint_iff.1 h
    obtain ⟨-, ht, hf, -, -⟩ := φ.isOtherEnd_endFlip
    have := partner_mark φ.endFlip
    rwa [ht, hf, φ.endFlip_endFlip, ← partner_mark φ] at this
  partner_eq_self F x h := dif_neg fun h' => h (isRimPoint_iff.2 h')
  not_crossing F x z hx hz h₁ h₂ := by
    obtain ⟨φ, rfl, rfl, rfl⟩ := isRimPoint_iff.1 hx
    obtain ⟨ψ, ht, hf, rfl⟩ := isRimPoint_iff.1 hz
    have hf' : ψ.face = φ.face :=
      (by decide : ∀ a b : Fin 4, univ.erase a = univ.erase b → a = b) _ _ hf
    have e := partner_mark ψ
    rw [ht, hf'] at e
    rw [partner_mark] at h₂ ⊢
    rw [e]
    exact not_crossing ht hf' h₁ h₂

/-- **No arc returns exactly when the patterns are normal.** -/
theorem hasNoReturn_iff : Q.HasNoReturn ↔ ∀ t, (arcPattern Q t).IsNormal := by
  constructor
  · intro h t F x hx e
    obtain ⟨φ, rfl, rfl, rfl⟩ := isRimPoint_iff.1 hx
    obtain ⟨p, q, hpq, hφ⟩ := exists_lt_onEdge φ
    obtain ⟨p', q', hpq', hψ⟩ := exists_lt_onEdge φ.endFlip
    have e' : (mark φ.endFlip).1 = (mark φ).1 := (congrArg Prod.fst (partner_mark φ)).symm.trans e
    rw [mark_eq hpq hφ, mark_eq hpq' hψ] at e'
    exact h φ p q hφ (onEdge_of_pair_eq hψ e')
  · intro h φ p q hφ hψ
    refine h φ.tetrahedron _ _ (isRimPoint_iff.2 ⟨φ, rfl, rfl, rfl⟩)
      ((congrArg Prod.fst (partner_mark φ)).trans ?_)
    rcases lt_or_gt_of_ne hφ.1 with hpq | hpq
    · rw [mark_eq hpq hφ, mark_eq hpq hψ]
    · rw [mark_eq hpq hφ.symm, mark_eq hpq hψ.symm]

end Published3.Links.StatePattern
