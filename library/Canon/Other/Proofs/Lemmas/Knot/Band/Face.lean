import Canon.Other.Proofs.Lemmas.Knot.SaddlePlanar

/-!
# Bands between planar diagrams lie in faces

If two edges of a planar code are rejoined crosswise, out-slot to in-slot, and the new code is
planar, then the band lies in one face, unless the edges lie in different pieces.

## Main results

* `LinkDiagram.canBand_of_exists_potential`.
-/

noncomputable section

open Function

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {x u : Fin D.numCrossings × Fin 4}
  {e' : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}

/-- In a planar code the two sides of an edge are different faces. -/
theorem exists_flux_potential (hD : D.IsPlanar) :
    ∃ ψ : Fin D.numCrossings × Fin 4 → ℝ, (∀ y, ψ (D.turn (D.edge y)) = ψ y) ∧
      ∀ y, D.isOutgoing y = true → ψ (D.edge y) - ψ y = 1 := by
  obtain ⟨ψ, hψ, hjump⟩ := hD.exists_potential
    (z := fun y => if D.isOutgoing y = true then 1 else -1) (fun y => by
      rw [D.isOutgoing_edge]
      cases D.isOutgoing y <;> simp) fun c => by
    rcases hp : D.isPositive c <;> simp [Fin.sum_univ_four, isOutgoing, hp]
  exact ⟨ψ, hψ, fun y hy => by rw [hjump y, if_pos hy]⟩

/-- The band of two planar codes that differ by rejoining two outgoing edges crosswise lies in one
face, unless it joins two pieces. -/
theorem canBand_of_exists_potential (hD : D.IsPlanar) (hx : D.isOutgoing x = true)
    (hu : D.isOutgoing u = true) (hex : e' x = D.edge u) (heu : e' u = D.edge x)
    (he' : Function.Involutive e')
    (heq : ∀ y, y ≠ x → y ≠ u → y ≠ D.edge x → y ≠ D.edge u → e' y = D.edge y)
    (hpot : ∀ z : Fin D.numCrossings × Fin 4 → ℝ, (∀ y, z (e' y) = -z y) →
      (∀ c, ∑ s, z (c, s) = 0) →
      ∃ ψ : Fin D.numCrossings × Fin 4 → ℝ,
        (∀ y, ψ (D.turn (e' y)) = ψ y) ∧ ∀ y, ψ (e' y) - ψ y = z y) :
    D.CanBand x u := by
  classical
  intro hmem
  have hpiece : D.pieceSetoid x u :=
    (mem_closureUnder_iff D.edge.injective D.turn_injective).1 hmem
  obtain ⟨θ, hθ, hθ1⟩ := exists_flux_potential hD
  have hface : ∀ {g : Fin D.numCrossings × Fin 4 → ℝ}, (∀ y, g (D.turn (D.edge y)) = g y) →
      D.faceSetoid ≤ Setoid.ker g := fun {g} hg => by
    refine Setoid.eqvGen_le ?_
    rintro y _ (rfl | rfl)
    · exact (hg y).symm
    · rfl
  suffices key : ∀ x u, D.isOutgoing x = true → D.isOutgoing u = true →
      ¬ D.faceSetoid x u → ¬ D.faceSetoid (D.edge x) (D.edge u) →
      ¬ D.faceSetoid x (D.edge u) → e' x = D.edge u → e' u = D.edge x →
      (∀ y, y ≠ x → y ≠ u → y ≠ D.edge x → y ≠ D.edge u → e' y = D.edge y) →
      D.pieceSetoid x u → False by
    by_contra hcon
    rw [not_or] at hcon
    have hxu : ¬ D.faceSetoid x u := fun h => hcon.1
      ((mem_closureUnder_iff (D.turn_injective.comp D.edge.injective) injective_id).2 h)
    have hxu' : ¬ D.faceSetoid (D.edge x) (D.edge u) := fun h => hcon.2
      ((mem_closureUnder_iff (D.turn_injective.comp D.edge.injective) injective_id).2 h)
    by_cases h : D.faceSetoid x (D.edge u)
    · refine key u x hu hx (fun h' => hxu (D.faceSetoid.symm' h'))
        (fun h' => hxu' (D.faceSetoid.symm' h')) (fun h' => ?_) heu hex
        (fun y h₁ h₂ h₃ h₄ => heq y h₂ h₁ h₄ h₃) (D.pieceSetoid.symm' hpiece)
      have a₁ : θ x = θ (D.edge u) := hface hθ h
      have a₂ : θ u = θ (D.edge x) := hface hθ h'
      linarith [hθ1 x hx, hθ1 u hu]
    · exact key x u hx hu hxu hxu' h hex heu heq hpiece
  clear! x u
  intro x u hx hu hxu hxu' hxeu hex heu heq hpiece
  have hflux : ∀ {y}, D.isOutgoing y = true → ¬ D.faceSetoid y (D.edge y) := fun {y} hy h => by
    have a : θ y = θ (D.edge y) := hface hθ h
    linarith [hθ1 y hy]
  -- the code with the four slots cut
  let cut : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun z =>
    if z = x ∨ z = u ∨ z = D.edge x ∨ z = D.edge u then z else D.edge z
  let K := generatedSetoid cut D.turn
  have hKturn : ∀ y, K y (D.turn y) := fun y => .rel _ _ (Or.inr rfl)
  have hKedge : ∀ y, y ≠ x → y ≠ u → y ≠ D.edge x → y ≠ D.edge u → K y (D.edge y) :=
    fun y h₁ h₂ h₃ h₄ => .rel _ _ (Or.inl (by simp [cut, h₁, h₂, h₃, h₄]))
  let φ : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun y => D.turn (D.edge y)
  have hφface : ∀ k y, D.faceSetoid y (φ^[k] y) := fun k y => by
    induction k with
    | zero => exact D.faceSetoid.refl' _
    | succ k ih =>
      rw [iterate_succ_apply']
      exact D.faceSetoid.trans' ih (.rel _ _ (Or.inl rfl))
  -- a face that leaves the class of a slot comes back over a cut edge
  have hwalk : ∀ y, ¬ K y (D.edge y) → ∃ w, D.faceSetoid y w ∧ ¬ K y w ∧ K y (D.edge w) := by
    intro y hy
    have hinj : Injective φ := D.turn_injective.comp D.edge.injective
    obtain ⟨n, hn, hper⟩ := hinj.mem_periodicPts y
    have h1 : ¬ K y (φ^[1] y) := fun h => hy (K.trans' h (K.symm' (hKturn _)))
    have hex : ∃ k, K y (φ^[k + 1] y) := ⟨n - 1, by
      rw [Nat.sub_add_cancel hn, show φ^[n] y = y from hper]⟩
    obtain ⟨k, hk, hmin⟩ : ∃ k, K y (φ^[k + 1] y) ∧ ∀ j < k, ¬ K y (φ^[j + 1] y) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    have hk0 : k ≠ 0 := fun h => h1 (by rw [h] at hk; exact hk)
    refine ⟨φ^[k] y, hφface k y, ?_, ?_⟩
    · have := hmin (k - 1) (by omega)
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0)] at this
    · rw [iterate_succ_apply'] at hk
      exact K.trans' hk (K.symm' (hKturn _))
  by_cases hKx : K x (D.edge x)
  swap
  · obtain ⟨w, hw, hwK, hwe⟩ := hwalk x hKx
    have hw₀ : w = x ∨ w = u ∨ w = D.edge x ∨ w = D.edge u := by
      by_contra hne
      simp only [not_or] at hne
      exact hwK (K.trans' hwe (K.symm' (hKedge w hne.1 hne.2.1 hne.2.2.1 hne.2.2.2)))
    rcases hw₀ with rfl | rfl | rfl | rfl
    exacts [hwK (K.refl' _), hxu hw, hflux hx hw, hxeu hw]
  by_cases hKu : K u (D.edge u)
  swap
  · obtain ⟨w, hw, hwK, hwe⟩ := hwalk u hKu
    have hw₀ : w = x ∨ w = u ∨ w = D.edge x ∨ w = D.edge u := by
      by_contra hne
      simp only [not_or] at hne
      exact hwK (K.trans' hwe (K.symm' (hKedge w hne.1 hne.2.1 hne.2.2.1 hne.2.2.2)))
    rcases hw₀ with rfl | rfl | rfl | rfl
    · exact hwK (K.trans' hwe (K.symm' hKx))
    · exact hwK (K.refl' _)
    · rw [D.edge_edge] at hwe
      exact hwK (K.trans' hwe hKx)
    · exact hflux hu hw
  -- the cut code is as connected as the code
  have hKxu : K x u := by
    have hle : D.pieceSetoid ≤ K := by
      refine Setoid.eqvGen_le ?_
      rintro y _ (rfl | rfl)
      · by_cases h : y = x ∨ y = u ∨ y = D.edge x ∨ y = D.edge u
        · rcases h with rfl | rfl | rfl | rfl
          · exact hKx
          · exact hKu
          · rw [D.edge_edge]; exact K.symm' hKx
          · rw [D.edge_edge]; exact K.symm' hKu
        · simp only [not_or] at h
          exact hKedge y h.1 h.2.1 h.2.2.1 h.2.2.2
      · exact hKturn y
    exact hle hpiece
  -- a potential of the code whose jumps at the two edges agree and which differs at them
  obtain ⟨f, hf, hfx, hfjump⟩ : ∃ f : Fin D.numCrossings × Fin 4 → ℝ,
      (∀ y, f (D.turn (D.edge y)) = f y) ∧ f x ≠ f u ∧
      f (D.edge x) - f x = f (D.edge u) - f u := by
    let ind : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 → ℝ := fun p y =>
      if D.faceSetoid p y then 1 else 0
    have hind : ∀ p y, ind p (D.turn (D.edge y)) = ind p y := fun p y =>
      if_congr ⟨fun h => D.faceSetoid.trans' h (D.faceSetoid.symm' (.rel _ _ (Or.inl rfl))),
        fun h => D.faceSetoid.trans' h (.rel _ _ (Or.inl rfl))⟩ rfl rfl
    have hone : ∀ {p y}, D.faceSetoid p y → ind p y = 1 := fun h => if_pos h
    have hzero : ∀ {p y}, ¬ D.faceSetoid p y → ind p y = 0 := fun h => if_neg h
    by_cases hc : D.faceSetoid u (D.edge x)
    · refine ⟨fun y => ind x y - ind (D.edge u) y, fun y => by simp only [hind], ?_, ?_⟩ <;>
        simp only [hone (D.faceSetoid.refl' x), hzero (fun h => hxeu (D.faceSetoid.symm' h)),
          hzero hxu, hzero (fun h => hflux hu (D.faceSetoid.symm' h)),
          hzero (fun h => hflux hx h), hzero hxeu, hone (D.faceSetoid.refl' (D.edge u)),
          hzero (fun h => hxu' (D.faceSetoid.symm' h))] <;> norm_num
    · refine ⟨fun y => ind x y + ind (D.edge x) y, fun y => by simp only [hind], ?_, ?_⟩ <;>
        simp only [hone (D.faceSetoid.refl' x), hzero (fun h => hflux hx (D.faceSetoid.symm' h)),
          hzero hxu, hzero (fun h => hc (D.faceSetoid.symm' h)), hzero (fun h => hflux hx h),
          hone (D.faceSetoid.refl' (D.edge x)), hzero hxeu, hzero hxu'] <;> norm_num
  set z := fun y => f (D.edge y) - f y with hz
  have hanti : ∀ y, z (e' y) = -z y := fun y => by
    by_cases h : y = x ∨ y = u ∨ y = D.edge x ∨ y = D.edge u
    · rcases h with rfl | rfl | rfl | rfl
      · simp [z, hex, D.edge_edge]; linarith
      · simp [z, heu, D.edge_edge]; linarith
      · rw [← heu, he', heu]; simp [z, D.edge_edge]; linarith
      · rw [← hex, he', hex]; simp [z, D.edge_edge]; linarith
    · simp only [not_or] at h
      simp [z, heq y h.1 h.2.1 h.2.2.1 h.2.2.2, D.edge_edge]
  have hfturn : ∀ w, f (D.turn w) = f (D.edge w) := fun w => by
    conv_lhs => rw [← D.edge_edge w]
    exact hf _
  obtain ⟨ψ, hψ, hψjump⟩ := hpot z hanti fun c => by
    simp only [Fin.sum_univ_four, hz, ← hfturn]
    simp only [UnorientedDiagram.turn, show (0 : Fin 4) + 1 = 1 from rfl,
      show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
      show (3 : Fin 4) + 1 = 0 from rfl]
    ring
  have hψturn : ∀ w, ψ (D.turn w) = ψ (e' w) := fun w => by
    conv_lhs => rw [← he' w]
    exact hψ _
  have hconst : K ≤ Setoid.ker fun y => f y - ψ y := by
    refine Setoid.eqvGen_le ?_
    rintro y _ (rfl | rfl)
    · show f y - ψ y = f (cut y) - ψ (cut y)
      by_cases h : y = x ∨ y = u ∨ y = D.edge x ∨ y = D.edge u
      · simp only [cut, if_pos h]
      · simp only [cut, if_neg h]
        simp only [not_or] at h
        have := hψjump y
        rw [heq y h.1 h.2.1 h.2.2.1 h.2.2.2] at this
        simp only [z] at this
        linarith
    · show f y - ψ y = f (D.turn y) - ψ (D.turn y)
      have := hψjump y
      simp only [z] at this
      linarith [hfturn y, hψturn y]
  have e₁ : f x - ψ x = f (D.edge x) - ψ (D.edge x) := hconst hKx
  have e₂ : f x - ψ x = f u - ψ u := hconst hKxu
  have e₃ := hψjump u
  rw [heu] at e₃
  simp only [z] at e₃
  exact hfx (by linarith)

end Canon.LinkDiagram
