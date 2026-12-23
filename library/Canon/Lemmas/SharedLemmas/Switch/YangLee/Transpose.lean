import Canon.Lemmas.SharedLemmas.Switch.YangLee.TorusNets

/-!
# Transposition of a honeycomb torus

The reflection `(i, j) ↦ (j, i)` of the faces gives a bijection between the edges of the torus
of `a × b` cells and those of the torus of `b × a` cells, under which each face goes to the
mirrored face.

* `transposeEdge`: the bijection of the edges.
* `map_face_transpose`: it carries the face `(i, j)` to the face `(j, i)`, side `k` to side
  `3 - k`.
* `loop_transpose`, `mem_stringNets_transpose_iff`: it carries loops and string nets.
* `LoopsCommute.transpose`, `finrank_groundStates_transpose`: commutation of the loops and the
  rank of the ground states do not change.
-/

namespace SharedLemmas.GoldenNet

open YangLee.StringNet YangLeeNet

variable {a b : ℕ}

/-- The edge of the transposed torus that an edge goes to. -/
def transposeEdgeFun (e : TorusEdge a b) : TorusEdge b a :=
  (![0, 2, 1] e.1, e.2.2 + 1, e.2.1 - 1)

/-- Transposing twice gives the edge back. -/
theorem transposeEdgeFun_transposeEdgeFun (e : TorusEdge a b) :
    transposeEdgeFun (transposeEdgeFun e) = e := by
  obtain ⟨k, i, j⟩ := e
  fin_cases k <;> simp [transposeEdgeFun]

variable (a b) in
/-- The bijection between the edges of the `a × b` torus and of the `b × a` torus. -/
def transposeEdge : TorusEdge a b ≃ TorusEdge b a where
  toFun := transposeEdgeFun
  invFun := transposeEdgeFun
  left_inv := transposeEdgeFun_transposeEdgeFun
  right_inv := transposeEdgeFun_transposeEdgeFun

/-- The inverse of the transposition is the transposition of the transposed torus. -/
theorem transposeEdge_symm : (transposeEdge a b).symm = transposeEdge b a := rfl

/-- Hexagons with the same sides and legs are equal. -/
theorem hexagon_eq_of_side_leg {E : Type*} {h g : Hexagon E} (hs : h.side = g.side)
    (hl : h.leg = g.leg) : h = g := by
  obtain ⟨_, _, _, _⟩ := h
  obtain ⟨_, _, _, _⟩ := g
  subst hs hl
  rfl

/-- The transposition carries the face `(i, j)` to the mirrored face `(j, i)`. -/
theorem map_face_transpose (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b) :
    (face ha hb f).map (transposeEdge a b) = (face hb ha f.swap).mirror 3 := by
  obtain ⟨i, j⟩ := f
  apply hexagon_eq_of_side_leg <;> funext k <;> fin_cases k <;>
    simp [Hexagon.map, Hexagon.mirror, face, faceSide, faceLeg, transposeEdge, transposeEdgeFun,
      Prod.ext_iff, Fin.reduceSub, add_assoc, one_add_one_eq_two]
  all_goals ring

/-- A labelling of the transposed torus is admissible exactly when its pullback is. -/
theorem isAdmissible_comp_transposeEdge (c : TorusEdge b a → Bool) :
    IsAdmissible (unroll (c ∘ transposeEdge a b)) ↔ IsAdmissible (unroll c) := by
  have key : ∀ (a b : ℕ) (c : TorusEdge b a → Bool), IsAdmissible (unroll c) →
      IsAdmissible (unroll (c ∘ transposeEdge a b)) := by
    intro a b c hc
    rw [isAdmissible_unroll_iff] at hc ⊢
    intro i j
    have h1 := (hc (j + 1) (i - 1)).1
    have h2 := (hc (j + 1) (i - 1)).2
    rw [admissible_swap_right] at h1 h2
    refine ⟨by simpa [transposeEdge, transposeEdgeFun] using h1, ?_⟩
    simpa [transposeEdge, transposeEdgeFun, sub_eq_add_neg, add_assoc] using h2
  refine ⟨fun h => ?_, key a b c⟩
  have := key b a _ h
  rwa [Function.comp_assoc, ← transposeEdge_symm, Equiv.symm_comp_self, Function.comp_id] at this

variable {K : Type*} [CommRing K] (p : Param K)

variable (a b K) in
/-- The functions of the labellings of the transposed torus, as functions of the labellings of
the torus. -/
noncomputable def transposeFun :
    ((TorusEdge b a → Bool) → K) ≃ₗ[K] ((TorusEdge a b → Bool) → K) :=
  LinearEquiv.funCongrLeft K K ((transposeEdge a b).arrowCongr (Equiv.refl Bool))

/-- The value of a transposed function. -/
theorem transposeFun_apply (φ : (TorusEdge b a → Bool) → K) (c : TorusEdge a b → Bool) :
    transposeFun a b K φ c = φ (c ∘ (transposeEdge a b).symm) := rfl

/-- Transposition keeps string nets. -/
theorem mem_stringNets_transpose_iff (φ : (TorusEdge b a → Bool) → K) :
    transposeFun a b K φ ∈ stringNets a b K ↔ φ ∈ stringNets b a K := by
  constructor
  · intro h d hd
    have := h (d ∘ transposeEdge a b) (by rwa [isAdmissible_comp_transposeEdge])
    rwa [transposeFun_apply, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
  · intro h c hc
    rw [transposeFun_apply]
    refine h _ fun h' => hc ?_
    rwa [← isAdmissible_comp_transposeEdge, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id] at h'

/-- Transposition carries the loop of the face `(j, i)` to the loop of the face `(i, j)`. -/
theorem loop_transpose (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b)
    (φ : (TorusEdge b a → Bool) → K) :
    (face ha hb f).loop p (transposeFun a b K φ) =
      transposeFun a b K ((face hb ha f.swap).loop p φ) := by
  funext c
  rw [transposeFun_apply, ← Hexagon.loop_mirror p (face hb ha f.swap) 3,
    ← map_face_transpose ha hb f, Hexagon.loop_map, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id]
  rfl

/-- A face fixes a transposed function exactly when the transposed face fixes the function. -/
theorem isFixed_transpose_iff (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b)
    (φ : (TorusEdge b a → Bool) → K) :
    (face ha hb f).IsFixed p (transposeFun a b K φ) ↔ (face hb ha f.swap).IsFixed p φ := by
  rw [Hexagon.IsFixed, Hexagon.IsFixed, loop_transpose, ← map_smul]
  exact (transposeFun a b K).injective.eq_iff

variable {p} in
/-- Commutation of the loops carries over to the transposed torus. -/
theorem LoopsCommute.transpose {ha : a ≠ 1} {hb : b ≠ 1} (h : LoopsCommute p ha hb) :
    LoopsCommute p hb ha := by
  intro f g φ hφ
  have := h f.swap g.swap (transposeFun a b K φ) ((mem_stringNets_transpose_iff φ).2 hφ)
  simp only [loop_transpose, Prod.swap_swap] at this
  exact (transposeFun a b K).injective this

/-- Transposition carries the ground states of one torus onto those of the other. -/
theorem groundStates_transpose (ha : a ≠ 1) (hb : b ≠ 1) :
    (groundStates p hb ha).map (transposeFun a b K).toLinearMap = groundStates p ha hb := by
  ext ψ
  obtain ⟨φ, rfl⟩ := (transposeFun a b K).surjective ψ
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_groundStates, mem_groundStates,
    mem_stringNets_transpose_iff]
  simp only [isFixed_transpose_iff p ha hb]
  exact and_congr_right fun _ => ⟨fun h f => h f.swap, fun h f => by simpa using h f.swap⟩

/-- The ground states of a torus and of its transpose have the same rank. -/
theorem finrank_groundStates_transpose (ha : a ≠ 1) (hb : b ≠ 1) :
    Module.finrank K (groundStates p ha hb) = Module.finrank K (groundStates p hb ha) := by
  rw [← groundStates_transpose p ha hb]
  exact LinearEquiv.finrank_map_eq (transposeFun a b K) _

end SharedLemmas.GoldenNet
