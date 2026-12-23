/-
Glued triangles with new parameters.
-/
import Canon.Lemmas.Surface.SideGluing.Basic

/-!
# Glued triangles with new parameters

Homeomorphisms of the triangles that carry sides to sides turn a gluing into another one with the
same glued space.

## Main definitions

* `Surface.SideGluing.change`, `Surface.SideGluing.changeHomeomorph`: the gluing in new parameters.

## Main results

* `Surface.SideGluing.exists_straight`: in suitable parameters the sides are glued affinely.
-/

open Set Topology unitInterval

namespace Surface.SideGluing

open Published2.IdealTriangulation (flap)

variable {F : Type*} (G : SideGluing F)

/-- The gluing in new parameters: the side `p` at its new time `t` is the side `P p` at the time
`v p t`. -/
def change (P : Equiv.Perm (F × Fin 3)) (v : F × Fin 3 → I ≃ₜ I) : SideGluing F where
  partner p := P.symm (G.partner (P p))
  partner_partner p := by simp [G.partner_partner]
  map p := (v p).trans ((G.map (P p)).trans (v (P.symm (G.partner (P p)))).symm)
  map_map p t := by simp [G.partner_partner, G.map_map]
  map_of_partner_eq p h t := by
    have h' := (Equiv.symm_apply_eq P).1 h
    simp [h', G.map_of_partner_eq]

variable {G} {P : Equiv.Perm (F × Fin 3)} {v : F × Fin 3 → I ≃ₜ I}
  {E : F → stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3)}

/-- Points are glued in the new parameters when they are glued in the old ones. -/
theorem change_glued_iff
    (hE : ∀ p t, (P p).1 = p.1 ∧ E p.1 (flap p.2 t 0) = flap (P p).2 (v p t) 0)
    {a b : (_ : F) × stdSimplex ℝ (Fin 3)} :
    (G.change P v).Glued a b ↔ G.Glued ⟨a.1, E a.1 a.2⟩ ⟨b.1, E b.1 b.2⟩ := by
  have key : ∀ p t, (⟨p.1, E p.1 (flap p.2 t 0)⟩ : (_ : F) × stdSimplex ℝ (Fin 3)) =
      ⟨(P p).1, flap (P p).2 (v p t) 0⟩ := fun p t => by rw [(hE p t).1, (hE p t).2]
  have hinj : ∀ a b : (_ : F) × stdSimplex ℝ (Fin 3),
      (⟨a.1, E a.1 a.2⟩ : (_ : F) × stdSimplex ℝ (Fin 3)) = ⟨b.1, E b.1 b.2⟩ → a = b := by
    rintro ⟨f, x⟩ ⟨g, y⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl : f = g := h1
    obtain rfl : x = y := (E f).injective (eq_of_heq h2)
    rfl
  constructor
  · rintro ⟨p, t, rfl, rfl⟩
    refine ⟨P p, v p t, key p t, (key _ _).trans ?_⟩
    simp [change]
  · rintro ⟨p, t, ha, hb⟩
    refine ⟨P.symm p, (v (P.symm p)).symm t, hinj _ _ (ha.trans ?_), hinj _ _ (hb.trans ?_)⟩
    · rw [key]
      simp
    · rw [key]
      simp [change]

/-- The glued space is the same. -/
def changeHomeomorph
    (hE : ∀ p t, (P p).1 = p.1 ∧ E p.1 (flap p.2 t 0) = flap (P p).2 (v p t) 0) :
    (G.change P v).Space ≃ₜ G.Space where
  toEquiv := Quot.congr (Equiv.sigmaCongrRight fun f => (E f).toEquiv) fun _ _ =>
    change_glued_iff hE
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_sigma fun f => continuous_sigmaMk.comp (E f).continuous))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_sigma fun f => continuous_sigmaMk.comp (E f).symm.continuous))

/-- The points of the triangles under this homeomorphism. -/
theorem changeHomeomorph_point
    (hE : ∀ p t, (P p).1 = p.1 ∧ E p.1 (flap p.2 t 0) = flap (P p).2 (v p t) 0) (f : F)
    (x : stdSimplex ℝ (Fin 3)) :
    changeHomeomorph hE ((G.change P v).point f x) = G.point f (E f x) :=
  rfl

/-- One side can be chosen from every pair. -/
theorem exists_halves (G : SideGluing F) : ∃ A : Set (F × Fin 3), ∀ p, (p ∈ A ∨ G.partner p ∈ A) ∧
    (p ∈ A → G.partner p ∈ A → G.partner p = p) := by
  refine ⟨{p | Quot.out (G.edge p) = p}, fun p => ?_⟩
  have h' : G.edge (G.partner p) = G.edge p := (Quot.sound rfl : G.edge p = _).symm
  rw [mem_ofPred_eq, mem_ofPred_eq, h']
  exact ⟨edge_eq_edge_iff.1 (Quot.out_eq (G.edge p)).symm, fun h1 h2 => h2.symm.trans h1⟩

/-- **Straight gluings.**  In suitable parameters of the sides they are glued affinely. -/
theorem exists_straight (G : SideGluing F) :
    ∃ u : F × Fin 3 → I ≃ₜ I, (∀ p, u p 0 = 0 ∧ u p 1 = 1) ∧
      ∀ p, (∀ t, (G.change 1 u).map p t = t) ∨ ∀ t, (G.change 1 u).map p t = σ t := by
  classical
  obtain ⟨A, hA⟩ := G.exists_halves
  let m : F × Fin 3 → I ≃ₜ I := fun p => G.map (G.partner p)
  let u : F × Fin 3 → I ≃ₜ I := fun p => if p ∈ A then .refl I else
    if m p 0 = 0 then m p else symmHomeomorph.trans (m p)
  have hu : ∀ p, p ∉ A → (∀ t, u p t = m p t) ∨ ∀ t, u p t = m p (σ t) := fun p hp => by
    by_cases h : m p 0 = 0
    · exact Or.inl fun t => by simp only [u, if_neg hp, if_pos h]
    · exact Or.inr fun t => by simp only [u, if_neg hp, if_neg h]; rfl
  have hu' : ∀ p, p ∈ A → ∀ t, u p t = t := fun p hp t => by simp only [u, if_pos hp]; rfl
  have hmap : ∀ p t s, G.map p (u p t) = u (G.partner p) s → (G.change 1 u).map p t = s :=
    fun p t s h => (u (G.partner p)).symm_apply_eq.2 h
  refine ⟨u, fun p => ?_, fun p => ?_⟩
  · by_cases hp : p ∈ A
    · exact ⟨hu' p hp 0, hu' p hp 1⟩
    · rcases map_ends (m p) with h | h
      · simpa only [u, if_neg hp, if_pos h.1] using h
      · have h0 : ¬ m p 0 = 0 := fun h' => zero_ne_one (h'.symm.trans h.1)
        simp only [u, if_neg hp, if_neg h0]
        exact ⟨(congrArg (m p) symm_zero).trans h.2, (congrArg (m p) symm_one).trans h.1⟩
  · by_cases hp : p ∈ A
    · by_cases hq : G.partner p ∈ A
      · exact Or.inl ((G.change 1 u).map_of_partner_eq p ((hA p).2 hp hq))
      refine (hu _ hq).imp (fun h t => hmap p t _ ?_) fun h t => hmap p t _ ?_
      · rw [hu' p hp, h]
        simp only [m, G.partner_partner]
      · rw [hu' p hp, h, symm_symm]
        simp only [m, G.partner_partner]
    · have hq : G.partner p ∈ A := (hA p).1.resolve_left hp
      have hm : ∀ t, G.map p (m p t) = t := fun t => by
        simpa only [G.partner_partner] using G.map_map (G.partner p) t
      refine (hu p hp).imp (fun h t => hmap p t _ ?_) fun h t => hmap p t _ ?_
      · rw [h, hm, hu' _ hq]
      · rw [h, hm, hu' _ hq]

end Surface.SideGluing
