import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TwistPath
import Canon.Published3.Surface.HalfCollar

/-!
# Half collars of period one

A half collar of a closed curve may be written as a map of the strip `ℝ × [0, 1]` of period one in
the first variable (`Manifold3.SeifertIsotopy.IsHalfCollar`). In a Hausdorff space these maps are
the official half collars (`Published3.IsHalfCollar`), which are maps of the annulus `S¹ × [0, 1]`,
preceded by the covering of the annulus by the strip.

## Main results

* `Published3.Links.HalfCollars.isHalfCollar_iff`: the two notions agree.
-/

noncomputable section

open Set Topology unitInterval Real

namespace Published3.Links.HalfCollars

variable {X : Type*} [TopologicalSpace X]

/-- The covering of the annulus by the strip. -/
def cover (p : ℝ × I) : Circle × I := (Circle.exp (2 * π * p.1), p.2)

/-- The covering has period one. -/
theorem cover_eq_iff {p q : ℝ × I} : cover p = cover q ↔ p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := by
  rw [cover, cover, Prod.mk.injEq, eq_comm, Circle.exp_eq_exp, and_comm]
  refine and_congr_right fun _ => exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  have := pi_pos
  nlinarith [mul_left_cancel₀ two_pi_pos.ne' (h.trans (by ring : _ = 2 * π * (p.1 + m)))]

/-- The covering is a quotient map. -/
theorem isQuotientMap_cover : IsQuotientMap cover := by
  have h : IsOpenMap fun x : ℝ => Circle.exp (2 * π * x) :=
    isLocalHomeomorph_circleExp.isOpenMap.comp (Homeomorph.mulLeft₀ _ two_pi_pos.ne').isOpenMap
  refine (h.prodMap IsOpenMap.id).isQuotientMap (by fun_prop) fun ⟨z, s⟩ => ?_
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  exact ⟨(θ / (2 * π), s), Prod.ext (congrArg Circle.exp (mul_div_cancel₀ θ two_pi_pos.ne')) rfl⟩

/-- **Half collars of period one are half collars.** -/
theorem isHalfCollar_iff [T2Space X] {Q : C(ℝ × I, X)} {F : Set X} :
    Manifold3.SeifertIsotopy.IsHalfCollar Q F ↔
      ∃ c : Circle × I → X, (∀ p, Q p = c (cover p)) ∧
        Published3.IsHalfCollar (fun z => c (z, 0)) F c := by
  have himage : ∀ {c : Circle × I → X}, (∀ p, Q p = c (cover p)) →
      Q '' (univ ×ˢ Ioo 0 1) = c '' {p | 0 < p.2 ∧ p.2 < 1} := fun {c} hc => by
    rw [← isQuotientMap_cover.surjective.image_preimage {p : Circle × I | 0 < p.2 ∧ p.2 < 1},
      image_image]
    simp only [← hc]
    congr 1
    ext p
    simp [cover]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isQuotientMap_cover.surjective.hasRightInverse
    have hc : ∀ p, Q p = Q (g (cover p)) := fun p => by
      obtain ⟨h1, m, h2⟩ := cover_eq_iff.1 (hg (cover p)).symm
      rw [← Prod.mk.eta (p := g (cover p)), h2, ← h1, h.periodic_int]
    have hsnd : ∀ z, (g z).2 = z.2 := fun z => congrArg Prod.snd (hg z)
    have hcont : Continuous fun z => Q (g z) :=
      isQuotientMap_cover.continuous_iff.2 (Q.continuous.congr hc)
    refine ⟨fun z => Q (g z), hc, (hcont.isClosedEmbedding fun z w e => ?_).isEmbedding,
      fun _ => rfl, fun z => ?_, fun z t ht => ?_, ?_⟩
    · rw [← hg z, ← hg w]
      exact cover_eq_iff.2 (h.injective _ _ e)
    · beta_reduce
      rw [← Prod.mk.eta (p := g (z, 0)), hsnd]
      exact h.notMem _
    · rw [← Prod.mk.eta (p := g (z, t)), hsnd]
      exact h.mem _ t ht
    · rw [← himage hc]
      exact h.isOpen
  · rintro ⟨c, hc, h⟩
    refine ⟨fun x s => ?_, fun p q e => ?_, fun x s hs => ?_, fun x => ?_, ?_⟩
    · rw [hc, hc]
      exact congrArg c (cover_eq_iff.2 ⟨rfl, -1, by push_cast; ring⟩)
    · rw [hc, hc] at e
      exact cover_eq_iff.1 (h.isEmbedding.injective e)
    · rw [hc]
      exact h.mem _ s hs
    · rw [hc]
      exact h.notMem _
    · rw [himage hc]
      exact h.isOpen_image

end Published3.Links.HalfCollars

end
