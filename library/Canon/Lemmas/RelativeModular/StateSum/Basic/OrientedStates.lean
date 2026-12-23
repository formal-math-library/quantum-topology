/-
The states of a colouring as maps on the oriented edges.
-/
import Canon.Lemmas.RelativeModular.StateSum.Basic.States

/-!
# States on the oriented edges

A state of a colouring gives to every oriented edge `e` an element `φ(e)` of the set `I^g` of
representatives, where `g` is the value of the colouring at `e`, such that `φ(-e) = φ(e)*`.  It is
determined by its values on one orientation of each edge.

## Main result

* `TuraevViro.HTriangulation.exists_equiv_orientedStates`: the two descriptions agree.
-/

open CategoryTheory MonoidalCategory

universe w₁ w v u

namespace TuraevViro.HTriangulation

open RelativeModular

variable {M : Type*} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}

/-- Glued edges are one edge of the triangulation. -/
theorem edgeBetween_perm (f : H.tri.Face) {a b : Fin 4} (h : a ≠ b)
    (ha : a ≠ (H.tri.side (f, false)).2) (hb : b ≠ (H.tri.side (f, false)).2) :
    H.edgeBetween (H.tri.side (f, true)).1 (H.tri.perm f a) (H.tri.perm f b)
        ((H.tri.perm f).injective.ne h) =
      H.edgeBetween (H.tri.side (f, false)).1 a b h :=
  (Quot.sound ⟨f, rfl, by simp [ha.symm, hb.symm], rfl, by
    simp [Finset.image_insert, Finset.image_singleton]⟩).symm

/-- A function on the oriented edges that glued edges share gives one on the edges, by their
directions. -/
theorem exists_apply_edgeBetween (ε : H.EdgeDirection) {β : Type*}
    (φ : ∀ (_ : H.tri.Tet) (a b : Fin 4), a ≠ b → β)
    (hφ : ∀ f a b h, a ≠ (H.tri.side (f, false)).2 → b ≠ (H.tri.side (f, false)).2 →
      φ (H.tri.side (f, true)).1 (H.tri.perm f a) (H.tri.perm f b)
        ((H.tri.perm f).injective.ne h) = φ (H.tri.side (f, false)).1 a b h) :
    ∃ c : H.tri.Edge → β, ∀ t a b h, ε.forward t a b = true →
      c (H.edgeBetween t a b h) = φ t a b h := by
  have key : ∀ p : H.tri.Tet × TetEdge, ∃ a b, ∃ h : a ≠ b,
      p.2.1 = {a, b} ∧ ε.forward p.1 a b = true := fun p => by
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 p.2.2
    cases h : ε.forward p.1 a b
    · exact ⟨b, a, hab.symm, by rw [hs, Finset.pair_comm], by rw [ε.forward_swap p.1 a b hab, h]; rfl⟩
    · exact ⟨a, b, hab, hs, h⟩
  choose a b hab hs hf using key
  have huniq : ∀ (p : H.tri.Tet × TetEdge) (x y : Fin 4) (h : x ≠ y), p.2.1 = {x, y} →
      ε.forward p.1 x y = true → φ p.1 (a p) (b p) (hab p) = φ p.1 x y h := by
    intro p x y h hp hxy
    have h₁ := (hs p).symm.trans hp
    have ha : a p = x ∨ a p = y := by
      have : a p ∈ ({x, y} : Finset (Fin 4)) := by rw [← h₁]; simp
      simpa using this
    have hb : b p = x ∨ b p = y := by
      have : b p ∈ ({x, y} : Finset (Fin 4)) := by rw [← h₁]; simp
      simpa using this
    have hne := hab p
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · congr 1
    · have h₂ := ε.forward_swap p.1 x y h
      have h₃ := hf p
      rw [ha, hb, h₂, hxy] at h₃
      exact absurd h₃ (by decide)
    · exact absurd (ha.trans hb.symm) hne
  refine ⟨Quot.lift (fun p => φ p.1 (a p) (b p) (hab p)) ?_, fun t x y h hxy =>
    huniq (t, ⟨{x, y}, Finset.card_pair h⟩) x y h rfl hxy⟩
  rintro p q ⟨f, hp, hfs, hq, hs'⟩
  have hmem : ∀ z ∈ p.2.1, z ≠ (H.tri.side (f, false)).2 := by
    rintro z hz rfl
    exact hfs hz
  have ha := hmem (a p) (by rw [hs p]; simp)
  have hb := hmem (b p) (by rw [hs p]; simp)
  have h₁ := hφ f (a p) (b p) (hab p) ha hb
  have h₂ := ε.forward_perm f (a p) (b p) ha hb
  have h₃ := huniq q (H.tri.perm f (a p)) (H.tri.perm f (b p)) ((H.tri.perm f).injective.ne (hab p))
    (by rw [hs', hs p, Finset.image_insert, Finset.image_singleton])
    (by rw [hq, h₂, ← hp]; exact hf p)
  simp only [← hp, ← hq] at h₁
  exact h₁.symm.trans h₃.symm

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}

/-- **The states of a colouring `Φ` are the maps `φ` that give to every oriented edge `e` an element
of the set `I^g` of representatives, `g = Φ(e)`, such that `φ(-e) = φ(e)*`**, one value for glued
edges: a state is the restriction of such a map to the chosen directions, and each state extends in
one way. -/
theorem exists_equiv_orientedStates (Φ : H.Colouring G) (ε : H.EdgeDirection)
    (A : RepresentativeSystem k 𝒞 X) :
    ∃ e : H.states Φ ε A ≃ {φ : ∀ (_ : H.tri.Tet) (a b : Fin 4), a ≠ b → Σ g, A.reps g //
        (∀ t a b h, (φ t a b h).1 = Φ.value t a b) ∧
        (∀ t a b h, φ t b a (Ne.symm h) = A.star (φ t a b h)) ∧
        ∀ f a b h, a ≠ (H.tri.side (f, false)).2 → b ≠ (H.tri.side (f, false)).2 →
          φ (H.tri.side (f, true)).1 (H.tri.perm f a) (H.tri.perm f b)
            ((H.tri.perm f).injective.ne h) = φ (H.tri.side (f, false)).1 a b h},
      ∀ c t a b h, ε.forward t a b = true → c.1 (H.edgeBetween t a b h) = ((e c).1 t a b h).2 := by
  classical
  let direct (c : H.states Φ ε A) (t : H.tri.Tet) (a b : Fin 4) (h : a ≠ b)
      (hf : ε.forward t a b = true) : Σ g, A.reps g :=
    ⟨Φ.value t a b, c.1 (H.edgeBetween t a b h), c.2 t a b h hf⟩
  have hback : ∀ {t a b}, a ≠ b → ¬ε.forward t a b = true → ε.forward t b a = true :=
    fun {t a b} h hf => by
      rw [ε.forward_swap t a b h]
      simpa using hf
  let φ (c : H.states Φ ε A) (t : H.tri.Tet) (a b : Fin 4) (h : a ≠ b) : Σ g, A.reps g :=
    if hf : ε.forward t a b = true then direct c t a b h hf
    else A.star (direct c t b a h.symm (hback h hf))
  have hpos : ∀ c t a b h (hf : ε.forward t a b = true), φ c t a b h = direct c t a b h hf :=
    fun c t a b h hf => dif_pos hf
  have hneg : ∀ c t a b h (hf : ¬ε.forward t a b = true),
      φ c t a b h = A.star (direct c t b a h.symm (hback h hf)) :=
    fun c t a b h hf => dif_neg hf
  have hφ₁ : ∀ c t a b h, (φ c t a b h).1 = Φ.value t a b := fun c t a b h => by
    by_cases hf : ε.forward t a b = true
    · rw [hpos c t a b h hf]
    · rw [hneg c t a b h hf, A.star_fst, ← Φ.value_swap t b a]
  have hφ₂ : ∀ c t a b h, φ c t b a (Ne.symm h) = A.star (φ c t a b h) :=
    fun c t a b h => by
      by_cases hf : ε.forward t a b = true
      · have hf' : ¬ε.forward t b a = true := by
          rw [ε.forward_swap t a b h, hf]
          decide
        rw [hpos c t a b h hf, hneg c t b a h.symm hf']
      · rw [hneg c t a b h hf, A.star_star, hpos c t b a h.symm (hback h hf)]
  have hdirect : ∀ c f a b h (ha : a ≠ (H.tri.side (f, false)).2)
      (hb : b ≠ (H.tri.side (f, false)).2) hf hf',
      direct c (H.tri.side (f, true)).1 (H.tri.perm f a) (H.tri.perm f b)
        ((H.tri.perm f).injective.ne h) hf = direct c (H.tri.side (f, false)).1 a b h hf' :=
    fun c f a b h ha hb _ _ => Sigma.subtype_ext (Φ.value_perm f a b ha hb)
      (congrArg c.1 (edgeBetween_perm f h ha hb))
  have hφ₃ : ∀ c f a b h, a ≠ (H.tri.side (f, false)).2 → b ≠ (H.tri.side (f, false)).2 →
      φ c (H.tri.side (f, true)).1 (H.tri.perm f a) (H.tri.perm f b)
        ((H.tri.perm f).injective.ne h) = φ c (H.tri.side (f, false)).1 a b h :=
    fun c f a b h ha hb => by
      have h₁ := ε.forward_perm f a b ha hb
      by_cases hf : ε.forward (H.tri.side (f, false)).1 a b = true
      · rw [hpos c _ a b h hf, hpos c _ _ _ _ (h₁.trans hf)]
        exact hdirect c f a b h ha hb (h₁.trans hf) hf
      · have hf' := hback h hf
        rw [hneg c _ a b h hf, hneg c _ _ _ _ (by rwa [h₁])]
        exact congrArg _ (hdirect c f b a h.symm hb ha
          ((ε.forward_perm f b a hb ha).trans hf') hf')
  refine ⟨Equiv.ofBijective (fun c => ⟨φ c, hφ₁ c, hφ₂ c, hφ₃ c⟩) ⟨fun c c' hc => ?_,
    fun ψ => ?_⟩, fun c t a b h hf => ?_⟩
  · refine Subtype.ext (funext fun e => ?_)
    obtain ⟨t, a, b, h, hf, rfl⟩ := H.exists_forward ε e
    have h₁ := congrFun (congrFun (congrFun (congrFun (congrArg Subtype.val hc) t) a) b) h
    simp only [hpos _ t a b h hf, direct] at h₁
    simpa using h₁
  · obtain ⟨ψ, h₁, h₂, h₃⟩ := ψ
    obtain ⟨c, hc⟩ := exists_apply_edgeBetween ε ψ h₃
    have hmem : (fun e => ((c e).2 : C)) ∈ H.states Φ ε A := fun t a b h hf => by
      have h₄ := (ψ t a b h).2.2
      simp only [h₁ t a b h] at h₄
      have h₅ : ((c (H.edgeBetween t a b h)).2 : C) = (ψ t a b h).2 := by rw [hc t a b h hf]
      rwa [← h₅] at h₄
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    have hdir : ∀ t a b h (hf : ε.forward t a b = true),
        direct ⟨_, hmem⟩ t a b h hf = ψ t a b h := fun t a b h hf => by
      refine Sigma.subtype_ext (h₁ t a b h).symm ?_
      simp only [direct]
      rw [hc t a b h hf]
    funext t a b h
    by_cases hf : ε.forward t a b = true
    · exact (hpos _ t a b h hf).trans (hdir t a b h hf)
    · refine (hneg _ t a b h hf).trans ?_
      rw [hdir t b a h.symm (hback h hf), h₂ t a b h, A.star_star]
  · exact congrArg (fun i : Σ g, A.reps g => (i.2 : C)) (hpos c t a b h hf).symm

end TuraevViro.HTriangulation
