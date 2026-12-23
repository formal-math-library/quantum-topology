/-
The arcs of the free model as loops at the base point.
-/
import Canon.Lemmas.GroupTheory.JohnsonTrilinear
import Canon.Lemmas.StableMappingClass.Chord.ArcModel
import Canon.Lemmas.StableMappingClass.FreeModel.RoseSurface
import Canon.Lemmas.StableMappingClass.Johnson.RelatorExponent

/-!
# Arcs of the free model

In the free model there is one orbit of marked points, so an end of an arc is an element `x` of
the free group, the chord from `1` to `x`; the other end of the arc is `x⁻¹`, and ends are ordered
by the ribbon keys.

## Main definitions

* `StableMappingClass.FreeModel.loopOf`: the element of an end.
-/

namespace StableMappingClass.FreeModel

open Chord Surface Surface.Johnson

attribute [local instance] ribbonLinearOrder

variable {g : ℕ}

/-- The chord data of the free model. -/
noncomputable abbrev loopData (hg : 0 < g) : Connectivity.ArcData :=
  arcData (isSurface_freeGroup hg)

/-- The element carrying the chosen point along the chord of an end. -/
noncomputable def loopOf {hg : 0 < g} (d : (loopData hg).Dart) : FreeGroup (Fin g ⊕ Fin g) :=
  (base (d : Chord.Dart (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ).1.1)⁻¹ *
    (d : Chord.Dart (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ).1.2

/-- There is one orbit of marked points. -/
theorem pt_eq (o o' : Pt (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g)))
    (Set.univ : Set (FreeGroup (Fin g ⊕ Fin g)))) : o = o' :=
  eq_of_smul_base (g := base o' * (base o)⁻¹) trivial (by simp)

variable {hg : 0 < g} {d e : (loopData hg).Dart}

/-- All ends are at the one point. -/
theorem origin_eq (d e : (loopData hg).Dart) : (loopData hg).origin d = (loopData hg).origin e :=
  pt_eq _ _

/-- An end is determined by its element. -/
theorem loopOf_injective : Function.Injective (loopOf (g := g) (hg := hg)) := by
  intro d e h
  have ho : d.1.1 = e.1.1 := pt_eq _ _
  simp only [loopOf, ho, mul_right_inj] at h
  exact Subtype.ext (Prod.ext ho h)

/-- The other end of an arc has the inverse element. -/
theorem loopOf_rev (d : (loopData hg).Dart) : loopOf ((loopData hg).rev d) = (loopOf d)⁻¹ := by
  obtain ⟨k, -, hx, hy⟩ := revDart_spec (isSurface_freeGroup hg).toIsActing d
  have ho : base ((loopData hg).rev d).1.1 = base d.1.1 := congrArg base (pt_eq _ _)
  simp only [smul_eq_mul] at hx hy
  simp only [loopOf, mul_inv_rev, inv_inv]
  change (base ((loopData hg).rev d).1.1)⁻¹ * ((loopData hg).rev d).1.2 = _
  rw [← hx, ← hy]
  change (base ((loopData hg).rev d).1.1)⁻¹ * ((loopData hg).rev d).1.2 =
    (k * base ((loopData hg).rev d).1.1)⁻¹ * (k * ((loopData hg).rev d).1.2)
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Ends are ordered by the keys of their elements. -/
theorem loopOf_lt_iff : d < e ↔ ribbonKey (loopOf d) < ribbonKey (loopOf e) := by
  have ho : d.1.1 = e.1.1 := pt_eq _ _
  have hd : loopOf d ≠ 1 := fun h => d.ne (inv_mul_eq_one.1 h)
  have he : loopOf e ≠ 1 := fun h => e.ne (inv_mul_eq_one.1 h)
  rw [dart_lt_iff _ (origin_eq d e), ← between_mul_left (base d.1.1)⁻¹, inv_mul_cancel]
  conv_lhs => rw [show (base d.1.1)⁻¹ * e.1.2 = loopOf e by rw [ho]; rfl]
  exact ⟨fun h => (ribbonBtw_one_left.1 h).2.2, fun h => ribbonBtw_one_left.2 ⟨hd, he, h⟩⟩

/-- The chord at `1` of an element of the free group is an arc chord exactly when it is that of
an end. -/
theorem isArcChord_loopOf (d : (loopData hg).Dart) :
    IsArcChord (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ s(1, loopOf d) := by
  have h := d.2.translate (isSurface_freeGroup hg).toIsActing (g := (base d.1.1)⁻¹) trivial
  simpa [loopOf] using h

/-- Every arc chord at `1` is that of an end. -/
theorem exists_loopOf_eq {x : FreeGroup (Fin g ⊕ Fin g)}
    (h : IsArcChord (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ s(1, x)) :
    ∃ d : (loopData hg).Dart, loopOf d = x := by
  obtain ⟨d, k, -, hx, hy⟩ := exists_dart (isSurface_freeGroup hg).toIsActing h
  refine ⟨d, ?_⟩
  simp only [smul_eq_mul] at hx hy
  rw [← hy, eq_inv_of_mul_eq_one_left hx]
  rfl

/-- Two arcs are disjoint exactly when no translate of one chord links the other. -/
theorem compat_iff : (loopData hg).Compat ((loopData hg).arc d) ((loopData hg).arc e) ↔
    ∀ u, ¬Linked u (u * loopOf d) 1 (loopOf e) := by
  have hA := (isSurface_freeGroup hg).toIsActing
  have key : ∀ k l : FreeGroup (Fin g ⊕ Fin g),
      Crosses (translate k (dartChord d)) (translate l (dartChord e)) ↔
        Linked ((l * base e.1.1)⁻¹ * (k * base d.1.1))
          ((l * base e.1.1)⁻¹ * (k * base d.1.1) * loopOf d) 1 (loopOf e) := by
    intro k l
    simp only [dartChord, translate_mk, crosses_mk, smul_eq_mul]
    rw [← hA.linked_smul_iff (g := (l * base e.1.1)⁻¹) trivial (Set.mem_univ (k * base d.1.1))
      (Set.mem_univ (k * d.1.2)) (Set.mem_univ (l * base e.1.1)) (Set.mem_univ (l * e.1.2))]
    simp [loopOf, mul_assoc]
  constructor
  · intro h u hl
    refine h _ ⟨base e.1.1 * u * (base d.1.1)⁻¹, trivial, rfl⟩ _ ⟨1, trivial, rfl⟩ ((key _ _).2 ?_)
    simpa [mul_assoc] using hl
  · rintro h c ⟨k, -, rfl⟩ f ⟨l, -, rfl⟩ hcr
    exact h _ ((key k l).1 hcr)

/-- A simple loop with nonzero exponent vector gives an arc chord. -/
theorem isArcChord_of_expo_ne_zero (hg : 0 < g) {x : FreeGroup (Fin g ⊕ Fin g)}
    (hx : expo x ≠ 0) (hsimple : ∀ u, ¬Linked u (u * x) 1 x) :
    IsArcChord (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ s(1, x) := by
  have hne : (1 : FreeGroup (Fin g ⊕ Fin g)) ≠ x := fun e => hx (e ▸ expo_one)
  refine ⟨fun a b hab => ?_, fun _ _ => trivial, by simpa using hne, fun u _ => ?_⟩
  · by_contra hno
    push Not at hno
    have hnext : IsNext Set.univ a b := by
      refine ⟨trivial, trivial, fun e => ?_, fun z hz => hno z hz⟩
      rcases Sym2.eq_iff.1 hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [hne (h₁.trans (e.trans h₂.symm)), hne ((h₁.trans e.symm).trans h₂.symm)]
    have hb := congrArg expo ((isNext_iff hg).1 hnext)
    rw [expo_mul, expo_surfaceRelator, add_zero] at hb
    rcases Sym2.eq_iff.1 hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [← h₁, ← h₂, expo_one] at hb
      exact hx hb
    · rw [← h₁, ← h₂, expo_one] at hb
      exact hx hb.symm
  · rw [translate_mk, crosses_mk]
    simpa using hsimple u

end StableMappingClass.FreeModel
