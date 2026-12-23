/-
Where the shadow of a finite side ends.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.InnerSides
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SameSides

/-!
# The ends of a shadow

Let any two translates of a finite side be equal or disjoint.  Then their shadow below ends at the
translates of the boundary and at no other trace, on the side of the translate, and two ends that
are joined outside all boundaries belong to one translate.

## Main results

* `NormalSurfaces.Haken.Naming.shadow_traceSide`: the shadow beside a translate of the boundary.
* `NormalSurfaces.Haken.Naming.jumpsIn_shadow_iff`: where it ends.
* `NormalSurfaces.Haken.Naming.presentSide_shadow`: on which side it is there.
* `NormalSurfaces.Haken.Naming.traceSetoid_of_sides`: two ends beside one translate.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {hκ : ∀ f, κ f * κ (g.partner f) = 1} {x : τ × Fin 10 → ℕ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {p q q' : CellFlag (liftCoordinates G x) × ℕ}
  {f : CellFlag (liftCoordinates G x) × ℕ → Bool}

variable (hp : (N.lift hκ).IsTrace p.1 p.2)
  (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f)
  (hdis : ∀ a b r, f (translateRegion a r) = true → f (translateRegion b r) = true →
    ∀ r', f (translateRegion a r') = f (translateRegion b r'))
include hp hf hdis

/-- **Beside a translate of the boundary the shadow is the translate.** -/
theorem shadow_traceSide (hq : (N.lift hκ).IsTrace q.1 q.2) {k : G}
    (hk : (N.lift hκ).traceSetoid p (translateRegion k q)) (j : Bool) :
    shadow f (traceSide (flagBelow q.1, q.2) j) = f (traceSide p j) := by
  have hside : ∀ i, f (translateRegion k (traceSide q i)) = f (traceSide p i) := fun i =>
    (hf.patch _ _ ((N.lift hκ).patchSetoid_traceSide hk i)).symm
  refine Bool.eq_iff_iff.2 ((shadow_below f (traceSide q j)).trans
    ⟨fun ⟨k', hk'⟩ => ?_, fun h => ⟨k, (hside j).trans h⟩⟩)
  by_contra hj
  rw [Bool.not_eq_true] at hj
  by_cases hm : (N.lift hκ).traceSetoid p (translateRegion k' q)
  · exact Bool.noConfusion (hk'.symm.trans
      ((hf.patch _ _ ((N.lift hκ).patchSetoid_traceSide hm j)).symm.trans hj))
  · obtain ⟨i, hi, hi'⟩ := hf.exists_traceSide hp
    obtain rfl : i = !j := (Bool.eq_or_eq_not i j).resolve_left fun e =>
      Bool.noConfusion ((e ▸ hj).symm.trans hi)
    have h' := (hf.eq_traceSide ((N.isTrace_translate hκ k' q).2 hq) hm (!j) j).trans hk'
    have e := hdis k k' (traceSide q (!j)) ((hside (!j)).trans hi) h' (traceSide q j)
    exact Bool.noConfusion (((hside j).trans hj).symm.trans (e.trans hk'))

/-- **The shadow ends at the translates of the boundary alone.** -/
theorem jumpsIn_shadow_iff (hq : (N.lift hκ).IsTrace q.1 q.2) :
    jumpsIn (shadow f) (flagBelow q.1, q.2) ↔
      ∃ k, (N.lift hκ).traceSetoid p (translateRegion k q) := by
  rw [jumpsIn_iff _ _ true]
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
  · by_contra hno
    simp only [not_exists] at hno
    refine h (Bool.eq_iff_iff.2 ((shadow_below f (traceSide q true)).trans
      ((exists_congr fun k => ?_).trans (shadow_below f (traceSide q (!true))).symm)))
    exact Bool.eq_iff_iff.1
      (hf.eq_traceSide ((N.isTrace_translate hκ k q).2 hq) (hno k) true (!true))
  · rw [shadow_traceSide hp hf hdis hq hk, shadow_traceSide hp hf hdis hq hk]
    exact (jumpsIn_iff f p true).1 ((hf.jump p.1 p.2 hp).2 (Setoid.refl' (N.lift hκ).traceSetoid p))

/-- **At an end the shadow is on the side of the translate.** -/
theorem presentSide_shadow (hq : (N.lift hκ).IsTrace q.1 q.2) {k : G}
    (hk : (N.lift hκ).traceSetoid p (translateRegion k q)) :
    presentSide (shadow f) (flagBelow q.1, q.2) = f (traceSide p true) :=
  shadow_traceSide hp hf hdis hq hk true

omit hp in
/-- **Ends beside one translate are on one translated curve.** -/
theorem traceSetoid_of_sides {k a : G} {i j : Bool} (hq' : (N.lift hκ).IsTrace q'.1 q'.2)
    (hk : (N.lift hκ).traceSetoid p (translateRegion k q))
    (ha : (N.lift hκ).traceSetoid p (translateRegion a q'))
    (hi : f (traceSide p i) = true) (hj : f (traceSide p j) = true)
    (hjoin : f (translateRegion k (traceSide q i)) = f (translateRegion k (traceSide q' j))) :
    (N.lift hκ).traceSetoid q q' := by
  have hside : ∀ {b : G} {r : CellFlag (liftCoordinates G x) × ℕ},
      (N.lift hκ).traceSetoid p (translateRegion b r) →
      ∀ i, f (translateRegion b (traceSide r i)) = f (traceSide p i) := fun h i =>
    (hf.patch _ _ ((N.lift hκ).patchSetoid_traceSide h i)).symm
  have e := hdis k a (traceSide q' j) (hjoin.symm.trans ((hside hk i).trans hi))
    ((hside ha j).trans hj)
  have hjump := (hf.jump _ _ ((N.isTrace_translate hκ a q').2 hq')).2 ha
  have hk' : (N.lift hκ).traceSetoid p (translateRegion k q') :=
    (hf.jump _ _ ((N.isTrace_translate hκ k q').2 hq')).1 fun h => hjump <| by
      have e₀ := e q'
      have e₁ := e (q'.1, q'.2 + 1)
      exact e₀.symm.trans (h.trans e₁)
  have h := N.traceSetoid_translate hκ k⁻¹ (Setoid.trans' _ (Setoid.symm' _ hk) hk')
  rwa [translateRegion_inv_translateRegion, translateRegion_inv_translateRegion] at h

end NormalSurfaces.Haken.Naming
