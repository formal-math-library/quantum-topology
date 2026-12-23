/-
Common labels of two triangulations on their circles and along a path.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.AgreeOnCircles

/-!
# Common labels on the circles and along a path

Two triangulated surfaces which cut the circles alike have paths of one length, which meet the
circles alike.  Then the vertices of the second have natural numbers as labels, those of the first
on the circles and along the path, and larger ones elsewhere, in the order of the vertices there.

## Main results

* `exists_common_labels`: the labels.
-/

open Set Function BordismB TuraevViro

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S₂ : BordismB (ClosedOrientedManifold.empty 1) N} {T : SurfaceTriangulation reversed S p}
  {T₂ : SurfaceTriangulation reversed S₂ p}
  {φ : Fin T.triangulation.numVertices → Fin T₂.triangulation.numVertices} {L : ℕ}

/-- **Common labels.**  The path `w` of the second surface gets the labels of the path `v` of the
first, the circles those along `φ`; other vertices get larger labels, in their order. -/
theorem exists_common_labels (hφ : SurfaceTriangulation.IsCircleMap T T₂ φ)
    {v : Fin L → Fin T.triangulation.numVertices} {w : Fin L → Fin T₂.triangulation.numVertices}
    (hv : Injective v) (hw : Injective w)
    (hmeet : ∀ a, (T.OnCircles {v a} ∨ T₂.OnCircles {w a}) →
      T.OnCircles {v a} ∧ φ (v a) = w a) :
    ∃ ρ : Fin T₂.triangulation.numVertices → ℕ, Injective ρ ∧
      (∀ i, T.OnCircles {i} → ρ (φ i) = i) ∧ (∀ a, ρ (w a) = v a) ∧
      StrictMonoOn ρ {x | T₂.OnCircles {x}} ∧
      ∀ x, ¬T₂.OnCircles {x} → x ∉ range w → T.triangulation.numVertices ≤ ρ x ∧
        (∀ a, ρ (w a) < ρ x) ∧ (∀ y, T₂.OnCircles {y} → ρ y < ρ x) ∧
        ∀ y, ¬T₂.OnCircles {y} → y ∉ range w → (y < x ↔ ρ y < ρ x) := by
  classical
  let ρ : Fin T₂.triangulation.numVertices → ℕ := fun x =>
    if hx : ∃ i, T.OnCircles {i} ∧ φ i = x then hx.choose
    else if hx' : ∃ a, w a = x then v hx'.choose else T.triangulation.numVertices + x
  have hinj : InjOn φ {i | T.OnCircles {i}} := hφ.1.injOn
  have hcirc : ∀ i, T.OnCircles {i} → ρ (φ i) = i := fun i hi => by
    have hx : ∃ j, T.OnCircles {j} ∧ φ j = φ i := ⟨i, hi, rfl⟩
    simp only [ρ, dif_pos hx]
    rw [hinj hx.choose_spec.1 hi hx.choose_spec.2]
  have hpath : ∀ a, ρ (w a) = v a := fun a => by
    by_cases hx : ∃ i, T.OnCircles {i} ∧ φ i = w a
    · obtain ⟨i, hi, e⟩ := hx
      have hTa : T₂.OnCircles {w a} := e ▸ hφ.mapsTo hi
      obtain ⟨hva, e'⟩ := hmeet a (Or.inr hTa)
      rw [← e', hcirc _ hva]
    · have hx' : ∃ b, w b = w a := ⟨a, rfl⟩
      simp only [ρ, dif_neg hx, dif_pos hx']
      rw [hw hx'.choose_spec]
  have hfresh : ∀ x, ¬T₂.OnCircles {x} → x ∉ range w →
      ρ x = T.triangulation.numVertices + x := fun x hx hx' => by
    have h₁ : ¬∃ i, T.OnCircles {i} ∧ φ i = x := fun ⟨i, hi, e⟩ => hx (e ▸ hφ.mapsTo hi)
    have h₂ : ¬∃ a, w a = x := fun ⟨a, e⟩ => hx' ⟨a, e⟩
    simp only [ρ, dif_neg h₁, dif_neg h₂]
  have hcases : ∀ x, (∃ i, T.OnCircles {i} ∧ φ i = x ∧ ρ x = i) ∨
      (∃ a, w a = x ∧ ¬T₂.OnCircles {x} ∧ ρ x = v a) ∨
      (¬T₂.OnCircles {x} ∧ x ∉ range w ∧ ρ x = T.triangulation.numVertices + x) := fun x => by
    by_cases hx : T₂.OnCircles {x}
    · obtain ⟨i, hi, rfl⟩ := hφ.surjOn hx
      exact Or.inl ⟨i, hi, rfl, hcirc i hi⟩
    by_cases hx' : x ∈ range w
    · obtain ⟨a, rfl⟩ := hx'
      exact Or.inr (Or.inl ⟨a, rfl, hx, hpath a⟩)
    · exact Or.inr (Or.inr ⟨hx, hx', hfresh x hx hx'⟩)
  refine ⟨ρ, fun x y e => ?_, hcirc, hpath, fun x hx y hy hxy => ?_, fun x hx hx' =>
    ⟨by rw [hfresh x hx hx']; omega, fun a => by
      rw [hfresh x hx hx', hpath a]
      omega, fun y hy => ?_, fun y hy hy' => by
      rw [hfresh x hx hx', hfresh y hy hy']
      omega⟩⟩
  · rcases hcases x with ⟨i, hi, rfl, ex⟩ | ⟨a, rfl, hxc, ex⟩ | ⟨-, -, ex⟩ <;>
      rcases hcases y with ⟨i', hi', rfl, ey⟩ | ⟨a', rfl, hyc, ey⟩ | ⟨-, -, ey⟩ <;>
      rw [ex, ey] at e
    · rw [Fin.ext e]
    · have e' : v a' = i := (Fin.ext e).symm
      exact absurd (((hmeet a' (Or.inl (e' ▸ hi))).2.symm.trans (congrArg φ e'))) fun h =>
        hyc (h ▸ hφ.mapsTo hi)
    · have := i.isLt; omega
    · have e' : v a = i' := Fin.ext e
      exact absurd (((hmeet a (Or.inl (e' ▸ hi'))).2.symm.trans (congrArg φ e'))) fun h =>
        hxc (h ▸ hφ.mapsTo hi')
    · rw [hv (Fin.ext e)]
    · have := (v a).isLt; omega
    · have := i'.isLt; omega
    · have := (v a').isLt; omega
    · exact Fin.ext (by omega)
  · obtain ⟨i, hi, rfl⟩ := hφ.surjOn hx
    obtain ⟨j, hj, rfl⟩ := hφ.surjOn hy
    rw [hcirc i hi, hcirc j hj]
    exact (hφ.1.lt_iff_lt hi hj).1 hxy
  · obtain ⟨i, hi, rfl⟩ := hφ.surjOn hy
    rw [hfresh x hx hx', hcirc i hi]
    omega

end ShortProofs.TuraevViroExtended
