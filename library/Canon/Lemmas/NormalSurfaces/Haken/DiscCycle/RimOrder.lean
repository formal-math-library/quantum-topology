/-
The places of the crossings on the rim of their face.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.FaceArcs
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Order on a rim

The crossings of a face lie at different places on its rim, each between the numbers of its two
points.  So two pairs of crossings do not separate each other as soon as equally many ends of the
first pair, counted modulo two, come before the two ends of the second.

## Main definitions

* `NormalSurfaces.State.Crossing.rimPlace`: the place of a crossing.

## Main results

* `NormalSurfaces.State.Crossing.rimPlace_eq`: the place, on a given side.
* `NormalSurfaces.State.Crossing.sameSide_keys`: places to numbers.
* `NormalSurfaces.Haken.sameSide_of_parity`: parities to places.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}

namespace State.Crossing

/-- The place of a crossing on the rim of its face, between the numbers of its two points. -/
noncomputable def rimPlace (φ : Q.Crossing) : ℕ :=
  (N + 1) * (φ.exists_side.choose : ℕ) +
    φ.position (φ.face.succAbove (φ.exists_side.choose + 1))

/-- The place can be read on any side that holds the crossing. -/
theorem rimPlace_eq {φ : Q.Crossing} {s : Fin 3}
    (h : φ.OnEdge (φ.face.succAbove s) (φ.face.succAbove (s + 1))) :
    φ.rimPlace = (N + 1) * (s : ℕ) + φ.position (φ.face.succAbove (s + 1)) := by
  have key : ∀ (a : Fin 4) (s u : Fin 3), a.succAbove u = a.succAbove s ∧
      a.succAbove (u + 1) = a.succAbove (s + 1) ∨ a.succAbove u = a.succAbove (s + 1) ∧
      a.succAbove (u + 1) = a.succAbove s → u = s := by decide
  rw [rimPlace, key φ.face s φ.exists_side.choose (h.edge_eq φ.exists_side.choose_spec)]

/-- The place is on the rim, and the points have its number or the next. -/
theorem rimPlace_spec (φ : Q.Crossing) :
    φ.rimPlace < 3 * (N + 1) ∧
      (φ.near.key φ.face = φ.rimPlace ∨
        φ.near.key φ.face = φ.rimPlace + 1 ∧ φ.near.key φ.face < 3 * (N + 1) ∨
        φ.near.key φ.face = 0 ∧ φ.rimPlace + 1 = 3 * (N + 1)) ∧
      (φ.far.key φ.face = φ.rimPlace ∨
        φ.far.key φ.face = φ.rimPlace + 1 ∧ φ.far.key φ.face < 3 * (N + 1) ∨
        φ.far.key φ.face = 0 ∧ φ.rimPlace + 1 = 3 * (N + 1)) :=
  φ.exists_side.choose_spec.key_side φ.exists_side.choose

/-- Different crossings of a face have different places. -/
theorem rimPlace_ne {φ ψ : Q.Crossing} (ht : ψ.tetrahedron = φ.tetrahedron)
    (ha : ψ.face = φ.face) (hne : ψ ≠ φ) : ψ.rimPlace ≠ φ.rimPlace := fun e => by
  obtain ⟨i, hi⟩ := φ.exists_side
  obtain ⟨j, hj⟩ := ψ.exists_side
  rw [rimPlace_eq hi, rimPlace_eq hj, ha] at e
  rw [ha] at hj
  have hi₁ := hi.step
  have hj₁ := hj.step
  have hi₂ := φ.near.le_succ (φ.face.succAbove (i + 1))
  have hi₃ := φ.far.le_succ (φ.face.succAbove (i + 1))
  have hj₂ := ψ.near.le_succ (φ.face.succAbove (j + 1))
  have hj₃ := ψ.far.le_succ (φ.face.succAbove (j + 1))
  have hlt : φ.position (φ.face.succAbove (i + 1)) < N + 1 ∧
      ψ.position (φ.face.succAbove (j + 1)) < N + 1 := by
    unfold position
    omega
  obtain rfl : j = i := Fin.ext (by
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · nlinarith [Nat.mul_le_mul_left (N + 1) h, hlt.1, hlt.2]
    · exact h.symm
    · nlinarith [Nat.mul_le_mul_left (N + 1) h, hlt.1, hlt.2])
  refine hne (hj.eq_of_switchIndex hi ht ha ?_)
  rw [switchIndex, switchIndex, ht,
    show ψ.position (φ.face.succAbove (j + 1)) = φ.position (φ.face.succAbove (j + 1)) by omega]

/-- Pairs that do not separate each other by their places do not by their points. -/
theorem sameSide_keys {φ φ' ψ ψ' : Q.Crossing} {t : τ} {a : Fin 4}
    (hφ : (φ.tetrahedron, φ.face) = (t, a)) (hφ' : (φ'.tetrahedron, φ'.face) = (t, a))
    (hψ : (ψ.tetrahedron, ψ.face) = (t, a)) (hψ' : (ψ'.tetrahedron, ψ'.face) = (t, a))
    (h₁ : ψ ≠ φ) (h₂ : ψ ≠ φ') (h₃ : ψ' ≠ φ) (h₄ : ψ' ≠ φ')
    (h : SameSide φ.rimPlace φ'.rimPlace ψ.rimPlace ψ'.rimPlace) :
    SameSide (φ.far.key a) (φ'.far.key a) (ψ.near.key a) (ψ'.near.key a) := by
  simp only [Prod.mk.injEq] at hφ hφ' hψ hψ'
  obtain ⟨rfl, rfl⟩ := hφ
  have hfar : ∀ {χ : Q.Crossing}, χ.tetrahedron = φ.tetrahedron → χ.face = φ.face →
      χ.far.OnFace φ.face ∧ χ.far ∉ Q.pts φ.tetrahedron := fun ht ha =>
    ⟨ha ▸ Crossing.onFace_far _, ht ▸ Crossing.far_notMem _⟩
  have hnear : ∀ {χ : Q.Crossing}, χ.tetrahedron = φ.tetrahedron → χ.face = φ.face →
      χ.near.OnFace φ.face ∧ χ.near ∈ Q.pts φ.tetrahedron := fun ht ha =>
    ⟨ha ▸ Crossing.onFace_near _, ht ▸ Crossing.near_mem _⟩
  have hk : ∀ {χ ω : Q.Crossing}, χ.tetrahedron = φ.tetrahedron → χ.face = φ.face →
      ω.tetrahedron = φ.tetrahedron → ω.face = φ.face → χ.near.key φ.face ≠ ω.far.key φ.face :=
    fun t₁ a₁ t₂ a₂ =>
      Q.key_ne (f := (φ.tetrahedron, φ.face)) (hnear t₁ a₁).1 (hfar t₂ a₂).1
        (hnear t₁ a₁).2 (hfar t₂ a₂).2
  have := hk hψ.1 hψ.2 rfl rfl
  have := hk hψ.1 hψ.2 hφ'.1 hφ'.2
  have := hk hψ'.1 hψ'.2 rfl rfl
  have := hk hψ'.1 hψ'.2 hφ'.1 hφ'.2
  have := rimPlace_ne hψ.1 hψ.2 h₁
  have := rimPlace_ne (hψ.1.trans hφ'.1.symm) (hψ.2.trans hφ'.2.symm) h₂
  have := rimPlace_ne hψ'.1 hψ'.2 h₃
  have := rimPlace_ne (hψ'.1.trans hφ'.1.symm) (hψ'.2.trans hφ'.2.symm) h₄
  obtain ⟨hP, -, hPf⟩ := φ.rimPlace_spec
  obtain ⟨hP', -, hPf'⟩ := φ'.rimPlace_spec
  obtain ⟨hR, hRn, -⟩ := ψ.rimPlace_spec
  obtain ⟨hR', hRn', -⟩ := ψ'.rimPlace_spec
  rw [hφ'.2] at hPf'
  rw [hψ.2] at hRn
  rw [hψ'.2] at hRn'
  unfold SameSide at h ⊢
  omega

end State.Crossing

namespace Haken

/-- Two places are on one side of a chord when the ends before them have one parity. -/
theorem sameSide_of_parity {p q r s : ℕ}
    (h : ((if p < r then 1 else 0) + if q < r then 1 else 0 : ZMod 2) =
      (if p < s then 1 else 0) + if q < s then 1 else 0) : SameSide p q r s := by
  unfold SameSide
  revert h
  by_cases h₁ : p < r <;> by_cases h₂ : q < r <;> by_cases h₃ : p < s <;> by_cases h₄ : q < s <;>
    simp [h₁, h₂, h₃, h₄, CharTwo.add_self_eq_zero]

end Haken

end NormalSurfaces
