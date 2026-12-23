/-
Extensions of an end of a rectangle of a relative framed link, and the replacement of the end.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.Update

/-!
# Extensions of the end of a rectangle

Near one of its ends a rectangle of a relative framed link can be made narrower (a shoulder is
cut off, and the framed point becomes a sub-arc) or, when the surface of the band is continued
beyond its edge, wider (a wing is added, and the framed point becomes longer).  Both operations
replace the end of the rectangle by a band inside one embedded surface, the *extension* of the
end, bounded by a new edge.

## Main definitions

* `Skein.replaceEnd a e ε g`: the rectangle `a` with its end `e` replaced, to the depth `ε`, by
  the map `g` given in the coordinates of that end.
* `Skein.edgeMap h`: the increasing affine map of `[-1, 1]` onto `[-1, h]`.
* `Skein.IsEndExtension I b a j e ε α h₀`: the map `α` on `[0, ε] × [-1, 1]` is an embedded
  surface which contains the end `e` of the rectangle `a j` as the part below the edge `h₀` and
  meets the link nowhere else.
* `Skein.wingEnd a e κ t₃ c`: the end of a rectangle on a sub-arc of a framed point, continued
  beyond its edge by a collar of the framed point.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The rectangle `a` with its end `e` replaced, to the depth `ε`, by the map `g` given in the
coordinates of that end (`Skein.endFlip`): the points of depth at most `ε` are those of `g`, the
others those of `a`. -/
def replaceEnd (a : ℝ × ℝ → W) (e : Bool) (ε : ℝ) (g : ℝ × ℝ → W) (p : ℝ × ℝ) : W :=
  if (endFlip e p).1 ≤ ε then g (endFlip e p) else a p

/-- The increasing affine map of `[-1, 1]` onto `[-1, h]`, for `-1 < h`. -/
def edgeMap (h t : ℝ) : ℝ :=
  ((h + 1) * t + (h - 1)) / 2

/-- The edge map with edge `1` is the identity. -/
@[simp]
theorem edgeMap_one (t : ℝ) : edgeMap 1 t = t := by
  simp only [edgeMap]
  ring

/-- The edge map sends `1` to the edge. -/
@[simp]
theorem edgeMap_apply_one (h : ℝ) : edgeMap h 1 = h := by
  simp only [edgeMap]
  ring

/-- The map `α`, on the rectangle `[0, ε] × [-1, 1]`, is an *extension of the end* `e` of the
rectangle `a j` of the parametrised relative framed link `(b, a)`, with the edge `h₀`: it is a
smooth injective immersion which meets the boundary of the manifold exactly in the side of
depth `0`; the end of the rectangle `a j`, read from the end `e`, is the part of `α` below the
edge, `α (s, edgeMap (h₀ s) t)` being the point of depth `s` and parameter `t` of the rectangle;
and the part of `α` above the edge misses the link. -/
structure IsEndExtension [T2Space W] [IsManifold I ∞ W] {n m : ℕ} (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool) (ε : ℝ) (α : ℝ × ℝ → W) (h₀ : ℝ → ℝ) :
    Prop where
  /-- The depth is positive. -/
  pos : 0 < ε
  /-- The depth is less than the length of the rectangle. -/
  lt_one : ε < 1
  /-- The extension is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ α (Icc 0 ε ×ˢ Icc (-1) 1)
  /-- The extension is immersed. -/
  immersion : ∀ q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1,
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I α (Icc 0 ε ×ˢ Icc (-1) 1) q)
  /-- The extension is injective. -/
  injOn : InjOn α (Icc 0 ε ×ˢ Icc (-1) 1)
  /-- The extension meets the boundary of the manifold exactly in its side of depth `0`. -/
  boundary : ∀ q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1, α q ∈ I.boundary W ↔ q.1 = 0
  /-- The edge is smooth. -/
  edge_contDiff : ContDiff ℝ ∞ h₀
  /-- The edge lies in `(-1, 1]`. -/
  edge_mem : ∀ s ∈ Icc (0 : ℝ) ε, h₀ s ∈ Ioc (-1 : ℝ) 1
  /-- The end of the rectangle is the part of the extension below the edge. -/
  germ : ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
    α (s, edgeMap (h₀ s) t) = endGerm (a j) e (s, t)
  /-- The part of the extension above the edge misses the link. -/
  free : ∀ s ∈ Icc (0 : ℝ) ε, ∀ τ ∈ Ioc (h₀ s) 1, α (s, τ) ∉ bandSet b ∪ arcSet a

/-- The end `e` of a rectangle `a` whose framed point is the sub-arc `t ↦ ζ (edgeMap t₃ t)` of an
arc `ζ`, continued beyond its edge by a collar `κ` of `ζ`: in the parameter of `ζ`, the end of
the rectangle below the parameter `c` and the collar from there on.  It is used when the end
of the rectangle is the collar where the two overlap. -/
def wingEnd (a : ℝ × ℝ → W) (e : Bool) (κ : ℝ × ℝ → W) (t₃ c : ℝ) (q : ℝ × ℝ) : W :=
  if q.2 < c then endGerm a e (q.1, (2 * q.2 - (t₃ - 1)) / (t₃ + 1)) else κ q

end Skein
