import Canon.Other.Proofs.HigherCategory.Bordism.Framed

/-!
# Framed families of manifolds in the ambient space

A framed member over the `a`-simplex is a family of `n`-dimensional submanifolds of `ℝ^∞ × ℝ^n`
over the simplex with a framing of its vertical tangent spaces: what a part of a framed bordism
cut by a box is, with no condition of properness.
-/

open CategoryTheory Set

namespace Canon

/-- A framed family over a simplex of `n`-dimensional submanifolds of some `ℝ^N × ℝ^n`. -/
structure FramedMember (n : ℕ) (a : SimplexCategory) where
  /-- The points of the family, with their parameters. -/
  carrier : Set (Bordism.Point n a.len)
  exists_chart : ∃ N : ℕ, (∀ p ∈ carrier, ∀ j, N ≤ j → p.1.1 j = 0) ∧
    Bordism.IsFibrewiseSubmanifold n (Bordism.inclPoint N ⁻¹' carrier)
  /-- The framing of the vertical tangent spaces. -/
  framing : Bordism.Framing carrier

namespace FramedMember

variable {n : ℕ} {a b c : SimplexCategory}

/-- The member `T` is an open part of the pullback of `T'` along a map of simplices, with the
restricted framing. -/
def IsOpenPart (f : a ⟶ b) (T : FramedMember n a) (T' : FramedMember n b) : Prop :=
  ∃ h : Bordism.IsOpenPullback f T.carrier T'.carrier, T.framing = T'.framing.pull h

theorem IsOpenPart.refl (T : FramedMember n a) : T.IsOpenPart (𝟙 a) T :=
  ⟨Bordism.IsOpenPullback.refl _, Bordism.Framing.ext (funext fun p ↦
    (congrArg T.framing.vec (Bordism.IsOpenPullback.toBase_refl _ p)).symm)⟩

theorem IsOpenPart.comp {f : a ⟶ b} {g : b ⟶ c} {T : FramedMember n a} {T' : FramedMember n b}
    {T'' : FramedMember n c} (h : T.IsOpenPart f T') (h' : T'.IsOpenPart g T'') :
    T.IsOpenPart (f ≫ g) T'' := by
  obtain ⟨hT, hf⟩ := h
  obtain ⟨hT', hf'⟩ := h'
  refine ⟨hT'.comp hT, hf.trans (Bordism.Framing.ext (funext fun p ↦ ?_))⟩
  simp only [hf', Bordism.Framing.pull]
  exact congrArg T''.framing.vec (Bordism.IsOpenPullback.toBase_comp hT' hT p)

theorem IsOpenPart.mem {f : a ⟶ b} {T : FramedMember n a} {T' : FramedMember n b}
    (h : T.IsOpenPart f T') {p : Bordism.Point n a.len} (hp : p ∈ T.carrier) :
    (p.1, TopologicalSimplex.map f p.2) ∈ T'.carrier :=
  (h.1 p hp).1

theorem IsOpenPart.vec_eq {f : a ⟶ b} {T : FramedMember n a} {T' : FramedMember n b}
    (h : T.IsOpenPart f T') {p : Bordism.Point n a.len} (hp : p ∈ T.carrier) :
    T.framing.vec ⟨p, hp⟩ = T'.framing.vec ⟨(p.1, TopologicalSimplex.map f p.2), h.mem hp⟩ := by
  exact congrFun (congrArg Bordism.Framing.vec h.2) ⟨p, hp⟩

end FramedMember

end Canon
