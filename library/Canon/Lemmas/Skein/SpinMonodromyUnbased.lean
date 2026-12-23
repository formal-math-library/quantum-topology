/-
The spin monodromy of a framed knot with respect to a spin structure given at all base frames.
-/
import Canon.Skein.SpinMonodromy
import Canon.Lemmas.Skein.SpinMonodromyMoves
import Canon.Lemmas.Manifold.SpinClassFamily

/-!
# The spin monodromy of a framed knot

The relation `Skein.IsSpinMonodromy σ b s` reads the monodromy of the band `b` on the
homomorphism of the spin structure `σ` at a frame of the knot.  The homomorphisms of `σ` at the
different base frames correspond under the changes of base point, so the monodromy can be read
at any base frame joined to the knot, on any element representing a frame loop of the band, and
the statements on the monodromy at one base frame (`Skein.IsBasedSpinMonodromy`) carry over.

## Main results

* `Skein.IsSpinMonodromy.SpinStructure.apply_eq_of_representsLoop`: a spin structure takes the same
  value on two elements, at any two base frames, that represent the same free loop.
* `Skein.IsSpinMonodromy.SpinStructure.bijective_restrict`: on a connected manifold, the
  homomorphism at a base frame is a bijection onto the spin structures
  `Manifold.SpinStructureB` at that frame.
* `Skein.isSpinMonodromy_iff_of_representsLoop`: the monodromy is read on any frame loop and on
  any element, at any base frame, representing it.
* `Skein.IsSpinMonodromy.unique`, `Skein.existsUnique_isSpinMonodromy`: a band with a frame loop
  has exactly one monodromy.
* `Skein.IsSpinMonodromy.shift`, `Skein.IsSpinMonodromy.reverse`,
  `Skein.IsSpinMonodromy.twistFraming`, `Skein.isSpinMonodromy_iff_of_rescaled`,
  `Skein.IsSpinMonodromy.twist`: changes of the band and of the spin structure.
* `Skein.ThickenedPlane.isSpinMonodromy_circle`, `Skein.ThickenedPlane.isSpinMonodromy_eight`:
  the round circle with its vertical framing has monodromy `1`, the lifted figure-eight curve
  has monodromy `0`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Skein

namespace IsSpinMonodromy

namespace SpinStructure

open Manifold FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- A spin structure takes the same value on two elements of the fundamental groups of the frame
bundle, at any two base frames, that represent the same free loop. -/
theorem apply_eq_of_representsLoop (σ : SpinStructure o) {p q : OrientedFrameBundle o}
    {g : FundamentalGroup (OrientedFrameBundle o) p}
    {g' : FundamentalGroup (OrientedFrameBundle o) q} {ℓ : C(Circle, OrientedFrameBundle o)}
    (hg : RepresentsLoop g ℓ) (hg' : RepresentsLoop g' ℓ) : σ.1 p g = σ.1 q g' := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨c', hc'⟩ := hg'
  rw [← σ.2.1 _ _ c g, ← σ.2.1 _ _ c' g', hc, hc']

/-- On a connected manifold, a spin structure is determined by its homomorphism at one base
frame, and every spin structure `Manifold.SpinStructureB` at that frame arises: the map
`σ ↦ σ.1 p₀` is a bijection. -/
theorem bijective_restrict [ConnectedSpace M] (p₀ : OrientedFrameBundle o) :
    Function.Bijective (fun σ : SpinStructure o =>
      (⟨σ.1 p₀, σ.2.2 p₀⟩ : SpinStructureB o p₀)) := by
  have : PathConnectedSpace (OrientedFrameBundle o) :=
    ⟨⟨p₀⟩, fun p q => OrientedFrameBundle.joined p q⟩
  constructor
  · rintro ⟨f, hf, hs⟩ ⟨f', hf', hs'⟩ h
    have h1 : f p₀ = f' p₀ := congrArg Subtype.val h
    exact Subtype.ext (family_eq_of_apply_eq hf hf' h1)
  · rintro ⟨ξ, hξ⟩
    obtain ⟨f, hf, hs, rfl⟩ := exists_spinClass_family hξ
    exact ⟨⟨f, hf, hs⟩, rfl⟩

end SpinStructure

end IsSpinMonodromy

open Manifold FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {σ : IsSpinMonodromy.SpinStructure (thickenedOrientation o)}
  {h : 3 = finrank ℝ (E × ℝ)} {b : ℝ × ℝ → F × ℝ}
  {φ : C(Circle, OrientedFrameBundle (thickenedOrientation o))} {s s' : ZMod 2}

/-- The spin monodromy of a band can be read on any of its frame loops and on any element of
the fundamental group of the frame bundle, at any base frame, that represents it: `s` is the
monodromy exactly when the spin structure takes the value `(-1) ^ s` on this element. -/
theorem isSpinMonodromy_iff_of_representsLoop
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b)) (hφ : IsBandFrameLoop o h b φ)
    {p₀ : OrientedFrameBundle (thickenedOrientation o)}
    {g : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀}
    (hg : RepresentsLoop g φ) : IsSpinMonodromy σ b s ↔ σ.1 p₀ g = (-1) ^ s.val := by
  constructor
  · rintro ⟨-, h', φ', hφ', hval⟩
    rw [← hval]
    exact σ.apply_eq_of_representsLoop hg
      ((representsLoop_circleClass φ').of_homotopic (IsBandFrameLoop.homotopic hφ' hφ))
  · intro hval
    exact ⟨hb, h, φ, hφ,
      (σ.apply_eq_of_representsLoop (representsLoop_circleClass φ) hg).trans hval⟩

/-- A framed knot has at most one monodromy with respect to a spin structure. -/
theorem IsSpinMonodromy.unique (hs : IsSpinMonodromy σ b s) (hs' : IsSpinMonodromy σ b s') :
    s = s' := by
  obtain ⟨hb, h, φ, hφ, hval⟩ := hs
  have hval' :=
    (isSpinMonodromy_iff_of_representsLoop hb hφ (representsLoop_circleClass φ)).1 hs'
  exact eq_of_neg_one_pow_val_eq (hval.symm.trans hval')

/-- A band with a frame loop has exactly one monodromy with respect to a spin structure. -/
theorem existsUnique_isSpinMonodromy
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b)) (hφ : IsBandFrameLoop o h b φ) :
    ∃! s : ZMod 2, IsSpinMonodromy σ b s := by
  have hex : ∃ s : ZMod 2, IsSpinMonodromy σ b s := by
    rcases Int.units_eq_one_or (σ.1 (φ 1) (circleClass φ)) with h1 | h1
    · exact ⟨0, hb, h, φ, hφ, h1⟩
    · exact ⟨1, hb, h, φ, hφ, h1⟩
  obtain ⟨s, hs⟩ := hex
  exact ⟨s, hs, fun s' hs' => hs'.unique hs⟩

/-- A monodromy with respect to a spin structure is a monodromy with respect to its homomorphism
at a frame of the knot. -/
theorem IsSpinMonodromy.exists_isBased (hs : IsSpinMonodromy σ b s) :
    ∃ p₀ : OrientedFrameBundle (thickenedOrientation o),
      IsBasedSpinMonodromy ⟨σ.1 p₀, σ.2.2 p₀⟩ b s := by
  obtain ⟨hb, h, φ, hφ, hval⟩ := hs
  exact ⟨φ 1, hb, h, φ, circleClass φ, hφ, representsLoop_circleClass φ, hval⟩

/-- A monodromy with respect to the homomorphism of a spin structure at a base frame is a
monodromy with respect to the spin structure. -/
theorem IsBasedSpinMonodromy.isSpinMonodromy
    {p₀ : OrientedFrameBundle (thickenedOrientation o)}
    (hs : IsBasedSpinMonodromy ⟨σ.1 p₀, σ.2.2 p₀⟩ b s) : IsSpinMonodromy σ b s := by
  obtain ⟨hb, h, φ, g, hφ, hg, hval⟩ := hs
  exact (isSpinMonodromy_iff_of_representsLoop hb hφ hg).2 hval

/-- **The monodromy does not depend on the starting point of the parametrisation.**  If `s` is
the monodromy of the band `b`, it is the monodromy of the band `(t, u) ↦ b (t + c, u)`. -/
theorem IsSpinMonodromy.shift (c : ℝ) (hs : IsSpinMonodromy σ b s) :
    IsSpinMonodromy σ (fun p : ℝ × ℝ => b (p.1 + c, p.2)) s := by
  obtain ⟨p₀, hs₀⟩ := hs.exists_isBased
  exact (hs₀.shift c).isSpinMonodromy

/-- **The monodromy does not depend on the direction of the parametrisation.**  If `s` is the
monodromy of the band `b`, it is the monodromy of the band `(t, u) ↦ b (-t, u)`. -/
theorem IsSpinMonodromy.reverse (hs : IsSpinMonodromy σ b s) :
    IsSpinMonodromy σ (fun p : ℝ × ℝ => b (-p.1, p.2)) s := by
  obtain ⟨p₀, hs₀⟩ := hs.exists_isBased
  exact hs₀.reverse.isSpinMonodromy

/-- **The monodromy depends on the framing.**  Let `φ` be a frame loop of the band `b`, with
frames `(e₁, e₂, e₃)`, and let `b'` be a band with the core and the velocity of `b` whose framing
vector at the parameter `t` is `cos (2πt) e₂ + sin (2πt) e₃`: the framing of `b` turned once
around the knot.  If `s` is the monodromy of `b`, then `s + 1` is the monodromy of `b'`. -/
theorem IsSpinMonodromy.twistFraming (hs : IsSpinMonodromy σ b s) {b' : ℝ × ℝ → F × ℝ}
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b'))
    (hφ : IsBandFrameLoop o h b φ)
    (h0 : ∀ t : ℝ, (⟨b' (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b' (t, 0) (1, 0)⟩ :
      TangentBundle (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) =
        ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (t, 0) (1, 0)⟩)
    (h1 : ∀ t : ℝ, (⟨b' (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b' (t, 0) (0, 1)⟩ :
      TangentBundle (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) =
        ⟨(φ (Circle.exp (2 * Real.pi * t))).1.1,
          Real.cos (2 * Real.pi * t) •
              OrientedFrameBundle.vec (φ (Circle.exp (2 * Real.pi * t))) (Fin.cast h 1) +
            Real.sin (2 * Real.pi * t) •
              OrientedFrameBundle.vec (φ (Circle.exp (2 * Real.pi * t))) (Fin.cast h 2)⟩) :
    IsSpinMonodromy σ b' (s + 1) := by
  obtain ⟨p₀, hs₀⟩ := hs.exists_isBased
  exact (hs₀.twistFraming hb' hφ h0 h1).isSpinMonodromy

/-- **The monodromy is read on rescaled frames.**  Let `φ` be a frame loop of the band `b`, with
frames `(e₁, e₂, e₃)`, and let `φ'` be a closed curve of positively oriented frames whose first
vector is a positive multiple of `e₁` and whose second vector is a positive multiple of `e₂`
plus a multiple of `e₁`, at every point of the circle; the third vectors are arbitrary.  If `g`
represents `φ'`, at any base frame, then `s` is the monodromy of `b` exactly when the spin
structure is `(-1) ^ s` on `g`. -/
theorem isSpinMonodromy_iff_of_rescaled
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b))
    {φ' : C(Circle, OrientedFrameBundle (thickenedOrientation o))}
    (hφ : IsBandFrameLoop o h b φ)
    (h0 : ∀ z : Circle, ∃ α : ℝ, 0 < α ∧ (φ' z).1.2 (Fin.cast h 0) =
      ⟨(φ z).1.1, α • OrientedFrameBundle.vec (φ z) (Fin.cast h 0)⟩)
    (h1 : ∀ z : Circle, ∃ γ δ : ℝ, 0 < γ ∧ (φ' z).1.2 (Fin.cast h 1) =
      ⟨(φ z).1.1, γ • OrientedFrameBundle.vec (φ z) (Fin.cast h 1) +
        δ • OrientedFrameBundle.vec (φ z) (Fin.cast h 0)⟩)
    {p₀ : OrientedFrameBundle (thickenedOrientation o)}
    {g : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀}
    (hg : RepresentsLoop g φ') : IsSpinMonodromy σ b s ↔ σ.1 p₀ g = (-1) ^ s.val :=
  isSpinMonodromy_iff_of_representsLoop hb hφ
    (hg.of_homotopic (homotopic_of_rescaled_frames h0 h1).symm)

/-- On a connected surface, the spin monodromy in terms of all the elements of the fundamental
group at a base frame `p₀` that represent a frame loop: `s` is the monodromy exactly when the
spin structure takes the value `(-1) ^ s` on each of them. -/
theorem isSpinMonodromy_iff_forall [ConnectedSpace F]
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b)) (hφ : IsBandFrameLoop o h b φ)
    (p₀ : OrientedFrameBundle (thickenedOrientation o)) :
    IsSpinMonodromy σ b s ↔
      ∀ g : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀,
        RepresentsLoop g φ → σ.1 p₀ g = (-1) ^ s.val := by
  have := pathConnectedSpace_orientedFrameBundle p₀
  obtain ⟨g₀, hg₀⟩ := exists_representsLoop p₀ φ
  constructor
  · intro hs g hg
    exact (isSpinMonodromy_iff_of_representsLoop hb hφ hg).1 hs
  · intro hval
    exact (isSpinMonodromy_iff_of_representsLoop hb hφ hg₀).2 (hval g₀ hg₀)

/-- The monodromy with respect to a twisted spin structure.  Let `α` be a class of
`H¹(F × ℝ; ℤ/2)`, a homomorphism from the fundamental group of the thickened surface to
`{1, -1}`, with value `(-1) ^ e` on the elements representing the core `c` of the band `b`, and
let `σ'` be a spin structure whose homomorphism at the base frame `p₀` is that of `σ` twisted
by `α` (`Manifold.SpinStructureB.twist`).  If `s` is the monodromy of `b` with respect to `σ`,
then `s + e` is its monodromy with respect to `σ'`. -/
theorem IsSpinMonodromy.twist [ConnectedSpace F]
    {σ' : IsSpinMonodromy.SpinStructure (thickenedOrientation o)}
    {p₀ : OrientedFrameBundle (thickenedOrientation o)}
    (α : FundamentalGroup (F × ℝ) (OrientedFrameBundle.proj p₀) →* ℤˣ)
    (hσ' : ∀ g : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀,
      σ'.1 p₀ g = σ.1 p₀ g * α (FundamentalGroup.map OrientedFrameBundle.proj p₀ g))
    {c : C(Circle, F × ℝ)}
    (hc : ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = b (t, 0)) {e : ZMod 2}
    (hα : ∀ k : FundamentalGroup (F × ℝ) (OrientedFrameBundle.proj p₀),
      RepresentsLoop k c → α k = (-1) ^ e.val)
    (hs : IsSpinMonodromy σ b s) : IsSpinMonodromy σ' b (s + e) := by
  obtain ⟨hb, h, φ, hφ, -⟩ := id hs
  have := pathConnectedSpace_orientedFrameBundle p₀
  obtain ⟨g, hg⟩ := exists_representsLoop p₀ φ
  have h0 : IsBasedSpinMonodromy
      (⟨σ.1 p₀, σ.2.2 p₀⟩ : SpinStructureB (thickenedOrientation o) p₀) b s :=
    ⟨hb, h, φ, g, hφ, hg, (isSpinMonodromy_iff_of_representsLoop hb hφ hg).1 hs⟩
  have h1 := h0.twist α hc hα
  have e1 : (⟨σ'.1 p₀, σ'.2.2 p₀⟩ : SpinStructureB (thickenedOrientation o) p₀) =
      SpinStructureB.twist α ⟨σ.1 p₀, σ.2.2 p₀⟩ := Subtype.ext (MonoidHom.ext hσ')
  rw [← e1] at h1
  exact h1.isSpinMonodromy

/-! ### The thickened Euclidean plane -/

namespace ThickenedPlane

/-- The thickened Euclidean plane has a spin structure. -/
theorem nonempty_isSpinMonodromy_spinStructure :
    Nonempty (IsSpinMonodromy.SpinStructure orientation) := by
  obtain ⟨ξ⟩ := nonempty_spinStructure (circleFrameLoop 1)
  obtain ⟨f, hf, hs, -⟩ := exists_spinClass_family ξ.2
  exact ⟨⟨f, hf, hs⟩⟩

/-- The round circle of the plane with its vertical framing has monodromy `1` with respect to
every spin structure of the thickened plane. -/
theorem isSpinMonodromy_circle (σ : IsSpinMonodromy.SpinStructure orientation) :
    IsSpinMonodromy σ (verticalBand planeCircleTurn (fun _ => 0) 1) 1 :=
  (isBasedSpinMonodromy_circle (p₀ := circleFrameLoop 1)
    ⟨σ.1 _, σ.2.2 _⟩).isSpinMonodromy

/-- The lifted figure-eight curve with its vertical framing, a knot whose projection to the plane
has one double point, has monodromy `0` with respect to every spin structure of the thickened
plane. -/
theorem isSpinMonodromy_eight (σ : IsSpinMonodromy.SpinStructure orientation) :
    IsSpinMonodromy σ (verticalBand eightCurve FigureEight.height (1 / 2)) 0 :=
  (isBasedSpinMonodromy_eight (p₀ := circleFrameLoop 1)
    ⟨σ.1 _, σ.2.2 _⟩).isSpinMonodromy

end ThickenedPlane

end Skein
