/-
The absolute signs of discs whose boundary is that of another disc with one point added.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.JoinedPairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.LastSigns
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.CarriedFrames

/-!
# Absolute signs and one more point

Two families of circles are joined to families with one more circle each, and a crossing of the new
circles is added to the points of the symmetric product.  A disc whose boundary is that of a first
disc with the crossing added has the absolute sign of the first disc, up to the signs of the last
angles at its ends.

## Main results

* `RefinedNotions.SignedNecks.AreJoined.orientsImages`: the signs.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open RefinedNotions.SignedNaturality
open FarFloer.ContactIndependence (extendBorder)
open Supplements.ContactIndependence (OrientsImages isSignSystem_angleSigns)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNecks

variable {S E S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace E] [ChartedSpace ℂ E] [RiemannSurface E] [Nonempty E]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d n : ℕ}
  {Φ : SymmetricProductSpace S d × SymmetricProductSpace E 1 → SymmetricProductSpace S' (d + 1)}
  {e : S → S'} {e₂ : E → S'} {C : Fin n → Fin d → Circle → S} {δ : Fin n → Fin 1 → Circle → E}
  {C' : Fin n → Fin (d + 1) → Circle → S'}

/-- **Images with one more point**: where the new circles cross in `q`, the absolute orientations of
the new families orient images under `x ↦ Φ (x, q)` as those of the old ones, up to the signs of the
last angles. -/
theorem AreJoined.orientsImages [NeZero d] (h : AreJoined e e₂ Φ C δ C') {i j : Fin n} (hij : i < j)
    {q : SymmetricProductSpace E 1} (hq : q ∈ torus (range ∘ δ i) ∩ torus (range ∘ δ j))
    (hΦ : ∀ x ∈ torus (range ∘ C i) ∩ torus (range ∘ C j),
      ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (fun x => Φ (x, q)) x)
    (hI : IsTamedPath (torus (range ∘ C i)) (torus (range ∘ C j))
      (complexStructurePath (d := d) (SymmetricProductSpace S d)))
    (hI' : IsTamedPath (torus (range ∘ C' i)) (torus (range ∘ C' j))
      (complexStructurePath (d := d + 1) (SymmetricProductSpace S' (d + 1)))) :
    OrientsImages (fun x => Φ (x, q)) (complexStructurePath _) (complexStructurePath _)
      (changeAtGenerators (discOrientation (h.old.isSmoothFamily i) (h.old.isSmoothFamily j)
        (h.old.crosses i j hij)) fun x => lastSign (crossingFrame (C' i) (C' j) (Φ (x, q))).1)
      (discOrientation (h.joined.isSmoothFamily i) (h.joined.isSmoothFamily j)
        (h.joined.crosses i j hij)) := by
  set ϑ := (crossingFrame (δ i) (δ j) q).1 0
  have hϑ : IsGeneric fun _ : Fin 1 => ϑ := by
    have h1 := (isCrossingFrame (h.new.isSmoothFamily i).1 (h.new.isSmoothFamily j).1
      (h.new.crosses i j hij) hq).isGeneric
    exact fun _ => h1 0
  have hder : ∀ k, q ∈ torus (range ∘ δ k) → ∀ x ∈ torus (range ∘ C k), ∀ v : Fin d → ℂ,
      (show Fin (d + 1) → ℂ from
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun x => Φ (x, q)) x v) =
          pairDeriv (n := 1) Φ (x, q) (v, 0) := fun k hqk x hx v =>
    DFunLike.congr_fun (HasMFDerivAt.comp x (h.mdifferentiableAt k x hx q hqk).hasMFDerivAt
      ((hasMFDerivAt_id x).prodMk (hasMFDerivAt_const q x))).mfderiv v
  have hframe : ∀ k, q ∈ torus (range ∘ δ k) → ∀ x ∈ torus (range ∘ C k), ∀ v : Fin d → ℂ,
      (h.frame k).field.frame (Φ (x, q)) ((lastSplitting d).inl v) = (show Fin (d + 1) → ℂ from
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun x => Φ (x, q)) x
          ((h.old.frame k).field.frame x v)) := fun k hqk x hx v => by
    rw [hder k hqk x hx]
    refine (DFunLike.congr_fun (h.frame_apply hx hqk) ((lastSplitting d).inl v)).trans ?_
    rw [splitMap_apply, FibreSplitting.fst_inl, FibreSplitting.snd_inl, map_zero]
    rfl
  rintro x y ⟨_, hx'⟩ ⟨_, hy'⟩ rfl rfl φ φ' κ r r' b hr hr' him hsplit hb hb'
  have hF := h.old.extendsLocally_tori hij
  have h1 := FurtherProofs.ContactClass.orientationSign_extendBorder (F := h.old.tori hij)
    (F' := h.tori hij) (NeZero.pos d) hϑ (isSignSystem_stripSigns (d + 1)).isModelSign hI hI' hF
    (h.extendsLocally_tori hij) hr hr' hΦ (fun x hx => (h.crossingFrame_apply hx hq).1)
    (fun x hx v => hframe i hq.1 x hx v) (fun x hx v => hframe j hq.2 x hx v) him hsplit hb hb'
  have h2 := sign_discOrientation (h.joined.isSmoothFamily i) (h.joined.isSmoothFamily j)
    (h.joined.crosses i j hij) (h.frame i) (h.frame j) ⟨j, hij, rfl⟩ ⟨i, hij, rfl⟩
    (x := ⟨_, hx'⟩) (y := ⟨_, hy'⟩) hr' hI' (extendBorder κ b)
  have h3 := sign_discOrientation (h.old.isSmoothFamily i) (h.old.isSmoothFamily j)
    (h.old.crosses i j hij) (h.old.frame i) (h.old.frame j) ⟨j, hij, rfl⟩ ⟨i, hij, rfl⟩ hr hI b
  have h4 := (isSystemSign_cornerSign d hϑ).orientationSign_eq
    (isSignSystem_stripSigns d).isModelSign
    (isSignSystem_angleSigns hϑ (NeZero.pos d) (isSignSystem_stripSigns _)).isModelSign hI hF hr b
  have hs : ∀ x ∈ torus (range ∘ C i) ∩ torus (range ∘ C j),
      lastSign (crossingFrame (C' i) (C' j) (Φ (x, q))).1 =
        cornerSign d ϑ (crossingFrame (C i) (C j) x).1 := fun x hx =>
    (congrArg lastSign (h.crossingFrame_apply hx hq).1).trans (lastSign_withAngle _ _)
  refine h2.trans (h1.trans (h4.trans ?_))
  show _ = ((lastSign _ * lastSign _ : ℤˣ) : ℤ) * _
  rw [h3, hs _ x.2, hs _ y.2, Units.val_mul]
  rfl

end RefinedNotions.SignedNecks

end
