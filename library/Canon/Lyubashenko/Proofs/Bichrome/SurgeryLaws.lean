import Canon.Bridge.Proofs.SpinModular.Pair.Cylinder
import Canon.Bridge.Proofs.SpinModular.Pair.Steps
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents

/-!
# Laws of a value of graphs with red loops

The surgery formula uses only four laws of a value of closed graphs in space with loops of one
red colour beside graphs of a given kind: it is invariant under isotopy, red loops may be run
backwards, and a red circle of framing `±1` on the horizontal unit circle is blown down for a
nonzero factor. Under these laws, loops may be split into groups and renumbered, and only the
curves and framing numbers of a red link count.

## Main definitions

* `Canon.RibbonValue.redLoops`
* `Canon.RibbonValue.RedLaws`

## Main results

* `Canon.RibbonValue.RedLaws.split`
* `Canon.RibbonValue.RedLaws.congr_framingNumber`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein.RibbonLevel
open EmbeddedRibbonGraph (IsCarriedBy)

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph with every component of a framed link added in the colour `ρ`. -/
abbrev redLoops (ρ : C) (G : ClosedGraph C) (L : SpatialFramedLink)
    (hd : Disjoint L.toFramedLink.image G.1.image) : ClosedGraph C :=
  withLoops G L.toFramedLink (fun _ => ρ) hd

/-- The sign factor of a blown down circle. -/
def signFactor {k : Type w} (dp dm : k) (ε : ℤ) : k :=
  if ε = 1 then dp else dm

/-- The laws of a value `Z` of graphs of the kind `Adm` with loops of colour `ρ` that give the
surgery formula, with the factors `dp`, `dm` of circles of framing `1`, `-1`. -/
structure RedLaws {k : Type w} [Field k] (Z : ClosedGraph C → k) (ρ : C)
    (Adm : ClosedGraph C → Prop) (dp dm : k) : Prop where
  adm_congr : ∀ {G G' : ClosedGraph C}, G.IsIsotopic G' → Adm G → Adm G'
  adm_carried : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    {f g : E3 → M} {G G' : ClosedGraph C} {X : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M},
    IsCarriedBy f G.1 X → IsCarriedBy g G'.1 X → Adm G → Adm G'
  adm_withLoops : ∀ {G : ClosedGraph C} (L : FramedLink (𝓡 3) E3)
    (hd : Disjoint L.image G.1.image), Adm G → Adm (withLoops G L (fun _ => ρ) hd)
  value_congr : ∀ {G G' : ClosedGraph C}, G.IsIsotopic G' → Adm G → Z G = Z G'
  value_reverse : ∀ (G : ClosedGraph C) (L : SpatialFramedLink) (s : Fin L.numComponents → Bool)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (L.reverseComponents s).toFramedLink.image G.1.image),
    Adm G → Z (redLoops ρ G (L.reverseComponents s) hd') = Z (redLoops ρ G L hd)
  blowDown : ∀ (R R' : ClosedGraph C) (ε : ℤ), ε = 1 ∨ ε = -1 →
    ∀ (K : SpatialFramedLink), K.numComponents = 1 →
      (∀ i, range (K.curve i) = horizontalUnitCircle) → (∀ i, K.framingNumber i = ε) →
      Disjoint R.1.image twistWall → IsCarriedBy (fullTwist (-ε)) R.1 R'.1 →
      ∀ hd, Adm R → Z (redLoops ρ R K hd) = signFactor dp dm ε * Z R'
  dp_ne_zero : dp ≠ 0
  dm_ne_zero : dm ≠ 0

namespace RedLaws

variable {k : Type w} [Field k] {Z : ClosedGraph C → k} {ρ : C} {Adm : ClosedGraph C → Prop}
  {dp dm : k} (hZ : RedLaws Z ρ Adm dp dm)
include hZ

lemma signFactor_ne_zero (ε : ℤ) : signFactor dp dm ε ≠ 0 := by
  rw [signFactor]
  split_ifs
  exacts [hZ.dp_ne_zero, hZ.dm_ne_zero]

/-- Red loops may be added in two groups. -/
theorem split {G : ClosedGraph C} (hG : Adm G) (L L₁ L₂ : FramedLink (𝓡 3) E3)
    (e : Fin L.numComponents ≃ Fin L₁.numComponents ⊕ Fin L₂.numComponents)
    (hb : ∀ i, L.band i = Sum.elim L₁.band L₂.band (e i)) (hd : Disjoint L.image G.1.image) :
    ∃ (h₁ : Disjoint L₁.image G.1.image)
      (h₂ : Disjoint L₂.image (withLoops G L₁ (fun _ => ρ) h₁).1.image),
      Disjoint L₂.image G.1.image ∧
      Z (withLoops G L (fun _ => ρ) hd) =
        Z (withLoops (withLoops G L₁ (fun _ => ρ) h₁) L₂ (fun _ => ρ) h₂) := by
  have hsplit := hd
  rw [FramedLink.image_eq_union e hb, disjoint_union_left] at hsplit
  refine ⟨hsplit.1, ?_, hsplit.2, hZ.value_congr ?_ (hZ.adm_withLoops L hd hG)⟩
  · rw [image_withLoops, disjoint_union_right]
    exact ⟨FramedLink.disjoint_image_parts e hb, hsplit.2⟩
  · have h := withLoops_withLoops_isIsotopic e hb (fun _ => ρ) (fun _ => ρ) hd hsplit.1 ?_
    rwa [show (fun i => Sum.elim (fun _ : Fin L₁.numComponents => ρ)
      (fun _ : Fin L₂.numComponents => ρ) (e i)) = fun _ => ρ from
        funext fun i => by rcases e i <;> rfl] at h

/-- Two red links in one numbering have one value beside a graph. -/
theorem congr_band {G : ClosedGraph C} (hG : Adm G) (A B : FramedLink (𝓡 3) E3)
    (e : Fin A.numComponents ≃ Fin B.numComponents) (hb : ∀ i, B.band (e i) = A.band i)
    (hd : Disjoint A.image G.1.image) (hd' : Disjoint B.image G.1.image) :
    Z (withLoops G A (fun _ => ρ) hd) = Z (withLoops G B (fun _ => ρ) hd') :=
  hZ.value_congr (withLoops_isIsotopic_reindex e hb (fun _ => ρ) hd hd')
    (hZ.adm_withLoops A hd hG)

/-- The value with a red link depends on its curves and framing numbers alone. -/
theorem congr_framingNumber {G : ClosedGraph C} (hG : Adm G) (A B : SpatialFramedLink)
    (e : Fin A.numComponents ≃ Fin B.numComponents) (hc : ∀ i t, B.curve (e i) t = A.curve i t)
    (hn : ∀ i, B.framingNumber (e i) = A.framingNumber i)
    (hd : Disjoint A.toFramedLink.image G.1.image)
    (hd' : Disjoint B.toFramedLink.image G.1.image) :
    Z (redLoops ρ G A hd) = Z (redLoops ρ G B hd') := by
  have hw : ∀ i, IsFraming (A.curve i) (B.framing (e i)) := fun i =>
    funext (hc i) ▸ B.isFraming (e i)
  let A' : SpatialFramedLink := ⟨A.toLink, fun i => B.framing (e i), hw⟩
  have hd₁ : Disjoint A'.toFramedLink.image G.1.image := by
    rw [A'.toFramedLink_image_eq]
    exact A.toFramedLink_image_eq ▸ hd
  have hn' : ∀ i, A'.framingNumber i = A.framingNumber i := fun i => by
    rw [← hn i]
    have hp : ∀ ε, A'.pushOff i ε = B.pushOff (e i) ε := fun ε => funext fun t => by
      show A.curve i t + ε • B.framing (e i) t = B.curve (e i) t + ε • B.framing (e i) t
      rw [hc]
    simp only [SpatialFramedLink.framingNumber, hp,
      show A'.curve i = B.curve (e i) from (funext (hc i)).symm]
  refine (hZ.value_congr (withLoops_isIsotopic_of_framings G A _ hw (fun i =>
    SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq (L := A.toLink) A.isFraming hw i
      (hn' i).symm) (fun _ => ρ) hd hd₁) (hZ.adm_withLoops _ hd hG)).trans
    (hZ.congr_band hG A'.toFramedLink B.toFramedLink e (fun i => funext fun t => ?_) hd₁ hd')
  exact congrArg (fun a => (⟨a, B.framing (e i) t⟩ : TangentBundle (𝓡 3) E3)) (hc i t)

end RedLaws

end Canon.RibbonValue

end
