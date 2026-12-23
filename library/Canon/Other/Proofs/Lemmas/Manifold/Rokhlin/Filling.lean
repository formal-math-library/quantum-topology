import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FillingComponents
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LowHighLevels
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleExtension
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Rearrange
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ResidueInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ResidueValue

/-!
# The signature of a spin filling modulo sixteen

An ordered Morse function on a connected spin filling has a lower level presented by a spin
sublink of residue zero and an upper level presented by one of the residue of the boundary. The
handles between extend the first presentation by a link whose signature grows by that of the
filling, so this is congruent to the residue modulo sixteen. The empty boundary gives Rokhlin's
congruence for closed spin four-manifolds.

## Main results

* `Canon.Bordism.exists_hasSignature_residue`: a spin filling of a presented spin manifold has the
  residue as signature modulo sixteen.
* `Canon.Bordism.exists_hasSignature_closed`: a closed spin four-manifold has signature divisible by
  sixteen.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

open SpatialFramedLink

variable {M : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {τ : ManifoldSpinStructure W.orientation 4} {m : ZMod 16}

/-- The signature of a connected spin filling is congruent to the residue at the upper level of an
ordered Morse function. -/
theorem exists_hasSignature_of_residue_top [ConnectedSpace W.carrier] {f : W.carrier → ℝ}
    {a b : ℝ} (hf : W.IsOrderedMorse f a b)
    (htop : ∀ (N : ClosedOrientedManifold 3) (ι : N.carrier → W.carrier)
      (t : ManifoldSpinStructure N.orientation 3), W.IsRegularLevel f b ι → W.RestrictsTo τ f ι t →
      ∃ (G : SpatialFramedLink) (C : Finset (Fin G.numComponents)),
        G.PresentsSpin C t ∧ G.HasRokhlinResidue C m) :
    ∃ k : ℤ, HasSignature W.orientation k ∧ (k : ZMod 16) = m := by
  have hd := hf.isAdapted.isMorse.1
  obtain ⟨N, ι, hι⟩ := W.exists_isRegularLevel hd
    (fun x (hx : f x = a) => Bordism.isInteriorPoint_of_lt_one hf.isAdapted
      (hx.trans_lt (hf.lt.trans hf.lt_one)))
    fun x hx hc => (hf.ne_value x hc).1 hx
  obtain ⟨N', ι', hι'⟩ := W.exists_isRegularLevel hd
    (fun x (hx : f x = b) => Bordism.isInteriorPoint_of_lt_one hf.isAdapted
      (hx.trans_lt hf.lt_one))
    fun x hx hc => (hf.ne_value x hc).2 hx
  obtain ⟨s, hs, -⟩ := hι.existsUnique_restrictsTo hd τ
  obtain ⟨s', hs', -⟩ := hι'.existsUnique_restrictsTo hd τ
  obtain ⟨F, C, hF, hF0⟩ := exists_presentsSpin_low hf hι hs
  obtain ⟨G, e, he, hG, hchar, hW⟩ := exists_extension_middle hf hι hs hι' hs' hF
  obtain ⟨G', C', hG', hm⟩ := htop N' ι' s' hι' hs'
  refine ⟨_, hW, ?_⟩
  rw [← (hF0.extension he hchar).unique (hG'.hasRokhlinResidue hG hm), zero_add]

/-- **Rokhlin's theorem**: the signature of a closed spin four-manifold is divisible by sixteen. -/
theorem exists_hasSignature_closed
    (W : Bordism (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
    (τ : ManifoldSpinStructure W.orientation 4) :
    ∃ k : ℤ, HasSignature W.orientation k ∧ (k : ZMod 16) = 0 := by
  refine exists_hasSignature_closed_of_components (fun W' hW' τ' => ?_) W τ
  obtain ⟨f, a, b, hf⟩ := W'.exists_isOrderedMorse
  exact exists_hasSignature_of_residue_top (τ := τ') hf fun N ι t hι ht =>
    exists_presentsSpin_high_closed hf hι ht

/-- The signature of a spin filling of a connected manifold presented by a link is congruent
modulo sixteen to the residue of the sublink of its spin structure. -/
theorem exists_hasSignature_residue [ConnectedSpace M.carrier]
    {s : ManifoldSpinStructure M.orientation 3} {F : SpatialFramedLink}
    {C : Finset (Fin F.numComponents)} (hτ : W.IsSpinExtension τ s) (hF : F.PresentsSpin C s)
    (hm : F.HasRokhlinResidue C m) :
    ∃ k : ℤ, HasSignature W.orientation k ∧ (k : ZMod 16) = m := by
  refine W.exists_hasSignature_of_components (fun W₀ τ₀ hW₀ hτ₀ => ?_) (fun W' _ τ' => ?_) hτ
  · obtain ⟨f, a, b, hf⟩ := W₀.exists_isOrderedMorse
    exact exists_hasSignature_of_residue_top (τ := τ₀) hf fun N ι t hι ht =>
      exists_presentsSpin_high hf hτ₀ hF hm hι ht
  · exact exists_hasSignature_closed W' τ'

end Bordism

end Canon

end
