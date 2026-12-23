/-
Lemmas only: the least generator of a frame of a book is a cycle over the integers.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.LeastDisc
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.CountedSurface
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.ExactClass

/-!
# The least generator is a cycle

A disc that counts over the integers has a positive domain and two different ends.  On the lower
circles and the cores of a frame of a book, with the basepoint above the meridian, such a disc does
not leave the least generator.  So the least generator is a cycle at each vertex on these circles.

## Main results

* `RefinedNotions.OpenBookClass.orientedCount_least_eq_zero`: no disc counts.
* `RefinedNotions.OpenBookClass.levelDifferential_least_eq_zero`: the generator is a cycle.
-/

open Set Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame FurtherProofs.ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {i₀ : Fin (B.number + 1)} {A : C(B.Surface, Circle)} {c : Fin (B.number + 1) → Circle} {k : ℕ}
  {G : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} {s : X.SpinClass}
  {n : FloerVertex (reversedBased X.orientation X.basepoint) Flavour.hat s}

/-- **No disc from the least generator counts**, at a vertex on the lower circles and the cores,
carried by an isotopy. -/
theorem orientedCount_least_eq_zero (hF : B.IsFrame F) (hA : IsFrameAngle F i₀ A)
    (hc : IsLeastTuple F A c) (hk : 2 ≤ k) (hG : Manifold.IsCompactlySupportedIsotopy (𝓡 3) G)
    (hw : G 1 (B.inclusion (F.bumpPoint k 1)) = X.basepoint)
    (hl : n.diagram.lowerBody = G 1 '' tunnelExterior (backTube B.tube) B.tunnel)
    (ha : (range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i)) =
      range fun i => range (G 1 ∘ B.inclusion ∘ F.lower i))
    (hb : (range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) =
      range fun i => range (G 1 ∘ B.inclusion ∘ F.core i)) {T : Set n.diagram.Generator} {x y : T}
    (hx : ∀ j, ∃ p ∈ SymmetricProductSpace.points x.1.1,
      n.diagram.inclusion p = G 1 (B.inclusion (F.core j (c j)))) (o : n.diagram.Orientations) :
    orientedCount o n.path x y 0 = 0 := by
  by_contra hne
  have hD := (hF.isComplexHeegaardDiagram_core (w := F.bumpPoint k 1) fun h =>
      F.bumpPoint_notMem hk (h.imp_left .inl)).map_diffeomorph (G 1)
    ((-X.orientation).preserves_of_diffeomorph_family G hG.1 hG.2.1 1)
  have hι : Injective (G 1 ∘ B.inclusion) := hD.complexStructure.isEmbedding.injective
  obtain ⟨x', hx', y', hy', hxp, -, hxy, φ, f, hf, hpos, hw0⟩ :=
    exists_isDomain_of_surface (D := n.diagram) (g := B.number + 1) B.number.succ_pos
      (ι := G 1 ∘ B.inclusion) (α := F.lower) (β := F.core) (w := F.bumpPoint k 1) (hl ▸ hD) ha hb
      (n.inclusion_basepoint.trans hw.symm) n.mem_generic.1 hne
  obtain rfl : x' = _ := eq_mk_of_forall_mem_points F.isCurveFamily_core.disjoint hx'.2 (c := c)
    fun j => by
      obtain ⟨p, hp, hpj⟩ := hx j
      have h1 := Multiset.mem_map_of_mem n.diagram.inclusion hp
      rw [← hxp, hpj] at h1
      obtain ⟨q, hq, hqj⟩ := Multiset.mem_map.1 h1
      exact hι hqj ▸ hq
  obtain ⟨ht, -⟩ := bumpPoint_height hk
  exact hxy (eq_of_core_disc hA hc hy' hf hpos ⟨by linarith [ht.1], by linarith [ht.2]⟩ hw0).symm

/-- **The least generator is a cycle** over the integers. -/
theorem levelDifferential_least_eq_zero (hF : B.IsFrame F) (hA : IsFrameAngle F i₀ A)
    (hc : IsLeastTuple F A c) (hk : 2 ≤ k) (hG : Manifold.IsCompactlySupportedIsotopy (𝓡 3) G)
    (hw : G 1 (B.inclusion (F.bumpPoint k 1)) = X.basepoint)
    (hl : n.diagram.lowerBody = G 1 '' tunnelExterior (backTube B.tube) B.tunnel)
    (ha : (range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i)) =
      range fun i => range (G 1 ∘ B.inclusion ∘ F.lower i))
    (hb : (range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) =
      range fun i => range (G 1 ∘ B.inclusion ∘ F.core i)) {v : n.diagram.Generator}
    (hv : ∀ j, ∃ p ∈ SymmetricProductSpace.points v.1,
      n.diagram.inclusion p = G 1 (B.inclusion (F.core j (c j))))
    (hs : v ∈ n.diagram.spinGenerators s) (o : n.diagram.Orientations) :
    levelDifferential (orientedCount o n.path) Flavour.hat.levels (hatChain ⟨v, hs⟩) = 0 := by
  ext ⟨y, i, hi⟩
  refine levelDifferential_single_apply_eq_zero _ _ _ _ _ _ ?_
  rw [show ((⟨0, rfl⟩ : Flavour.hat.levels) : ℤ) - (⟨i, hi⟩ : Flavour.hat.levels) = 0 from
    sub_eq_zero.2 hi.symm]
  exact orientedCount_least_eq_zero hF hA hc hk hG hw hl ha hb hv o

end RefinedNotions.OpenBookClass

end
