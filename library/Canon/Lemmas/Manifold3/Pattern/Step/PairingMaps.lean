/-
Pairing maps on all representative edges from one map for each pair of them.
-/
import Canon.Lemmas.Manifold3.Pattern.Step.EdgeTransfer

/-!
# Pairing maps

The gluing step asks for maps of the discs of all representative edges, those of partners inverse
to each other, carrying the stabilisers along the transfer across the edge.  It is enough to give
for each edge an equivariant map of its disc onto that of its partner with an inverse, both
continuous and reversing quasiconformal: one edge of each pair gets its map and the other the
inverse, which is then equivariant for the inverse transfer.

## Main results

* `Manifold3.Pattern.TreeOfPieces.Representatives.exists_maps`: the family of maps.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open CoxeterExtension Set Hyperbolic Kleinian.Gluing

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  {𝒯 : TreeOfPieces G D σ V K N} (hD : IsInvariant G D)
  (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))

namespace Representatives

variable {I J : Type} (r : 𝒯.Representatives I J)

/-- The stabiliser of a disc keeps it. -/
theorem sphereMap_mem_discs (j : J) (h : r.edgeStab R j) {x : OnePoint ℂ}
    (hx : x ∈ r.discs R j) :
    sphereMap (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) x ∈ r.discs R j := by
  have := (RightAngledWalls.sphereMap_image_filledDomain h.2).subset (mem_image_of_mem _ hx)
  exact this

/-- **The maps of all edges.**  From an invertible equivariant map for each edge, maps of all
edges with those of partners inverse to each other. -/
theorem exists_maps
    (hpair : ∀ j, ∃ f g : OnePoint ℂ → OnePoint ℂ,
      MapsTo f (r.discs R j) (r.discs R (r.τ j)) ∧ MapsTo g (r.discs R (r.τ j)) (r.discs R j) ∧
      InvOn g f (r.discs R j) (r.discs R (r.τ j)) ∧
      (ContinuousOn f (r.discs R j) ∧ IsReversingQuasiconformalOn f (r.discs R j)) ∧
      (ContinuousOn g (r.discs R (r.τ j)) ∧ IsReversingQuasiconformalOn g (r.discs R (r.τ j))) ∧
      ∀ (h : r.edgeStab R j), ∀ x ∈ r.discs R j,
        f (sphereMap (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) =
          sphereMap (r.edgeTransfer hD R j h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (f x)) :
    ∃ f : J → OnePoint ℂ → OnePoint ℂ,
      (∀ j, MapsTo (f j) (r.discs R j) (r.discs R (r.τ j))) ∧
      (∀ j, ∀ x ∈ r.discs R j, f (r.τ j) (f j x) = x) ∧
      (∀ j, ContinuousOn (f j) (r.discs R j)) ∧
      (∀ j, IsReversingQuasiconformalOn (f j) (r.discs R j)) ∧
      ∀ j (h : r.edgeStab R j), ∀ x ∈ r.discs R j,
        f j (sphereMap (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) =
          sphereMap (r.edgeTransfer hD R j h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (f j x) := by
  classical
  choose f g hf hg hinv hfc hgc heq using hpair
  let first : J → Prop := fun j => WellOrderingRel j (r.τ j)
  have hfirst : ∀ j, ¬ first j → first (r.τ j) := fun j hj => by
    show WellOrderingRel (r.τ j) (r.τ (r.τ j))
    rw [r.τ_τ]
    rcases trichotomous_of WellOrderingRel j (r.τ j) with h | h | h
    exacts [absurd h hj, absurd h.symm (r.τ_ne j), h]
  have hnot : ∀ j, first j → ¬ first (r.τ j) := fun j hj hj' => by
    have : WellOrderingRel (r.τ j) j := by simpa only [first, r.τ_τ] using hj'
    exact asymm (r := WellOrderingRel) hj this
  refine ⟨fun j => if first j then f j else g (r.τ j), fun j => ?_, fun j x hx => ?_, fun j => ?_,
    fun j => ?_, fun j h x hx => ?_⟩
  · by_cases hj : first j <;> simp only [hj, ↓reduceIte]
    · exact hf j
    · have := hg (r.τ j)
      rwa [r.τ_τ] at this
  · by_cases hj : first j
    · simp only [hj, hnot j hj, ↓reduceIte, r.τ_τ]
      exact (hinv j).1 hx
    · simp only [hj, hfirst j hj, ↓reduceIte]
      exact (hinv (r.τ j)).2 (by rwa [r.τ_τ])
  · by_cases hj : first j <;> simp only [hj, ↓reduceIte]
    · exact (hfc j).1
    · have := (hgc (r.τ j)).1
      rwa [r.τ_τ] at this
  · by_cases hj : first j <;> simp only [hj, ↓reduceIte]
    · exact (hfc j).2
    · have := (hgc (r.τ j)).2
      rwa [r.τ_τ] at this
  · by_cases hj : first j <;> simp only [hj, ↓reduceIte]
    · exact heq j h x hx
    · set k := r.τ j with hk
      have hx' : x ∈ r.discs R (r.τ k) := by rwa [hk, r.τ_τ]
      set h' := r.edgeTransfer hD R j h
      have hy : g k x ∈ r.discs R k := hg k hx'
      have hback : (r.edgeTransfer hD R k h' : UpperHalfSpace ≃ᵢ UpperHalfSpace) = h :=
        r.edgeTransfer_edgeTransfer hD R j h
      have e := heq k h' _ hy
      rw [hback, (hinv k).2 hx'] at e
      rw [← e, (hinv k).1 (r.sphereMap_mem_discs R k h' hy)]

end Representatives

end Manifold3.Pattern.TreeOfPieces

end
