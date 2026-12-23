/-
The twist along the push-off of a curve of a pants pattern and the classes of the subsets in
normal position.
-/
import Canon.Lemmas.QuantumTrace.Reindex.SkeinTrivial
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass
import Canon.Lemmas.Surface.DehnTwist.Top
import Canon.Lemmas.Surface.PantsPattern.TwistTrack

/-!
# The twist along a push-off and the normal curves

Let a closed oriented surface `S` be triangulated along a pants pattern `Q`, with the vertices
removed to give the punctured surface `U`, and let `p` be a pair of pants and `j` one of its
three curves.  The twist `Ψ` of a collar of the push-off of that curve into `p`
(`Surface.PantsPattern.exists_twist_loopHomotopic`) acts on the subsets of `U` in normal
position, seen in `S`, as follows.  Let `x` be the corner numbers of such a subset `C`, with no
arc around the corner of the hole triangle `(p, inr j)` at the start of the loop edge, and let
`n = x (p, inr j) 2` be the number of its arcs across the loop edge.  Then `Ψ '' C` has the
class, in the skein algebra of `S` at every parameter, of every subset in normal position whose
edge numbers are those of `C` plus `n` times those of the push-off.

## Main statements

* `Surface.PantsPattern.exists_twist_equiv_loopHomotopic`: the curves of two normal curve
  systems whose numbers differ in this way correspond one to one, and `Ψ` carries each curve of
  the first to a curve freely homotopic to its partner, run forwards or backwards.
* `Skein.exists_curveClass_image_eq_of_twist`: the classes in the skein algebra agree.
-/

open scoped Manifold ContDiff
open Set Sum TopologicalSpace

namespace Surface

namespace PantsPattern

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {P Γ : Type*} {Q : PantsPattern P Γ}

/-- **The twist along a push-off on normal curve systems.**  For a pair of pants `p` of a pants
pattern `Q` along which a closed surface is triangulated and one of its curves `j` there is a
diffeomorphism `Ψ` of the surface, fixing the vertices and preserving the orientation, with the
following property.  Let `γ` be a normal curve system with the corner numbers `x`, none around
the corner `1` of the hole triangle `(p, inr j)`, and let `γ'` be a normal curve system whose
numbers of points on the edges are those of `γ` plus `x (p, inr j) 2` times those of the push-off
of the curve into `p`.  Then the curves of the two systems correspond one to one, and `Ψ`
carries every curve of `γ` to a closed curve which is freely homotopic, in the closed surface,
to its partner run forwards or backwards. -/
theorem exists_twist_equiv_loopHomotopic [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side) (p : P) (j : Fin 3) :
    ∃ Ψ : diffeoGroup o V, ∀ {n n' : ℕ} {γ : Fin n → ℝ → U} {γ' : Fin n' → ℝ → U}
      {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}, lam.IsNormalSystem γ → lam.IsNormalSystem γ' →
      (∀ g k, ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side g k)).ncard = x g k + x g (k + 1)) →
      x (p, inr j) 1 = 0 →
      (∀ e, (((⋃ i, range (γ' i)) ∩ lam.edgeSet e).ncard : ℤ) =
        ((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard + x (p, inr j) 2 * pushOffNumbers p j e) →
      ∃ (τ : Fin n ≃ Fin n') (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ i, LoopHomotopic (fun s => (Ψ : S ≃ₜ S) (γ i s)) fun s => (γ' (τ i) (ε i * s) : S) := by
  obtain ⟨Ψ, hΨ⟩ := exists_twist_loopHomotopic hST hQ p j
  refine ⟨Ψ, ?_⟩
  intro n n' γ γ' x hn hn' hx h0 hx'
  choose K Tc G A B Y hcs using fun i =>
    (hn.isEdgeTransverse i).exists_isCutStructure hST.isSmooth (hn.contMDiff i) (hn.periodic i)
      (hn.exists_mem_edgeSet i)
  choose K' Tc' G' A' B' Y' hcs' using fun i =>
    (hn'.isEdgeTransverse i).exists_isCutStructure hST.isSmooth (hn'.contMDiff i)
      (hn'.periodic i) (hn'.exists_mem_edgeSet i)
  have hxs : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1) :=
    fun g k => (IdealTriangulation.ncard_sideParams lam _ g k).trans (hx g k)
  obtain ⟨τ, hτ⟩ := hn.exists_equiv_isCutStructure_of_pushOffNumbers (hST.side_eq.trans hQ) hn'
    hcs hcs' hxs p j h0 hx'
  choose ε t' f' a' b' y' J hε hab hC0 hcs'' hJ hJadd hJf hJ0 hJfwd hJbwd using hτ
  refine ⟨τ, ε, hε, fun i => ?_⟩
  refine hΨ (hcs i) (hab i) (hC0 i) (hcs'' i) (hJ i) (hJadd i) (hJf i) (hJ0 i) (fun κ hκ ha => ?_)
    fun κ hκ hb => ?_
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hJfwd i κ hκ ha
    exact ⟨h1, ⟨h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9, h10⟩, h11, h12, h13⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hJbwd i κ hκ hb
    exact ⟨h1, ⟨h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9, h10⟩, h11, h12, h13⟩

end PantsPattern

end Surface

namespace Skein

open Surface Surface.PantsPattern

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {P Γ : Type*} {Q : PantsPattern P Γ}

/-- **The twist along a push-off and the classes of the normal curves.**  For a pair of pants
`p` of a pants pattern `Q` along which a closed oriented surface `S` is triangulated and one of
its curves `j` there is a diffeomorphism `f` of `S`, fixing the vertices and preserving the
orientation, with the following property.  Let `C` be a subset in normal position with the edge
numbers `k` and the corner numbers `x`, none around the corner `1` of the hole triangle
`(p, inr j)`, and let `C'` be a subset in normal position whose edge numbers are those of `C`
plus those of the push-off of the curve into `p`, once for every point of `C` on the curve.
Then the image `f '' C` and `C'` have the same class in the skein algebra of `S`, over every
ring and at every parameter. -/
theorem exists_curveClass_image_eq_of_twist [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side) (p : P) (j : Fin 3) :
    ∃ f : S ≃ₜ S, f ∈ diffeoGroup o V ∧ ∀ (R : Type*) [CommRing R] (A : Rˣ) (C C' : Set U)
      (k k' : Γ ⊕ P × Fin 3 × Bool → ℤ) (x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ),
      lam.IsNormalCurve C k → (∀ g l, k (lam.side g l) = x g l + x g (l + 1)) →
      x (p, inr j) 1 = 0 → lam.IsNormalCurve C' k' →
      k' = k + k (inl (Q.curve p j)) • pushOffNumbers p j →
      curveClass o R A (f '' (Subtype.val '' C : Set S)) =
        curveClass o R A (Subtype.val '' C') := by
  obtain ⟨Ψ, hΨ⟩ := exists_twist_equiv_loopHomotopic hST hQ p j
  refine ⟨Ψ, Ψ.2, ?_⟩
  intro R _ A C C' k k' x hC hx h0 hC' hk'
  obtain ⟨n, γ, hγ, rfl, hk⟩ := hC
  obtain ⟨n', γ', hγ', rfl, hkk'⟩ := hC'
  have h1 : ∀ g l, ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side g l)).ncard =
      x g l + x g (l + 1) := fun g l => by
    have := (hk (lam.side g l)).symm.trans (hx g l)
    exact_mod_cast this
  -- the points on the curve are the arcs around the other corner of the hole triangle on it
  have hloop : k (inl (Q.curve p j)) = x (p, inr j) 2 := by
    have hs : lam.side (p, inr j) 1 = inl (Q.curve p j) := by
      rw [hST.side_eq.trans hQ]
      simp [PantsPattern.side]
    rw [← hs, hx, h0]
    simp
  have h2 : ∀ e, (((⋃ i, range (γ' i)) ∩ lam.edgeSet e).ncard : ℤ) =
      ((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard + x (p, inr j) 2 * pushOffNumbers p j e :=
    fun e => by
      rw [← hkk' e, ← hk e, hk', ← hloop]
      rfl
  obtain ⟨τ, ε, hε, hH⟩ := hΨ hγ hγ' h1 h0 h2
  let Φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S := ⟨(Ψ : S ≃ₜ S).toEquiv, Ψ.2.1.1.1, Ψ.2.1.1.2.1⟩
  have hS : IsCurveSystem fun i t => (γ i t : S) := hγ.toIsCurveSystem.coe_opens
  have hS' : IsCurveSystem fun i => Φ ∘ fun t => (γ i t : S) := hS.comp_diffeomorph Φ
  have e1 : (Ψ : S ≃ₜ S) '' (Subtype.val '' ⋃ i, range (γ i) : Set S) =
      ⋃ i, range (Φ ∘ fun t => (γ i t : S)) := by
    rw [image_val_iUnion_range, image_iUnion]
    exact iUnion_congr fun i => (range_comp _ _).symm
  rw [e1, image_val_iUnion_range]
  exact curveClass_iUnion_range_eq_of_equiv_loopHomotopic o R A hS'
    hγ'.toIsCurveSystem.coe_opens τ hε hH

end Skein
