/-
The push-off sign of a linking transport does not depend on the parametrisation of the bands.
-/
import Canon.Lemmas.Skein.LinkingSign.Carry
import Canon.Lemmas.Skein.LinkingSign.EdgeProduct
import Canon.Lemmas.Skein.LinkingSign.PresentationGeometry

/-!
# Linking transports of two parametrisations of a framed link

Let `b` and `b'` be two families of bands in an oriented Hausdorff three-manifold which sweep
out the same set.  A linking transport of `b` lives on the complement of the centre lines of
`b`, which are in general not the centre lines of `b'`.  This file carries it to a linking
transport of `b'` with the same push-off sign
(`Skein.IsBandFamily.exists_isLinkingTransport_of_bandSet_eq`), so that the push-off sign of a
framed link does not depend on the family of bands chosen to sweep it out.

A homeomorphism of the manifold moves the centre lines of `b` to those of `b'` and fixes the
edges of the bands (`Skein.IsBandFamily.exists_homeomorph_core_of_bandSet_eq`); the transport is
carried along it (`Skein.exists_isLinkingTransport_of_image_core`).  Its values on the upper
edges of `b'` are the values of the given transport on these edges, and their product is the
push-off sign of `b`, the upper edges of `b'` being edges of `b`
(`Skein.IsBandFamily.prod_toFun_edge_eq_pushOffSign`).
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- Every point of the upper edge of a band of one family is a point of an edge of a band of
another family with the same underlying set. -/
theorem IsBandFamily.exists_edge_of_bandSet_eq (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') (j : Fin n') (s : ℝ) :
    ∃ i x, b' j (s, 1) = b i (x, 1) ∨ b' j (s, 1) = b i (x, -1) := by
  have hset : bandSet (fun j (x : ℝ × ℝ) => b' j (x.1 / (2 * Real.pi), x.2)) =
      bandSet (fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2)) := by
    rw [bandSet_comp_div_two_pi, bandSet_comp_div_two_pi, h]
  obtain ⟨ρ, hρ⟩ := hb'.isTwistedBandFamily.exists_equiv_band_eq hb.isTwistedBandFamily hset
  obtain ⟨-, e, -, -, -, -, -, he, -, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ :=
    hb'.exists_level_graph hb (hρ j)
  obtain ⟨x, hx⟩ := h1 s
  rcases he with rfl | rfl
  · exact ⟨ρ j, x, Or.inl hx⟩
  · exact ⟨ρ j, x, Or.inr hx⟩

/-- **The push-off sign does not depend on the parametrisation.**  Let `b` and `b'` be two
families of bands in an oriented Hausdorff three-manifold with the same underlying set.  For
every linking transport of `b` there is a linking transport of `b'` with the same push-off
sign. -/
theorem IsBandFamily.exists_isLinkingTransport_of_bandSet_eq (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ}
    (hτ : IsLinkingTransport b τ) :
    ∃ τ' : PathTransport ↥(coreSet b')ᶜ ℤˣ, IsLinkingTransport b' τ' ∧
      hb'.pushOffSign τ' = hb.pushOffSign τ := by
  obtain ⟨σ, κ, φ, hκ, hcore, hedge⟩ := hb.exists_homeomorph_core_of_bandSet_eq hE hb' h
  have hκκ : ∀ i, κ i * κ i = 1 := fun i => by rcases hκ i with h1 | h1 <;> rw [h1] <;> norm_num
  -- the homeomorphism maps the centre lines of `b` onto those of `b'`
  have himage : ∀ i, φ '' range (fun s : ℝ => b i (s, 0)) =
      range fun s : ℝ => b' (σ i) (s, 0) := by
    intro i
    ext x
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨κ i * s, (hcore i s).symm⟩
    · rintro ⟨s, rfl⟩
      refine ⟨b i (κ i * s, 0), ⟨κ i * s, rfl⟩, ?_⟩
      rw [hcore i (κ i * s), ← mul_assoc, hκκ, one_mul]
  obtain ⟨τ', hτ', hval⟩ := exists_isLinkingTransport_of_image_core φ σ himage hτ
  refine ⟨τ', hτ', ?_⟩
  -- the upper edges of `b'` are fixed by the homeomorphism and miss the centre lines of `b`
  have hfix : ∀ j s, φ (b' j (s, 1)) = b' j (s, 1) := fun j s => by
    obtain ⟨i, x, hx | hx⟩ := hb.exists_edge_of_bandSet_eq hb' h j s
    · rw [hx]
      exact (hedge i x).1
    · rw [hx]
      exact (hedge i x).2
  have hoff : ∀ j s, b' j (s, 1) ∉ coreSet b := fun j s => by
    obtain ⟨i, x, hx | hx⟩ := hb.exists_edge_of_bandSet_eq hb' h j s
    · rw [hx]
      exact hb.notMem_coreSet i x (by simp) one_ne_zero
    · rw [hx]
      exact hb.notMem_coreSet i x (by simp) (by norm_num)
  -- the upper edges of `b'`, as loops in the complement of the centre lines of `b`
  let g : ∀ j, Path (⟨b' j (0, 1), hoff j 0⟩ : ↥(coreSet b)ᶜ) ⟨b' j (0, 1), hoff j 0⟩ :=
    fun j => (hb'.levelLoop j 1).subtypeMk fun s => hoff j s
  have hg : ∀ j, τ'.toFun (hb'.edgeLoop j) = τ.toFun (g j) := fun j =>
    hval (g j) (hb'.edgeLoop j) fun t => hfix j t
  calc hb'.pushOffSign τ' = ∏ j, τ.toFun (g j) := Finset.prod_congr rfl fun j _ => hg j
    _ = hb.pushOffSign τ := hb.prod_toFun_edge_eq_pushOffSign o hE hb' h τ g fun j s => rfl

end Skein
