/-
Two collared framings of one system of curves differ by a power of `-A³`.
-/
import Canon.Lemmas.Skein.Relative.CoreMatch
import Canon.Lemmas.Skein.Relative.UnitChain

/-!
# Two framings of one system of curves

Two relative framed links of a region of an oriented three-manifold which are framings of the
same system of curves, with the same collars at the framed points, have classes in the relative
Kauffman bracket skein module which differ by a power of `-A³`
(`Skein.IsRelLinkParam.exists_zpow_smul_mk_eq_of_relCoreSet_eq`).  So a basis of the relative
skein module made of framings of curve systems does not depend, up to units, on the framings
chosen.

The second link is first parametrised with the centre lines of the first
(`Skein.IsRelLinkParam.exists_isRelLinkParam_of_relCoreSet_eq`); then its bands are exchanged
for the bands of the first one by one (`Skein.IsRelLinkParam.exists_zpow_smul_mk_eq_of_cores_eq`),
a rectangle changing the class by a power of `-A³` because it differs from the old one by full
twists (`Skein.IsRelLinkParam.exists_zpow_smul_mk_eq_of_arc_core_eq`).
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m n' m' : ℕ} {ξ : Fin k → ℝ → W}

/-- **Two collared framings of one system of curves.**  Two parametrised relative framed links
of a region of an oriented three-manifold with the same set of core points, whose rectangles
are collared by the same maps `κ i` near their ends, have classes differing by a power of
`-A³`. -/
theorem IsRelLinkParam.exists_zpow_smul_mk_eq_of_relCoreSet_eq (o : Manifold.Orientation I W)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N ξ b' a')
    (hcore : relCoreSet b' a' = relCoreSet b a) {κ : Fin k → ℝ × ℝ → W} {δ : ℝ} (hδ : 0 < δ)
    (hκ0 : ∀ i i', κ i (0, 0) = κ i' (0, 0) → i = i')
    (hκ : ∀ j, ∃ i i', ∀ σ ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      a j (σ, t) = κ i (σ, -t) ∧ a j (1 - σ, t) = κ i' (σ, t))
    (hκ' : ∀ j, ∃ i i', ∀ σ ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j (σ, t) = κ i (σ, -t) ∧ a' j (1 - σ, t) = κ i' (σ, t)) :
    ∃ z : ℤ, Directed.RelSkeinModule.mk o N ξ R A (bandSet b' ∪ arcSet a') =
      (((-(A ^ 3)) ^ z : Rˣ) : R) • Directed.RelSkeinModule.mk o N ξ R A
        (bandSet b ∪ arcSet a) := by
  obtain ⟨b'', a'', δ', hδ', h'', hset, hb, ha, hcol⟩ :=
    h.exists_isRelLinkParam_of_relCoreSet_eq h' hcore hδ hκ0 hκ hκ'
  rw [← hset]
  exact h.exists_zpow_smul_mk_eq_of_cores_eq o hE R A h'' hb ha hδ' hcol

end Skein
