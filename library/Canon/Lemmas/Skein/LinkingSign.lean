/-
The sign of a framed link given by the parity of its total self-linking number in `ℝ³`.
-/
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.ModuleLift

/-!
# The linking sign of a framed link and the change of sign of the parameter

The total self-linking number of a framed link of Euclidean 3-space changes by `±1` when a
crossing is smoothed, in either way, and does not change when a trivial component is added.  So
the sign `(-1) ^ σ`, with `σ` the total self-linking number, takes opposite values on a link with
a crossing and on each of its two smoothings.  A 3-manifold `M` with a smooth injective
orientation-preserving map into `ℝ³` inherits this sign for its framed links, and multiplying the
class of every framed link by its sign is a linear map from the Kauffman bracket skein module of
`M` with parameter `A` to the one with parameter `-A`.

## Main definitions and results

* `Skein.FramedLink.linkingSign`: the sign `(-1) ^ σ` of a framed link of `ℝ³`.
* `Skein.IsSkeinTriple.linkingSign_eq`, `Skein.IsTrivialUnion.linkingSign_eq`,
  `Skein.FramedLink.IsotopicB.linkingSign_eq`: its behaviour under the skein relations and
  isotopy.
* `Skein.IsSkeinTriple.map`, `Skein.IsTrivialUnion.map`: images of skein triples and of unions
  with a trivial framed knot under an orientation-preserving embedding.
* `Skein.SkeinModule.linkingSignMap`, `Skein.SkeinModule.linkingSignMap_mk`: the linear map
  `[L] ↦ (-1) ^ σ(J L) [L]` from the skein module with parameter `A` to the one with parameter
  `A' = -A`.
-/

open scoped Manifold ContDiff

open Function Set

noncomputable section

namespace Skein

/-- The linking sign of a framed link of Euclidean 3-space: `(-1) ^ σ`, where `σ` is its total
self-linking number modulo `4`. -/
def FramedLink.linkingSign
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) : ℤˣ :=
  (-1) ^ L.selfLinking.val

/-- The linking sign of the empty link is `1`. -/
theorem FramedLink.linkingSign_empty :
    (∅ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).linkingSign =
      1 := by
  rw [FramedLink.linkingSign, FramedLink.selfLinking_empty, ZMod.val_zero, pow_zero]

/-- Isotopic framed links of Euclidean 3-space have the same linking sign. -/
theorem FramedLink.IsotopicB.linkingSign_eq
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : L.IsotopicB L') : L.linkingSign = L'.linkingSign := by
  rw [FramedLink.linkingSign, FramedLink.linkingSign, h.selfLinking_eq]

/-- **The linking sign of the smoothings of a crossing.**  In a skein triple of Euclidean 3-space
with its standard orientation, both smoothings have the linking sign opposite to that of the link
with the crossing: their total self-linking numbers differ from its by `±1`. -/
theorem IsSkeinTriple.linkingSign_eq
    {Lp L0 Li : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li) :
    L0.linkingSign = -Lp.linkingSign ∧ Li.linkingSign = -Lp.linkingSign := by
  have key : ∀ σ : ZMod 4, (-1 : ℤˣ) ^ (σ + 1).val = -(-1 : ℤˣ) ^ σ.val ∧
      (-1 : ℤˣ) ^ (σ - 1).val = -(-1 : ℤˣ) ^ σ.val := by decide
  unfold FramedLink.linkingSign
  rcases h.selfLinking_cases_euclidean with ⟨-, -, s0, si⟩ | ⟨-, -, s0, si⟩ | ⟨-, -, s0, si⟩
  · rw [s0, si]
    exact ⟨(key _).2, (key _).1⟩
  · rw [s0, si]
    exact ⟨(key _).2, (key _).2⟩
  · rw [s0, si]
    exact ⟨(key _).1, (key _).1⟩

/-- Adding a trivial framed knot to a framed link of Euclidean 3-space does not change its
linking sign. -/
theorem IsTrivialUnion.linkingSign_eq
    {o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsTrivialUnion o L L') : L'.linkingSign = L.linkingSign := by
  rw [FramedLink.linkingSign, FramedLink.linkingSign, h.selfLinking_eq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- A smooth injective orientation-preserving map sends skein triples to skein triples. -/
theorem IsSkeinTriple.map [T2Space M'] {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j) :
    IsSkeinTriple o' (Lp.map j) (L0.map j) (Li.map j) := by
  obtain ⟨m, c, hc, hce⟩ := (∅ : FramedLink I' M').exists_bands
  have hce : (∅ : Set M') = bandSet c := hce
  refine h.of_image_union hj hinj ho hc (by rw [← hce]; exact disjoint_empty _) ?_ ?_ ?_ <;>
    rw [FramedLink.coe_map hj hinj ho, ← hce, Set.union_empty]

/-- A smooth injective orientation-preserving map sends the union of a framed link and a
trivial framed knot to such a union. -/
theorem IsTrivialUnion.map [T2Space M'] {L L₁ : FramedLink I M} (h : IsTrivialUnion o L L₁)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j) :
    IsTrivialUnion o' (L.map j) (L₁.map j) := by
  refine h.of_image_union hj hinj ho (U := ∅) (disjoint_empty _) ?_ ?_ <;>
    rw [FramedLink.coe_map hj hinj ho, Set.union_empty]

namespace SkeinModule

variable (o) (R : Type*) [CommRing R] (A : Rˣ) {J : M → EuclideanSpace ℝ (Fin 3)}
  (hJ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ J) (hinj : Injective J)
  (ho : o.Preserves (Manifold.Orientation.euclidean 3) J)

/-- **The change of sign of the parameter.**  Let `J` be a smooth injective
orientation-preserving map of the oriented 3-manifold `M` into Euclidean 3-space, and let
`A' = -A`.  The linear map from the Kauffman bracket skein module of `M` with parameter `A` to
the one with parameter `A'` which multiplies the class of every framed link `L` by the linking
sign `(-1) ^ σ` of its image `J L`.  It respects the skein relations because smoothing a crossing
changes the linking sign, and `A [L₀] + A⁻¹ [L∞]` is `-((-A) [L₀] + (-A)⁻¹ [L∞])`. -/
def linkingSignMap (A' : Rˣ) (hA : A' = -A) : SkeinModule o R A →ₗ[R] SkeinModule o R A' :=
  lift o R A
    (fun L => (((L.map J : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).linkingSign : ℤ) : R) • mk o R A' L)
    (fun L L' h => by
      rw [(h.map hJ hinj ho).linkingSign_eq, mk_eq_of_isotopic o R A' h])
    (fun Lp L0 Li h => by
      subst hA
      obtain ⟨h0, hi⟩ := (h.map hJ hinj ho).linkingSign_eq
      rw [h0, hi, mk_skeinTriple o R (-A) h]
      simp only [Units.val_neg, inv_neg, Int.cast_neg, neg_smul, smul_neg, smul_add, smul_smul]
      rw [mul_comm (A : R), mul_comm ((A⁻¹ : Rˣ) : R)])
    (fun L L' h => by
      subst hA
      rw [(h.map hJ hinj ho).linkingSign_eq, mk_trivialUnion o R (-A) h]
      simp only [Units.val_neg, inv_neg, neg_mul_neg, smul_neg, smul_smul]
      rw [mul_comm])

/-- The change of sign of the parameter multiplies the class of a framed link by the linking
sign of its image in Euclidean 3-space. -/
theorem linkingSignMap_mk (A' : Rˣ) (hA : A' = -A) (L : FramedLink I M) :
    linkingSignMap o R A hJ hinj ho A' hA (mk o R A L) =
      (((L.map J : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).linkingSign : ℤ) : R) • mk o R A' L :=
  lift_mk o R A _ _ _ _ L

end SkeinModule

end Skein
