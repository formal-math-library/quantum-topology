/-
The bracelets of laminations with ordered ends and the official bracelet classes.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Main
import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningRelations
import Canon.Other.Proofs.Skein.Marked.QuantumAlgebra

/-!
# Ordered bracelets are bracelet classes

`Canon.MarkedSurface.IntegerLamination.orderedBracelet` is the product of the bracelets of the
curves of a lamination, every arc with one end above the other.  The official notion is
`Skein.MullerSkein.IsBraceletClass`, the class of the lamination with all ends at one height.

On a triangulated surface with its marked points on the boundary the ordered bracelet is
`v ^ endTwist` times the other one, where `v = q ^ (1 / 2)` and `endTwist` counts the pairs of ends
at one marked point, and every official class arises in this way.

## Main results

* `Published3.Links.OrderedBracelet.exists_algEquiv_orderedBracelet`
-/

noncomputable section

open Canon Canon.MarkedSurface
open scoped LaurentPolynomial

namespace Published3.Links.OrderedBracelet

variable {M : Canon.MarkedSurface} (X : IntegerLamination M)

/-- The exponent of `v` in the ordered bracelet of a lamination, relative to the bracelet with
simultaneous ends.  A pair of ends at one marked point counts `1` if the upper end is clockwise of
the lower one and `-1` if not, for each copy of an arc and for each pair of copies of two arcs, the
earlier arc being above the later one. -/
def endTwist : ℤ :=
  ∑ i, (X.weight i : ℤ) * (X.orderedLink i).endpointTwist +
    ∑ i, ∑ j ∈ Finset.Ioi i, (X.weight i * X.weight j : ℤ) * X.pairTwist i j

/-- The class of a curve with ordered ends is a power of `v` times its class with simultaneous
ends. -/
theorem mk_orderedLink (hM : M.BoundaryMarked) (i : Fin X.numCurves) :
    MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable (X.orderedLink i) =
      ((halfVariable ^ (X.orderedLink i).endpointTwist : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable (X.componentLink i) := by
  have h0 : (X.componentLink i).endpointTwist = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs <;> simp [IntegerLamination.componentLink]
  have h := MullerAlgebra.mk_eq_smul_of_sameCrossings (R := ℤ[T;T⁻¹]) (v := halfVariable)
    (L := X.orderedLink i) (L' := X.componentLink i) ⟨rfl, fun x hx => funext₂ fun u w => propext
      ⟨fun ⟨a, s, hs, b, t, ht, hsx, htx, hlt, _⟩ => ?_, fun ⟨_, _, _, _, _, _, _, _, h, _⟩ =>
        absurd h (lt_irrefl _)⟩⟩
  · rwa [h0, sub_zero] at h
  have hm : x ∉ M.marked := hx.elim id fun h hm => h (hM hm)
  have hs' := CurveDiagram.mem_innerDomain_of_notMem_marked hs (hsx ▸ hm)
  have ht' := CurveDiagram.mem_innerDomain_of_notMem_marked ht (htx ▸ hm)
  obtain ⟨k, rfl⟩ := (X.isIrreducible.1 i i s hs' t ht' (hsx.trans htx.symm)).2
  change (X.orderedLink i).height b (s + k) < (X.orderedLink i).height a s at hlt
  simp only [IntegerLamination.orderedLink] at hlt hs' ht'
  cases hi : X.isArc i
  · simp [hi] at hlt
  · change s ∈ innerDomain (X.isArc i) at hs'
    change s + k ∈ innerDomain (X.isArc i) at ht'
    rw [hi] at hs' ht'
    have hs1 : s ∈ Set.Ioo (0 : ℝ) 1 := hs'
    have ht1 : s + k ∈ Set.Ioo (0 : ℝ) 1 := ht'
    have hk : (k : ℝ) < 0 := by simpa [hi] using hlt
    have h1 : (-1 : ℝ) < k := by linarith [hs1.2, ht1.1]
    have h2 : (-1 : ℤ) < k := by exact_mod_cast h1
    have h3 : k < 0 := by exact_mod_cast hk
    omega

/-- A loop has no ends to count. -/
theorem endpointTwist_orderedLink {i : Fin X.numCurves} (hi : X.isArc i = false) :
    (X.orderedLink i).endpointTwist = 0 := by
  refine Finset.sum_eq_zero fun a ha => ?_
  have h : X.isArc i = true := (Finset.mem_filter.1 ha).2
  exact absurd (hi.symm.trans h) Bool.false_ne_true

/-- The ordered bracelet is a power of `v` times the bracelet with simultaneous ends. -/
theorem quantumBracelet_eq (hM : M.BoundaryMarked) :
    X.quantumBracelet ℤ[T;T⁻¹] halfVariable =
      ((halfVariable ^ (-endTwist X) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • X.orderedBracelet := by
  have hfac : ∀ i, Polynomial.aeval (MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable (X.orderedLink i))
      (bif X.isArc i then Polynomial.X ^ X.weight i
        else Polynomial.Chebyshev.C ℤ[T;T⁻¹] (X.weight i)) =
      ((halfVariable ^ (X.weight i * (X.orderedLink i).endpointTwist : ℤ) : ℤ[T;T⁻¹]ˣ) :
        ℤ[T;T⁻¹]) • Polynomial.aeval (MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable (X.componentLink i))
          (bif X.isArc i then Polynomial.X ^ X.weight i
            else Polynomial.Chebyshev.C ℤ[T;T⁻¹] (X.weight i)) := fun i => by
    rw [mk_orderedLink X hM i]
    cases hi : X.isArc i
    · rw [endpointTwist_orderedLink X hi, mul_zero, zpow_zero, Units.val_one, one_smul, one_smul]
    · rw [cond_true, map_pow, map_pow, Polynomial.aeval_X, Polynomial.aeval_X, smul_pow, mul_comm,
        zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  have hprod : X.orderedBracelet =
      ((halfVariable ^ (∑ i, (X.weight i : ℤ) * (X.orderedLink i).endpointTwist) : ℤ[T;T⁻¹]ˣ) :
        ℤ[T;T⁻¹]) • ((List.ofFn id).map fun i =>
          Polynomial.aeval (MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable (X.componentLink i))
            (bif X.isArc i then Polynomial.X ^ X.weight i
              else Polynomial.Chebyshev.C ℤ[T;T⁻¹] (X.weight i))).prod := by
    have hsum : ∑ i, (X.weight i : ℤ) * (X.orderedLink i).endpointTwist = ((List.ofFn id).map
        fun i => (X.weight i : ℤ) * (X.orderedLink i).endpointTwist).sum := by
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    rw [hsum, ← prod_map_zpow_smul, IntegerLamination.orderedBracelet]
    simp only [hfac, List.map_ofFn]
    rfl
  rw [hprod, smul_smul, ← Units.val_mul, ← zpow_add, endTwist, neg_add_rev, add_assoc,
    neg_add_cancel, add_zero, List.map_ofFn]
  rfl

/-- **Ordered bracelets are bracelet classes.**  Let `M` be a triangulated surface with its marked
points on the boundary.  The class of a link by its lifts is an isomorphism of the algebra of links
with the official skein algebra at `q = v ^ 2`.  It maps `v ^ (-endTwist)` times the ordered
bracelet of a lamination to the official class of the bracelet of its weighted curves, and every
official class of a bracelet is obtained in this way. -/
theorem exists_algEquiv_orderedBracelet (hM : M.BoundaryMarked) (TT : Canon.IdealTriangulation M) :
    ∃ ψ : MullerAlgebra M ℤ[T;T⁻¹] halfVariable ≃ₐ[ℤ[T;T⁻¹]] Skein.MullerSkein
        (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier) ℤ[T;T⁻¹]
        (halfVariable ^ 2),
      (∀ L, ψ (MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable L) =
        liftValue hM (Manifold.Orientation.ofOther M.orientation) halfVariable L) ∧
      (∀ X : IntegerLamination M, Skein.MullerSkein.IsBraceletClass
        (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier) ℤ[T;T⁻¹]
        halfVariable X.weightedImage
        (((halfVariable ^ (-endTwist X) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • ψ X.orderedBracelet)) ∧
      ∀ μ b, Skein.MullerSkein.IsBraceletClass (Manifold.Orientation.ofOther M.orientation)
        (M.marked : Set M.carrier) ℤ[T;T⁻¹] halfVariable μ b →
        ∃ X : IntegerLamination M,
          b = ((halfVariable ^ (-endTwist X) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • ψ X.orderedBracelet := by
  obtain ⟨ψ, hψ, hval⟩ := TT.exists_bijective_algHom_liftValue hM halfVariable
  have hex := hasLiftExchange hM halfVariable
  refine ⟨AlgEquiv.ofBijective ψ hψ, hval, fun X => ?_, fun μ b hb => ?_⟩
  · have h := X.isBraceletClass_weightedImage hM hex ψ hval fun i j hij =>
      X.not_ambientIsotopic_component hM TT hij
    rwa [quantumBracelet_eq X hM, map_smul] at h
  · obtain ⟨X, -, rfl⟩ := exists_lamination_of_isBraceletClass hM hex ψ hval hb
    exact ⟨X, by rw [quantumBracelet_eq X hM, map_smul]; rfl⟩

end Published3.Links.OrderedBracelet
