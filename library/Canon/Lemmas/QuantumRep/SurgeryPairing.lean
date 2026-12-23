/-
Pairings of a skein with links in space that carry a cabled surgery link.
-/
import Canon.Skein.Functoriality
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Cable

/-!
# Pairings with cabled surgery links

Let `j` be a smooth injective orientation-preserving map of an oriented manifold `M` into `ℝ³`.
A skein of `M` is paired with a framed link `L'` of `ℝ³` outside the range of `j` by the map
`[L] ↦ [j(L) ∪ L']` (`Skein.SkeinModule.unionRight`).  In the invariants of three-manifolds
obtained by surgery, the complement of `j` carries in addition a framed surgery link, given by
a family of bands `b`, whose components are coloured by a polynomial: the coloured link stands
for the linear combination of its parallel cables `Skein.cable b k`, with the products of the
coefficients of the polynomial as weights.  This file shows that such pairings add nothing:
every cable of the surgery link, together with `L'`, is one more framed link outside the range
of `j`.

## Main results

* `QuantumRep.exists_unionRight_cable`: the class of `j(L) ∪ L' ∪ cable b k` is the value at
  `[L]` of the pairing with a framed link outside the range of `j`.
* `QuantumRep.sum_smul_sum_smul_mk_cable_eq_zero`: a linear combination of classes of framed
  links of `M` which all pairings send to zero is also sent to zero when a surgery link with
  any weights on its cables is added.
* `QuantumRep.sum_smul_mk_eq_zero_of_forall_cable`: conversely, the pairings with a surgery
  link whose cables are weighted by the coefficients of a polynomial contain the pairings
  without one.
-/

open Set Function
open scoped Manifold ContDiff

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {A : Rˣ}

/-- **A cable of a surgery link is one more link of the complement.**  Let `j` be a smooth
injective orientation-preserving map of `M` into `ℝ³`, `b` a family of bands of `ℝ³` and `L'` a
framed link of `ℝ³`, the three pairwise disjoint.  For all multiplicities `k` there is a framed
link `L''` of `ℝ³` outside the range of `j` such that the class of every framed link with
underlying set `j(L) ∪ L' ∪ cable b k` is the value at `[L]` of the pairing with `L''`. -/
theorem exists_unionRight_cable {j : M → EuclideanSpace ℝ (Fin 3)}
    (hj : ContMDiff I (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : o.Preserves (Manifold.Orientation.euclidean 3) j) {m : ℕ}
    {b : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hjb : Disjoint (range j) (Skein.bandSet b))
    {L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hjL' : Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))))
    (hbL' : Disjoint (Skein.bandSet b) (L' : Set (EuclideanSpace ℝ (Fin 3)))) (k : Fin m → ℕ) :
    ∃ L'' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      Disjoint (range j) (L'' : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ∀ (L : Skein.FramedLink I M) (N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        (N : Set (EuclideanSpace ℝ (Fin 3))) = j '' (L : Set M) ∪ L' ∪
          (Skein.cable (𝓡 3) b k : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) →
        Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) R A N =
          Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) R A j L''
            (Skein.SkeinModule.mk o R A L) := by
  have hsub := Skein.coe_cable_subset (I := 𝓡 3) b k
  have hcoe : ((L'.union (Skein.cable (𝓡 3) b k) :
      Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) =
      (L' : Set (EuclideanSpace ℝ (Fin 3))) ∪
        (Skein.cable (𝓡 3) b k : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
    Skein.FramedLink.coe_union (hbL'.symm.mono_right hsub)
  have hdisj : Disjoint (range j) ((L'.union (Skein.cable (𝓡 3) b k) :
      Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hcoe]
    exact Disjoint.union_right hjL' (hjb.mono_right hsub)
  refine ⟨L'.union (Skein.cable (𝓡 3) b k), hdisj, fun L N hN => ?_⟩
  rw [Skein.SkeinModule.unionRight_mk_of_coe_eq hj hinj ho hdisj (K := N)]
  rw [hN, hcoe, Set.union_assoc]

/-- **Surgery links add no condition.**  Let `x = ∑ aᵢ [Lᵢ]` be a linear combination of classes
of framed links of `M` which the pairing `[L] ↦ [j(L) ∪ L'']` sends to zero for every framed
link `L''` of `ℝ³` outside the range of the smooth injective orientation-preserving map `j`.
Let `b` be a family of bands of `ℝ³` and `L'` a framed link of `ℝ³`, pairwise disjoint and
disjoint from the range of `j`, and let `N i k` be framed links with underlying sets
`j(Lᵢ) ∪ L' ∪ cable b k`.  Then for every finite set `T` of multiplicities and all weights `w`
the combination `∑ aᵢ ∑ w(k) [N i k]`, `k` in `T`, vanishes in the skein module of `ℝ³`. -/
theorem sum_smul_sum_smul_mk_cable_eq_zero {n : ℕ} {a : Fin n → R}
    {L : Fin n → Skein.FramedLink I M} {j : M → EuclideanSpace ℝ (Fin 3)}
    (hj : ContMDiff I (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : o.Preserves (Manifold.Orientation.euclidean 3) j)
    (hx : ∀ L'' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      Disjoint (range j) (L'' : Set (EuclideanSpace ℝ (Fin 3))) →
      Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) R A j L''
        (∑ i, a i • Skein.SkeinModule.mk o R A (L i)) = 0)
    {m : ℕ} {b : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hjb : Disjoint (range j) (Skein.bandSet b))
    {L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hjL' : Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))))
    (hbL' : Disjoint (Skein.bandSet b) (L' : Set (EuclideanSpace ℝ (Fin 3))))
    {N : Fin n → (Fin m → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hN : ∀ i k, (N i k : Set (EuclideanSpace ℝ (Fin 3))) = j '' (L i : Set M) ∪ L' ∪
      (Skein.cable (𝓡 3) b k : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
    (T : Finset (Fin m → ℕ)) (w : (Fin m → ℕ) → R) :
    ∑ i, a i • ∑ k ∈ T, w k • Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) R A (N i k) =
      0 := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨L'', hdisj, hval⟩ := exists_unionRight_cable (R := R) (A := A) hj hinj ho hjb hjL' hbL' k
  have h := hx L'' hdisj
  rw [map_sum] at h
  rw [← smul_zero (w k), ← h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hval (L i) (N i k) (hN i k), smul_comm]

/-- **The pairings without a surgery link are among those with one.**  Let `p` be a polynomial
and let `∑ aᵢ [Lᵢ]` be a linear combination of classes of framed links of `M` such that, for
every smooth injective orientation-preserving map `j` into `ℝ³`, every family of bands `K` and
every framed link `L'`, pairwise disjoint and disjoint from the range of `j`, the combination
`∑ aᵢ ∑ (∏ p_(k c)) [j(Lᵢ) ∪ L' ∪ cable K k]` vanishes, the inner sum being over the
multiplicities `k` in the support of `p`.  Then `∑ aᵢ [j(Lᵢ) ∪ L']` vanishes for every such `j`
and every framed link `L'` outside its range: this is the case of the empty family of bands,
whose only cable is the empty link with the weight `1`. -/
theorem sum_smul_mk_eq_zero_of_forall_cable {n : ℕ} {a : Fin n → R}
    {L : Fin n → Skein.FramedLink I M} (p : Polynomial R)
    (h : ∀ (j : M → EuclideanSpace ℝ (Fin 3)) (m : ℕ)
      (K : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (N : Fin n → (Fin m → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      ContMDiff I (𝓡 3) ∞ j → Injective j →
      o.Preserves (Manifold.Orientation.euclidean 3) j →
      Skein.IsBandFamily (𝓡 3) K →
      Disjoint (range j) (Skein.bandSet K) →
      Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))) →
      Disjoint (Skein.bandSet K) (L' : Set (EuclideanSpace ℝ (Fin 3))) →
      (∀ i k, (N i k : Set (EuclideanSpace ℝ (Fin 3))) =
        j '' (L i : Set M) ∪ L' ∪ Skein.cable (𝓡 3) K k) →
      ∑ i, a i • ∑ k ∈ Fintype.piFinset fun _ : Fin m => p.support,
        (∏ c, p.coeff (k c)) •
          Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) R A (N i k) = 0)
    {j : M → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff I (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : o.Preserves (Manifold.Orientation.euclidean 3) j)
    {L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hdisj : Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))))
    {N : Fin n → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hN : ∀ i, (N i : Set (EuclideanSpace ℝ (Fin 3))) = j '' (L i : Set M) ∪ L') :
    ∑ i, a i • Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) R A (N i) = 0 := by
  -- the surgery link with no component
  have hb : Skein.IsBandFamily (𝓡 3) (fun i : Fin 0 => i.elim0 :
      Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hbe : Skein.bandSet (fun i : Fin 0 => i.elim0 :
      Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) = ∅ := by
    ext x
    simp only [Skein.bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact i.elim0
  have h0 := h j 0 (fun i => i.elim0) L' (fun i _ => N i) hj hinj ho hb
    (by rw [hbe]; exact disjoint_empty _) hdisj (by rw [hbe]; exact empty_disjoint _)
    (fun i k => by
      have hk : k = fun _ => 0 := Subsingleton.elim _ _
      rw [hk, Skein.cable_zero, Skein.FramedLink.coe_empty, union_empty, hN i])
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.sum_singleton,
    Finset.univ_eq_empty, Finset.prod_empty, one_smul]

end QuantumRep
