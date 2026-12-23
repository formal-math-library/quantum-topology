import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeTurned
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.EdgeEnds
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantFamily
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantSubdivision
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.OffWeight

/-!
# The invariants of shifted singular fields on subdivisions along flags

Let space without a link be read onto a triangulated manifold without a subcomplex and one point.
The collar shifts of the singular fields of the triangulation and of its subdivision along flags
have the same invariant on every spanning chain off their zeros, for chains of the indices that
differ within compact sets about the barycentres. The same holds for the collar shift of the
first field and that of the hybrid of the two, turned to their opposites.

## Main definitions

* `Canon.SmoothTriangulation.IsShiftParts`, `Canon.SmoothTriangulation.IsShiftRegions`

## Main results

* `Canon.Link.IsOpenTubeFamily.fieldInvariant_coreShift_eq_of_family`
* `Canon.Link.IsOpenTubeFamily.fieldInvariant_turned_coreShift_eq_of_family`
* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_isShiftRegions`
* `Canon.SmoothTriangulation.IsShiftRegions.fieldInvariant_coreShift_eq`
* `Canon.SmoothTriangulation.IsShiftRegions.fieldInvariant_turned_coreShift_eq`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [Nonempty M] [T2Space M]

namespace SmoothTriangulation

variable {T' : SmoothTriangulation 3 M} {D : Finset (Fin T'.numVertices)} {e : ℝ}
  {b R : ∀ q : M, TangentSpace (𝓡 3) q}

omit [T2Space M] in
/-- A shifted family of fields is continuous along a map where the two collar fields are. -/
theorem continuous_coreShift_family {α : Type*} [TopologicalSpace α] {p : α → M}
    (hp : Continuous p) {X : α → ∀ q : M, TangentSpace (𝓡 3) q}
    (hb : Continuous fun a => (⟨p a, b (p a)⟩ : TangentBundle (𝓡 3) M))
    (hR : Continuous fun a => (⟨p a, R (p a)⟩ : TangentBundle (𝓡 3) M))
    (hX : Continuous fun a => (⟨p a, X a (p a)⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun a => (⟨p a, T'.coreShift D e b R (X a) (p a)⟩ : TangentBundle (𝓡 3) M) := by
  have hc : ∀ k : ℕ, Continuous fun a =>
      (projIcc 0 1 zero_le_one (T'.offWeight D (p a) / e - k) : ℝ) := fun k =>
    continuous_subtype_val.comp (continuous_projIcc.comp
      ((((continuous_offWeight D).comp hp).div_const e).sub continuous_const))
  have hS := continuous_pushField (T := T') hp (W := fun _ : α => scaleOff D)
    (fun _ => isParallel_scaleOff D) ((continuous_scaleOff D).comp (by fun_prop))
  exact continuous_tangentFamily_add
    (NonsingularVectorField.continuous_smul_family (continuous_tangentFamily_add
      (NonsingularVectorField.continuous_smul_family (continuous_tangentFamily_add
          (NonsingularVectorField.continuous_smul_family hb (continuous_const.sub (hc 1)))
          (NonsingularVectorField.continuous_smul_family hR (hc 1)))
        (continuous_const.sub (hc 2)))
      (NonsingularVectorField.continuous_smul_family hS (hc 2)))
      (continuous_const.sub (hc 3)))
    (NonsingularVectorField.continuous_smul_family hX (hc 3))

end SmoothTriangulation

namespace Link.IsOpenTubeFamily

open FieldDegree SmoothTriangulation

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
    {f : (EuclideanSpace ℝ (Fin 3)) → M}
  {T' : SmoothTriangulation 3 M} {D : Finset (Fin T'.numVertices)} {e : ℝ}
  {b R : ∀ q : M, TangentSpace (𝓡 3) q} {G : ℝ → ∀ q : M, TangentSpace (𝓡 3) q}
  {ι : Type*} {I : Finset ι} {U A : ι → Set M}
  (hτ : L.IsOpenTubeFamily τ) (hs : ∀ i, tubeSign (τ i) ≠ 0)
  (hf : ∀ x ∈ L.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
  (hinj : InjOn f L.complement)
  (hoff : ∀ x ∈ L.complement, 0 < T'.offWeight D (f x))
  (hU : ∀ s ∈ I, IsOpen (U s) ∧ ContractibleSpace (U s) ∧ U s ⊆ f '' L.complement ∧
    IsCompact (A s) ∧ A s ⊆ U s ∧ ∃ p ∈ A s, Nonempty (↥(U s \ A s) ≃ₜ ↥(U s \ {p})))
  (hdis : (I : Set ι).PairwiseDisjoint U) (he : 0 < e)
  (hA : ∀ s ∈ I, ∀ q ∈ A s, 4 * e ≤ T'.offWeight D q)
  (hG : Continuous fun z : ℝ × M => (⟨z.2, G z.1 z.2⟩ : TangentBundle (𝓡 3) M))
  (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, 4 * e ≤ T'.offWeight D q → G t q = 0 → ∃ s ∈ I, q ∈ A s)
  (hb : ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M)) {q | 0 < T'.offWeight D q})
  (hR : ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M)) {q | 0 < T'.offWeight D q})
  (hbR : ∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
    (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0)
  (hSX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e →
    ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • T'.pushField (scaleOff D) q + s • G t q ≠ 0)
  (hcollar : ∀ x ∈ thinCollar τ (3 / 4), T'.offWeight D (f x) ≤ e)
  (hcol : EqOn (pullVector f b) (collarField τ) (thinCollar τ (3 / 4)))
  {P₀ P₁ Q : Finset (EuclideanSpace ℝ (Fin 3))}
  (hP₀ : IsSingularField L.complement (pullVector f (T'.coreShift D e b R (G 0))) P₀)
  (hP₁ : IsSingularField L.complement (pullVector f (T'.coreShift D e b R (G 1))) P₁)
  (hP₀Q : P₀ ⊆ Q) (hP₁Q : P₁ ⊆ Q) (hQ : ∀ p ∈ Q, ∃ s ∈ I, f p ∈ A s)
  {S cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2} (hS : S ∈ chainsWithin (L.complement \ ↑Q) 2)
  (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin (thinCollar τ (1 / 4)) 1)
  (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
  (hcbS : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush (collarField τ) 1
      (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S))
  {η ζ : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
  (hη : η ∈ chainsOf fun e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => ∀ t, e t ∉ thinCollar
      τ (1 / 4))
  (hζ : ζ ∈ chainsOf fun e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => e
      (stdSimplex.vertex 0) ∈ Q ∧
    e (stdSimplex.vertex 1) ∈ Q ∧ ∀ t, ∃ s ∈ I, e t ∈ L.complement ∧ f (e t) ∈ A s)
  (hη₀ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 η =
    ∑ p ∈ P₀, fieldIndex (pullVector f (T'.coreShift D e b R (G 0))) p • pointChain p)

include hτ hs hf hinj hoff hU hdis he hA hG hzero hb hR hbR hSX hcollar hcol hP₀ hP₁ hP₀Q hP₁Q
  hQ hS hSK hcb hcbS hη hζ hη₀

/-- The collar shift of a family keeps the invariant on every spanning chain off the zeros, for
chains of the indices that differ within the parts holding the zeros of the family. -/
theorem fieldInvariant_coreShift_eq_of_family
    (hζ₁ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (η + ζ) =
      ∑ p ∈ P₁, fieldIndex (pullVector f (T'.coreShift D e b R (G 1))) p • pointChain p) :
    fieldInvariant (pullVector f (T'.coreShift D e b R (G 1))) S cb (η + ζ) =
      fieldInvariant (pullVector f (T'.coreShift D e b R (G 0))) S cb η := by
  have hAK : ∀ x ∈ thinCollar τ (1 / 4), ∀ s ∈ I, f x ∉ A s := fun x hx s hsI h => by
    linarith [hA s hsI _ h, hcollar x (thinCollar_mono (by norm_num) hx)]
  have hF : ∀ t, ∀ x ∈ thinCollar τ (3 / 4), T'.coreShift D e b R (G t) (f x) = b (f x) :=
    fun t x hx => coreShift_of_le he (hcollar x hx)
  -- the chain of indices may be taken with its ends among the given points
  obtain ⟨η', hη', hη'b⟩ := exists_chain_ends_mem hP₀Q hη hη₀ fun x hx hK => by
    obtain ⟨s, hsI, h⟩ := hQ x (hP₀Q hx)
    exact hAK x hK s hsI h
  have key := hτ.fieldInvariant_eq_of_family hs hf hinj I hU hdis
    (F := fun t => T'.coreShift D e b R (G t)) ?_ (fun t ht x hx h0 => ?_) hAK
    (fun t _ x hx => ?_) (fun x hx => ?_) hP₀ hP₁ hP₀Q hP₁Q hQ hS hSK hcb hcbS hη' hζ
    (hη'b.trans hη₀) (by rw [map_add, hη'b, ← map_add]; exact hζ₁)
  · simp only [fieldInvariant, map_add] at key ⊢
    linarith
  · rw [continuousOn_iff_continuous_domRestrict]
    have hmaps : ∀ z : ↥(Icc (0 : ℝ) 1 ×ˢ (f '' L.complement)),
        z.1.2 ∈ {q | 0 < T'.offWeight D q} := by
      intro z
      obtain ⟨-, x, hx, hq⟩ := z.2
      exact hq ▸ hoff x hx
    have hp : Continuous fun z : ↥(Icc (0 : ℝ) 1 ×ˢ (f '' L.complement)) => z.1.2 :=
      continuous_snd.comp continuous_subtype_val
    exact continuous_coreShift_family hp (X := fun z => G z.1.1)
      (hb.comp_continuous hp hmaps) (hR.comp_continuous hp hmaps)
      (hG.comp continuous_subtype_val)
  · by_cases h4 : 4 * e ≤ T'.offWeight D (f x)
    · rw [coreShift_of_ge he h4] at h0
      exact hzero t ht _ h4 h0
    · exact absurd h0 (coreShift_ne_zero he (fun s hs' => (hbR _ (hoff x hx) (not_le.1 h4) s hs').1)
        (fun s hs' => (hbR _ (hoff x hx) (not_le.1 h4) s hs').2)
        (hSX t ht _ (hoff x hx) (not_le.1 h4)))
  · exact (hF t x (thinCollar_mono (by norm_num) hx)).trans
      (hF 0 x (thinCollar_mono (by norm_num) hx)).symm
  · have hx' := thinCollar_mono (τ := τ) (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num) hx
    rw [← hcol hx']
    simp only [pullVector, hF 0 x hx']

/-- The collar shift of a family turned to its opposite keeps the invariant on every spanning
chain off the zeros, for chains of the indices that differ within the parts holding the zeros. -/
theorem fieldInvariant_turned_coreShift_eq_of_family
    (hζ₁ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (η - ζ) =
      ∑ p ∈ P₁, fieldIndex (pullVector f (T'.coreShift D e b R (G 1))) p • pointChain p) :
    fieldInvariant (FieldDegree.turnedField (pullVector f (T'.coreShift D e b R (G 1)))
        (collarRadial τ) (turnWeight τ)) S cb (-η + ζ) =
      fieldInvariant (FieldDegree.turnedField (pullVector f (T'.coreShift D e b R (G 0)))
        (collarRadial τ) (turnWeight τ)) S cb (-η) := by
  obtain ⟨c, hc⟩ := hτ.exists_fieldInvariant_add_turned hs hSK hcb hcbS
  have key : ∀ t (P : Finset (EuclideanSpace ℝ (Fin 3))), P ⊆ Q →
      IsSingularField L.complement (pullVector f (T'.coreShift D e b R (G t))) P →
      ∀ η : singularChains (EuclideanSpace ℝ (Fin 3)) 1,
        fieldInvariant (FieldDegree.turnedField (pullVector f (T'.coreShift D e b R (G t)))
            (collarRadial τ) (turnWeight τ)) S cb (-η) +
          fieldInvariant (pullVector f (T'.coreShift D e b R (G t))) S cb η = c :=
    fun t P hPQ hP => hc _ (L.complement \ ↑Q) sdiff_subset (hP.continuousOn.mono sdiff_subset)
      (fun x hx => hP.ne_zero x hx.1 fun h => hx.2 (hPQ h))
      (fun x hx => by
        rw [← hcol hx]
        simp only [pullVector, coreShift_of_le he (hcollar x hx)]) S hS rfl
  have h := hτ.fieldInvariant_coreShift_eq_of_family hs hf hinj hoff hU hdis he hA hG hzero hb hR
    hbR hSX hcollar hcol hP₀ hP₁ hP₀Q hP₁Q hQ hS hSK hcb hcbS hη (neg_mem hζ) hη₀
    (by rwa [← sub_eq_add_neg])
  have h₁ := key 1 P₁ hP₁Q hP₁ (η - ζ)
  have h₀ := key 0 P₀ hP₀Q hP₀ η
  rw [← sub_eq_add_neg] at h
  rw [show -η + ζ = -(η - ζ) by abel]
  linarith

end Link.IsOpenTubeFamily

namespace SmoothTriangulation

open FieldDegree Link

variable (T T' : SmoothTriangulation 3 M) (C : Finset (Fin T.numVertices))

/-- Disjoint compact parts, star-shaped about the barycentres of the simplices not spanned by `C`,
where the weight is at least the width, with regions round them that avoid any other point. -/
structure IsShiftParts (D : Finset (Fin T'.numVertices)) (ε : ℝ)
    (A : Finset (Fin T.numVertices) → Set M) : Prop where
  isCompact : ∀ s ∈ T.complex.faces, ¬s ⊆ C → IsCompact (A s)
  subset_star : ∀ s ∈ T.complex.faces, ¬s ⊆ C → A s ⊆ T.barycentreStar s
  le_offWeight : ∀ s ∈ T.complex.faces, ¬s ⊆ C → ∀ q ∈ A s, ε ≤ T'.offWeight D q
  starShaped : ∀ s ∈ T.complex.faces, ¬s ⊆ C → ∀ x y : geometricRealization T.complex,
    T.homeo x ∈ A s → ∀ t ∈ Icc (0 : ℝ) 1,
      (y : Fin T.numVertices → ℝ) = t • simplexBarycentre s + (1 - t) • x.1 → T.homeo y ∈ A s
  pairwiseDisjoint : T.complex.faces.PairwiseDisjoint A
  exists_regions : ∀ q₀ : M, (∀ s ∈ T.complex.faces, ¬s ⊆ C → q₀ ∉ A s) →
    ∃ U : Finset (Fin T.numVertices) → Set M,
      (∀ s ∈ T.complex.faces, ¬s ⊆ C → IsOpen (U s) ∧ ContractibleSpace (U s) ∧
        U s ⊆ {q | 0 < T'.offWeight D q} \ {q₀} ∧ A s ⊆ U s ∧
        ∃ p ∈ A s, Nonempty (↥(U s \ A s) ≃ₜ ↥(U s \ {p}))) ∧
      {s ∈ T.complex.faces | ¬s ⊆ C}.PairwiseDisjoint U

/-- Parts holding the zeros off a subcomplex of the mixtures of the singular field of a
triangulation with that of a subdivision along flags, and of minus the first with the second
below a cut-off, and a width within which the cut-off is zero and neither mixture meets the
scaling field in a zero. -/
structure IsShiftRegions (F : Fin T'.numVertices → Finset (Fin T.numVertices))
    (A B : Finset (Fin T.numVertices) → Set M) (θ : ℝ) (χ : C(M, ℝ)) (ε : ℝ) : Prop where
  linear : T.IsFlagSubdivision T' F
  pos : 0 < ε
  margin_pos : 0 < θ
  parts : T.IsShiftParts T' C (Finset.univ.filter fun v => ¬F v ⊆ C) ε A
  hybridParts : T.IsShiftParts T' C (Finset.univ.filter fun v => ¬F v ⊆ C) ε B
  cutOff_mem : ∀ q, χ q ∈ Icc (0 : ℝ) 1
  cutOff_eq_zero : ∀ q,
    T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q < ε → χ q = 0
  cutOff_eq_one : ∀ q,
    (∃ j ∉ C, ∀ i, (T.homeo.symm q).1 i ≤ (T.homeo.symm q).1 j + θ) → χ q = 1
  zero_mem : ∀ q, 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q →
    ∀ a ∈ Icc (0 : ℝ) 1, T.mixField T' (fun v => simplexBarycentre (F v)) 1 a q = 0 →
      ∃ s ∈ T.complex.faces, ¬s ⊆ C ∧ (∀ i, i ∈ s ↔ (T.homeo.symm q).1 i ≠ 0) ∧ q ∈ A s
  hybrid_zero_mem : ∀ q, 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q →
    ∀ t ∈ Icc (0 : ℝ) 1,
      T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (t * χ q) q = 0 →
      ∃ s ∈ T.complex.faces, ¬s ⊆ C ∧
        (∀ i, i ∈ s ↔ ∀ j, (T.homeo.symm q).1 j ≤ (T.homeo.symm q).1 i) ∧ q ∈ B s
  segment_ne_zero : ∀ q, 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q →
    T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q < ε →
    ∀ a ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • T'.pushField (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) q +
        s • T.mixField T' (fun v => simplexBarycentre (F v)) 1 a q ≠ 0

variable {T T' C} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

/-- A subdivision along flags has parts, a cut-off and a width for the collar shift. -/
theorem IsFlagSubdivision.exists_isShiftRegions [CompactSpace M] (h : T.IsFlagSubdivision T' F)
    (C : Finset (Fin T.numVertices)) :
    ∃ (A B : Finset (Fin T.numVertices) → Set M) (θ : ℝ) (χ : C(M, ℝ)) (ε : ℝ),
      T.IsShiftRegions T' C F A B θ χ ε := by
  classical
  set D := Finset.univ.filter fun v => ¬F v ⊆ C
  set p : Fin T'.numVertices → Fin T.numVertices → ℝ := fun v => simplexBarycentre (F v)
  have hord : ∀ s' ∈ T'.complex.faces, ∀ i j,
      (∀ v ∈ s', p v i ≤ p v j) ∨ ∀ v ∈ s', p v j ≤ p v i := fun s' hs' i j =>
    simplexBarycentre_le_or_le F (h.chain s' hs') i j
  obtain ⟨U₁, A, hUA, hdisA, hzA⟩ :=
    T.exists_regions_mixField T' (by norm_num) p h.exists_linear
  obtain ⟨U₂, B, θ, χ, hθ, hθN, hχI, hχ0, hχ1, hUB, hdisB, hzB⟩ :=
    T.exists_regions_hybrid T' (by norm_num) p h.exists_linear hord C
  obtain ⟨εs, hεs, hseg⟩ := h.exists_segment_scale_mixField_ne_zero C
  have hstar : ∀ {s}, ¬s ⊆ C → ∀ q ∈ T.barycentreStar s, 0 < T'.offWeight D q := fun hsC q hq =>
    (h.offWeight_pos_iff C q).2 (T.exists_notMem_ne_zero_of_mem_barycentreStar hsC hq)
  let J := Finset.univ.filter fun s => s ∈ T.complex.faces ∧ ¬s ⊆ C
  have hJ : ∀ {s}, s ∈ J ↔ s ∈ T.complex.faces ∧ ¬s ⊆ C := by simp [J]
  have hK : IsCompact (⋃ s ∈ J, A s ∪ B s) := J.finite_toSet.isCompact_biUnion fun s hs =>
    (hUA s (hJ.1 hs).1).2.2.1.union (hUB s (hJ.1 hs).1).2.2.1
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le' (continuous_offWeight D).continuousOn (a := 0)
    fun q hq => by
      obtain ⟨s, hs, hq⟩ := mem_iUnion₂.1 hq
      obtain ⟨hsf, hsC⟩ := hJ.1 hs
      exact hstar hsC q (hq.elim
        (fun hq => (hUA s hsf).2.2.2.2.2.2.2.1 ((hUA s hsf).2.2.2.1 hq))
        fun hq => (hUB s hsf).2.2.2.2.2.2.2.1 ((hUB s hsf).2.2.2.1 hq))
  set ε := min (min εs δ) (1 / (2 * T.numVertices))
  have hN : (0 : ℝ) < T.numVertices := by
    obtain ⟨i, -⟩ := T.exists_inv_numVertices_le (Classical.arbitrary M)
    exact_mod_cast Fin.pos i
  have hεK : ∀ s ∈ T.complex.faces, ¬s ⊆ C → ∀ q ∈ A s ∪ B s, ε ≤ T'.offWeight D q :=
    fun s hs hsC q hq => ((min_le_left _ _).trans (min_le_right _ _)).trans
      (hδK q (mem_biUnion (hJ.2 ⟨hs, hsC⟩) hq))
  have hparts : ∀ (U A : Finset (Fin T.numVertices) → Set M),
      (∀ s ∈ T.complex.faces, IsOpen (U s) ∧ ContractibleSpace (U s) ∧ IsCompact (A s) ∧
        A s ⊆ U s ∧ IsPreconnected (U s \ A s) ∧
        (∃ p ∈ A s, Nonempty (↥(U s \ A s) ≃ₜ ↥(U s \ {p}))) ∧
        (∀ x y : geometricRealization T.complex, T.homeo x ∈ A s → ∀ t ∈ Icc (0 : ℝ) 1,
          (y : Fin T.numVertices → ℝ) = t • simplexBarycentre s + (1 - t) • x.1 →
            T.homeo y ∈ A s) ∧ U s ⊆ T.barycentreStar s ∧
        ∀ q ∉ A s, ∃ U' ⊆ U s, IsOpen U' ∧ ContractibleSpace U' ∧ A s ⊆ U' ∧ q ∉ U' ∧
          ∃ p ∈ A s, Nonempty (↥(U' \ A s) ≃ₜ ↥(U' \ {p}))) →
      T.complex.faces.PairwiseDisjoint U →
      (∀ s ∈ T.complex.faces, ¬s ⊆ C → ∀ q ∈ A s, ε ≤ T'.offWeight D q) →
      T.IsShiftParts T' C D ε A := fun U A hU hdis hA => by
    refine ⟨fun s hs _ => (hU s hs).2.2.1,
      fun s hs _ => (hU s hs).2.2.2.1.trans (hU s hs).2.2.2.2.2.2.2.1, hA,
      fun s hs _ => (hU s hs).2.2.2.2.2.2.1,
      fun s hs r hr hne => (hdis hs hr hne).mono (hU s hs).2.2.2.1 (hU r hr).2.2.2.1,
      fun q₀ hq₀ => ?_⟩
    choose V hVU hVo hVc hAV hqV hVp using fun s : {s // s ∈ J} =>
      (hU s (hJ.1 s.2).1).2.2.2.2.2.2.2.2 q₀ (hq₀ s (hJ.1 s.2).1 (hJ.1 s.2).2)
    obtain ⟨W, hW⟩ : ∃ W : Finset (Fin T.numVertices) → Set M,
        ∀ s (hs : s ∈ J), W s = V ⟨s, hs⟩ :=
      ⟨fun s => if hs : s ∈ J then V ⟨s, hs⟩ else ∅, fun s hs => dif_pos hs⟩
    refine ⟨W, fun s hs hsC => ?_, fun s hs r hr hne => ?_⟩
    · rw [hW s (hJ.2 ⟨hs, hsC⟩)]
      have hs' : s ∈ J := hJ.2 ⟨hs, hsC⟩
      exact ⟨hVo _, hVc _, fun q hq => ⟨hstar hsC q ((hU s hs).2.2.2.2.2.2.2.1 (hVU _ hq)),
        fun e' => hqV _ (e' ▸ hq)⟩, hAV ⟨s, hs'⟩, hVp ⟨s, hs'⟩⟩
    · rw [Function.onFun, hW s (hJ.2 hs), hW r (hJ.2 hr)]
      exact (hdis hs.1 hr.1 hne).mono (hVU _) (hVU _)
  refine ⟨A, B, θ, χ, ε, h, lt_min (lt_min hεs hδ) (by positivity), hθ,
    hparts U₁ A hUA hdisA fun s hs hsC q hq => hεK s hs hsC q (Or.inl hq),
    hparts U₂ B hUB hdisB fun s hs hsC q hq => hεK s hs hsC q (Or.inr hq),
    hχI, fun q hq => ?_, fun q hq => T.homeo.apply_symm_apply q ▸ hχ1 _ hq,
    fun q hq a ha h0 => ?_, fun q hq t ht h0 => ?_,
    fun q hq hqε => hseg q hq (hqε.trans_le ((min_le_left _ _).trans (min_le_left _ _)))⟩
  · obtain ⟨i, hi⟩ := T.exists_inv_numVertices_le q
    rw [← T.homeo.apply_symm_apply q]
    refine hχ0 _ fun j hj => ⟨i, ?_⟩
    have h1 : 1 / (2 * (T.numVertices : ℝ)) + 2 * (1 / (4 * T.numVertices)) =
        1 / T.numVertices := by field_simp; ring
    linarith [h.le_offWeight C q hj, hq.trans_le (min_le_right _ _)]
  · obtain ⟨s, hs, hsupp, hqA⟩ := hzA q a ha h0
    obtain ⟨i, hiC, hi⟩ := (h.offWeight_pos_iff C q).1 hq
    exact ⟨s, hs, fun hsC => hiC (hsC ((hsupp i).2 hi)), hsupp, hqA⟩
  · obtain ⟨i, hiC, hi⟩ := (h.offWeight_pos_iff C q).1 hq
    have := (hzB (T.homeo.symm q) t ht (by rwa [T.homeo.apply_symm_apply])).resolve_left
      fun h' => hi (h' i hiC)
    rwa [T.homeo.apply_symm_apply] at this

namespace IsShiftRegions

variable {A B : Finset (Fin T.numVertices) → Set M} {θ : ℝ} {χ : C(M, ℝ)} {ε : ℝ}
  (hR : T.IsShiftRegions T' C F A B θ χ ε)

include hR in
omit [T2Space M] in
/-- A point of weight below the width is in none of the parts. -/
theorem notMem_of_offWeight_lt {q : M}
    (hq : T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q < ε)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) (hsC : ¬s ⊆ C) :
    q ∉ A s ∪ B s := fun h =>
  hq.not_ge (h.elim (hR.parts.le_offWeight s hs hsC q) (hR.hybridParts.le_offWeight s hs hsC q))

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
    (hτ : L.IsOpenTubeFamily τ)
  (hs : ∀ i, tubeSign (τ i) ≠ 0) {f : (EuclideanSpace ℝ (Fin 3)) → M}
  {D : Finset (Fin T'.numVertices)} (hD : D = Finset.univ.filter fun v => ¬F v ⊆ C)
  (hf : ∀ x ∈ L.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
  (hinj : InjOn f L.complement) {q₀ : M}
  (hq₀ : ∀ s ∈ T.complex.faces, ¬s ⊆ C → q₀ ∉ A s ∪ B s)
  (hcore : f '' L.complement = {q | 0 < T'.offWeight D q} \ {q₀})
  {e : ℝ} (he : 0 < e) (he4 : 4 * e ≤ ε) {b R : ∀ q : M, TangentSpace (𝓡 3) q}
  (hb : ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M))
    {q | 0 < T'.offWeight D q})
  (hR' : ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
    {q | 0 < T'.offWeight D q})
  (hbR : ∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
    (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0)
  (hcollar : ∀ x ∈ thinCollar τ (3 / 4), T'.offWeight D (f x) ≤ e)
  (hcol : EqOn (pullVector f b) (collarField τ) (thinCollar τ (3 / 4)))
  {P₀ P₁ Q : Finset (EuclideanSpace ℝ (Fin 3))}
  (hP₀ : IsSingularField L.complement
    (pullVector f (T'.coreShift D e b R T.stiefelField)) P₀)
  (hP₀Q : P₀ ⊆ Q) (hP₁Q : P₁ ⊆ Q)
  {S cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2} (hS : S ∈ chainsWithin (L.complement \ ↑Q) 2)
  (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin (thinCollar τ (1 / 4)) 1)
  (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
  (hcbS : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush (collarField τ) 1
      (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S))
  {η ζ : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
  (hη : η ∈ chainsOf fun σ : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => ∀ t, σ t ∉ thinCollar
      τ (1 / 4))
  (hη₀ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 η = ∑ x ∈ P₀,
    fieldIndex (pullVector f (T'.coreShift D e b R T.stiefelField)) x • pointChain x)

include hR hD hτ hs hf hinj hq₀ hcore he he4 hb hR' hbR hcollar hcol hP₀ hP₀Q hP₁Q hS hSK hcb hcbS
  hη hη₀

/-- Shifted to the collar, the singular field of the subdivision has the invariant of that of the
triangulation, for chains of the indices that differ within the parts. -/
theorem fieldInvariant_coreShift_eq
    (hQ : ∀ x ∈ Q, ∃ s ∈ T.complex.faces, ¬s ⊆ C ∧ f x ∈ A s)
    (hP₁ : IsSingularField L.complement
      (pullVector f (T'.coreShift D e b R T'.stiefelField)) P₁)
    (hζ : ζ ∈ chainsOf fun σ : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => σ
        (stdSimplex.vertex 0) ∈ Q ∧
      σ (stdSimplex.vertex 1) ∈ Q ∧
      ∀ t, ∃ s ∈ T.complex.faces, ¬s ⊆ C ∧ σ t ∈ L.complement ∧ f (σ t) ∈ A s)
    (hζ₁ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (η + ζ) = ∑ x ∈ P₁,
      fieldIndex (pullVector f (T'.coreShift D e b R T'.stiefelField)) x • pointChain x) :
    fieldInvariant (pullVector f (T'.coreShift D e b R T'.stiefelField)) S cb (η + ζ) =
      fieldInvariant (pullVector f (T'.coreShift D e b R T.stiefelField)) S cb η := by
  subst hD
  classical
  obtain ⟨U, hU, hdis⟩ := hR.parts.exists_regions q₀ fun s hs hsC h => hq₀ s hs hsC (Or.inl h)
  let I := Finset.univ.filter fun s => s ∈ T.complex.faces ∧ ¬s ⊆ C
  have hI : ∀ {s}, s ∈ I ↔ s ∈ T.complex.faces ∧ ¬s ⊆ C := by simp [I]
  obtain ⟨hc, h0, h1, -⟩ := T.mixField_spec T' _ hR.linear.exists_linear 1
  set p := fun v => simplexBarycentre (F v)
  have e0 : T.mixField T' p 1 0 = T.stiefelField := funext fun q => by rw [h0, one_smul]
  have e1 : T.mixField T' p 1 1 = T'.stiefelField := funext h1
  have key := hτ.fieldInvariant_coreShift_eq_of_family hs hf hinj
    (T' := T') (D := Finset.univ.filter fun v => ¬F v ⊆ C)
    (fun x hx => (hcore.subset (mem_image_of_mem f hx)).1) (I := I) (U := U) (A := A)
    (fun s hs => ⟨(hU s (hI.1 hs).1 (hI.1 hs).2).1, (hU s (hI.1 hs).1 (hI.1 hs).2).2.1,
      hcore ▸ (hU s (hI.1 hs).1 (hI.1 hs).2).2.2.1, hR.parts.isCompact s (hI.1 hs).1 (hI.1 hs).2,
      (hU s (hI.1 hs).1 (hI.1 hs).2).2.2.2⟩)
    (fun s hs r hr hne => hdis (hI.1 hs) (hI.1 hr) hne) he
    (fun s hs q hq => he4.trans (hR.parts.le_offWeight s (hI.1 hs).1 (hI.1 hs).2 q hq))
    (G := T.mixField T' p 1) hc
    (fun t ht q hq hz => by
      obtain ⟨s, hs, hsC, -, hqA⟩ := hR.zero_mem q (by linarith) t ht hz
      exact ⟨s, hI.2 ⟨hs, hsC⟩, hqA⟩)
    hb hR' hbR
    (fun t ht q hq hq4 s hs => hR.segment_ne_zero q hq (hq4.trans_le he4) t ht s hs)
    hcollar hcol (by rw [e0]; exact hP₀) (by rw [e1]; exact hP₁) hP₀Q hP₁Q
    (fun x hx => by
      obtain ⟨s, hs, hsC, hA⟩ := hQ x hx
      exact ⟨s, hI.2 ⟨hs, hsC⟩, hA⟩)
    hS hSK hcb hcbS hη (chainsOf_le (fun σ hσ => toChain_mem_chainsOf ⟨hσ.1, hσ.2.1, fun t => by
      obtain ⟨s, hs, hsC, hz, hA⟩ := hσ.2.2 t
      exact ⟨s, hI.2 ⟨hs, hsC⟩, hz, hA⟩⟩) hζ)
    (by rw [e0]; exact hη₀) (by rw [e1]; exact hζ₁)
  rwa [e0, e1] at key

/-- Turned to their opposites, the shifts of the singular field of the triangulation and of minus
its hybrid with that of the subdivision have the same invariant. -/
theorem fieldInvariant_turned_coreShift_eq
    (hQ : ∀ x ∈ Q, ∃ s ∈ T.complex.faces, ¬s ⊆ C ∧ f x ∈ B s)
    (hP₁ : IsSingularField L.complement (pullVector f (T'.coreShift D e b R fun q =>
      -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q)) P₁)
    (hζ : ζ ∈ chainsOf fun σ : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => σ
        (stdSimplex.vertex 0) ∈ Q ∧
      σ (stdSimplex.vertex 1) ∈ Q ∧
      ∀ t, ∃ s ∈ T.complex.faces, ¬s ⊆ C ∧ σ t ∈ L.complement ∧ f (σ t) ∈ B s)
    (hζ₁ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (η - ζ) = ∑ x ∈ P₁,
      fieldIndex (pullVector f (T'.coreShift D e b R fun q =>
        -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q)) x • pointChain x) :
    fieldInvariant (FieldDegree.turnedField (pullVector f (T'.coreShift D e b R fun q =>
        -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q))
        (collarRadial τ) (turnWeight τ)) S cb (-η + ζ) =
      fieldInvariant (FieldDegree.turnedField
        (pullVector f (T'.coreShift D e b R T.stiefelField))
        (collarRadial τ) (turnWeight τ)) S cb (-η) := by
  subst hD
  classical
  obtain ⟨U, hU, hdis⟩ :=
    hR.hybridParts.exists_regions q₀ fun s hs hsC h => hq₀ s hs hsC (Or.inr h)
  let I := Finset.univ.filter fun s => s ∈ T.complex.faces ∧ ¬s ⊆ C
  have hI : ∀ {s}, s ∈ I ↔ s ∈ T.complex.faces ∧ ¬s ⊆ C := by simp [I]
  obtain ⟨-, h0, -, -⟩ := T.mixField_spec T' _ hR.linear.exists_linear 1
  obtain ⟨hc', h0', -, -⟩ := T.mixField_spec T' _ hR.linear.exists_linear (-1)
  set p := fun v => simplexBarycentre (F v)
  let G : ℝ → ∀ q : M, TangentSpace (𝓡 3) q := fun t q => -T.mixField T' p (-1) (t * χ q) q
  have e0 : G 0 = T.stiefelField := funext fun q => by simp [G, h0']
  have e1 : G 1 = fun q => -T.mixField T' p (-1) (χ q) q := funext fun q => by simp [G]
  have hG : Continuous fun z : ℝ × M => (⟨z.2, G z.1 z.2⟩ : TangentBundle (𝓡 3) M) := by
    refine (NonsingularVectorField.continuous_smul_family (c := fun _ => (-1 : ℝ))
      (hc'.comp (by fun_prop : Continuous fun z : ℝ × M => (z.1 * χ z.2, z.2)))
      continuous_const).congr fun z => ?_
    simp [G]
  have key := hτ.fieldInvariant_turned_coreShift_eq_of_family hs hf hinj
    (T' := T') (D := Finset.univ.filter fun v => ¬F v ⊆ C)
    (fun x hx => (hcore.subset (mem_image_of_mem f hx)).1) (I := I) (U := U) (A := B)
    (fun s hs => ⟨(hU s (hI.1 hs).1 (hI.1 hs).2).1, (hU s (hI.1 hs).1 (hI.1 hs).2).2.1,
      hcore ▸ (hU s (hI.1 hs).1 (hI.1 hs).2).2.2.1,
      hR.hybridParts.isCompact s (hI.1 hs).1 (hI.1 hs).2,
      (hU s (hI.1 hs).1 (hI.1 hs).2).2.2.2⟩)
    (fun s hs r hr hne => hdis (hI.1 hs) (hI.1 hr) hne) he
    (fun s hs q hq => he4.trans (hR.hybridParts.le_offWeight s (hI.1 hs).1 (hI.1 hs).2 q hq)) hG
    (fun t ht q hq hz => by
      obtain ⟨s, hs, hsC, -, hqA⟩ :=
        hR.hybrid_zero_mem q (by linarith) t ht (neg_eq_zero.1 hz)
      exact ⟨s, hI.2 ⟨hs, hsC⟩, hqA⟩)
    hb hR' hbR
    (fun t _ q hq hq4 s hs => by
      have := hR.segment_ne_zero q hq (hq4.trans_le he4) 0 (left_mem_Icc.2 zero_le_one) s hs
      rw [h0, one_smul] at this
      simpa [G, hR.cutOff_eq_zero q (hq4.trans_le he4), h0'] using this)
    hcollar hcol (by rw [e0]; exact hP₀) (by rw [e1]; exact hP₁) hP₀Q hP₁Q
    (fun x hx => by
      obtain ⟨s, hs, hsC, hA⟩ := hQ x hx
      exact ⟨s, hI.2 ⟨hs, hsC⟩, hA⟩)
    hS hSK hcb hcbS hη (chainsOf_le (fun σ hσ => toChain_mem_chainsOf ⟨hσ.1, hσ.2.1, fun t => by
      obtain ⟨s, hs, hsC, hz, hA⟩ := hσ.2.2 t
      exact ⟨s, hI.2 ⟨hs, hsC⟩, hz, hA⟩⟩) hζ)
    (by rw [e0]; exact hη₀) (by rw [e1]; exact hζ₁)
  rwa [e0, e1] at key

end IsShiftRegions

end SmoothTriangulation

end Canon

end
