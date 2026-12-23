/-
From the complexes of closed braids to the state sums of knots.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Proofs.Limit
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Triangulation
import Canon.Lemmas.Braid.ClosedBraid.FixedStrand
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.SpineCalculus.AmbientOrientation
import Canon.Lemmas.SpineCalculus.TameKnot
import Canon.Lemmas.TopManifold.Closed
import Canon.QuantumHyperbolic.StateSum.Proofs.Invariance
import Canon.QuantumHyperbolic.StateSum.Proofs.Transport.Positivity
import Canon.QuantumHyperbolic.StateSum.Proofs.UnknotValue

/-!
# Knots as closed braids

Every knot of the 3-sphere is isotopic to a closed braid, and the end of the isotopy carries
D-triangulations to D-triangulations with the same state sum.  As the `N`-th power of the state
sum depends on the knot only, it is that of Kashaev's invariant over `N ^ 2` as soon as it is, for
each closed braid, that of the contraction of its complex at every small distance of the poles.

## Main results

* `QuantumHyperbolic.BraidComplex.exists_dTriangulation_of_glued`: the triangulation of a closed
  braid from a model of its complex in the sphere.
* `QuantumHyperbolic.BraidComplex.exists_eq_root_mul_ofLink`: the statement for all knots from
  that fact.
-/

noncomputable section

open Filter SpineCalculus SpineCalculus.DoubledSphere
open scoped Manifold Topology unitInterval

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- Equal powers differ by a root of unity. -/
theorem exists_root_mul_of_pow_eq {N : ℕ} (hN : N ≠ 0) {a b : ℂ} (h : a ^ N = b ^ N) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ a = ξ * b := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_pow hN, pow_eq_zero_iff hN] at h
    exact ⟨1, one_pow N, by simp [h]⟩
  · exact ⟨a / b, by rw [div_pow, h, div_self (pow_ne_zero _ hb)], (div_mul_cancel₀ a hb).symm⟩

/-- An isotopy of knots of the sphere ends in a homeomorphism that keeps every orientation. -/
theorem exists_homeomorph_of_isotopicB {K K' : Knot.Link (𝓡 3) S3 1} (h : K.IsotopicB K') :
    ∃ f : S3 ≃ₜ S3, f '' K.carrier = K'.carrier ∧
      ∀ μ : TopManifold.ROrientation ℤ 3 S3, IsOrientationPreserving μ μ f := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ, -, hφ0, hφ1⟩ := h.exists_homeomorph_family_sphere
  refine ⟨φ 1, Knot.Link.image_carrier_eq_of_forall hφ1, fun μ x => ?_⟩
  exact rOrientation_map_of_isotopy μ
    ⟨fun p => φ (p.2 : ℝ) p.1, hφ.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      continuous_fst)⟩
    (fun s => (φ (s : ℝ)).isHomeomorph) hφ0 (φ 1) (fun _ => rfl) x

/-- A D-triangulation with trivial character moves along a homeomorphism of the sphere. -/
theorem exists_dTriangulation_image {μ : TopManifold.ROrientation ℤ 3 S3} {L L' : Set S3}
    (f : S3 ≃ₜ S3) (hL : f '' L = L') (hμ : IsOrientationPreserving μ μ f) {x₀ : S3}
    (T : DTriangulation S3 L (1 : FundamentalGroup S3 (f.symm x₀) →* PSL2)) (N : ℕ) [NeZero N] :
    ∃ T' : DTriangulation S3 L' (1 : FundamentalGroup S3 x₀ →* PSL2),
      stateSum T' N μ = stateSum T N μ := by
  let η := Path.Homotopic.Quotient.refl (f.symm x₀)
  have hρ : ∀ ℓ, (1 : FundamentalGroup S3 x₀ →* PSL2) (FundamentalGroup.fromPath ℓ) =
      1 * (1 : FundamentalGroup S3 (f.symm x₀) →* PSL2)
        (FundamentalGroup.fromPath (pullbackLoop f η ℓ)) * 1⁻¹ := fun ℓ => by simp
  exact ⟨imageDTriangulation T f hL η 1 hρ,
    stateSum_imageDTriangulation T f hL η 1 hρ hμ N⟩

/-- A closed braid has a D-triangulation with the contraction of its complex as state sum, when
the complex is glued onto the sphere with the signs `isPos` and a homeomorphism of the sphere that
keeps the orientation carries its link to the braid. -/
theorem exists_dTriangulation_of_glued (hn : 2 ≤ n)
    (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) {N : ℕ} [NeZero N] (hN : Odd N)
    {μ : TopManifold.ROrientation ℤ 3 S3} {L : Set S3}
    (φ : TuraevViro.GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ S3) (f : S3 ≃ₜ S3)
    (hf : f '' linkSet w φ = L) (hμ : IsOrientationPreserving μ μ f) (x₀ : S3) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1)
    (hpos : ∀ t : Tet w, IsPositive
      (dTriangulation w φ hn hgen (isGeneric_degenerating h0 h1) (f.symm x₀)) μ t ↔
        isPos w t = true) :
    ∃ T : DTriangulation S3 L (1 : FundamentalGroup S3 x₀ →* PSL2),
      stateSum T N μ = value w N (degenerating ε) := by
  obtain ⟨T, hT⟩ := exists_dTriangulation_image f hf hμ
    (dTriangulation w φ hn hgen (isGeneric_degenerating h0 h1) (f.symm x₀)) N
  exact ⟨T, hT.trans (stateSum_dTriangulation w φ hn hgen _ _ N hN μ hpos)⟩

/-- The `N`-th power of the state sum of a knot for the trivial character does not depend on the
D-triangulation. -/
theorem pow_stateSum_knot_eq {N : ℕ} [NeZero N] (hN : Odd N)
    (μ : TopManifold.ROrientation ℤ 3 S3) (K : Knot.Link (𝓡 3) S3 1) {x₀ : S3}
    (T T' : DTriangulation S3 K.carrier (1 : FundamentalGroup S3 x₀ →* PSL2)) :
    stateSum T' N μ ^ N = stateSum T N μ ^ N := by
  have : ConnectedSpace S3 := Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨τ⟩ := Knot.Tube.nonempty_sphere K
  exact pow_stateSum_eq_of_trivial (TopManifold.isClosedManifold_sphere 3) μ
    (isTameLink_of_isTube (Manifold3.isTube_tubeSolidTorus τ)) (nonempty_carrier K) T T' N hN

/-- **The state sum of a knot from those of closed braids.** If each closed braid with two
crossings of the first two strands has, for all small `ε`, a D-triangulation with the `N`-th power
of the state sum that of the contraction, then every knot has one, and the `N`-th power of `N ^ 2`
times the state sum is that of Kashaev's invariant. -/
theorem exists_eq_root_mul_ofLink {N : ℕ} [NeZero N] (hN : Odd N)
    (μ : TopManifold.ROrientation ℤ 3 S3)
    (hC : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool))
      (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1), 2 ≤ n → Braid.IsClosedBraid w L →
      (∃ c c' : Fin w.length, c ≠ c' ∧ gen w c = 0 ∧ gen w c' = 0) →
      ∀ (x₀ : S3) (ε : ℝ), 0 < ε → ε < 1 →
        ∃ T : DTriangulation S3 L.toSphere.carrier (1 : FundamentalGroup S3 x₀ →* PSL2),
          stateSum T N μ ^ N = value w N (degenerating ε) ^ N)
    (K : Knot.Link (𝓡 3) S3 1) (x₀ : S3) :
    Nonempty (DTriangulation S3 K.carrier (1 : FundamentalGroup S3 x₀ →* PSL2)) ∧
      ∀ T : DTriangulation S3 K.carrier (1 : FundamentalGroup S3 x₀ →* PSL2),
        ∃ ξ : ℂ, ξ ^ N = 1 ∧ (N : ℂ) ^ 2 * stateSum T N μ = ξ * Kashaev.ofLink K N ∧
          ((N : ℂ) ^ 2 * stateSum T N μ) ^ N = Kashaev.ofLink K N ^ N := by
  suffices h : ∃ T : DTriangulation S3 K.carrier (1 : FundamentalGroup S3 x₀ →* PSL2),
      ((N : ℂ) ^ 2 * stateSum T N μ) ^ N = Kashaev.ofLink K N ^ N by
    obtain ⟨T, hT⟩ := h
    refine ⟨⟨T⟩, fun T' => ?_⟩
    have h' : ((N : ℂ) ^ 2 * stateSum T' N μ) ^ N = Kashaev.ofLink K N ^ N := by
      rw [← hT, mul_pow, mul_pow, pow_stateSum_knot_eq hN μ K T T']
    obtain ⟨ξ, hξ, hξ'⟩ := exists_root_mul_of_pow_eq (NeZero.ne N) h'
    exact ⟨ξ, hξ, hξ', h'⟩
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  obtain ⟨s, w₀, hw₀⟩ := ColoredJones.exists_isClosure_mk k
  obtain ⟨w, L, hw, hL, hLk⟩ := hw₀
  have hcl : Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) L :=
    ⟨w, L, rfl, hL, Knot.Link.IsotopicB.refl _⟩
  have hiso : L.toSphere.IsotopicB K := hLk.toSphere.trans hk.symm
  rw [Kashaev.ofLink_eq_invariant hcl hiso N]
  rcases Nat.lt_or_ge s 2 with hs | hs
  · obtain rfl : s = 1 := by have := ColoredJones.one_le_of_isClosure hcl; omega
    obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => x.1.elim0
    obtain ⟨g, hg⟩ := hL
    have hu : L.IsotopicB Knot.unknot := by
      have := hg.isotopicB_unknot_of_strandPerm_eq (Function.Embedding.refl _) (Subsingleton.elim _ _)
      rwa [show L.sublink (Function.Embedding.refl _) = L from Knot.Link.ext fun i t => rfl] at this
    obtain ⟨f', hf', hμ'⟩ := exists_homeomorph_of_isotopicB (hu.symm.toSphere.trans hiso)
    obtain ⟨T, hT⟩ := exists_dTriangulation_unknot_stateSum μ (f'.symm x₀) N hN
    obtain ⟨T', hT'⟩ := exists_dTriangulation_image f' hf' (hμ' μ) T N
    refine ⟨T', ?_⟩
    rw [hT', hT, ← Kashaev.ofLink_eq_invariant hcl hu.toSphere N, ofLink_unknot_eq_one]
    have : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
    rw [mul_one_div_cancel this, one_pow]
  · -- a pair of inverse letters gives two crossings of the first two strands
    set i : Fin (s - 1) := ⟨0, by omega⟩
    set v := w ++ [(i, true), (i, false)]
    have hv : Braid.BraidGroup.mk s (FreeGroup.mk w) = Braid.BraidGroup.mk s (FreeGroup.mk v) := by
      refine congrArg _ (Quot.sound ?_).symm
      simpa [v] using FreeGroup.Red.Step.not (L₁ := w) (L₂ := []) (x := i) (b := true)
    obtain ⟨L', hL', hLL'⟩ := Braid.IsClosedBraid.exists_isotopic_of_mk_eq hv hL
    have hcl' : Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk v)) L' :=
      ⟨v, L', rfl, hL', Knot.Link.IsotopicB.refl _⟩
    have hiso' : L'.toSphere.IsotopicB K := hLL'.symm.toSphere.trans hiso
    rw [← Kashaev.ofLink_eq_invariant hcl hiso N, Kashaev.ofLink_eq_invariant hcl' hiso' N]
    obtain ⟨f, hf, hμ⟩ := exists_homeomorph_of_isotopicB hiso'
    have hl : w.length + 1 < v.length := by simp [v]
    have h2 : ∃ c c' : Fin v.length, c ≠ c' ∧ gen v c = 0 ∧ gen v c' = 0 :=
      ⟨⟨w.length, by omega⟩, ⟨w.length + 1, hl⟩, by simp, by simp [gen, v, i],
        by simp [gen, v, i]⟩
    choose T hT using fun ε : Set.Ioo (0 : ℝ) 1 =>
      hC s v L' hs hL' h2 (f.symm x₀) ε.1 ε.2.1 ε.2.2
    let ε₀ : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨T', hT'⟩ := exists_dTriangulation_image f hf (hμ μ) (T ε₀) N
    refine ⟨T', ?_⟩
    rw [hT']
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (tendsto_pow_value hN hs v hcl')
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    rw [mul_pow, mul_pow, ← hT ⟨ε, hε⟩, pow_stateSum_knot_eq hN μ L'.toSphere (T ε₀) (T ⟨ε, hε⟩)]

end QuantumHyperbolic.BraidComplex

end
