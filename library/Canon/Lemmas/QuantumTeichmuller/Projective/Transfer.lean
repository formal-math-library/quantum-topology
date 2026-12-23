import Canon.Lemmas.FareySet.EndCountKernel
import Canon.Lemmas.QuantumTeichmuller.Projective.CentralCharacter
import Canon.Lemmas.QuantumTeichmuller.Projective.Intertwiners
import Canon.QuantumTeichmuller.MappingClassOperator

/-!
# Representations with central character as irreducible Weyl systems

Without self-folded triangle a representation `V_{λ,T}` is an irreducible Weyl system of the form
of the adjacency matrix with the character `λ` on the radical, and conversely; a monomial
intertwiner is an intertwiner along the monomial map.  Nothing is asked of the surface, which may
have boundary arcs.

## Main results

* `FareySet.IdealTriangulation.formRadical_le_span`: the radical is spanned by combinations of the
  numbers of ends at the punctures and marked points.
* `FareySet.IdealTriangulation.IsHeisenbergRepresentation.map_endCount`: the character at a
  puncture.
* `FareySet.IdealTriangulation.IsHeisenbergRepresentation.isCharacterSystem`,
  `QuantumTeichmuller.IsCharacterSystem.isHeisenbergRepresentation`: the two directions.
* `FareySet.IdealTriangulation.isMonomialIntertwiner_iff`: monomial intertwiners.
-/

open QuantumTeichmuller Cluster WeylSystem

noncomputable section

namespace WeylSystem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H H' : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {ω ω' : LinearMap.BilinForm ℝ (ι → ℝ)} {W : (ι → ℝ) → H →L[ℂ] H}
  {W' : (ι → ℝ) → H' →L[ℂ] H'}

omit [Fintype ι] [DecidableEq ι] in
/-- The operator of a sum. -/
theorem apply_add (hW : WeylSystem ω W) (a b : ι → ℝ) (x : H) :
    W (a + b) x = Complex.exp ((ω a b / 2 : ℝ) * Complex.I) • W a (W b x) := by
  have e := DFunLike.congr_fun (hW.map_mul a b) x
  simp only [mul_apply_eq_comp, smul_apply] at e
  rw [e, smul_smul, ← Complex.exp_add]
  push_cast
  ring_nf
  simp

/-- An operator that intertwines the generators of the coordinates along a map that carries the
forms intertwines the systems. -/
theorem intertwines_of_generators (hW : WeylSystem ω W) (hW' : WeylSystem ω' W')
    {L : (ι → ℝ) →ₗ[ℝ] ι → ℝ} (hform : ∀ u v, ω (L u) (L v) = ω' u v) {K : H' →L[ℂ] H}
    (h : ∀ i (t : ℝ) x, K (W' (t • Pi.single i 1) x) = W (t • L (Pi.single i 1)) (K x)) :
    Intertwines W' W L K := by
  intro v
  have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine Finset.sum_induction _ (fun v => ∀ x, K (W' v x) = W (L v) (K x)) ?_ ?_ ?_
  · intro a b ha hb x
    rw [hW'.apply_add, _root_.map_add L, hW.apply_add, hform, _root_.map_smul, ha, hb]
  · intro x
    simp [hW.map_zero, hW'.map_zero]
  · intro i _ x
    rw [_root_.map_smul]
    exact h i (v i) x

end WeylSystem

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]
  {T : IdealTriangulation G p cusp ι}
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H'] {ħ : ℝ} {lam : C → ℝ} {θ : (ι → ℝ) →ₗ[ℝ] ℝ}
  {W : (ι → ℝ) → H →L[ℂ] H}

/-- The radical lies in the span of the vectors of numbers of ends at the punctures and marked
points. -/
theorem formRadical_le_span (hT : T.IsNondegenerate) :
    formRadical T.signedAdjacency ≤
      Submodule.span ℝ (Set.range fun (d : C) e => (T.cuspEndCount d e : ℝ)) := by
  have := T.finite_quotient_orbitRel
  have := Fintype.ofFinite (Quotient (MulAction.orbitRel G C))
  intro w hw
  obtain ⟨r, hr, h⟩ := exists_add_of_sum_adjacency_mul (T := T) (w := w) fun i => by
    rw [← neg_eq_zero, ← mem_formRadical.1 hw i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hT.signedAdjacency_apply, adjacency, adjacency]
    push_cast
    ring
  have hsum : w = ∑ j : Quotient (MulAction.orbitRel G C),
      r j.out • fun e => (T.cuspEndCount j.out e : ℝ) := by
    funext i
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a b =>
      obtain ⟨j, ⟨g, hg⟩, -⟩ := existsUnique_mem_orbit_out (G := G) a
      obtain ⟨k, ⟨g', hg'⟩, -⟩ := existsUnique_mem_orbit_out (G := G) b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_mul_cuspEndCount existsUnique_mem_orbit_out (fun j => r j.out) hs ⟨g, hg⟩ ⟨g', hg'⟩,
        h a b i hs, ← hg, ← hg']
      simp only [hr]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- A vector of the radical is a finite combination of vectors of numbers of ends. -/
theorem exists_eq_sum_cuspEndCount (hT : T.IsNondegenerate) {v : ι → ℝ}
    (hv : v ∈ formRadical T.signedAdjacency) :
    ∃ (s : Finset C) (r : C → ℝ), (v = fun e => ∑ c ∈ s, r c * (T.cuspEndCount c e : ℝ)) ∧
      ∀ f, ∑ e, (∑ c ∈ s, r c * (T.cuspEndCount c e : ℝ)) * (T.adjacency e f : ℝ) = 0 := by
  obtain ⟨r, hr⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (formRadical_le_span hT hv)
  have hsum : v = fun e => ∑ c ∈ r.support, r c * (T.cuspEndCount c e : ℝ) := by
    rw [← hr]
    funext e
    simp [Finsupp.sum, Finset.sum_apply]
  refine ⟨r.support, r, hsum, fun f => ?_⟩
  rw [← mem_formRadical.1 hv f, hsum]
  simp only [hT.signedAdjacency_apply]

omit [Fintype ι] in
/-- The value of a functional at a combination of vectors of numbers of ends. -/
theorem map_sum_cuspEndCount (hθ : ∀ d, θ (fun e => (T.cuspEndCount d e : ℝ)) = lam d)
    (s : Finset C) (r : C → ℝ) :
    θ (fun e => ∑ c ∈ s, r c * (T.cuspEndCount c e : ℝ)) = ∑ c ∈ s, r c * lam c := by
  rw [show (fun e => ∑ c ∈ s, r c * (T.cuspEndCount c e : ℝ)) =
      ∑ c ∈ s, r c • fun e => (T.cuspEndCount c e : ℝ) from
    funext fun e => by simp [Finset.sum_apply], map_sum]
  simp only [_root_.map_smul, hθ, smul_eq_mul]

/-- The form of a representation is that of the signed adjacency matrix. -/
theorem IsNondegenerate.sum_adjacency (hT : T.IsNondegenerate) (u v : ι → ℝ) :
    ∑ e, ∑ f, u e * v f * (T.adjacency e f : ℝ) =
      ∑ e, ∑ f, u e * v f * (T.signedAdjacency e f : ℝ) := by
  simp only [hT.signedAdjacency_apply]

/-- The operator of zero is the identity. -/
theorem IsHeisenbergRepresentation.map_zero (hW : T.IsHeisenbergRepresentation ħ lam W) :
    W 0 = 1 :=
  (hW.map_center ∅ 0 (by simp)).trans (by simp)

/-- The central character at a puncture, or at a marked point that is alone on its boundary
component: the two ends of a boundary arc lie both over the point or both not. -/
theorem IsHeisenbergRepresentation.map_endCount_of_forall
    (hW : T.IsHeisenbergRepresentation ħ lam W) {d : C}
    (hd : ∀ a b : C, a ≠ b → (∀ c, ¬ sbtw a c b) →
      (a ∈ MulAction.orbit G d ↔ b ∈ MulAction.orbit G d)) (t : ℝ) :
    W (t • fun e => (T.cuspEndCount d e : ℝ)) = Complex.exp ((t * lam d : ℝ) * Complex.I) • 1 := by
  classical
  have h := hW.map_center {d} (fun _ => t) ((sum_cuspEndCount_mul_adjacency_eq_zero_iff _ _).2
    fun a b hne hab => by
      simp only [Finset.sum_filter, Finset.sum_singleton]
      exact if_congr (hd a b hne hab) rfl rfl)
  simp only [Finset.sum_singleton] at h
  exact h

/-- The central character at a puncture of a surface without boundary. -/
theorem IsHeisenbergRepresentation.map_endCount (hW : T.IsHeisenbergRepresentation ħ lam W)
    (hin : ∀ i, T.IsInnerEdge i) (d : C) (t : ℝ) :
    W (t • fun e => (T.cuspEndCount d e : ℝ)) = Complex.exp ((t * lam d : ℝ) * Complex.I) • 1 :=
  hW.map_endCount_of_forall (fun _ _ hne hab =>
    absurd (exists_sbtw_of_isInnerEdge hin hne) (not_exists.2 hab)) t

variable [DecidableEq ι]

/-- A representation with central character is a Weyl system. -/
theorem IsHeisenbergRepresentation.weylSystem (hW : T.IsHeisenbergRepresentation ħ lam W)
    (hT : T.IsNondegenerate) : WeylSystem (xForm ħ T.signedAdjacency fun _ => 1) W where
  alt v := by
    rw [xForm_one_apply]
    refine mul_eq_zero_of_right _ ?_
    have h : ∑ p, ∑ q, v p * v q * (T.signedAdjacency p q : ℝ) =
        -∑ p, ∑ q, v p * v q * (T.signedAdjacency p q : ℝ) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [T.signedAdjacency_apply_eq_neg q p]
      push_cast
      ring
    linarith
  map_zero := hW.map_zero
  map_mul u v := by
    rw [hW.map_mul, hT.sum_adjacency, xForm_one_apply]
    congr 4
    ring
  norm_map := hW.norm_map
  continuous u x := (hW.continuous x).comp (continuous_id.smul continuous_const)

/-- A representation with central character is an irreducible system with that character. -/
theorem IsHeisenbergRepresentation.isCharacterSystem (hW : T.IsHeisenbergRepresentation ħ lam W)
    (hT : T.IsNondegenerate) (hθ : ∀ d, θ (fun e => (T.cuspEndCount d e : ℝ)) = lam d) :
    IsCharacterSystem ħ T.signedAdjacency θ W := by
  refine ⟨hW.weylSystem hT, hW.irreducible, fun r hr => ?_, hW.nontrivial⟩
  obtain ⟨s, c, rfl, h⟩ := exists_eq_sum_cuspEndCount hT hr
  rw [hW.map_center s c h, map_sum_cuspEndCount hθ]

/-- An irreducible system with the character is a representation with central character. -/
theorem _root_.QuantumTeichmuller.IsCharacterSystem.isHeisenbergRepresentation
    (hW : IsCharacterSystem ħ T.signedAdjacency θ W) (hT : T.IsNondegenerate)
    (hθ : ∀ d, θ (fun e => (T.cuspEndCount d e : ℝ)) = lam d) :
    T.IsHeisenbergRepresentation ħ lam W where
  nontrivial := hW.nontrivial
  norm_map := hW.weyl.norm_map
  map_mul u v := by
    rw [hW.weyl.map_mul, hT.sum_adjacency, xForm_one_apply]
    congr 4
    ring
  continuous x := WeylSystem.continuous_apply hW.weyl x
  map_center s r h := by
    have hr : (fun e => ∑ c ∈ s, r c * (T.cuspEndCount c e : ℝ)) ∈
        formRadical T.signedAdjacency := by
      simpa only [mem_formRadical, hT.signedAdjacency_apply] using h
    rw [hW.character _ hr, map_sum_cuspEndCount hθ]
  irreducible := hW.irreducible

/-- The image of a generator in a monomial intertwiner is its image by the monomial map. -/
theorem IsNondegenerate.monomialImage_eq (hT : T.IsNondegenerate) (k i : ι) :
    T.monomialImage k i = monomialMap T.signedAdjacency k (Pi.single i 1) := by
  rw [← xFrame.eq_def, monomialMap_xFrame]
  unfold monomialImage frameMutation
  split_ifs with h
  · rfl
  · rw [hT.signedAdjacency_apply, Int.cast_smul_eq_zsmul]
    rfl

/-- Monomial intertwiners are intertwiners along the monomial map. -/
theorem isMonomialIntertwiner_iff {T' : IdealTriangulation G p cusp ι} {k : ι}
    {θ' : (ι → ℝ) →ₗ[ℝ] ℝ} {W' : (ι → ℝ) → H' →L[ℂ] H'} (hT : T.IsNondegenerate)
    (hW : IsCharacterSystem ħ T.signedAdjacency θ W)
    (hW' : IsCharacterSystem ħ T'.signedAdjacency θ' W') (hf : T.IsFlip T' k)
    (K : H' ≃ₗᵢ[ℂ] H) :
    T.IsMonomialIntertwiner k W W' K ↔
      ∀ v x, K (W' v x) = W (monomialMap T.signedAdjacency k v) (K x) := by
  refine ⟨fun h v x => ?_, fun h i t x => by rw [h, _root_.map_smul, hT.monomialImage_eq]⟩
  refine intertwines_of_generators hW.weyl hW'.weyl (L := monomialMap T.signedAdjacency k)
    (K := (K.toContinuousLinearEquiv : H' →L[ℂ] H)) (fun u w => ?_)
    (fun i t y => by rw [← hT.monomialImage_eq]; exact h i t y) v x
  rw [hf.signedAdjacency_eq]
  exact xForm_monomialMap T.signedAdjacency_apply_eq_neg ħ u w

end IdealTriangulation

end FareySet
