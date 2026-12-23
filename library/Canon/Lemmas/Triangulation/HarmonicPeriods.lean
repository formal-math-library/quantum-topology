/-
Harmonic cochains with the periods of a basis of real cohomology.
-/
import Canon.Lemmas.RelativeCohomology.PerfectPairing
import Canon.Lemmas.Triangulation.TorsionLattice

/-!
# Harmonic cochains with given periods

Let `F` be the faces of a triangulation of `X` outside a subcomplex with union `R`.  A real class
of `(X, R)` which vanishes on the simplicial relative cycles is zero
(`TriangulationB.mk_eq_zero_of_forall_faceChain`), and for every basis of `H^q(X, R; ℝ)` there
are harmonic cochains on `F` with the periods of the basis for which the determinants in the
torsion do not vanish (`TriangulationB.exists_harmonic_periods`): the torsion in a given basis
exists on every triangulation of the pair.
-/

open AlgebraicTopology Matrix
open Gauge.IsReidemeisterTorsion (Face constCoboundary coboundaryInt laplacian)

noncomputable section

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X)
  {F : Finset (Finset (Fin T.numVertices))} (hF : (F : Set (Finset (Fin T.numVertices))) ⊆ T.faces)

/-- The value of a real cochain on the chain of an integer vector on the faces. -/
theorem linearCombination_faceChain {q : ℕ} (φ : singularCochain X ℝ q) (a : Face F q →₀ ℤ) :
    Finsupp.linearCombination ℤ φ (T.faceChain hF q a) =
      a.sum fun s m => (m : ℝ) * T.restrictFaces hF ℝ q φ (s, 0) := by
  simp only [faceChain, toSingularChain, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.linearCombination_apply, zsmul_eq_mul]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring,
    Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring]
  rfl

variable [T2Space X] (hup : ∀ s ∈ F, ∀ t ∈ T.faces, s ⊆ t → t ∈ F)

include hF hup in
/-- **A relative cocycle with zero values on the simplicial relative cycles has zero values on all
relative cycles.** -/
theorem linearCombination_eq_zero_of_forall_faceChain {q : ℕ}
    (φ : relativeCocycles ℝ X ℝ (T.outsideUnion F) q)
    (h0 : ∀ a : Face F q →₀ ℤ, T.faceChain hF q a ∈ relativeCycles X (T.outsideUnion F) q →
      Finsupp.linearCombination ℤ φ.1 (T.faceChain hF q a) = 0)
    {z : singularChain X q} (hz : z ∈ relativeCycles X (T.outsideUnion F) q) :
    Finsupp.linearCombination ℤ φ.1 z = 0 := by
  classical
  have h := T.isHomologyIso_faceToOutside hF hup
  have hrest : ∀ (a : Face F q →₀ ℤ) (c : OutsideSimplex (T.outsideUnion F) (q + 1) →₀ ℤ),
      T.faceChain hF q a ∈ relativeCycles X (T.outsideUnion F) q →
      toOutside (T.outsideUnion F) q z =
        T.faceToOutside hF q a + outsideBoundary (T.outsideUnion F) q c →
      Finsupp.linearCombination ℤ φ.1 z = 0 := by
    intro a c ha e
    let d : singularChain X q :=
      singularChainBoundary X (q + 1) (Finsupp.mapDomain Subtype.val c)
    have hmem : z - (T.faceChain hF q a + d) ∈ singularChainsIn X (T.outsideUnion F) q := by
      rw [← toOutside_eq_zero_iff, map_sub, map_add, e, sub_eq_zero]
      congr 1
    have h1 := linearCombination_eq_zero_of_mem_relativeCochains φ.2.1 hmem
    erw [map_sub, map_add, h0 a ha, zero_add,
      ← linearCombination_singularCoboundary_eq (R := ℝ) q φ.1, LinearMap.mem_ker.1 φ.2.2,
      sub_eq_zero] at h1
    exact h1.trans (by simp)
  cases q with
  | zero =>
    obtain ⟨a, c, e⟩ := h.surj_zero (toOutside (T.outsideUnion F) 0 z)
    exact hrest a c (mem_relativeCycles.2 (Submodule.zero_mem _)) e
  | succ p =>
    obtain ⟨a, c, ha, e⟩ := h.surj p (toOutside (T.outsideUnion F) (p + 1) z) (by
      rw [← toOutside_singularChainBoundary]
      exact (toOutside_eq_zero_iff _).2 (mem_relativeCycles (k := p + 1).1 hz))
    refine hrest a c (mem_relativeCycles.2 ((toOutside_eq_zero_iff _).1
      ((toOutside_singularChainBoundary _ p _).trans ?_))) e
    have hc := h.comm p a
    rw [ha, map_zero] at hc
    exact hc.symm

include hF hup in
/-- **A real class with zero values on the simplicial relative cycles is zero.** -/
theorem mk_eq_zero_of_forall_faceChain {q : ℕ} (φ : relativeCocycles ℝ X ℝ (T.outsideUnion F) q)
    (h0 : ∀ a : Face F q →₀ ℤ, T.faceChain hF q a ∈ relativeCycles X (T.outsideUnion F) q →
      Finsupp.linearCombination ℤ φ.1 (T.faceChain hF q a) = 0) :
    (Submodule.Quotient.mk φ : relativeCohomology ℝ X ℝ (T.outsideUnion F) q) = 0 :=
  (relativeCohomology.existsUnique_evalChain_eq 0 fun _ _ => rfl).unique
    (fun z => (relativeCohomology.evalChain_mk z.1 z.2 φ).trans
      (T.linearCombination_eq_zero_of_forall_faceChain hF hup φ h0 z.2))
    fun z => by rw [map_zero]; rfl

include hup in
/-- **Harmonic cochains with the periods of a basis.** -/
theorem exists_harmonic_periods {k : ℕ → ℕ}
    (b : ∀ q, Module.Basis (Fin (k q)) ℝ (relativeCohomology ℝ X ℝ (T.outsideUnion F) q)) :
    ∃ Z : ∀ q, Matrix (Face F q × Fin 1) (Fin (k q)) ℝ,
      (∀ q p, constCoboundary F ℝ p q * Z q = 0 ∧ (constCoboundary F ℝ q p)ᵀ * Z q = 0) ∧
      (∀ q, (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det ≠ 0 ∧
        ((Z q)ᵀ * Z q).det ≠ 0) ∧
      ∀ q (i : Fin (k q)) (a : Face F q →₀ ℤ)
        (ha : T.faceChain hF q a ∈ relativeCycles X (T.outsideUnion F) q),
          a.sum (fun s m => (m : ℝ) * Z q (s, 0) i) =
            relativeCohomology.evalChain ℝ ℝ (T.faceChain hF q a) ha (b q i) := by
  classical
  choose φ hφ using fun q (i : Fin (k q)) => Submodule.Quotient.mk_surjective _ (b q i)
  have hproj : ∀ q (w : Face F q × Fin 1 → ℝ), ∃ c,
      (constCoboundary F ℝ q (q - 1))ᵀ *ᵥ (constCoboundary F ℝ q (q - 1) *ᵥ c) =
        (constCoboundary F ℝ q (q - 1))ᵀ *ᵥ w := fun q w => by
    set B := constCoboundary F ℝ q (q - 1)
    obtain ⟨c, hc⟩ := Matrix.exists_mulVec_eq_of_dotProduct_eq_zero (Bᵀ * B)
      (v := Bᵀ *ᵥ w) fun x hx => by
        rw [transpose_mul, transpose_transpose] at hx
        have hBx : B *ᵥ x = 0 := dotProduct_self_eq_zero.1 (by
          rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hx, zero_dotProduct])
        rw [mulVec_transpose, ← dotProduct_mulVec, hBx, dotProduct_zero]
    exact ⟨c, by rw [mulVec_mulVec, hc]⟩
  choose cw hcw using fun q (i : Fin (k q)) => hproj q (T.restrictFaces hF ℝ q (φ q i).1)
  let Z : ∀ q, Matrix (Face F q × Fin 1) (Fin (k q)) ℝ := fun q => Matrix.of fun a i =>
    T.restrictFaces hF ℝ q (φ q i).1 a - (constCoboundary F ℝ q (q - 1) *ᵥ cw q i) a
  have hcol : ∀ q i, (fun a => Z q a i) = T.restrictFaces hF ℝ q (φ q i).1 -
      constCoboundary F ℝ q (q - 1) *ᵥ cw q i := fun q i => rfl
  have hper : ∀ q (i : Fin (k q)) (a : Face F q →₀ ℤ)
      (ha : T.faceChain hF q a ∈ relativeCycles X (T.outsideUnion F) q),
        a.sum (fun s m => (m : ℝ) * Z q (s, 0) i) =
          relativeCohomology.evalChain ℝ ℝ (T.faceChain hF q a) ha (b q i) := fun q i a ha => by
    have h0 := T.sum_mulVec_constCoboundary_eq_zero hF hup (cw q i) ha
    rw [← hφ q i]
    refine Eq.trans ?_ (relativeCohomology.evalChain_mk (R := ℝ) _ ha (φ q i)).symm
    rw [T.linearCombination_faceChain hF]
    simp only [Z, Matrix.of_apply, Finsupp.sum, mul_sub, Finset.sum_sub_distrib] at h0 ⊢
    rw [h0, sub_zero]
  have hAB : ∀ q, constCoboundary F ℝ (q + 1) q * constCoboundary F ℝ q (q - 1) = 0 := fun q => by
    cases q with
    | zero =>
      rw [Gauge.IsReidemeisterTorsion.constCoboundary_eq_zero (p := 0) (q := 0 - 1) (by omega),
        Matrix.mul_zero]
    | succ p =>
      have h : (constCoboundary F ℤ (p + 2) (p + 1) * constCoboundary F ℤ (p + 1) p).map
          (Int.castRingHom ℝ) = 0 := by
        rw [T.constCoboundary_mul_constCoboundary hup hF p, Matrix.map_zero _ (map_zero _)]
      rw [Matrix.map_mul] at h
      simp only [Int.coe_castRingHom, Gauge.IsReidemeisterTorsion.constCoboundary_map] at h
      exact h
  have hAZ : ∀ q, constCoboundary F ℝ (q + 1) q * Z q = 0 := fun q => by
    ext a i
    have h : constCoboundary F ℝ (q + 1) q *ᵥ (fun a => Z q a i) = 0 := by
      rw [hcol, mulVec_sub, mulVec_mulVec, hAB, zero_mulVec, sub_zero,
        T.mulVec_constCoboundary_restrictFaces hF (φ q i).2.1, LinearMap.mem_ker.1 (φ q i).2.2,
        map_zero]
    exact congrFun h a
  have hBZ : ∀ q, (constCoboundary F ℝ q (q - 1))ᵀ * Z q = 0 := fun q => by
    ext a i
    have h : (constCoboundary F ℝ q (q - 1))ᵀ *ᵥ (fun a => Z q a i) = 0 := by
      rw [hcol, mulVec_sub, hcw, sub_self]
    exact congrFun h a
  have hGram : ∀ q (e : Fin (k q) → ℝ), Z q *ᵥ e = 0 → e = 0 := fun q e he => by
    have hzero : (Submodule.Quotient.mk (∑ i, e i • φ q i) :
        relativeCohomology ℝ X ℝ (T.outsideUnion F) q) = 0 := by
      refine T.mk_eq_zero_of_forall_faceChain hF hup _ fun a ha => ?_
      refine (relativeCohomology.evalChain_mk (R := ℝ) _ ha (∑ i, e i • φ q i)).symm.trans ?_
      rw [← Submodule.mkQ_apply, map_sum, map_sum]
      simp only [map_smul, Submodule.mkQ_apply, hφ, ← hper, smul_eq_mul, Finsupp.sum,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hs := congrFun he (s, 0)
      simp only [mulVec, dotProduct, Pi.zero_apply] at hs
      rw [← mul_zero (a s : ℝ), ← hs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsum : ∑ i, e i • b q i = 0 := by
      simp only [← hφ, ← Submodule.mkQ_apply]
      rw [← Submodule.mkQ_apply] at hzero
      simpa only [map_sum, map_smul] using hzero
    exact funext fun i => Fintype.linearIndependent_iff.1 (b q).linearIndependent e hsum i
  refine ⟨Z, fun q p => ⟨?_, ?_⟩, fun q => ⟨fun hdet => ?_, fun hdet => ?_⟩, hper⟩
  · by_cases hp : p = q + 1
    · subst hp
      exact hAZ q
    · rw [Gauge.IsReidemeisterTorsion.constCoboundary_eq_zero hp, Matrix.zero_mul]
  · by_cases hp : q = p + 1
    · subst hp
      exact hBZ (p + 1)
    · rw [Gauge.IsReidemeisterTorsion.constCoboundary_eq_zero hp, transpose_zero, Matrix.zero_mul]
  · obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 hdet
    set A := constCoboundary F ℝ (q + 1) q
    set B := constCoboundary F ℝ q (q - 1)
    have hlap : laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ =
        Aᵀ * A + fromCols B (Z q) * (fromCols B (Z q))ᵀ := by
      rw [transpose_fromCols, fromCols_mul_fromRows, ← add_assoc]
      rfl
    rw [hlap] at hv0
    obtain ⟨hAv, hBv⟩ := Torsion.mulVec_eq_zero_of_laplacian_mulVec_eq_zero _ _ v hv0
    rw [transpose_fromCols, fromRows_mulVec] at hBv
    have hBv' : Bᵀ *ᵥ v = 0 := funext fun i => congrFun hBv (.inl i)
    have hZv : (Z q)ᵀ *ᵥ v = 0 := funext fun i => congrFun hBv (.inr i)
    have hmem := Matrix.mem_span_intKer (constCoboundary F ℤ (q + 1) q) (x := v) (by
      rw [Gauge.IsReidemeisterTorsion.constCoboundary_map]; exact hAv)
    suffices hle : Submodule.span ℝ ((fun (w : Face F q × Fin 1 → ℤ) j => (w j : ℝ)) ''
        {w | constCoboundary F ℤ (q + 1) q *ᵥ w = 0}) ≤
          LinearMap.range (fromCols B (Z q)).mulVecLin by
      obtain ⟨e, he⟩ := hle hmem
      refine hv (dotProduct_self_eq_zero.1 ?_)
      conv_lhs => arg 2; rw [← he]
      rw [mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, transpose_fromCols,
        fromRows_mulVec, hBv', hZv]
      simp [dotProduct]
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨ψ, hψ, hsub⟩ := T.exists_restrictFaces_sub_mem hF hup (z := w) hw
    set ξ := (b q).equivFun (realClass X (T.outsideUnion F) q (Submodule.Quotient.mk ⟨ψ, hψ⟩))
      with hξdef
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, B *ᵥ c₁ =
        fun s => ((w s : ℝ) - (T.restrictFaces hF ℤ q ψ s : ℝ)) := by
      cases q with
      | zero =>
        refine ⟨0, ?_⟩
        rw [mulVec_zero]
        funext s
        rw [← Int.cast_sub,
          show w s - T.restrictFaces hF ℤ 0 ψ s = 0 from congrFun ((Submodule.mem_bot ℤ).1 hsub) s]
        simp
      | succ p =>
        obtain ⟨u, hu⟩ := hsub
        refine ⟨fun b => (u b : ℝ), funext fun s => ?_⟩
        have h : (constCoboundary F ℤ (p + 1) p *ᵥ u) s =
            w s - T.restrictFaces hF ℤ (p + 1) ψ s := congrFun hu s
        rw [← Int.cast_sub, ← h, show B = _ from
          (Gauge.IsReidemeisterTorsion.constCoboundary_map (p + 1) p).symm]
        simp [mulVec, dotProduct]
    obtain ⟨c₂, hc₂⟩ := T.exists_mulVec_eq_of_periods_eq_zero hF hup
      (D := (fun s => (T.restrictFaces hF ℤ q ψ s : ℝ)) - Z q *ᵥ ξ) fun a ha => by
        have h := evalChain_realClass ha ⟨ψ, hψ⟩
        rw [← (b q).sum_equivFun (realClass X _ q _), ← hξdef] at h
        simp only [map_sum, map_smul, ← hper, smul_eq_mul, Finsupp.sum, Finset.mul_sum] at h
        rw [Finset.sum_comm, faceChain, LinearMap.comp_apply, ← T.linearCombination_restrictFaces hF,
          Finsupp.linearCombination_apply] at h
        simp only [Finsupp.sum, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h
        simp only [Finsupp.sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← h, mulVec,
          dotProduct, Finset.mul_sum]
        exact sub_eq_zero.2 (Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun i _ => by ring)
    refine ⟨Sum.elim (c₁ + c₂) ξ, ?_⟩
    rw [mulVecLin_apply, fromCols_mulVec_sumElim, mulVec_add, hc₁, hc₂]
    funext s
    simp
  · obtain ⟨e, he, he0⟩ := exists_mulVec_eq_zero_iff.2 hdet
    refine he (hGram q e (dotProduct_self_eq_zero.1 ?_))
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, he0, zero_dotProduct]

end TriangulationB
