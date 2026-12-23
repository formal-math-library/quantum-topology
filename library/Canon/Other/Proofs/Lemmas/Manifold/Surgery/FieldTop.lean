import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeSeifert
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeTranslation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantEuler
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldIndices

/-!
# The charge read from a shifted singular field

Let a nonsingular field correspond to an Euler structure of a cell structure of a triangulation
and let it have a charge on a surgery. A singular field that is adapted on the new tubes and
homotopic to that of the triangulation off thin regions about segments gives, by its invariant
less that of its turned opposite, an integer vector. The charge is this vector plus twice the
linking vector of the translation from the Euler structure of the chain of the indices, up to
twice the image of the linking matrix.

## Main results

* `Canon.SpatialFramedLink.exists_invariants_of_field`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

open Link FieldDegree SphereThree

namespace SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [ConnectedSpace M]
  {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {a : Fin F.numComponents → ℂ}
  {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- Two integer vectors, the charge and the invariant of `Y` less that of its turned opposite, are
twice invariants less one constant, and these invariants differ modulo the linking matrix by the
linking vector of the quotient of `E` by the structure of `E₀`. -/
theorem exists_invariants_of_field [C : CWComplex (univ : Set M)]
    [hC : RelCWComplex.Finite (univ : Set M)]
    (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    {f : singularHomology 1 M →+
      (Fin F.numComponents → ℤ) ⧸ F.linkingMatrix.mulVecLin.range.toAddSubgroup}
    (hf : ∀ z : singularCycles ↥(tubeCores σ)ᶜ 0,
      f (singularHomologyMap 1 (coresInclusion σ) (cycleClass _ 0 z)) =
        QuotientAddGroup.mk fun i => evalChain (g.coresLinkingCocycle i) z.1)
    {u : NonsingularVectorField 3 M} {k : Fin F.numComponents → ℤ}
    (hk : F.toLink.HasCharge o τ ψ σ u k)
    (T : SmoothTriangulation 3 M) {E : EulerStructure M} (hEu : T.Corresponds E u)
    {E₀ : EulerChain M} (hE₀ : ∀ b, E₀.point b = cellCenter b.1 b.2)
    {ι : Type*} [Finite ι] {s : ι → ℝ → M}
    (hs : ∀ j, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 (s j) (Icc 0 1))
    {Y : ∀ x : M, TangentSpace (𝓡 3) x}
    (hregions : ∀ B : Set M, IsClosed B → Disjoint B (⋃ j, s j '' Icc 0 1) →
      ∃ (κ : Type) (_ : Finite κ) (R K : κ → Set M),
        (∀ i, IsPuncturedRegion (R i) (K i) ∧ Disjoint (R i) B) ∧
        Pairwise (fun i j => Disjoint (R i) (R j)) ∧
        (⋃ j, s j '' Icc 0 1) ⊆ ⋃ i, K i ∧ AreHomotopicOn (⋃ i, K i)ᶜ T.stiefelField Y)
    {t : singularChains M 1} (ht : t ∈ chainsWithin (⋃ j, s j '' Icc 0 1) 1)
    {ξ : singularChains M 1} (hξ : E₀.chain + t = ξ)
    (hYc : Continuous fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M))
    (hYa : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → (Y (σ i p) : (EuclideanSpace ℝ (Fin 3))) =
      -tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0))
    (hYN : Y (ψ northPole) ≠ 0)
    (hY0 : ∀ q, Y q = 0 → ∃ b : Σ n, Cell M n, q = cellCenter b.1 b.2)
    (hYI : HasFieldIndices Y (singularBoundary M 0 ξ))
    (hξA : ξ ∈ chainsWithin
      {q | q ≠ ψ northPole ∧ ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → σ i p ≠ q} 1)
    {ε : Fin F.numComponents → ℤ} {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4)
    {S cb : Fin F.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hSb : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i) =
      tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r)
    (hSE : ∀ i, ∃ B ⊆ g.spaceDomain {q | Y q ≠ 0}, S i ∈ chainsWithin B 2 ∧
      g.spaceChain 1 ξ ∈ chainsOf (IsSweepEdge B (thinCollar τ 1)))
    (hcb : ∀ i, cb i ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (cb i) = fieldPush (collarField τ) 1
      (tubeBoundary g.tubes i (fun j => ε j * F.linkingMatrix i j) r))
    {k₀ : Fin F.numComponents → ℤ}
    (hk₀ : ∀ i, k₀ i =
      fieldInvariant (pullVector (ψ ∘ toSphereThree) Y) (S i) (cb i) (g.spaceChain 1 ξ) -
        fieldInvariant (FieldDegree.turnedField (pullVector (ψ ∘ toSphereThree) Y) (collarRadial τ)
          (turnWeight τ)) (S i) (cb i) (-g.spaceChain 1 ξ)) :
    ∃ I I₀ d : Fin F.numComponents → ℤ, (∀ j, k j = 2 * I j - d j) ∧
      (∀ j, k₀ j = 2 * I₀ j - d j) ∧
      (QuotientAddGroup.mk I : (Fin F.numComponents → ℤ) ⧸
          F.linkingMatrix.mulVecLin.range.toAddSubgroup) =
        QuotientAddGroup.mk I₀ + f (EulerStructure.quotient E (EulerStructure.mk E₀)) := by
  classical
  obtain ⟨-, v, w, L', hL', huv, hch, hkC⟩ := hk
  choose d hd hdk using fun i => g.exists_charge_eq_two_mul_sub (i := i)
    (a := fun j => ε j * F.linkingMatrix i j) hr hr4 (hcb i) (hb i)
  -- the invariants
  let I : Fin F.numComponents → ℤ := fun i =>
    fieldInvariant (pullVector (ψ ∘ toSphereThree) fun q => v q) (S i) (cb i) 0
  let I₀ : Fin F.numComponents → ℤ := fun i =>
    fieldInvariant (pullVector (ψ ∘ toSphereThree) Y) (S i) (cb i) (g.spaceChain 1 ξ)
  have hScompl : ∀ i, S i ∈ chainsWithin F.toLink.complement 2 := fun i => by
    obtain ⟨B, hB, hSB, -⟩ := hSE i
    exact chainsWithin_mono (fun y hy => (hB hy).1) hSB
  have hk' : ∀ j, k j = 2 * I j - d j := fun j => by
    rw [hkC j, hdk j v w L' hL' hch (S j) (hScompl j) (hSb j)]
  have hYsing : ∃ P : Finset (EuclideanSpace ℝ (Fin 3)),
      IsSingularField F.toLink.complement (pullVector (ψ ∘ toSphereThree) Y) P ∧
        ∀ i, S i ∈ chainsWithin (F.toLink.complement \ ↑P) 2 := by
    obtain ⟨P, hP, hsing, -⟩ := g.exists_spaceChain_indices hYc (fun q hq => by
      rw [g.range_spatial]
      refine ⟨fun hc => ?_, fun e => hYN (e ▸ hq)⟩
      obtain ⟨i, u', rfl⟩ := mem_iUnion.1 hc
      exact g.adapted_ne_zero (hYa i (u', 0) (by simp)) hq) hYI
    refine ⟨P, hsing, fun i => ?_⟩
    obtain ⟨B, hB, hSB, -⟩ := hSE i
    exact chainsWithin_mono (fun y hy => (⟨(hB hy).1, fun hyP => (hB hy).2 ((hP y).1 hyP).2⟩ :
      y ∈ F.toLink.complement \ ↑P)) hSB
  obtain ⟨P, hsing, hSP⟩ := hYsing
  have hk₀' : ∀ j, k₀ j = 2 * I₀ j - d j := fun j => by
    rw [hk₀ j, ← hd j _ P hsing
      ((g.eqOn_pullVector_collarField hYa).mono (thinCollar_mono (by norm_num))) (S j) (hSP j)
      (hSb j) (g.spaceChain 1 ξ)]
    simp only [I₀]
    ring
  -- the comparison modulo the linking matrix
  let γ : Fin F.numComponents ⊕ Unit → ℝ → M :=
    Sum.elim (fun i u' => σ i (u', 0)) fun _ _ => ψ northPole
  let A : Set M := tubeCores σ ∪ {ψ northPole}
  have hγ : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ i) univ := by
    rintro (i | _)
    · have hσ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) := fun p =>
        (g.solid_localDiffeomorph i p).contMDiffAt
      exact (hσ.comp (f := fun u' : ℝ => ((u', 0) : ℝ × ℂ))
        (contDiff_id.prodMk contDiff_const).contMDiff).contMDiffOn
    · exact contMDiffOn_const
  have hA : IsCompact A :=
    (g.isTubeSystem_solid.isCompact_tubeCores).union isCompact_singleton
  have hAγ : A ⊆ ⋃ i, γ i '' univ := by
    rintro q (hq | rfl)
    · obtain ⟨i, u', rfl⟩ := mem_iUnion.1 hq
      exact mem_iUnion.2 ⟨.inl i, u', trivial, rfl⟩
    · exact mem_iUnion.2 ⟨.inr (), 0, trivial, rfl⟩
  have hAY : ∀ q ∈ A, Y q ≠ 0 := by
    rintro q (hq | rfl)
    · obtain ⟨i, u', rfl⟩ := mem_iUnion.1 hq
      exact g.adapted_ne_zero (hYa i (u', 0) (by simp))
    · exact hYN
  have hA' : ({q | q ≠ ψ northPole ∧ ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → σ i p ≠ q} : Set M) ⊆ Aᶜ := by
    rintro q hq (hq' | rfl)
    · obtain ⟨i, u', rfl⟩ := mem_iUnion.1 hq'
      exact hq.2 i (u', 0) (by simp) rfl
    · exact hq.1 rfl
  have hJ : ∀ O : Set M, IsOpen O → A ⊆ O → ∃ (A' : Set M)
      (J : (∀ x : M, TangentSpace (𝓡 3) x) → singularChains M 1 →
        (Fin F.numComponents → ℤ) ⧸ F.linkingMatrix.mulVecLin.range.toAddSubgroup),
      IsCompact A' ∧ A' ⊆ O ∧ IsLocalFieldInvariant A' HasFieldIndices f J ∧
        J v.toFun 0 = QuotientAddGroup.mk I ∧ J Y ξ = QuotientAddGroup.mk I₀ := fun O hO hAO => by
    obtain ⟨A', J, h1, h2, h3, hval⟩ := exists_isLocalFieldInvariant g hf hr hr4
      (fun i => ⟨S i, hScompl i, hSb i⟩) hcb hb hO
      (fun q hq => hAO (Or.inl hq)) (hAO (Or.inr rfl))
    refine ⟨A', J, h1, h2, h3, ?_, hval Y ξ hYc hYa hYN hYI hξA S hSb hSE⟩
    rw [hval v.toFun 0 v.continuous_toFun hch.2.1 (v.ne_zero _)
      (by rw [map_zero]; exact hasFieldIndices_zero v.ne_zero) (zero_mem _) S hSb fun i =>
        ⟨F.toLink.complement, fun y hy => ⟨hy, v.ne_zero _⟩, hScompl i, by
          rw [map_zero]; exact zero_mem _⟩, map_zero]
  obtain ⟨P', m, hP', hbd, hm⟩ := id hYI
  refine ⟨I, I₀, d, hk', hk₀', ?_⟩
  refine IsLocalFieldInvariant.eq_add_quotient (A := A) (S := fun _ => univ) (γ := γ)
    (fun _ => convex_univ) hγ hA hAγ T (v := v) (u := u)
    (hasFieldIndices_zero v.ne_zero)
    huv hJ hEu T.continuous_stiefelField ?_ (E₀ := E₀) hE₀
    (T.hasFieldIndices_stiefelField hEu.1 E₀ hE₀) hs hregions ht hξ
    (chainsWithin_mono hA' hξA) hYc (P := {q | Y q = 0}) (fun q hq => hY0 q hq)
    (Set.disjoint_left.2 fun q hq hqA => hAY q hqA hq) (fun q hq => hq) ?_ hYI
  · intro q hq
    obtain ⟨cell, hcell⟩ := hEu.1.exists_cellEquiv
    have hbar : q ∈ T.barycentres := by
      by_contra h
      exact T.stiefelField_ne_zero_of_notMem_barycentres h hq
    obtain ⟨y, ⟨fs, hfs, hy⟩, rfl⟩ := hbar
    refine ⟨cell.symm ⟨fs, hfs⟩, ?_⟩
    rw [(hcell _).2.2, Equiv.apply_symm_apply, ← hy, T.extend_apply]
  · rw [hbd]
    refine sum_mem fun q hq => zsmul_mem (toChain_mem_chainsOf ?_) _
    rintro _ ⟨_, rfl⟩
    exact (hP' q).2 hq

end SpatialFramedLink

end Canon

end
