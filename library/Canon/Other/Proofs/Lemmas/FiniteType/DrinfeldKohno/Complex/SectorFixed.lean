import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ClassicalTrace
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.SectorWordValue

/-!
# The fixed space of a sector and its contraction

Let a module be split into colours with highest vectors, one colour being that of a fixed strand,
and let `n` copies of a summand `V` stand between two rows of tokens after the fixed strand. Then
some space of highest vectors of the total weight is fixed by the value of the word of the sector
in the braid operators of the associator and is mapped by the contraction onto the tensors of the
colours and weight of the sector, the middle braid operators going to those of `V`.

## Main results

* `Canon.FiniteType.KZ.exists_sector_fixed`
-/

open scoped TensorProduct
open Function

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open SerreAlgebra WeightRepresentation

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {Y V : Type} [AddCommGroup Y]
  [Module ℂ Y] [LieRingModule (D.lieAlgebra ℂ) Y] [LieModule ℂ (D.lieAlgebra ℂ) Y]
  [FiniteDimensional ℂ Y] [AddCommGroup V] [Module ℂ V] [LieRingModule (D.lieAlgebra ℂ) V]
  [LieModule ℂ (D.lieAlgebra ℂ) V] [FiniteDimensional ℂ V] {R : Type} [Fintype R]

/-- The data of a sector give a space of highest vectors of its total weight that the value of its
word fixes, with a contraction onto the tensors of the given colours and weight that carries the
middle braid operators to those of `V`. -/
theorem exists_sector_fixed {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} (hD : D.IsFiniteType)
    (ht : IsStandardCasimir D t) (hq : IsQuasitriangularTensor t) {ℏ : ℂ}
    (hℏ' : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r)
    {π : Option R → Module.End ℂ Y} {w : Option R → I → ℤ} {top : Option R → Y}
    (hY : IsColouring D t π w top) {coef : Option R → Module.Dual ℂ Y}
    (hcoef : ∀ c, coef c (top c) = 1)
    (hcoefH : ∀ c i y, coef c ⁅genH ℂ (Matrix.of D.a) i, y⁆ = (w c i : ℂ) * coef c y)
    {ι : V →ₗ[ℂ] Y} {f : Y →ₗ[ℂ] V} {piV : R → Module.End ℂ V} {S : Set R}
    (hV : IsColouredSummand D π ι piV S)
    (hf : ∀ (x : D.lieAlgebra ℂ) y, f ⁅x, y⁆ = ⁅x, f y⁆) (hfι : ∀ v, f (ι v) = v)
    (tok : I → R) (η : List I) {n : ℕ} (colours : Fin n → I → ℤ) (μ : I → ℤ) {M : ℕ}
    (hM : M = η.length + 1 + n + η.length) (hℏ : ℏ ∈ braidDomain Y M t)
    (hℏV : ℏ ∈ braidDomain V n t) {B : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin M, Y)}
    (hB : ∀ (i : ℕ) (h : i < M - 1), B i = assocBraid Y t ⟨i, h⟩ ℏ)
    {s : ℕ → Finset (I → ℤ)} {θ : ∀ m, (Fin m → R) → (I → ℤ) → ℂ}
    (hθ : ∀ m r ν, θ m r ν = Complex.exp (ℏ * (((D.casimirValue (w none + ν) -
      D.casimirValue (w none) - ∑ j, D.casimirValue (w (some (r j)))) / 2 : ℚ) : ℂ)))
    (hs : ∀ m < M, Set.InjOn (fun ν => D.casimirValue (w none + ν)) (s m))
    (hlow : ∀ k, 0 < k → k ≤ η.length → tokenWeight w tok η k ∈ s k)
    (hup : ∀ k ≤ η.length,
      tokenWeight w tok η η.length + μ + tokenWeight w tok η k ∈ s (η.length + n + k))
    (hdom : D.weightLattice.IsDominant (w none + (η.map fun i => w (some (tok i))).sum))
    (hbig : IsBig ((ofLieModule V hD).tensorPower n)
      (w none + (η.map fun i => w (some (tok i))).sum)) :
    let X := labelledSpan
      (fun a : R × (I → ℤ) => LinearMap.range (piV a.1) ⊓ lieWeightSpace (D := D) V a.2)
      fun a : Fin n → R × (I → ℤ) => ((∀ j, (a j).1 ∈ S) ∧
        ((List.ofFn fun j => (a j).1).map fun r => w (some r)).Perm (List.ofFn colours)) ∧
        ∑ j, (a j).2 = μ
    ∃ (N₁ : Submodule ℂ (⨂[ℂ] _ : Fin M, Y)) (T : N₁ →ₗ[ℂ] X),
      (∀ v ∈ N₁, ∀ i,
        blockLie D Y Finset.univ (genH ℂ (Matrix.of D.a) i) v =
          ((w none + ((η.map fun i => w (some (tok i))).sum + μ +
            (η.map fun i => w (some (tok i))).sum)) i : ℂ) • v ∧
        blockLie D Y Finset.univ (genE ℂ (Matrix.of D.a) i) v = 0) ∧
      (∀ v ∈ N₁, colourAt M (π none) 0 v = v ∧
        ∀ j, j + 1 < M → ∑ r, colourAt M (π (some r)) (j + 1) v = v) ∧
      (∀ v ∈ N₁, sectorWord (prefixWord s θ (B 0 * B 0) (fun i => B (i + 1))
          (fun r j => colourAt M (π (some r)) (j + 1)))
        (fun r j => colourAt M (π (some r)) (j + 1)) (fun r => w (some r)) tok η S colours μ v =
          v) ∧
      Surjective T ∧
      ∀ i : Fin (n - 1), (∀ x ∈ X, assocBraid V t i ℏ x ∈ X) ∧
        ∀ i' : Fin (M - 1), (i' : ℕ) = η.length + 1 + i → ∀ v : N₁,
          ∃ h : assocBraid Y t i' ℏ v ∈ N₁,
            (T ⟨_, h⟩ : ⨂[ℂ] _ : Fin n, V) = assocBraid V t i ℏ (T v) := by
  classical
  subst hM
  intro X
  have hinv := (standardCasimir_spec hD ht).2.1
  set F : Finset (Fin n → R) := colourSet (fun r => w (some r)) S colours with hFdef
  have hF : ∀ r ∈ F, ∀ j, r j ∈ S := fun r hr => (mem_colourSet.1 hr).1
  set Q := colourPart piV F with hQdef
  have hequiv := hY.equivariant_summand hV
  have hQc : ∀ x, Commute Q (blockLie D V Finset.univ x) := fun x =>
    Commute.sum_right _ _ _ fun a _ => commute_colourPart_placeLie hF hequiv a x
  have hX : ∀ {u}, u ∈ X ↔
      (∀ i, blockLie D V Finset.univ (genH ℂ (Matrix.of D.a) i) u = (μ i : ℂ) • u) ∧ Q u = u :=
    mem_labelledSpan_iff_colourPart hF (hY.mul_self_summand hV) (hY.orth_summand hV) hequiv hD
      hV.sum_eq fun a => by rw [hFdef, mem_colourSet]
  let φ := placeProduct fun a => coef (strandColour tok η a)
  let ψ := placeProduct fun a => coef (tokenColour tok η a)
  let T₀ := sectorMap (p := η.length + 1) (n := n) (b := η.length) ℏ φ f ψ t
  let N₀ := classicalSector D ι Q (topTensor top (strandColour tok η))
    (topTensor top (tokenColour tok η)) (sectorWeight w tok η μ)
  refine ⟨N₀ ⊓ X.comap T₀, (T₀ ∘ₗ (N₀ ⊓ X.comap T₀).subtype).codRestrict X fun v => v.2.2,
    fun v hv i => ?_, fun v hv => colourAt_apply_of_mem_classicalSector hY hV hv.1,
    fun v hv =>
      sectorWord_apply_of_mem_classicalSector hY hV hD ht hq hℏ hℏ' hB hθ hs hlow hup hv.1,
    ?_, fun i => ?_⟩
  · have hu : (Finset.univ : Finset (Fin (η.length + 1 + n + η.length))) =
        prefixPlaces _ (η.length + 1 + n + η.length) :=
      (Finset.filter_true_of_mem fun a _ => a.isLt).symm
    have hw : w none + ((η.map fun i => w (some (tok i))).sum + μ +
        (η.map fun i => w (some (tok i))).sum) = sectorWeight w tok η μ η.length := by
      simp only [sectorWeight, tokenWeight_length]; abel
    rw [hu, hw]
    exact hv.1.2 η.length le_rfl i
  · rintro ⟨u, hu⟩
    obtain ⟨hμ, hQu⟩ := hX.1 hu
    have huniv : (Finset.univ : Finset (Fin (η.length + 1))) =
        ({a | (a : ℕ) < η.length + 1} : Finset (Fin (η.length + 1))) :=
      (Finset.filter_true_of_mem fun a _ => a.isLt).symm
    have hl : ∑ a, w (strandColour tok η a) = w none + (η.map fun i => w (some (tok i))).sum := by
      rw [huniv, sum_strandColour le_rfl, tokenWeight_length]
    obtain ⟨v, hv, hTv⟩ := exists_mem_classicalSector (φ := φ) (ψ := ψ) (ι := ι) (f := f) (Q := Q)
      (x₀ := topTensor top (strandColour tok η)) (c₀ := topTensor top (tokenColour tok η))
      (wt := sectorWeight w tok η μ) (μ := μ) hℏ hD hinv hV.equivariant hfι hQc hdom hbig
      (fun i => ⟨by rw [(blockLie_topTensor hY _ _ i).1, hl], (blockLie_topTensor hY _ _ i).2⟩)
      (by simp [φ, topTensor, placeProduct_tprod, hcoef])
      (fun i => by
        rw [placeProduct_comp_blockLie _ (c := fun a => (w (strandColour tok η a) i : ℂ))
          fun a y => hcoefH _ i y, ← Int.cast_sum, ← Finset.sum_apply, hl])
      (fun k hk i => ⟨by
        rw [(blockLie_topTensor hY _ _ i).1, prefixPlaces, sum_tokenColour hk]
        congr 1
        simp [sectorWeight, tokenWeight_length]
        abel, (blockLie_topTensor hY _ _ i).2⟩)
      (by simp [ψ, topTensor, placeProduct_tprod, hcoef]) hμ hQu
    exact ⟨⟨v, hv, (Submodule.mem_comap).2 (hTv.symm ▸ hu)⟩, Subtype.ext hTv⟩
  have hXi : ∀ x ∈ X, assocBraid V t i ℏ x ∈ X := fun x hx => by
    obtain ⟨h₁, h₂⟩ := hX.1 hx
    have hd : ∀ j, Commute (blockLie D V Finset.univ (genH ℂ (Matrix.of D.a) j))
        (assocBraid V t i ℏ) := fun j => by
      rw [blockLie_apply]
      exact commute_diagonal_assocBraidFrom hq hℏV (by simp) _
    have hc := commute_colourPart_assocBraid hF hequiv hℏV i
      (sum_colourSet_comp_perm (placeSwap i) fun r => PiTensorProduct.map fun j => piV (r j))
    exact hX.2 ⟨fun j => by
      rw [← Module.End.mul_apply, (hd j).eq, Module.End.mul_apply, h₁ j, map_smul],
      by rw [hQdef, ← Module.End.mul_apply, hc.eq, Module.End.mul_apply, ← hQdef, h₂]⟩
  refine ⟨hXi, fun i' h v => ?_⟩
  have e := sectorMap_assocBraid (φ := φ) (ψ := ψ) hℏ hq hf hℏV i h
    (v : ⨂[ℂ] _ : Fin (η.length + 1 + n + η.length), Y)
  exact ⟨⟨assocBraid_mem_classicalSector hℏ hinv i h v.2.1,
    (Submodule.mem_comap).2 (e.symm ▸ hXi _ v.2.2)⟩, e⟩

end Canon.FiniteType.KZ

end
