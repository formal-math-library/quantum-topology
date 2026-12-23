import Canon.Lemmas.MainEquivalence.Chart.SimpleRootClasses
import Canon.Lemmas.MainEquivalence.Coefficients.VariableBases
import Canon.Lemmas.MainEquivalence.Groups.TypeALattice

/-!
# Coordinates of the simple roots

Cocycles of the positive roots for the torus bundle `ρ(ω)` give coordinates of the bundles of the
unipotent radical.  For a group of type `A` we order these so that the coordinates of the simple
roots come first, one for each simple root, and find vector fields with the weights of the roots.

## Main results

* `MainEquivalence.exists_embedding_index`: each simple root has one cocycle.
* `MainEquivalence.IsTypeA.exists_coefficients`: positive roots in terms of the simple roots.
* `MainEquivalence.exists_derivation_smul`: vector fields with given weights.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement ClassicalLanglands HopfAlgebra
open MvPolynomial (aeval algHom_ext)

namespace MainEquivalence

/-- Free coordinates stay free if they are rescaled and reordered. -/
theorem bijective_aeval_smul {k A : Type*} [Field k] [CommRing A] [Algebra k A] {ι κ : Type*}
    (σ : κ ≃ ι) {x : ι → A} (hx : Function.Bijective (aeval (R := k) x)) {u : κ → k}
    (hu : ∀ l, u l ≠ 0) : Function.Bijective (aeval (R := k) fun l => u l • x (σ l)) := by
  let e : MvPolynomial κ k ≃ₐ[k] MvPolynomial ι k := .ofAlgHom
    (aeval fun l => u l • .X (σ l)) (aeval fun i => (u (σ.symm i))⁻¹ • .X (σ.symm i))
    (algHom_ext fun i => by simp [smul_smul, hu]) (algHom_ext fun l => by simp [smul_smul, hu])
  convert hx.comp e.bijective
  exact congrArg DFunLike.coe (algHom_ext (f := aeval fun l => u l • x (σ l))
    (g := (aeval x).comp e.toAlgHom) fun l => by simp [e])

/-- An order of a finite set in which some given elements come first. -/
theorem exists_equiv_castLE {m n : ℕ} (v : Fin m ↪ Fin n) :
    ∃ (s : ℕ) (σ : Fin (s + m) ≃ Fin n), ∀ i, σ (i.castLE (Nat.le_add_left m s)) = v i := by
  classical
  let ρ := (Equiv.sumCongr (Equiv.ofInjective v v.injective)
    (Fintype.equivFin {l // l ∉ Set.range v}).symm).trans (Equiv.Set.sumCompl (Set.range v))
  refine ⟨_, (finCongr (Nat.add_comm _ m)).trans (finSumFinEquiv.symm.trans ρ), fun i => ?_⟩
  have h : finSumFinEquiv.symm (finCongr (Nat.add_comm _ m) (i.castLE (Nat.le_add_left m
      (Fintype.card {l // l ∉ Set.range v})))) = .inl i := (Equiv.symm_apply_eq _).2 (Fin.ext rfl)
  exact congrArg ρ h

/-- Free coordinates have vector fields with given weights. -/
theorem exists_derivation_smul {k A : Type*} [Field k] [CommRing A] [Algebra k A] {ι : Type*}
    {x : ι → A} (hx : Function.Bijective (MvPolynomial.aeval (R := k) x)) (c : ι → ℤ) :
    ∃ E : Derivation k A A, ∀ i, E (x i) = c i • x i := by
  let e : MvPolynomial ι k ≃ₐ[k] A := .ofBijective _ hx
  refine ⟨.mk' (e.toLinearMap ∘ₗ (DerivedGeometry.weightField k c).toLinearMap ∘ₗ
    e.symm.toLinearMap) fun a b => by simp, fun i => ?_⟩
  have h : e (.X i) = x i := MvPolynomial.aeval_X x i
  change e (DerivedGeometry.weightField k c (e.symm (x i))) = _
  rw [← h, e.symm_apply_apply, DerivedGeometry.weightField_X, map_zsmul]

section Roots

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}

/-- The coefficients of positive roots in the simple roots. -/
theorem IsTypeA.exists_coefficients {m : ℕ} {α : Fin m → Λ} (hα : IsTypeA P α)
    (hG : IsReductive k H) {κ : Type*} {r : κ → Λ} (hr : ∀ q, r q ∈ P.positiveRoots) :
    ∃ c : Fin m → κ → ℤ, (∀ q, r q = ∑ i, c i q • α i) ∧
      ∀ i j q, r q = α j → c i q = if i = j then 1 else 0 := by
  obtain ⟨ι, _, R, b, -, hb, -⟩ := exists_triangularFrame hG P
  have h (q) : ∃ c : Fin m → ℤ, ∑ i, c i • α i = r q := by
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).1 ?_
    obtain ⟨i, hi⟩ := hb.range_root.superset (P.positiveRoots_subset (hr q))
    rw [hα.range_eq, ← hb.image_support, ← hi]
    exact b.root_mem_span_int i
  choose c hc using h
  refine ⟨fun i q => c q i, fun q => (hc q).symm, fun i j q hq => ?_⟩
  have h := Fintype.linearIndependent_iff.1 (hα.linearIndependent hG) (c q - Pi.single j 1) (by
    simp [sub_smul, hc, hq, Pi.single_apply])
  simpa [sub_eq_zero, Pi.single_apply] using h i

end Roots

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X} (w : TorusFrame F)
  (hG : IsReductive k H) {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hF : IsRhoTorsor P.toBorelTorus θ F)

include hG hθω hF in
/-- **Each simple root has one cocycle** for the torus bundle `ρ(ω)`, and linear forms that are not
zero on its cohomology are not zero on it. -/
theorem exists_embedding_index {m : ℕ} {α : Fin m → Λ} (hα : IsTypeA P α) {ι Y : Type u}
    [AddCommGroup Y] {D : CellDatum k H ι Λ Y} (hD : P.positiveRoots ⊆ Set.range D.P.root)
    (c : w.RootCocycles D) :
    ∃ v : Fin m ↪ Fin c.number, (∀ i, D.P.root (c.index (v i)) = α i) ∧
      (∀ l, D.P.root (c.index l) ∈ P.simpleRoots → l ∈ Set.range v) ∧
      ∀ i (f : Module.Dual k w.curve.A), w.coboundaries (α i) ≤ LinearMap.ker f → f ≠ 0 →
        f (c.value (v i)) ≠ 0 := by
  classical
  have hs (i : Fin m) : α i ∈ P.simpleRoots := hα.range_eq ▸ Set.mem_range_self i
  have h1 (i : Fin m) := finrank_quotient_coboundaries w hG hθω hF (hs i)
  have hex (i : Fin m) : ∃ l, D.P.root (c.index l) = α i := by
    obtain ⟨j, hj⟩ := hD (P.toBorelTorus.simpleRoots_subset (hs i))
    by_contra! h
    have h₂ := c.span_sup_coboundaries j (hj ▸ P.toBorelTorus.simpleRoots_subset (hs i))
    have he : {l | c.index l = j} = ∅ :=
      Set.eq_empty_of_forall_notMem fun l hl => h l ((congrArg D.P.root hl).trans hj)
    rw [he, Set.image_empty, Submodule.span_empty, bot_sup_eq, hj] at h₂
    have := Submodule.Quotient.subsingleton_iff.2 h₂
    exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans (h1 i))
  choose v hv using hex
  have h₀ (i : Fin m) (z : w.curve.A) :
      ∃ a : k, a • c.value (v i) - z ∈ w.coboundaries (α i) := by
    have h : (w.coboundaries (α i)).mkQ (c.value (v i)) ≠ 0 := fun h => by
      have := c.eq_zero_of_mem_coboundaries (c.index (v i)) (Pi.single (v i) 1)
        (fun q hq => Pi.single_eq_of_ne (fun h => hq (by rw [h])) _)
        (by rw [hv]; simpa [Pi.single_apply] using h)
      simpa using congrFun this (v i)
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one (h1 i) h ((w.coboundaries (α i)).mkQ z)
    exact ⟨a, (Submodule.Quotient.eq _).1 ha⟩
  refine ⟨⟨v, fun i j h => hα.injective (by rw [← hv, ← hv, h])⟩, hv, fun l hl => ?_,
    fun i f hf hf₀ h => hf₀ (LinearMap.ext fun z => ?_)⟩
  · obtain ⟨i, hi⟩ := hα.range_eq.symm.subset hl
    refine ⟨i, by_contra fun hne => ?_⟩
    have hne : v i ≠ l := hne
    have hl' : c.index l = c.index (v i) := D.P.root.injective (by rw [hv, hi])
    obtain ⟨a, ha⟩ := h₀ i (c.value l)
    have := c.eq_zero_of_mem_coboundaries (c.index (v i)) (Pi.single l 1 - a • Pi.single (v i) 1)
      (fun q hq => by
        have h₁ : q ≠ l := fun h => hq (by rw [h, hl'])
        have h₂ : q ≠ v i := fun h => hq (by rw [h])
        simp [h₁, h₂]) (by
        rw [hv, ← neg_mem_iff]
        simpa [Pi.single_apply, sub_smul, Finset.sum_sub_distrib, ite_smul] using ha)
    simpa [hne] using congrFun this l
  · obtain ⟨a, ha⟩ := h₀ i z
    have h' : f (c.value (v i)) = 0 := h
    simpa [h'] using hf ha

end MainEquivalence
