/-
The tensor powers of the fundamental object of the Verlinde category of quantum sl₂.
-/
import Canon.Lemmas.BraidRep.Markov
import Canon.Lemmas.QuantumSl2.MarkovTrace
import Canon.Lemmas.QuantumSl2.TiltingModular
import Canon.Lemmas.QuantumSl2.VerlindeFusion

/-!
# Tensor powers of the fundamental object of the Verlinde category

Let `q ^ 2 = s ^ 4` be a primitive root of unity of order `ℓ = K + 2` and `V` the fundamental
object of the quotient of the tilting modules.

* `QuantumSl2.VerlindeCat.hom_weylSeq_tensorPow_eq_zero`,
  `QuantumSl2.VerlindeCat.hom_tensorPow_eq_zero`: powers of different parity have no non-zero
  morphisms between them.
* `QuantumSl2.VerlindeCat.nonempty_retract_weylSeq_tensorPow`: `W_c` is a retract of `V^{⊗c}`.
* `QuantumSl2.VerlindeCat.exists_markov_trace`: the endomorphism algebras of the powers carry
  normalised Markov traces.
-/

namespace QuantumSl2.VerlindeCat

open CategoryTheory MonoidalCategory Limits CategoryTheory.Semisimple BraidRep

universe u

/-- A linear functor and an isomorphism onto an object in its image give a homomorphism of
endomorphism algebras, by conjugation. -/
theorem exists_algHom_conj {k : Type*} [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {D : Type*} [Category D] [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Additive]
    [F.Linear k] {X : C} {Y : D} (φ : Y ≅ F.obj X) :
    ∃ ψ : End X →ₐ[k] End Y, ∀ f : X ⟶ X, ψ f = φ.hom ≫ F.map f ≫ φ.inv :=
  ⟨{ toFun := fun f => φ.hom ≫ F.map f ≫ φ.inv
     map_one' := by simp [End.one_def]
     map_mul' := fun f g => by simp [End.mul_def]
     map_zero' := by simp
     map_add' := fun f g => by
       rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add]
     commutes' := fun r => by
       change φ.hom ≫ F.map (r • 𝟙 X) ≫ φ.inv = r • 𝟙 Y
       rw [F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
         φ.hom_inv_id] }, fun _ => rfl⟩

variable {k : Type u} [Field k] {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
  (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) (K : ℕ) (hK : K + 2 = ℓ)

include hK in
/-- A morphism from `W_c` to `V^{⊗m}` is zero unless `c` and `m` have the same parity. -/
theorem hom_weylSeq_tensorPow_eq_zero : ∀ (m : ℕ) (c : Fin (K + 1)), ¬ (c : ℕ) ≡ m [MOD 2] →
    ∀ f : weylSeq hℓ hs c ⟶ tensorPow (fundamental s) m, f = 0
  | 0, c, hc, f => by
    obtain ⟨e⟩ := nonempty_weylSeq_zero_iso hℓ hs
    have h0 : (c : ℕ) ≠ 0 := fun h => hc (by rw [h])
    have := hom_weylSeq_eq_zero hℓ hs h0 (by omega) (by omega) (f ≫ e.inv)
    exact (Category.comp_id f).symm.trans (((congrArg (f ≫ ·) e.inv_hom_id).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) this).trans zero_comp)))
  | m + 1, c, hc, f => by
    obtain ⟨D⟩ := nonempty_decomposition_weylSeq hℓ hs K hK (tensorPow (fundamental s) m)
    have h1 : ∀ j, (f ≫ fundamental s ◁ D.π j) ≫ fundamental s ◁ D.ι j = 0 := fun j => by
      by_cases hj : ((D.idx j : ℕ)) ≡ m [MOD 2]
      · have hd : ¬ ((c : ℕ) = (D.idx j : ℕ) + 1 ∨ (c : ℕ) + 1 = (D.idx j : ℕ)) := by
          rintro (h | h) <;> unfold Nat.ModEq at hc hj <;> omega
        have hr := finrank_hom_weylSeq_fundamental_tensor hℓ hs K hK c (D.idx j) (by omega)
          (by omega)
        rw [if_neg hd] at hr
        have := finite_hom_weylSeq hℓ hs K hK c (by omega)
          (fundamental s ⊗ weylSeq hℓ hs (D.idx j))
        have := Module.finrank_zero_iff.1 hr
        rw [Subsingleton.elim (f ≫ fundamental s ◁ D.π j) 0, zero_comp]
      · rw [hom_weylSeq_tensorPow_eq_zero m (D.idx j) hj (D.ι j),
          MonoidalPreadditive.whiskerLeft_zero, comp_zero]
    have e0 : f = ∑ j, (f ≫ fundamental s ◁ D.π j) ≫ fundamental s ◁ D.ι j := by
      have e1 : fundamental s ◁ (∑ j, D.π j ≫ D.ι j) = ∑ j, fundamental s ◁ D.π j ≫ fundamental s ◁ D.ι j :=
        (whiskerLeft_sum _ _ _).trans
          (Finset.sum_congr rfl fun j _ => MonoidalCategory.whiskerLeft_comp _ _ _)
      rw [D.total, MonoidalCategory.whiskerLeft_id] at e1
      refine (Category.comp_id f).symm.trans ((congrArg (f ≫ ·) e1).trans ?_)
      exact (Preadditive.comp_sum _ _ _).trans
        (Finset.sum_congr rfl fun j _ => (Category.assoc _ _ _).symm)
    exact e0.trans (Finset.sum_eq_zero fun j _ => h1 j)

include hℓ hs hK in
/-- Powers of the fundamental object of different parity have no non-zero morphisms between
them. -/
theorem hom_tensorPow_eq_zero {m m' : ℕ} (h : ¬ m ≡ m' [MOD 2])
    (f : tensorPow (fundamental s) m ⟶ tensorPow (fundamental s) m') : f = 0 := by
  obtain ⟨D⟩ := nonempty_decomposition_weylSeq hℓ hs K hK (tensorPow (fundamental s) m)
  rw [← Category.id_comp f, ← D.total, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : ((D.idx j : ℕ)) ≡ m [MOD 2]
  · rw [Category.assoc, hom_weylSeq_tensorPow_eq_zero hℓ hs K hK m' (D.idx j)
      (fun h' => h (hj.symm.trans h')) (D.ι j ≫ f), comp_zero]
  · rw [hom_weylSeq_tensorPow_eq_zero hℓ hs K hK m (D.idx j) hj (D.ι j), comp_zero, zero_comp]

include hK in
/-- The object `W_c` is a retract of `V^{⊗c}`, for `c ≤ K`. -/
theorem nonempty_retract_weylSeq_tensorPow : ∀ c : ℕ, c ≤ K →
    Nonempty (Retract (weylSeq hℓ hs c) (tensorPow (fundamental s) c))
  | 0, _ => by
    obtain ⟨e⟩ := nonempty_weylSeq_zero_iso hℓ hs
    exact ⟨⟨e.hom, e.inv, e.hom_inv_id⟩⟩
  | c + 1, hc => by
    obtain ⟨R⟩ := nonempty_retract_weylSeq_tensorPow c (by omega)
    have hr := finrank_hom_weylSeq_fundamental_tensor hℓ hs K hK (c + 1) c hc (by omega)
    rw [if_pos (Or.inl rfl)] at hr
    have := Module.nontrivial_of_finrank_pos (R := k) (by rw [hr]; exact one_pos)
    obtain ⟨f, hf⟩ := exists_ne (0 : weylSeq hℓ hs (c + 1) ⟶ fundamental s ⊗ weylSeq hℓ hs c)
    obtain ⟨D⟩ := nonempty_decomposition_weylSeq hℓ hs K hK (fundamental s ⊗ weylSeq hℓ hs c)
    obtain ⟨j, hj⟩ : ∃ j, f ≫ D.π j ≠ 0 := by
      by_contra hall
      simp only [ne_eq, not_exists, not_not] at hall
      refine hf ?_
      rw [← Category.comp_id f, ← D.total, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, hall j, zero_comp]
    have hij : (D.idx j : ℕ) = c + 1 := by
      by_contra hne
      exact hj (hom_weylSeq_eq_zero hℓ hs (Ne.symm hne) (by omega) (by omega) _)
    have e : weylSeq hℓ hs (c + 1) = weylSeq hℓ hs (D.idx j) := by rw [hij]
    exact ⟨(Retract.ofIso (eqToIso e)).trans
      ((⟨D.ι j, D.π j, D.ι_π j⟩ : Retract (weylSeq hℓ hs (D.idx j))
        (fundamental s ⊗ weylSeq hℓ hs c)).trans
        ⟨fundamental s ◁ R.i, fundamental s ◁ R.r,
          (MonoidalCategory.whiskerLeft_comp (fundamental s) R.i R.r).symm.trans
            ((congrArg (fundamental s ◁ ·) R.retract).trans
              (MonoidalCategory.whiskerLeft_id _ _))⟩)⟩

include hℓ hs in
/-- **A Markov trace on the tensor powers of the fundamental object.** When `s ^ 4 ≠ -1` the
endomorphism algebra of each power carries a normalised trace with the Markov property for the
Temperley–Lieb generators with the inverse of the loop value `-s² - s⁻²`. -/
theorem exists_markov_trace (h4 : (s : k) ^ 4 ≠ -1) (n : ℕ) :
    letI := exactPairing s
    ∃ τ : End (tensorPow (fundamental s) (n + 1)) →ₗ[k] k,
      τ 1 = 1 ∧ (∀ x y, τ (x * y) = τ (y * x)) ∧
      ∀ j : Fin n, ∀ x ∈ Algebra.adjoin k (tlEnd (fundamental s) n '' {i | j < i}),
        τ (x * tlEnd (fundamental s) n j) = (-((s : k) ^ 2) - (s : k)⁻¹ ^ 2)⁻¹ * τ x := by
  let _ := exactPairing s
  let _ := FundamentalQuotient.exactPairing s
  let F := toFundamentalQuotient hℓ hs
  let φ : tensorPow (FundamentalQuotient.fundamental s) (n + 1) ≅
      F.obj (tensorPow (fundamental s) (n + 1)) := tensorPowIso F (fundamental s) (n + 1)
  obtain ⟨ψ, hψ₀⟩ := exists_algHom_conj (k := k) F φ
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  have hψ : ∀ i, ψ (tlEnd (fundamental s) n i) = tlEnd (FundamentalQuotient.fundamental s) n i := by
    intro i
    let g : End (tensorPow (fundamental s) (n + 1)) := (gen (fundamental s) n i).hom
    let g' : End (tensorPow (FundamentalQuotient.fundamental s) (n + 1)) :=
      (gen (FundamentalQuotient.fundamental s) n i).hom
    have hV : g = (s : k) • (1 : End _) + (s : k)⁻¹ • tlEnd (fundamental s) n i :=
      gen_hom_eq (k := k) (V := fundamental s) (braiding_fundamental s) n i
    have hQ : g' = (s : k) • (1 : End _) +
        (s : k)⁻¹ • tlEnd (FundamentalQuotient.fundamental s) n i :=
      gen_hom_eq (k := k) (V := FundamentalQuotient.fundamental s)
        (FundamentalQuotient.braiding_fundamental s) n i
    have hg : ψ g = g' := by
      rw [hψ₀]
      exact (Category.assoc _ _ _).symm.trans
        ((Iso.comp_inv_eq φ).2 (map_gen F (fundamental s) n i))
    have hU : tlEnd (fundamental s) n i = (s : k) • (g - (s : k) • (1 : End _)) := by
      rw [hV, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs0, one_smul]
    have hU' : tlEnd (FundamentalQuotient.fundamental s) n i =
        (s : k) • (g' - (s : k) • (1 : End _)) := by
      rw [hQ, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs0, one_smul]
    rw [hU, hU', map_smul, map_sub, map_smul, map_one, hg]
  obtain ⟨τ, hτ1, hτc, hτM, -⟩ := FundamentalQuotient.exists_markov_trace s h4 n
  refine ⟨τ.comp ψ.toLinearMap, ?_, fun x y => ?_, fun j x hx => ?_⟩
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, hτ1]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul ψ, map_mul ψ, hτc]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul ψ, hψ]
    refine hτM j (ψ x) ?_
    have himg : ψ '' (tlEnd (fundamental s) n '' {i | j < i}) =
        tlEnd (FundamentalQuotient.fundamental s) n '' {i | j < i} := by
      rw [Set.image_image]
      simp only [hψ]
    rw [← himg, ← AlgHom.map_adjoin]
    exact ⟨x, hx, rfl⟩

end QuantumSl2.VerlindeCat
