/-
Representations of the specialised De Concini-Kac form over a larger field.
-/
import Canon.Lemmas.QuantumGroup.DCK.PresentedInjective
import Canon.Lemmas.QuantumGroup.DCK.RegularPoint

/-!
# Representations of the specialised form over a larger field

Let `E` be a field over `k`.  A `k`-linear representation of the specialised De Concini–Kac form
over `k` in an `E`-algebra extends to the specialised form over `E`, with the same generators and
root vectors.

## Main results

* `QuantumGroup.Uq.exists_extendScalars`, `QuantumGroup.Uq.map_rootVector_extendScalars`: the
  extension.
* `QuantumGroup.Uq.pow_length_le_finrank_extendScalars`: the dimension over `E` of modules at
  regular points of the torus is at least `l ^ N`.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace Uq

open Triangular

variable {I : Type*} {k E A : Type*} [Field k] [Field E] [Algebra k E] [Ring A]
  [Algebra k A] [Algebra E A] [IsScalarTower k E A] {C : CartanDatum I} {ζ : kˣ}

/-- The string of an element, over a larger field. -/
theorem qString_algebraMap (ρ p : k) (x z : A) (m : ℕ) :
    qString (algebraMap k E ρ) (algebraMap k E p) x z m = qString ρ p x z m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [qString_succ, qString_succ, ih, ← map_pow, ← map_mul, algebraMap_smul]

/-- Algebra maps carry strings to strings. -/
theorem map_qString {B : Type*} [Ring B] [Algebra k B] (f : B →ₐ[k] A) (ρ p : k) (x z : B) (m : ℕ) :
    f (qString ρ p x z m) = qString ρ p (f x) (f z) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [qString_succ, qString_succ, map_sub, map_smul, map_mul, map_mul, ih]

/-- The Serre expression of two elements, over a larger field. -/
theorem qSerre_algebraMap (u : kˣ) (n : ℕ) (x z : A) :
    qSerre E (Units.map (algebraMap k E : k →* E) u) n x z = qSerre k u n x z := by
  rw [qSerre, qSerre]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← map_qBinomial u (algebraMap k E), ← algebraMap_smul E ((-1) ^ l * qBinomial u n l)]
  simp

/-- The relations over the larger field hold for the generators of the specialised form. -/
theorem isRep_extendScalars (hζ : IsGoodValue C ζ) (σ : deConciniKacSpecialization k C ζ →ₐ[k] A) :
    IsRep (serreDatum E (Units.map (algebraMap k E : k →* E) ζ) (RootDatum.rootLattice C))
      (fun i => σ (deConciniKacSpecialization.E k C ζ i))
      (fun i => σ (deConciniKacSpecialization.F k C ζ i))
      (fun μ => σ (deConciniKacSpecialization.K k C ζ μ)) := by
  have h := isRep_spec hζ
  have hz (n : ℤ) : (((Units.map (algebraMap k E : k →* E) ζ) ^ n : Eˣ) : E) =
      algebraMap k E ((ζ ^ n : kˣ) : k) := by
    rw [← map_zpow]
    rfl
  exact
  { g_zero := by rw [h.g_zero, map_one]
    g_add := fun μ ν => by rw [h.g_add, map_mul]
    g_e := fun μ i => by
      rw [← map_mul, h.g_e, map_smul, map_mul]
      exact (algebraMap_smul E _ _).symm.trans (congrArg (· • _) (hz _).symm)
    g_f := fun μ i => by
      rw [← map_mul, h.g_f, map_smul, map_mul]
      exact (algebraMap_smul E _ _).symm.trans (congrArg (· • _) (hz _).symm)
    e_f := fun i => by
      rw [← map_mul, h.e_f, map_add, map_smul, map_mul, map_sub]
      refine congrArg _ ((algebraMap_smul E _ _).symm.trans (congrArg (· • _) ?_))
      simp [serreDatum]
    e_f_ne := fun i j hij => by rw [← map_mul, h.e_f_ne i j hij, map_mul]
    serre_e := fun i j hij => by
      have e := congrArg σ ((serreDatum_serre hij _ _).symm.trans (h.serre_e i j hij))
      rw [map_qSerre, map_zero, ← qSerre_algebraMap (E := E)] at e
      rw [serreDatum_serre hij, ← e, map_pow]
    serre_f := fun i j hij => by
      have e := congrArg σ ((serreDatum_serre hij _ _).symm.trans (h.serre_f i j hij))
      rw [map_qSerre, map_zero, ← qSerre_algebraMap (E := E)] at e
      rw [serreDatum_serre hij, ← e, map_pow] }

/-- The values of the braid operators over the larger field. -/
theorem map_braid_extendScalars [DecidableEq I]
    {Ψ : Uq E (Units.map (algebraMap k E : k →* E) ζ) (RootDatum.rootLattice C) →ₐ[E] A}
    {Ψ₀ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] A}
    (hE : ∀ i, Ψ (Uq.E E _ _ i) = Ψ₀ (Uq.E k ζ _ i)) (hF : ∀ i, Ψ (F E _ _ i) = Ψ₀ (F k ζ _ i))
    (hK : ∀ μ, Ψ (K E _ _ μ) = Ψ₀ (K k ζ _ μ)) (i j : I) :
    Ψ (braidE E _ C i j) = Ψ₀ (braidE k ζ C i j) ∧
      Ψ (braidF E _ C i j) = Ψ₀ (braidF k ζ C i j) := by
  have hz (n : ℕ) (m : ℤ) : ((((Units.map (algebraMap k E : k →* E) ζ) ^ n) ^ m : Eˣ) : E) =
      algebraMap k E (((ζ ^ n) ^ m : kˣ) : k) := by
    rw [← map_pow, ← map_zpow]
    rfl
  have hq (n m : ℕ) : qFactorial ((Units.map (algebraMap k E : k →* E) ζ) ^ n) m =
      algebraMap k E (qFactorial (ζ ^ n) m) := by
    rw [map_qFactorial, map_pow]
  by_cases hj : j = i
  · subst hj
    simp only [braidE, braidF, if_pos, map_neg, map_mul, hE, hF, hK]
    exact ⟨trivial, trivial⟩
  · rw [braidE, braidE, braidF, braidF, if_neg hj, if_neg hj, if_neg hj, if_neg hj, map_smul,
      map_smul, map_smul, map_smul, stringE, stringE, stringF, stringF, map_qString, map_qString,
      map_qString, map_qString, hE, hE, hF, hF, hz, hz, qString_algebraMap, qString_algebraMap, hq,
      ← map_inv₀, algebraMap_smul]
    refine ⟨rfl, .trans (congrArg (· • _) ?_) (algebraMap_smul E _ _)⟩
    simp

variable [Fintype I] [DecidableEq I]

/-- **Extension of the scalars of a representation of the specialised form.** -/
theorem exists_extendScalars (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
    (hζ' : IsGoodValue C (Units.map (algebraMap k E : k →* E) ζ))
    (σ : deConciniKacSpecialization k C ζ →ₐ[k] A) :
    ∃ ρ : deConciniKacSpecialization E C (Units.map (algebraMap k E : k →* E) ζ) →ₐ[E] A,
      (∀ i, ρ (deConciniKacSpecialization.E E C _ i) =
        σ (deConciniKacSpecialization.E k C ζ i)) ∧
      (∀ i, ρ (deConciniKacSpecialization.F E C _ i) =
        σ (deConciniKacSpecialization.F k C ζ i)) ∧
      ∀ μ, ρ (deConciniKacSpecialization.K E C _ μ) = σ (deConciniKacSpecialization.K k C ζ μ) := by
  let L (σ : deConciniKacSpecialization k C ζ →ₐ[k] A) :=
    liftOfIsRep (isRep_extendScalars (E := E) hζ σ)
  have hL (σ : deConciniKacSpecialization k C ζ →ₐ[k] A) (i j) :
      L σ (braidE E _ C i j) = σ (braidSpec hC hζ i (deConciniKacSpecialization.E k C ζ j)) ∧
      L σ (braidF E _ C i j) = σ (braidSpec hC hζ i (deConciniKacSpecialization.F k C ζ j)) := by
    have h := map_braid_extendScalars (Ψ := L σ) (Ψ₀ := σ.comp (specHom hζ)) (ζ := ζ) (C := C)
      (fun i => (liftOfIsRep_E _ i).trans (congrArg σ (specHom_E hζ i).symm))
      (fun i => (liftOfIsRep_F _ i).trans (congrArg σ (specHom_F hζ i).symm))
      (fun μ => (liftOfIsRep_K _ μ).trans (congrArg σ (specHom_K hζ μ).symm)) i j
    rw [← specHom_E hζ, ← specHom_F hζ, ← specHom_braidE hζ hC, ← specHom_braidF hζ hC]
    exact h
  have key {x} (hx : specHom hζ' x = 0) : L σ x = 0 := by
    refine map_eq_zero_of_specHom_eq_zero hC hζ' (P := fun Ψ => ∃ σ, Ψ = L σ) ?_ ?_ ⟨σ, rfl⟩ hx
    · rintro _ ⟨σ, rfl⟩ i
      exact ⟨_, ⟨σ.comp (braidSpec hC hζ i).toAlgHom, rfl⟩, fun j =>
        (liftOfIsRep_E _ j).trans (hL σ i j).1.symm⟩
    · rintro _ ⟨σ, rfl⟩
      refine ⟨σ.comp (chevalleySpec k C ζ), hom_ext (fun j => ?_) (fun j => ?_) fun μ => ?_⟩
      · rw [AlgHom.comp_apply, chevalleyHom_E, liftOfIsRep_E, liftOfIsRep_F, AlgHom.comp_apply,
          chevalleySpec_E]
      · rw [AlgHom.comp_apply, chevalleyHom_F, liftOfIsRep_E, liftOfIsRep_F, AlgHom.comp_apply,
          chevalleySpec_F]
      · rw [AlgHom.comp_apply, chevalleyHom_K, liftOfIsRep_K, liftOfIsRep_K, AlgHom.comp_apply,
          chevalleySpec_K]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : deConciniKacSpecialization E C _ →ₐ[E] A,
      ∀ x, ρ (specHom hζ' x) = L σ x := by
    have e := (specHom hζ').toRingHom.liftOfSurjective_comp_apply (specHom_surjective hζ')
      ⟨(L σ).toRingHom, fun x hx => key hx⟩
    exact ⟨⟨_, fun c => (congrArg _ ((specHom hζ').commutes c).symm).trans
      ((e _).trans ((L σ).commutes c))⟩, e⟩
  refine ⟨ρ, fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · rw [← specHom_E hζ', hρ, liftOfIsRep_E]
  · rw [← specHom_F hζ', hρ, liftOfIsRep_F]
  · rw [← specHom_K hζ', hρ, liftOfIsRep_K]

/-- An extension of a representation has the same root vectors. -/
theorem map_rootVector_extendScalars (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
    (hζ' : IsGoodValue C (Units.map (algebraMap k E : k →* E) ζ))
    {σ : deConciniKacSpecialization k C ζ →ₐ[k] A}
    {ρ : deConciniKacSpecialization E C (Units.map (algebraMap k E : k →* E) ζ) →ₐ[E] A}
    (hE : ∀ i, ρ (deConciniKacSpecialization.E E C _ i) = σ (deConciniKacSpecialization.E k C ζ i))
    (hF : ∀ i, ρ (deConciniKacSpecialization.F E C _ i) = σ (deConciniKacSpecialization.F k C ζ i))
    (hK : ∀ μ, ρ (deConciniKacSpecialization.K E C _ μ) = σ (deConciniKacSpecialization.K k C ζ μ))
    (w : List I) (r : Fin w.length) :
    ρ (deConciniKacSpecialization.posRootVector E C _ w r) =
        σ (deConciniKacSpecialization.posRootVector k C ζ w r) ∧
      ρ (deConciniKacSpecialization.negRootVector E C _ w r) =
        σ (deConciniKacSpecialization.negRootVector k C ζ w r) := by
  rw [(specRootVector_eq_foldr hζ hC w r).1, (specRootVector_eq_foldr hζ' hC w r).1,
    (specRootVector_eq_foldr hζ hC w r).2, (specRootVector_eq_foldr hζ' hC w r).2]
  induction w.take r generalizing ρ σ with
  | nil => exact ⟨hE _, hF _⟩
  | cons i u ih =>
    have h := map_braid_extendScalars (Ψ := ρ.comp (specHom hζ')) (Ψ₀ := σ.comp (specHom hζ))
      (ζ := ζ) (C := C) (fun i => by simp [specHom_E, hE]) (fun i => by simp [specHom_F, hF])
      (fun μ => by simp [specHom_K, hK]) i
    simp only [AlgHom.comp_apply, specHom_braidE _ hC, specHom_braidF _ hC, specHom_E, specHom_F]
      at h
    exact ih (ρ := ρ.comp (braidSpec hC hζ' i).toAlgHom) (σ := σ.comp (braidSpec hC hζ i).toAlgHom)
      (fun j => (h j).1) (fun j => (h j).2) fun μ => by
        change ρ (braidSpec hC hζ' i _) = σ (braidSpec hC hζ i _)
        rw [(braidSpec_self_values hC hζ' i).2.2, (braidSpec_self_values hC hζ i).2.2, hK]

/-- **Modules over a larger field at a regular point of the torus** have dimension at least
`l ^ N`, where `N` is the length of the longest word. -/
theorem pow_length_le_finrank_extendScalars [IsAlgClosed E] {V : Type*} [AddCommGroup V]
    [Module k V] [Module E V] [IsScalarTower k E V] [FiniteDimensional E V] [Nontrivial V] {l : ℕ}
    {w : List I}
    (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
    (ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End E V)
    (hE : ∀ r, ρ (deConciniKacSpecialization.posRootVector k C ζ w r ^ l) = 0)
    (hF : ∀ r, ρ (deConciniKacSpecialization.negRootVector k C ζ w r ^ l) = 0)
    (t : (I →₀ ℤ) → E)
    (hK : ∀ μ, ρ (deConciniKacSpecialization.K k C ζ μ ^ l) = algebraMap E _ (t μ))
    (ht : ∀ r, t (C.wordRoot w r) ^ 2 ≠ 1) : l ^ w.length ≤ Module.finrank E V := by
  have hζ' : IsPrimitiveRoot ((Units.map (algebraMap k E : k →* E) ζ : Eˣ) : E) l :=
    hζ.map_of_injective (algebraMap k E).injective
  have hg := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  have hg' := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ'
  obtain ⟨ρ', h₁, h₂, h₃⟩ := exists_extendScalars hC hg hg' ρ
  have h := map_rootVector_extendScalars hC hg hg' h₁ h₂ h₃ w
  refine pow_length_le_finrank hC hl hodd hd hζ' hw ρ' (fun r => ?_) (fun r => ?_) t (fun μ => ?_)
    ht
  · rw [map_pow, (h r).1, ← map_pow, hE]
  · rw [map_pow, (h r).2, ← map_pow, hF]
  · rw [map_pow, h₃, ← map_pow, hK]

end Uq

end QuantumGroup

end
