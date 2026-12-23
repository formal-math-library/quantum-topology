import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagExterior
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagFirst
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TransferExponent

/-!
# The monomial of the torsion of a set of faces

Let faces with incidences exact above each face be twisted by additive exponents `G`, and let the
flags that start in an upward closed set `q` be the simplices of a subdivision whose twisted
complex has, up to sign, a fixed monomial times the Alexander–Conway function as torsion. These
flags read by their first faces have the torsion of `q` at the inverse point. So when `q` has their
torsion times the monomial of exponent `2k`, it has the monomial of exponent `k` times that
function.

## Main results

* `Canon.EndingFlag.exists_sign_torsion_eq_exp_mul`
-/

noncomputable section

open Complex
open Canon.BasedChainComplex (IsSquareZero twist ofFaces)

namespace Canon.EndingFlag

variable {ι : Type*} {lt : ι → ι → Prop} {q : ι → Prop}

variable [Fintype ι] {m : ℕ} {dim : ι → ℕ} {d : ι → ι → ℤ} {o : ι → ℤ} [Fintype (Subtype q)]
  [Fintype {f : EndingFlag lt q m // q f.first}] {V : Type} [LinearOrder V]
  {τ : Type*} [Fintype τ] {deg' : τ → ℕ} {simplex : τ → Finset V} {L : Link}

/-- A set of faces twisted by exponents `G`, whose torsion is that of the flags starting in it read
by their first faces times the monomial of exponent `2k`, has up to sign the monomial of exponent
`k` times the Alexander–Conway function, when those flags are simplices with a fixed monomial
times it as twisted torsion. -/
theorem exists_sign_torsion_eq_exp_mul (hE : IsExactAbove lt dim m d o) (hodd : Odd m)
    (hq : ∀ {r s}, q r → lt r s → q s) {G : ι → ι → Fin L.numComponents → ℤ}
    (hG₀ : ∀ r, G r r = 0)
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f)
    {v : ι → V} (hv : Function.Injective v)
    (φ : {f : EndingFlag lt q m // q f.first} ≃ τ) (hφ : ∀ r, deg' (φ r) = r.1.deg)
    (hsimplex : ∀ r, simplex (φ r) = Finset.univ.image (v ∘ r.1.seq rfl))
    (g : τ → τ → Fin L.numComponents → ℤ)
    (B : {f : EndingFlag lt q m // q f.first} → Fin L.numComponents → ℤ)
    (hgB : ∀ r s : {f : EndingFlag lt q m // q f.first}, incidence r.1 s.1 ≠ 0 →
      g (φ r) (φ s) = -G s.1.first r.1.first + B r - B s)
    (ha : ∀ u, IsSquareZero deg'
      (twist (fun r s => simplexIncidence (simplex r) (simplex s))
        fun r s => exponentChar u (g r s) : τ → τ → ℂ))
    (hcells : ∃ v : Fin L.numComponents → ℤ, ∀ u : Fin L.numComponents → ℂ,
      (∀ i, exp (2 * u i) ≠ 1) →
      ((ofFaces deg' _ (ha u)).IsAcyclic ↔ f u ≠ 0) ∧
        ∀ h : (ofFaces deg' _ (ha u)).IsAcyclic, ∃ ε : ℤˣ,
          h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u)
    (hC : ∀ u, IsSquareZero (fun s : Subtype q => dim s)
      fun r s => (twist d (fun r s => exponentChar u (G r s)) r s : ℂ))
    (hD : ∀ u, IsSquareZero (fun r : {f : EndingFlag lt q m // q f.first} => r.1.deg)
      fun r s => (twist incidence (fun r s => exponentChar u (-G s.first r.first)) r.1 s.1 : ℂ))
    {k : Fin L.numComponents → ℤ}
    (hlast : ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ((ofFaces _ _ (hC u)).IsAcyclic ↔ (ofFaces _ _ (hD u)).IsAcyclic) ∧
        ∃ ε : ℤˣ, ∀ (hC' : (ofFaces _ _ (hC u)).IsAcyclic) (hD' : (ofFaces _ _ (hD u)).IsAcyclic),
          hC'.torsion = ((ε : ℤ) : ℂ) * exp (2 * ∑ i, (k i : ℂ) * u i) * hD'.torsion)
    {u : Fin L.numComponents → ℂ} (hu : ∀ i, exp (2 * u i) ≠ 1) :
    ((ofFaces _ _ (hC u)).IsAcyclic ↔ f u ≠ 0) ∧ ∀ h : (ofFaces _ _ (hC u)).IsAcyclic,
      ∃ ε : ℤˣ, h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u := by
  have : IsTrans ι lt := ⟨fun _ _ _ => hE.trans⟩
  obtain ⟨w, hw⟩ := exists_exponent_torsion_first hv (fun h => hE.deg_lt h) φ hφ hsimplex
    (fun r s => -G r s) g B hgB ha hcells hD
  refine BasedChainComplex.exists_sign_torsion_eq_exp_mul_of_transfers
    (C := fun u => ofFaces _ _ (hC u)) (E := fun u => ofFaces _ _ (hD u)) (v := w) hf hw hlast
    (fun z _ => ?_) hu
  have hneg : ∀ e, exponentChar z (-e) = exponentChar (-z) e := exponentChar_neg z
  have hD' : IsSquareZero (fun r : {f : EndingFlag lt q m // q f.first} => r.1.deg)
      fun r s => (twist incidence (fun r s => exponentChar (-z) (G s.first r.first)) r.1 s.1 : ℂ) :=
    by simpa only [hneg] using hD z
  obtain ⟨-, ε, hε⟩ := exists_sign_torsion_first (w := fun r s => exponentChar (-z) (G r s)) hE hq
    (fun _ => id) (fun r => by rw [hG₀, AddChar.map_zero_eq_one]) hodd (hC (-z)) hD'
  have hsame : ofFaces _ _ (hD z) = ofFaces _ _ hD' := by simp only [hneg]
  refine ⟨ε, fun h h' => ?_⟩
  have := hε h (hsame ▸ h')
  convert this using 2

end Canon.EndingFlag
