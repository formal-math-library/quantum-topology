import Canon.Lemmas.MatrixFactorization.WeightDecomposition
import Canon.MatrixFactorization.Equivariant.Cochain

/-!
# Weights of rational representations of `G × B^ℓ × T_sc`

The regular functions on `G × B^ℓ × T_sc` restrict to combinations of characters on the torus
`T^ℓ × T_sc`. So a rational representation is the direct sum of the weight spaces of that torus,
with natural projections.
-/

noncomputable section

open Matrix

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The inclusion of the torus `T^ℓ × T_sc`. -/
def torusIncl (G : Type) [Group G] (n ℓ : ℕ) : (Fin ℓ → Fin n → ℂˣ) × (ℂˣ × ℂˣ) →* EquivGroup G n ℓ :=
  (strongIncl G n ℓ).comp (MonoidHom.inr G _)

/-- A regular function restricted to the torus is a combination of characters. -/
theorem comp_torusIncl_mem_characterRing {f : EquivGroup G n ℓ → ℂ}
    (hf : f ∈ equivGroupRing R₀ n ℓ) :
    (fun s => f (torusIncl G n ℓ s)) ∈
      characterRing ℂ ((Fin ℓ → Fin n → ℂˣ) × (ℂˣ × ℂˣ)) := by
  induction hf using Algebra.adjoin_induction with
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  | mem x hx =>
    let c (k : Fin ℓ) (i : Fin n) : (Fin ℓ → Fin n → ℂˣ) × (ℂˣ × ℂˣ) →* ℂˣ :=
      (Pi.evalMonoidHom (fun _ : Fin n => ℂˣ) i).comp
        ((Pi.evalMonoidHom (fun _ : Fin ℓ => Fin n → ℂˣ) k).comp (MonoidHom.fst _ _))
    let q : (Fin ℓ → Fin n → ℂˣ) × (ℂˣ × ℂˣ) →* ℂˣ :=
      (MonoidHom.fst _ _).comp (MonoidHom.snd _ _)
    let t : (Fin ℓ → Fin n → ℂˣ) × (ℂˣ × ℂˣ) →* ℂˣ :=
      (MonoidHom.snd _ _).comp (MonoidHom.snd _ _)
    rcases hx with ((⟨b, -, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨⟨k, i⟩, rfl⟩) | hx
    · exact Subalgebra.algebraMap_mem _ (b 1)
    · by_cases hij : i = j
      · subst hij
        convert character_mem_characterRing ((Units.coeHom ℂ).comp (c k i)) using 1
        funext s
        simp [torusIncl, strongIncl, c]
      · convert Subalgebra.zero_mem (characterRing ℂ ((Fin ℓ → Fin n → ℂˣ) × (ℂˣ × ℂˣ))) using 1
        funext s
        simp [torusIncl, strongIncl, diagonal_apply_ne _ hij]
    · convert character_mem_characterRing ((Units.coeHom ℂ).comp (c k i)⁻¹) using 1
      funext s
      simp [torusIncl, strongIncl, c]
    · rcases hx with rfl | rfl | rfl | rfl
      · exact character_mem_characterRing ((Units.coeHom ℂ).comp q)
      · convert character_mem_characterRing ((Units.coeHom ℂ).comp q⁻¹) using 1
        funext s
        simp [torusIncl, strongIncl, q]
      · exact character_mem_characterRing ((Units.coeHom ℂ).comp t)
      · convert character_mem_characterRing ((Units.coeHom ℂ).comp t⁻¹) using 1
        funext s
        simp [torusIncl, strongIncl, t]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A rational representation is the sum of the weight spaces of the torus `T^ℓ × T_sc`. -/
theorem IsRationalRep.iSup_weightVectors {ρ : Representation ℂ (EquivGroup G n ℓ) W}
    (hρ : IsRationalRep R₀ ρ) : ⨆ χ, weightVectors (ρ.comp (torusIncl G n ℓ)) χ = ⊤ := by
  refine eq_top_iff.2 fun v _ => mem_iSup_weightVectors ?_
  have h := comp_mem_regularMaps (R' := characterRing ℂ _) (torusIncl G n ℓ)
    (fun f hf => comp_torusIncl_mem_characterRing hf) (hρ v)
  refine regularMaps_induction (P := fun f => f ∈ Submodule.span ℂ _) h ?_ ?_
  · exact fun a ha w => smul_mem_span_characters ha w
  · exact fun f g hf hg => Submodule.add_mem _ hf hg

end MatrixFactorization
