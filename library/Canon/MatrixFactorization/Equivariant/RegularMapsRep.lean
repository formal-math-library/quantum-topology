import Canon.MatrixFactorization.Equivariant.FibreModule

/-!
# Regular maps with values in a representation

The regular maps from a space with an action of `G × B^ℓ × T_sc` to a rational representation of
this group form a rational representation, in which `h` carries `f` to `p ↦ h (f (h⁻¹ p))`.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {W : Type*} [AddCommGroup W]
  [Module ℂ W]

/-- The action on the regular maps from a space to a representation. -/
def regularMapsRep (F : BorelSpace G R₀ n ℓ) (ρ : Representation ℂ (EquivGroup G n ℓ) W) :
    Representation ℂ (EquivGroup G n ℓ) (regularMaps F.ring W) where
  toFun h := (F.mapRep ρ h).restrict fun _ => BorelSpace.mapRep_mem_regularMaps h
  map_one' := LinearMap.ext fun f => Subtype.ext (LinearMap.congr_fun (map_one (F.mapRep ρ)) f.1)
  map_mul' g h := LinearMap.ext fun f =>
    Subtype.ext (LinearMap.congr_fun (map_mul (F.mapRep ρ) g h) f.1)

theorem regularMapsRep_apply (F : BorelSpace G R₀ n ℓ)
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (h : EquivGroup G n ℓ)
    (f : regularMaps F.ring W) (p : F.Point) :
    (regularMapsRep F ρ h f).1 p = ρ h (f.1 (h⁻¹ • p)) :=
  rfl

theorem isRationalRep_regularMapsRep (F : BorelSpace G R₀ n ℓ)
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ) :
    IsRationalRep R₀ (regularMapsRep F ρ) := fun f => by
  refine codRestrict_mem_regularMaps (f := fun h => F.mapRep ρ h f.1) ?_
    fun h => BorelSpace.mapRep_mem_regularMaps h f.2
  refine regularMaps_induction (P := fun f => (fun h => F.mapRep ρ h f) ∈
    regularMaps (equivGroupRing R₀ n ℓ) (F.Point → W)) f.2 (fun a ha v => ?_) fun f g hf hg => ?_
  · have h₁ : (fun (h : EquivGroup G n ℓ) (p : F.Point) => a (h⁻¹ • p)) ∈
        regularMaps (equivGroupRing R₀ n ℓ) (F.Point → ℂ) :=
      curry_mem_regularMaps (prodRing_comp_fst (fun h => h⁻¹)
        (fun _ hf => inv_mem_equivGroupRing F.regular_inv hf) (F.regular_smul a ha))
    have := bilinear_mem_regularMaps
      (LinearMap.mk₂ ℂ (fun (c : F.Point → ℂ) (u : W) => fun p => c p • u)
        (fun c d u => funext fun p => add_smul (c p) (d p) u)
        (fun r c u => funext fun p => mul_smul r (c p) u)
        (fun c u u' => funext fun p => smul_add (c p) u u')
        (fun r c u => funext fun p => smul_comm (c p) r u)) h₁ (hρ v)
    convert this using 2 with h
    funext p
    simp
  · simp only [map_add]
    exact add_mem hf hg

end MatrixFactorization
