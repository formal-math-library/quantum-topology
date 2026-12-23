/-
The universal central extension of a surface group read in the punctured surface.
-/
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Surface.PuncturedExtension

/-!
# The extension of a surface group read in the punctured surface

For a point `p` of a space `S` and a point `q` off it, the quotient of `π₁(S ∖ p, q)` by the
commutators with the kernel of its map to `π₁(S, q)`, and the automorphism of this quotient given
by a homeomorphism of `S` fixing `p` and a path back to `q`.
-/

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S]

variable {p : S} {q : ({p}ᶜ : Set S)}

/-- A homeomorphism of `S` fixing the puncture, with a path `γ` in `S ∖ p` from the image of `q`
back to `q`, preserves the loops that are null-homotopic in `S`. -/
theorem map_punctureKernel (F : ({p}ᶜ : Set S) ≃ₜ ({p}ᶜ : Set S)) (f : S ≃ₜ S)
    (hF : ∀ x, (F x : S) = f x) (γ : Path (F q) q) :
    (punctureKernel p q).map (F.mulAutFundamentalGroup γ).toMonoidHom = punctureKernel p q := by
  let ι : C(({p}ᶜ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩
  have key : ∀ y, (F.mulAutFundamentalGroup γ y ∈ punctureKernel p q ↔ y ∈ punctureKernel p q) := by
    intro y
    have hnat : FundamentalGroup.map ι q (F.mulAutFundamentalGroup γ y).unop =
        FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map ι.continuous)
          (FundamentalGroup.map (ι.comp F) q y.unop) := by
      rw [FundamentalGroup.map_comp_apply]
      exact FundamentalGroup.map_fundamentalGroupMulEquivOfPath ι γ _
    have hcomp : ∀ k : C(({p}ᶜ : Set S), S), k = (f : C(S, S)).comp ι →
        (FundamentalGroup.map k q y.unop = 1 ↔ FundamentalGroup.map ι q y.unop = 1) := by
      rintro k rfl
      rw [FundamentalGroup.map_comp_apply]
      exact (FundamentalGroup.map_homeomorph_bijective f _).injective.eq_iff' (map_one _)
    have hmem : ∀ z : FundamentalGroup.Concat ({p}ᶜ : Set S) q,
        z ∈ punctureKernel p q ↔ FundamentalGroup.map ι q z.unop = 1 := fun z => by
      change MulOpposite.op (FundamentalGroup.mapOfEq ι rfl z.unop) = 1 ↔ _
      rw [MulOpposite.op_eq_one_iff, FundamentalGroup.mapOfEq_apply]
      simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
    rw [hmem, hmem, hnat, MulEquiv.map_eq_one_iff, hcomp _ (ContinuousMap.ext hF)]
  ext y
  rw [Subgroup.mem_map]
  exact ⟨fun ⟨z, hz, e⟩ => e ▸ (key z).2 hz, fun hy =>
    ⟨(F.mulAutFundamentalGroup γ).symm y, (key _).1 (by rwa [MulEquiv.apply_symm_apply]),
      (F.mulAutFundamentalGroup γ).apply_symm_apply y⟩⟩

/-- The automorphism of `π̃₁(S)` given by a homeomorphism of `S` fixing the puncture and a path
in `S ∖ p` from the image of `q` back to `q`. -/
def puncturedExtensionAut (F : ({p}ᶜ : Set S) ≃ₜ ({p}ᶜ : Set S)) (f : S ≃ₜ S)
    (hF : ∀ x, (F x : S) = f x) (γ : Path (F q) q) : MulAut (PuncturedExtension p q) :=
  QuotientGroup.congr _ _ (F.mulAutFundamentalGroup γ) <| by
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _
      (F.mulAutFundamentalGroup γ).surjective]
    exact congrArg _ (map_punctureKernel F f hF γ)

end Surface
