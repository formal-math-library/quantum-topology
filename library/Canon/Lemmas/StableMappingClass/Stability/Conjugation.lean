/-
Conjugation acts as the identity on group homology in every degree.
-/
import Canon.Lemmas.StableMappingClass.Stability.DimensionShift
import Canon.Lemmas.StableMappingClass.Stability.PermutationModule

/-!
# Conjugation and group homology

The pair of the conjugation by `h` and the action of `h` on a representation induces the identity
of group homology.  In degree zero this is the definition of coinvariants; the step is dimension
shifting along the free cover.
-/

open CategoryTheory Limits groupHomology

noncomputable section

namespace StableMappingClass.GroupStability

variable {k G : Type} [CommRing k] [Group G]

/-- The action of `h` as a map onto the representation twisted by conjugation. -/
def conjHom (h : G) (A : Rep.{0} k G) :
    A ⟶ Rep.res (MulAut.conj h).toMonoidHom A :=
  Rep.ofHom ⟨A.ρ h, fun g => LinearMap.ext fun a => by
    change A.ρ h (A.ρ g a) = A.ρ (h * g * h⁻¹) (A.ρ h a)
    simp [mul_assoc]⟩

/-- The action of `h` commutes with maps of representations. -/
theorem conjHom_naturality (h : G) {A B : Rep.{0} k G} (f : A ⟶ B) :
    conjHom h A ≫ (Rep.resFunctor (MulAut.conj h).toMonoidHom).map f = f ≫ conjHom h B := by
  ext a
  exact Rep.hom_comm_apply f h a

/-- The identity commutes with maps of representations. -/
theorem id_naturality {A B : Rep.{0} k G} (f : A ⟶ B) :
    (𝟙 A : A ⟶ Rep.res (MonoidHom.id G) A) ≫ (Rep.resFunctor (MonoidHom.id G)).map f =
      f ≫ (𝟙 B : B ⟶ Rep.res (MonoidHom.id G) B) := by
  ext a
  rfl

/-- The short complex of the free cover and its kernel. -/
abbrev coverSequence (A : Rep.{0} k G) : ShortComplex (Rep.{0} k G) :=
  ShortComplex.mk (kernel.ι (freeCover A)) (freeCover A) (kernel.condition _)

/-- The free cover with its kernel is short exact. -/
theorem coverSequence_shortExact (A : Rep.{0} k G) : (coverSequence A).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  mono_f := inferInstanceAs (Mono (kernel.ι (freeCover A)))
  epi_g := (Rep.epi_iff_surjective _).2 (freeCover_surjective A)

/-- The free cover has no homology in positive degrees. -/
theorem isZero_groupHomology_cover (A : Rep.{0} k G) (n : ℕ) :
    IsZero (groupHomology (coverSequence A).X₂ (n + 1)) :=
  isZero_groupHomology_permRep (q := fun g => g) (fun _ _ => rfl) n

/-- **Conjugation acts as the identity on group homology.** -/
theorem map_conjHom (h : G) : ∀ (n : ℕ) (A : Rep.{0} k G),
    map (MulAut.conj h).toMonoidHom (conjHom h A) n = map (MonoidHom.id G) (𝟙 A) n := by
  intro n
  induction n with
  | zero =>
    intro A
    rw [map_id, ← cancel_epi (H0π A), H0π_comp_map, Category.comp_id]
    ext a
    refine (ModuleCat.mono_iff_injective (H0Iso A).hom).1 inferInstance ?_
    exact (H0π_comp_H0Iso_hom_apply A _).trans
      ((Representation.Coinvariants.mk_self_apply A.ρ h a).trans
        (H0π_comp_H0Iso_hom_apply A _).symm)
  | succ n ih =>
    intro A
    exact map_succ_eq (MulAut.conj h).toMonoidHom (coverSequence_shortExact A)
      (coverSequence_shortExact A) _ _ _
      (conjHom_naturality h (coverSequence A).f) (conjHom_naturality h (coverSequence A).g)
      (id_naturality (coverSequence A).f) (id_naturality (coverSequence A).g) n
      (isZero_groupHomology_cover A n) (ih _)

/-- The maps of homology of two steps compose to that of a map with their composite as
coefficient map. -/
theorem map_map_eq {L M : Type} [Group L] [Group M] {A : Rep.{0} k L} {B : Rep.{0} k G}
    {C : Rep.{0} k M} (f : L →* G) (g : G →* M) (φ : A ⟶ Rep.res f B) (ψ : B ⟶ Rep.res g C)
    (χ : A ⟶ Rep.res (g.comp f) C) (hχ : ∀ a, χ.hom a = ψ.hom (φ.hom a)) (n : ℕ) :
    map f φ n ≫ map g ψ n = map (g.comp f) χ n := by
  rw [← map_comp]
  exact map_congr rfl (LinearMap.ext fun a => (hχ a).symm) n

/-- Two coefficient maps along one homomorphism that differ by the action of an element
commuting with its image induce the same map on homology. -/
theorem map_eq_of_commute {L : Type} [Group L] {A : Rep.{0} k L} {B : Rep.{0} k G} (e : L →* G)
    (φ ψ : A ⟶ Rep.res e B) (h : G) (hh : ∀ l, Commute h (e l))
    (hφψ : ∀ a, ψ.hom a = B.ρ h (φ.hom a)) (n : ℕ) :
    map e ψ n = map e φ n := by
  have hc : (MulAut.conj h).toMonoidHom.comp e = e := MonoidHom.ext fun l => by
    change h * e l * h⁻¹ = e l
    rw [(hh l).eq, mul_inv_cancel_right]
  let χ : A ⟶ Rep.res ((MulAut.conj h).toMonoidHom.comp e) B :=
    Rep.ofHom ⟨ψ.hom.toLinearMap, fun l => by rw [hc]; exact ψ.hom.2 l⟩
  have h1 : map e φ n ≫ map (MulAut.conj h).toMonoidHom (conjHom h B) n =
      map ((MulAut.conj h).toMonoidHom.comp e) χ n :=
    map_map_eq e _ φ (conjHom h B) χ hφψ n
  rw [map_conjHom h n B, map_id, Category.comp_id] at h1
  rw [h1]
  exact map_congr hc.symm rfl n

end StableMappingClass.GroupStability
