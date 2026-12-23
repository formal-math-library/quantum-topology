/-
Extension by the identity with values in the classes that keep an outside point.
-/
import Canon.Lemmas.StableMappingClass.Gluing.InducedHom
import Canon.StableMappingClass.Forget

/-!
# Extension by the identity fixing an outside point

Along an orientation-preserving closed embedding `e : S → X` of compact surfaces whose image
misses the boundary of `X` there is exactly one homomorphism `Mod(S) → Mod(X, x)`, for `x` outside
the image, whose graph is made of the pairs of a representative and an extension of it by the
identity.

## Main results

* `StableMappingClass.existsUnique_hom_fixing`: the homomorphism.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- A diffeomorphism fixing a point keeps it as marked point. -/
theorem mem_diffeoGroup_singleton_of_fixes {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
    {o' : Manifold.Orientation I' X} {x : X} {f : X ≃ₜ X}
    (hf : f ∈ Surface.diffeoGroup o' (∅ : Set X)) (hx : f x = x) :
    f ∈ Surface.diffeoGroup o' ({x} : Set X) :=
  ⟨hf.1, show f '' {x} = {x} by rw [image_singleton, hx]⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {o' : Manifold.Orientation I' X} {e : S → X} {x : X}

/-- Extension by the identity, with values among the diffeomorphisms that keep a point outside the
image. -/
def extendHomPointed (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Injective e)
    (hed : ∀ p, Bijective (mfderiv (𝓡∂ 2) I' e p)) (heo : o.Preserves o' e)
    (hx : x ∉ range e) : nearFixing o →* Surface.diffeoGroup o' ({x} : Set X) :=
  ((Surface.diffeoGroup o' (∅ : Set X)).subtype.comp (extendHom hes he hed heo)).codRestrict _
    fun f => mem_diffeoGroup_singleton_of_fixes (extendHom hes he hed heo f).2
      (extendMap_of_notMem e _ hx)

/-- **Extension by the identity induces one homomorphism to the mapping classes that keep a point
outside.** -/
theorem existsUnique_hom_fixing [CompactSpace X] [Nonempty S]
    (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (heo : o.Preserves o' e)
    (hd : Disjoint (range e) (I'.boundary X)) (hx : x ∉ range e) :
    ∃! cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set X),
      ∀ (φ : Surface.Mod o (∅ : Set S)) (ψ : Surface.Mod o' ({x} : Set X)), cap φ = ψ ↔
        ∃ (f : Surface.diffeoGroup o (∅ : Set S)) (f' : Surface.diffeoGroup o' ({x} : Set X)),
          QuotientGroup.mk f = φ ∧ QuotientGroup.mk f' = ψ ∧
            (∀ p : S, (f' : X ≃ₜ X) (e p) = e ((f : S ≃ₜ S) p)) ∧
            ∀ q ∉ range e, (f' : X ≃ₜ X) q = q := by
  have hed := bijective_mfderiv_of_preserves heo
  set π : nearFixing o →* Surface.Mod o (∅ : Set S) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion nearFixing_le)
  set E' := extendHomPointed hes hcl.injective hed heo hx
  set ψ : nearFixing o →* Surface.Mod o' ({x} : Set X) := (QuotientGroup.mk' _).comp E'
  have hsur : Surjective π := exists_mem_nearFixing_mk_eq
  have hker : π.ker ≤ ψ.ker := fun k hk => by
    obtain ⟨K, hK, hKb, h0, h1⟩ := exists_nearFixing_isotopy (f := k) (k := 1)
      (Surface.Mod.mk_eq_mk_iff.1 ((MonoidHom.mem_ker.1 hk).trans (QuotientGroup.mk_one _).symm))
    rw [MonoidHom.mem_ker, ← map_one ψ]
    exact Surface.Mod.mk_eq_mk_iff.2 ⟨fun t => (E' (K t) : X ≃ₜ X), fun t => (E' (K t)).2,
      contMDiff_extendFamily hes hcl.injective hed K hK hKb, by simp only [h0], by simp only [h1]⟩
  set φ := π.liftOfSurjective hsur ⟨ψ, hker⟩
  have hval : ∀ k, φ (π k) = ψ k := π.liftOfRightInverse_comp_apply _ _ ⟨ψ, hker⟩
  refine ⟨φ, fun a b => ⟨fun h => ?_, fun ⟨f, f', hf, hf', hff', hoff⟩ => ?_⟩, fun φ' hφ' => ?_⟩
  · obtain ⟨k, rfl⟩ := hsur a
    exact ⟨⟨k, nearFixing_le k.2⟩, E' k, rfl, (hval k).symm.trans h,
      fun p => extendMap_apply hcl.injective (k : S ≃ₜ S) p,
      fun _ hq => extendMap_of_notMem e _ hq⟩
  · obtain ⟨k, hk, G, hG, hGs, h0, h1⟩ := exists_nearFixing_isotopic_extendHom hcl hes heo hd f
      ⟨f', diffeoGroup_le_empty o' _ f'.2⟩ hff' hoff
    rw [← hf, ← hk, ← hf']
    refine (hval k).trans (Surface.Mod.mk_eq_mk_iff.2 (Surface.SmoothIsotopicThrough.symm
      ⟨G, fun t => mem_diffeoGroup_singleton_of_fixes (hG t).1 ((hG t).2 x hx), hGs, h0, h1⟩))
  · refine MonoidHom.ext fun a => ?_
    obtain ⟨k, rfl⟩ := hsur a
    exact ((hφ' _ _).2 ⟨⟨k, nearFixing_le k.2⟩, E' k, rfl, rfl,
      fun p => extendMap_apply hcl.injective (k : S ≃ₜ S) p,
      fun _ hq => extendMap_of_notMem e _ hq⟩).trans (hval k).symm

end StableMappingClass
