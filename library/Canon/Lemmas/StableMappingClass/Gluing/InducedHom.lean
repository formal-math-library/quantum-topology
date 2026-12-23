/-
The homomorphism of mapping class groups induced by gluing.
-/
import Canon.Lemmas.StableMappingClass.Bridge.CollarStraightening
import Canon.Lemmas.StableMappingClass.Gluing.ExtendIsotopy
import Canon.Lemmas.StableMappingClass.Gluing.GluedCircle
import Canon.Lemmas.StableMappingClass.Gluing.Shift

/-!
# The homomorphism induced by extension by the identity

Along an orientation-preserving closed embedding `e : S → X` of a compact surface extension by the identity induces exactly one homomorphism of mapping
class groups: every class has a representative that is the identity near the boundary and isotopic
ones have isotopic extensions.  If the image misses the boundary of `X`, every pair of
representatives with a smooth extension is isotopic to such a pair and has the same value.

## Main results

* `StableMappingClass.exists_hom_apply_mk`: the homomorphism, wherever the image lies.
* `StableMappingClass.existsUnique_isExtensionHom`: there is exactly one induced homomorphism.
* `StableMappingClass.IsExtensionHom.apply_mk`: its value on representatives that are the
  identity near the boundary.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {o' : Manifold.Orientation I' X} {e : S → X}

omit [T2Space S] in
/-- The value of an induced homomorphism on a class with a representative that is the identity
near the boundary. -/
theorem IsExtensionHom.apply_mk {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set X)}
    (hφ : IsExtensionHom o o' e φ) (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Injective e)
    (heo : o.Preserves o' e) (k : nearFixing o) :
    φ (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩) =
      QuotientGroup.mk (extendHom hes he (bijective_mfderiv_of_preserves heo) heo k) :=
  (hφ.2.2.2 _ _).2 ⟨⟨k, nearFixing_le k.2⟩, _, rfl, rfl, k.2.2,
    fun p => extendMap_apply he (k : S ≃ₜ S) p, fun _ hq => extendMap_of_notMem e _ hq⟩

/-- **Extension by the identity on mapping classes.**  Along any orientation-preserving embedding,
also one whose image meets the boundary of the target, it is a homomorphism. -/
theorem exists_hom_apply_mk (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Injective e)
    (heo : o.Preserves o' e) :
    ∃ φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set X), ∀ k : nearFixing o,
      φ (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩) =
        QuotientGroup.mk (extendHom hes he (bijective_mfderiv_of_preserves heo) heo k) := by
  have hed := bijective_mfderiv_of_preserves heo
  set π : nearFixing o →* Surface.Mod o (∅ : Set S) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion nearFixing_le) with hπ
  set ψ : nearFixing o →* Surface.Mod o' (∅ : Set X) :=
    (QuotientGroup.mk' _).comp (extendHom hes he hed heo) with hψ
  have hsur : Surjective π := exists_mem_nearFixing_mk_eq
  have hker : π.ker ≤ ψ.ker := fun k hk => by
    rw [MonoidHom.mem_ker] at hk ⊢
    refine (mk_extendHom_eq hes he hed heo (f := k) (k := 1)
      (Surface.Mod.mk_eq_mk_iff.1 (hk.trans (QuotientGroup.mk_one _).symm))).trans ?_
    rw [map_one]
    exact QuotientGroup.mk_one _
  exact ⟨π.liftOfSurjective hsur ⟨ψ, hker⟩, π.liftOfRightInverse_comp_apply _ _ ⟨ψ, hker⟩⟩

/-- **Extension by the identity induces one homomorphism of mapping class groups.** -/
theorem existsUnique_isExtensionHom (hcl : IsClosedEmbedding e)
    (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (heo : o.Preserves o' e) :
    ∃! φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set X),
      IsExtensionHom o o' e φ := by
  obtain ⟨φ, hval⟩ := exists_hom_apply_mk hes hcl.injective heo
  have hsur : ∀ x : Surface.Mod o (∅ : Set S), ∃ k : nearFixing o,
      QuotientGroup.mk ⟨k, nearFixing_le k.2⟩ = x := exists_mem_nearFixing_mk_eq
  refine ⟨φ, ⟨hcl, hes, heo,
    fun x y => ⟨fun h => ?_, fun ⟨f, f', hf, hf', hnear, hff', hoff⟩ => ?_⟩⟩, fun φ' hφ' => ?_⟩
  · obtain ⟨k, rfl⟩ := hsur x
    exact ⟨⟨k, nearFixing_le k.2⟩, _, rfl, (hval k).symm.trans h, k.2.2,
      fun p => extendMap_apply hcl.injective (k : S ≃ₜ S) p,
      fun _ hq => extendMap_of_notMem e _ hq⟩
  · rw [← hf, ← hf']
    refine (hval ⟨f, f.2, hnear⟩).trans (congrArg QuotientGroup.mk
      (Subtype.ext (Homeomorph.ext fun y => ?_)))
    rw [coe_extendHom, ← eq_extendMap hcl.injective hff' hoff]
  · refine MonoidHom.ext fun x => ?_
    obtain ⟨k, rfl⟩ := hsur x
    exact (hφ'.apply_mk hes hcl.injective heo k).trans (hval k).symm

omit [T2Space S] in
/-- The induced homomorphism carries any representative with a smooth extension by the identity
to the class of the extension, the image lying off the boundary of the target. -/
theorem IsExtensionHom.apply_mk_of_extends [CompactSpace X] [Nonempty S]
    {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set X)}
    (hφ : IsExtensionHom o o' e φ) (hd : Disjoint (range e) (I'.boundary X))
    (f : Surface.diffeoGroup o (∅ : Set S)) (f' : Surface.diffeoGroup o' (∅ : Set X))
    (hff' : ∀ p, (f' : X ≃ₜ X) (e p) = e ((f : S ≃ₜ S) p))
    (hoff : ∀ q ∉ range e, (f' : X ≃ₜ X) q = q) :
    φ (QuotientGroup.mk f) = QuotientGroup.mk f' := by
  obtain ⟨k, hk, hk'⟩ := exists_nearFixing_mk_eq_extendHom hφ.1 hφ.2.1 hφ.2.2.1 hd f f' hff' hoff
  rw [← hk, ← hk']
  exact hφ.apply_mk hφ.2.1 hφ.1.injective hφ.2.2.1 k

/-- Gluing along the boundary induces one homomorphism of mapping class groups. -/
theorem IsGluingOn.existsUnique_isExtensionHom {g n : ℕ}
    (h : IsGluingOn o o' e g n) :
    ∃! φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set X),
      IsExtensionHom o o' e φ :=
  StableMappingClass.existsUnique_isExtensionHom h.isClosedEmbedding h.contMDiff h.preserves

end StableMappingClass
