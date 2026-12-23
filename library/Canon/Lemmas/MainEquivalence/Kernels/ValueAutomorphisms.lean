import Canon.Lemmas.MainEquivalence.HighestParts.DegreeOrders
import Canon.Lemmas.MainEquivalence.Kernels.JoinedAutomorphisms
import Canon.Lemmas.MainEquivalence.Kernels.PointAutomorphisms
import Canon.Lemmas.MainEquivalence.Kernels.PointDegrees
import Canon.Lemmas.MainEquivalence.Kernels.TwistedTensorators

/-!
# Two monoidal structures on values at points

Let a monoidal functor on the representations of a reductive group have values of maps at points.
Restrict it to a monoid whose group of units is the group.  Each monoidal structure on the
restriction is the ordinary one up to an automorphism of the functor and endomorphisms of the unit,
if one factor is irreducible and the other is a product of irreducible representations.  No
endomorphism of the unit occurs if the first factor is the character that cuts out the group.

## Main result

* `MainEquivalence.exists_valueAutomorphism`
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory MonoidalCategory HopfAlgebra Functor.LaxMonoidal Functor.OplaxMonoidal FDComod
open SatakeTheory.MainEquivalence
open scoped TensorProduct

namespace MainEquivalence

variable {k S L : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing S] [Bialgebra k S]
  [CommRing L] [HopfAlgebra k L] [Algebra.FiniteType k L] [ConnectedSpace (PrimeSpectrum L)]
  (hL : IsReductive k L) {i : S →ₐc[k] L} (hi : Function.Injective i) {g : S}
  (hg : IsGroupLikeElem k g) (hloc : ∀ h : L, ∃ (n : ℕ) (a : S), i a = h * i g ^ n)
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} (hζ : IsCentralCocharacter ζ) {m : ℤ} (hm : m ≠ 0)
  (hζg : ζ (i g) = AddMonoidAlgebra.single m 1)
  {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Preadditive 𝒜] [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜]
  {G : FDComod k L ⥤ 𝒜} [G.Monoidal] {B : Type*} (v : PointValues G B)
  (t : (corestrict i.toCoalgHom ⋙ G).CoreMonoidal)

include hL hi hg hloc hζ hm hζg v

/-- **Two monoidal structures on values at points** agree up to an automorphism and scalars. -/
theorem exists_valueAutomorphism :
    ∃ α : corestrict i.toCoalgHom ⋙ G ≅ corestrict i.toCoalgHom ⋙ G,
      (∀ W, Functor.IsTwisted α (𝟙 _) (t.μIso (characterObj g hg) W).hom) ∧
      ∃ P : ObjectProperty (FDComod k S), P.IsClosedUnderIsomorphisms ∧ (∀ V [Simple V], P V) ∧
        ∀ V W [Simple W], P V → P (V ⊗ W) ∧ ∃ r : 𝟙_ 𝒜 ≅ 𝟙_ 𝒜,
          Functor.IsTwisted α r.hom (t.μIso V W).hom := by
  let F := corestrict i.toCoalgHom
  have : F.Full := LanglandsSatake.full_corestrict i.toCoalgHom hi
  have : F.Faithful := LanglandsSatake.faithful_corestrict i.toCoalgHom
  have : F.Additive := ⟨hom_ext rfl⟩
  have := isSemisimple_comod hL hi
  obtain ⟨Γ, _, ψ, φ, hψ, hφ, hdeg⟩ := exists_pointDegrees hL v
  obtain ⟨l, hgl⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1
    ((hg.map i).map ψ)
  have hl := CentralDegree.eq_zero_of_zsmul_eq_zero hζ hψ hgl.symm hζg hm
  have hdeg' (γ : Γ) (V : FDComod k S) (hV : weightSpace (ψ.comp i) V γ = ⊤) :
      v.moves (φ γ) (F.obj V) :=
    hdeg γ _ ((LanglandsSatake.weightSpace_corestrictObj_comp _ _ _ _).trans hV)
  choose E hE using exists_shiftedProducts hi v t φ hφ hdeg'
  let c (b : B) (V W : FDComod k S) : V ⊗ W ⟶ V ⊗ W :=
    (v.restrict F).values _ _ (δ (F ⋙ G) V W ≫ (t.μIso V W).hom) b
  have hE' (b : B) (γ : Γ) (V W : FDComod k S) : ((E b).iso γ V W).hom = c (φ γ b) V W :=
    F.map_injective ((hE b γ V W).trans (v.map_restrict _ _).symm)
  choose κ P hP hP' h₁ h₂ using fun b =>
    (E b).exists_products_of_isCentreInclusion hL hi hg hloc hψ hl hgl.symm
  have : Simple (characterObj g hg) := simple_of_finrank_eq_one _ (Module.finrank_self k)
  have hC : weightSpace (ψ.comp i) (characterObj g hg) l = ⊤ :=
    Submodule.eq_top_iff'.2 fun c => mem_weightSpace.2 (congrArg (c ⊗ₜ[k] ·) hgl.symm)
  obtain ⟨A, hA, P', hP₁, hP₂⟩ := exists_pointAutomorphisms
    (CentralDegree.exists_weightSpace_eq_top hψ hi) hφ hE' hP hP' h₁ hC hl
    fun b γ w => h₂ b γ w hC (AddSubgroup.mem_zmultiples l)
  refine ⟨(v.restrict F).automorphism A, fun W => ?_, P'.isoClosure, inferInstance,
    fun V _ => ⟨V, hP₁ V, ⟨Iso.refl V⟩⟩, fun V W _ ⟨V', hV, ⟨f⟩⟩ => ?_⟩
  · refine PointValues.automorphism_tensor (PointValues.moves.restrict (hdeg' l _ hC)) fun b => ?_
    rw [unitScale_id, PointValues.values_id, Category.id_comp]
    exact hA b W
  · obtain ⟨h, y, hy, hr⟩ := hP₂ V' W hV
    choose ρ hρ using hr
    obtain ⟨r, hr⟩ := (v.restrict F).exists_unitScale ρ
    refine ⟨⟨_, h, ⟨whiskerRightIso f W⟩⟩, r, .of_iso f (t.μIso_hom_natural_left f.hom W)
      (PointValues.automorphism_tensor (PointValues.moves.restrict (hdeg' y _ hy)) fun b => ?_)⟩
    rw [hr, Linear.smul_comp, Category.id_comp]
    exact hρ b

end MainEquivalence

end
