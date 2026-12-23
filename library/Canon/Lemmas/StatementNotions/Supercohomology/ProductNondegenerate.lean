import Canon.HigherFusion.FusionTwo.Classification.WittEquivalence
import Canon.Lemmas.FurtherNotions.WittEquivalence.UnitSums
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Along
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Corners
import Canon.Lemmas.TensorCat.WittGroup.SuperPairs

/-!
# Nondegenerate products over super vector spaces

If the Müger centres of the endomorphisms of the units are super vector spaces for two linear Gray
categories, then also for every completion of their relative tensor product.

* `isNondegenerateOver_of_isDenseEmbedding`: this theorem.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open RelativeProduct

variable {k : Type u} [Field k] [IsAlgClosed k] {ι : Type} {i : ι}
  {X V L : CentralCat.{u, u} k ι (SuperVec k).1} {Φ : over X V ⟶ L}

/-- **The Müger centre of a product over super vector spaces** is `sVect` if those of the factors
are, in every completion of the product. -/
theorem isNondegenerateOver_of_isDenseEmbedding (hΦ : IsDenseEmbedding Φ.functor)
    (hX : IsNondegenerateOver k (X.central.fn i)) (hV : IsNondegenerateOver k (V.central.fn i))
    (hL : IsMultifusion k (L.toGrayCat.EndUnit i)) : IsNondegenerateOver k (L.central.fn i) := by
  let D := restricted (𝟭 (SuperVec k).1) V
  let Ψ : relativeProduct X D ⟶ L.toGrayCat := Φ.functor
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  obtain ⟨hX₁, ⟨_, _⟩, ⟨_, _⟩, hX₂⟩ := hX
  obtain ⟨hV₁, ⟨_, _⟩, ⟨_, _⟩, hV₂⟩ := hV
  have : IsFusion k (X.toGrayCat.EndUnit i) := isFusion_of_fullyFaithful k hX₁ (X.central.fn i)
  have : IsFusion k (D.toGrayCat.EndUnit i) := isFusion_of_fullyFaithful k hV₁ (V.central.fn i)
  have : (D.central.fn i).Full := inferInstanceAs (𝟭 _ ⋙ V.central.fn i).Full
  have : (D.central.fn i).Faithful := inferInstanceAs (𝟭 _ ⋙ V.central.fn i).Faithful
  have : (Ψ.endMap i).Full := hΦ.full_endMap i
  have : (Ψ.endMap i).Faithful := hΦ.faithful_endMap i
  have : IsFusion k (L.toGrayCat.EndUnit i) := isFusion_of_fullyFaithful k hL (firstCorner Ψ i)
  have := IsLocallyFinite.hasKernels k (L.toGrayCat.EndUnit i)
  have h (F : (SuperVec k).1 ⥤ L.toGrayCat.EndUnit i) [F.Braided] :
      Simple (F.obj (SuperVec.fermionLine k)) := by
    obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k F
    exact simple_of_tensor_self_iso_unit k t
  have : Simple ((firstCorner Ψ i).obj ((X.central.fn i).obj (SuperVec.fermionLine k))) :=
    h (X.central.fn i ⋙ firstCorner Ψ i)
  have : Simple ((secondCorner Ψ i).obj ((D.central.fn i).obj (SuperVec.fermionLine k))) :=
    h (D.central.fn i ⋙ secondCorner Ψ i)
  obtain ⟨r⟩ := nonempty_iso_corners (Φ := Ψ) i hΦ (SuperVec.fermionLine k)
  have := (D.central.linear i).1
  have := (D.central.linear i).2
  let e : D.central.fn i ⋙ secondCorner Ψ i ≅ L.central.fn i := Φ.compat.iso i
  refine ⟨hL, L.central.linear i, ⟨Functor.Full.of_iso e, Functor.Faithful.of_iso e⟩,
    (Functor.essImage_eq_of_natIso e).symm.trans (essImage_comp_eq_mugerCenter_of_generation k
      (D.central.fn i) (X.central.fn i) (secondCorner Ψ i) (firstCorner Ψ i) hV₂ hX₂
        (fun g f => (centralize_corners Ψ i f g).symm) r.symm fun N _ => ?_)⟩
  obtain ⟨f, g, p, hf, hg, hp⟩ := exists_hom_corners (Φ := Ψ) i hΦ N
  exact ⟨g, f, (β_ _ _).hom ≫ p, hg, hf, fun h =>
    hp ((cancel_epi _).1 (h.trans Limits.comp_zero.symm))⟩

end FurtherProofs.MultifusionClassification
