import Canon.Lemmas.MainEquivalence.Kernels.AdditiveValues
import Canon.Lemmas.MainEquivalence.Kernels.LeftProducts
import Canon.Lemmas.MainEquivalence.Kernels.NormalisedComparisons
import Canon.Lemmas.MainEquivalence.Kernels.OppositeFunctors
import Canon.Lemmas.MainEquivalence.Kernels.PulledValues

/-!
# Maps from values at highest parts

Let `K` be a contravariant functor on the representations of a Levi subgroup, such that the maps
between its values have products and the opposite maps are those of maps at points.  Let the largest
parts of the values of `K'` be the values of `K` at the highest parts of the representations of a
reductive group.  Then the inclusions of these parts can be chosen such that they respect the
products if the first factor is a given representation whose highest part is the character of a
function that cuts out the open cell.  They respect all products with an irreducible factor on the
left up to automorphisms.

## Main result

* `MainEquivalence.HighestPart.exists_normalisedMaps`
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory MonoidalCategory HopfAlgebra Functor.LaxMonoidal Functor.OplaxMonoidal FDComod
open SatakeTheory.Parabolic SatakeTheory.MainEquivalence Opposite Limits

namespace MainEquivalence.HighestPart

attribute [local instance] Functor.monoidalOp

variable {k H L A X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [AddCommGroup X] [CommRing A] [HopfAlgebra k A] {l : X →+ ℤ}
  {π : H →ₐc[k] A} {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}
  [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X} (hH : IsReductive k H)
  (hl : ∀ μ, T.IsDominantWeight μ → 0 ≤ l μ) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  {d : H} {g : GroupLike k (ParabolicFunctions T.torus l)} (hd : IsCellFunction T.torus l d g)
  (hg : IsGroupLikeElem k (ι (π d)))
  {𝒟 : Type u₁} [Category.{v₁} 𝒟] [Preadditive 𝒟] {K : (FDComod k L)ᵒᵖ ⥤ 𝒟} [K.Additive]
  {m : ValueTensor K} {B : Type*} (v : PointValues m.op.toValues B)
  {K' : (boundedRepresentations
    ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategoryᵒᵖ ⥤ 𝒟}
  {p : m.CrossTensor K'} (t : ValueTensor.LargestParts p)
  (a : (ofBounded _ ⋙ D.functor).op ⋙ K ≅ t.functor)

include hH hl hD hd v a in
/-- **Maps from the values at highest parts, normalised at one representation.**  If the largest
parts of the values of `K'` are the values of `K` at highest parts, their inclusions can be chosen
such that they respect the products if the first factor is a given `p₁` whose highest part is the
character of `d`, and up to automorphisms of the first factor if its highest part is irreducible or
zero and the second factor is in a class that contains the unit. -/
theorem exists_normalisedMaps {p₁ : (boundedRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory}
    (h₁ : 0 < p₁.obj.1.as) (e₁ : (ofBounded _ ⋙ D.functor).obj p₁ ≅ characterObj _ hg) :
    ∃ κ : (ofBounded _ ⋙ D.functor).op ⋙ K ⟶ K',
      (∀ q, ∃ x : K.obj _ ≅ K.obj _, κ.app q = x.hom ≫ a.hom.app q ≫ t.incl q) ∧
      (∀ q, p.tensor (κ.app (op p₁)) (κ.app q) =
        K.map (μ (ofBounded _ ⋙ D.functor).op (op p₁) q) ≫ κ.app (op p₁ ⊗ q)) ∧
      ∃ P : ObjectProperty (boundedRepresentations
          ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategoryᵒᵖ, P (𝟙_ _) ∧
        ∀ q q', Simple ((ofBounded _ ⋙ D.functor).obj q) ∨
            IsZero ((ofBounded _ ⋙ D.functor).obj q) → P q' →
          P (op q ⊗ q') ∧ ∃ x : K.obj _ ≅ K.obj _, p.tensor (x.hom ≫ κ.app (op q)) (κ.app q') =
            K.map (μ (ofBounded _ ⋙ D.functor).op (op q) q') ≫ κ.app (op q ⊗ q') := by
  let N := ofBounded ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) ⋙ D.functor
  let c := t.comparison.op
  have := m.op.monoidalPreadditive_of_additive
  have : Simple (𝟙_ (FDComod k L)) := simple_of_finrank_eq_one _ (Module.finrank_self k)
  let h : N ⋙ K.rightOp ≅ t.functor.rightOp :=
    (Functor.leftOpRightOpEquiv _ _).functor.mapIso a.symm.op
  obtain ⟨a', h₂, P, hP, hP'⟩ := exists_normalisedComparisons hH hl hD D hd hg v c h h₁ e₁
  let κ : N.op ⋙ K ⟶ K' :=
    NatTrans.removeRightOp (F := t.functor) (G := N.op ⋙ K) a'.inv ≫ t.inclusion
  have key {V W} {e : K.rightOp.obj (N.obj V ⊗ N.obj W) ≅ K.rightOp.obj (N.obj (V ⊗ W))}
      (h : (c.tensor (a'.app V) (a'.app W)).hom = e.hom ≫ a'.hom.app (V ⊗ W)) :
      p.tensor (κ.app (op V)) (κ.app (op W)) = e.inv.unop ≫ κ.app (op (V ⊗ W)) := by
    have h' : c.tensor (a'.app V) (a'.app W) = e ≪≫ a'.app (V ⊗ W) := Iso.ext h
    exact (t.tensor_comp_tensorator _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun i => i.inv.unop ≫ t.incl _) h').trans (Category.assoc _ _ _)))
  have hQ : ∀ V W, P (unop V) → Simple (N.obj (unop W)) → P (unop (V ⊗ W)) ∧
      ∃ r : K.obj (𝟙_ _) ≅ K.obj (𝟙_ _), p.tensor (κ.app V) (κ.app W) =
        K.map (λ_ _).inv ≫ m.tensor r.hom (𝟙 _) ≫ K.map (λ_ _).hom ≫ K.map (μ N.op V W) ≫
          κ.app (V ⊗ W) := fun V W hV hW => by
    obtain ⟨h, r, hr⟩ := hP' _ _ hV hW
    refine ⟨h, r.symm.unop, (key (e := K.rightOp.mapIso (λ_ _).symm ≪≫
      m.op.tensorIso r (Iso.refl _) ≪≫ K.rightOp.mapIso (λ_ _) ≪≫
        K.rightOp.mapIso (Functor.Monoidal.μIso N _ _)) (hr.trans ?_)).trans ?_⟩
    · simp only [Iso.trans_hom, Category.assoc]
      rfl
    · simp only [Iso.trans_inv, unop_comp, Category.assoc]
      rfl
  obtain ⟨Q, hQ₁, hQ₂⟩ := p.exists_tensor_left κ (P := fun V => P V.unop)
    (S := fun V => Simple (N.obj V.unop)) hQ (fun V => hP V.unop)
    (Simple.of_iso (Functor.Monoidal.εIso N).symm)
  refine ⟨κ, fun q => ⟨(a'.app q.unop).unop.symm ≪≫ (a.app q).symm, ?_⟩,
    fun q => key (e := K.rightOp.mapIso (Functor.Monoidal.μIso N p₁ q.unop)) (h₂ q.unop),
    fun W => Q W ∨ IsZero (N.obj W.unop), .inl hQ₁, fun q q' hq hq' => ?_⟩
  · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((a.app q).inv_hom_id_assoc _))).symm
  · by_cases h₀ : IsZero (N.obj q) ∨ IsZero (N.obj q'.unop)
    · have hz : IsZero (N.obj q ⊗ N.obj q'.unop) :=
        h₀.elim (tensorRight _).map_isZero (tensorLeft _).map_isZero
      exact ⟨.inr (hz.of_iso (Functor.Monoidal.μIso N _ _).symm), Iso.refl _,
        (K.map_isZero hz.op).eq_of_src _ _⟩
    · rw [not_or] at h₀
      obtain ⟨h, x, hx⟩ := hQ₂ (op q) q' (hq.resolve_right h₀.1) (hq'.resolve_right h₀.2)
      exact ⟨.inl h, x, hx⟩

end MainEquivalence.HighestPart

end
