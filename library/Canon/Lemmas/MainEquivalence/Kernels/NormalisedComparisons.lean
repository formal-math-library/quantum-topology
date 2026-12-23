import Canon.Lemmas.MainEquivalence.HighestParts.Coefficients
import Canon.Lemmas.MainEquivalence.HighestParts.DominantWeights
import Canon.Lemmas.MainEquivalence.HighestParts.SummedTensorators
import Canon.Lemmas.MainEquivalence.HighestParts.TwistedLabels
import Canon.Lemmas.MainEquivalence.Kernels.ComparedValues
import Canon.Lemmas.MainEquivalence.Kernels.ValueAutomorphisms

/-!
# Comparisons of values at highest parts

Let a functor on the representations of a Levi subgroup have products of its values, and let these
values be those of maps at points.  An isomorphism from the functor at the highest parts of the
representations of a reductive group to a functor with products of its own can be chosen such that
it respects the products if the first factor is a given representation whose highest part is the
character of a function that cuts out the open cell.  It respects all products with an irreducible
factor up to automorphisms of the value at the unit.

## Main results

* `MainEquivalence.HighestPart.exists_isTwisted`: the products of one functor.
* `MainEquivalence.HighestPart.exists_normalisedComparisons`: two functors.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory MonoidalCategory HopfAlgebra Functor.LaxMonoidal Functor.OplaxMonoidal FDComod
open SatakeTheory.Parabolic SatakeTheory.MainEquivalence
open scoped TensorProduct

namespace MainEquivalence

namespace HighestPart

variable {k H L A X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [AddCommGroup X] [CommRing A] [HopfAlgebra k A] {l : X →+ ℤ}
  {π : H →ₐc[k] A} {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}
  [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X} (hH : IsReductive k H)
  (hl' : ∀ μ, T.IsDominantWeight μ → 0 ≤ l μ)
  (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  {d : H} {g : GroupLike k (ParabolicFunctions T.torus l)} (hd : IsCellFunction T.torus l d g)
  (hg : IsGroupLikeElem k (ι (π d)))
  {p₁ : (boundedRepresentations
    ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory}
  (h₁ : 0 < p₁.obj.1.as) (e₁ : (ofBounded _ ⋙ D.functor).obj p₁ ≅ characterObj _ hg)

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include hD e₁ in
/-- The weight of a character that is a highest part is the degree of the representation. -/
theorem apply_eq_single_of_iso_characterObj : ζ (ι (π d)) = .single (p₁.obj.1.as : ℤ) 1 := by
  have h := D.hasWeight_functor hD.comp_comp_eq (V := (ofBounded _).obj p₁)
    (hasWeight_ofDegree (p₁.obj.1.as : ℤ) p₁.obj.2)
  have h' := CentralDegree.weightSpace_eq_top_of_iso e₁
    (Submodule.eq_top_iff'.2 fun v => mem_weightSpace.2 (h v))
  have h₁ : (1 : k) ⊗ₜ[k] ζ (ι (π d)) = (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single (p₁.obj.1.as : ℤ) 1 :=
    (mem_weightSpace (M := characterObj _ hg)).1 (h' ▸ Submodule.mem_top)
  simpa using congrArg (TensorProduct.lid k _) h₁

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Preadditive 𝒜] [MonoidalCategory 𝒜]
  [MonoidalPreadditive 𝒜] {U : FDComod k L ⥤ 𝒜} [U.Monoidal] [U.Additive] {B : Type*}
  (v : PointValues U B)
  (t : ∀ p q : (boundedRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory,
    ((ofBounded _ ⋙ D.functor) ⋙ U).obj p ⊗ ((ofBounded _ ⋙ D.functor) ⋙ U).obj q ≅
      ((ofBounded _ ⋙ D.functor) ⋙ U).obj (p ⊗ q))
  (natural : ∀ {p p' q q'} (f : p ⟶ p') (g : q ⟶ q'),
    (((ofBounded _ ⋙ D.functor) ⋙ U).map f ⊗ₘ ((ofBounded _ ⋙ D.functor) ⋙ U).map g) ≫
      (t p' q').hom = (t p q).hom ≫ ((ofBounded _ ⋙ D.functor) ⋙ U).map (f ⊗ₘ g))
  (assoc : ∀ p q r, (t p q).hom ▷ ((ofBounded _ ⋙ D.functor) ⋙ U).obj r ≫ (t (p ⊗ q) r).hom ≫
      ((ofBounded _ ⋙ D.functor) ⋙ U).map (α_ p q r).hom =
    (α_ _ _ _).hom ≫ ((ofBounded _ ⋙ D.functor) ⋙ U).obj p ◁ (t q r).hom ≫ (t p (q ⊗ r)).hom)

include hH hl' hD hd h₁ e₁ v natural assoc in
/-- **Products of values at highest parts, normalised at one representation.**  For natural and
associative maps `t` from the products of the values at highest parts to the values at those of
products, there is an automorphism `a` of the values that takes the ordinary products to `t` if the
first factor is a given `p₁` whose highest part is the character of `d`, and up to automorphisms of
the unit if one highest part is irreducible and the other a product of such. -/
theorem exists_isTwisted :
    ∃ a : (ofBounded _ ⋙ D.functor) ⋙ U ≅ (ofBounded _ ⋙ D.functor) ⋙ U,
      (∀ q, Functor.IsTwisted a (𝟙 _) (t p₁ q).hom) ∧
      ∃ P : ObjectProperty (boundedRepresentations
          ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory,
        (∀ p, Simple ((ofBounded _ ⋙ D.functor).obj p) → P p) ∧
          ∀ p q, P p → Simple ((ofBounded _ ⋙ D.functor).obj q) → P (p ⊗ q) ∧
            ∃ r : 𝟙_ 𝒜 ≅ 𝟙_ 𝒜, Functor.IsTwisted a r.hom (t p q).hom := by
  let ψ := (AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus
  let N := ofBounded ψ ⋙ D.functor
  have hL := hD.isReductive hH
  have := hD.connectedSpace
  have := hD.finiteType
  obtain ⟨m', natural', assoc', hm'⟩ := exists_tensorator_of_sums (ofBounded ψ)
    (D.functor ⋙ U) (exists_sum_ofBounded ψ (subsingleton_of_weightSpace_eq_bot hH hl'))
    (eq_zero_or_exists_ofBounded_map ψ) t natural assoc
  obtain ⟨t', rfl⟩ := SatakeTheory.exists_coreMonoidal (D.functor ⋙ U) m' natural' assoc'
    (Functor.Monoidal.εIso _)
  obtain ⟨S, _, _, i, γ, F, hF, e, hi, hγ, hγ', hloc, _, _, he⟩ :=
    exists_coefficients_of_character hH hD D hL hg
      (exists_injective_hom_of_isCellFunction hD D hd hg)
  obtain ⟨s, hs⟩ := Functor.exists_coreMonoidal_forall_isTwisted hm' e
  have hζ := apply_eq_single_of_iso_characterObj hD D hg e₁
  rw [← hγ] at hζ
  obtain ⟨α, hα, P, _, hP, hP'⟩ := exists_valueAutomorphism hL hi hγ' hloc
    hD.isCentralCocharacter (by simpa using h₁.ne') hζ v s
  obtain ⟨a, ha⟩ := hs α
  have := LanglandsSatake.full_corestrict i.toCoalgHom hi
  have := LanglandsSatake.faithful_corestrict i.toCoalgHom
  let j : characterObj _ hg ≅ (corestrict i.toCoalgHom).obj (characterObj γ hγ') :=
    isoOfLinearEquiv (M := characterObj _ hg) (N := corestrictObj i.toCoalgHom (characterObj γ hγ'))
      (LinearEquiv.refl k k) (LinearMap.ext fun c : k => congrArg (c ⊗ₜ[k] ·) hγ)
  let f : F.obj ((ofBounded ψ).obj p₁) ≅ characterObj γ hγ' :=
    (corestrict i.toCoalgHom).preimageIso (e.app _ ≪≫ e₁ ≪≫ j)
  have hs' (p : (boundedRepresentations ψ).FullSubcategory) (hp : Simple (N.obj p)) :
      Simple (F.obj ((ofBounded ψ).obj p)) :=
    have : Simple (D.functor.obj ((ofBounded ψ).obj p)) := hp
    have : Simple (corestrictObj i.toCoalgHom (F.obj ((ofBounded ψ).obj p))) :=
      Simple.of_iso (e.app ((ofBounded ψ).obj p))
    LanglandsSatake.simple_of_simple_corestrictObj i.toCoalgHom _
  refine ⟨a, fun q => ha ?_, fun p => P (F.obj ((ofBounded ψ).obj p)), fun p hp => ?_,
    fun p q hp hq => ?_⟩
  · exact (hα _).of_iso f (s.μIso_hom_natural_left f.hom _)
  · have := hs' p hp
    exact hP _
  · have := hs' q hq
    obtain ⟨h, r, hr⟩ := hP' _ (F.obj ((ofBounded ψ).obj q)) hp
    exact ⟨P.prop_of_iso (Functor.Monoidal.μIso (ofBounded ψ ⋙ F) p q) h, r, ha hr⟩

end HighestPart

end MainEquivalence

namespace CategoryTheory.ValueTensor.Comparison

variable {C 𝒟 𝒱 : Type*} [Category* C] [MonoidalCategory C] [Category* 𝒟] [Category* 𝒱]
  [MonoidalCategory 𝒱] {K : C ⥤ 𝒟} {m : ValueTensor K} {K' : 𝒱 ⥤ 𝒟} (c : m.Comparison K')
  {N : 𝒱 ⥤ C} [N.Monoidal] (h : N ⋙ K ≅ K')

/-- **A comparison changed by an automorphism of the values.** -/
theorem exists_iso_forall_isTwisted (a : N ⋙ m.toValues ≅ N ⋙ m.toValues) : ∃ a' : N ⋙ K ≅ K',
    ∀ {r : 𝟙_ m.Values ⟶ 𝟙_ m.Values} {p q : 𝒱}
      {t : (N ⋙ m.toValues).obj p ⊗ (N ⋙ m.toValues).obj q ≅ (N ⋙ m.toValues).obj (p ⊗ q)},
      (show K.obj (N.obj p ⊗ N.obj q) ⟶ K.obj (N.obj (p ⊗ q)) from t.hom) ≫ h.hom.app (p ⊗ q) =
        (c.tensor (h.app p) (h.app q)).hom → Functor.IsTwisted a r t.hom →
      (c.tensor (a'.app p) (a'.app q)).hom =
        (show K.obj (N.obj p ⊗ N.obj q) ⟶ K.obj (N.obj p ⊗ N.obj q) from
          unitScale r (m.toValues.obj (N.obj p ⊗ N.obj q))) ≫
            K.map (μ N p q) ≫ a'.hom.app (p ⊗ q) := by
  let b (p : 𝒱) : K.obj (N.obj p) ≅ K.obj (N.obj p) :=
    ⟨a.hom.app p, a.inv.app p, a.hom_inv_id_app p, a.inv_hom_id_app p⟩
  let a' : N ⋙ K ≅ K' := NatIso.ofComponents (fun p => b p ≪≫ h.app p) fun {p q} f => by
    have h₁ : K.map (N.map f) ≫ (b q).hom = (b p).hom ≫ K.map (N.map f) := a.hom.naturality f
    have h₂ : K.map (N.map f) ≫ h.hom.app q = h.hom.app p ≫ K'.map f := h.hom.naturality f
    simp [reassoc_of% h₁, h₂]
  refine ⟨a', fun {r p q t} ht h' => ?_⟩
  have h₁ := c.natural (f := a'.app p) (g := a'.app q) (f' := h.app p) (g' := h.app q)
    (x := (b p).hom) (y := (b q).hom) (v := 𝟙 p) (w := 𝟙 q) (by simp [a']) (by simp [a'])
  have h₂ := (unitScale_naturality r (m.toValues.map (μ N p q)))
  rw [id_tensorHom_id, K'.map_id, Category.comp_id, ← ht] at h₁
  have h₃ : μ (N ⋙ m.toValues) p q = m.toValues.map (μ N p q) := Category.id_comp _
  have h₄ : (a.hom.app p ⊗ₘ a.hom.app q) ≫ t.hom = unitScale r _ ≫ m.toValues.map (μ N p q) ≫
      a.hom.app (p ⊗ q) := by
    rw [reassoc_of% h₂, ← h₃]
    exact h'
  rw [← h₁]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h.hom.app (p ⊗ q)) h₄).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

end CategoryTheory.ValueTensor.Comparison

namespace MainEquivalence.HighestPart

variable {k H L A X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [AddCommGroup X] [CommRing A] [HopfAlgebra k A] {l : X →+ ℤ}
  {π : H →ₐc[k] A} {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}
  [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X} (hH : IsReductive k H)
  (hl : ∀ μ, T.IsDominantWeight μ → 0 ≤ l μ) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  {d : H} {g : GroupLike k (ParabolicFunctions T.torus l)} (hd : IsCellFunction T.torus l d g)
  (hg : IsGroupLikeElem k (ι (π d)))
  {𝒟 : Type u₁} [Category.{v₁} 𝒟] [Preadditive 𝒟] {K : FDComod k L ⥤ 𝒟} [K.Additive]
  {m : ValueTensor K} [MonoidalPreadditive m.Values] {B : Type*} (v : PointValues m.toValues B)
  {K' : (boundedRepresentations
    ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory ⥤ 𝒟}
  (c : m.Comparison K') (h : (ofBounded _ ⋙ D.functor) ⋙ K ≅ K')

include hH hl hD hd v h in
/-- **Comparisons of the values at highest parts, normalised at one representation.**  If the values
of `K` at highest parts are isomorphic to those of `K'`, there is an isomorphism `a` that respects
the products if the first factor is a given `p₁` whose highest part is the character of `d`, and up
to automorphisms of the value at the unit if one highest part is irreducible and the other a product
of such. -/
theorem exists_normalisedComparisons {p₁ : (boundedRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory}
    (h₁ : 0 < p₁.obj.1.as) (e₁ : (ofBounded _ ⋙ D.functor).obj p₁ ≅ characterObj _ hg) :
    ∃ a : (ofBounded _ ⋙ D.functor) ⋙ K ≅ K',
      (∀ q, (c.tensor (a.app p₁) (a.app q)).hom =
        K.map (μ (ofBounded _ ⋙ D.functor) p₁ q) ≫ a.hom.app (p₁ ⊗ q)) ∧
      ∃ P : ObjectProperty (boundedRepresentations
          ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory,
        (∀ p, Simple ((ofBounded _ ⋙ D.functor).obj p) → P p) ∧
          ∀ p q, P p → Simple ((ofBounded _ ⋙ D.functor).obj q) → P (p ⊗ q) ∧
            ∃ r : K.obj (𝟙_ _) ≅ K.obj (𝟙_ _), (c.tensor (a.app p) (a.app q)).hom =
              K.map (λ_ _).inv ≫ m.tensor r.hom (𝟙 _) ≫ K.map (λ_ _).hom ≫
                K.map (μ (ofBounded _ ⋙ D.functor) p q) ≫ a.hom.app (p ⊗ q) := by
  have : m.toValues.Additive := ⟨K.map_add⟩
  obtain ⟨t, natural, assoc, ht⟩ := c.exists_tensorator (ofBounded _ ⋙ D.functor) h
  obtain ⟨a, ha, P, hP, hP'⟩ := exists_isTwisted hH hl hD D hd hg h₁ e₁ v t natural assoc
  obtain ⟨a', ha'⟩ := c.exists_iso_forall_isTwisted h a
  refine ⟨a', fun q => (ha' (ht p₁ q) (ha q)).trans ?_, P, hP, fun p q hp hq => ?_⟩
  · have h₂ (V : FDComod k L) : (show K.obj V ⟶ K.obj V from
        unitScale (𝟙 (𝟙_ m.Values)) (m.toValues.obj V)) = 𝟙 (K.obj V) := unitScale_id _
    rw [h₂, Category.id_comp]
  · obtain ⟨h, r, hr⟩ := hP' p q hp hq
    exact ⟨h, ⟨r.hom, r.inv, r.hom_inv_id, r.inv_hom_id⟩, (ha' (ht p q) hr).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))⟩

end MainEquivalence.HighestPart

end
