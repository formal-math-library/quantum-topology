import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InvariantDirectImages

/-!
# Products with sheaves on the first factor

A group acts on sheaves `r` on `A × W` and `C` on `A × (L × W)`, and `r` is the product of `C` with
a kernel.  Then the product of `r` with a sheaf on `A` is that of `C` with this sheaf and the kernel.
So the torus step holds with a sheaf on `A` as a parameter.

## Main definitions

* `SatakeTheory.MainEquivalence.ActedSheaf.timesIso`: the isomorphism.

## Main results

* `ActedSheaf.isEquivariant_timesIso`: it respects the actions.
* `SatakeTheory.MainEquivalence.exists_isUniversalInvariant_timesFst`: the torus step.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral

namespace SatakeTheory.MainEquivalence

namespace ActedSheaf

variable {k : Type u} [Field k] [CharZero k] {A L T V W : Prestack k} {H : Type*} [Group H]
  {s : H → (W ⟶ W)} (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)) {f : W ⟶ V} (hf : ∀ σ, s σ ≫ f = f)
  (K : sheafColours (prod L V)) {π : prod A (prod L W) ⟶ prod A (prod L T)}
  (hπ : π ≫ prod.fst A (prod L T) = prod.fst A (prod L W))
  (hπ' : ∀ σ, prod.map (𝟙 A) (prod.map (𝟙 L) (s σ)) ≫ π = π)
  (r : ActedSheaf fun σ τ => prodMap_of_comp A (hs σ τ))
  (C : ActedSheaf fun σ τ => prodMap_of_comp A (prodMap_of_comp L (hs σ τ))) (E : sheafColours A)

/-- The product of a sheaf with an action on `A × W` and a sheaf on `A`. -/
abbrev timesFst : ActedSheaf fun σ τ => prodMap_of_comp A (hs σ τ) :=
  (ofBase (fun σ => prodMap_fst A (s σ)) E).tensor r

variable (φ : (overProduct hs L r).obj ≅ (C.tensor (ofKernel hs hf A K)).obj)

include hπ in
theorem colourPullback_fst_eq :
    (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj ((colourPullback (prod.fst A W)).obj E) =
      (colourPullback π).obj ((colourPullback (prod.fst A (prod L T))).obj E) :=
  colourPullback_obj_eq ((prodMap_fst A _).trans hπ.symm) E

/-- The product of an isomorphism with a sheaf on the first factor. -/
def timesIso : (overProduct hs L (timesFst hs r E)).obj ≅
    (((ofBase hπ' ((colourPullback (prod.fst A (prod L T))).obj E)).tensor C).tensor
      (ofKernel hs hf A K)).obj :=
  pullbackTensorIso (M := ofBase (fun σ => prodMap_fst A (s σ)) E)
    (J := ofBase hπ' ((colourPullback (prod.fst A (prod L T))).obj E))
    (eqToIso (colourPullback_fst_eq hπ E)) φ

/-- The product of an isomorphism that respects the actions with a sheaf on the first factor
respects the actions. -/
theorem isEquivariant_timesIso (hφ : (overProduct hs L r).IsEquivariant
    (C.tensor (ofKernel hs hf A K)) φ.hom) : (overProduct hs L (timesFst hs r E)).IsEquivariant
      (((ofBase hπ' ((colourPullback (prod.fst A (prod L T))).obj E)).tensor C).tensor
        (ofKernel hs hf A K)) (timesIso hs hf K hπ hπ' r C E φ).hom :=
  isEquivariant_pullbackTensorIso (M := ofBase (fun σ => prodMap_fst A (s σ)) E)
    (J := ofBase hπ' ((colourPullback (prod.fst A (prod L T))).obj E))
    (θ := eqToIso (colourPullback_fst_eq hπ E)) (isEquivariant_eqToHom_ofBase _ _
      (colourPullback_fst_eq hπ E)) hφ

end ActedSheaf

variable {k : Type u} [Field k] [CharZero k] {A L T V : Prestack k} {q : V ⟶ T}
  {K : sheafColours (prod L V)} {I : Type} {H : I → Type u} [∀ i, Group (H i)] [∀ i, Finite (H i)]
  {W : I → Prestack k} {s : ∀ i, H i → (W i ⟶ W i)} (hs : ∀ i σ τ, s i σ ≫ s i τ = s i (σ * τ))
  {f : ∀ i, W i ⟶ V} (hf : ∀ i σ, s i σ ≫ f i = f i)

/-- **The torus step with a sheaf on the first factor.** -/
theorem exists_isUniversalInvariant_timesFst (hfq : ∀ i, IsUniversallyLeftAdjointable (f i ≫ q))
    (hK : ∀ i, IsUnit (toSkeleton (ActedSheaf.ofKernel (hs i) (hf i) A K).obj))
    (r : ∀ i, ActedSheaf fun σ τ => prodMap_of_comp A (hs i σ τ))
    (C : ∀ i, ActedSheaf fun σ τ => prodMap_of_comp A (prodMap_of_comp L (hs i σ τ)))
    {π : ∀ i, prod A (prod L (W i)) ⟶ prod A (prod L T)}
    (hπ : ∀ i, prod.map (𝟙 A) (prod.map (𝟙 L) (f i)) ≫ prod.map (𝟙 A) (prod.map (𝟙 L) q) = π i)
    (hπ' : ∀ i σ, prod.map (𝟙 A) (prod.map (𝟙 L) (s i σ)) ≫ π i = π i)
    (hπ'' : ∀ i, π i ≫ prod.fst A (prod L T) = prod.fst A (prod L (W i)))
    {N : sheafColours (prod A (prod L T))} {t : ∀ i, (C i).obj ⟶ (colourPullback (π i)).obj N}
    (ht : IsUniversalInvariant (fun i => (C i).toBase (hπ' i)) t)
    {φ : ∀ i, (ActedSheaf.overProduct (hs i) L (r i)).obj ≅
      ((C i).tensor (ActedSheaf.ofKernel (hs i) (hf i) A K)).obj}
    (hφ : ∀ i, (ActedSheaf.overProduct (hs i) L (r i)).IsEquivariant
      ((C i).tensor (ActedSheaf.ofKernel (hs i) (hf i) A K)) (φ i).hom)
    (hA : IsPerfectArtinStack A) (hL : IsPerfectArtinStack L) (K' : sheafColours (prod L V))
    [ExactPairing K' K] {Φ : sheafColours (prod L T) ⥤ sheafColours V} [Φ.IsEquivalence]
    (hΦ : HasTransform (prod.map (𝟙 L) q) (prod.snd L V) K Φ) (E : sheafColours A)
    (M : ∀ i, ActedSheaf (hs i)) {a : ∀ i, (colourPullback (prod.snd A (W i))).obj (M i).obj ⟶
      (ActedSheaf.timesFst (hs i) (r i) E).obj} (ha : ∀ i, IsDirectImage _ (a i))
    (has : ∀ i σ, (colourPullback (prod.snd A (W i))).map ((M i).move σ).hom ≫
      pullImage (prod.map_snd (𝟙 A) (s i σ)) (a i) =
        a i ≫ ((ActedSheaf.timesFst (hs i) (r i) E).move σ).hom)
    {P : sheafColours V} {ε : (colourPullback (prod.snd A (prod L V) ≫ prod.snd L V)).obj P ⟶
      (kernelTensorOver q K A).obj ((colourPullback (prod.fst A (prod L T))).obj E ⊗ N)}
    (hε : IsDirectImage _ ε) :
    ∃ t' : ∀ i, (M i).obj ⟶ (colourPullback (f i)).obj P,
      IsUniversalInvariant (fun i => (M i).toBase (hf i)) t' ∧
        ∀ i, (colourPullback (prod.snd A (prod L (W i)) ≫ prod.snd L (W i))).map (t' i) ≫
            pullImage (map_map_snd_snd (f i)) ε =
          restrictImage (u := prod.map (𝟙 A) (prod.snd L (W i))) (p := prod.snd A (W i))
              (p' := prod.snd A (prod L (W i)) ≫ prod.snd L (W i)) (prod.map_snd _ _) (a i) ≫
            (ActedSheaf.timesIso (hs i) (hf i) K (hπ'' i) (hπ' i) (r i) (C i) E (φ i)).hom ≫
              timesValue (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i))))
                ((colourPullback (prod.snd A (prod L V))).obj K) (colourPullback_of_comp (hπ i))
                ((colourPullback (π i)).obj ((colourPullback (prod.fst A (prod L T))).obj E) ◁ t i ≫
                  μ (colourPullback (π i)) _ N) :=
  exists_isUniversalInvariant_directImage hs hf hfq hK
    (fun i => ActedSheaf.timesFst (hs i) (r i) E) C hπ hπ' ht _
    (fun i => ActedSheaf.isEquivariant_timesIso (hs i) (hf i) K (hπ'' i) (hπ' i) (r i) (C i) E (φ i)
      (hφ i)) hA hL K' hΦ M ha has hε

end SatakeTheory.MainEquivalence

end
