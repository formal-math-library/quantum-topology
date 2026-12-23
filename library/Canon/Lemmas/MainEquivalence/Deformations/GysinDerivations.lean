import Canon.Lemmas.MainEquivalence.Deformations.DerivationsModulo
import Canon.Lemmas.MainEquivalence.Deformations.GysinOperations

/-!
# Natural derivations from Gysin maps

Let `W` be a braided functor from the representations of a linearly reductive group.  For each
representation `M` a Gysin map of a map `w M : M ⟶ M ⊗ Q` is given.  After a functor `F` these Gysin
maps are natural and obey the Leibniz rule.  Then the maps `w M` are a natural derivation after one
endomorphism of `Q`.  If the derivation vanishes at `M`, then `F` kills the Gysin map there.

## Main results

* `SatakeTheory.MainEquivalence.IsGysinMap.of_diagonal`: maps that come from the diagonal.
* `SatakeTheory.MainEquivalence.exists_naturalDerivation_of_isGysinMap`
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace SatakeTheory.MainEquivalence

/-- A map through `τ` is a Gysin map, if on the diagonal it is given by a map `ω`. -/
theorem IsGysinMap.of_diagonal {S S' : Type*} [Category* S] [Category* S'] [MonoidalCategory S]
    [MonoidalCategory S'] {P : S ⥤ S'} {Δ : S' ⥤ S} [Δ.Monoidal] {s : ∀ M, Δ.obj (P.obj M) ⟶ M}
    {G B : S'} {ℓ N : S} {τ : 𝟙_ S' ⟶ G} {i : Δ.obj G ⟶ ℓ} {l : Δ.obj B ⟶ N ⊗ ℓ} {M M' : S}
    [IsIso (s M)] [IsIso i] {ω : M ⟶ M' ⊗ N} {g : P.obj M ⊗ G ⟶ P.obj M' ⊗ B}
    (h : ω ▷ ℓ = inv (s M ⊗ₘ i) ≫ μ Δ _ _ ≫ Δ.map g ≫ δ Δ _ _ ≫ (s M' ⊗ₘ l) ≫ (α_ _ _ _).inv) :
    IsGysinMap s τ i l ω ((ρ_ _).inv ≫ P.obj M ◁ τ ≫ g) :=
  ⟨g, rfl, by simp [h]⟩

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [TensorCat.IsSemisimple (FDComod.{u, u} k A)] {S S' T : Type*} [Category* S] [Category* S']
  [Category* T] [MonoidalCategory S] [MonoidalCategory S'] [BraidedCategory S] [BraidedCategory S']
  [Preadditive S] [Preadditive S'] [Preadditive T] [MonoidalPreadditive S]
  {P : S ⥤ S'} [P.Braided] {Δ : S' ⥤ S} [Δ.Braided] [Δ.Additive] {s : P ⋙ Δ ⟶ 𝟭 S}
  [NatTrans.IsMonoidal s] {W : FDComod.{u, u} k A ⥤ S} [W.Braided] [W.Additive]
  {Q : FDComod.{u, u} k A} {G B : S'} {ℓ : S} {τ : 𝟙_ S' ⟶ G} {i : Δ.obj G ⟶ ℓ}
  {l : Δ.obj B ⟶ W.obj Q ⊗ ℓ} {F : S' ⥤ T} [F.Additive]

/-- **Natural derivations from Gysin maps** that are natural and obey the Leibniz rule after a
functor `F`. -/
theorem exists_naturalDerivation_of_isGysinMap
    (hF : ∀ (N : S) {M M' : S'} {a : M ⟶ M'}, F.map a = 0 → F.map (P.obj N ◁ a) = 0)
    {w : ∀ M, M ⟶ M ⊗ Q} {d : ∀ M, P.obj (W.obj M) ⟶ P.obj (W.obj M) ⊗ B}
    (hd : ∀ M, IsGysinMap (fun M => s.app M) τ i l (W.map (w M) ≫ δ W M Q) (d M))
    (hu : ∀ M {x}, IsGysinMap (fun M => s.app M) τ i l (W.map (w M) ≫ δ W M Q) x → d M = x)
    (hnat : ∀ {M M' : FDComod.{u, u} k A} (f : M ⟶ M'),
      F.map (d M ≫ P.map (W.map f) ▷ B) = F.map (P.map (W.map f) ≫ d M'))
    (hmul : ∀ M N, F.map ((δ P _ _ ≫ leibniz (𝟙 _) (d M) (𝟙 _) (d N) ≫ μ P _ _ ▷ B) ≫
      P.map (μ W M N) ▷ B) = F.map (P.map (μ W M N) ≫ d (M ⊗ N))) :
    ∃ (p : Q ⟶ Q) (θ : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) Q),
      (∀ M, θ.app M = w M ≫ M ◁ p) ∧ ∀ M, θ.app M = 0 → F.map (d M) = 0 := by
  have hs {M M' : S} (f : M ⟶ M') : Δ.map (P.map f) ≫ s.app M' = s.app M ≫ f := s.naturality f
  have hsub {M M' : S} {ω ω' : M ⟶ M' ⊗ W.obj Q} {x x'}
      (h : IsGysinMap (fun M => s.app M) τ i l ω x)
      (h' : IsGysinMap (fun M => s.app M) τ i l ω' x') :
      IsGysinMap (fun M => s.app M) τ i l (ω - ω') (x - x') := by
    simpa only [sub_eq_add_neg] using h.add h'.neg
  let K (M M' : FDComod.{u, u} k A) : AddSubgroup (M ⟶ M' ⊗ Q) :=
    { carrier := {u | ∃ x, IsGysinMap (fun M => s.app M) τ i l (W.map u ≫ δ W M' Q) x ∧ F.map x = 0}
      zero_mem' := ⟨0, by simpa using IsGysinMap.zero, F.map_zero _ _⟩
      add_mem' := by
        rintro u v ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
        exact ⟨x + y, by simpa [W.map_add] using hx.add hy, by rw [F.map_add, hx', hy', add_zero]⟩
      neg_mem' := by
        rintro u ⟨x, hx, hx'⟩
        exact ⟨-x, by simpa [W.map_neg] using hx.neg, by rw [F.map_neg, hx', neg_zero]⟩ }
  have mem {M M' : FDComod.{u, u} k A} {u : M ⟶ M' ⊗ Q} {ω x}
      (hx : IsGysinMap (fun M => s.app M) τ i l ω x) (hx' : F.map x = 0)
      (e : ω = W.map u ≫ δ W M' Q) : u ∈ K M M' := ⟨x, e ▸ hx, hx'⟩
  have hK {M M' N N' : FDComod.{u, u} k A} (f : N ⟶ M) {u : M ⟶ M' ⊗ Q} (g : M' ⟶ N')
      (hu : u ∈ K M M') : f ≫ u ≫ g ▷ Q ∈ K N N' := by
    obtain ⟨x, hx, hx'⟩ := hu
    exact mem (hx.comp hs (W.map f) (W.map g)) (by simp [hx']) (by simp)
  have hK' (V : FDComod.{u, u} k A) {M M' : FDComod.{u, u} k A} {u : M ⟶ M' ⊗ Q}
      (hu : u ∈ K M M') : V ◁ u ≫ (α_ V M' Q).inv ∈ K (V ⊗ M) (V ⊗ M') := by
    obtain ⟨x, hx, hx'⟩ := hu
    refine mem ((hx.leibnizRight (W.obj V)).comp hs (δ W V M) (μ W V M')) ?_ ?_
    · simp [leibnizRight_id, hF _ hx']
    · rw [← leibnizRight_id, map_leibnizRight, W.map_id]
  have hw {M M' : FDComod.{u, u} k A} (f : M ⟶ M') : f ≫ w M' - w M ≫ f ▷ Q ∈ K M M' := by
    refine mem (hsub ((hd M').comp hs (W.map f) (𝟙 _)) ((hd M).comp hs (𝟙 _) (W.map f))) ?_ ?_
    · simp only [P.map_id, id_comp, id_whiskerRight, comp_id, F.map_sub, hnat, sub_self]
    · simp [W.map_sub]
  have hw' (V M : FDComod.{u, u} k A) :
      w (V ⊗ M) - leibniz (𝟙 V) (w V) (𝟙 M) (w M) ∈ K (V ⊗ M) (V ⊗ M) := by
    refine mem (hsub (hd (V ⊗ M)) ((((hd V).leibnizLeft (W.obj M)).add
      ((hd M).leibnizRight (W.obj V))).comp hs (δ W V M) (μ W V M))) ?_ ?_
    · have h : F.map (d (V ⊗ M)) =
          F.map (P.map (δ W V M)) ≫ F.map (P.map (μ W V M) ≫ d (V ⊗ M)) := by
        rw [← F.map_comp, ← P.map_comp_assoc, Functor.Monoidal.δ_μ, P.map_id, id_comp]
      rw [F.map_sub, h, ← hmul, leibniz, ← F.map_comp, sub_eq_zero]
      simp only [Preadditive.add_comp, Preadditive.comp_add, assoc]
    · rw [W.map_sub, leibniz, W.map_add]
      simp only [Preadditive.sub_comp, Preadditive.add_comp, Preadditive.comp_add,
        map_leibnizLeft, map_leibnizRight, W.map_id]
  obtain ⟨p, θ, hθ, hp⟩ := exists_naturalDerivation_of_forall_mem hK hK' hw hw'
  refine ⟨p, θ, hθ, fun M h => ?_⟩
  obtain ⟨x, hx, hx'⟩ := (hp (w M)).1 ((hθ M).symm.trans h)
  rw [hu M hx, hx']

end SatakeTheory.MainEquivalence
