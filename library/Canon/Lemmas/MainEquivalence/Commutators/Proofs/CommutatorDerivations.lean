import Canon.Lemmas.MainEquivalence.Commutators.Proofs.DiagonalIntegrals
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.NaturalCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ProductCommutators
import Canon.Lemmas.MainEquivalence.Deformations.GysinDerivations

/-!
# The natural derivation of a map of colours

Let `κ` be a map of colours for one label, from the unit to the sheaf of a representation `E` with a
shift.  Its commutators with the sheaves of representations are given by maps over two labels that
come from the diagonal, so by Gysin maps of maps `M ⟶ M ⊗ E`.  After one endomorphism of `E` these
are a natural derivation.  If it vanishes at `M`, then `κ` commutes with `M`.

## Main results

* `SatakeTheory.MainEquivalence.IsGysinOperator.unique`: Gysin maps are unique.
* `SatakeTheory.MainEquivalence.exists_isGysinOperator`: maps that come from the diagonal.
* `SatakeTheory.MainEquivalence.exists_naturalDerivation_of_isCommutator`: **the natural derivation.**
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor SatakeTheory.Tori
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {s n : ℕ} {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ} {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
  {ψ : Fin (s + 1) → Fin (n + 1)}

/-- Maps of sheaves with the same image have the same image after a tensor product. -/
theorem colourImage_map_whiskerLeft_id (hP : HasTuples P) (hQ : HasTuples Q)
    (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))) {a a' : A ⟶ A'}
    (e : (colourImage R hΦ n).map a = (colourImage R hΦ n).map a') :
    (colourImage R hΦ n).map ((sheafRelabel ψ).obj V ◁ a) =
      (colourImage R hΦ n).map ((sheafRelabel ψ).obj V ◁ a') := by
  have h := colourImage_map_whiskerLeft (hΦ := hΦ) (φ := id) (ψ := ψ) hP hQ (fun i => .inl ⟨i, rfl⟩)
    V e
  have h₁ (b : A ⟶ A') : (sheafRelabel ψ).obj V ◁ b =
      (sheafRelabel ψ).obj V ◁ relabelId.inv.app A ≫
        (sheafRelabel ψ).obj V ◁ (sheafRelabel id).map b ≫
          (sheafRelabel ψ).obj V ◁ relabelId.hom.app A' := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    refine congrArg _ ((Category.id_comp b).symm.trans ?_)
    exact (congrArg (· ≫ b) (relabelId.inv_hom_id_app A).symm).trans ((Category.assoc _ _ _).trans
      (congrArg (relabelId.inv.app A ≫ ·) (relabelId.hom.naturality b).symm))
  rw [h₁ a, h₁ a', Functor.map_comp, Functor.map_comp, h, ← Functor.map_comp, ← Functor.map_comp]

/-- Maps of sheaves whose image is zero have this property after a tensor product, too. -/
theorem colourImage_map_whiskerLeft_eq_zero [Preadditive (Q.Fiber (wholeObj.{u} n))]
    [Preadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
    [MonoidalPreadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
    [(colourImage R hΦ n).Additive] (hP : HasTuples P) (hQ : HasTuples Q)
    (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))) {a : A ⟶ A'}
    (e : (colourImage R hΦ n).map a = 0) :
    (colourImage R hΦ n).map ((sheafRelabel ψ).obj V ◁ a) = 0 := by
  rw [colourImage_map_whiskerLeft_id hP hQ V (e.trans (Functor.map_zero _ _ _).symm),
    MonoidalPreadditive.whiskerLeft_zero, Functor.map_zero]

/-- Commutators of a map from the unit are natural in the sheaf. -/
theorem IsCommutator.map_comp_of_atUnit [Preadditive (Q.Fiber (wholeObj.{u} n))] {r : ℕ}
    {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
    {V V' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))} {φ : Fin (r + 1) → Fin (n + 1)}
    {h : AreJointlySurjective φ ψ}
    {κ : (colourImage R hΦ r).obj (𝟙_ _) ⟶ (colourImage R hΦ r).obj B}
    {x : (sheafRelabel ψ).obj V ⟶ (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj B}
    {x' : (sheafRelabel ψ).obj V' ⟶ (sheafRelabel ψ).obj V' ⊗ (sheafRelabel φ).obj B}
    (hP : HasTuples P) (hQ : HasTuples Q) (hx : IsCommutator hΦ V h κ (atUnit φ x))
    (hx' : IsCommutator hΦ V' h κ (atUnit φ x')) (v : V ⟶ V') :
    (colourImage R hΦ n).map (x ≫ (sheafRelabel ψ).map v ▷ _) =
      (colourImage R hΦ n).map ((sheafRelabel ψ).map v ≫ x') := by
  have e := hx.map_comp_whiskerRight hP hQ hx' v
  rw [← cancel_epi ((colourImage R hΦ n).map ((sheafRelabel ψ).obj V ◁ η (sheafRelabel φ) ≫
    (ρ_ _).hom)), ← Functor.map_comp, ← Functor.map_comp]
  refine (congrArg _ ?_).trans (e.trans (congrArg _ ?_))
  · simp only [Category.assoc]
  · rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc]
    simp only [Category.assoc]

/-- A map from the unit commutes with a sheaf, if the image of its commutator is zero. -/
theorem IsCommutator.zero_of_map_eq_zero [∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))]
    [Preadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
    [(colourImage R hΦ n).Additive] {r : ℕ}
    {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
    {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))} {φ : Fin (r + 1) → Fin (n + 1)}
    {h : AreJointlySurjective φ ψ}
    {κ : (colourImage R hΦ r).obj (𝟙_ _) ⟶ (colourImage R hΦ r).obj B}
    {x : (sheafRelabel ψ).obj V ⟶ (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj B}
    (hx : IsCommutator hΦ V h κ (atUnit φ x)) (e : (colourImage R hΦ n).map x = 0) :
    IsCommutator hΦ V h κ 0 := by
  refine hx.congr_map ?_
  rw [Functor.map_zero, atUnit, ← Category.assoc, Functor.map_comp, e, comp_zero]

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

attribute [local instance] quasicategory_dgAlgebra additiveColours

section

variable {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {ℓ : sheafColours (point k)}
  {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}

/-- Isomorphisms on the diagonal are such on the spread prestack. -/
theorem isIso_atDiagonal_map (hχ : IsIso ((onDiagonal X).map χ)) :
    IsIso ((atDiagonal X W).map ((colourPullback (spreadProj X W _)).map χ)) := by
  have sq := isPullback_spreadDiagonal X W (φ := fun _ : Labels.{u} 1 => (⟨0⟩ : Labels.{u} 0))
    fun _ => ⟨⟨0⟩, congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _)⟩
  obtain ⟨e, -⟩ := exists_colourPullback_square
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w))
  exact (NatIso.isIso_map_iff e χ).2 (inferInstanceAs
    (IsIso ((colourPullback (spreadProj X W _)).map ((onDiagonal X).map χ))))

end

section

variable {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {ℓ : sheafColours (point k)}
  {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}
  {M M' N : sheafColours (spreadPrestack X W (Labels.{u} 0))} {ω : M ⟶ M' ⊗ N}
  {θ : (atLabel (⟨1⟩ : Labels.{u} 1)).obj M ⟶ (atLabel (⟨1⟩ : Labels.{u} 1)).obj M' ⊗
    (atLabel (⟨0⟩ : Labels.{u} 1)).obj (N ⊗ (constantColour _).obj ℓ)}

/-- Change of the coefficients of a Gysin map. -/
theorem IsGysinOperator.comp_whiskerLeft (h : IsGysinOperator τ χ ω θ)
    {N' : sheafColours (spreadPrestack X W (Labels.{u} 0))} (a : N ⟶ N') :
    IsGysinOperator τ χ (ω ≫ M' ◁ a) (θ ≫ (atLabel (⟨1⟩ : Labels.{u} 1)).obj M' ◁
      (atLabel (⟨0⟩ : Labels.{u} 1)).map (a ▷ _)) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_id
    (spreadDiagonal_diagonal (X := X) (W := W) (⟨0⟩ : Labels.{u} 1))
  refine IsGysinMap.comp_whiskerLeft h _ a ?_
  have h₁ := e.hom.naturality (a ▷ (constantColour _).obj ℓ)
  rw [he, he] at h₁
  exact h₁

variable {L : sheafColours (point k)}
  {h₀ : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj L} {c : ℓ ⟶ L}

variable (W) in
/-- Maps from the sheaf of the diagonal are seen there, on the spread prestack. -/
theorem IsDiagonalClass.injective_atDiagonal (hc : IsDiagonalClass τ χ h₀ c)
    (hd : IsUniversallyLeftAdjointable
      (tuplesDiagonal X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels 0)))
    (K Z : sheafColours (spreadPrestack X W (Labels.{u} 1))) :
    Function.Injective ((atDiagonal X W).map :
      (K ⊗ (colourPullback (spreadProj X W _)).obj T ⟶ Z) → _) := by
  have sq := isPullback_spreadDiagonal X W (φ := fun _ : Labels.{u} 1 => (⟨0⟩ : Labels.{u} 0))
    fun _ => ⟨⟨0⟩, congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _)⟩
  exact hc.injective_map hd sq.flip (Iso.refl _) K Z

/-- **Gysin maps are unique.** -/
theorem IsGysinOperator.unique (h : IsGysinOperator τ χ ω θ) {θ'} (h' : IsGysinOperator τ χ ω θ')
    (hc : IsDiagonalClass τ χ h₀ c) (hd : IsUniversallyLeftAdjointable
      (tuplesDiagonal X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels 0))) : θ = θ' :=
  IsGysinMap.unique (hc.injective_atDiagonal W hd _ _) h h'

end

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
  {V : FDComod.{u, u} k A ⥤ sheafColours (spreadPrestack X W (Labels.{u} 0))} [V.Braided]
  {E : FDComod.{u, u} k A} {T : sheafColours (tuplesDeRham X (Labels.{u} 1))}
  {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}

/-- A map through the class of the diagonal is a Gysin map of a map of representations. -/
theorem exists_isGysinOperator (hχ : IsIso ((onDiagonal X).map χ))
    (hV : ∀ {M N : FDComod.{u, u} k A} (x : V.obj M ⊗ (constantColour _).obj ℓ ⟶
      V.obj N ⊗ (constantColour _).obj ℓ), ∃ w : M ⟶ N, V.map w ▷ _ = x) (M : FDComod.{u, u} k A)
    (g : (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj M) ⊗
        (colourPullback (spreadProj X W _)).obj T ⟶ (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj M) ⊗
          (atLabel (⟨0⟩ : Labels.{u} 1)).obj (V.obj E ⊗ (constantColour _).obj ℓ)) :
    ∃ w : M ⟶ M ⊗ E, IsGysinOperator τ χ (V.map w ≫ δ V M E) ((ρ_ _).inv ≫
      (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj M) ◁ (ε (colourPullback (spreadProj X W _)) ≫
        (colourPullback (spreadProj X W _)).map τ) ≫ g) := by
  have := isIso_atDiagonal_map (W := W) hχ
  have key (x) : ∃ w : M ⟶ M ⊗ E, (V.map w ≫ δ V M E) ▷ (constantColour _).obj ℓ = x := by
    obtain ⟨w, hw⟩ := hV (x ≫ μ V M E ▷ _)
    refine ⟨w, ?_⟩
    rw [comp_whiskerRight, hw, Category.assoc, ← comp_whiskerRight, Functor.Monoidal.μ_δ,
      id_whiskerRight, Category.comp_id]
  obtain ⟨w, hw⟩ := key _
  exact ⟨w, .of_diagonal hw⟩

variable [TensorCat.IsSemisimple (FDComod.{u, u} k A)] [V.Additive] {L : sheafColours (point k)}
  {h₀ : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj L} {c : ℓ ⟶ L}

/-- Natural derivations from Gysin maps over two labels. -/
theorem exists_naturalDerivation_of_isGysinOperator (hc : IsDiagonalClass τ χ h₀ c)
    (hδ : IsUniversallyLeftAdjointable
      (tuplesDiagonal X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels 0)))
    {𝒯 : Type*} [Category* 𝒯] [Preadditive 𝒯]
    {F : sheafColours (spreadPrestack X W (Labels.{u} 1)) ⥤ 𝒯} [F.Additive]
    (hF : ∀ (N : sheafColours (spreadPrestack X W (Labels.{u} 0)))
      {M M' : sheafColours (spreadPrestack X W (Labels.{u} 1))} {a : M ⟶ M'},
        F.map a = 0 → F.map ((atLabel (⟨1⟩ : Labels.{u} 1)).obj N ◁ a) = 0)
    {w : ∀ M, M ⟶ M ⊗ E} {d : ∀ M, (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj M) ⟶
      (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj M) ⊗
        (atLabel (⟨0⟩ : Labels.{u} 1)).obj (V.obj E ⊗ (constantColour _).obj ℓ)}
    (hd : ∀ M, IsGysinOperator τ χ (V.map (w M) ≫ δ V M E) (d M))
    (hnat : ∀ {M M' : FDComod.{u, u} k A} (f : M ⟶ M'),
      F.map (d M ≫ (atLabel (⟨1⟩ : Labels.{u} 1)).map (V.map f) ▷ _) =
        F.map ((atLabel (⟨1⟩ : Labels.{u} 1)).map (V.map f) ≫ d M'))
    (hmul : ∀ M N, F.map ((δ (atLabel (⟨1⟩ : Labels.{u} 1)) _ _ ≫
      leibniz (𝟙 _) (d M) (𝟙 _) (d N) ≫ μ (atLabel (⟨1⟩ : Labels.{u} 1)) _ _ ▷ _) ≫
        (atLabel (⟨1⟩ : Labels.{u} 1)).map (μ V M N) ▷ _) =
          F.map ((atLabel (⟨1⟩ : Labels.{u} 1)).map (μ V M N) ≫ d (M ⊗ N))) :
    ∃ (p : E ⟶ E) (θ : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) E),
      (∀ M, θ.app M = w M ≫ M ◁ p) ∧ ∀ M, θ.app M = 0 → F.map (d M) = 0 := by
  obtain ⟨e, he, hes⟩ := exists_colourPullback_id
    (spreadDiagonal_diagonal (X := X) (W := W) (⟨1⟩ : Labels.{u} 1))
  have h₁ : (fun M => eqToHom (atDiagonal_atLabel (X := X) (W := W) (⟨1⟩ : Labels.{u} 1) M)) =
      fun M => e.hom.app M := funext fun M => (hes M).symm
  have : MonoidalPreadditive (sheafColours (spreadPrestack X W (Labels.{u} 0))) :=
    monoidalPreadditive_colours _
  have : (atDiagonal X W).Additive := additive_colourPullback _
  have hu (M) {x} (hx : IsGysinOperator τ χ (V.map (w M) ≫ δ V M E) x) : d M = x :=
    (hd M).unique hx hc hδ
  simp only [IsGysinOperator, h₁] at hd hu
  exact exists_naturalDerivation_of_isGysinMap hF hd hu hnat hmul

variable {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {Φ : ((SSet.truncation 2).obj (representationFamily X W)).HomotopyCategory ⥤ 𝒳}
  {hΦ : KeepsOperations (indexFunctor (representationFamily.proj X W)) Q Φ}
  [∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))]
  [∀ n, HasFiniteCoproducts (Q.Fiber (wholeObj.{u} n))]
  [∀ n, (colourImage (spreadReading X W) hΦ n).Additive]

/-- **The natural derivation of a map of colours** `κ`, if its commutators with the sheaves of
representations come from the diagonal. -/
theorem exists_naturalDerivation_of_isCommutator
    (hP : HasTuples (indexFunctor (representationFamily.proj X W)))
    (hQ : HasTuples Q) (hs : HasAdditiveJoins Q) (hc : IsDiagonalClass τ χ h₀ c)
    (hδ : IsUniversallyLeftAdjointable
      (tuplesDiagonal X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels 0)))
    (hV : ∀ {M N : FDComod.{u, u} k A} (x : V.obj M ⊗ (constantColour _).obj ℓ ⟶
      V.obj N ⊗ (constantColour _).obj ℓ), ∃ w : M ⟶ N, V.map w ▷ _ = x)
    {κ : (colourImage (spreadReading X W) hΦ 0).obj (𝟙_ _) ⟶
      (colourImage (spreadReading X W) hΦ 0).obj (V.obj E ⊗ (constantColour _).obj ℓ)}
    {h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1}
    (hκ : ∀ U, ∃ g, IsCommutator hΦ (V.obj U) h κ (atUnit (fun _ => 0) ((ρ_ _).inv ≫
      (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ◁ (ε (colourPullback (spreadProj X W _)) ≫
        (colourPullback (spreadProj X W _)).map τ) ≫ g))) :
    ∃ (p : E ⟶ E) (w : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) E)
      (θ : ∀ U, (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ⟶
        (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ⊗
          (atLabel (⟨0⟩ : Labels.{u} 1)).obj (V.obj E ⊗ (constantColour _).obj ℓ)),
      (∀ U, IsGysinOperator τ χ (V.map (w.app U) ≫ δ V U E) (θ U)) ∧
      (∀ U, IsCommutator hΦ (V.obj U) h (κ ≫ (colourImage (spreadReading X W) hΦ 0).map
        (V.map p ▷ (constantColour _).obj ℓ)) (atUnit (fun _ => 0) (θ U))) ∧
      ∀ U, w.app U = 0 → IsCommutator hΦ (V.obj U) h κ 0 := by
  have : MonoidalPreadditive (sheafColours (spreadPrestack X W (Labels.{u} 1))) :=
    monoidalPreadditive_colours _
  have H (U) : ∃ (w : U ⟶ U ⊗ E) (d : _ ⟶ _ ⊗ (sheafRelabel fun _ => 0).obj _),
      IsGysinOperator τ χ (V.map w ≫ δ V U E) d ∧
        IsCommutator hΦ (V.obj U) h κ (atUnit (fun _ => 0) d) := by
    obtain ⟨g, hg⟩ := hκ U
    obtain ⟨w, hw⟩ := exists_isGysinOperator (V := V) hc.isIso_onDiagonal hV U g
    exact ⟨w, _, hw, hg⟩
  choose w d hw hd using H
  obtain ⟨p, θ, hθ, hp⟩ := exists_naturalDerivation_of_isGysinOperator hc hδ
    (F := colourImage (spreadReading X W) hΦ 1)
    (fun N _ _ _ ha => colourImage_map_whiskerLeft_eq_zero
      (ψ := fun _ : Fin 1 => (1 : Fin 2)) hP hQ N ha) hw
    (fun f => (hd _).map_comp_of_atUnit hP hQ (hd _) (V.map f))
    fun M N => IsCommutator.map_comp_of_atUnit hP hQ
      (IsCommutator.leibniz hP hQ (k₁ := fun i => .inl ⟨i, rfl⟩) (k₂ := fun i => .inr ⟨i, rfl⟩)
        (hs _ 0) (hs _ 1) (hd M) (hd N)) (hd (M ⊗ N)) (μ V M N)
  refine ⟨p, θ, fun U => d U ≫ (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ◁
    (atLabel (⟨0⟩ : Labels.{u} 1)).map (V.map p ▷ _), fun U => ?_, fun U => ?_, fun U hU => ?_⟩
  · rw [hθ, V.map_comp, Category.assoc, ← δ_natural_right, ← Category.assoc]
    exact (hw U).comp_whiskerLeft (V.map p)
  · have h₂ := (hd U).comp_map hP (V.map p ▷ (constantColour _).obj ℓ)
    simpa only [atUnit, Category.assoc] using h₂
  · exact (hd U).zero_of_map_eq_zero (hp U hU)

end SatakeTheory.MainEquivalence
