import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedValues
import Canon.Lemmas.SatakeTheory.Existence.ExteriorValues
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.BaseChangeFunctors
import Canon.Lemmas.SatakeTheory.Unique.Linear.PlainTuples
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.InducedUnits

/-!
# Products with structure sheaves

On the sheaves on tuples of points the convolution with the structure sheaf at one more step is
trivial.  For this family does not see the kinds of colours, and a base colour can be put beside
another one together with its structure sheaf.

## Main definitions and results

* `SatakeTheory.HasUnitArrows M O`: the convolution with the value of the section `O` is trivial.
* `SatakeTheory.BesideBase.hasUnitArrows`: families that do not see the kinds of colours.
* `SatakeTheory.hasUnitArrows_unitTuples`: the sheaves on tuples.
-/

universe w v u

open CategoryTheory LanglandsStatement FactorisationOperad InfinityCat
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒯 : Type u} [Category.{v} 𝒯]

/-- An object over two steps whose second member is the value of a section at one step has its first
member as universal image under convolution, compatibly with maps to the section. -/
def HasUnitArrows (M : 𝒯 ⥤ FactorisationOperad.{w}) (O : FactorisationOperad.{w} ⥤ 𝒯) : Prop :=
  ∀ ⦃Z N : 𝒯⦄ ⦃n₀ : Z ⟶ N⦄ ⦃n₁ : Z ⟶ O.obj (steps 1)⦄,
    M.IsStronglyCocartesian (singleStep (0 : Fin 2)) n₀ →
    M.IsStronglyCocartesian (singleStep (1 : Fin 2)) n₁ →
    ∃ r : Z ⟶ N, M.IsStronglyCocartesian convolvePair r ∧
      ∀ (f : N ⟶ O.obj (steps 1)) (θ : Z ⟶ O.obj (steps 2)), M.IsHomLift (𝟙 (steps 1)) f →
        M.IsHomLift (𝟙 (steps 2)) θ → θ ≫ O.map (singleStep 0) = n₀ ≫ f →
          θ ≫ O.map (singleStep 1) = n₁ → θ ≫ O.map convolvePair = r ≫ f

namespace BesideBase

/-- The base colour of one step as the first of two. -/
def placeFirst : forgetKinds.{w}.obj (steps 1) ⟶ forgetKinds.obj (steps 2) :=
  rankedMap (X := forgetKinds.obj (steps 1)) (Y := forgetKinds.obj (steps 2))
    (fun _ => some (0 : Fin 2)) (fun _ _ _ i => i) (fun _ _ _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ h => nomatch h) (fun a => a) fun _ _ _ h => nomatch h

/-- One of two steps, on base colours. -/
theorem map_singleStep (i : Fin 2) :
    forgetKinds.{w}.map (singleStep i) = positionMap (forgetKinds.obj (steps 2)) i := by
  rw [← positionMap_steps]
  exact hom_ext_of_base (fun _ => rfl) rfl fun _ _ _ _ _ => rfl

/-- The first of two base colours is the given one. -/
theorem placeFirst_comp_zero :
    placeFirst.{w} ≫ positionMap (forgetKinds.obj (steps 2)) (0 : Fin 2) = 𝟙 _ :=
  hom_ext_of_base (fun _ => rfl) (funext fun _ => congrArg some (Subsingleton.elim _ _))
    fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- The second of two base colours comes from no colours. -/
theorem placeFirst_comp_one :
    placeFirst.{w} ≫ positionMap (forgetKinds.obj (steps 2)) (1 : Fin 2) =
      forgetAll.app (steps 1) ≫ addAll.app (steps 1) :=
  eq_of_index_eq_none (fun _ => rfl) (fun _ => rfl) fun _ => rfl

/-- Both base colours together are the given one. -/
theorem placeFirst_comp_convolvePair :
    placeFirst.{w} ≫ forgetKinds.map convolvePair = 𝟙 _ :=
  hom_ext_of_base (fun _ => rfl) (funext fun _ => congrArg some (Subsingleton.elim _ _))
    fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

variable {P : 𝒯 ⥤ FactorisationOperad.{w}} (hP : HasTuples P) {B : 𝒯 ⥤ 𝒯}
  (hB : IsPullbackFunctor B P forgetKinds P)

include hP hB

/-- A base change of a category of tuples keeps universal arrows. -/
theorem isStronglyCocartesian_map_of_isPullbackFunctor {X Y : FactorisationOperad.{w}} {g : X ⟶ Y}
    {x y : 𝒯} {ψ : x ⟶ y} (hψ : P.IsStronglyCocartesian g ψ) :
    P.IsStronglyCocartesian (forgetKinds.map g) (B.map ψ) := by
  have hg := hB.isHomLift_map g ψ hψ.toIsHomLift
  obtain ⟨w, φ, hφ⟩ := hP.hasImages (forgetKinds.map g) (B.obj x)
    (IsHomLift.domain_eq P (forgetKinds.map g) (B.map ψ))
  obtain ⟨a, ha, rfl⟩ := hB.exists_obj Y w (IsHomLift.codomain_eq P (forgetKinds.map g) φ)
  obtain ⟨φ, ⟨hφ', rfl⟩, -⟩ := hB.existsUnique_hom g (IsHomLift.domain_eq P g ψ) ha φ
    hφ.toIsHomLift
  have hφc := hB.isStronglyCocartesian g φ hφ' hφ
  obtain ⟨i, hi, rfl⟩ := exists_fac (g := 𝟙 Y) hφc hψ.toIsHomLift (Category.comp_id g).symm
  have hi' := isStronglyCocartesian_of_fac hφc hi hψ (Category.comp_id g).symm
  have : IsIso i := Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 Y) i
  rw [B.map_comp]
  have := hB.isHomLift_map (𝟙 Y) i hi
  exact isStronglyCocartesian_comp hφ (Functor.IsStronglyCocartesian.of_isIso P
    (forgetKinds.map (𝟙 Y)) (B.map i)) (by rw [forgetKinds.map_id, Category.comp_id])

/-- **Families that do not see the kinds of colours** have trivial products with a section of
universal maps that is a base change of itself. -/
theorem hasUnitArrows {O : FactorisationOperad.{w} ⥤ 𝒯}
    (hO : ∀ {X Y : FactorisationOperad.{w}} (f : X ⟶ Y), P.IsStronglyCocartesian f (O.map f))
    (e : O ⋙ B ≅ forgetKinds ⋙ O)
    (he : ∀ X, P.IsHomLift (𝟙 (forgetKinds.obj X)) (e.hom.app X)) : HasUnitArrows P O := by
  intro Z N n₀ n₁ h₀ h₁
  have hZ : P.obj Z = steps 2 := IsHomLift.domain_eq P (singleStep (0 : Fin 2)) n₀
  have hN : P.obj N = steps 1 := IsHomLift.codomain_eq P (singleStep (0 : Fin 2)) n₀
  have hb : ∀ b : Fin (forgetKinds.{w}.obj (steps 2)).index.card,
      b = (0 : Fin 2) ∨ b = (1 : Fin 2) := Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hBN : P.obj (B.obj N) = forgetKinds.obj (steps 1) :=
    have := hB.isHomLift_map (𝟙 (steps 1)) (𝟙 N) (IsHomLift.id hN)
    IsHomLift.domain_eq P (forgetKinds.map (𝟙 (steps 1))) (B.map (𝟙 N))
  have hidN := IsHomLift.id (p := P) hBN
  have hm₀ := isStronglyCocartesian_map_of_isPullbackFunctor hP hB h₀
  have hm₁ := isStronglyCocartesian_map_of_isPullbackFunctor hP hB h₁
  rw [map_singleStep] at hm₀ hm₁
  -- the unit beside no colours
  have hno : P.obj (O.obj noColours) = noColours :=
    have := (hO (𝟙 noColours)).toIsHomLift
    IsHomLift.domain_eq P (𝟙 noColours) (O.map (𝟙 noColours))
  obtain ⟨t, ⟨ht, -⟩, hu⟩ := hP.hasMembers (forgetAll.app (steps 1)) hBN hno
    (E := fun _ => N) (fun b => b.elim0) (fun b => b.elim0) (fun b => b.elim0) fun b => b.elim0
  have htc : P.IsStronglyCocartesian (forgetAll.app (steps 1)) t :=
    hP.isStronglyCocartesian_of_members (z := fun _ => N) (π := fun b => b.elim0)
      (fun b => b.elim0) ht fun b => b.elim0
  have hec : P.IsStronglyCocartesian (𝟙 (forgetKinds.obj (steps 1))) (e.inv.app (steps 1)) := by
    have : P.IsHomLift (𝟙 (forgetKinds.obj (steps 1))) (e.app (steps 1)).hom := he _
    have := IsHomLift.lift_id_inv P (forgetKinds.obj (steps 1)) (e.app (steps 1))
    exact .of_isIso P (𝟙 _) (e.app (steps 1)).inv
  have hφ₁ : P.IsStronglyCocartesian
      (placeFirst ≫ positionMap (forgetKinds.obj (steps 2)) (1 : Fin 2))
        (t ≫ O.map (addAll.app (steps 1)) ≫ e.inv.app (steps 1)) :=
    isStronglyCocartesian_comp htc (isStronglyCocartesian_comp (hO _) hec rfl)
      (placeFirst_comp_one.trans
        (congrArg (forgetAll.app (steps 1) ≫ ·) (Category.comp_id _).symm))
  have hφ₀ : P.IsStronglyCocartesian
      (placeFirst ≫ positionMap (forgetKinds.obj (steps 2)) (0 : Fin 2)) (𝟙 (B.obj N)) :=
    placeFirst_comp_zero ▸ Functor.IsStronglyCocartesian.of_isIso P (𝟙 _) (𝟙 (B.obj N))
  obtain ⟨ν, ⟨hν, hν₀, hν₁⟩, -⟩ := hP.existsUnique_hom_pair placeFirst hb _ _ hm₀ hm₁ _ _
    hφ₀.toIsHomLift hφ₁.toIsHomLift hne
  have hνc : P.IsStronglyCocartesian placeFirst ν :=
    hP.isStronglyCocartesian_of_parts placeFirst hb hne _ _ hm₀ hm₁ ν hν (hν₀ ▸ hφ₀) (hν₁ ▸ hφ₁)
  -- the product
  obtain ⟨ρ, hρ, hνρ⟩ := exists_fac (g := forgetKinds.map convolvePair) hνc hidN
    placeFirst_comp_convolvePair.symm
  obtain ⟨r, ⟨hr, rfl⟩, -⟩ := hB.existsUnique_hom convolvePair hZ hN ρ hρ
  refine ⟨r, hB.isStronglyCocartesian _ r hr (isStronglyCocartesian_of_fac hνc hρ
    (hνρ ▸ Functor.IsStronglyCocartesian.of_isIso P (𝟙 _) (𝟙 (B.obj N)))
      placeFirst_comp_convolvePair.symm), fun f θ hf hθ hθ₀ hθ₁ => ?_⟩
  have hn : ∀ {X Y : FactorisationOperad.{w}} (g : X ⟶ Y), B.map (O.map g) ≫ e.hom.app Y =
      e.hom.app X ≫ O.map (forgetKinds.map g) := fun g => e.hom.naturality g
  have hBf := hB.isHomLift_map _ f hf
  have hπ : ∀ i : Fin 2, P.IsStronglyCocartesian (positionMap (forgetKinds.obj (steps 2)) i)
      (O.map (forgetKinds.map (singleStep i))) := fun i =>
    Eq.mp (congrArg (fun g => P.IsStronglyCocartesian g (O.map (forgetKinds.map (singleStep i))))
      (map_singleStep i)) (hO _)
  have hp₀ : O.map placeFirst ≫ O.map (forgetKinds.map (singleStep 0)) = 𝟙 _ :=
    (O.map_comp _ _).symm.trans ((congrArg O.map ((congrArg (placeFirst ≫ ·)
      (map_singleStep 0)).trans placeFirst_comp_zero)).trans (O.map_id _))
  have hp₁ : O.map placeFirst ≫ O.map (forgetKinds.map (singleStep 1)) =
      O.map (forgetAll.app (steps 1)) ≫ O.map (addAll.app (steps 1)) :=
    (O.map_comp _ _).symm.trans ((congrArg O.map ((congrArg (placeFirst ≫ ·)
      (map_singleStep 1)).trans placeFirst_comp_one)).trans (O.map_comp _ _))
  have hp : O.map placeFirst ≫ O.map (forgetKinds.map convolvePair) = 𝟙 _ :=
    (O.map_comp _ _).symm.trans ((congrArg O.map placeFirst_comp_convolvePair).trans (O.map_id _))
  have ht' : B.map f ≫ e.hom.app (steps 1) ≫ O.map (forgetAll.app (steps 1)) = t :=
    hu _ ⟨isHomLift_comp hBf (isHomLift_comp (he (steps 1)) (hO _).toIsHomLift rfl) (by
      rw [forgetKinds.map_id, Category.id_comp, Category.id_comp]), fun b => b.elim0⟩
  have hθ' : ν ≫ B.map θ ≫ e.hom.app (steps 2) =
      B.map f ≫ e.hom.app (steps 1) ≫ O.map placeFirst := by
    refine hP.hom_ext_pair hb hne (hπ 0) (hπ 1) ?_ ?_
    · simp only [Category.assoc]
      rw [hp₀, ← hn, ← B.map_comp_assoc, hθ₀, B.map_comp_assoc, reassoc_of% hν₀]
      exact congrArg (B.map f ≫ ·) (Category.comp_id _).symm
    · simp only [Category.assoc]
      rw [hp₁, ← hn, ← B.map_comp_assoc, hθ₁, reassoc_of% hν₁, reassoc_of% ht']
      exact (congrArg (t ≫ O.map _ ≫ ·) (e.inv_hom_id_app (steps 1))).trans
        (congrArg (t ≫ ·) (Category.comp_id _))
  have h₁ := isHomLift_comp hθ (hO convolvePair).toIsHomLift (Category.id_comp _).symm
  have h₂ := isHomLift_comp hr hf (Category.comp_id _).symm
  refine hB.hom_ext convolvePair h₁ h₂ (eq_of_fac hνc (hB.isHomLift_map convolvePair _ h₁)
    (hB.isHomLift_map convolvePair _ h₂) ?_)
  rw [B.map_comp r, reassoc_of% hνρ, ← cancel_mono (e.hom.app (steps 1)), B.map_comp]
  simp only [Category.assoc]
  rw [hn, reassoc_of% hθ', hp]
  exact congrArg (B.map f ≫ ·) (Category.comp_id _)

end BesideBase

open AlgebraicGeometry SSet LanglandsSpectral LanglandsTheory

/-- **The convolution with structure sheaves is trivial** on the sheaves on tuples of points. -/
theorem hasUnitArrows_unitTuples {k : Type w} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) :
    HasUnitArrows (indexFunctor (tupleFamily.proj X)) (nerveHoFunctor (unitTuples X)) := by
  obtain ⟨b, sq, hb⟩ := BesideBase.exists_isPullback_tupleFamily X
  have := (isCoCartesianFibration_tupleFamily X).1
  have := quasicategory_of_innerFibration (tupleFamily.proj X)
  have e : nerveHoFunctor (unitTuples X) ⋙ mapHo b =
      BesideBase.forgetKinds ⋙ nerveHoFunctor (unitTuples X) := by
    rw [nerveHoFunctor_comp, hb, comp_nerveHoFunctor_of_small]
  refine BesideBase.hasUnitArrows (hasSheafTuples_operationTuples X).hasTuples
    (isPullbackFunctor_mapHo sq) (fun f => isStronglyCocartesian_nerveHoFunctor_of_section
      (unitTuples_proj X) f (isCoCartesianEdge_unitTuples X _)) (eqToIso e) fun Y => ?_
  have hY : (indexFunctor (tupleFamily.proj X)).obj ((BesideBase.forgetKinds ⋙
      nerveHoFunctor (unitTuples X)).obj Y) = BesideBase.forgetKinds.obj Y :=
    Functor.congr_obj (nerveHoFunctor_comp_indexFunctor_of_section (unitTuples_proj X)) _
  rw [eqToIso.hom, eqToHom_app]
  exact IsHomLift.eqToHom_codomain_lift_id _ hY

end SatakeTheory

end
