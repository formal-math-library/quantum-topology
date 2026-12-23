import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.BundleClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.ModuleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ExteriorClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FractionValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PowerSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.TupleEntries

/-!
# Coefficients of the crystals of a family of local systems

Let `S` be an affine prestack with a map to the local systems on `X`, and `N` the sheaf of a module
on `S`.  On a power of `X` the maps from the exterior power of a bundle, at the universal local
system, to `N` are the maps to a crystal.  If the forms for one label over affine opens of `X` are
known from their values at a point, then so are the sections of this crystal over products of the
opens: their coefficients are the families spanned by products.

## Main results

* `SatakeTheory.CoarseFunctor.hasChartValues_of_hasFormValues`: the coefficients.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne AlgebraicGeometry SatakeTheory.Tori
  Functor.LaxMonoidal Functor.OplaxMonoidal Simplicial
open AlgebraicGeometry.BeilinsonDrinfeld (coord power)
open LanglandsTheory.CrystalPoint (openDeRham schemePrestack)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap

/-- Values of forms at equal points. -/
theorem HasFormValues.congr {𝒮 : Type*} [Category* 𝒮] {𝒜 : 𝒮 → Type*} [∀ A, Category* (𝒜 A)]
    [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
    {T A Z B X : 𝒮} {a : T ⟶ A} {y y' : T ⟶ Z} {g : A ⟶ B} {t : Z ⟶ B} {z : A ⟶ X} {s : Z ⟶ X}
    {hg : a ≫ g = y ≫ t} {hz : a ≫ z = y ≫ s} {O : 𝒜 B} {P : 𝒜 X} {κ ν R : Type*}
    {v : ν → (𝟙_ _ ⟶ (F.map g).obj O)} {c : κ → (𝟙_ _ ⟶ (F.map z).obj P)}
    {ρ : R → End (𝟙_ (𝒜 T))} {E : Set (ν × κ → R)} (h : HasFormValues F hg hz v c ρ E)
    (hy : y = y') (hg' : a ≫ g = y' ≫ t) (hz' : a ≫ z = y' ≫ s) :
    HasFormValues F hg' hz' v c ρ E := by
  subst hy
  exact h

/-- Universal maps from the values of isomorphic functors. -/
theorem bijective_map_comp_inv {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G : D ⥤ E} (i : F ≅ G) {Φ : C ⥤ D} {A : C} {N : E} {e : F.obj (Φ.obj A) ⟶ N}
    (he : ∀ Z, Function.Bijective fun a : Z ⟶ A => F.map (Φ.map a) ≫ e) (Z : C) :
    Function.Bijective fun a : Z ⟶ A => G.map (Φ.map a) ≫ i.inv.app _ ≫ e := by
  convert ((i.app (Φ.obj Z)).homFromEquiv (Z := N)).bijective.comp (he Z) using 1
  funext a
  simp

/-- A universal map from the pullbacks along two maps, as one from that along the composite. -/
theorem exists_universal_comp {k : Type u} [Field k] [CharZero k] {S D Q : Prestack k} {f : S ⟶ D}
    {g : D ⟶ Q} {h : S ⟶ Q} (w : f ≫ g = h) {C : Type*} [Category* C]
    {Φ : C ⥤ StableHomotopy (isStableCategory_qcoh Q)} {A : C}
    {N : StableHomotopy (isStableCategory_qcoh S)}
    {e : (hoPull f).obj ((hoPull g).obj (Φ.obj A)) ⟶ N}
    (he : ∀ Z, Function.Bijective fun a : Z ⟶ A => (hoPull f).map ((hoPull g).map (Φ.map a)) ≫ e) :
    ∃ e' : (hoPull h).obj (Φ.obj A) ⟶ N, Arrow.mk e' = Arrow.mk e ∧
      ∀ Z, Function.Bijective fun a : Z ⟶ A => (hoPull h).map (Φ.map a) ≫ e' :=
  ⟨(hoPullComp w).inv.app _ ≫ e, (congrArg Arrow.mk (congrArg (_ ≫ ·)
    (Category.comp_id e).symm)).trans (arrowMk_comp_eq e (exists_inv_app_eq
      (exists_hoPullComp_app w _)) ⟨rfl, rfl⟩), bijective_map_comp_inv (hoPullComp w) he⟩

section Entries

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {b : ℕ}

/-- **The entries of the tuples in a chart** lie in the given opens. -/
theorem exists_entryChart (U : Fin (b + 1) → X.left.Opens) (a : Fin (b + 1)) :
    ∃ q : (schemePrestack (openOver (powerOpen U))).deRham ⟶
        (schemePrestack (openOver (U a))).deRham,
      q ≫ openDeRham (U a) = powerChart U ≫ CoarseFunctor.tupleEntry a := by
  let c := coord (𝟙 (power X (Labels.{u} b))) ⟨a⟩
  obtain ⟨p, hp, -⟩ := openOver_lift (U a) (openι (powerOpen U) ≫ c) (by
    rintro _ ⟨t, rfl⟩
    exact (iInf_le _ a : powerOpen U ≤ c.left ⁻¹ᵁ U a) t.2)
  refine ⟨(schemeDeRham k).map p, ((schemeDeRham k).map_comp _ _).symm.trans
    ((congrArg _ hp).trans (((schemeDeRham k).map_comp _ _).trans ?_))⟩
  refine Eq.symm ((Category.assoc _ _ _).trans (congrArg (openDeRham _ ≫ ·) ?_))
  exact Iso.inv_hom_id_assoc (tuplesPowerIso X (Labels.{u} b)) _

end Entries

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- The exterior powers of a dualisable sheaf are dualisable. -/
theorem toSkeleton_exteriorPower_mem {X : Over (Spec (CommRingCat.of k))} {B Q : Prestack k}
    {J : Type u} (l : List J) {O : ColoursQCoh hm B} (hO : toSkeleton O ∈ dualisableClasses B)
    (r : Q ⟶ spreadPrestack X B J) : toSkeleton (((colourPullbacks hm).map r).obj
      (exteriorPower (colourPullbacks hm) (entryValue X B) O l)) ∈ dualisableClasses Q := by
  have h : toSkeleton (exteriorPower (colourPullbacks hm) (entryValue X B) O l) ∈
      dualisableClasses (spreadPrestack X B J) := by
    refine (toSkeleton_exteriorProduct (hm := hm) (X := X) (fun _ : J => O) l).symm ▸ ?_
    refine Submonoid.list_prod_mem _ fun c hc => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    exact pullbackClass_mem_dualisableClasses _ hO
  exact (toSkeleton_colourPullback r _).symm ▸ pullbackClass_mem_dualisableClasses r h

/-- Pullback along a map and back along a section. -/
theorem exists_colourPullbacks_id {F : TensorPullback (ColoursQCoh hm)}
    (hF : F = colourPullbacks hm) {X Y : Prestack k} {φ : X ⟶ Y} {ψ : Y ⟶ X} (w : φ ≫ ψ = 𝟙 X) :
    ∃ e : F.map ψ ⋙ F.map φ ≅ 𝟭 (ColoursQCoh hm X),
      NatTrans.IsMonoidal e.hom ∧ ∀ A, ∃ h, e.hom.app A = eqToHom h := by
  subst hF
  obtain ⟨e, he, h⟩ := LanglandsSpectral.exists_colourPullback_id w
  exact ⟨e, he, fun A => ⟨_, h A⟩⟩

section Affine

variable {S : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)

include hw

/-- Sheaves whose value has no homology in other degrees than zero are connective. -/
theorem toSkeleton_mem_connectiveClasses_of_value {N : StableHomotopy (isStableCategory_qcoh S)}
    (hN : ∀ a, ∀ m : ℤ, m ≠ 0 → ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes m) :
    toSkeleton ((toColours hm S).obj N) ∈ connectiveClasses S :=
  ⟨N.as.as, connectiveHo_of_value hw fun a m hm => hN a m hm.ne, rfl⟩

/-- Universal forms stay universal over charts. -/
theorem bijective_restrictForm {W Z : Prestack k} (s : W ⟶ Z) {E : ColoursQCoh hm (prod S Z)}
    (hE : toSkeleton E ∈ dualisableClasses (prod S Z))
    (hs : prod.map (𝟙 S) s ≫ prod.snd S Z = prod.snd S W ≫ s) {A : ColoursQCoh hm Z}
    {M : ColoursQCoh hm (prod S Z)} {a : E ⊗ ((colourPullbacks hm).map (prod.snd S Z)).obj A ⟶ M}
    (ha : ∀ Y, Function.Bijective fun f : Y ⟶ A =>
      E ◁ ((colourPullbacks hm).map (prod.snd S Z)).map f ≫ a) (Y : ColoursQCoh hm W) :
    Function.Bijective fun f : Y ⟶ ((colourPullbacks hm).map s).obj A =>
      restrictForm (colourPullbacks hm) hs a f := by
  have h : (pullbackSndSquare hm s).hom.app A = ((colourPullbacks hm).comp rfl).hom.app A ≫
      ((colourPullbacks hm).comp hs).inv.app A := by
    obtain ⟨e, he⟩ := exists_eqToHom_comp (isStrict_colourPullbacks hm rfl A)
      (exists_inv_app_eq (isStrict_colourPullbacks hm hs A))
    have h' : ∃ e, (pullbackSndSquare (S := S) hm s).hom.app A = eqToHom e :=
      exists_eqToHom_comp (exists_inv_app_eq (exists_pullbackColourMapOfEq_app hm rfl A))
        (exists_pullbackColourMapOfEq_app hm _ A)
    obtain ⟨e', he'⟩ := h'
    exact he'.trans he.symm
  exact (congrArg Function.Bijective (funext fun f => congrArg (fun b => _ ◁ (_ ≫ b) ≫ _) h)).mp
    (bijective_restrict_couniversal hw s hE ha Y)

end Affine

/-- Functions act on sections through the unit. -/
theorem comp_map_eq_colourFunction {S : Prestack k} {φ : End (unitObject S)}
    {N : StableHomotopy (isStableCategory_qcoh S)}
    {a b : (hoPull (toPoint S)).obj (unitObject (point k)) ⟶ N}
    (h : eqToHom (hoPull_obj_unitObject (toPoint S)).symm ≫ a =
      φ ≫ eqToHom (hoPull_obj_unitObject (toPoint S)).symm ≫ b) :
    let t (a : (hoPull (toPoint S)).obj (unitObject (point k)) ⟶ N) :=
      ε ((colourPullbacks hm).map (toPoint S)) ≫ ((colourPullbacks hm).map (toPoint S)).map
        (nonempty_toColours_unitObject_iso hm (point k)).some.inv ≫
          (toColoursPull hm (toPoint S)).inv.app _ ≫ (toColours hm S).map a
    t a = colourFunction hm S φ ≫ t b := by
  intro t
  have ht (a) : t a = (unitColour hm S).inv ≫
      (toColours hm S).map (eqToHom (hoPull_obj_unitObject (toPoint S)).symm ≫ a) := by
    simp only [t, unitColour, Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc,
      Iso.symm_inv, Functor.Monoidal.εIso_hom, Iso.app_inv]
    rw [← Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  have h' : colourFunction hm S φ =
    (unitColour hm S).inv ≫ (toColours hm S).map φ ≫ (unitColour hm S).hom := rfl
  rw [ht, ht, h, h', Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

variable {X : Over (Spec (CommRingCat.of k))} {b : ℕ}

/-- The products of the coefficients of the sections without poles. -/
theorem operatorVector_zero {x : point k ⟶ (schemePrestack X).deRham}
    (D : PoleVectors (pullbackColourMap hm x)) {z : point k ⟶ tuplesDeRham X (Labels.{u} b)}
    (hz : ∀ a, z ≫ CoarseFunctor.tupleEntry a = x) (p : Fin (b + 1) → ℕ) :
    operatorVector D 0 hz p = (toColours hm (point k)).preimage
      ((nonempty_toColours_unitObject_iso hm (point k)).some.hom ≫ (exteriorPowerVector
        (colourPullbacks hm) hz (fun i => D.coef 0 (p i)) ≫ ((colourPullbacks hm).map z).map
          ((toColours hm _).objObjPreimageIso _).inv) ≫ (toColoursPull hm z).inv.app _) := by
  have h : (fun i => D.coef (0 : ℕ) (p i - (0 : ℕ))) = fun i => D.coef 0 (p i) :=
    funext fun i => congrArg (D.coef 0) (sub_zero _)
  exact congrArg (toColours hm (point k)).preimage (congrArg (_ ≫ ·) ((congrArg (fun u =>
    exteriorPowerVector (colourPullbacks hm) hz u ≫ _) h).trans (Category.assoc _ _ _).symm))

/-- **The coefficients of the crystals of a family of local systems**: if the forms for one label
over affine opens are determined by their values at a point, then the sections over products of the
opens are determined by their coefficients, which are spanned by products. -/
theorem hasChartValues_of_hasFormValues {B : Prestack k}
    {x : point k ⟶ tuplesDeRham X (Labels.{u} 0)} {o : point k ⟶ spreadPrestack X B (Labels.{u} 0)}
    (ho : o ≫ spreadProj X B _ = x) {g : point k ⟶ B} (hg : o ≫ entryValue X B default = g)
    {c₀ : SheafClasses B} {O : ColoursQCoh hm B} (hO : toSkeleton O ∈ bundleClasses B)
    (θ : spreadFunctor X (fun _ : Labels.{u} b => c₀) ⋙ toColours hm _ ≅
      (sheafPullback (spreadProj X B (Labels.{u} b)) ⋙ toColours hm _) ⋙
        tensorLeft (exteriorPower (colourPullbacks hm) (entryValue X B) O
          ((List.finRange (b + 1)).map ULift.up)))
    {d : ℕ} {v₀ : Fin d → (𝟙_ _ ⟶ (pullbackColourMap hm g).obj O)}
    {x₁ : point k ⟶ (schemePrestack X).deRham} (D : PoleVectors (pullbackColourMap hm x₁))
    (hx : ∀ a, (x ≫ tuplesDiagonal X fun _ : Labels.{u} b => default) ≫
      CoarseFunctor.tupleEntry a = x₁) {U : Fin (b + 1) → X.left.Opens}
    (hP : ∀ a, ∃ (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (d : Y ⟶ (schemePrestack (openOver (U a))).deRham)
      (u : 𝟙_ _ ⟶ (pullbackColourMap hm d).obj ((pullbackColourMap hm (openDeRham (U a))).obj
        (D.obj 0))), IsStronglyInitial y ∧ IsUniversallyLeftAdjointable d ∧
          leftFibrations (Hom.points d) ∧ (pullbackColourMap hm d).IsUniversalArrowTo u)
    {y : point k ⟶ (schemePrestack (openOver (powerOpen U))).deRham}
    (hy : y ≫ powerChart U = x ≫ tuplesDiagonal X fun _ => default) {S : Prestack k}
    {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w) {f : S ⟶ localSystems X B}
    (hf₀ : f ≫ atPoint _ x ≫ restrictToTuple X B (Labels.{u} 0) = toPoint S ≫ o)
    (hf : toPoint S ≫ g = f ≫ atPoint _ x₁ ≫ universalMap X B) {R : Type u} [CommRing R]
    [Algebra k R] (φ : R ≃ₐ[k] End (unitObject S)) {E : Fin (b + 1) → Submodule R (Fin d × ℕ → R)}
    (hE : ∀ a {y : point k ⟶ (schemePrestack (openOver (U a))).deRham}
      (hy : y ≫ openDeRham (U a) = x₁), HasFormValues (colourPullbacks hm)
        (toPoint_comp_eq_system hy hf) (toPoint_comp_eq_snd hy) v₀ (fun n : ℕ => D.coef 0 n)
          (fun r => colourFunction hm S (φ r)) (E a : Set (Fin d × ℕ → R)))
    (hE' : ∀ a (M : Type (u + 1)) [AddCommGroup M] [Module R M],
      Function.Injective (tensorFamily M (E a).subtype))
    {N₀ : StableHomotopy (isStableCategory_qcoh (point k))} (α : R →ₐ[k] End N₀)
    {N : StableHomotopy (isStableCategory_qcoh S)}
    (hN : ∀ a, ∀ m : ℤ, m ≠ 0 → ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes m)
    {ε₀ : (hoPull (toPoint S)).obj N₀ ⟶ N}
    (hε₀ : ∀ Z, Function.Bijective fun g : Z ⟶ N₀ => (hoPull (toPoint S)).map g ≫ ε₀)
    (hα : ∀ (r : R) (g : unitObject (point k) ⟶ N₀), eqToHom (hoPull_obj_unitObject
        (toPoint S)).symm ≫ (hoPull (toPoint S)).map (g ≫ α r) ≫ ε₀ =
      φ r ≫ eqToHom (hoPull_obj_unitObject (toPoint S)).symm ≫ (hoPull (toPoint S)).map g ≫ ε₀)
    {A : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))}
    {e : (sheafPullback (prod.map f (𝟙 _))).obj
      ((sheafPullback (restrictToTuple X B (Labels.{u} b))).obj
        ((spreadFunctor X fun _ => c₀).obj A)) ⟶ (sheafPullback (prod.fst S _)).obj N}
    {ρ : (hoPull (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default)).obj
      ((spreadFunctor X fun _ => c₀).obj A) ⟶ N₀}
    (he : ∀ Z, Function.Bijective fun g : Z ⟶ A => (sheafPullback (prod.map f (𝟙 _))).map
      ((sheafPullback (restrictToTuple X B (Labels.{u} b))).map
        ((spreadFunctor X fun _ => c₀).map g)) ≫ e)
    (hρ : Arrow.mk ((sheafPullback
        (atPoint S (x ≫ tuplesDiagonal X fun _ : Labels.{u} b => default))).map e) =
      Arrow.mk ((sheafPullback (toPoint S)).map ρ ≫ ε₀)) :
    HasChartValues hy (operatorVector D 0 hx) (fun v => (bundleVector ho hg θ v₀ v).app A ≫ ρ)
      (productValues α.toRingHom E) := by
  choose q hq using exists_entryChart U
  let W : prod S (schemePrestack (openOver (powerOpen U))).deRham ⟶ prod S _ :=
    prod.map (𝟙 S) (powerChart U)
  have hW : W ≫ prod.snd S _ = prod.snd S _ ≫ powerChart U := prod.map_snd _ _
  have hW' : W ≫ prod.fst S _ = prod.fst S _ := (prod.map_fst _ _).trans (Category.comp_id _)
  obtain ⟨ι, hι, hι'⟩ := exists_colourPullbacks_id (hm := hm) rfl (φ := atPoint S y)
    (ψ := prod.fst S _) (prod.lift_fst _ _)
  let r := prod.map f (𝟙 (tuplesDeRham X (Labels.{u} b))) ≫ restrictToTuple X B (Labels.{u} b)
  have hr : r ≫ spreadProj X B _ = prod.snd S _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (restrictToTuple_comp_spreadProj X B (Labels.{u} b))).trans ((prod.map_snd _ _).trans
        (Category.comp_id _)))
  have hW₁ : atPoint S y ≫ W = atPoint S (x ≫ tuplesDiagonal X fun _ => default) := by
    rw [atPoint_prodMap, Category.id_comp, hy]
  have hcQ : toPoint S ≫ (o ≫ spreadDiagonal X B fun _ : Labels.{u} b => default) =
      atPoint S y ≫ W ≫ r :=
    (atPoint_map_restrictToTuple hf₀ _).symm.trans ((congrArg (· ≫ r) hW₁.symm).trans
      (Category.assoc _ _ _))
  have hm₁ (i : Fin (b + 1)) : (W ≫ r) ≫ entryValue X B ⟨i⟩ =
      prod.map (𝟙 S) (q i) ≫ prod.map f (openDeRham (U i)) ≫ universalMap X B := by
    suffices h : ∀ j : Labels.{u} b, j = ⟨i⟩ → (W ≫ r) ≫ entryValue X B j =
        prod.map (𝟙 S) (q i) ≫ prod.map f (openDeRham (U i)) ≫ universalMap X B from h ⟨i⟩ rfl
    intro j hj
    have h₁ : W ≫ prod.map f (𝟙 _) ≫ prod.map (𝟙 _) (entryPoint X j) =
        prod.map (𝟙 S) (q i) ≫ prod.map f (openDeRham (U i)) := by
      subst hj
      rw [prodMap_comp_prodMap, prodMap_comp_prodMap, prodMap_comp_prodMap, hq,
        tupleEntry_eq_entryPoint, Category.comp_id, Category.id_comp, Category.id_comp]
      rfl
    have h₃ : r ≫ entryValue X B j = (prod.map f (𝟙 _) ≫ prod.map (𝟙 _) (entryPoint X j)) ≫
        universalMap X B := by
      first
        | exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (restrictToTuple_entryValue X B j)).trans (Category.assoc _ _ _).symm)
        | exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (restrictToTuple_entryValue X B (Labels.{u} b) j)).trans (Category.assoc _ _ _).symm)
        | exact (Category.assoc _ _ _).trans ((congrArg (prod.map f (𝟙 _) ≫ ·)
            (restrictToTuple_entryValue ..)).trans (Category.assoc _ _ _).symm)
        | (simp only [r, Category.assoc]
           rw [restrictToTuple_entryValue])
    exact (Category.assoc _ _ _).trans ((congrArg (W ≫ ·) h₃).trans ((Category.assoc _ _
      _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))))
  have hF {Y Z : Prestack k} (f : Y ⟶ Z) : ((colourPullbacks hm).map f).Additive :=
    inferInstanceAs (pullbackColourMap hm f).Additive
  have hc : toPoint S ≫ y = atPoint S y ≫ prod.snd S _ := (prod.lift_snd _ _).symm
  have hr' (i : Fin (b + 1)) : prod.map (𝟙 S) (q i) ≫ prod.fst S _ = prod.fst S _ :=
    (prod.map_fst _ _).trans (Category.comp_id _)
  have hyq (i : Fin (b + 1)) : (y ≫ q i) ≫ openDeRham (U i) = x₁ :=
    (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (hq i)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hy).trans (hx i))))
  have hq' (i : Fin (b + 1)) : atPoint S y ≫ prod.map (𝟙 S) (q i) = atPoint S (y ≫ q i) :=
    (atPoint_prodMap (𝟙 S) y (q i)).trans (Category.id_comp _)
  have hg' (i : Fin (b + 1)) : toPoint S ≫ g = (atPoint S y ≫ prod.map (𝟙 S) (q i)) ≫
      prod.map f (openDeRham (U i)) ≫ universalMap X B :=
    (hq' i).symm ▸ toPoint_comp_eq_system (hyq i) hf
  have hx' (i : Fin (b + 1)) : toPoint S ≫ x₁ =
      (atPoint S y ≫ prod.map (𝟙 S) (q i)) ≫ prod.snd S _ ≫ openDeRham (U i) :=
    (hq' i).symm ▸ toPoint_comp_eq_snd (hyq i)
  have hτ (i : Fin (b + 1)) : (prod.snd S _ ≫ powerChart U) ≫ CoarseFunctor.tupleEntry i =
      prod.map (𝟙 S) (q i) ≫ prod.snd S _ ≫ openDeRham (U i) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hq i).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (prod.map_snd (𝟙 S) (q i)).symm).trans
        (Category.assoc _ _ _))))
  obtain ⟨e', h', he'⟩ := exists_universal_comp (rfl : _ = r) he
  have hρ' : Arrow.mk ((hoPull (atPoint S y ≫ W)).map e') =
      Arrow.mk ((hoPull (toPoint S)).map ρ ≫ ε₀) :=
    hW₁.symm ▸ (congrArg (hoPull _).mapArrow.obj h').trans hρ
  have hO₀ := bundleClasses_le B hO
  obtain ⟨hO₁, O₁, O', ⟨_⟩, h₁, hO'⟩ := hO
  obtain ⟨j₁⟩ := Quotient.exact h₁
  let _ : ExactPairing O O' := exactPairingCongrLeft j₁.symm
  have hsum := exists_sum_exteriorForm_powerOpen
    (t := fun i => prod.map f (openDeRham (U i)) ≫ universalMap X B) hw hO₁ hO' hP hq
      (toSkeleton_mem_connectiveClasses_of_value (hm := hm) hw hN)
  have key := injective_and_range_chartValues (colourPullbacks hm) (isStrict_colourPullbacks hm)
    (toColoursPull hm) (exists_toColoursPull_app hm) hW hW' hy hc (toPoint_comp_eq_snd hy) ι hι' hr
    (diagonal_proj b ho) hcQ hr' hg' hx' hm₁ hτ (diagonal_entryValue b hg) hx θ
    ((toColours hm _).objObjPreimageIso _) he' (fun ha => bijective_restrictForm hw (powerChart U)
      (toSkeleton_exteriorPower_mem _ hO₀ r) hW ha) hε₀ hρ'
    (nonempty_toColours_unitObject_iso hm (point k)).some
    (φ.toRingEquiv.trans (colourFunction hm S)) α.toRingHom
    (fun a g => comp_map_eq_colourFunction (hα a g)) (v := v₀) (u := fun n : ℕ => D.coef 0 n)
    (E := E) (fun i => (hE i (hyq i)).congr (hq' i).symm (hg' i) (hx' i)) hE' hsum
  let _ := Module.compHom (unitObject (point k) ⟶ N₀) α.toRingHom
  have h {a : _ → (Fin (b + 1) → Fin d × ℕ) → (unitObject (point k) ⟶ N₀)}
      (ha : ∀ v p, operatorVector D 0 hx (fun i => (p i).2) ≫ fibreMapOn (hoPullComp hy) v ≫
        (bundleVector ho hg θ v₀ fun i => (p i).1).app A ≫ ρ = a v p)
      (h : Function.Injective a ∧ Set.range a = tupleSpan (unitObject (point k) ⟶ N₀) E) :
      HasChartValues hy (operatorVector D 0 hx) (fun v => (bundleVector ho hg θ v₀ v).app A ≫ ρ)
        (productValues α.toRingHom E) := by
    refine hasChartValues_productValues hy (AddEquiv.refl _) (fun a m => rfl) ?_
    rw [funext fun v => funext (ha v)]
    exact ⟨h.1, h.2.trans (Set.image_id _).symm⟩
  refine h (fun v p => ?_) key
  exact (congrArg (· ≫ _) (operatorVector_zero D hx _)).trans (congrArg (fun t : hoPull _ ⟶
    spreadFunctor X (fun _ : Labels.{u} b => c₀) ⋙ hoPull _ =>
      _ ≫ fibreMapOn (hoPullComp hy) v ≫ t.app A ≫ ρ) rfl)

end SatakeTheory.CoarseFunctor

end
