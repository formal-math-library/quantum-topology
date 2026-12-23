import Canon.Lemmas.ClassicalLanglands.DerivedTensor.DerivedHom
import Canon.Lemmas.LanglandsSatake.Convolution.ProductFamily
import Canon.Lemmas.LanglandsSatake.Convolution.UniversalFamilyConverse
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartSum
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductBounds

/-!
# Universal families graded by codimension along squares

Universality of a family of classes among those graded by codimension does not depend on the
parts used to express it. Let `θ : a ⋙ g^* ⟶ μ^* ⋙ b` be a square of exact functors over smooth
maps, `b` carrying the projections of the parts of relative dimension of `μ` to those of `g`, and
let the derived mate of `θ` be invertible at the shifted parts of a module `K`. Then the image of a
family `ψ` universal along `μ` among those graded by codimension is universal along `g`, and the
cohomology of `g_* (b K)` is the image under `a` of that of `μ_* K`.

## Main results

* `LanglandsSatake.nonempty_homology_directImage_of_square`
* `LanglandsSatake.bijOn_gradedPre_codimensionClasses_of_square`
-/

noncomputable section

universe e w w' v v' u u'

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift

attribute [local instance 10000] sheafToPresheaf_isRightAdjoint

section Image

/-- The functor takes the `N i` to the `N' i`. -/
private def TakesTo {B : Type u} [Category.{v} B] {B' : Type u'} [Category.{v'} B'] {κ : Type}
    (b : B ⥤ B') (N : κ → B) (N' : κ → B') : Prop :=
  ∀ i, Nonempty (b.obj (N i) ≅ N' i)

variable {A : Type u'} [Category.{v'} A] [Abelian A] [HasDerivedCategory.{w'} A]
  {B : Type u} [Category.{v} B] [Abelian B] [HasDerivedCategory.{w} B] {κ : Type} [Finite κ]

/-- The functor takes the sum of the `N i` shifted by `j i` to `T`. -/
private def SumsTo (R : DerivedCategory B ⥤ DerivedCategory A) (N : κ → B) (j : κ → ℤ)
    (T : DerivedCategory A) : Prop :=
  Nonempty (R.obj (⨁ fun i => ((singleFunctor B 0).obj (N i))⟦j i⟧) ≅ T)

variable {A' : Type u'} [Category.{v'} A'] [Abelian A'] [HasDerivedCategory.{w'} A']
  {B' : Type u} [Category.{v} B'] [Abelian B'] [HasDerivedCategory.{w} B']
  {F : A ⥤ B} {G : B ⥤ A} {F' : A' ⥤ B'} {G' : B' ⥤ A'} [F.Additive] [G.Additive]
  [F'.Additive] [G'.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [(Qh (C := B)).IsLeftAdjoint] [(Qh (C := B')).IsLeftAdjoint]
  (adj : F ⊣ G) (adj' : F' ⊣ G')
  {a : A ⥤ A'} [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : B ⥤ B'} [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ F' ⟶ F ⋙ b)

/-- The derived mate is invertible at the `N i` shifted by `j i`. -/
private def IsMateIso (N : κ → B) (j : κ → ℤ) : Prop :=
  ∀ i, IsIso ((derivedMate adj adj' θ).app (((singleFunctor B 0).obj (N i))⟦j i⟧))

variable {adj adj' θ} {N : κ → B} {j : κ → ℤ} {δ : ℤ} {T : DerivedCategory A}

/-- The cohomology of the image of the sum of the parts is the image of that of their sum. -/
private theorem nonempty_homology_of_sumsTo (hθ : IsMateIso adj adj' θ N j) {N' : κ → B'}
    (hb : TakesTo b N N') (h : SumsTo (kInjectiveDerived G) N j (T⟦-δ⟧)) {T' : DerivedCategory A'}
    (h' : SumsTo (kInjectiveDerived G') N' j (T'⟦-δ⟧)) (i : ℤ) :
    Nonempty ((homologyFunctor A' i).obj T' ≅ a.obj ((homologyFunctor A i).obj T)) := by
  have := Fintype.ofFinite κ
  obtain ⟨E⟩ := h
  obtain ⟨E'⟩ := h'
  exact ⟨(((homologyFunctor _ 0).shiftIso (-δ) (i + δ) i (by omega)).app _).symm ≪≫
    (homologyFunctor _ _).mapIso E'.symm ≪≫
    (homologyFunctor _ _).mapIso ((kInjectiveDerived G').mapIso (biproduct.mapIso fun r =>
      (shiftFunctor _ (j r)).mapIso ((singleFunctor _ 0).mapIso (hb r).some.symm))) ≪≫
    homologyMapDerivedPartsIso adj adj' θ N j hθ (i + δ) ≪≫
    a.mapIso ((homologyFunctor _ _).mapIso E ≪≫
      ((homologyFunctor _ 0).shiftIso (-δ) (i + δ) i (by omega)).app _)⟩

section Families

variable [HasExt.{e} B] [HasExt.{e} B']

/-- The class of degree `n` is fixed by the projection `π (δ + n)`. -/
private def HasCodimensions {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{e} C] {P K : C}
    (δ : ℕ) (π : ℤ → (K ⟶ K)) (x : ∀ n, Abelian.Ext P K n) : Prop :=
  ∀ n : ℕ, (x n).comp (Abelian.Ext.mk₀ (π (δ + n))) (add_zero n) = x n

/-- **The image of a universal family is universal** where the derived mate is invertible at the
shifted parts. -/
private theorem bijOn_gradedPre_gradedMap_of_sumsTo {K : B} {p : ∀ i, K ⟶ N i} {s : ∀ i, N i ⟶ K}
    (hK : IsPartSum K N p s) {δ : ℕ} {π : ℤ → (K ⟶ K)} (hπ : ∀ (n : ℕ) (t : Finset κ),
      (∀ i, i ∈ t ↔ j i = n) → π (δ + n) = ∑ i ∈ t, p i ≫ s i)
    (hθ : IsMateIso adj adj' θ N j) (hT : SumsTo (kInjectiveDerived G) N j (T⟦-(δ : ℤ)⟧))
    [T.IsGE (-(δ : ℤ))] {d : ℤ} [T.IsLE d] {V : A} {ψ : ∀ n, Abelian.Ext (F.obj V) K n}
    {S : ∀ W : A, AddSubgroup (∀ n, Abelian.Ext (F.obj W) K n)}
    (hS : ∀ W x, x ∈ S W ↔ HasCodimensions δ π x) (hψ : ψ ∈ S V)
    (huniv : ∀ W, Set.BijOn (fun h : W ⟶ V => gradedPre (F.map h) ψ) Set.univ (S W))
    {π' : ℤ → (b.obj K ⟶ b.obj K)} (hb : ∀ r, b.map (π r) = π' r) {W : A'}
    {S' : AddSubgroup (∀ n, Abelian.Ext (F'.obj W) (b.obj K) n)}
    (hS' : ∀ x, x ∈ S' ↔ HasCodimensions δ π' x) :
    Set.BijOn (fun h : W ⟶ a.obj V =>
      gradedPre (F'.map h) (gradedPre (θ.app V)
          (LanglandsSatake.gradedMap b ψ))) Set.univ (S' : Set _) := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨bK, ⟨hbK⟩, rfl, hp, hs⟩ := hK
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hs
  obtain ⟨E⟩ := hT
  have hbK' : (b.mapBicone bK).IsBilimit := isBilimitOfTotal _ <| by
    have h := congrArg b.map (IsBilimit.total hbK)
    rw [Functor.map_sum, CategoryTheory.Functor.map_id] at h
    exact (Finset.sum_congr rfl fun i _ => (b.map_comp _ _).symm).trans h
  have hge : ((kInjectiveDerived G).obj
      (⨁ fun i => ((singleFunctor B 0).obj (N i))⟦j i⟧)).IsGE 0 := by
    have := TStructure.t.isGE_shift T (-(δ : ℤ)) (-(δ : ℤ)) 0 (by omega)
    exact TStructure.t.isGE_of_iso E.symm _
  have hle : ((kInjectiveDerived G).obj
      (⨁ fun i => ((singleFunctor B 0).obj (N i))⟦j i⟧)).IsLE (d + δ) := by
    have := TStructure.t.isLE_shift T d (-(δ : ℤ)) (d + δ) (by omega)
    exact TStructure.t.isLE_of_iso E.symm _
  have hmem : ∀ W x, x ∈ S W ↔ x ∈ partsClasses bK j (F.obj W) := fun W x =>
    (hS W x).trans ((mem_partsClasses_iff_sum hbK j).trans (forall_congr' fun n => by
      rw [hπ n (Finset.univ.filter fun i => j i = n) fun i => by simp])).symm
  have hmem' : ∀ x, x ∈ S' ↔ x ∈ partsClasses (b.mapBicone bK) j (F'.obj W) := fun x =>
    (hS' x).trans ((mem_partsClasses_iff_sum hbK' j).trans (forall_congr' fun n => by
      rw [← hb, hπ n (Finset.univ.filter fun i => j i = n) fun i => by simp, b.map_sum]
      exact Iff.of_eq (congrArg (fun f => (x n).comp (Abelian.Ext.mk₀ f) (add_zero n) = x n)
        (Finset.sum_congr rfl fun i _ => b.map_comp _ _).symm))).symm
  have : ((kInjectiveDerived G').obj
      (⨁ fun i => ((singleFunctor B' 0).obj ((b.obj ∘ N) i))⟦j i⟧)).IsGE 0 :=
    isGE_kInjectiveDerived_parts adj adj' θ N j hθ 0
  have : ((kInjectiveDerived G').obj
      (⨁ fun i => ((singleFunctor B' 0).obj ((b.obj ∘ N) i))⟦j i⟧)).IsLE (d + δ) :=
    isLE_kInjectiveDerived_parts adj adj' θ N j hθ (d + δ)
  have hz := (hmem V ψ).1 hψ
  have hB := bijOn_gradedPre_partsClasses F' adj'.mapDerivedCategory hbK' j
    (gradedPre (θ.app V) (LanglandsSatake.gradedMap b ψ)) (gradedPre_gradedMap_mem_partsClasses b j
        (θ.app V) hz)
    (b := d + δ) (isIso_homology_homEquiv_productFamily adj adj' θ j ψ hθ
      (isIso_homology_of_bijOn F adj.mapDerivedCategory j hbK (b := d + δ) ψ hz fun W =>
        ⟨fun h hh => (hmem W _).1 ((huniv W).mapsTo hh), (huniv W).injOn,
          fun x hx => (huniv W).surjOn ((hmem W x).2 hx)⟩)) W
  exact ⟨fun h hh => (hmem' _).2 (hB.mapsTo hh), hB.injOn, fun x hx => hB.surjOn ((hmem' x).1 hx)⟩

end Families

end Image

/-- A functor carries a retract to the retract cut by the image of its projection. -/
private theorem nonempty_iso_of_retract {C : Type*} [Category C] {D : Type*} [Category D]
    (b : C ⥤ D) {K N : C} {N' : D} (σ : N ⟶ K) (v : K ⟶ N) (hs : σ ≫ v = 𝟙 N)
    (σ' : N' ⟶ b.obj K) (v' : b.obj K ⟶ N') (hs' : σ' ≫ v' = 𝟙 N')
    (h : b.map (v ≫ σ) = v' ≫ σ') : Nonempty (b.obj N ≅ N') :=
  ⟨{ hom := b.map σ ≫ v'
     inv := σ' ≫ b.map v
     hom_inv_id := by
      rw [Category.assoc, ← Category.assoc v', ← h, ← b.map_comp, ← b.map_comp, Category.assoc,
        hs, Category.comp_id, hs, b.map_id]
     inv_hom_id := by
      rw [Category.assoc, ← Category.assoc (b.map v), ← b.map_comp, h, Category.assoc, hs',
        Category.comp_id, hs'] }⟩

section Parts

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {V : ℤ → TopologicalSpace.Opens T} (hV : ∀ r, IsClosed (V r : Set T)) (K : SheafOfModules.{u} R)

/-- The projection onto a part of a cover is the sum of those onto the parts with its index. -/
private theorem clopenProjection_eq_sum {δ n : ℕ} (t : Finset {r // V r ≠ ⊥})
    (ht : ∀ i, i ∈ t ↔ i.1 - (δ : ℤ) = n) :
    (clopenProjection R (hV (δ + n))).app K =
      ∑ i ∈ t, (extendFromOpenUnit (V i.1) R).app K ≫ extendFromClopenSection R (hV i.1) K := by
  by_cases h : V (δ + n) = ⊥
  · rw [Finset.sum_eq_zero fun i hi => (i.2 (.trans (congrArg V (by
      have := (ht i).1 hi
      omega)) h)).elim, clopenProjection_congr h _ (by
        rw [TopologicalSpace.Opens.coe_bot]; exact isClosed_empty), clopenProjection_bot]
    rfl
  · rw [Finset.sum_eq_single (⟨_, h⟩ : {r // V r ≠ ⊥})]
    · rfl
    · exact fun i hi hne => (hne (Subtype.ext (by
        have := (ht i).1 hi
        change i.1 = (δ : ℤ) + n
        omega))).elim
    · exact fun hn => (hn ((ht _).2 (add_sub_cancel_left (δ : ℤ) n))).elim

variable {K} {S : TopCat.{u}} {R' : Sheaf (Opens.grothendieckTopology S) RingCat.{u}}
  {V' : ℤ → TopologicalSpace.Opens S} {hV' : ∀ r, IsClosed (V' r : Set S)}
  {b : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R'} {hV}

/-- A functor that carries the projections onto parts to such carries the extensions from them to
such. -/
private theorem takesTo_parts {κ : Type} (e : κ → ℤ)
    (hb : ∀ r, b.map ((clopenProjection R (hV r)).app K) =
      (clopenProjection R' (hV' r)).app (b.obj K)) :
    TakesTo b (fun i => (extendFromOpen (V (e i)) R).obj K)
      (fun i => (extendFromOpen (V' (e i)) R').obj (b.obj K)) := fun i =>
  nonempty_iso_of_retract b (extendFromClopenSection R (hV (e i)) K)
    ((extendFromOpenUnit (V (e i)) R).app K) (extendFromClopenSection_unit R (hV (e i)) K)
    (extendFromClopenSection R' (hV' (e i)) (b.obj K))
    ((extendFromOpenUnit (V' (e i)) R').app (b.obj K))
    (extendFromClopenSection_unit R' (hV' (e i)) (b.obj K)) (hb (e i))

/-- The families fixed by the projections onto the parts of index at least `δ`. -/
private theorem forall_comp_clopenProjection_iff [HasExt.{e} (SheafOfModules.{u} R)] {δ : ℕ}
    {W : ℕ → TopologicalSpace.Opens T} {hW : ∀ n, IsClosed (W n : Set T)}
    (h : ∀ n : ℕ, W n = V (δ + n)) {P : SheafOfModules.{u} R} {x : ∀ n, Abelian.Ext P K n} :
    (∀ n, (x n).comp (Abelian.Ext.mk₀ ((clopenProjection R (hW n)).app K)) (add_zero n) = x n) ↔
      HasCodimensions δ (fun r => (clopenProjection R (hV r)).app K) x :=
  forall_congr' fun n => by rw [clopenProjection_congr (h n) _ (hV _)]

/-- The parts that occur cover the space when all do. -/
private theorem iSup_parts {p : ℤ → Prop} (h : ⨆ r, V r = ⊤) (hp : ∀ r, V r ≠ ⊥ → p r) :
    ⨆ r : {r // p r}, V r.1 = ⊤ := eq_top_iff.2 fun x hx => by
  obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.1 (h.ge hx)
  exact TopologicalSpace.Opens.mem_iSup.2
    ⟨⟨r, hp r ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).2 ⟨x, hr⟩)⟩, hr⟩

end Parts

section Mate

variable {A : Type u'} [Category.{v'} A] [Abelian A] [HasDerivedCategory.{w'} A]
  {A' : Type u'} [Category.{v'} A'] [Abelian A'] [HasDerivedCategory.{w'} A']
  {Z W : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  {P : Sheaf (Opens.grothendieckTopology W) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} O)] [HasDerivedCategory.{w} (SheafOfModules.{u} P)]
  {F : A ⥤ SheafOfModules.{u} O} {G : SheafOfModules.{u} O ⥤ A} {F' : A' ⥤ SheafOfModules.{u} P}
  {G' : SheafOfModules.{u} P ⥤ A'} [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [(Qh (C := SheafOfModules.{u} O)).IsLeftAdjoint] [(Qh (C := SheafOfModules.{u} P)).IsLeftAdjoint]
  {adj : F ⊣ G} {adj' : F' ⊣ G'}
  {a : A ⥤ A'} [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : SheafOfModules.{u} O ⥤ SheafOfModules.{u} P} [b.Additive] [PreservesFiniteLimits b]
  [PreservesFiniteColimits b] {θ : a ⋙ F' ⟶ F ⋙ b}

/-- The derived mate is invertible at the shifted extensions from the parts. -/
private theorem isMateIso_parts {κ : Type} [Finite κ] {V : ℤ → TopologicalSpace.Opens Z}
    {e : κ → ℤ} {δ : ℤ} {K : SheafOfModules.{u} O} (h : ∀ i, IsIso ((derivedMate adj adj' θ).app
      (((singleFunctor _ 0).obj ((extendFromOpen (V (e i)) O).obj K))⟦e i - δ⟧))) :
    IsMateIso adj adj' θ (fun i => (extendFromOpen (V (e i)) O).obj K) (fun i => e i - δ) :=
  h

end Mate

section Schemes

variable {Z W : Scheme.{u}} {O : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  {P : Sheaf (Opens.grothendieckTopology W) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} O)] [HasDerivedCategory.{w'} (SheafOfModules.{u} P)]
  (R : DerivedCategory (SheafOfModules.{u}
      (J := @Opens.grothendieckTopology _ (TopCat.str _)) O) ⥤
    DerivedCategory (SheafOfModules.{u}
      (J := @Opens.grothendieckTopology _ (TopCat.str _)) P))
  (F : DerivedCategory (SheafOfModules.{u} O) ⥤ DerivedCategory (SheafOfModules.{u} P))
  [R.Additive] [R.CommShift ℤ] [F.Additive] {κ : Type} [Finite κ] (δ : ℤ)
  (N : SheafOfModules.{u} O) {V : ℤ → Z.Opens} {e : κ → ℤ}

/-- A functor that agrees with the shift of another one by `-r` on the extensions from the part of
index `r` takes their sum to a shift of the value of the other functor. -/
private theorem sumsTo_parts (hV : ∀ i, IsClosed (V (e i) : Set Z))
    (hd : Pairwise fun i j => V (e i) ⊓ V (e j) = ⊥) (hc : ⨆ i, V (e i) = ⊤)
    (E : ∀ i, Nonempty (R.obj ((singleFunctor _ 0).obj ((extendFromOpen (V (e i)) O).obj N)) ≅
      (F.obj ((singleFunctor _ 0).obj ((extendFromOpen (V (e i)) O).obj N)))⟦-e i⟧)) :
    SumsTo R (fun i => (extendFromOpen (V (e i)) O).obj N) (fun i => e i - δ)
      ((F.obj ((singleFunctor _ 0).obj N))⟦-δ⟧) :=
  nonempty_obj_subparts_iso R F δ N hV hd hc E

end Schemes

attribute [local instance 10000] RelativeBimodule.instAdditiveSheafOfModulesOpensCarrierSheafHom

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k]

section DirectImage

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The families graded by codimension are those fixed by the projections onto the parts. -/
private theorem mem_codimensionClasses_iff_hasCodimensions {δ : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {x : ∀ n, Abelian.Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) N n} :
    x ∈ codimensionClasses f δ M N ↔ HasCodimensions δ (fun r => (clopenProjection
      (differentialOperatorSheaf X) (isClosed_relativeDimensionPart f r)).app N) x :=
  (mem_codimensionClasses_iff_post (f := f) (δ := δ) (M := M) (N := N) (x := x)).trans
    (forall_comp_clopenProjection_iff (K := N) (x := x) (hV := isClosed_relativeDimensionPart f)
      (hW := isClosed_codimensionLocus f δ) (codimensionLocus_eq_relativeDimensionPart f δ))

variable [CharZero k] [IsAlgClosed k] [Smooth f.left]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The right adjoint of the inverse image takes the sum of the shifted parts of a module to the
shift of its direct image. -/
private theorem sumsTo_directImage (δ : ℤ) {p : ℤ → Prop} [Finite {r // p r}]
    (hp : ∀ r, relativeDimensionPart f r ≠ ⊥ → p r) :
    SumsTo (kInjectiveDerived (transferBimodule f).sheafHom) (fun r : {r // p r} =>
      (extendFromOpen (relativeDimensionPart f r.1) (differentialOperatorSheaf X)).obj N)
      (fun r => r.1 - δ) (((directImage f).obj ((singleFunctor _ 0).obj N))⟦-δ⟧) :=
  sumsTo_parts (kInjectiveDerived (transferBimodule f).sheafHom) (directImage f) δ N
    (fun r => isClosed_relativeDimensionPart f r.1)
    (fun _ _ h => pairwise_disjoint_relativeDimensionPart f fun e => h (Subtype.ext e))
    (iSup_parts (iSup_relativeDimensionPart f) hp) fun r =>
      nonempty_kInjectiveDerived_subpart_iso f (isClosed_relativeDimensionPart f r.1) le_rfl N

end DirectImage

section Square

variable [CharZero k] [IsAlgClosed k]
  {P U P' U' : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth U.hom] [Smooth P'.hom] [Smooth U'.hom] [CompactSpace P.left]
  {μ : P ⟶ U} [Smooth μ.left] {g : P' ⟶ U'} [Smooth g.left]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf P))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf U))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf P'))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf U'))]
  {a : SheafOfModules.{u} (differentialOperatorSheaf U) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf U')}
  [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : SheafOfModules.{u} (differentialOperatorSheaf P) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf P')}
  [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ (transferBimodule g).sheafTensorOnSheaves ⟶
    (transferBimodule μ).sheafTensorOnSheaves ⋙ b)
  (δ : ℕ) {K : SheafOfModules.{u} (differentialOperatorSheaf P)}
  (hp : ∀ r : ℤ, b.map ((clopenProjection (differentialOperatorSheaf P)
      (isClosed_relativeDimensionPart μ r)).app K) =
    (clopenProjection (differentialOperatorSheaf P')
      (isClosed_relativeDimensionPart g r)).app (b.obj K))
  (hθ : ∀ r : PartIndex μ, IsIso ((derivedMate (transferBimodule μ).sheafTensorHomAdjunction
    (transferBimodule g).sheafTensorHomAdjunction θ).app (((singleFunctor _ 0).obj ((extendFromOpen
      (relativeDimensionPart μ r.1) (differentialOperatorSheaf P)).obj K))⟦r.1 - (δ : ℤ)⟧)))

include hθ hp in
/-- **The cohomology of the direct image along the second map is the image of that along the
first.** -/
theorem nonempty_homology_directImage_of_square
    (hne : ∀ r, relativeDimensionPart g r ≠ ⊥ → relativeDimensionPart μ r ≠ ⊥) (i : ℤ) :
    Nonempty ((homologyFunctor _ i).obj ((directImage g).obj
        ((singleFunctor _ 0).obj (b.obj K))) ≅
      a.obj ((homologyFunctor _ i).obj ((directImage μ).obj ((singleFunctor _ 0).obj K)))) := by
  have := finite_partIndex μ
  exact nonempty_homology_of_sumsTo (adj := (transferBimodule μ).sheafTensorHomAdjunction)
    (adj' := (transferBimodule g).sheafTensorHomAdjunction) (θ := θ) (δ := δ)
    (isMateIso_parts hθ) (takesTo_parts (fun r : PartIndex μ => r.1) hp)
    (sumsTo_directImage μ δ fun _ h => h) (sumsTo_directImage g δ hne) i

include hθ hp in
/-- The bound below of the direct image passes along the square. -/
theorem isGE_directImage_of_square
    (hne : ∀ r, relativeDimensionPart g r ≠ ⊥ → relativeDimensionPart μ r ≠ ⊥) (m : ℤ)
    [((directImage μ).obj ((singleFunctor _ 0).obj K)).IsGE m] :
    ((directImage g).obj ((singleFunctor _ 0).obj (b.obj K))).IsGE m :=
  (isGE_iff _ m).2 fun i hi =>
    (a.map_isZero (isZero_of_isGE _ m i hi)).of_iso
      (nonempty_homology_directImage_of_square θ δ hp hθ hne i).some

include hθ hp in
/-- The bound above of the direct image passes along the square. -/
theorem isLE_directImage_of_square
    (hne : ∀ r, relativeDimensionPart g r ≠ ⊥ → relativeDimensionPart μ r ≠ ⊥) (m : ℤ)
    [((directImage μ).obj ((singleFunctor _ 0).obj K)).IsLE m] :
    ((directImage g).obj ((singleFunctor _ 0).obj (b.obj K))).IsLE m :=
  (isLE_iff _ m).2 fun i hi =>
    (a.map_isZero (isZero_of_isLE _ m i hi)).of_iso
      (nonempty_homology_directImage_of_square θ δ hp hθ hne i).some

include hθ hp in
/-- **Images of universal families graded by codimension are universal**: if `h ↦ μ^* h · ψ` is a
bijection onto the families graded by codimension along `μ`, so is `h ↦ g^* h · (θ · b ψ)` along
`g`. -/
theorem bijOn_gradedPre_codimensionClasses_of_square
    [((directImage μ).obj ((singleFunctor _ 0).obj K)).IsGE (-(δ : ℤ))] {bd : ℤ}
    [((directImage μ).obj ((singleFunctor _ 0).obj K)).IsLE bd]
    {V : SheafOfModules.{u} (differentialOperatorSheaf U)}
    {ψ : ∀ n, Abelian.Ext ((transferBimodule μ).sheafTensorOnSheaves.obj V) K n}
    (hψ : ψ ∈ codimensionClasses μ δ V K)
    (huniv : ∀ W, Set.BijOn (fun h : W ⟶ V =>
      gradedPre ((transferBimodule μ).sheafTensorOnSheaves.map h) ψ) Set.univ
        (codimensionClasses μ δ W K : Set _))
    (W : SheafOfModules.{u} (differentialOperatorSheaf U')) :
    Set.BijOn (fun h : W ⟶ a.obj V =>
      gradedPre ((transferBimodule g).sheafTensorOnSheaves.map h)
        (gradedPre (θ.app V) (LanglandsSatake.gradedMap b ψ))) Set.univ
      (codimensionClasses g δ W (b.obj K) : Set _) := by
  classical
  have := finite_partIndex μ
  let := Fintype.ofFinite (PartIndex μ)
  exact bijOn_gradedPre_gradedMap_of_sumsTo
    (adj := (transferBimodule μ).sheafTensorHomAdjunction)
    (adj' := (transferBimodule g).sheafTensorHomAdjunction) (θ := θ) (d := bd)
    (isPartSum_extendFromOpen (isClosed_relativeDimensionIndex μ)
      (pairwise_disjoint_relativeDimensionIndex μ)
      (iSup_parts (iSup_relativeDimensionPart μ) fun _ h => h) K)
    (fun n t ht => clopenProjection_eq_sum (isClosed_relativeDimensionPart μ) K t ht)
    (isMateIso_parts hθ) (sumsTo_directImage μ δ fun _ h => h)
    (fun W x => mem_codimensionClasses_iff_hasCodimensions μ) hψ huniv hp
    fun x => mem_codimensionClasses_iff_hasCodimensions g

end Square

end SatakePackage.LanglandsSatake

end
