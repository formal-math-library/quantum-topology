import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.KFlatTupleLocalization
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.TuplePowers

/-!
# Families localise tuples of complexes of D-modules if they localise single complexes

On smooth schemes over a field of characteristic zero the tuples of complexes of D-modules on a
scheme over `{*, 1, …, n}` are the `n`-th power of the complexes of D-modules, compatibly with
quasi-isomorphisms.  So the functor of a family on the tuples on a scheme is a localisation at
the quasi-isomorphisms as soon as it is one on tuples of length one.

## Main definitions and results

* `DerivedGeometry.DModuleTuple.isStableVertical_verticalPart`;
* `DerivedGeometry.isLocalization_of_isFamilyOver_dModuleTuple`: the criterion.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry InfinityCat.RelativeLocalization
open AlgebraicGeometry.Scheme (ComplexMultilinearMap KFlatTuple)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u}

namespace DModuleTuple

open _root_.DerivedGeometry.DModuleTuple

variable [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

instance : (quasiIso P).RespectsIso := by
  unfold quasiIso
  infer_instance

omit [CharZero k] in
/-- A lift of an identity underlies a lift of an identity. -/
theorem isHomLift_forget {A B : DModuleTuple P} (f : A ⟶ B)
    [(proj.{u} (P := P)).IsHomLift (𝟙 ((proj.{u} (P := P)).obj A)) f] :
    (KFlatTuple.proj.{u} (P := P)).IsHomLift
      (𝟙 ((KFlatTuple.proj.{u} (P := P)).obj A.toKFlatTuple)) f.1 :=
  IsHomLift.of_fac' _ _ _ rfl
    (IsHomLift.codomain_eq (proj.{u} (P := P)) (𝟙 ((proj.{u} (P := P)).obj A)) f :)
    (IsHomLift.fac' (proj.{u} (P := P)) (𝟙 ((proj.{u} (P := P)).obj A)) f :)

/-- The quasi-isomorphisms over identities are stable. -/
theorem isStableVertical_verticalPart (hP : ∀ X, P X → Smooth X.hom) :
    IsStableVertical (proj.{u} (P := P))
      (verticalPart (proj.{u} (P := P)) (quasiIso P)) where
  vertical _ _ _ hf := hf.1
  iso a b f _ hf := by
    have : IsIso f.1 := DModuleTuple.forget.map_isIso f
    have hK : IsStableVertical (KFlatTuple.proj.{u} (P := P))
        (verticalPart (KFlatTuple.proj.{u} (P := P)) (KFlatTuple.quasiIso P)) := by
      rw [Scheme.KFlatTuple.verticalPart_quasiIso]
      exact Scheme.KFlatTuple.isStableVertical_verticalQuasiIso
    exact ⟨hf, (hK.iso f.1 (isHomLift_forget f)).2⟩
  comp a b d f g hf hg := by
    have := hf.1
    have := hg.1
    have hK : IsStableVertical (KFlatTuple.proj.{u} (P := P))
        (verticalPart (KFlatTuple.proj.{u} (P := P)) (KFlatTuple.quasiIso P)) := by
      rw [Scheme.KFlatTuple.verticalPart_quasiIso]
      exact Scheme.KFlatTuple.isStableVertical_verticalQuasiIso
    refine ⟨?_, (hK.comp f.1 g.1 ⟨isHomLift_forget f, hf.2⟩ ⟨isHomLift_forget g, hg.2⟩).2⟩
    have hb : (proj.{u} (P := P)).obj b = (proj.{u} (P := P)).obj a :=
      IsHomLift.codomain_eq _ (𝟙 ((proj.{u} (P := P)).obj a)) f
    refine IsHomLift.of_fac' _ _ _ rfl ((IsHomLift.codomain_eq (proj.{u} (P := P))
      (𝟙 ((proj.{u} (P := P)).obj b)) g).trans hb) ?_
    rw [Functor.map_comp,
      IsHomLift.fac' (proj.{u} (P := P)) (𝟙 ((proj.{u} (P := P)).obj a)) f,
      IsHomLift.fac' (proj.{u} (P := P)) (𝟙 ((proj.{u} (P := P)).obj b)) g]
    simp
  transport a a' b b' i j g φ φ' w w' hφ hφ' hw' hsq hw := by
    have := hw.1
    have h₁ := RelativeLocalization.isStronglyCocartesian_map_self hφ
    have h₂ := RelativeLocalization.isStronglyCocartesian_map_self hφ'
    have k₁ := isStronglyCocartesian_forget hP φ
    have k₂ := isStronglyCocartesian_forget hP φ'
    have := hφ.toIsHomLift
    have := hφ'.toIsHomLift
    obtain rfl := IsHomLift.domain_eq (proj.{u} (P := P)) g φ
    obtain rfl := IsHomLift.codomain_eq (proj.{u} (P := P)) g φ
    have hg : (proj.{u} (P := P)).map φ = g := (IsHomLift.eq_of_isHomLift _ g φ).symm
    subst hg
    have hK : IsStableVertical (KFlatTuple.proj.{u} (P := P))
        (verticalPart (KFlatTuple.proj.{u} (P := P)) (KFlatTuple.quasiIso P)) := by
      rw [Scheme.KFlatTuple.verticalPart_quasiIso]
      exact Scheme.KFlatTuple.isStableVertical_verticalQuasiIso
    refine ⟨hw', (hK.transport _ φ.1 φ'.1 w.1 w'.1 k₁ ?_ (isHomLift_forget w')
      (congrArg Subtype.val hsq) ⟨isHomLift_forget w, hw.2⟩).2⟩
    exact isStronglyCocartesian_of_isHomLift_of_self k₂ (IsHomLift.of_fac' _ _ _
      (IsHomLift.domain_eq (proj.{u} (P := P)) ((proj.{u} (P := P)).map φ) φ' :)
      (IsHomLift.codomain_eq (proj.{u} (P := P)) ((proj.{u} (P := P)).map φ) φ' :)
      (IsHomLift.fac' (proj.{u} (P := P)) ((proj.{u} (P := P)).map φ) φ' :))

omit [CharZero k] in
/-- Quasi-isomorphisms of complexes of D-modules are detected on the underlying complexes. -/
theorem quasiIso_underlyingKFlat_map_iff {X : P.FullSubcategory}
    {K L : (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ L) :
    QuasiIso ((underlyingKFlat X.obj).map φ).hom ↔
      HomologicalComplex.quasiIso X.obj.left.Modules (ComplexShape.up ℤ)
        ((forgetActionComplex X.obj).map φ.hom) :=
  (HomologicalComplex.mem_quasiIso_iff _).symm

omit [CharZero k] in
/-- A map is a quasi-isomorphism over identities exactly when its underlying map is a vertical
quasi-isomorphism of tuples of K-flat complexes and it lies over identities. -/
theorem verticalPart_quasiIso_iff {A B : DModuleTuple P} (f : A ⟶ B) :
    verticalPart (proj.{u} (P := P)) (quasiIso P) f ↔
      (proj.{u} (P := P)).IsHomLift (𝟙 ((proj.{u} (P := P)).obj A)) f ∧
        KFlatTuple.verticalQuasiIso P f.1 := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, KFlatTuple.quasiIso_of_verticalQuasiIso h.2⟩⟩
  rw [← Scheme.KFlatTuple.verticalPart_quasiIso]
  have := h.1
  exact ⟨isHomLift_forget f, h.2⟩

omit [CharZero k] in
/-- A tuple of maps is a quasi-isomorphism over identities exactly when its entries are. -/
theorem verticalPart_quasiIso_tupleMap_iff {X : P.FullSubcategory} {n : ℕ}
    {K L : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : ∀ i, K i ⟶ L i) :
    verticalPart (proj.{u} (P := P)) (quasiIso P) (tupleMap φ) ↔
      ∀ i, HomologicalComplex.quasiIso X.obj.left.Modules (ComplexShape.up ℤ)
        ((forgetActionComplex X.obj).map (φ i).hom) :=
  (verticalPart_quasiIso_iff _).trans <|
    (and_iff_right
      ((Functor.Fiber.inducedFunctor (powers_comp_proj (X := X) (n := n))).map φ).2).trans <|
      (verticalQuasiIso_tupleHom_iff (P := P) (fun Y => (underlyingKFlat Y).obj)
        (fun i => (underlyingKFlat X.obj).map (φ i))).trans <|
        forall_congr' fun i => quasiIso_underlyingKFlat_map_iff (φ i)

omit [CharZero k] in
/-- A tuple of one map, read on the scheme of the tuple.  Keeping `U` general makes the
identification of `X` with this scheme immediate. -/
theorem ofHoms_eq_tupleHom {X : P.FullSubcategory}
    (U : ∀ Y : Over (Spec (CommRingCat.of k)), (isKFlatDModuleComplex Y).FullSubcategory →
      (Scheme.isKFlatQuasicoherent Y.left).FullSubcategory)
    {K L : (isKFlatDModuleComplex X.obj).FullSubcategory} (f : U X.obj K ⟶ U X.obj L) :
    (KFlatTuple.ofHoms (P := P) (X := (singleObj X K).base) (n := (singleObj X K).arity)
      (K := fun i => U (singleObj X K).base.obj ((singleObj X K).complex i))
      (L := fun i => U (singleObj X L).base.obj ((singleObj X L).complex i)) fun _ => f) =
      tupleHom (P := P) (K := fun _ : Fin 1 => K) (L := fun _ => L) U fun _ => f :=
  rfl

omit [CharZero k] in
/-- A map of complexes of D-modules as a tuple of one map. -/
theorem singleMap_eq_tupleMap (X : P.FullSubcategory)
    {K L : (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ L) :
    singleMap X φ =
      tupleMap (P := P) (K := fun _ : Fin 1 => K) (L := fun _ : Fin 1 => L) fun _ => φ :=
  Subtype.ext (ofHoms_eq_tupleHom (fun Y => (underlyingKFlat Y).obj)
    ((underlyingKFlat X.obj).map φ))

end DModuleTuple

open Prestack

/-- The inverse image of a class of morphisms in a full subcategory. -/
theorem inverseImage_ι_comp_iff {C D : Type*} [Category C] [Category D] (Q : ObjectProperty C)
    (F : C ⥤ D) (W : MorphismProperty D) {K L : Q.FullSubcategory} (f : K ⟶ L) :
    W (F.map f.hom) ↔ W.inverseImage (Q.ι ⋙ F) f :=
  Iff.rfl

variable [Field k] [CharZero k] [Algebra ℚ k]
  {P : ObjectProperty (Over (AlgebraicGeometry.Spec (CommRingCat.of k)))}

omit [CharZero k] in
/-- The criterion for powers given by their objects and maps as tuples over `n` points. -/
theorem IsFamilyOver.isLocalization_of_tuple_powers {C T : Type (u + 1)} [Category.{u} C]
    [Category.{u} T] {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {c : C} {G : C ⥤ Prestack k}
    {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}
    (hp : ∀ (a : T) {i : Cᵒᵖ × FinPtd.{u + 1}} (g : pr.obj a ⟶ i),
      ∃ (b : T) (ψ : a ⟶ b), pr.IsStronglyCocartesian g ψ)
    (h : IsFamilyOver pr G Φ Λ) (W : MorphismProperty T) [W.RespectsIso]
    (hWiso : ∀ ⦃a b : T⦄ (f : a ⟶ b), W f → IsIso (pr.map f))
    (hW : IsStableVertical pr (verticalPart pr W))
    {A : Type (u + 1)} [Category.{u} A] {W₀ : MorphismProperty A}
    (o : ∀ n : ℕ, (Fin n → A) → T)
    (m : ∀ {n : ℕ} {K L : Fin n → A}, (∀ i, K i ⟶ L i) → (o n K ⟶ o n L))
    (hid : ∀ n (K : Fin n → A), m (fun i => 𝟙 (K i)) = 𝟙 (o n K))
    (hcomp : ∀ n {K L M : Fin n → A} (f : ∀ i, K i ⟶ L i) (g : ∀ i, L i ⟶ M i),
      m (fun i => f i ≫ g i) = m f ≫ m g)
    (hF : ∀ n, ({ obj := o n, map := m, map_id := hid n, map_comp := hcomp n } :
        (Fin n → A) ⥤ T) ⋙ pr =
      (Functor.const _).obj ((op c, FinPtd.of n) : Cᵒᵖ × FinPtd.{u + 1}))
    (hFeq : ∀ n, (Functor.Fiber.inducedFunctor (hF n)).IsEquivalence)
    (σ : ∀ {n} (K : Fin n → A) (a : Fin n), o n K ⟶ o 1 fun _ => K a)
    (hσn : ∀ n ⦃K L : Fin n → A⦄ (f : K ⟶ L) (a : Fin n),
      m (fun i => f i) ≫ σ L a = σ K a ≫ m fun _ : Fin 1 => f a)
    (hσ : ∀ n (K : Fin n → A) a, pr.IsStronglyCocartesian
      (Prod.mkHom (𝟙 (op c)) (FinPtd.rho.{u + 1} n a)) (σ K a))
    (hWF : ∀ n ⦃K L : Fin n → A⦄ (f : ∀ i, K i ⟶ L i),
      verticalPart pr W (m f) ↔ ∀ a, W₀ (f a))
    {S : A ⥤ T} (hSobj : ∀ K, S.obj K = o 1 fun _ => K)
    (hSmap : ∀ ⦃K L : A⦄ (f : K ⟶ L),
      HEq (S.map f) (m (K := fun _ : Fin 1 => K) (L := fun _ => L) fun _ => f))
    {s : nerve A ⟶ (operatorFibre pr c : SSet.{u + 1})}
    (hs : s ≫ (operatorFibre pr c).ι = nerveMap S)
    {l : nerve A ⟶ (fibre (qcohProj (G.obj c)) (NFin.pt 1) : SSet.{u + 1})}
    (hlι : l ≫ (fibre (qcohProj (G.obj c)) (NFin.pt 1)).ι = s ≫ Λ c)
    (hl : IsLocalizationAt (nerveEdges W₀) l) :
    InfinityCat.IsLocalization (Λ c) {e | W (show ComposableArrows T 1 from e.1).hom} :=
  h.isLocalization_of_fibre_powers hp W hWiso hW (fun n => Functor.Fiber.inducedFunctor (hF n))
    hFeq (fun n a => { app := fun K => σ K a, naturality := fun _ _ f => hσn n f a })
    (fun n a K => hσ n K a) hWF
    (CategoryTheory.Functor.hext hSobj fun _ _ f => hSmap f) hs hlι hl

/-- **A family localises tuples of complexes of D-modules if it localises single complexes.** -/
theorem isLocalization_of_isFamilyOver_dModuleTuple (hP : ∀ X, P X → Smooth X.hom)
    {G : P.FullSubcategory ⥤ Prestack k}
    {Φ : (familyPairs DModuleTuple.proj G : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ X : P.FullSubcategory, (dModuleOver X).toSSet ⟶ QCohTensor (G.obj X)}
    (h : IsFamilyOver DModuleTuple.proj G Φ Λ) (X : P.FullSubcategory)
    {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    (hs : s ≫ (operatorFibre (DModuleTuple.proj (P := P)) X).ι =
      nerveMap (DModuleTuple.single X))
    {l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
      (fibre (qcohProj (G.obj X)) (NFin.pt 1) : SSet.{u + 1})}
    (hlι : l ≫ (fibre (qcohProj (G.obj X)) (NFin.pt 1)).ι = s ≫ Λ X)
    (hl : IsLocalizationAt (nerveEdges ((HomologicalComplex.quasiIso X.obj.left.Modules
      (ComplexShape.up ℤ)).inverseImage
        ((isKFlatDModuleComplex X.obj).ι ⋙ forgetActionComplex X.obj))) l) :
    InfinityCat.IsLocalization (Λ X)
      {e | DModuleTuple.quasiIso P (show ComposableArrows _ 1 from e.1).hom} := by
  refine IsFamilyOver.isLocalization_of_tuple_powers (fun A i g => ?_) h (DModuleTuple.quasiIso P)
    (fun A B f hf => Scheme.KFlatTuple.isIso_map_proj_of_quasiIso (f := f.1) hf)
    (DModuleTuple.isStableVertical_verticalPart hP) (DModuleTuple.mk X)
    (@DModuleTuple.tupleMap k _ P X)
    (fun n K => DModuleTuple.tupleMap_id K) (fun n {K L M} f g => DModuleTuple.tupleMap_comp f g)
    (fun n => DModuleTuple.powers_comp_proj)
    (fun n => DModuleTuple.isEquivalence_tupleFunctor (X := X) (n := n) hP)
    (@DModuleTuple.slot k _ P X) (fun n _ _ f a => DModuleTuple.tupleMap_slot f a)
    (fun n K a => DModuleTuple.isStronglyCocartesian_slot hP K a)
    (fun n _ _ f => (DModuleTuple.verticalPart_quasiIso_tupleMap_iff f).trans
      (forall_congr' fun a => inverseImage_ι_comp_iff _ _ _ (f a)))
    (fun K => rfl) (fun K L φ => heq_of_eq (DModuleTuple.singleMap_eq_tupleMap X φ)) hs hlι hl
  obtain ⟨L, φ, rfl, hu⟩ := DModuleTuple.exists_lift_isUniversal hP A g
  exact ⟨_, φ, DModuleTuple.isStronglyCocartesian_of_isUniversal hP φ hu⟩

end SatakeTheory.RankOne.DerivedGeometry
