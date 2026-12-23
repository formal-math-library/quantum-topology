/-
Finite semisimplicity along equivalences of linear 2-categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.RetractAdjoint
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SubcategorySemisimple
import Canon.Lemmas.HigherFusion.Suspension.CompletionEssSurj

/-!
# Finite semisimplicity along equivalences

A linear pseudofunctor which is essentially surjective on objects and an equivalence on each
category of 1-morphisms reflects finite semisimplicity of 2-categories.

## Main results

* `ShortProofs.HigherFusion.isFiniteSemisimpleTwoCategory_of_equivalence`: the transfer.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits HigherFusion
open scoped Pseudofunctor.StrongTrans

namespace ShortProofs.HigherFusion

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The composite of two equivalences in a bicategory. -/
theorem nonempty_equivalence_trans {a b c : C} (e : Bicategory.Equivalence a b)
    (e' : Bicategory.Equivalence b c) : Nonempty (Bicategory.Equivalence a c) :=
  ⟨.mkOfAdjointifyCounit
    (e.unit ≪≫ whiskerLeftIso e.hom ((λ_ e.inv).symm ≪≫ whiskerRightIso e'.unit e.inv ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm)
    (α_ _ _ _ ≪≫ whiskerLeftIso e'.inv ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit e'.hom
      ≪≫ λ_ e'.hom) ≪≫ e'.counit)⟩

/-- An equivalence has adjoints. -/
theorem hasAdjoints_of_isEquivalence {a b : B} {f : a ⟶ b} (h : Bicategory.IsEquivalence f) :
    HasAdjoints f := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  let e' := Bicategory.Equivalence.mkOfAdjointifyCounit ε.symm η.symm
  exact ⟨⟨g, ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩⟩,
    ⟨g, ⟨⟨e'.unit.hom, e'.counit.hom, e'.left_triangle_hom, e'.right_triangle_hom⟩⟩⟩⟩

variable (F : B ⥤ᵖ C) (he : ∀ a b, (F.mapFunctor a b).IsEquivalence)

include he in
/-- Isomorphisms of 1-morphisms lift along a local equivalence. -/
theorem nonempty_iso_of_map {a b : B} {f g : a ⟶ b} (i : F.map f ≅ F.map g) :
    Nonempty (f ≅ g) :=
  haveI := he a b
  ⟨(Functor.FullyFaithful.ofFullyFaithful (F.mapFunctor a b)).preimageIso i⟩

include he in
/-- Equivalences of objects lift along a local equivalence. -/
theorem nonempty_equivalence_of_map {a b : B}
    (e : Bicategory.Equivalence (F.obj a) (F.obj b)) :
    Nonempty (Bicategory.Equivalence a b) := by
  have := he a b
  have := he b a
  let u := (F.mapFunctor a b).objPreimage e.hom
  let v := (F.mapFunctor b a).objPreimage e.inv
  let hu : F.map u ≅ e.hom := (F.mapFunctor a b).objObjPreimageIso e.hom
  let hv : F.map v ≅ e.inv := (F.mapFunctor b a).objObjPreimageIso e.inv
  obtain ⟨η⟩ := nonempty_iso_of_map F he (f := 𝟙 a) (g := u ≫ v)
    (F.mapId a ≪≫ e.unit ≪≫ whiskerRightIso hu.symm _ ≪≫ whiskerLeftIso _ hv.symm ≪≫
      (F.mapComp u v).symm)
  obtain ⟨ε⟩ := nonempty_iso_of_map F he (f := v ≫ u) (g := 𝟙 b)
    (F.mapComp v u ≪≫ whiskerRightIso hv _ ≪≫ whiskerLeftIso _ hu ≪≫ e.counit ≪≫
      (F.mapId b).symm)
  exact ⟨.mkOfAdjointifyCounit η ε⟩

variable (hs : ∀ c : C, ∃ a : B, Nonempty (Bicategory.Equivalence (F.obj a) c))

include he hs in
/-- A pseudofunctor with these properties has a quasi-inverse. -/
theorem isEquivalence : F.IsEquivalence :=
  F.isEquivalence_of_essSurj_of_mapFunctor
    (fun c => let ⟨a, ⟨e⟩⟩ := hs c; ⟨a, e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩) he

include he hs in
/-- One-morphisms have adjoints when those of the target do. -/
theorem hasAdjoints_of_equivalence [∀ a b : B, IsIdempotentComplete (a ⟶ b)]
    (hC : ∀ {x y : C} (g : x ⟶ y), HasAdjoints g) {a b : B} (f : a ⟶ b) : HasAdjoints f := by
  have := he a b
  have := he b a
  obtain ⟨⟨r, ⟨α⟩⟩, l, ⟨β⟩⟩ := hC (F.map f)
  obtain ⟨G, -, θ, θ', ⟨u⟩, ⟨c⟩⟩ := isEquivalence F he hs
  obtain ⟨g₁, ⟨η₁⟩, ⟨ε₁⟩⟩ := (isEquivalence_app (.mkOfAdjointifyCounit u c) a).1
  obtain ⟨g₂, ⟨η₂⟩, ⟨ε₂⟩⟩ := (isEquivalence_app (.mkOfAdjointifyCounit u c) b).1
  have h₁ : HasAdjoints (θ.app a) := hasAdjoints_of_isEquivalence ⟨g₁, ⟨η₁⟩, ⟨ε₁⟩⟩
  have h₂ : HasAdjoints g₂ := hasAdjoints_of_isEquivalence ⟨θ.app b, ⟨ε₂.symm⟩, ⟨η₂.symm⟩⟩
  have h₃ : HasAdjoints ((F.comp G).map f) :=
    ⟨⟨_, ⟨HigherFusion.mapAdjunction G α⟩⟩, ⟨_, ⟨HigherFusion.mapAdjunction G β⟩⟩⟩
  let i : f ≅ (θ.app a ≫ (F.comp G).map f) ≫ g₂ :=
    (ρ_ f).symm ≪≫ whiskerLeftIso f η₂ ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (θ.naturality f) g₂
  exact ((h₁.comp h₃).comp h₂).of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩

include he hs in
/-- Separable monads split when those of the target do. -/
theorem separableMonadsSplit_of_equivalence (hC : SeparableMonadsSplit C) :
    SeparableMonadsSplit B := by
  rintro a p _ ⟨sec, hd, hc, hsec⟩
  let _ := mapMonad F p
  obtain ⟨Δ⟩ := mapSection F p ⟨sec, hsec, hd, hc⟩
  obtain ⟨x, l, r, S, hS⟩ := hC (F.obj a) (F.map p)
    ⟨Δ.sec, Δ.mul_sec_dom, Δ.mul_sec_cod, Δ.sec_mul⟩
  have h₀ : SplitsThrough (F.map p) (mapMul F (monadMul p)) x :=
    ⟨l, r, S.adj, ⟨section_ S.adj.counit, IsSplitEpi.id _⟩, S.ψ,
      by
        have h := S.mul_ψ
        change _ = _ ≫ _ ≫ mapMul F (monadMul p) at h
        simpa [adjunctionMul] using h⟩
  obtain ⟨G, -, θ, θ', ⟨u⟩, ⟨c⟩⟩ := isEquivalence F he hs
  have h₁ := h₀.map G
  rw [← mapMul_comp] at h₁
  have h₂ := SplitsThrough.of_trans (F := Pseudofunctor.id B) θ
    (isEquivalence_app (.mkOfAdjointifyCounit u c) a).1 h₁
  have h₃ : SplitsThrough p (monadMul p) (G.obj x) := by
    have : mapMul (Pseudofunctor.id B) (monadMul p) = monadMul p := Category.id_comp _
    rwa [this] at h₂
  exact ⟨_, exists_monadSplitting_of_splitsThrough p h₃⟩

variable {k : Type w} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]
  [∀ a b, (F.mapFunctor a b).Additive]

/-- A biproduct is carried back along a fully faithful additive functor. -/
theorem exists_bicone_of_map {M N : Type*} [Category M] [Category N] [Preadditive M]
    [Preadditive N] (P : M ⥤ N) [P.Full] [P.Faithful] [P.Additive] {x y z : M} {X Y : N}
    (b : BinaryBicone X Y) (hb : b.IsBilimit) (i : P.obj x ≅ X) (j : P.obj y ≅ Y)
    (l : P.obj z ≅ b.pt) :
    ∃ b' : BinaryBicone x y, Nonempty b'.IsBilimit ∧ b'.pt = z := by
  let b' : BinaryBicone x y :=
    { pt := z
      fst := P.preimage (l.hom ≫ b.fst ≫ i.inv)
      snd := P.preimage (l.hom ≫ b.snd ≫ j.inv)
      inl := P.preimage (i.hom ≫ b.inl ≫ l.inv)
      inr := P.preimage (j.hom ≫ b.inr ≫ l.inv)
      inl_fst := P.map_injective (by simp)
      inl_snd := P.map_injective (by simp)
      inr_fst := P.map_injective (by simp)
      inr_snd := P.map_injective (by simp) }
  refine ⟨b', ⟨isBinaryBilimitOfTotal b' (P.map_injective ?_)⟩, rfl⟩
  have h := congrArg (fun m => l.hom ≫ m ≫ l.inv) (IsBilimit.binary_total hb)
  simpa [b', Preadditive.add_comp, Preadditive.comp_add] using h

/-- An additive functor carries a biproduct to one. -/
theorem exists_bicone_map {M N : Type*} [Category M] [Category N] [Preadditive M]
    [Preadditive N] (P : M ⥤ N) [P.Additive] {X Y : M} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) :
    ∃ b' : BinaryBicone (P.obj X) (P.obj Y), Nonempty b'.IsBilimit ∧ b'.pt = P.obj b.pt := by
  refine ⟨P.mapBinaryBicone b, ⟨isBinaryBilimitOfTotal _ ?_⟩, rfl⟩
  change P.map b.fst ≫ P.map b.inl + P.map b.snd ≫ P.map b.inr = 𝟙 (P.obj b.pt)
  rw [← P.map_comp, ← P.map_comp, ← P.map_add, IsBilimit.binary_total hb, P.map_id]

variable (k) in
include k he hs in
/-- A zero object and direct sums are carried back. -/
theorem hasFiniteDirectSums_of_equivalence [HasFiniteDirectSums C]
    (hB : ∀ a b : B, HasFiniteBiproducts (a ⟶ b)) : HasFiniteDirectSums B := by
  refine { homBiproducts := hB, whiskerLeft_add := ?_, add_whiskerRight := ?_,
           exists_isZero := ?_, nonempty_binaryDirectSum := ?_ }
  · intro a b c f g h η θ
    exact LocallyLinear.whiskerLeft_add (k := k) f η θ
  · exact fun η θ h => LocallyLinear.add_whiskerRight (k := k) η θ h
  · obtain ⟨Z, hZ⟩ := HasFiniteDirectSums.exists_isZero (B := C)
    obtain ⟨a, ⟨e⟩⟩ := hs Z
    have := he a a
    refine ⟨a, (IsZero.iff_id_eq_zero _).2 ((F.mapFunctor a a).map_injective ?_)⟩
    refine IsZero.eq_of_src ?_ _ _
    refine IsZero.of_iso ?_ (F.mapId a ≪≫ e.unit ≪≫ whiskerRightIso (ρ_ e.hom).symm _)
    exact isZero_comp_of_isZero_left k (isZero_comp_of_isZero_right k e.hom hZ) e.inv
  · intro X₁ X₂
    obtain ⟨S⟩ := HasFiniteDirectSums.nonempty_binaryDirectSum (F.obj X₁) (F.obj X₂)
    obtain ⟨a, ⟨e⟩⟩ := hs S.pt
    have := he a a
    have := he a X₁
    have := he a X₂
    have := he X₁ a
    have := he X₂ a
    let ι₁ := (F.mapFunctor X₁ a).objPreimage (S.ι₁ ≫ e.inv)
    let ι₂ := (F.mapFunctor X₂ a).objPreimage (S.ι₂ ≫ e.inv)
    let π₁ := (F.mapFunctor a X₁).objPreimage (e.hom ≫ S.π₁)
    let π₂ := (F.mapFunctor a X₂).objPreimage (e.hom ≫ S.π₂)
    let i₁ : F.map ι₁ ≅ S.ι₁ ≫ e.inv := (F.mapFunctor X₁ a).objObjPreimageIso _
    let i₂ : F.map ι₂ ≅ S.ι₂ ≫ e.inv := (F.mapFunctor X₂ a).objObjPreimageIso _
    let p₁ : F.map π₁ ≅ e.hom ≫ S.π₁ := (F.mapFunctor a X₁).objObjPreimageIso _
    let p₂ : F.map π₂ ≅ e.hom ≫ S.π₂ := (F.mapFunctor a X₂).objObjPreimageIso _
    have into : ∀ {x y : B} {s : F.obj x ⟶ S.pt} {t : S.pt ⟶ F.obj y} {f : x ⟶ a} {g : a ⟶ y},
        (F.map f ≅ s ≫ e.inv) → (F.map g ≅ e.hom ≫ t) →
          Nonempty (F.map (f ≫ g) ≅ s ≫ t) := fun {x y s t f g} i p =>
      ⟨F.mapComp f g ≪≫ whiskerRightIso i _ ≪≫ whiskerLeftIso _ p ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso s ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit t ≪≫ λ_ t)⟩
    obtain ⟨j₁⟩ := into i₁ p₁
    obtain ⟨j₂⟩ := into i₂ p₂
    obtain ⟨j₁₂⟩ := into i₁ p₂
    obtain ⟨j₂₁⟩ := into i₂ p₁
    have hz : ∀ {x y : B} {f : x ⟶ y} {h : F.obj x ⟶ F.obj y},
        (F.map f ≅ h) → IsZero h → IsZero f := fun {x y f h} i hh =>
      haveI := he x y
      (IsZero.iff_id_eq_zero _).2 ((F.mapFunctor x y).map_injective ((hh.of_iso i).eq_of_src _ _))
    let Φ : (S.pt ⟶ S.pt) ⥤ (F.obj a ⟶ F.obj a) :=
      precomp S.pt e.hom ⋙ postcomp (F.obj a) e.inv
    have : Φ.Additive := ⟨fun {f g η θ} => by
      change (e.hom ◁ (η + θ)) ▷ e.inv = (e.hom ◁ η) ▷ e.inv + (e.hom ◁ θ) ▷ e.inv
      rw [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k)]⟩
    obtain ⟨b, ⟨hb⟩, hpt⟩ := exists_bicone_map Φ S.bicone S.isBilimit
    have back : ∀ {y : B} {s : F.obj y ⟶ S.pt} {t : S.pt ⟶ F.obj y} {f : y ⟶ a} {g : a ⟶ y},
        (F.map f ≅ s ≫ e.inv) → (F.map g ≅ e.hom ≫ t) →
          Nonempty (F.map (g ≫ f) ≅ Φ.obj (t ≫ s)) := fun {y s t f g} i p =>
      ⟨F.mapComp g f ≪≫ whiskerRightIso p _ ≪≫ whiskerLeftIso _ i ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _) _⟩
    obtain ⟨m₁⟩ := back i₁ p₁
    obtain ⟨m₂⟩ := back i₂ p₂
    let l : F.map (𝟙 a) ≅ b.pt := F.mapId a ≪≫ e.unit ≪≫
      whiskerRightIso ((ρ_ e.hom).symm ≪≫ whiskerLeftIso e.hom S.biconeIso.symm) e.inv ≪≫
      eqToIso hpt.symm
    obtain ⟨b', ⟨hb'⟩, hpt'⟩ :=
      exists_bicone_of_map (F.mapFunctor a a) (x := π₁ ≫ ι₁) (y := π₂ ≫ ι₂) b hb m₁ m₂ l
    exact ⟨{
      pt := a
      ι₁ := ι₁
      ι₂ := ι₂
      π₁ := π₁
      π₂ := π₂
      ιπ₁ := (nonempty_iso_of_map F he (j₁ ≪≫ S.ιπ₁ ≪≫ (F.mapId X₁).symm)).some
      ιπ₂ := (nonempty_iso_of_map F he (j₂ ≪≫ S.ιπ₂ ≪≫ (F.mapId X₂).symm)).some
      isZero_ι₁_π₂ := hz j₁₂ S.isZero_ι₁_π₂
      isZero_ι₂_π₁ := hz j₂₁ S.isZero_ι₂_π₁
      bicone := b'
      isBilimit := hb'
      biconeIso := eqToIso hpt' }⟩

/-- A fully faithful, essentially surjective functor reaches every retract. -/
theorem exists_iso_of_retract {M N : Type*} [Category M] [Category N] (P : M ⥤ N) [P.EssSurj]
    (X : M) (Y : N) (_ : Retract Y (P.obj X)) : ∃ Z : M, Nonempty (P.obj Z ≅ Y) :=
  ⟨P.objPreimage Y, ⟨P.objObjPreimageIso Y⟩⟩

variable [∀ a b, (F.mapFunctor a b).Linear k]

omit [LocallyLinear k B] [LocallyLinear k C] in
include he in
/-- The categories of 1-morphisms are finite semisimple when those of the target are. -/
theorem isFiniteSemisimple_hom_of_equivalence
    (hC : ∀ x y : C, Linear.IsFiniteSemisimple k (x ⟶ y)) (a b : B) :
    Linear.IsFiniteSemisimple k (a ⟶ b) := by
  have := he a b
  have := (hC (F.obj a) (F.obj b)).1
  refine Reduction.isFiniteSemisimple_of_closed (F.mapFunctor a b)
    (fun X Y r => exists_iso_of_retract _ X Y r) (fun {n} X => ?_) (hC _ _)
  exact ⟨(F.mapFunctor a b).objPreimage (⨁ fun i => (F.mapFunctor a b).obj (X i)),
    biproduct.bicone _, ⟨biproduct.isBilimit _⟩, ⟨(F.mapFunctor a b).objObjPreimageIso _⟩⟩

omit [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] [∀ a b, (F.mapFunctor a b).Linear k] in
include he hs in
/-- Finitely many classes of simple objects are carried back. -/
theorem finite_equivalenceClasses_of_equivalence (hC : IsFiniteSemisimpleTwoCategory C k) :
    Finite (Quot fun X Y : {X : B // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  have := hC.finite_equivalenceClasses
  have down : ∀ (a : B), Simple (𝟙 a) ↔ Simple (𝟙 (F.obj a)) := fun a => by
    have := he a a
    have := (hC.isFiniteSemisimple (F.obj a) (F.obj a)).1
    rw [← Reduction.simple_iff_of_closed (F.mapFunctor a a) (exists_iso_of_retract _) (𝟙 a)]
    exact ⟨fun (h : Simple (F.map (𝟙 a))) => Simple.of_iso (F.mapId a).symm,
      fun h => show Simple (F.map (𝟙 a)) from Simple.of_iso (F.mapId a)⟩
  have across : ∀ {x y : C}, Bicategory.Equivalence x y → Simple (𝟙 y) → Simple (𝟙 x) :=
    fun {x y} e hy => by
      let Φ : (y ⟶ y) ⥤ (x ⟶ x) := precomp y e.hom ⋙ postcomp x e.inv
      have : Φ.IsEquivalence :=
        ((e.precompEquivalence y).trans (Bicategory.Equivalence.postcompEquivalence
          (Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm) x)).isEquivalence_functor
      have : Φ.Additive := ⟨fun {f g η θ} => by
        change (e.hom ◁ (η + θ)) ▷ e.inv = (e.hom ◁ η) ▷ e.inv + (e.hom ◁ θ) ▷ e.inv
        rw [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k)]⟩
      have := (hC.isFiniteSemisimple x x).1
      have := (hC.isFiniteSemisimple y y).1
      have := hy
      have : Simple (Φ.obj (𝟙 y)) :=
        (Reduction.simple_iff_of_closed Φ (exists_iso_of_retract _) (𝟙 y)).2 hy
      have : Simple ((e.hom ≫ 𝟙 y) ≫ e.inv) := this
      exact Simple.of_iso (e.unit ≪≫ whiskerRightIso (ρ_ e.hom).symm e.inv)
  choose g hg using fun X : {X : C // Simple (𝟙 X)} => hs X.1
  let φ : {X : C // Simple (𝟙 X)} → {X : B // Simple (𝟙 X)} := fun X =>
    ⟨g X, (down _).2 (across (hg X).some X.2)⟩
  let ψ : (Quot fun X Y : {X : C // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) →
      Quot fun X Y : {X : B // Simple (𝟙 X)} => Nonempty (Bicategory.Equivalence X.1 Y.1) :=
    Quot.lift (fun X => Quot.mk _ (φ X)) fun X Y h => Quot.sound (by
      obtain ⟨e⟩ := h
      obtain ⟨f⟩ := nonempty_equivalence_trans (hg X).some e
      obtain ⟨f'⟩ := nonempty_equivalence_trans f
        (.mkOfAdjointifyCounit (hg Y).some.counit.symm (hg Y).some.unit.symm)
      exact nonempty_equivalence_of_map F he f')
  refine Finite.of_surjective ψ fun z => ?_
  induction z using Quot.ind with
  | mk X =>
    exact ⟨Quot.mk _ ⟨F.obj X.1, (down _).1 X.2⟩,
      Quot.sound (nonempty_equivalence_of_map F he (hg ⟨F.obj X.1, (down _).1 X.2⟩).some)⟩

include he hs in
/-- **Finite semisimplicity is reflected by equivalences.**  A linear pseudofunctor into a finite
semisimple 2-category that is essentially surjective on objects and an equivalence on the
categories of 1-morphisms has a finite semisimple source. -/
theorem isFiniteSemisimpleTwoCategory_of_equivalence (hC : IsFiniteSemisimpleTwoCategory C k) :
    IsFiniteSemisimpleTwoCategory B k where
  isFiniteSemisimple := isFiniteSemisimple_hom_of_equivalence F he hC.isFiniteSemisimple
  hasAdjoints f :=
    haveI : ∀ a b : B, IsIdempotentComplete (a ⟶ b) := fun a b =>
      (isFiniteSemisimple_hom_of_equivalence F he hC.isFiniteSemisimple a b).1.toIsIdempotentComplete
    hasAdjoints_of_equivalence F he hs hC.hasAdjoints f
  hasFiniteDirectSums :=
    haveI := hC.hasFiniteDirectSums
    hasFiniteDirectSums_of_equivalence F he hs k fun a b =>
      (isFiniteSemisimple_hom_of_equivalence F he hC.isFiniteSemisimple a b).1.toHasFiniteBiproducts
  separableMonadsSplit := separableMonadsSplit_of_equivalence F he hs hC.separableMonadsSplit
  finite_equivalenceClasses := finite_equivalenceClasses_of_equivalence F he hs hC

end ShortProofs.HigherFusion
