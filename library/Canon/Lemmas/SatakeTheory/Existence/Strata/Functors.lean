import Canon.Lemmas.SatakeTheory.Existence.Strata.Sections
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Functors with given restrictions to strata

Let the fibres of a category over a base be triangulated categories with strata.  Let `J` be a
functor from the base, over the base, whose maps over restrictions to certain objects, the separate
ones, are split epimorphisms in the fibre.  There is a functor `K`, with a transformation from `J`
that is invertible at separate objects, whose maps over restrictions to separate objects are
strongly cocartesian.

## Main definitions and results

* `SatakeTheory.Stratification.Realisation`: a category with given fibres.
* `SatakeTheory.Stratification.Realisation.IsSplit`: the hypotheses on `J`.
* `SatakeTheory.Stratification.Realisation.IsSplit.exists_functor`: the functor `K`.
-/

universe v v' v'' u u' u''

open CategoryTheory Limits Pretriangulated Functor

namespace SatakeTheory.Stratification

variable {O : Type u} [Category.{v} O] {𝒯 : O → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {𝒳 : Type u''} [Category.{v''} 𝒳]

/-- A category over the base whose fibres are the given triangulated categories, and whose strongly
cocartesian arrows give their transports. -/
structure Realisation (S : Stratification 𝒯) (P : 𝒳 ⥤ O) where
  /-- The inclusion of a fibre. -/
  incl (X : O) : 𝒯 X ⥤ 𝒳
  isHomLift {X : O} {A B : 𝒯 X} (φ : A ⟶ B) : P.IsHomLift (𝟙 X) ((incl X).map φ)
  existsUnique_map {X : O} {A B : 𝒯 X} (ψ : (incl X).obj A ⟶ (incl X).obj B)
    (hψ : P.IsHomLift (𝟙 X) ψ) : ∃! φ : A ⟶ B, (incl X).map φ = ψ
  exists_iso {X : O} (x : 𝒳) (hx : P.obj x = X) :
    ∃ (A : 𝒯 X) (φ : x ≅ (incl X).obj A), P.IsHomLift (𝟙 X) φ.hom
  /-- The arrow from an object to its transport. -/
  push {X Y : O} (f : X ⟶ Y) : incl X ⟶ S.transport f ⋙ incl Y
  isStronglyCocartesian {X Y : O} (f : X ⟶ Y) (A : 𝒯 X) :
    P.IsStronglyCocartesian f ((push f).app A)

namespace Realisation

variable {S : Stratification 𝒯} {P : 𝒳 ⥤ O} (M : S.Realisation P) {X Y Z : O}

/-- Arrows of a fibre out of the end of a strongly cocartesian arrow. -/
theorem existsUnique_desc {f : X ⟶ Y} {x : 𝒳} {A B : 𝒯 Y} (φ : x ⟶ (M.incl Y).obj A)
    (hφ : P.IsStronglyCocartesian f φ) (ψ : x ⟶ (M.incl Y).obj B) (hψ : P.IsHomLift f ψ) :
    ∃! χ : A ⟶ B, φ ≫ (M.incl Y).map χ = ψ := by
  obtain ⟨χ, ⟨h₁, h₂⟩, h₃⟩ :=
    IsStronglyCocartesian.universal_property P f φ (𝟙 Y) f (Category.comp_id f).symm ψ
  obtain ⟨χ', h', hu⟩ := M.existsUnique_map χ h₁
  exact ⟨χ', (congrArg (φ ≫ ·) h').trans h₂, fun χ'' h'' => hu _ (h₃ _ ⟨M.isHomLift χ'', h''⟩)⟩

/-- The ends of two strongly cocartesian arrows are isomorphic. -/
theorem exists_iso_of_isStronglyCocartesian {f : X ⟶ Y} {x : 𝒳} {A B : 𝒯 Y}
    (φ : x ⟶ (M.incl Y).obj A) (hφ : P.IsStronglyCocartesian f φ) (ψ : x ⟶ (M.incl Y).obj B)
    (hψ : P.IsStronglyCocartesian f ψ) : ∃ i : A ≅ B, φ ≫ (M.incl Y).map i.hom = ψ := by
  obtain ⟨i, hi, -⟩ := M.existsUnique_desc φ hφ ψ inferInstance
  obtain ⟨j, hj, -⟩ := M.existsUnique_desc ψ hψ φ inferInstance
  refine ⟨⟨i, j, (M.existsUnique_desc φ hφ φ inferInstance).unique ?_ ?_,
    (M.existsUnique_desc ψ hψ ψ inferInstance).unique ?_ ?_⟩, hi⟩ <;> simp [reassoc_of% hi, hi,
      reassoc_of% hj, hj]

/-- Transport along a composite. -/
theorem exists_compIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ i : S.transport f ⋙ S.transport g ≅ S.transport (f ≫ g), ∀ A,
      (M.push f).app A ≫ (M.push g).app _ ≫ (M.incl Z).map (i.hom.app A) =
        (M.push (f ≫ g)).app A := by
  have hfg (A : 𝒯 X) : P.IsStronglyCocartesian (f ≫ g) ((M.push f).app A ≫ (M.push g).app _) :=
    have := M.isStronglyCocartesian f A
    have := M.isStronglyCocartesian g ((S.transport f).obj A)
    inferInstance
  choose i hi using fun A => M.exists_iso_of_isStronglyCocartesian _ (hfg A) _
    (M.isStronglyCocartesian (f ≫ g) A)
  refine ⟨NatIso.ofComponents i fun {A B} a => ?_, fun A => by simpa using hi A⟩
  refine (M.existsUnique_desc _ (hfg A) (((M.incl X).map a) ≫ (M.push (f ≫ g)).app B) ?_).unique
    ?_ ?_
  · have := M.isHomLift a
    have := M.isStronglyCocartesian (f ≫ g) B
    infer_instance
  · have h₁ := (M.push f).naturality a
    have h₂ := (M.push g).naturality ((S.transport f).map a)
    dsimp only [Functor.comp_map] at h₁ h₂ ⊢
    rw [Functor.map_comp, Category.assoc, ← reassoc_of% h₂, ← reassoc_of% h₁]
    exact congrArg _ ((Category.assoc _ _ _).symm.trans (hi B))
  · rw [Functor.map_comp, ← Category.assoc, hi]
    exact ((M.push (f ≫ g)).naturality a).symm

/-- A functor over the base is a lax section. -/
theorem exists_laxSection (J : O ⥤ 𝒳) (hJ : ∀ {X Y : O} (f : X ⟶ Y), P.IsHomLift f (J.map f)) :
    ∃ (L : S.LaxSection) (ι : ∀ X, J.obj X ≅ (M.incl X).obj (L.obj X)),
      (∀ X, P.IsHomLift (𝟙 X) (ι X).hom) ∧ ∀ {X Y : O} (f : X ⟶ Y),
        (ι X).hom ≫ (M.push f).app _ ≫ (M.incl Y).map (L.map f) = J.map f ≫ (ι Y).hom := by
  choose j ι hι using fun X => M.exists_iso (J.obj X) (IsHomLift.domain_eq P (𝟙 X) (J.map (𝟙 X)))
  have hf {X Y : O} (f : X ⟶ Y) : P.IsHomLift f ((ι X).inv ≫ J.map f ≫ (ι Y).hom) := by
    have := hJ f
    infer_instance
  choose m hm using fun {X Y : O} (f : X ⟶ Y) =>
    (M.existsUnique_desc _ (M.isStronglyCocartesian f (j X)) _ (hf f)).exists
  refine ⟨⟨j, m, fun {X Y Z} f g => ?_⟩, ι, hι, fun f => by rw [hm]; simp⟩
  obtain ⟨i, hi⟩ := M.exists_compIso f g
  refine ⟨i, ?_⟩
  have := M.isStronglyCocartesian f (j X)
  have := M.isStronglyCocartesian g ((S.transport f).obj (j X))
  refine (M.existsUnique_desc ((M.push f).app (j X) ≫ (M.push g).app _)
    (f := f ≫ g) inferInstance _ (hf (f ≫ g))).unique ?_ ?_
  · have h₂ := (M.push g).naturality (m f)
    dsimp only [Functor.comp_map] at h₂
    rw [Functor.map_comp, Category.assoc, ← reassoc_of% h₂, reassoc_of% (hm f), hm g]
    simp
  · rw [Functor.map_comp, ← hm (f ≫ g), ← hi]
    simp only [Category.assoc]

/-- An isomorphism followed by the arrow to a transport. -/
theorem isStronglyCocartesian_comp_push {x : 𝒳} {A : 𝒯 X} {i : x ≅ (M.incl X).obj A}
    (hi : P.IsHomLift (𝟙 X) i.hom) (f : X ⟶ Y) :
    P.IsStronglyCocartesian f (i.hom ≫ (M.push f).app A) := by
  have := M.isStronglyCocartesian f A
  have := IsStronglyCocartesian.of_isIso P (𝟙 X) i.hom
  simpa using (inferInstance : P.IsStronglyCocartesian (𝟙 X ≫ f) (i.hom ≫ (M.push f).app A))

/-- The map of a lax section is an isomorphism where the functor is strongly cocartesian. -/
theorem isIso_map_of_isStronglyCocartesian {J : O ⥤ 𝒳} {L : S.LaxSection}
    {ι : ∀ X, J.obj X ≅ (M.incl X).obj (L.obj X)} (hι : ∀ X, P.IsHomLift (𝟙 X) (ι X).hom)
    (hL : ∀ {X Y : O} (f : X ⟶ Y),
      (ι X).hom ≫ (M.push f).app _ ≫ (M.incl Y).map (L.map f) = J.map f ≫ (ι Y).hom)
    (f : X ⟶ Y) (h : P.IsStronglyCocartesian f (J.map f)) : IsIso (L.map f) := by
  have h' : P.IsStronglyCocartesian f (J.map f ≫ (ι Y).hom) := by
    have := IsStronglyCocartesian.of_isIso P (𝟙 Y) (ι Y).hom
    simpa using (inferInstance : P.IsStronglyCocartesian (f ≫ 𝟙 Y) (J.map f ≫ (ι Y).hom))
  have hpush := M.isStronglyCocartesian_comp_push (hι X) f
  obtain ⟨i, hi⟩ := M.exists_iso_of_isStronglyCocartesian _ hpush _ h'
  rw [(M.existsUnique_desc _ hpush _ h'.toIsHomLift).unique
    ((Category.assoc _ _ _).trans (hL f)) hi]
  infer_instance

/-- A functor over the base is split when its maps over restrictions to certain objects, the
separate ones, among them the strata, are split epimorphisms in the fibre, and those from separate
objects and from the open parts to strata are strongly cocartesian. -/
structure IsSplit (J : O ⥤ 𝒳) (𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)) (𝒰 : ObjectProperty O) : Prop where
  isHomLift {X Y : O} (f : X ⟶ Y) : P.IsHomLift f (J.map f)
  source {X Y : O} (f : X ⟶ Y) {A : 𝒯 Y} (φ : J.obj X ⟶ (M.incl Y).obj A)
    (hφ : P.IsStronglyCocartesian f φ) : 𝒥 Y A
  target {X : O} {A : 𝒯 X} (q : J.obj X ⟶ (M.incl X).obj A) (hq : P.IsHomLift (𝟙 X) q)
    (h : ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
      ∃ φ : (M.incl X).obj A ⟶ J.obj U, P.IsStronglyCocartesian r φ ∧ q ≫ φ = J.map r) : 𝒩 X A
  of_isStratum {U : O} (hU : S.IsStratum U) : 𝒰 U
  exists_factor {X U : O} (hU : S.IsStratum U) (f : X ⟶ U) :
    ∃ (Y : O) (x : X ⟶ Y) (g : Y ⟶ U), 𝒰 Y ∧ S.restriction x ∧ x ≫ g = f
  exists_split {X U : O} (r : X ⟶ U) (hr : S.restriction r) (hU : 𝒰 U) :
    ∃ (y : 𝒳) (φ : J.obj X ⟶ y) (μ : y ⟶ J.obj U) (σ : J.obj U ⟶ y),
      P.IsStronglyCocartesian r φ ∧ P.IsHomLift (𝟙 U) μ ∧ P.IsHomLift (𝟙 U) σ ∧
        φ ≫ μ = J.map r ∧ σ ≫ μ = 𝟙 _
  isStronglyCocartesian {X U : O} (hX : 𝒰 X) (r : X ⟶ U) (hr : S.restriction r)
    (hU : S.IsStratum U) : P.IsStronglyCocartesian r (J.map r)
  closed_or_isStronglyCocartesian {X U : O} (r : X ⟶ U) (hr : S.restriction r)
    (hU : S.IsStratum U) :
    (∃ e ∈ S.closed X, ∃ r' : e.1 ⟶ U, S.restriction r' ∧ e.2 ≫ r' = r) ∨
      P.IsStronglyCocartesian r (J.map r)

variable {M} {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)} {𝒰 : ObjectProperty O}

/-- The lax section of a split functor is split. -/
theorem IsSplit.isSplit_laxSection {J : O ⥤ 𝒳} (hJ : M.IsSplit J 𝒥 𝒩 𝒰) {L : S.LaxSection}
    {ι : ∀ X, J.obj X ≅ (M.incl X).obj (L.obj X)} (hι : ∀ X, P.IsHomLift (𝟙 X) (ι X).hom)
    (hL : ∀ {X Y : O} (f : X ⟶ Y),
      (ι X).hom ≫ (M.push f).app _ ≫ (M.incl Y).map (L.map f) = J.map f ≫ (ι Y).hom) :
    L.IsSplit 𝒥 𝒩 𝒰 := by
  have hpush {X Y : O} (f : X ⟶ Y) := M.isStronglyCocartesian_comp_push (hι X) f
  have hiso {X Y : O} (f : X ⟶ Y) := M.isIso_map_of_isStronglyCocartesian hι hL f
  refine ⟨fun X => hJ.source (𝟙 X) (ι X).hom inferInstance, fun f => hJ.source f _ (hpush f),
    fun {X K} q hq => ?_, hJ.of_isStratum, hJ.exists_factor, fun {X U} r hr hU => ?_,
    fun hX r hr hU => hiso r (hJ.isStronglyCocartesian hX r hr hU),
    fun r hr hU => (hJ.closed_or_isStronglyCocartesian r hr hU).imp_right (hiso r)⟩
  · have := M.isHomLift q
    refine hJ.target ((ι X).hom ≫ (M.incl X).map q) inferInstance fun {U} r hr hU => ?_
    obtain ⟨θ, hθ⟩ := hq r hr hU
    have := M.isStronglyCocartesian r K
    have := M.isHomLift θ.hom
    have : P.IsHomLift (𝟙 U) ((M.incl U).map θ.hom ≫ (ι U).inv) := inferInstance
    have := IsStronglyCocartesian.of_isIso P (𝟙 U) ((M.incl U).map θ.hom ≫ (ι U).inv)
    refine ⟨(M.push r).app K ≫ (M.incl U).map θ.hom ≫ (ι U).inv, ?_, ?_⟩
    · simpa using (inferInstance : P.IsStronglyCocartesian (r ≫ 𝟙 U)
        ((M.push r).app K ≫ (M.incl U).map θ.hom ≫ (ι U).inv))
    · have h := (M.push r).naturality q
      dsimp only [Functor.comp_map] at h
      rw [Category.assoc, reassoc_of% h, ← Functor.map_comp_assoc, hθ]
      simpa using hL r =≫ (ι U).inv
  · obtain ⟨y, φ, μ, σ, hφ, hμ, hσ, hφμ, hσμ⟩ := hJ.exists_split r hr hU
    obtain ⟨A, e, he⟩ := M.exists_iso y (IsHomLift.codomain_eq P r φ)
    have := hι U
    have := IsStronglyCocartesian.of_isIso P (𝟙 U) e.hom
    have h' : P.IsStronglyCocartesian r (φ ≫ e.hom) := by
      simpa using (inferInstance : P.IsStronglyCocartesian (r ≫ 𝟙 U) (φ ≫ e.hom))
    obtain ⟨i, hi⟩ := M.exists_iso_of_isStronglyCocartesian _ (hpush r) _ h'
    obtain ⟨m, hm, -⟩ := M.existsUnique_map (e.inv ≫ μ ≫ (ι U).hom) inferInstance
    obtain ⟨s, hs, -⟩ := M.existsUnique_map ((ι U).inv ≫ σ ≫ e.hom) inferInstance
    have hsm : s ≫ m = 𝟙 _ := (M.existsUnique_map (𝟙 _) ((M.incl U).map_id (L.obj U) ▸
      M.isHomLift (𝟙 (L.obj U)))).unique (by simp [hm, hs, reassoc_of% hσμ]) ((M.incl U).map_id _)
    have : IsSplitEpi m := ⟨⟨s, hsm⟩⟩
    rw [(M.existsUnique_desc _ (hpush r) (J.map r ≫ (ι U).hom) ?_).unique
      ((Category.assoc _ _ _).trans (hL r)) (y₂ := i.hom ≫ m)
        (by rw [Functor.map_comp, ← Category.assoc, hi, hm, ← hφμ]; simp)]
    · infer_instance
    · have := hJ.isHomLift r
      infer_instance

/-- **Functors with given restrictions to strata.** -/
theorem IsSplit.exists_functor {J : O ⥤ 𝒳} (hJ : M.IsSplit J 𝒥 𝒩 𝒰) (h : S.IsRigid 𝒥 𝒩) :
    ∃ (K : O ⥤ 𝒳) (q : J ⟶ K) (k : ∀ X, 𝒯 X), (∀ X, K.obj X = (M.incl X).obj (k X)) ∧
      (∀ {X Y : O} (f : X ⟶ Y), P.IsHomLift f (K.map f)) ∧ (∀ X, P.IsHomLift (𝟙 X) (q.app X)) ∧
      (∀ X, (∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
        P.IsStronglyCocartesian r (J.map r)) → IsIso (q.app X)) ∧
      (∀ {X U : O} (r : X ⟶ U), S.restriction r → 𝒰 U → P.IsStronglyCocartesian r (K.map r)) ∧
      ∀ Y, 𝒩 Y (k Y) ∧ ∀ {X : O} (f : X ⟶ Y) (N : 𝒯 Y), 𝒩 Y N →
        ∀ φ : (S.transport f).obj (k X) ⟶ N⟦(-1 : ℤ)⟧, φ = 0 := by
  obtain ⟨L, ι, hι, hL⟩ := M.exists_laxSection J hJ.isHomLift
  have hs := hJ.isSplit_laxSection hι hL
  choose k q hq using hs.exists_isQuotient h
  choose m hm hmu using fun {X Y : O} (f : X ⟶ Y) => hs.existsUnique_map (hq X) h (hq Y) f
  have hlift {X Y : O} (f : X ⟶ Y) (α : (S.transport f).obj (k X) ⟶ k Y) :
      P.IsHomLift f ((M.push f).app (k X) ≫ (M.incl Y).map α) := by
    have := M.isStronglyCocartesian f (k X)
    have := M.isHomLift α
    infer_instance
  have hq' (X : O) : P.IsHomLift (𝟙 X) ((M.incl X).map (q X)) := M.isHomLift _
  -- maps out of the quotients are determined on `J`
  have huniq {X Y : O} (f : X ⟶ Y) (α β : (M.incl X).obj (k X) ⟶ (M.incl Y).obj (k Y))
      (hα : P.IsHomLift f α) (hβ : P.IsHomLift f β)
      (hαβ : (M.incl X).map (q X) ≫ α = (M.incl X).map (q X) ≫ β) : α = β := by
    obtain ⟨α, rfl, -⟩ := M.existsUnique_desc _ (M.isStronglyCocartesian f _) α hα
    obtain ⟨β, rfl, -⟩ := M.existsUnique_desc _ (M.isStronglyCocartesian f _) β hβ
    have hn := (M.push f).naturality (q X)
    dsimp only [Functor.comp_map] at hn
    rw [reassoc_of% hn, reassoc_of% hn, ← Functor.map_comp, ← Functor.map_comp] at hαβ
    have h₁ := (M.existsUnique_desc _ (M.isStronglyCocartesian f (L.obj X)) _ (by
      have := M.isStronglyCocartesian f (L.obj X)
      have := M.isHomLift ((S.transport f).map (q X) ≫ β)
      infer_instance)).unique hαβ rfl
    rw [(hs.existsUnique_factor (hq X) h f (hs.target _ (hq Y)) _ fun r _ _ =>
      ⟨_, ((S.transport r).map_comp _ _).symm⟩).unique h₁ rfl]
  have hmap {X Y : O} (f : X ⟶ Y) : ((ι X).hom ≫ (M.incl X).map (q X)) ≫
      (M.push f).app (k X) ≫ (M.incl Y).map (m f) =
        J.map f ≫ (ι Y).hom ≫ (M.incl Y).map (q Y) := by
    have hn := (M.push f).naturality (q X)
    dsimp only [Functor.comp_map] at hn
    rw [Category.assoc, reassoc_of% hn, ← Functor.map_comp, hm, Functor.map_comp]
    simpa using hL f =≫ (M.incl Y).map (q Y)
  let K : O ⥤ 𝒳 :=
    { obj := fun X => (M.incl X).obj (k X)
      map := fun f => (M.push f).app _ ≫ (M.incl _).map (m f)
      map_id := fun X => huniq (𝟙 X) _ _ (hlift _ _) ((M.incl X).map_id (k X) ▸ M.isHomLift _) (by
        rw [← cancel_epi (ι X).hom, ← Category.assoc, hmap]
        simp)
      map_comp := fun {X Y Z} f g => huniq (f ≫ g) _ _ (hlift _ _)
        (have := hlift f (m f)
         have := hlift g (m g)
         inferInstance) (by
        rw [← cancel_epi (ι X).hom, ← Category.assoc, hmap, J.map_comp, Category.assoc, ← hmap g]
        simpa using (hmap f =≫ ((M.push g).app (k Y) ≫ (M.incl Z).map (m g))).symm) }
  let θ : J ⟶ K :=
    { app := fun X => (ι X).hom ≫ (M.incl X).map (q X)
      naturality := fun X Y f => (hmap f).symm }
  refine ⟨K, θ, k, fun _ => rfl, fun f => hlift f (m f), fun X => inferInstanceAs
    (P.IsHomLift (𝟙 X) ((ι X).hom ≫ (M.incl X).map (q X))), fun X hX => ?_,
    fun {X U} r hr hU => ?_, fun Y => ⟨hs.target _ (hq Y), fun f N hN φ =>
      hs.eq_zero (hq _) h f hN φ⟩⟩
  · have := LaxSection.IsQuotient.isIso (hq X) fun r hr hU =>
      M.isIso_map_of_isStronglyCocartesian hι hL r (hX r hr hU)
    exact inferInstanceAs (IsIso ((ι X).hom ≫ (M.incl X).map (q X)))
  · have := hs.isIso_map (hq X) h (hq U) r hr hU (m r) (hm r)
    have := M.isStronglyCocartesian r (k X)
    have := M.isHomLift (m r)
    have := IsStronglyCocartesian.of_isIso P (𝟙 U) ((M.incl U).map (m r))
    simpa using (inferInstance : P.IsStronglyCocartesian (r ≫ 𝟙 U)
      ((M.push r).app (k X) ≫ (M.incl U).map (m r)))

end Realisation

end SatakeTheory.Stratification
