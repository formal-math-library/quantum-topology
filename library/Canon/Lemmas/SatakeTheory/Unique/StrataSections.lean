import Canon.Lemmas.SatakeTheory.Existence.Strata.Functors

/-!
# Sections known on separate objects

Let the fibres of a category over a base be triangulated categories with strata, and let some
objects of the base be separate.  Transformations between functors from the base, over the base,
extend in one way from the separate objects to all objects, if the values of the functors are
quotients of universal images of values at separate objects, in a rigid way.

## Main definitions and results

* `SatakeTheory.Stratification.IsSeparated`, `SatakeTheory.Stratification.Realisation.IsLocal` and
  `SatakeTheory.Stratification.Realisation.IsCovered`: the hypotheses.
* `SatakeTheory.Stratification.Realisation.IsCovered.existsUnique_natTrans`
-/

universe v v' v'' u u' u''

open CategoryTheory Limits Pretriangulated Functor

namespace SatakeTheory

namespace Stratification

variable {O : Type u} [Category.{v} O] {𝒯 : O → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]

/-- Two rigid classes over a base in which the strata are separate and every map to a stratum is a
restriction to a separate object followed by a map. -/
structure IsSeparated (S : Stratification 𝒯) (𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X))
    (𝒰 : ObjectProperty O) : Prop extends S.IsRigid 𝒥 𝒩 where
  of_isStratum {U : O} (hU : S.IsStratum U) : 𝒰 U
  exists_factor {X U : O} (hU : S.IsStratum U) (f : X ⟶ U) :
    ∃ (Y : O) (x : X ⟶ Y) (g : Y ⟶ U), 𝒰 Y ∧ S.restriction x ∧ x ≫ g = f

namespace Realisation

variable {𝒳 : Type u''} [Category.{v''} 𝒳] {S : Stratification 𝒯} {P : 𝒳 ⥤ O}
  (M : S.Realisation P)

/-- A functor over the base is local when its values lie in a class and its maps over restrictions
to separate objects are universal. -/
structure IsLocal (H : O ⥤ 𝒳) (𝒩 : ∀ X, ObjectProperty (𝒯 X)) (𝒰 : ObjectProperty O) : Prop where
  isHomLift {X Y : O} (f : X ⟶ Y) : P.IsHomLift f (H.map f)
  target (X : O) : ∃ (A : 𝒯 X) (i : H.obj X ≅ (M.incl X).obj A), P.IsHomLift (𝟙 X) i.hom ∧ 𝒩 X A
  isStronglyCocartesian {X U : O} (r : X ⟶ U) (hr : S.restriction r) (hU : 𝒰 U) :
    P.IsStronglyCocartesian r (H.map r)

/-- A local functor is covered by its values at certain objects, one with a map to each object, when
the universal images of these values lie in a class and have the values at separate objects as
retracts. -/
structure IsCovered (H : O ⥤ 𝒳) {N : O → O} (c : ∀ X, N X ⟶ X) (𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X))
    (𝒰 : ObjectProperty O) : Prop extends M.IsLocal H 𝒩 𝒰 where
  source {X Y : O} (f : X ⟶ Y) : ∃ (J : 𝒯 Y) (p : H.obj (N X) ⟶ (M.incl Y).obj J),
    P.IsStronglyCocartesian (c X ≫ f) p ∧ 𝒥 Y J
  exists_split {X U : O} (r : X ⟶ U) (hr : S.restriction r) (hU : 𝒰 U) :
    ∃ (y : 𝒳) (p : H.obj (N X) ⟶ y) (μ : y ⟶ H.obj U) (σ : H.obj U ⟶ y),
      P.IsStronglyCocartesian (c X ≫ r) p ∧ P.IsHomLift (𝟙 U) μ ∧ P.IsHomLift (𝟙 U) σ ∧
        p ≫ μ = H.map (c X ≫ r) ∧ σ ≫ μ = 𝟙 _

variable {M}

/-- A universal arrow that factors through another one does so through a universal arrow. -/
theorem exists_stronglyCocartesian_factor {X Y Z : O} {x y z : 𝒳} {f : X ⟶ Y} {φ : x ⟶ y}
    (hφ : P.IsStronglyCocartesian f φ) {g : Y ⟶ Z} {k : X ⟶ Z} (hk : k = f ≫ g) {ψ : x ⟶ z}
    (hψ : P.IsStronglyCocartesian k ψ) :
    ∃ χ : y ⟶ z, P.IsStronglyCocartesian g χ ∧ φ ≫ χ = ψ := by
  obtain ⟨χ, ⟨h, e⟩, -⟩ := IsStronglyCocartesian.universal_property P f φ g k hk ψ
  subst hk e
  exact ⟨χ, IsStronglyCocartesian.of_comp P (f := f) (φ := φ), rfl⟩

/-- A universal arrow after an isomorphism over the identity. -/
theorem isStronglyCocartesian_iso_comp {X Y : O} {x y z : 𝒳} {f : X ⟶ Y} (i : x ≅ y)
    (hi : P.IsHomLift (𝟙 X) i.hom) {φ : y ⟶ z} (hφ : P.IsStronglyCocartesian f φ) :
    P.IsStronglyCocartesian f (i.hom ≫ φ) := by
  have := IsStronglyCocartesian.of_isIso P (𝟙 X) i.hom
  simpa using (inferInstance : P.IsStronglyCocartesian (𝟙 X ≫ f) (i.hom ≫ φ))

namespace IsCovered

variable {H H' : O ⥤ 𝒳} {N : O → O} {c : ∀ X, N X ⟶ X} {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)}
  {𝒰 : ObjectProperty O} (hH : M.IsCovered H c 𝒥 𝒩 𝒰) (h : S.IsSeparated 𝒥 𝒩 𝒰)

include hH h

/-- Universal images of the values are retracts on strata. -/
theorem isRetractOnStrata {X Y : O} {f : X ⟶ Y} {A : 𝒯 Y} {p : H.obj X ⟶ (M.incl Y).obj A}
    (hp : P.IsStronglyCocartesian f p) : S.IsRetractOnStrata 𝒥 A := by
  obtain ⟨J, q, hq, hJ⟩ := hH.source f
  refine ⟨J, hJ, fun {U} r hr hU => ?_⟩
  obtain ⟨Z, x, g, hZ, hx, e⟩ := h.exists_factor hU (f ≫ r)
  obtain ⟨y, s, μ, σ, hs, hμ, hσ, hsμ, hσμ⟩ := hH.exists_split x hx hZ
  have hA := M.isStronglyCocartesian r A
  have hJ' := M.isStronglyCocartesian r J
  obtain ⟨a, ha, ea⟩ := exists_stronglyCocartesian_factor (hH.isStronglyCocartesian x hx hZ)
    e.symm (ψ := p ≫ (M.push r).app A) inferInstance
  obtain ⟨b, hb, eb⟩ := exists_stronglyCocartesian_factor hs (g := g) (k := (c X ≫ f) ≫ r)
    (by rw [Category.assoc, Category.assoc, e]) (ψ := q ≫ (M.push r).app J) inferInstance
  obtain ⟨i, hi, -⟩ := M.existsUnique_desc a ha (σ ≫ b) inferInstance
  obtain ⟨ρ, hρ, -⟩ := M.existsUnique_desc b hb (μ ≫ a) inferInstance
  refine ⟨⟨i, ρ, (M.existsUnique_desc a ha a inferInstance).unique ?_ ?_⟩⟩
  · rw [Functor.map_comp, reassoc_of% hi, hρ, reassoc_of% hσμ]
  · rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- **Maps are determined on strata.** -/
theorem eq_of_strata {X Y : O} (f : X ⟶ Y) {z : 𝒳} {B : 𝒯 Y} (i : z ≅ (M.incl Y).obj B)
    (hi : P.IsHomLift (𝟙 Y) i.hom) (hB : 𝒩 Y B) {φ φ' : H.obj X ⟶ z} (hφ : P.IsHomLift f φ)
    (hφ' : P.IsHomLift f φ') (hs : ∀ {U : O} (r : Y ⟶ U), S.restriction r → S.IsStratum U →
      ∃ (w : 𝒳) (n : z ⟶ w), P.IsStronglyCocartesian r n ∧ φ ≫ n = φ' ≫ n) : φ = φ' := by
  obtain ⟨A, j, hj, -⟩ := hH.target X
  have hp := isStronglyCocartesian_iso_comp j hj (M.isStronglyCocartesian f A)
  obtain ⟨α, hα, -⟩ := M.existsUnique_desc _ hp (φ ≫ i.hom) inferInstance
  obtain ⟨α', hα', -⟩ := M.existsUnique_desc _ hp (φ' ≫ i.hom) inferInstance
  suffices e : α = α' by
    rw [← cancel_mono i.hom, ← hα, ← hα', e]
  rw [← sub_eq_zero]
  refine h.eq_zero_of_strata (hH.isRetractOnStrata h hp) hB _ fun {U} r hr hU => ?_
  obtain ⟨w, n, hn, e⟩ := hs r hr hU
  have hr' := M.isStronglyCocartesian r B
  obtain ⟨κ, ⟨hκ', hκ⟩, -⟩ := IsStronglyCocartesian.universal_property P r n (𝟙 U) r
    (Category.comp_id r).symm (i.hom ≫ (M.push r).app B)
  have := (S.isExact r hr).additive
  have := M.isStronglyCocartesian r ((S.transport f).obj A)
  have key : ∀ {α : (S.transport f).obj A ⟶ B} {φ : H.obj X ⟶ z},
      (j.hom ≫ (M.push f).app A) ≫ (M.incl Y).map α = φ ≫ i.hom →
        ((j.hom ≫ (M.push f).app A) ≫ (M.push r).app _) ≫ (M.incl U).map ((S.transport r).map α) =
          (φ ≫ n) ≫ κ := fun {α φ} hα => by
    have hn' := (M.push r).naturality α
    dsimp only [Functor.comp_map] at hn'
    rw [Category.assoc, ← hn', ← Category.assoc, hα, Category.assoc, Category.assoc, hκ]
  rw [Functor.map_sub, sub_eq_zero]
  exact (M.existsUnique_desc ((j.hom ≫ (M.push f).app A) ≫ (M.push r).app _) (f := f ≫ r)
    inferInstance _ inferInstance).unique (key hα) ((key hα').trans (congrArg (· ≫ κ) e.symm))

/-- **Values at separate objects** give the maps of all values. -/
theorem exists_app (hH' : M.IsLocal H' 𝒩 𝒰) (hN : ∀ X, 𝒰 (N X))
    {α : ∀ {U : O}, 𝒰 U → (H.obj U ⟶ H'.obj U)}
    (hα : ∀ {U : O} (hU : 𝒰 U), P.IsHomLift (𝟙 U) (α hU))
    (hαn : ∀ {U V : O} (hU : 𝒰 U) (hV : 𝒰 V) (g : U ⟶ V), H.map g ≫ α hV = α hU ≫ H'.map g)
    (X : O) : ∃ β : H.obj X ⟶ H'.obj X, P.IsHomLift (𝟙 X) β ∧
      ∀ {U : O} (r : X ⟶ U) (_ : S.restriction r) (hU : 𝒰 U), β ≫ H'.map r = H.map r ≫ α hU := by
  obtain ⟨A, i, hi, -⟩ := hH.target X
  obtain ⟨B, j, hj, hB⟩ := hH'.target X
  obtain ⟨J, p, hp, hJ⟩ := hH.source (𝟙 X)
  rw [Category.comp_id] at hp
  have hHl := hH.isHomLift (c X)
  have hHl' := hH'.isHomLift (c X)
  have hαN := hα (hN X)
  obtain ⟨a, ha, -⟩ := M.existsUnique_desc p hp (H.map (c X) ≫ i.hom) inferInstance
  obtain ⟨φ, hφ, -⟩ := M.existsUnique_desc p hp (α (hN X) ≫ H'.map (c X) ≫ j.hom) inferInstance
  -- over a restriction to a stratum
  have key : ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
      IsSplitEpi ((S.transport r).map a) ∧
        ∃ ψ, (S.transport r).map a ≫ ψ = (S.transport r).map φ := by
    intro U r hr hU
    replace hU := h.of_isStratum hU
    obtain ⟨y, s, μ, σ, hs, hμ, hσ, hsμ, hσμ⟩ := hH.exists_split r hr hU
    have hrJ := M.isStronglyCocartesian r J
    have hrA := isStronglyCocartesian_iso_comp i hi (M.isStronglyCocartesian r A)
    have hrB := isStronglyCocartesian_iso_comp j hj (M.isStronglyCocartesian r B)
    have hHr := hH.isStronglyCocartesian r hr hU
    have hHr' := hH'.isStronglyCocartesian r hr hU
    have hαU := hα hU
    obtain ⟨τ, ⟨hτ, eτ⟩, -⟩ := IsStronglyCocartesian.universal_property P _ s (𝟙 U) (c X ≫ r)
      (Category.comp_id _).symm (p ≫ (M.push r).app J)
    obtain ⟨θ, ⟨hθ, eθ⟩, -⟩ := IsStronglyCocartesian.universal_property P r (H.map r) (𝟙 U) r
      (Category.comp_id r).symm (i.hom ≫ (M.push r).app A)
    obtain ⟨θ', ⟨hθ', eθ'⟩, -⟩ := IsStronglyCocartesian.universal_property P r (H'.map r) (𝟙 U) r
      (Category.comp_id r).symm (j.hom ≫ (M.push r).app B)
    have hna := (M.push r).naturality a
    have hnφ := (M.push r).naturality φ
    dsimp only [Functor.comp_map] at hna hnφ
    have hia := M.isHomLift ((S.transport r).map a)
    have hτμ : τ ≫ (M.incl U).map ((S.transport r).map a) = μ ≫ θ := by
      refine IsStronglyCocartesian.ext P (c X ≫ r) s (𝟙 U) ?_
      rw [reassoc_of% eτ, reassoc_of% hsμ, ← hna, reassoc_of% ha, H.map_comp, Category.assoc, eθ]
    obtain ⟨σ', hσ', -⟩ := M.existsUnique_desc _ hrA (H.map r ≫ σ ≫ τ) inferInstance
    obtain ⟨ψ, hψ, -⟩ := M.existsUnique_desc _ hrA (H.map r ≫ α hU ≫ θ') inferInstance
    refine ⟨⟨⟨σ', (M.existsUnique_desc _ hrA _ hrA.toIsHomLift).unique ?_ ?_⟩⟩, ψ,
      (M.existsUnique_desc (p ≫ (M.push r).app J) (f := c X ≫ r) inferInstance
        (α (hN X) ≫ H'.map (c X) ≫ j.hom ≫ (M.push r).app B) inferInstance).unique ?_ ?_⟩
    · rw [Functor.map_comp, ← Category.assoc, hσ', Category.assoc, Category.assoc, hτμ,
        reassoc_of% hσμ, eθ]
    · rw [CategoryTheory.Functor.map_id, Category.comp_id]
    · rw [Functor.map_comp, Category.assoc, ← reassoc_of% hna, reassoc_of% ha,
        ← Category.assoc i.hom, hψ, ← eθ', ← H.map_comp_assoc, reassoc_of% hαn (hN X) hU,
        H'.map_comp_assoc]
    · rw [Category.assoc, ← hnφ, reassoc_of% hφ]
  obtain ⟨χ, hχ, -⟩ := h.existsUnique_factor hJ hB a (fun r hr hU => (key r hr hU).1) φ
    fun r hr hU => (key r hr hU).2
  have := M.isHomLift χ
  refine ⟨i.hom ≫ (M.incl X).map χ ≫ j.inv, inferInstance, fun {U} r hr hU => ?_⟩
  obtain ⟨y, s, μ, σ, hs, hμ, hσ, hsμ, hσμ⟩ := hH.exists_split r hr hU
  have hHr := hH.isStronglyCocartesian r hr hU
  have hHr' := hH'.isHomLift r
  have hαU := hα hU
  obtain ⟨κ, ⟨hκ, eκ⟩, -⟩ := IsStronglyCocartesian.universal_property P r (H.map r) (𝟙 U) r
    (Category.comp_id r).symm ((i.hom ≫ (M.incl X).map χ ≫ j.inv) ≫ H'.map r)
  have e : μ ≫ κ = μ ≫ α hU := by
    refine IsStronglyCocartesian.ext P (c X ≫ r) s (𝟙 U) ?_
    rw [reassoc_of% hsμ, reassoc_of% hsμ, hαn (hN X) hU, H.map_comp, Category.assoc, eκ]
    simp only [Category.assoc]
    rw [← reassoc_of% ha, ← Functor.map_comp_assoc, hχ, reassoc_of% hφ, Iso.hom_inv_id_assoc,
      H'.map_comp]
  rw [← eκ, ← Category.id_comp κ, ← hσμ, Category.assoc, e, reassoc_of% hσμ]

/-- **Transformations extend from separate objects**, in one way. -/
theorem existsUnique_natTrans (hH' : M.IsLocal H' 𝒩 𝒰) (hN : ∀ X, 𝒰 (N X))
    {α : ∀ {U : O}, 𝒰 U → (H.obj U ⟶ H'.obj U)}
    (hα : ∀ {U : O} (hU : 𝒰 U), P.IsHomLift (𝟙 U) (α hU))
    (hαn : ∀ {U V : O} (hU : 𝒰 U) (hV : 𝒰 V) (g : U ⟶ V), H.map g ≫ α hV = α hU ≫ H'.map g) :
    ∃! β : H ⟶ H', (∀ X, P.IsHomLift (𝟙 X) (β.app X)) ∧ ∀ {U : O} (hU : 𝒰 U), β.app U = α hU := by
  choose β hβ hr using hH.exists_app h hH' hN hα hαn
  have ext : ∀ {X Y : O} (f : X ⟶ Y) {φ φ' : H.obj X ⟶ H'.obj Y}, P.IsHomLift f φ →
      P.IsHomLift f φ' → (∀ {U : O} (r : Y ⟶ U), S.restriction r → S.IsStratum U →
        φ ≫ H'.map r = φ' ≫ H'.map r) → φ = φ' := fun {X Y} f {φ φ'} hφ hφ' e => by
    obtain ⟨B, j, hj, hB⟩ := hH'.target Y
    exact hH.eq_of_strata h f j hj hB hφ hφ' fun r hr hU =>
      ⟨_, H'.map r, hH'.isStronglyCocartesian r hr (h.of_isStratum hU), e r hr hU⟩
  refine ⟨⟨β, fun X Y f => ?_⟩, ⟨hβ, fun {U} hU => ?_⟩, fun β' ⟨hβ', e'⟩ => ?_⟩
  · have := hH.isHomLift f
    have := hH'.isHomLift f
    have := hβ X
    have := hβ Y
    refine ext f inferInstance inferInstance fun {U} r hrr hU => ?_
    obtain ⟨Z, x, g, hZ, hx, e⟩ := h.exists_factor hU (f ≫ r)
    replace hU := h.of_isStratum hU
    rw [Category.assoc, hr Y r hrr hU, ← H.map_comp_assoc, ← e, H.map_comp_assoc, hαn hZ hU,
      ← reassoc_of% hr X x hx hZ, Category.assoc, ← H'.map_comp, ← H'.map_comp, e]
  · refine ext (𝟙 U) (hβ U) (hα hU) fun {V} r hrr hV => ?_
    rw [hr U r hrr (h.of_isStratum hV), hαn hU (h.of_isStratum hV)]
  · ext X
    refine ext (𝟙 X) (hβ' X) (hβ X) fun {U} r hrr hU => ?_
    rw [hr X r hrr (h.of_isStratum hU), ← β'.naturality, e' (h.of_isStratum hU)]

end IsCovered

end Realisation

end Stratification

end SatakeTheory
