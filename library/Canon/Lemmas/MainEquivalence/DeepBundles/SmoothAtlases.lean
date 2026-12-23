import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.FreeExtension
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.MainEquivalence.Coefficients.AtlasBaseChange
import Canon.Lemmas.MainEquivalence.DeepBundles.AtlasesNear
import Canon.Lemmas.MainEquivalence.DeepBundles.LogarithmicCoordinates
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.SmoothRetract

/-!
# Free atlases are smooth

Near every point of a family of bundles for a Levi subgroup there is an affine space over the base
that is a free atlas of the bundles for the parabolic subgroup. If one free atlas is smooth over the
base, so is every other one. Thus all free atlases of these bundles are smooth.

## Main results

* `MainEquivalence.IsFreeAtlas.smooth_of_smooth`: two free atlases.
* `MainEquivalence.IsFreeAtlas.smooth_of_forall`: free atlases that are smooth near every point.
* `MainEquivalence.IsFreeAtlas.smooth_levi`: bundles for a Levi subgroup.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsTheory.BunPicard HopfAlgebra SatakeTheory.Parabolic SatakeTheory.CoarseFunctor.Presentation

namespace MainEquivalence

section Algebras

variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} {f : A ⟶ B}

/-- A map of algebras is smooth if it is a retract of a smooth one. -/
theorem smooth_of_retract {C : CommAlgCat.{u} k} {i : B ⟶ C} {r : C ⟶ B} (h : i ≫ r = 𝟙 B)
    (hs : (f ≫ i).hom.toRingHom.Smooth) : f.hom.toRingHom.Smooth := by
  let _ := f.hom.toRingHom.toAlgebra
  let _ := (f ≫ i).hom.toRingHom.toAlgebra
  have : Algebra.Smooth A C := hs
  exact SatakeTheory.RankOne.Algebra.Smooth.of_retract (R := A) (A := C) (B := B)
    { i.hom.toRingHom with commutes' := fun _ => rfl }
    { r.hom.toRingHom with commutes' := fun a => ConcreteCategory.congr_hom h (f a) }
    (AlgHom.ext fun b => ConcreteCategory.congr_hom h b)

/-- Maps from a localisation. -/
theorem existsUnique_away_comp (g : A) {C : CommAlgCat.{u} k} (φ : A ⟶ C) (h : IsUnit (φ g)) :
    ∃! t : CommAlgCat.of k (Localization.Away g) ⟶ C,
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away g)) ≫ t = φ := by
  have hu (y : Submonoid.powers g) : IsUnit (φ.hom y) := by
    obtain ⟨_, n, rfl⟩ := y
    exact (map_pow φ.hom g n).symm ▸ h.pow n
  refine ⟨CommAlgCat.ofHom (IsLocalization.liftAlgHom hu),
    CommAlgCat.hom_ext (AlgHom.ext fun a => IsLocalization.lift_eq hu a), fun t ht =>
    CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective
      (IsLocalization.ringHom_ext (.powers g) (RingHom.ext fun a => ?_)))⟩
  exact (ConcreteCategory.congr_hom ht a).trans (IsLocalization.lift_eq hu a).symm

/-- A map of algebras is smooth over a localisation of the base if its base change is. -/
theorem smooth_away_of_isPushout (g : A) {B' : CommAlgCat.{u} k}
    {β : B ⟶ B'} {f' : CommAlgCat.of k (Localization.Away g) ⟶ B'}
    (hP : IsPushout f (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away g))) β f')
    (hs : f'.hom.toRingHom.Smooth) :
    ((algebraMap B (Localization.Away (f g))).comp f.hom.toRingHom).Smooth := by
  let l' := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away (f g)))
  have hl : IsUnit (l' (f g)) := IsLocalization.Away.algebraMap_isUnit (f g)
  obtain ⟨t, ht, -⟩ := existsUnique_away_comp (f g) β (by
    have := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map f'.hom
    exact (ConcreteCategory.congr_hom hP.w g).symm ▸ this)
  obtain ⟨t', ht', -⟩ := existsUnique_away_comp g (f ≫ l') hl
  have hts : t ≫ hP.desc l' t' ht'.symm = 𝟙 _ := (existsUnique_away_comp (f g) l' hl).unique
    (by rw [reassoc_of% ht, hP.inl_desc]) (Category.comp_id _)
  refine smooth_of_retract (f := f ≫ l') hts ?_
  rw [Category.assoc, ht, hP.w]
  exact (RingHom.Smooth.holdsForLocalizationAway (Localization.Away g) g).comp hs

end Algebras

section Bundles

/-- A free extension is smooth. -/
theorem smooth_of_isFreeExtension {k : Type u} [Field k] {A B : CommAlgCat.{u} k} {j : A ⟶ B}
    {n : ℕ} {x : Fin n → B} (h : BunUnipotent.IsFreeExtension j x) : j.hom.toRingHom.Smooth :=
  have := h.smoothOfRelativeDimension
  HasRingHomProperty.Spec_iff.1
    (SmoothOfRelativeDimension.smooth n (Spec.map (CommRingCat.ofHom j.hom.toRingHom)))

variable {k : Type u} [Field k] {X P M : Over (Spec (.of k))} [GrpObj P] [GrpObj M] {π : P ⟶ M}
  [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {V : BunPoint X M} {b : BundlesOfType X π V}

/-- If one free atlas is smooth over the base, so is every other one. -/
theorem IsFreeAtlas.smooth_of_smooth (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b)
    {b' : BundlesOfType X π V} (hb' : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b')
    (hs : b'.hom.map.hom.toRingHom.Smooth) : b.hom.map.hom.toRingHom.Smooth := by
  obtain ⟨c, hc, n, x, hx⟩ := hb b'
  obtain ⟨c', -, n', x', hx'⟩ := hb' b
  let i : b'.right.algebra ⟶ c.pt.right.algebra := c.inl.right.map
  let j : b.right.algebra ⟶ c.pt.right.algebra := c.inr.right.map
  let i' : b.right.algebra ⟶ c'.pt.right.algebra := c'.inl.right.map
  obtain ⟨r, hr⟩ : ∃ r : c'.pt.right.algebra ⟶ b.right.algebra, i' ≫ r = 𝟙 _ :=
    ⟨_, (hx' b.right.algebra (𝟙 _) 0).choose_spec.1.1⟩
  obtain ⟨d, -, hd⟩ := BinaryCofan.IsColimit.desc' hc c'.inr c'.inl
  let d' : c.pt.right.algebra ⟶ c'.pt.right.algebra := d.right.map
  have hd' : j ≫ d' = i' := congrArg (fun z : b ⟶ c'.pt => z.right.map) hd
  let f : V.algebra ⟶ b.right.algebra := b.hom.map
  let f' : V.algebra ⟶ b'.right.algebra := b'.hom.map
  have hw : f ≫ j = f' ≫ i :=
    congrArg BunPoint.Hom.map ((StructuredArrow.w c.inr).trans (StructuredArrow.w c.inl).symm)
  exact smooth_of_retract (f := f) (i := j) (r := d' ≫ r) (by rw [← Category.assoc, hd', hr])
    (hw ▸ hs.comp (smooth_of_isFreeExtension (j := i) hx))

/-- A free atlas is smooth if there are smooth ones near every point of the base. -/
theorem IsFreeAtlas.smooth_of_forall (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b)
    (h : ∀ p : PrimeSpectrum V.algebra, ∃ g ∉ p.asIdeal, ∀ {V' : BunPoint X M} (m : V ⟶ V'),
      IsUnit (m.map.hom g) → ∃ b' : BundlesOfType X π V', b'.hom.map.hom.toRingHom.Smooth ∧
        IsFreeAtlas (BundlesOfType.toAlgebra X π V') b') :
    b.hom.map.hom.toRingHom.Smooth := by
  let f : V.algebra →+* b.right.algebra := b.hom.map.hom.toRingHom
  let T : Set V.algebra := {g | ∀ {V' : BunPoint X M} (m : V ⟶ V'), IsUnit (m.map.hom g) →
    ∃ b' : BundlesOfType X π V', b'.hom.map.hom.toRingHom.Smooth ∧
      IsFreeAtlas (BundlesOfType.toAlgebra X π V') b'}
  refine RingHom.Smooth.ofLocalizationSpanTarget f (f '' T) ?_ ?_
  · by_contra hT
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hT
    obtain ⟨g, hg, h'⟩ := h (PrimeSpectrum.comap f ⟨Q, hQ.isPrime⟩)
    exact hg (hle (Ideal.subset_span ⟨g, h', rfl⟩))
  · rintro ⟨_, g, hg, rfl⟩
    let l := CommAlgCat.ofHom (IsScalarTower.toAlgHom k V.algebra (Localization.Away g))
    let m : V ⟶ ⟨_, V.torsor.pullback (X ◁ (algSpec (.of k)).map l.op)⟩ := ⟨l, .ofPullback _ _⟩
    obtain ⟨b', hs, hb'⟩ := hg m (IsLocalization.Away.algebraMap_isUnit g)
    obtain ⟨b₁, β, hP, hb₁⟩ := hb.exists_baseChange m
    exact smooth_away_of_isPushout g hP (hb₁.smooth_of_smooth hb' hs)

end Bundles

/-- **Free atlases are smooth** over a family of bundles for a Levi subgroup. -/
theorem IsFreeAtlas.smooth_levi {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {Y : Type u}
    [AddCommGroup Y] {φ : H →ₐc[k] AddMonoidAlgebra k Y} {l : Y →+ ℤ}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {V : BunPoint X (leviGroup (innerAction φ) l)}
    {b : BundlesOfType X (parabolicToLevi (innerAction φ) l) V}
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (parabolicToLevi (innerAction φ) l) V) b) :
    b.hom.map.hom.toRingHom.Smooth := by
  obtain ⟨𝒞⟩ := nonempty_twistedCoordinates φ l
  have := 𝒞.finite
  have := Fintype.ofFinite 𝒞.Level
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  refine hb.smooth_of_forall fun p => ?_
  obtain ⟨T₀, ⟨h₀⟩⟩ := (restriction C V).family.exists_hom
    (IsScalarTower.toAlgHom k V.algebra p.asIdeal.ResidueField)
  obtain ⟨g, hg, h⟩ := exists_forall_isFreeAtlas 𝒞 (restriction C V) h₀
  refine ⟨g, fun hp => hg (Ideal.algebraMap_residueField_eq_zero.2 hp), fun m hm => ?_⟩
  obtain ⟨b', x, hx, hb'⟩ := h m hm
  exact ⟨b', smooth_of_isFreeExtension hx, hb'⟩

end MainEquivalence

end
