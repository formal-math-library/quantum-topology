import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorFunctors
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.FieldPoints.FieldRetracts
import Canon.Lemmas.MainEquivalence.Kunneth.ExteriorCentre

/-!
# The centre and values of one factor of a product

Let a group be a product.  The exterior product of a half-twisted crystal for the first factor with
the vacuum object of the second is the value of the left adjoint of the coefficient `κ₁`.  So a
value of the first factor gives one of the product, at the inverse image.  Endomorphisms of the
identity that `κ₁` respects act on it as on the value.  Those that `κ₂` respects do not kill it if
they do not kill the vacuum object of the second factor.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.app_comp_map`: sections.
* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.exists_value`: values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsTheory LanglandsSpectral HopfAlgebra SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Maps out of the structure sheaf of the point** have a retraction if they are not zero. -/
theorem exists_retraction_unitObject {V : StableHomotopy (isStableCategory_qcoh (point k))}
    {f : unitObject (point k) ⟶ V} (hf : f ≠ 0) : ∃ r, f ≫ r = 𝟙 _ := by
  have := quasicategory_dgAlgebra k
  obtain ⟨_, rfl, hs, ⟨ρ, hρ⟩, hc, hgen, hO⟩ :=
    exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
  have : Limits.HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (point k))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (point k))) := hs
  exact exists_retraction_of_generator (C := StableHomotopy (isStableCategory_qcoh (point k))) hρ
    hgen hO hc hf

end SatakeTheory.MainEquivalence

namespace SatakeTheory.MainEquivalence.LanglandsDatum

/-- The left adjoint of a Langlands functor commutes with shifts. -/
theorem nonempty_shift_iso {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
    [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (D : LanglandsDatum X P Pd)
    (N : D.Sheaves) (m : ℤ) : Nonempty (D.e.obj (N⟦m⟧) ≅ (D.e.obj N)⟦m⟧) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  let : D.e.CommShift ℤ := D.adj.leftAdjointCommShift ℤ
  exact ⟨(D.e.commShiftIso m).app N⟩

end SatakeTheory.MainEquivalence.LanglandsDatum

namespace SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing Hd₁] [HopfAlgebra k Hd₁] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [CommRing Hd₂]
  [HopfAlgebra k Hd₂] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {π₁ : Hd₁ →ₐc[k] Hd} {π₂ : Hd₂ →ₐc[k] Hd} {D : LanglandsDatum X P Pd}
  {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂} (F : FactorFunctors π₁ π₂ D D₁ D₂)

/-- **Exterior products of sheaves with the vacuum object** are the values at inverse images. -/
theorem nonempty_comp_iso : Nonempty (D₁.e ⋙ F.l ≅ hoPull (localSystemsMap X F.q₁) ⋙ D.e) :=
  ⟨(D₁.adj.comp F.adj).leftAdjointUniq ((F.adj₁.comp D.adj).ofNatIsoRight F.iso₁.symm)⟩

section Centre

variable {t : CatCenter D.Crystals} {t₁ : CatCenter D₁.Crystals}
  (h : ∀ M, F.κ₁.map (t.app M) = t₁.app (F.κ₁.obj M))

include h

/-- Endomorphisms of the identity that the coefficient respects act on exterior products. -/
theorem map_app (M : D₁.Crystals) : F.l.map (t₁.app M) = t.app (F.l.obj M) :=
  _root_.MainEquivalence.leftAdjoint_map_app F.adj h M

/-- Endomorphisms of the identity that the coefficient respects act on sections of inverse images as
on sections of the first factor. -/
theorem app_comp_map [F.κ₁.Linear k] {M N : D₁.Sheaves} {s : M ⟶ N} {c : k}
    (hs : t₁.app _ ≫ D₁.e.map s = c • D₁.e.map s) :
    t.app _ ≫ D.e.map ((hoPull (localSystemsMap X F.q₁)).map s) =
      c • D.e.map ((hoPull (localSystemsMap X F.q₁)).map s) := by
  obtain ⟨φ⟩ := F.nonempty_comp_iso
  exact _root_.MainEquivalence.app_comp_eq_smul_of_iso (φ.app M) (φ.app N) (φ.hom.naturality s)
    (_root_.MainEquivalence.app_comp_leftAdjoint_map F.adj h hs)

end Centre

variable [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  (hGd₁ : IsReductive k Hd₁) (hGd₂ : IsReductive k Hd₂)

include hGd₁ hGd₂

/-- **Exterior products of values with the vacuum object.**  A value `x ≠ 0` of the first factor
gives a value `w` at the inverse image.  Endomorphisms of the identity that `κ₁` respects act on `w`
as on `x`, and those that `κ₂` respects do not kill `w` if they do not kill the vacuum object of the
second factor. -/
theorem exists_value [F.κ₁.Linear k] {N : D₁.Sheaves} {m : ℤ} {x : D₁.Value N m} (hx : x ≠ 0) :
    ∃ w : D.Value ((hoPull (localSystemsMap X F.q₁)).obj N) m,
      (∀ (t : CatCenter D.Crystals) (t₁ : CatCenter D₁.Crystals),
        (∀ M, F.κ₁.map (t.app M) = t₁.app (F.κ₁.obj M)) → ∀ c : k, t₁.app D₁.vacuum ≫ x = c • x →
          t.app D.vacuum ≫ w = c • w) ∧
      ∀ (t : CatCenter D.Crystals) (t₂ : CatCenter D₂.Crystals),
        (∀ M, F.κ₂.map (t.app M) = t₂.app (F.κ₂.obj M)) → t₂.app D₂.vacuum ≠ 0 →
          t.app D.vacuum ≫ w ≠ 0 := by
  obtain ⟨φ⟩ := F.nonempty_comp_iso
  let p := hoPull (localSystemsMap X F.q₁)
  obtain ⟨e₁⟩ : Nonempty (D₁.e.obj (N⟦m⟧) ≅ (D₁.e.obj N)⟦m⟧) := D₁.nonempty_shift_iso N m
  obtain ⟨e⟩ := D.nonempty_shift_iso (p.obj N) m
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh D₁.LS) (hD := isStableCategory_qcoh D.LS)
    (preservesSmallColimits_underlyingPullback_field (localSystemsMap X F.q₁))
  let e' : p.obj (N⟦m⟧) ≅ (p.obj N)⟦m⟧ := (p.commShiftIso m).app N
  let a : F.l.obj D₁.vacuum ≅ D.vacuum :=
    φ.app D₁.unit ≪≫ eqToIso (congrArg D.e.obj (hoPull_obj_unitObject _))
  let b : F.l.obj (D₁.e.obj (N⟦m⟧)) ≅ (D.e.obj (p.obj N))⟦m⟧ := φ.app _ ≪≫ D.e.mapIso e' ≪≫ e
  let x' : D₁.vacuum ⟶ D₁.e.obj (N⟦m⟧) := x ≫ e₁.inv
  have hw : F.l.map x' ≫ b.hom = a.hom ≫ a.inv ≫ F.l.map x' ≫ b.hom :=
    (Iso.hom_inv_id_assoc _ _).symm
  refine ⟨a.inv ≫ F.l.map x' ≫ b.hom, fun t t₁ h c hc => ?_, fun t t₂ h ht h₀ => ?_⟩
  · refine _root_.MainEquivalence.app_comp_eq_smul_of_iso a b hw
      (_root_.MainEquivalence.app_comp_leftAdjoint_map F.adj h ?_)
    rw [← Category.assoc, hc, Linear.smul_comp]
  · obtain ⟨Γ, ⟨a₁⟩, ⟨i⟩⟩ := exists_coefficient_iso hGd₁ D₁
    obtain ⟨z⟩ := nonempty_iso_vacuum hGd₂ D₂ F.adjW
    let v := (a₁.comp D₁.adj).ofNatIsoRight i.symm
    have := v.isRightAdjoint
    have := F.adj.isLeftAdjoint
    have := F.adjW.isLeftAdjoint
    let j : (hoPull (toPoint D₁.LS) ⋙ D₁.e).obj (unitObject (point k)) ≅ D₁.vacuum :=
      eqToIso (congrArg D₁.e.obj (hoPull_obj_unitObject _))
    have hy : v.homEquiv _ _ (j.hom ≫ x') ≠ 0 := fun h => hx <| by
      have h' : j.hom ≫ x' = 0 := (v.homEquiv _ _).injective (by
        rw [h, v.homEquiv_unit, Functor.map_zero, Limits.comp_zero])
      rw [← cancel_mono e₁.inv, ← cancel_epi j.hom, h', Limits.zero_comp, Limits.comp_zero]
    obtain ⟨r, hr⟩ := exists_retraction_unitObject hy
    let u : unitObject (point k) ⟶ D₁.coefficient.obj D₁.vacuum :=
      v.unit.app _ ≫ D₁.coefficient.map j.hom
    refine _root_.MainEquivalence.app_comp_map_ne_zero F.iso h (fun hO => ht ?_) (u := u) (x := x')
      (r := r) ?_ ?_
    · have hz : t₂.app _ ≫ z.hom = z.hom ≫ t₂.app _ := (t₂.naturality z.hom).symm
      rw [← cancel_epi z.hom, ← hz, hO, Limits.zero_comp, Limits.comp_zero]
    · refine Eq.trans ?_ hr
      rw [v.homEquiv_unit, Category.assoc, D₁.coefficient.map_comp j.hom x', Category.assoc]
      exact Category.assoc _ _ _
    · have ha : t.app _ ≫ a.hom = a.hom ≫ t.app _ := (t.naturality a.hom).symm
      rw [← cancel_mono b.hom, Category.assoc, hw, reassoc_of% ha, h₀, Limits.comp_zero,
        Limits.zero_comp]

end SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors

end
