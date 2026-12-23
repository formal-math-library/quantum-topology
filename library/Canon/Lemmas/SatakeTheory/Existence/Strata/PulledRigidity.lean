import Canon.Lemmas.SatakeTheory.Existence.Strata.OfColours
import Canon.Lemmas.SatakeTheory.Existence.Strata.SplitRigidity

/-!
# Rigidity pulled back along functors

Let exact functors between triangulated categories over the tuples of colours commute with
restrictions.  Suppose that every object has a morphism that splits on strata and after which all
morphisms killed by the functors vanish.  The preimages of rigid classes of objects are then rigid.

## Main results

* `SatakeTheory.HasColourStrata.isRigid_inverseImage`
-/

universe v v' u u' w

open CategoryTheory Limits Pretriangulated InfinityCat LanglandsStatement

namespace SatakeTheory.HasColourStrata

variable {𝒯 : FactorisationOperad.{w} → Type u} [∀ X, Category.{v} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {𝒯' : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯' X)]
  [∀ X, HasZeroObject (𝒯' X)] [∀ X, HasShift (𝒯' X) ℤ] [∀ X, Preadditive (𝒯' X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯' X) n).Additive] [∀ X, Pretriangulated (𝒯' X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} (h : HasColourStrata T)
  {T' : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯' X ⥤ 𝒯' Y} (h' : HasColourStrata T')

/-- Strata have no closed parts. -/
theorem notMem_closed {U : FactorisationOperad.{w}} (hU : ∃ c, IsSeparateAt U c) (e : Σ Y, U ⟶ Y) :
    e ∉ h.stratification.closed U := fun he => by
  obtain ⟨c, hc, hcl⟩ := hU
  obtain ⟨a, i, j, hij, hne, -⟩ := (exists_diagonals U).choose_spec.1 e he
  obtain rfl := hc a
  rw [hcl] at hij
  exact hne hij

/-- **Rigidity is pulled back** along exact functors that detect morphisms up to those that split on
strata. -/
theorem isRigid_inverseImage {E : ∀ X, 𝒯 X ⥤ 𝒯' X} (hE : ∀ X, IsExactFunctor (E X))
    (hT : ∀ {X Y : FactorisationOperad.{w}} (f : X ⟶ Y), IsUnaryMap f →
      Nonempty (T f ⋙ E Y ≅ E X ⋙ T' f))
    (hη : ∀ {X} (N : 𝒯 X), ∃ (N' : 𝒯 X) (η : N ⟶ N'), h.stratification.SplitsOnStrata η ∧
      ∀ {J : 𝒯 X} (φ : J ⟶ N), (E X).map φ = 0 → φ ≫ η = 0)
    {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯' X)} [∀ X, (𝒥 X).IsClosedUnderIsomorphisms]
    (h𝒩 : h'.stratification.IsClosedOnStrata 𝒩) (hr : h'.stratification.IsRigid 𝒥 𝒩) :
    h.stratification.IsRigid (fun X => (𝒥 X).inverseImage (E X))
      fun X => (𝒩 X).inverseImage (E X) := by
  have hiso : ∀ {X} {N N' : 𝒯' X}, (N ≅ N') → 𝒩 X N → 𝒩 X N' := fun i hN =>
    h𝒩 hN fun r _ _ => .inl ⟨(T' r).mapIso i.symm⟩
  refine .of_splitsOnStrata (fun {X N N'} hN hr => h𝒩 hN fun {U} r hr' hU => ?_)
    (fun {X Y} f hf J hJ => ?_) (fun {X Y} f hf N hN => ?_) (fun {X} N hN => ?_)
    (fun {X} N hN => (hη N).imp fun N' ⟨η, hs, hη⟩ => ⟨η, hs, fun {J} hJ φ hφ => hη φ ?_⟩)
    fun {U} hU {J N} hJ hN φ => ?_
  · obtain ⟨i⟩ := hT r hr'
    exact (hr r hr' hU).imp (fun ⟨j⟩ => ⟨(i.app N').symm ≪≫ (E U).mapIso j ≪≫ i.app N⟩) fun h =>
      ((hE U).isZero h).of_iso (i.app N').symm
  · obtain ⟨i⟩ := hT f hf
    exact (𝒥 Y).prop_of_iso (i.app J).symm (hr.source f hf _ hJ)
  · obtain ⟨i⟩ := hT f hf
    exact hiso (i.app N).symm (hr.target f hf _ hN)
  · obtain ⟨i⟩ := (hE X).nonempty_negShiftIso N
    exact hiso i.symm (hr.shift _ hN)
  · obtain ⟨i⟩ := (hE U).nonempty_negShiftIso N
    obtain ⟨N', η, hs, hη⟩ := hη (N⟦(-1 : ℤ)⟧)
    have := (h.stratification.isClosedRestriction_id U).isSplitMono
      (fun r hr _ => .inl ⟨r, hr, ⟨Functor.leftUnitor _⟩⟩)
      (fun e he => (h.notMem_closed hU e he).elim) hs
    refine (cancel_mono η).1 ((hη φ ?_).trans zero_comp.symm)
    exact (cancel_mono i.hom).1 ((hr.eq_zero_of_isStratum hU hJ hN _).trans zero_comp.symm)
  · refine hr.eq_zero_of_toOpen hJ hN _ fun a => ?_
    obtain ⟨i⟩ := hT _ (h.stratification.restriction_toOpen a)
    have hn : (E _).map ((T _).map φ) ≫ i.hom.app N = i.hom.app J ≫ (T' _).map ((E X).map φ) :=
      i.hom.naturality φ
    rw [show (T _).map φ = 0 from hφ a, (hE _).map_zero, zero_comp] at hn
    exact (cancel_epi (i.hom.app J)).1 (hn.symm.trans comp_zero.symm)

end SatakeTheory.HasColourStrata
