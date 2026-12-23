import Canon.Lemmas.MainEquivalence.Centre.Proofs.CentreShift
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FixedValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.IsogenyComparison
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ValueCount
import Canon.Lemmas.MainEquivalence.Isogeny.PushedMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PrestackMaps

/-!
# Values along an isogeny

Let `G₁ → G₂` be an isogeny of reductive groups, and `r` the map from the local systems of the dual
group of `G₂` to those of the dual group of `G₁`.  For compatible Langlands functors the values of
`G₁` at the direct image of a sheaf `W` along `r` map to the values of `G₂` at `W`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isogenyValues`: the map of values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement DerivedGeometry.Prestack
  HopfAlgebra SatakeTheory.CoarseFunctor
open InfinityCat (AreNaturallyEquivalentOver)
open _root_.MainEquivalence (IsIsogeny isogenyPullback representationRestriction)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section ComesFrom

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {D : LanglandsDatum X P Pd}

/-- Values that come from a composite. -/
theorem LanglandsDatum.comesFrom_comp_iff {Y T : Prestack k} {p : D.LS ⟶ T} {q : T ⟶ Y}
    {W : D.Sheaves} {i : ℤ} {x : D.Value W i} : LanglandsDatum.ComesFrom (p ≫ q) x ↔
      ∃ (N : StableHomotopy (isStableCategory_qcoh Y))
        (x' : D.Value ((hoPull p).obj ((hoPull q).obj N)) i)
        (t : (hoPull p).obj ((hoPull q).obj N) ⟶ W), x = x' ≫ (D.e.map t)⟦i⟧' := by
  refine exists_congr fun N => ?_
  rw [show (hoPull (p ≫ q)).obj N = (hoPull p).obj ((hoPull q).obj N) from
    (Functor.congr_obj (CoarseFunctor.hoPull_comp rfl) N).symm]

end ComesFrom

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [Algebra.FiniteType k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}

/-- **Values along an isogeny** whose kernel fixes the values at `N`.  Let `N` be the direct image
of `W`, and let the maps to `N` from the vacuum object that are zero at `W` be zero in the inverse
images.  Then there is an injective map to the values at `W`.  It keeps whether a value comes from
an inverse image, and reflects it if the vacuum object has no maps to the translates of such
images. -/
theorem exists_isogenyValues (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂)
    {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f) {φd : Hd₁ →ₐc[k] Hd₂}
    (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (D₁ : LanglandsDatum X P₁ Pd₁) (D₂ : LanglandsDatum X P₂ Pd₂) (hθ : D₁.θ = D₂.θ)
    {r : D₂.BG ⟶ D₁.BG} (hr : IsInducedClassifyingMap φd D₂.η D₁.η r)
    (hS : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) D₁.S
      (representationRestriction X r ≫ D₂.S ≫ isogenyPullback (h.detTransfer h₁ h₂) X))
    (hj : SchemeTorsor.IsCentralPoint (kernelInclusion P₁ f)) {N : D₁.Sheaves} {W : D₂.Sheaves}
    {v : (hoPull (localSystemsMap X r)).obj N ⟶ W}
    (hv : ∀ V, Function.Bijective fun a : V ⟶ N => (hoPull (localSystemsMap X r)).map a ≫ v)
    (h₀ : ∀ {g : D₂.Crystals ⥤ D₁.Crystals} (s : D₁.e ⟶ hoPull (localSystemsMap X r) ⋙ D₂.e ⋙ g),
      (∀ E, g.IsUniversalArrowTo (s.app E)) → ∀ (j : ℤ) (x : D₁.vacuum⟦j⟧ ⟶ D₁.e.obj N),
        x ≫ s.app N ≫ g.map (D₂.e.map v) = 0 → x ≫ s.app N = 0)
    (hN : ∀ m, D₁.fixedValues hj N m = ⊤) :
    ∃ ρ : ∀ m, D₁.Value N m →ₗ[k] D₂.Value W m, (∀ m, Function.Injective (ρ m)) ∧
      ∀ {Y : Prestack k} (q : D₁.LS ⟶ Y), (∀ m x, LanglandsDatum.ComesFrom q x →
          LanglandsDatum.ComesFrom (localSystemsMap X r ≫ q) (ρ m x)) ∧
        ((∀ (ξ : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range))) X),
          (∀ s : X ⟶ ξ.tot, s ≫ ξ.proj ≠ 𝟙 X) → ∀ e' E (j : ℤ)
          (g : D₁.vacuum⟦j⟧ ⟶ (translation hj ξ e').obj (D₁.e.obj ((hoPull q).obj E))), g = 0) →
        ∀ m x, LanglandsDatum.ComesFrom (localSystemsMap X r ≫ q) (ρ m x) →
          LanglandsDatum.ComesFrom q x) := by
  obtain ⟨e, s, t, hs, hst, hH⟩ := exists_isogenyComparison h₁ h₂ hd₁ hd₂ hdual₂ h hd D₁ D₂ hθ hr
    hS hj
  have := h.finite_quotient
  have := finite_points (k := k) (Λ₁ ⧸ f.range)
  let i : (hoPull (localSystemsMap X r)).obj D₁.unit ≅ D₂.unit := eqToIso (hoPull_obj_unitObject _)
  have hρ := shift_map_centralAction hj fun z => bunCentre_mem_lineStabiliser hj z D₁.isDetLine
  have hx {m : ℤ} (x : D₁.Value N m) : x ∈ D₁.fixedValues hj N m := hN m ▸ Submodule.mem_top
  refine ⟨fun m => pushMap k hs i v m, fun m => (injective_iff_map_eq_zero _).2 fun x h =>
    eq_zero_of_pushMap hs i hρ hst (h₀ s hs (-m)) (hx x) h, fun q => ⟨fun m x hq => ?_,
    fun hq m x h => ?_⟩⟩
  · obtain ⟨E, x, a, rfl⟩ := hq
    exact LanglandsDatum.comesFrom_comp_iff.2 ⟨E, _, _, pushMap_comp hs i v m x a⟩
  · obtain ⟨E, y, a, h⟩ := LanglandsDatum.comesFrom_comp_iff.1 h
    obtain ⟨a, rfl⟩ := (hv _).2 a
    obtain ⟨x', rfl⟩ := exists_eq_comp_of_pushMap hs i hρ hst (h₀ s hs (-m)) (hx x) (a := a)
      (hH _ _ fun ξ hξ e' g _ => hq ξ hξ e' E _ g) h
    exact ⟨E, x', a, rfl⟩

end SatakeTheory.MainEquivalence

end
