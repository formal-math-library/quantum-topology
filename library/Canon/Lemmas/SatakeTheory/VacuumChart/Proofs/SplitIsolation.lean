import Canon.Lemmas.DerivedGeometry.Covectors.Extension
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bun
import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterSlice
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.OriginCovector

/-!
# Split vacuum covectors are isolated

On the vacuum chart, let the vacuum covectors over the constants in a class of covectors be split.
If such a covector vanishes on the coordinates of a dual frame, then it is at the origin and has no
coordinates but those of the vacuum.

## Main result

* `SatakeTheory.CoarseFunctor.isolates_of_isSplitAt`
-/

noncomputable section

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FamilyAlong)
open LanglandsStatement.BunUnipotentPoint (IsTorusSection ofField)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open SatakeTheory.MainEquivalence (IsSplitAt)

universe u

namespace SatakeTheory.CoarseFunctor

attribute [local instance]
  LanglandsStatement.BunUnipotentPoint.IsTorusSection.finitePresentation_torus

/-- **Split vacuum covectors are isolated.** If the covectors over the constants in a class are
split where they are vacuum covectors, then those that vanish on the coordinates of a dual frame are
at the origin. -/
theorem isolates_of_isSplitAt
    {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : IsReductive k H)
    {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {F : SchemeTorsor P.toBorelTorus.torusGroup X}
    {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    {V : ModuleCat.{u} k} [Module.Invertible k V]
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
      (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
        (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F))) {D : TwoChartCover X.hom}
    {E₀ : SchemeTorsor P.toBorelTorus.borelGroup
      (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))} {u₀ : E₀.tot ⟶ F.tot}
    {hu₀ : InducesTorusTorsor (fst X _) E₀ F u₀}
    {G₀ : SchemeTorsor P.toBorelTorus.ambientGroup
      (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))}
    {w₀ : E₀.tot ⟶ G₀.tot} {hw₀ : InducesGroupTorsor (𝟙 _) E₀ G₀ w₀}
    {s₀ : (ofField hu₀ hw₀).torusTorsor.tot ⟶ E₀.tot} (hs₀ : IsTorusSection s₀)
    (A₀ : Restriction (H := H) D ⟨.of k k, G₀⟩)
    (B₀ : Restriction (H := AddMonoidAlgebra k Λ) D ⟨.of k k, (ofField hu₀ hw₀).torusTorsor⟩)
    {r₀ : FamilyAlong P.torus A₀.family B₀.family}
    (hr₀ : IsRealisationAlong A₀.map₀ A₀.map₁ B₀.map₀ B₀.map₁ hs₀.toGroup r₀)
    {r : ℕ} {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
    (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    {a₀ : BunUnipotentPoint P.toBorelTorus X F} {n : ℕ} {S : SliceChart (squareRootGerbe L)
      ((rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a₀) n}
    (h₁ : ∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f f' : a₀ ⟶ y),
      (∀ j, ((squareRootGerbe L).p.map (S.slice ≫ (rootSection _ i).map f')).hom
        (S.coordinates.coord j) = 0) →
      ∀ j, ((squareRootGerbe L).p.map (S.slice ≫ (rootSection _ i).map f)).hom
        (S.coordinates.coord j) = 0)
    {A : Restriction (H := H) D S.point.point} {f₀ : a₀ ⟶ ofField hu₀ hw₀}
    (hf₀ : ∀ j, ((squareRootGerbe L).p.map (S.slice ≫ (rootSection _ i).map f₀)).hom
      (S.coordinates.coord j) = 0)
    {κ : Fin n → A₀.family.P.rows fun i j ↦ antipode k (d j i)}
    (hκ : AreRowsAt hd S.coordinates (A.hom A₀ (S.slice ≫ (rootSection _ i).map f₀).point) κ)
    {χ : Fin n → Λ} (hχ : ∀ j, κ j ∈ weightRows r₀.hom _ (χ j)) {deg : Λ →+ ℤ}
    (hdeg : ∀ α ∈ P.simpleRoots, deg α = 2) (hw : ∀ j, 2 * S.weight j = -deg (χ j))
    {θ : (A₀.family.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k}
    (hθ : ∀ x, θ (A₀.family.cech _ 0 x) = 0)
    (h₀ : ∀ ψ, -ψ ∉ P.simpleRoots → ∀ v ∈ weightRows r₀.hom _ ψ, θ v = 0) {I : Finset (Fin n)}
    (hI : ∀ m ≤ 0, ∀ x, A₀.family.cech _ 0 x = 0 → A₀.family.ι₀.mapRows x.1 ∈
      ⨆ (ψ : Λ) (_ : deg ψ = 2 * (m - 1)), weightRows r₀.hom _ ψ →
        (∀ j ∈ I, S.weight j = m → θ ((adjointDerivation A₀.family.P hd
          (A₀.family.ι₀.mapRows x.1)).2.mapRows (κ j)) = 0) → x = 0)
    {Q : ∀ ⦃y : (squareRootGerbe L).obj⦄, Covector y → Prop}
    (hQ : ∀ ⦃x y : (squareRootGerbe L).obj⦄ (m : x ⟶ y) (ξ : Covector x) (ζ : Covector y), IsIso m →
      ξ.IsExtension m ζ → Q ζ → Q ξ)
    (hQ₁ : ∀ ⦃y : (squareRootGerbe L).obj⦄ (ζ : Covector y), Q ζ →
      ∀ {z : BunUnipotentPoint P.toBorelTorus X F} (f : a₀ ⟶ z) (m : (rootSection _ i).obj z ⟶ y),
        IsIso m → (∀ l, 0 < S.weight l → ζ.coordinates S.coordinates
          (S.slice ≫ (rootSection _ i).map f ≫ m) l = algebraMap k _ (θ (κ l))) → IsSplitAt ζ i m)
    {y : (squareRootGerbe L).obj}
    (hy : Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj y))) {ζ : Covector y}
    (hζ : Q ζ) : S.Isolates (fun l ↦ θ (κ l)) I ζ := by
  have := S.smooth
  let Y := squareRootGerbe L
  let Ψ := rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i
  let g₀ := S.slice ≫ Ψ.map f₀
  intro g hg hpos hIg
  have hY {a b c : Y.obj} (p : a ⟶ b) (q : b ⟶ c) (r) :
      (Y.p.map (p ≫ q)).hom r = (Y.p.map q).hom ((Y.p.map p).hom r) :=
    congrArg (fun h ↦ h.hom r) (Y.p.map_comp p q)
  have hΨ {x y : BunUnipotentPoint P.toBorelTorus X F} (f : x ⟶ y) :
      Y.p.map (Ψ.map f) = (bunUnipotentStack P.toBorelTorus X F).p.map f := f.group_map
  have hg₀ {z} (β : ofField hu₀ hw₀ ⟶ z) : S.slice ≫ Ψ.map (f₀ ≫ β) = g₀ ≫ Ψ.map β :=
    (congrArg _ (Ψ.map_comp f₀ β)).trans (Category.assoc _ _ _).symm
  have hiso {x x' : Y.obj} (m : x ⟶ x') (hm : IsIso (Y.p.map m)) : IsIso m := by
    have := Y.isStronglyCocartesian m
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso Y.p (Y.p.map m) m
  -- the point of the covector is a bundle on the affine space
  have hσ : Function.Surjective (Y.p.map S.slice).hom := fun r ↦ by
    obtain ⟨p, rfl⟩ := S.bijective_aeval.2 r
    exact ⟨_, MvPolynomial.comp_aeval_apply (fun i : {i // 0 < S.weight i} ↦ S.coordinates.coord i)
      (Y.p.map S.slice).hom p⟩
  have hker : RingHom.ker (Y.p.map S.slice).hom ≤ RingHom.ker (Y.p.map g).hom := by
    rw [S.ker_slice, Ideal.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact hg l hl
  obtain ⟨t, -, ht⟩ := Y.exists_factor S.slice g
    (CommAlgCat.ofHom (AlgHom.liftOfSurjective (Y.p.map S.slice).hom hσ (Y.p.map g).hom hker))
    (CommAlgCat.hom_ext (AlgHom.ext fun r ↦ (AlgHom.liftOfSurjective_apply _ hσ _ hker r).symm))
  obtain ⟨z, f, e, hf⟩ := (bunUnipotentStack P.toBorelTorus X F).exists_lift_iso a₀ (Y.p.map t)
  obtain ⟨m, hm, rfl⟩ := Y.exists_factor (Ψ.map f) t e.inv
    ((Iso.eq_comp_inv e).2 (hf.symm.trans (hΨ f).symm))
  obtain ⟨-, -, -, s, -, -, -, hs, -⟩ := hQ₁ ζ hζ f m (hiso m (hm ▸ (inferInstance : IsIso e.inv)))
    fun l hl ↦ ht.symm ▸ hpos l hl
  -- the bundle is split, hence the fixed one
  obtain ⟨β, -⟩ := hs₀.exists_hom hG hs (CommAlgCat.ofHom (Algebra.ofId k z.borel.algebra))
  have hβ (j) : (Y.p.map (S.slice ≫ Ψ.map (f₀ ≫ β))).hom (S.coordinates.coord j) = 0 :=
    (congrArg (fun h ↦ (Y.p.map h).hom _) (hg₀ β)).trans ((hY _ _ _).trans
      ((congrArg (Y.p.map (Ψ.map β)).hom (hf₀ j)).trans (map_zero _)))
  have hfβ : Y.p.map (Ψ.map f) = Y.p.map (Ψ.map (f₀ ≫ β)) := by
    refine CommAlgCat.hom_ext ((AlgHom.cancel_right S.bijective_aeval.2).1
      (MvPolynomial.algHom_ext fun j ↦ ?_))
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact (hY _ _ _).symm.trans ((h₁ f _ hβ j).trans ((hY _ _ _).symm.trans (hβ j)).symm)
  obtain ⟨β', -, rfl⟩ := (bunUnipotentStack P.toBorelTorus X F).exists_factor f₀ f
    ((bunUnipotentStack P.toBorelTorus X F).p.map β)
    ((hΨ f).symm.trans (hfβ.trans ((hΨ _).trans (Functor.map_comp _ _ _))))
  let m₀ : Ψ.obj (ofField hu₀ hw₀) ⟶ y := Ψ.map β' ≫ m
  obtain rfl : g₀ ≫ m₀ = g := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ m) (hg₀ β').symm).trans ((Category.assoc _ _ _).trans ht))
  have hm₀ : Function.Bijective (Y.p.map m₀).hom := by
    have e : ((Y.p.map m₀).hom : k → Y.p.obj y) = algebraMap k (Y.p.obj y) :=
      funext (Y.p.map m₀).hom.commutes
    rwa [← e] at hy
  have := hiso m₀ ((ConcreteCategory.isIso_iff_bijective _).2 hm₀)
  -- the covector there
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Covector (Ψ.obj (ofField hu₀ hw₀)), ξ.IsExtension m₀ ζ := by
    obtain ⟨ξ, hξ, hξ'⟩ := Covector.exists_extensions S.coordinates S.hasInfinitesimalLifting
      (fun b ↦ by
        obtain ⟨v, p, q, h, -⟩ := exists_coproduct_squareRootGerbe_bunStack L S.point b
        exact ⟨v, p, q, fun _ f g ↦ h f g⟩)
      ((RingEquiv.ofBijective (algebraMap k _) hy).symm.toMulEquiv.isField (Field.toIsField k))
      (g₀ ≫ m₀) ζ
    have := hξ' (inv m₀) m₀
    rw [IsIso.inv_hom_id, hξ] at this
    exact ⟨_, this⟩
  have hc (l) : ζ.coordinates S.coordinates (g₀ ≫ m₀) l =
      (Y.p.map m₀).hom (ξ.coordinates S.coordinates g₀ l) := hξ g₀ _ _ fun a ↦ hY _ _ _
  have hc₁ (l) (hl : 0 < S.weight l) : ξ.coordinates S.coordinates g₀ l = θ (κ l) :=
    hm₀.1 ((hc l).symm.trans ((hpos l hl).trans ((Y.p.map m₀).hom.commutes _).symm))
  have hsplit : IsSplitAt ξ i (𝟙 (Ψ.obj (ofField hu₀ hw₀))) :=
    hQ₁ ξ (hQ m₀ ξ ζ this hξ hζ) f₀ (𝟙 _) inferInstance fun l hl ↦
      (congrArg (fun h ↦ ξ.coordinates S.coordinates (S.slice ≫ h) l)
        (Category.comp_id (Ψ.map f₀))).trans (hc₁ l hl)
  refine fun l ↦ ⟨(hY _ _ _).trans ((congrArg (Y.p.map m₀).hom (hf₀ l)).trans (map_zero _)),
    fun hl ↦ (hc l).trans ((congrArg (Y.p.map m₀).hom ?_).trans (map_zero _))⟩
  refine coordinates_eq_zero_of_isSplitAt hG i hs₀ A₀ B₀ hr₀ hd (g := g₀) hf₀ hκ hχ hdeg hw hθ h₀
    (I := I.filter (S.weight · ≤ 0)) (fun m hm x hx hx' h ↦ hI m hm x hx hx' fun j hj hjm ↦
      h j (Finset.mem_filter.2 ⟨hj, hjm.trans_le hm⟩) hjm) hsplit hc₁ (fun j hj ↦ ?_) l hl
  obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
  exact hm₀.1 ((hc j).symm.trans ((hIg j hj hj').trans (map_zero _).symm))

end SatakeTheory.CoarseFunctor

end
