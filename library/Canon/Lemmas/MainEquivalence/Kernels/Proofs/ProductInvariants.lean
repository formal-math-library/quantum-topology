import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ChartImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ChartInvariants

/-!
# Universal invariant arrows of factors of an exterior product

Let `N` be an exterior product of a sheaf `y` on `W`, which is seen on a chart `U` of `W`, with a
sheaf `M` on `T`.  A finite group acts on `N`, on `M` and on a base `T₁ ⟶ T`.  If the restriction of
`N` to the base has a universal invariant arrow to an inverse image, then so does the restriction of
`M`, to the inverse image of a direct image along the chart.

## Main result

* `SatakeTheory.MainEquivalence.exists_isUniversalInvariant_exterior`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {U W T Z Y Y' : Prestack k} {z : U ⟶ W} {p : Z ⟶ W} {t : Z ⟶ T} (hZ : IsIso (prod.lift p t))
  {c : Y ⟶ U} (hc : IsPerfectCover c)
  (hU : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra U))
  {c' : Y' ⟶ T} (hc' : IsPerfectCover c') {T₁ Z₁ C₁ C₂ S₁ Z₂ : Prestack k} {g : T₁ ⟶ T}
  {G : Z₁ ⟶ Z} {t₁ : Z₁ ⟶ T₁} (hG : G ≫ t = t₁ ≫ g) {q : T₁ ⟶ S₁}
  (hq : IsUniversallyLeftAdjointable q) {Q : Z₁ ⟶ Z₂} (hQ : IsUniversallyLeftAdjointable Q)
  (hlQ : SSet.leftFibrations (Hom.points Q)) {s₂ : Z₂ ⟶ W} (hG' : G ≫ p = Q ≫ s₂) {p₂ : C₂ ⟶ U}
  {b : C₂ ⟶ S₁} {x₂ : C₂ ⟶ Z₂} (hp₂ : p₂ ≫ z = x₂ ≫ s₂)
  (hC₂ : IsPullback (Hom.points p₂) (Hom.points b) U.proj S₁.proj) {ρ : C₁ ⟶ C₂} {e : C₁ ⟶ T₁}
  {x : C₁ ⟶ Z₁} (hx : x ≫ t₁ = e)
  (hb : IsPullback (Hom.points ρ) (Hom.points e) (Hom.points b) (Hom.points q))
  (hx₂ : IsPullback (Hom.points x) (Hom.points ρ) (Hom.points Q) (Hom.points x₂))
  {H : Type*} [Group H] [Finite H] {s : H → (T ⟶ T)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
  {s₁ : H → (T₁ ⟶ T₁)} (hs₁ : ∀ σ τ, s₁ σ ≫ s₁ τ = s₁ (σ * τ)) (hg : ∀ σ, s₁ σ ≫ g = g ≫ s σ)
  (hsq : ∀ σ, s₁ σ ≫ q = q) {v : H → (Z ⟶ Z)} {hv : ∀ σ τ, v σ ≫ v τ = v (σ * τ)}
  (hvp : ∀ σ, v σ ≫ p = p) (hvt : ∀ σ, v σ ≫ t = t ≫ s σ) {v₁ : H → (Z₁ ⟶ Z₁)}
  (hv₁ : ∀ σ τ, v₁ σ ≫ v₁ τ = v₁ (σ * τ)) (hvG : ∀ σ, v₁ σ ≫ G = G ≫ v σ)
  (hvQ : ∀ σ, v₁ σ ≫ Q = Q) {r : H → (C₁ ⟶ C₁)} (hr : ∀ σ τ, r σ ≫ r τ = r (σ * τ))
  (hrx : ∀ σ, r σ ≫ x = x ≫ v₁ σ) (hre : ∀ σ, r σ ≫ e = e ≫ s₁ σ) (hρ : ∀ σ, r σ ≫ ρ = ρ)

include hZ hc hU hc' hG hq hQ hlQ hG' hp₂ hC₂ hx hb hx₂ hr hrx hre hρ

/-- **Universal invariant arrows of a factor of an exterior product**: `Z` is the product of `W` and
`T`, and `ε` makes `N` an exterior product of `y` with `M`. -/
theorem exists_isUniversalInvariant_exterior {y : sheafColours W} {E E' : sheafColours U}
    [ExactPairing E' E] (w : E ⟶ (colourPullback z).obj y) (M : ActedSheaf hs) (N : ActedSheaf hv)
    (hw : ∀ {d : prod W Y' ⟶ Z}, d ≫ p = prod.fst W Y' → d ≫ t = prod.snd W Y' ≫ c' →
      ∀ (V V' : sheafColours Y') [ExactPairing V' V] {F : sheafColours W}
        {a : (colourPullback (prod.fst W Y')).obj F ⟶
          (colourPullback d).obj N.obj ⊗ (colourPullback (prod.snd W Y')).obj V},
            IsDirectImage _ a → Function.Bijective fun φ : y ⟶ F => w ≫ (colourPullback z).map φ)
    {ε : ((ActedSheaf.ofBase hvp y).tensor (M.pullback hv t hvt)).obj ⟶ N.obj}
    (hε : ∀ A : sheafColours T, Function.Bijective fun φ : A ⟶ M.obj =>
      (colourPullback p).obj y ◁ (colourPullback t).map φ ≫ ε)
    (hε' : ∀ σ, (((ActedSheaf.ofBase hvp y).tensor (M.pullback hv t hvt)).move σ).hom ≫
      (colourPullback (v σ)).map ε = ε ≫ (N.move σ).hom) {Φ : sheafColours Z₂}
    {ν : (N.pullback hv₁ G hvG).obj ⟶ (colourPullback Q).obj Φ}
    (hν : IsUniversalInvariant (fun _ : Unit => (N.pullback hv₁ G hvG).toBase hvQ) fun _ => ν)
    {K : sheafColours S₁}
    {γ : (colourPullback b).obj K ⟶ (colourPullback p₂).obj E' ⊗ (colourPullback x₂).obj Φ}
    (hγ : IsDirectImage b γ) :
    ∃ μ : (M.pullback hs₁ g hg).obj ⟶ (colourPullback q).obj K,
      IsUniversalInvariant (fun _ : Unit => (M.pullback hs₁ g hg).toBase hsq) fun _ => μ := by
  obtain ⟨d, hd, hd', -⟩ := exists_coverMap hZ (𝟙 T)
  have hC : IsIso (prod.lift (prod.fst U T) (prod.snd U T)) := by
    rw [show prod.lift (prod.fst U T) (prod.snd U T) = 𝟙 _ from prod.hom_ext
      ((prod.lift_fst _ _).trans (Category.id_comp _).symm)
      ((prod.lift_snd _ _).trans (Category.id_comp _).symm)]
    infer_instance
  have hp : prod.fst U T ≫ z = (prod.map z (𝟙 T) ≫ d) ≫ p := by
    rw [Category.assoc, hd, prod.map_fst]
  have ht : (prod.map z (𝟙 T) ≫ d) ≫ t = prod.snd U T := by
    rw [Category.assoc, ← hd', Category.comp_id, prod.map_snd, Category.comp_id]
  have hC₁ : IsPullback (Hom.points (ρ ≫ p₂)) (Hom.points e) U.proj T₁.proj := by
    have h := hb.paste_horiz hC₂
    rwa [Hom.points_proj] at h
  have h₁ : x ≫ Q = ρ ≫ x₂ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hx₂.w)
  have hp₁ : (ρ ≫ p₂) ≫ z = (x ≫ G) ≫ p := by
    rw [Category.assoc, hp₂, Category.assoc, hG', reassoc_of% h₁]
  obtain ⟨β, hβ, hβ'⟩ := exists_isDirectImage_chart (E' := E') hp ht hU
    (isPullback_points_of_isIso hZ).flip (isPullback_points_of_isIso hC).flip hG hx hp₁ hC₁ hs₁ hg
    hvp hvt hv₁ hvG hr hrx hre rfl hρ w M N (bijective_exteriorArrow_comp hp ht w hZ hC hc' hw)
    hε hε'
  exact exists_isUniversalInvariant_chart hc hU hq hQ hC₂ hb hx₂ hlQ hr hrx hre hρ hsq hvQ
    (M.pullback hs₁ g hg) (N.pullback hv₁ G hvG) hβ hβ' hν hγ

end SatakeTheory.MainEquivalence

end
