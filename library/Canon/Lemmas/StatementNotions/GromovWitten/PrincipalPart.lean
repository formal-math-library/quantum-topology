import Canon.Lemmas.AlgebraicGeometry.EtaleDiagonal.Sections
import Canon.Lemmas.ClassicalLanglands.Coherent.BaseChange.FlatCohomology

/-!
# The classes of principal parts depend algebraically on the pole

Let `X` be a flat family over `Spec A` and `V` an affine open subset with an étale coordinate `T`.
A section `e` of a module `M` over `V` and a point `y` of `V` give the principal part
`(T - T(y)) ^ (-k) e` on the fibre through `y`. It has a class in the first cohomology of the fibre.
This class is a combination of the restrictions of finitely many classes of `M`, whose coefficients
are the values at `y` of functions on `V`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_twoOpenClass_eq_sum`
-/

universe w₁ w₂ w₃ w₄ u

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {f : X ⟶ Spec A} [IsSeparated f] [QuasiCompact f]
  [Flat f] {M : X.Modules} [M.IsQuasicoherent] [HasDerivedCategory.{w₁} X.Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} A)] {V : X.Opens}

/-- **The classes of principal parts depend algebraically on the pole.** -/
theorem exists_twoOpenClass_eq_sum (hV : IsAffineOpen V) {T : Γ(X, V)}
    (hT : (Polynomial.eval₂RingHom (baseToSections f V).hom T).Etale) (e : Γ(M, V)) (k : ℕ) :
    ∃ (n : ℕ) (b : Fin n → Γ(X, V)) (x : Fin n → cohomologyModule f M 1),
      ∀ {K : CommRingCat.{u}} (y : Γ(X, V) ⟶ K) {F : Scheme.{u}} (c : F ⟶ X) (r : F ⟶ Spec K)
        (H : IsPullback c r f (Spec.map (baseToSections f V ≫ y))) (p : Spec K ⟶ F)
        (_ : p ≫ c = Spec.map y ≫ hV.fromSpec) (_ : p ≫ r = 𝟙 _)
        [HasDerivedCategory.{w₃} F.Modules] [HasDerivedCategory.{w₄} (ModuleCat.{u} K)],
        ∃ (W₀ W₁ : F.Opens) (hW : W₀ ⊔ W₁ = ⊤) (hWV : W₀ ≤ c ⁻¹ᵁ V)
          (s : Γ((pullback c).obj M, W₀ ⊓ W₁)),
          IsAffineOpen W₀ ∧ (W₁ : Set F) = (Set.range p)ᶜ ∧
          (c.appLE V (W₀ ⊓ W₁) (inf_le_left.trans hWV) T -
            baseToSections r (W₀ ⊓ W₁) (y T)) ^ k • s =
              pullbackSectionHom c M (inf_le_left.trans hWV) e ∧
          twoOpenClass r ((pullback c).obj M) hW s =
            ∑ j, y (b j) • (cohomologyPullback f r c H.w M 1 (x j) :
              cohomologyModule r ((pullback c).obj M) 1) := by
  let X' := Limits.pullback f (Spec.map (baseToSections f V))
  let g : X' ⟶ X := pullback.fst f (Spec.map (baseToSections f V))
  let f' : X' ⟶ Spec Γ(X, V) := pullback.snd f (Spec.map (baseToSections f V))
  have h : IsPullback g f' f (Spec.map (baseToSections f V)) := IsPullback.of_hasPullback _ _
  have := HasDerivedCategory.standard.{u} X'.Modules
  have := HasDerivedCategory.standard.{u} (ModuleCat.{u} Γ(X, V))
  obtain ⟨U₁, U₀, hcov, hU₁, hU₀, hU₀V, hτ⟩ := hV.exists_cover h hT
  rw [sup_comm] at hcov
  rw [inf_comm] at hτ
  obtain ⟨s, hs⟩ := IsAffineOpen.exists_principalPart M e T k (inf_le_left.trans hU₀V) hτ
  obtain ⟨n, b, x, hx⟩ := exists_sum_cohomologyPullback h
    (RingHom.Flat.comp (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv))
      (f.flat_appLE (isAffineOpen_top (Spec A)) hV le_top)) M
    (twoOpenClass f' ((pullback g).obj M) hcov s)
  refine ⟨n, b, x, fun {K} y F c r H p hp hp' _ _ ↦ ?_⟩
  obtain ⟨i, rfl, hir⟩ : ∃ i : F ⟶ X', i ≫ g = c ∧ i ≫ f' = r ≫ Spec.map y :=
    ⟨h.lift c (r ≫ Spec.map y) (by rw [H.w, Spec.map_comp, Category.assoc]),
      h.lift_fst _ _ _, h.lift_snd _ _ _⟩
  have H' : IsPullback i r f' (Spec.map y) :=
    IsPullback.of_right (by rw [← Spec.map_comp]; exact H) hir h
  have hcov' : i ⁻¹ᵁ U₀ ⊔ i ⁻¹ᵁ U₁ = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hcov, Scheme.Hom.preimage_top]
  have hp₀ : p = hV.fibrePoint h H' := by
    refine H.hom_ext ?_ (hp'.trans (H'.lift_snd _ _ _).symm)
    rw [hp, IsAffineOpen.fibrePoint, H'.lift_fst_assoc, Category.assoc, hV.graph_fst]
  have : IsAffineHom i := MorphismProperty.of_isPullback H'.flip (isAffineHom_of_isAffine _)
  let u : (pullback i).obj ((pullback g).obj M) ⟶ (pullback (i ≫ g)).obj M :=
    (pullbackComp i g).hom.app M
  have hu : (pullbackCompCongrIso rfl M).hom = u := Category.comp_id _
  refine ⟨i ⁻¹ᵁ U₀, i ⁻¹ᵁ U₁, hcov', i.preimage_mono hU₀V,
    u.app _ (pullbackSectionHom i _ le_rfl s), hU₀.preimage i, ?_, hs hir le_rfl, ?_⟩
  · rw [hp₀, ← hV.preimage_range_graph h H', ← Set.preimage_compl, ← hU₁]
    rfl
  · have h1 := cohomologyFunctor_map_twoOpenClass r u hcov' hcov' le_rfl le_rfl
      (pullbackSectionHom i _ le_rfl s)
    rw [res_self, ← cohomologyPullback_twoOpenClass f' r i hir hcov hcov' s] at h1
    exact h1.symm.trans (hu ▸ hx y r i hir rfl H.w)

end AlgebraicGeometry.Scheme.Modules
