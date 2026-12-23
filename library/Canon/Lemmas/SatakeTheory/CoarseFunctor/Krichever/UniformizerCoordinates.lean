import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.CurveParameter
import Canon.Lemmas.ClassicalLanglands.DeRham.FormsDimension
import Canon.Lemmas.LanglandsSatake.Pinning.CoordinateChange

/-!
# Uniformisers are coordinates

On a smooth curve over a field a function that is a uniformiser at a rational point is a coordinate
on an affine open around the point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_coordinateSystem_of_isUniformizerAt`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {W : X.left.Opens} {hx : ratPointImage x ∈ W} {s : Γ(X.left, W)}

/-- **A uniformiser is a coordinate near its point.** -/
theorem exists_coordinateSystem_of_isUniformizerAt
    (hs : IsUniformizerAt x (X.left.presheaf.germ W _ hx s)) :
    ∃ (U : X.left.Opens) (hU : U ≤ W), ratPointImage x ∈ U ∧ IsAffineOpen U ∧
      ∃ c : CoordinateSystem k Γ(X.left, U) (Fin 1), c.coord 0 = restrictSections X hU s := by
  obtain ⟨V, hVW, hxV, hV, ⟨c⟩⟩ := exists_coordinateChart_of_relativeDimension X 1 hx
  have : IsLocalHom (Scheme.stalkClosedPointTo x.left).hom :=
    Scheme.isLocalHom_stalkClosedPointTo' (R := k) x.left
  let ε := (Scheme.stalkClosedPointTo x.left).hom
  have hε {a : X.left.presheaf.stalk (ratPointImage x)} :
      ε a = 0 ↔ a ∈ IsLocalRing.maximalIdeal _ :=
    ⟨fun ha => (IsLocalRing.mem_maximalIdeal _).2 fun hu => not_isUnit_zero (ha ▸ hu.map ε),
      fun ha => by_contra fun h => (IsLocalRing.mem_maximalIdeal _).1 ha
        (isUnit_of_map_unit ε a (isUnit_iff_ne_zero.2 h))⟩
  have hr {U V : X.left.Opens} (h : V ≤ U) (hp : ratPointImage x ∈ V) (a : Γ(X.left, U)) :
      X.left.presheaf.germ V _ hp (restrictSections X h a) = X.left.presheaf.germ U _ (h hp) a :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  -- the coordinate minus its value is a multiple of `s` near the point
  let t : Γ(X.left, V) :=
    c.coord 0 - algebraMap k _ (ε (X.left.presheaf.germ V _ hxV (c.coord 0)))
  have ht : ε (X.left.presheaf.germ V _ hxV t) = 0 := by
    have h := congr($(constantsToStalk_stalkClosedPointTo x).hom
      (ε (X.left.presheaf.germ V _ hxV (c.coord 0))))
    change ε ((X.left.presheaf.germ V _ hxV).hom (_ - _)) = 0
    rw [map_sub, map_sub, sub_eq_zero]
    exact h.symm.trans (congrArg ε (germ_sectionsHom hxV _).symm)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (hs.span_eq.ge (hε.1 ht))
  obtain ⟨V', hxV', g, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf g
  let T₀ : X.left.Opens := V' ⊓ W
  have hT₀ : ratPointImage x ∈ T₀ := ⟨hxV', hx⟩
  obtain ⟨T, hxT, i, j, e⟩ := TopCat.Presheaf.germ_eq X.left.presheaf _ hT₀ hxV
    (restrictSections X (inf_le_left : T₀ ≤ V') g * restrictSections X inf_le_right s) t
    (((X.left.presheaf.germ T₀ _ hT₀).hom.map_mul _ _).trans
      ((congrArg₂ (· * ·) (hr _ _ _) (hr _ _ _)).trans hg))
  obtain ⟨h, hhT, hxh⟩ := hV.exists_basicOpen_le ⟨_, hxT⟩ hxV
  let V₁ := X.left.basicOpen h
  let c₁ : CoordinateSystem k Γ(X.left, V₁) (Fin 1) := basicOpenCoordinates X hV h c
  have hV₁T₀ : V₁ ≤ T₀ := hhT.trans i.le
  have hV₁W : V₁ ≤ W := hV₁T₀.trans inf_le_right
  let s₁ := restrictSections X hV₁W s
  let g₁ := restrictSections X (hV₁T₀.trans inf_le_left) g
  have e₁ : g₁ * s₁ = restrictSections X (X.left.basicOpen_le h) t := by
    have := congrArg (restrictSections X hhT)
      (show restrictSections X i.le _ = restrictSections X j.le t from e)
    rwa [map_mul, map_mul, restrictSections_restrictSections, restrictSections_restrictSections,
      restrictSections_restrictSections, restrictSections_restrictSections,
      restrictSections_restrictSections] at this
  -- so the derivative of `s` does not vanish at the point
  have e₂ : g₁ * c₁.deriv 0 s₁ + s₁ * c₁.deriv 0 g₁ = 1 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← Derivation.leibniz, e₁, deriv_basicOpenCoordinates]
    simp [t, c.deriv_coord]
  have hu : ratPointImage x ∈ X.left.basicOpen (c₁.deriv 0 s₁) := by
    refine (Scheme.mem_basicOpen X.left _ _ hxh).2 (isUnit_of_map_unit ε _
      (isUnit_iff_ne_zero.2 fun h₀ => ?_))
    let E : Γ(X.left, V₁) →+* k := ε.comp (X.left.presheaf.germ V₁ _ hxh).hom
    have h₁ : E s₁ = 0 := (congrArg ε (hr _ hxh s)).trans
      (hε.2 (hs.span_eq ▸ Ideal.mem_span_singleton_self _))
    have h₂ := congrArg E e₂
    rw [map_add, map_mul, map_mul, h₁, show E (c₁.deriv 0 s₁) = 0 from h₀, mul_zero, zero_mul,
      add_zero, map_one] at h₂
    exact zero_ne_one h₂
  have hV₁ : IsAffineOpen V₁ := hV.basicOpen h
  let c₂ := basicOpenCoordinates X hV₁ (c₁.deriv 0 s₁) c₁
  let s₂ := restrictSections X (X.left.basicOpen_le (c₁.deriv 0 s₁)) s₁
  have hu₂ : IsUnit (c₂.deriv 0 s₂) := by
    rw [deriv_basicOpenCoordinates]
    exact RingedSpace.isUnit_res_basicOpen _ _
  obtain ⟨c₃, h₃, -⟩ := LanglandsSatake.exists_coordinateSystem_replace c₂ s₂ 0 hu₂
  exact ⟨_, (X.left.basicOpen_le _).trans hV₁W, hu, hV₁.basicOpen _, c₃,
    h₃.trans (restrictSections_restrictSections _ _ _ _)⟩

end SatakeTheory.CoarseFunctor

end
