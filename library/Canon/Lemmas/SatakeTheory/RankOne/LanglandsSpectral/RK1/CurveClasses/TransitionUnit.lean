import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.AffineTestPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.TrivialisationRatio

/-!
# The transition of a map to the classifying stack is fixed by its values

Let two maps from the points of a scheme to the classifying stack of `𝔾ₘ` have isomorphic values
at every affine point.  Their transition units between trivialisations on two affine charts glued
along `τ` differ by units of the two charts, as one sees at the affine test point of the charts.

Original citation: Jouanolou, Une suite exacte de Mayer-Vietoris en K-théorie algébrique.
See more: Schnell, Complex Manifolds; McMullen, Riemann Surfaces (after Jouanolou, 1973).

## Main results

* `LanglandsSpectral.CurveClasses.exists_pointRestriction`: trivialisations restrict along points.
* `LanglandsSpectral.CurveClasses.exists_units_transition`: the comparison of transitions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry
open SatakeTheory.RankOne.SmoothCrystalsLight (openPoint)
open ClassicalLanglands (germAlgHom schemePrestack)
open AlgebraicSet (functionFieldAlgebra)
open SatakeTheory.RankOne.LanglandsSpectral.RK1 (classifyingGm trivialPointGm)

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- Two morphisms over one map that agree after a morphism of points are equal. -/
theorem hom_ext_of_comp {k : Type u} [CommRing k] (P : ClassicalPrestack k) {a b c : P.obj}
    (m : a ⟶ b) {χ χ' : b ⟶ c} (hp : P.p.map χ = P.p.map χ') (h : m ≫ χ = m ≫ χ') : χ = χ' :=
  (ClassicalPrestack.existsUnique_factor P m (m ≫ χ) (P.p.map χ) (P.p.map_comp m χ).symm).unique
    ⟨rfl, rfl⟩ ⟨hp.symm, h.symm⟩

/-- Two fillers of a pasted square agree after its sides. -/
theorem pasting {C : Type*} [Category C] {oc ow oy ov c w y v : C} {tr : oc ⟶ ow} {tj : ow ⟶ ov}
    {tm : oc ⟶ oy} {tl : oy ⟶ ov} {fr : c ⟶ w} {fj : w ⟶ v} {fm : c ⟶ y} {fl : y ⟶ v}
    {a : oc ⟶ c} {a' : ow ⟶ w} {b : oy ⟶ y} {b' b'' : ov ⟶ v} (e : tr ≫ tj = tm ≫ tl)
    (e' : fr ≫ fj = fm ≫ fl) (ea : tr ≫ a' = a ≫ fr) (eb : tm ≫ b = a ≫ fm)
    (eb' : tj ≫ b' = a' ≫ fj) (eb'' : tl ≫ b'' = b ≫ fl) :
    (tm ≫ tl) ≫ b' = (tm ≫ tl) ≫ b'' := by
  rw [← e, Category.assoc, eb', ← Category.assoc, ea, Category.assoc, e', e, Category.assoc, eb'',
    ← Category.assoc tm b, eb, Category.assoc]

/-- Clearing an inverse in a product of three. -/
theorem mul_eq_mul_of_mul_inv_mul {G : Type*} [CommGroup G] {a x r s : G}
    (h : x * a⁻¹ * s = r) : x * s = a * r := by
  rw [← h, mul_comm x a⁻¹, mul_assoc, mul_inv_cancel_left]

section

variable {k : CommRingCat.{u}} {X : Over (Spec k)}
  {F F₀ : (schemePrestack X).toBasedCategory ⥤ᵇ (classifyingGm k).toBasedCategory}
  {z z' : (schemePrestack X).obj}

/-- The map of algebras under the image of a morphism of points. -/
theorem map_obj_hom (F : (schemePrestack X).toBasedCategory ⥤ᵇ (classifyingGm k).toBasedCategory)
    (h : z ⟶ z') : (classifyingGm k).p.map (F.map h) =
      eqToHom (F.w_obj z) ≫ (schemePrestack X).p.map h ≫ eqToHom (F.w_obj z').symm :=
  Functor.congr_hom F.w h

/-- **Trivialisations restrict along morphisms of points.** -/
theorem exists_pointRestriction {α : (trivialPointGm k).obj z.1 ⟶ F.obj z}
    (hα : IsTrivialisation α) (h : z ⟶ z') :
    ∃ α' : (trivialPointGm k).obj z'.1 ⟶ F.obj z',
      IsTrivialisation α' ∧ (trivialPointGm k).map h.1 ≫ α' = α ≫ F.map h := by
  obtain ⟨hR, hα⟩ := hα
  refine exists_restriction h.1 (F.map h) ((F.w_obj z').symm :) ?_
  rw [hα, map_obj_hom F h]
  change eqToHom _ ≫ eqToHom _ ≫ h.1 ≫ eqToHom _ = h.1 ≫ eqToHom _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (eqToHom_trans _ _)).trans (Category.id_comp _))

/-- A trivialisation of a restriction is determined by the trivialisation. -/
theorem IsTrivialisation.eq_of_comp {R S : CommAlgCat.{u} k} {y : (classifyingGm k).obj}
    {α β : (trivialPointGm k).obj S ⟶ y} (hα : IsTrivialisation α) (hβ : IsTrivialisation β)
    (f : R ⟶ S) (h : (trivialPointGm k).map f ≫ α = (trivialPointGm k).map f ≫ β) : α = β := by
  obtain ⟨_, hα⟩ := hα
  obtain ⟨_, hβ⟩ := hβ
  exact hom_ext_of_comp _ _ (hα.trans hβ.symm) h

/-- Isomorphisms of values extend along morphisms of points. -/
theorem exists_valueRestriction (θ : F.obj z ⟶ F₀.obj z)
    (hθ : (classifyingGm k).p.map θ = eqToHom ((F.w_obj z).trans (F₀.w_obj z).symm))
    (h : z ⟶ z') :
    ∃ θ' : F.obj z' ⟶ F₀.obj z',
      (classifyingGm k).p.map θ' = eqToHom ((F.w_obj z').trans (F₀.w_obj z').symm) ∧
        F.map h ≫ θ' = θ ≫ F₀.map h := by
  refine (ClassicalPrestack.existsUnique_factor (classifyingGm k) (F.map h) (θ ≫ F₀.map h)
    (eqToHom ((F.w_obj z').trans (F₀.w_obj z').symm)) ?_).exists
  rw [Functor.map_comp, hθ, map_obj_hom F h, map_obj_hom F₀ h]
  simp

/-- Fillers of a pasted square of restrictions agree. -/
theorem filler_comp {P : ClassicalPrestack k}
    (T : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ P.toBasedCategory)
    (G : (schemePrestack X).toBasedCategory ⥤ᵇ P.toBasedCategory)
    {c w y v : (schemePrestack X).obj} {r : c ⟶ w} {j : w ⟶ v} {m : c ⟶ y} {l : y ⟶ v}
    {a : T.obj c.1 ⟶ G.obj c} {a' : T.obj w.1 ⟶ G.obj w} {b : T.obj y.1 ⟶ G.obj y}
    {b' b'' : T.obj v.1 ⟶ G.obj v} (hp : P.p.map b' = P.p.map b'') (hh : r ≫ j = m ≫ l)
    (ea : T.map r.1 ≫ a' = a ≫ G.map r) (eb : T.map m.1 ≫ b = a ≫ G.map m)
    (eb' : T.map j.1 ≫ b' = a' ≫ G.map j) (eb'' : T.map l.1 ≫ b'' = b ≫ G.map l) :
    T.map l.1 ≫ b' = b ≫ G.map l := by
  have e : T.map r.1 ≫ T.map j.1 = T.map m.1 ≫ T.map l.1 :=
    (T.map_comp r.1 j.1).symm.trans
      ((congrArg T.map (show r.1 ≫ j.1 = m.1 ≫ l.1 from congrArg Subtype.val hh)).trans
        (T.map_comp m.1 l.1))
  have e' : G.map r ≫ G.map j = G.map m ≫ G.map l :=
    (G.map_comp r j).symm.trans ((congrArg (fun t => G.map t) hh).trans (G.map_comp m l))
  rw [hom_ext_of_comp P (T.map m.1 ≫ T.map l.1) hp (pasting e e' ea eb eb' eb'')]
  exact eb''

/-- Restrictions of trivialisations compose. -/
theorem restriction_comp {c w y v : (schemePrestack X).obj} {r : c ⟶ w} {j : w ⟶ v} {m : c ⟶ y}
    {l : y ⟶ v} {a : (trivialPointGm k).obj c.1 ⟶ F.obj c}
    {a' : (trivialPointGm k).obj w.1 ⟶ F.obj w} {b : (trivialPointGm k).obj y.1 ⟶ F.obj y}
    {b' : (trivialPointGm k).obj v.1 ⟶ F.obj v} (hb : IsTrivialisation b)
    (hb' : IsTrivialisation b') (hh : r ≫ j = m ≫ l)
    (ea : (trivialPointGm k).map r.1 ≫ a' = a ≫ F.map r)
    (eb : (trivialPointGm k).map m.1 ≫ b = a ≫ F.map m)
    (eb' : (trivialPointGm k).map j.1 ≫ b' = a' ≫ F.map j) :
    (trivialPointGm k).map l.1 ≫ b' = b ≫ F.map l := by
  obtain ⟨_, h₁⟩ := hb'
  obtain ⟨b'', hb'', eb''⟩ := exists_pointRestriction hb l
  obtain ⟨_, h₂⟩ := hb''
  exact filler_comp (trivialPointGm k) F (h₁.trans h₂.symm) hh ea eb eb' eb''

/-- **Transitions above two points of an isomorphism of values.** -/
theorem exists_units_upstairs {z z₁ z₂ z₁₂ c₁ c₂ w : (schemePrestack X).obj} (i₁ : z ⟶ z₁)
    (i₂ : z ⟶ z₂) (l₁ : z₁ ⟶ z₁₂) (l₂ : z₂ ⟶ z₁₂) (j₁ : c₁ ⟶ z₁) (j₂ : c₂ ⟶ z₂) (r₁ : c₁ ⟶ w)
    (r₂ : c₂ ⟶ w) (j : w ⟶ z₁₂) (hi : i₁ ≫ l₁ = i₂ ≫ l₂) (hj₁ : r₁ ≫ j = j₁ ≫ l₁)
    (hj₂ : r₂ ≫ j = j₂ ≫ l₂) (θ : F.obj z ⟶ F₀.obj z)
    (hθ : (classifyingGm k).p.map θ = eqToHom ((F.w_obj z).trans (F₀.w_obj z).symm))
    {α₁ : (trivialPointGm k).obj c₁.1 ⟶ F.obj c₁} {α₂ : (trivialPointGm k).obj c₂.1 ⟶ F.obj c₂}
    {β₁ : (trivialPointGm k).obj c₁.1 ⟶ F₀.obj c₁} {β₂ : (trivialPointGm k).obj c₂.1 ⟶ F₀.obj c₂}
    (hα₁ : IsTrivialisation α₁) (hα₂ : IsTrivialisation α₂) (hβ₁ : IsTrivialisation β₁)
    (hβ₂ : IsTrivialisation β₂) {α₁' α₂' : (trivialPointGm k).obj w.1 ⟶ F.obj w}
    {β₁' β₂' : (trivialPointGm k).obj w.1 ⟶ F₀.obj w} (hα₁' : IsTrivialisation α₁')
    (hα₂' : IsTrivialisation α₂') (hβ₁' : IsTrivialisation β₁') (hβ₂' : IsTrivialisation β₂')
    (ea₁ : (trivialPointGm k).map r₁.1 ≫ α₁' = α₁ ≫ F.map r₁)
    (ea₂ : (trivialPointGm k).map r₂.1 ≫ α₂' = α₂ ≫ F.map r₂)
    (eb₁ : (trivialPointGm k).map r₁.1 ≫ β₁' = β₁ ≫ F₀.map r₁)
    (eb₂ : (trivialPointGm k).map r₂.1 ≫ β₂' = β₂ ≫ F₀.map r₂) :
    ∃ (u : z₁.1ˣ) (v : z₂.1ˣ), Units.map l₂.1.hom.toRingHom.toMonoidHom v *
      Units.map j.1.hom.toRingHom.toMonoidHom
        (trivialisationRatio hβ₁' hβ₂' * (trivialisationRatio hα₁' hα₂')⁻¹) =
        Units.map l₁.1.hom.toRingHom.toMonoidHom u := by
  obtain ⟨θ₁, hθ₁, eθ₁⟩ := exists_valueRestriction θ hθ i₁
  obtain ⟨θ₂, hθ₂, eθ₂⟩ := exists_valueRestriction θ hθ i₂
  obtain ⟨θ₁₂, hθ₁₂, eθ⟩ := exists_valueRestriction θ₁ hθ₁ l₁
  have eθ' : F.map l₂ ≫ θ₁₂ = θ₂ ≫ F₀.map l₂ := by
    refine hom_ext_of_comp _ (F.map i₂) ?_ ?_
    · rw [Functor.map_comp, Functor.map_comp, hθ₂, hθ₁₂, map_obj_hom F l₂, map_obj_hom F₀ l₂]
      simp
    · rw [← Category.assoc, ← F.map_comp, ← hi, F.map_comp, Category.assoc, eθ, ← Category.assoc,
        eθ₁, Category.assoc, ← F₀.map_comp, hi, F₀.map_comp, ← Category.assoc, ← eθ₂,
        Category.assoc]
  obtain ⟨A₁, hA₁, eA₁⟩ := exists_pointRestriction hα₁ j₁
  obtain ⟨A₂, hA₂, eA₂⟩ := exists_pointRestriction hα₂ j₂
  obtain ⟨B₁, hB₁, eB₁⟩ := exists_pointRestriction hβ₁ j₁
  obtain ⟨B₂, hB₂, eB₂⟩ := exists_pointRestriction hβ₂ j₂
  obtain ⟨A₁', hA₁', eA₁'⟩ := exists_pointRestriction hα₁' j
  obtain ⟨A₂', hA₂', eA₂'⟩ := exists_pointRestriction hα₂' j
  obtain ⟨B₁', hB₁', eB₁'⟩ := exists_pointRestriction hβ₁' j
  obtain ⟨B₂', hB₂', eB₂'⟩ := exists_pointRestriction hβ₂' j
  have kA₁ := restriction_comp hA₁ hA₁' hj₁ ea₁ eA₁ eA₁'
  have kA₂ := restriction_comp hA₂ hA₂' hj₂ ea₂ eA₂ eA₂'
  have kB₁ := restriction_comp hB₁ hB₁' hj₁ eb₁ eB₁ eB₁'
  have kB₂ := restriction_comp hB₂ hB₂' hj₂ eb₂ eB₂ eB₂'
  refine ⟨trivialisationRatio hB₁ (hA₁.comp hθ₁), trivialisationRatio hB₂ (hA₂.comp hθ₂), ?_⟩
  have hu := trivialisationRatio_restrict hB₁ (hA₁.comp hθ₁) hB₁' (hA₁'.comp hθ₁₂) l₁.1
    (F₀.map l₁) kB₁ (by rw [← Category.assoc, kA₁, Category.assoc, eθ, Category.assoc])
  have hv := trivialisationRatio_restrict hB₂ (hA₂.comp hθ₂) hB₂' (hA₂'.comp hθ₁₂) l₂.1
    (F₀.map l₂) kB₂ (by rw [← Category.assoc, kA₂, Category.assoc, eθ', Category.assoc])
  have hA := (trivialisationRatio_comp hA₁' hA₂' hθ₁₂).trans
    (trivialisationRatio_restrict hα₁' hα₂' hA₁' hA₂' j.1 (F.map j) eA₁' eA₂')
  have hB := trivialisationRatio_restrict hβ₁' hβ₂' hB₁' hB₂' j.1 (F₀.map j) eB₁' eB₂'
  rw [← hu, ← hv, map_mul, map_inv, ← hA, ← hB, ← mul_assoc, mul_inv_eq_iff_eq_mul, mul_comm,
    ← trivialisationRatio_trans, ← trivialisationRatio_trans]

end

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The point of an affine open. -/
abbrev chartPoint {U : X.left.Opens} (hU : IsAffineOpen U) : (schemePrestack X).obj :=
  ⟨CommAlgCat.of k Γ(X.left, U), openPoint hU⟩

/-- The morphism of points to that of a smaller open. -/
abbrev chartRestriction {U W : X.left.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (h : W ≤ U) : chartPoint hU ⟶ chartPoint hW :=
  ⟨restrictionHom h, restrict_openPoint hU hW h⟩

variable [AlgebraicGeometry.IsIntegral X.left]
  {F F₀ : (schemePrestack X).toBasedCategory ⥤ᵇ
    (classifyingGm (CommRingCat.of k)).toBasedCategory}

/-- **The transition is fixed by the values.**  If two maps have isomorphic values at all points,
their transition units on two charts glued along `τ` differ by units of the charts. -/
theorem exists_units_transition
    (hiso : ∀ z, ∃ θ : F.obj z ⟶ F₀.obj z, (classifyingGm (CommRingCat.of k)).p.map θ =
      eqToHom ((F.w_obj z).trans (F₀.w_obj z).symm))
    {U₁ U₂ : X.left.Opens} [Nonempty U₁] [Nonempty U₂] [Nonempty ↑(U₁ ⊓ U₂)]
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (hW : IsAffineOpen (U₁ ⊓ U₂))
    {α₁ : (trivialPointGm _).obj (chartPoint hU₁).1 ⟶ F.obj (chartPoint hU₁)}
    {α₂ : (trivialPointGm _).obj (chartPoint hU₂).1 ⟶ F.obj (chartPoint hU₂)}
    {β₁ : (trivialPointGm _).obj (chartPoint hU₁).1 ⟶ F₀.obj (chartPoint hU₁)}
    {β₂ : (trivialPointGm _).obj (chartPoint hU₂).1 ⟶ F₀.obj (chartPoint hU₂)}
    (hα₁ : IsTrivialisation α₁) (hα₂ : IsTrivialisation α₂) (hβ₁ : IsTrivialisation β₁)
    (hβ₂ : IsTrivialisation β₂)
    {α₁' α₂' : (trivialPointGm _).obj (chartPoint hW).1 ⟶ F.obj (chartPoint hW)}
    {β₁' β₂' : (trivialPointGm _).obj (chartPoint hW).1 ⟶ F₀.obj (chartPoint hW)}
    (hα₁' : IsTrivialisation α₁') (hα₂' : IsTrivialisation α₂') (hβ₁' : IsTrivialisation β₁')
    (hβ₂' : IsTrivialisation β₂')
    (ea₁ : (trivialPointGm _).map (chartRestriction hU₁ hW inf_le_left).1 ≫ α₁' =
      α₁ ≫ F.map (chartRestriction hU₁ hW inf_le_left))
    (ea₂ : (trivialPointGm _).map (chartRestriction hU₂ hW inf_le_right).1 ≫ α₂' =
      α₂ ≫ F.map (chartRestriction hU₂ hW inf_le_right))
    (eb₁ : (trivialPointGm _).map (chartRestriction hU₁ hW inf_le_left).1 ≫ β₁' =
      β₁ ≫ F₀.map (chartRestriction hU₁ hW inf_le_left))
    (eb₂ : (trivialPointGm _).map (chartRestriction hU₂ hW inf_le_right).1 ≫ β₂' =
      β₂ ≫ F₀.map (chartRestriction hU₂ hW inf_le_right)) :
    letI := functionFieldAlgebra X.hom
    ∀ {τ : X.left.functionField}, τ ≠ 0 → τ ∈ (germAlgHom U₁).range →
      τ⁻¹ ∈ (germAlgHom U₂).range →
      (∀ x ∈ (germAlgHom U₁).range, ∃ n : ℕ, x * τ⁻¹ ^ n ∈ (germAlgHom U₂).range) →
      (∀ x ∈ (germAlgHom U₂).range, ∃ n : ℕ, x * τ ^ n ∈ (germAlgHom U₁).range) →
      (∀ x ∈ (germAlgHom (U₁ ⊓ U₂)).range, ∃ n : ℕ, x * τ ^ n ∈ (germAlgHom U₁).range) →
      ∃ (r : Γ(X.left, U₁)ˣ) (s : Γ(X.left, U₂)ˣ),
        trivialisationRatio hβ₁' hβ₂' *
            Units.map (restrictionHom inf_le_right).hom.toRingHom.toMonoidHom s =
          trivialisationRatio hα₁' hα₂' *
            Units.map (restrictionHom inf_le_left).hom.toRingHom.toMonoidHom r := by
  let _ := functionFieldAlgebra X.hom
  intro τ hτ hτ₁ hτ₂ h₁₂ h₂₁ h₀
  obtain ⟨R, R₁, R₂, R₁₂, ρ₁, ρ₂, σ₁, σ₂, φ₁, φ₂, φ, p, hρ, hφ₁, hφ₂, hp₁, hp₂, hdesc⟩ :=
    exists_affineTestPoint hU₁ hU₂ hW hτ hτ₁ hτ₂ h₁₂ h₂₁ h₀
  -- the points of the test algebra and of its localisations
  let S := algSpec (CommRingCat.of k)
  have hl : S.map σ₂.op ≫ S.map ρ₂.op ≫ p = S.map σ₁.op ≫ S.map ρ₁.op ≫ p := by
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← op_comp, ← op_comp, hρ]
  have hj : S.map φ.op ≫ openPoint hW = S.map σ₁.op ≫ S.map ρ₁.op ≫ p := by
    rw [← restrict_openPoint hU₁ hW inf_le_left, hp₁, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, ← op_comp, ← op_comp, hφ₁]
  obtain ⟨θ, hθ⟩ := hiso ⟨R, p⟩
  let z₁₂ : (schemePrestack X).obj := ⟨R₁₂, S.map σ₁.op ≫ S.map ρ₁.op ≫ p⟩
  let z : (schemePrestack X).obj := ⟨R, p⟩
  let z₁ : (schemePrestack X).obj := ⟨R₁, S.map ρ₁.op ≫ p⟩
  let z₂ : (schemePrestack X).obj := ⟨R₂, S.map ρ₂.op ≫ p⟩
  let i₁ : z ⟶ z₁ := ⟨ρ₁, rfl⟩
  let i₂ : z ⟶ z₂ := ⟨ρ₂, rfl⟩
  let l₁ : z₁ ⟶ z₁₂ := ⟨σ₁, rfl⟩
  let l₂ : z₂ ⟶ z₁₂ := ⟨σ₂, hl⟩
  have hi : i₁ ≫ l₁ = i₂ ≫ l₂ := CategoryOfElements.ext _ _ _ hρ
  let j₁₂ : chartPoint hW ⟶ z₁₂ := ⟨φ, hj⟩
  let j₁ : chartPoint hU₁ ⟶ z₁ := ⟨φ₁, hp₁.symm⟩
  let j₂ : chartPoint hU₂ ⟶ z₂ := ⟨φ₂, hp₂.symm⟩
  have hj₁ : chartRestriction hU₁ hW inf_le_left ≫ j₁₂ = j₁ ≫ l₁ := CategoryOfElements.ext _ _ _ hφ₁
  have hj₂ : chartRestriction hU₂ hW inf_le_right ≫ j₁₂ = j₂ ≫ l₂ :=
      CategoryOfElements.ext _ _ _ hφ₂
  obtain ⟨u, v, huv⟩ := exists_units_upstairs (F := F) (F₀ := F₀) (z := z) (z₁ := z₁) (z₂ := z₂)
      (z₁₂ := z₁₂) i₁ i₂ l₁ l₂ j₁ j₂ (chartRestriction hU₁ hW inf_le_left)
      (chartRestriction hU₂ hW inf_le_right) j₁₂ hi hj₁ hj₂ θ hθ hα₁ hα₂ hβ₁ hβ₂ hα₁' hα₂' hβ₁' hβ₂'
      ea₁ ea₂ eb₁ eb₂
  obtain ⟨r, s, hrs⟩ := hdesc _ u v (congrArg Units.val huv)
  refine ⟨r, s, ?_⟩
  have h : trivialisationRatio hβ₁' hβ₂' * (trivialisationRatio hα₁' hα₂')⁻¹ *
      Units.map (restrictionHom inf_le_right).hom.toRingHom.toMonoidHom s =
      Units.map (restrictionHom inf_le_left).hom.toRingHom.toMonoidHom r := Units.ext hrs
  exact mul_eq_mul_of_mul_inv_mul h

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses
