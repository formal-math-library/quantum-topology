import Canon.Lemmas.StatementNotions.GromovWitten.ConstantFunctions
import Canon.Lemmas.StatementNotions.GromovWitten.SimplePole
import Canon.Lemmas.StatementNotions.GromovWitten.StableFamily

/-!
# A component of a curve with a simple pole

A map from a curve to the line that has one simple pole is an isomorphism of the component with the
pole and the line.

## Main results

* `StatementNotions.GromovWitten.exists_section_of_pole`.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace GromovWitten
open AlgebraicGeometry.Scheme.Modules (baseToSections)
open ClassicalLanglands (restrictFun)

namespace StatementNotions.GromovWitten

/-- If each element of a ring is a constant modulo `t`, so is each fraction whose denominator is a
power of `t a - 1`. -/
theorem exists_eq_add_mul_of_away {k B B' : Type*} [CommRing k] [CommRing B] [CommRing B']
    [Algebra B B'] (σ : k →+* B) {t a : B} [IsLocalization.Away (t * a - 1) B']
    (hS : ∀ g : B, ∃ c h, g = σ c + t * h) (g : B') :
    ∃ c h, g = algebraMap B B' (σ c) + algebraMap B B' t * h := by
  obtain ⟨⟨x, _, n, rfl⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (t * a - 1)) g
  obtain ⟨c, h, rfl⟩ := hS x
  obtain ⟨b, hb⟩ := sub_dvd_pow_sub_pow (t * a - 1) (-1) n
  replace hb : (t * a - 1) ^ n = (-1) ^ n + t * (a * b) := by linear_combination hb
  have hn : (-1 : B') ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  dsimp only at hx
  rw [hb] at hx
  simp only [map_add, map_mul, map_pow, map_neg, map_one] at hx
  refine ⟨(-1) ^ n * c, (-1) ^ n * (algebraMap B B' h - algebraMap B B' (a * b) * g), ?_⟩
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-1) ^ n * hx - g * hn

/-- A map with one simple pole from a curve to the line has a section onto the component with the
pole. -/
theorem exists_section_of_pole {C : Scheme.{0}} {s : C ⟶ Spec (.of ℂ)} [IsProper s]
    (hdim : topologicalKrullDim C ≤ 1) (ζ : C ⟶ (projectiveLine ℂ).left)
    (hζ : ζ ≫ (projectiveLine ℂ).hom = s) {V : C.Opens} (hV : IsAffineOpen V) {q : C} (hqV : q ∈ V)
    (hqcl : IsClosed {q}) (hne : ∀ y, ζ y ∈ standardChart ℂ 0 ↔ y ≠ q) {t a : Γ(C, V)}
    (hqt : q ∉ C.basicOpen t) (h : C.basicOpen (t * a - 1) ≤ ζ ⁻¹ᵁ standardChart ℂ 1)
    (ht : restrictFun (C.basicOpen_le (t * a - 1)) t =
      ζ.appLE (standardChart ℂ 1) _ h (coordinateRatio ℂ 1 0) *
        restrictFun (C.basicOpen_le (t * a - 1)) (t * a - 1))
    (hS : ∀ g : Γ(C, V), ∃ (c : ℂ) (h : Γ(C, V)), g = baseToSections s V c + t * h)
    {E : Set C} (hE : IsClosed E) (hirr : IsIrreducible E) (hqE : q ∈ E) (hqE' : ∃ y ∈ E, y ≠ q) :
    ∃ e : (projectiveLine ℂ).left ⟶ C, e ≫ ζ = 𝟙 _ ∧ Set.range e = E := by
  subst hζ
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨E, hE⟩
  let i := I.subschemeι
  have hrange : Set.range i = E := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IsIntegral I.subscheme := by
    have : IsReduced I.subscheme := Scheme.isReduced_subscheme_vanishingIdeal _
    have : IrreducibleSpace (Set.range i) := hrange ▸ Subtype.irreducibleSpace hirr
    let e := i.isEmbedding.toHomeomorph.symm
    have : IrreducibleSpace I.subscheme := e.surjective.irreducibleSpace e.continuous
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsProper ((i ≫ ζ) ≫ (projectiveLine ℂ).hom) := by
    rw [Category.assoc]
    infer_instance
  have : IsProper (i ≫ ζ) := .of_comp _ (projectiveLine ℂ).hom
  have := LocallyOfFiniteType.isLocallyNoetherian ((i ≫ ζ) ≫ (projectiveLine ℂ).hom)
  have : CompactSpace I.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace ((i ≫ ζ) ≫ (projectiveLine ℂ).hom)
  have : IsNoetherian I.subscheme := {}
  obtain ⟨η, hη⟩ := exists_isGenericPoint_projectiveLine
  obtain ⟨q, rfl⟩ := hrange.ge hqE
  have hi : Function.Injective i := i.isEmbedding.injective
  let W := C.basicOpen (t * a - 1)
  have hqW : i q ∈ W := by
    have hu := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
      (C.presheaf.germ V (i q) hqV (t * a)) fun h => hqt ((C.mem_basicOpen t _ hqV).2
        (isUnit_of_mul_isUnit_left (by rwa [← map_mul])))
    rw [C.mem_basicOpen _ _ hqV, map_sub, map_one, ← neg_sub]
    exact hu.neg
  have : IsIso (i ≫ ζ) := by
    refine isIso_of_simple_pole (i ≫ ζ)
      (i.isEmbedding.isInducing.topologicalKrullDim_le.trans hdim) hη (q := q) ?_ ?_
      (fun y => (hne (i y)).trans hi.ne_iff) (V := i ⁻¹ᵁ W) hqW (fun y hy => h hy) fun g => ?_
    · rw [← Set.preimage_image_eq {q} hi, Set.image_singleton]
      exact hqcl.preimage i.continuous
    · obtain ⟨y, hy, hyq⟩ := hqE'
      obtain ⟨y, rfl⟩ := hrange.ge hy
      exact ⟨y, fun h => hyq (h ▸ rfl)⟩
    · have := hV.isLocalization_basicOpen (t * a - 1)
      obtain ⟨g, rfl⟩ := i.app_surjective W (hV.basicOpen _) g
      obtain ⟨c, b, hg⟩ := exists_eq_add_mul_of_away (t := t) (a := a)
        (baseToSections (ζ ≫ (projectiveLine ℂ).hom) V).hom hS g
      have hψ (x) : (i ≫ ζ).appLE (standardChart ℂ 1) (i ⁻¹ᵁ W) (fun y hy => h hy) x =
          i.app W (ζ.appLE _ W h x) := by
        rw [← i.appLE_eq_app, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
      have hc : restrictFun (C.basicOpen_le _)
          (baseToSections (ζ ≫ (projectiveLine ℂ).hom) V c) = ζ.appLE _ W h
            (baseToSections (projectiveLine ℂ).hom (standardChart ℂ 1) c) := by
        refine (Scheme.Modules.baseToSections_res _ _ c).trans ?_
        rw [Scheme.Modules.baseToSections_eq_appLE, Scheme.Modules.baseToSections_eq_appLE]
        exact ConcreteCategory.congr_hom (congrArg ((Scheme.ΓSpecIso _).inv ≫ ·)
          (Scheme.Hom.appLE_comp_appLE ζ _ ⊤ (standardChart ℂ 1) W le_top h).symm) c
      refine ⟨baseToSections (projectiveLine ℂ).hom (standardChart ℂ 1) c,
        i.app W (restrictFun (C.basicOpen_le (t * a - 1)) (t * a - 1) * b), ?_⟩
      rw [hψ, hψ, ← map_mul, ← map_add, ← mul_assoc, ← ht, ← hc]
      exact congrArg _ hg
  refine ⟨inv (i ≫ ζ) ≫ i, by rw [Category.assoc, IsIso.inv_hom_id], ?_⟩
  rw [← hrange, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (inv (i ≫ ζ)).surjective.range_comp i

end StatementNotions.GromovWitten
