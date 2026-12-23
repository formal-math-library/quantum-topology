/-
The relative Kauffman skein module: classes, relations and universal properties.
-/
import Canon.Lemmas.Skein.RelKauffman.Directed

/-!
# The relative Kauffman skein module: relations and universal properties

The classes of relative framed links in the relative Kauffman skein module satisfy the Kauffman
skein relation and the framing relation, and they span the module; modulo the relations removing
a trivial component a trivial component may be removed at the cost of the factor
`(a + a⁻¹) x⁻¹ - 1`.  The module and its quotient by the relations removing a trivial component
have the expected universal properties: a function of relative framed links that is constant on
isotopy classes and satisfies the relations is induced by exactly one linear map.

## Main results

* `Skein.Directed.RelKauffmanSkeinModule.mk_eq_mk_of_relIsotopic`, `mk_add_mk_eq`, `mk_eq_smul_mk`:
  the class of a link depends only on its isotopy class, and the two relations.
* `Skein.Directed.RelKauffmanSkeinModule.span_range_mk_eq_top`, `existsUnique_linearMap`: the
  classes span the module; its universal property.
* `Skein.Directed.RelKauffmanSkeinModule.mkQ_mk_add_mkQ_mk_eq`, `mkQ_mk_eq_smul_mkQ_mk`,
  `mkQ_mk_eq_of_isRelTrivialUnion`: the three relations in the quotient.
* `Skein.Directed.RelKauffmanSkeinModule.span_range_mkQ_mk_eq_top`, `existsUnique_linearMap_mkQ`:
  the classes span the quotient; its universal property.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

namespace Directed.RelKauffmanSkeinModule

variable (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
  (R : Type*) [CommRing R] (a x : Rˣ)

/-! ### The module -/

/-- Isotopic relative framed links have the same class in the relative Kauffman skein module. -/
theorem mk_eq_mk_of_relIsotopic {L L' : Directed.RelLink I N ξ}
    (h : Directed.RelBandIsotopic I N ξ L.1 L'.1) :
    mk o N ξ R a x L = mk o N ξ R a x L' :=
  congrArg (fun c : Directed.RelLinkClass I N ξ =>
    (Submodule.span R (Directed.relKauffmanRelators o N ξ R a x)).mkQ (Finsupp.single c (1 : R)))
    (Quot.sound (Relation.EqvGen.rel _ _ h))

/-- The Kauffman skein relation in the module: `[L₊] + [L₋] = x ([L₀] + [L∞])` for a Kauffman
quadruple of relative framed links. -/
theorem mk_add_mk_eq {Lp Lm L0 Li : Directed.RelLink I N ξ}
    (h : Directed.IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1) :
    mk o N ξ R a x Lp + mk o N ξ R a x Lm =
      (x : R) • (mk o N ξ R a x L0 + mk o N ξ R a x Li) := by
  have h0 : (Submodule.span R (Directed.relKauffmanRelators o N ξ R a x)).mkQ
      (Finsupp.single (Quot.mk _ Lp) (1 : R) + Finsupp.single (Quot.mk _ Lm) 1 -
        (x : R) • (Finsupp.single (Quot.mk _ L0) 1 + Finsupp.single (Quot.mk _ Li) 1)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (Or.inl ⟨Lp, Lm, L0, Li, h, rfl⟩))
  rw [map_sub, map_add, map_smul, map_add, sub_eq_zero] at h0
  exact h0

/-- The framing relation in the module: `[L⁽¹⁾] = a [L]` for a positive twist of the framing of
relative framed links. -/
theorem mk_eq_smul_mk {L L' : Directed.RelLink I N ξ}
    (h : Directed.IsRelFramingTwist o N ξ L.1 L'.1) :
    mk o N ξ R a x L' = (a : R) • mk o N ξ R a x L := by
  have h0 : (Submodule.span R (Directed.relKauffmanRelators o N ξ R a x)).mkQ
      (Finsupp.single (Quot.mk _ L') (1 : R) - (a : R) • Finsupp.single (Quot.mk _ L) 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (Or.inr (Or.inl ⟨L, L', h, rfl⟩)))
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

/-- The empty-link relation in the module: `x [T₁] = (a + a⁻¹ - x) [∅]` for the empty link, when
it is a relative framed link, and a trivial framed knot `T₁`. -/
theorem smul_mk_eq_smul_mk_empty {L T : Directed.RelLink I N ξ} (hL : L.1 = ∅)
    (h : Directed.IsRelTrivialUnion o N ξ L.1 T.1) :
    (x : R) • mk o N ξ R a x T =
      ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk o N ξ R a x L := by
  have h0 : (Submodule.span R (Directed.relKauffmanRelators o N ξ R a x)).mkQ
      (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • Finsupp.single (Quot.mk _ L) (1 : R) -
        (x : R) • Finsupp.single (Quot.mk _ T) 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (Or.inr (Or.inr ⟨L, T, hL, h, rfl⟩)))
  rw [map_sub, map_smul, map_smul, sub_eq_zero] at h0
  exact h0.symm

/-- The factor of the relations removing a trivial component, multiplied by `x`:
`x ((a + a⁻¹) x⁻¹ - 1) = a + a⁻¹ - x`. -/
theorem mul_trivialFactor :
    (x : R) * (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) =
      (a : R) + ((a⁻¹ : Rˣ) : R) - (x : R) := by
  have hx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := Units.mul_inv x
  linear_combination ((a : R) + ((a⁻¹ : Rˣ) : R)) * hx

/-- The classes of relative framed links span the relative Kauffman skein module. -/
theorem span_range_mk_eq_top : Submodule.span R (Set.range (mk o N ξ R a x)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨v, rfl⟩ :=
    Submodule.mkQ_surjective (Submodule.span R (Directed.relKauffmanRelators o N ξ R a x)) y
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add v w hv hw =>
    rw [map_add]
    exact Submodule.add_mem _ hv hw
  | single c r =>
    obtain ⟨L⟩ := c
    have h : (Submodule.span R (Directed.relKauffmanRelators o N ξ R a x)).mkQ
        (Finsupp.single (Quot.mk _ L) r) = r • mk o N ξ R a x L := by
      change _ = r • (Submodule.span R (Directed.relKauffmanRelators o N ξ R a x)).mkQ
        (Finsupp.single (Quot.mk _ L) 1)
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, rfl⟩)

/-- **Universal property of the relative Kauffman skein module.**  A function `f` on relative
framed links with values in an `R`-module which takes the same value on isotopic links and
satisfies `f L₊ + f L₋ = x • (f L₀ + f L∞)` for every Kauffman quadruple and `f L⁽¹⁾ = a • f L`
for every positive twist of the framing, and `x • f T₁ = (a + a⁻¹ - x) • f ∅` for the empty
link, when it is a relative framed link, and every trivial framed knot `T₁`, is induced by
exactly one linear map on the relative Kauffman skein module. -/
theorem existsUnique_linearMap {P : Type*} [AddCommGroup P] [Module R P]
    (f : Directed.RelLink I N ξ → P)
    (hiso : ∀ L L' : Directed.RelLink I N ξ, Directed.RelBandIsotopic I N ξ L.1 L'.1 → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : Directed.RelLink I N ξ,
      Directed.IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1 →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : Directed.RelLink I N ξ,
      Directed.IsRelFramingTwist o N ξ L.1 L'.1 → f L' = (a : R) • f L)
    (hempty : ∀ L T : Directed.RelLink I N ξ, L.1 = ∅ → Directed.IsRelTrivialUnion o N ξ L.1 T.1 →
      (x : R) • f T = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • f L) :
    ∃! Φ : Directed.RelKauffmanSkeinModule o N ξ R a x →ₗ[R] P,
      ∀ L, Φ (mk o N ξ R a x L) = f L := by
  have hiso' : ∀ L L' : Directed.RelLink I N ξ, Directed.RelIsotopic I N ξ L L' → f L = f L' := by
    intro L L' h
    induction h with
    | rel _ _ h => exact hiso _ _ h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hs : ∀ L : Directed.RelLink I N ξ, Finsupp.linearCombination R (Quot.lift f hiso')
      (Finsupp.single (Quot.mk _ L) 1) = f L :=
    fun L => by rw [Finsupp.linearCombination_single, one_smul]
  have hker : Submodule.span R (Directed.relKauffmanRelators o N ξ R a x) ≤
      LinearMap.ker (Finsupp.linearCombination R (Quot.lift f hiso')) := by
    rw [Submodule.span_le]
    rintro r (⟨Lp, Lm, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩ | ⟨L, T, hL, h, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_smul, map_add, hs, hs, hs,
        hs, hquad Lp Lm L0 Li h, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hs, hs, htwist L L' h, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, map_smul, hs, hs,
        hempty L T hL h, sub_self]
  refine ⟨(Submodule.span R (Directed.relKauffmanRelators o N ξ R a x)).liftQ
    (Finsupp.linearCombination R (Quot.lift f hiso')) hker, hs, ?_⟩
  intro Φ hΦ
  apply LinearMap.ext_on_range (span_range_mk_eq_top o N ξ R a x)
  intro L
  rw [hΦ L]
  exact (hs L).symm

/-! ### The quotient by the relations removing a trivial component -/

/-- The Kauffman skein relation modulo the relations removing a trivial component. -/
theorem mkQ_mk_add_mkQ_mk_eq {Lp Lm L0 Li : Directed.RelLink I N ξ}
    (h : Directed.IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1) :
    (trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x Lp) +
        (trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x Lm) =
      (x : R) • ((trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L0) +
        (trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x Li)) := by
  rw [← map_add, ← map_add, ← map_smul, mk_add_mk_eq o N ξ R a x h]

/-- The framing relation modulo the relations removing a trivial component. -/
theorem mkQ_mk_eq_smul_mkQ_mk {L L' : Directed.RelLink I N ξ}
    (h : Directed.IsRelFramingTwist o N ξ L.1 L'.1) :
    (trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L') =
      (a : R) • (trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L) := by
  rw [← map_smul, mk_eq_smul_mk o N ξ R a x h]

/-- The relation removing a trivial component holds modulo the submodule of these relations:
`[L ⊔ T₁] = ((a + a⁻¹) x⁻¹ - 1) [L]`. -/
theorem mkQ_mk_eq_of_isRelTrivialUnion {L L' : Directed.RelLink I N ξ}
    (h : Directed.IsRelTrivialUnion o N ξ L.1 L'.1) :
    (trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L') =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
        (trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L) := by
  have h0 : (trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L' -
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o N ξ R a x L) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨L, L', h, rfl⟩)
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

/-- The classes of relative framed links span the quotient of the relative Kauffman skein module
by the relations removing a trivial component. -/
theorem span_range_mkQ_mk_eq_top :
    Submodule.span R (Set.range fun L : Directed.RelLink I N ξ =>
      (trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L)) = ⊤ := by
  have h : (Set.range fun L : Directed.RelLink I N ξ =>
      (trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L)) =
      (trivialComponentRelations o N ξ R a x).mkQ '' Set.range (mk o N ξ R a x) :=
    (Set.range_comp _ _)
  rw [h, ← Submodule.map_span, span_range_mk_eq_top, Submodule.map_top, Submodule.range_mkQ]

/-- **Universal property of the quotient by the relations removing a trivial component.**  A
function `f` on relative framed links with values in an `R`-module which takes the same value on
isotopic links and satisfies `f L₊ + f L₋ = x • (f L₀ + f L∞)` for every Kauffman quadruple,
`f L⁽¹⁾ = a • f L` for every positive twist of the framing and
`f (L ⊔ T₁) = ((a + a⁻¹) x⁻¹ - 1) • f L` for every union with a trivial framed knot, is induced
by exactly one linear map on the quotient of the relative Kauffman skein module by the relations
removing a trivial component. -/
theorem existsUnique_linearMap_mkQ {P : Type*} [AddCommGroup P] [Module R P]
    (f : Directed.RelLink I N ξ → P)
    (hiso : ∀ L L' : Directed.RelLink I N ξ, Directed.RelBandIsotopic I N ξ L.1 L'.1 → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : Directed.RelLink I N ξ,
      Directed.IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1 →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : Directed.RelLink I N ξ,
      Directed.IsRelFramingTwist o N ξ L.1 L'.1 → f L' = (a : R) • f L)
    (htriv : ∀ L L' : Directed.RelLink I N ξ, Directed.IsRelTrivialUnion o N ξ L.1 L'.1 →
      f L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • f L) :
    ∃! Φ : (Directed.RelKauffmanSkeinModule o N ξ R a x ⧸
      trivialComponentRelations o N ξ R a x) →ₗ[R] P,
      ∀ L, Φ ((trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L)) = f L := by
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_linearMap o N ξ R a x f hiso hquad htwist
    fun L T _ h => by rw [htriv L T h, smul_smul, mul_trivialFactor]
  have hker : trivialComponentRelations o N ξ R a x ≤ LinearMap.ker Ψ := by
    refine Submodule.span_le.2 ?_
    rintro r ⟨L, L', h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hΨ, hΨ, htriv L L' h, sub_self]
  refine ⟨(trivialComponentRelations o N ξ R a x).liftQ Ψ hker, hΨ, ?_⟩
  intro Φ hΦ
  apply LinearMap.ext_on_range (span_range_mkQ_mk_eq_top o N ξ R a x)
  intro L
  rw [hΦ L]
  exact (hΨ L).symm

end Directed.RelKauffmanSkeinModule

end Skein
