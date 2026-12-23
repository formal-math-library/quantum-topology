/-
Without marked points, the skein algebra of a marked surface is the skein algebra of the surface.
-/
import Canon.Skein.MarkedLinkMonoid
import Canon.Skein.Algebra
import Canon.Lemmas.Skein.MarkedSkeinStack

/-!
# The skein algebra of a surface without marked points

When the set of marked points is empty, a link of the marked surface `(F, ∅)` has no component
with end points: it is a framed link of the thickened surface `F × ℝ`, and conversely.  An
isotopy of such links is an isotopy of bands of framed links, the stack of two links is their
stack as framed links in the other order, and the skein relations are those of framed links.
Hence the skein module of `(F, ∅)`, the free module on the isotopy classes divided by the skein
relations, is the skein module of `F × ℝ`, and the products induced by stacking correspond with
the two factors exchanged: in a product of links of a marked surface the second factor lies on
top, in the skein algebra of `F` the first, so the skein algebra of `(F, ∅)` is the opposite of
the skein algebra of `F`.

This file does not depend on the definition of the skein module of a marked surface, whose
underlying module is the quotient that appears here.

## Main definitions and statements

* `Skein.MarkedLink.toFramedLink`, `Skein.FramedLink.toMarkedLink`: a link of `(F, ∅)` as a
  framed link of `F × ℝ`, and a framed link as a link of a marked surface.
* `Skein.MarkedLink.isotopic_iff_bandIsotopic`: isotopy of links of `(F, ∅)` is isotopy of bands.
* `Skein.MarkedLinkClass.linkClassEquiv`: the bijection of the monoids of isotopy classes, which
  exchanges the factors of a product, and `Skein.MarkedLinkClass.exists_mulEquiv_linkClass`.
* `Skein.RelatorAlgebra.quotientEquiv`: a bijection of monoids carrying relators onto relators
  induces a linear equivalence of the quotients, which exchanges the factors of a product when
  the bijection does.
* `Skein.image_markedSkeinRelators`: the skein relations of `(F, ∅)` are those of `F × ℝ`.
* `Skein.exists_linearEquiv_skeinModule`: the linear equivalence between the free module on the
  classes of links of `(F, ∅)` modulo the skein relations and the skein module of `F × ℝ`; it
  sends the class of a link to the class of the framed link with the same points and it
  exchanges the factors of a product.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### Quotients of monoid algebras by corresponding relators -/

namespace RelatorAlgebra

variable {R : Type*} [CommRing R] {Q Q' : Type*} (e : Q ≃ Q')
  (N : Submodule R (Q →₀ R)) (N' : Submodule R (Q' →₀ R))
  (h : N.map (Finsupp.domLCongr e : (Q →₀ R) ≃ₗ[R] (Q' →₀ R)).toLinearMap = N')

/-- A bijection of the basis vectors carrying one submodule of relators onto another induces a
linear equivalence of the quotients of the free modules. -/
def quotientEquiv : ((Q →₀ R) ⧸ N) ≃ₗ[R] ((Q' →₀ R) ⧸ N') :=
  Submodule.Quotient.equiv N N' (Finsupp.domLCongr e) h

/-- The induced equivalence of quotients sends the class of a basis vector to the class of the
corresponding basis vector. -/
theorem quotientEquiv_mk_single (q : Q) (r : R) :
    quotientEquiv e N N' h (Submodule.Quotient.mk (Finsupp.single q r)) =
      Submodule.Quotient.mk (Finsupp.single (e q) r) := by
  rw [quotientEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  simp

variable [Monoid Q] [Monoid Q']
  (hl : ∀ (q : Q) (x : Q →₀ R), x ∈ N → Finsupp.mapDomain (q * ·) x ∈ N)
  (hr : ∀ (q : Q) (x : Q →₀ R), x ∈ N → Finsupp.mapDomain (· * q) x ∈ N)
  (hl' : ∀ (q : Q') (x : Q' →₀ R), x ∈ N' → Finsupp.mapDomain (q * ·) x ∈ N')
  (hr' : ∀ (q : Q') (x : Q' →₀ R), x ∈ N' → Finsupp.mapDomain (· * q) x ∈ N')

/-- The linear equivalence of quotients induced by a bijection of monoids which exchanges the
factors of a product exchanges the factors of the products induced by the convolution
products. -/
theorem quotientEquiv_mul (he : ∀ a b, e (a * b) = e b * e a) (x y : (Q →₀ R) ⧸ N) :
    quotientEquiv e N N' h (mul N hl hr x y) =
      mul N' hl' hr' (quotientEquiv e N N' h y) (quotientEquiv e N N' h x) := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply, h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply, h₁, h₂]
    | single b s =>
      rw [mul_mk_single, quotientEquiv_mk_single, quotientEquiv_mk_single,
        quotientEquiv_mk_single, mul_mk_single, he, mul_comm s r]

end RelatorAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-! ### Links without end points -/

/-- Without marked points a parametrised link has no component with end points. -/
theorem IsMarkedLinkParam.eq_zero_of_empty {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsMarkedLinkParam I (∅ : Set F) c a) : m = 0 := by
  by_contra hm
  obtain ⟨p, hp, -⟩ := h.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ 0 (by simp)
  exact hp.2.2

/-- A family of pairwise disjoint embedded annuli, with no band with ends, parametrises a link of
the marked surface, whatever the marked points. -/
private theorem isMarkedLinkParam_of_isBandFamily {B : Set F} {n : ℕ}
    {c : Fin n → ℝ × ℝ → F × ℝ} (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) :
    IsMarkedLinkParam I B c (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) :=
  ⟨HalfPlaneBand.isBandSystem_elim0_right hc, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩

/-- Without marked points the set of points of a link is swept out by a family of pairwise
disjoint embedded annuli in the interior of the thickened surface. -/
theorem IsMarkedLink.exists_isBandFamily_of_empty {L : Set (F × ℝ)}
    (h : IsMarkedLink I (∅ : Set F) L) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ), IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b ∧ L = bandSet b := by
  obtain ⟨n, m, c, a, hP, rfl⟩ := h
  obtain rfl := hP.eq_zero_of_empty
  obtain rfl : a = Fin.elim0 := funext fun j => j.elim0
  exact ⟨n, c, hP.1.1, HalfPlaneBand.bandSystemSet_elim0_right c⟩

/-- A link of the surface without marked points, as a framed link of the thickened surface: it
has the same set of points. -/
def MarkedLink.toFramedLink [T2Space F] [IsManifold I ∞ F] (L : MarkedLink I (∅ : Set F)) :
    FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
  ⟨L.1, L.2.exists_isBandFamily_of_empty⟩

/-- The framed link of a link of the surface without marked points has the same set of points. -/
@[simp]
theorem MarkedLink.coe_toFramedLink [T2Space F] [IsManifold I ∞ F] (L : MarkedLink I (∅ : Set F)) :
    (L.toFramedLink : Set (F × ℝ)) = L.1 :=
  rfl

/-- A framed link of the thickened surface, as a link of the marked surface `(F, B)`: it has
the same set of points, and no component with end points. -/
def FramedLink.toMarkedLink (B : Set F) (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    MarkedLink I B :=
  ⟨K, by
    obtain ⟨n, c, hc, hK⟩ := K.exists_bands
    exact ⟨n, 0, c, Fin.elim0, isMarkedLinkParam_of_isBandFamily hc, by
      rw [HalfPlaneBand.bandSystemSet_elim0_right]; exact hK⟩⟩

/-- Without marked points, an isotopy of links of the marked surface is an isotopy of bands of
framed links of the thickened surface. -/
theorem MarkedLink.isotopic_iff_bandIsotopic [T2Space F] [IsManifold I ∞ F]
    {L L' : MarkedLink I (∅ : Set F)} :
    L.IsotopicB L' ↔ FramedLink.BandIsotopic L.toFramedLink L'.toFramedLink := by
  constructor
  · rintro ⟨n, m, c, a, hsm, hu, h0, h1⟩
    obtain rfl := (hu 0 ⟨le_rfl, zero_le_one⟩).eq_zero_of_empty
    have ha : ∀ u, a u = Fin.elim0 := fun u => funext fun j => j.elim0
    refine ⟨n, c, hsm.1, fun u hu' => (hu u hu').1.1, ?_, ?_⟩
    · rw [coe_toFramedLink, h0, ha 0, HalfPlaneBand.bandSystemSet_elim0_right]
    · rw [coe_toFramedLink, h1, ha 1, HalfPlaneBand.bandSystemSet_elim0_right]
  · rintro ⟨n, c, hsm, hfam, h0, h1⟩
    refine ⟨n, 0, c, fun _ => Fin.elim0, ⟨hsm, fun j => j.elim0⟩,
      fun u hu => isMarkedLinkParam_of_isBandFamily (hfam u hu), ?_, ?_⟩
    · rw [HalfPlaneBand.bandSystemSet_elim0_right]
      exact h0
    · rw [HalfPlaneBand.bandSystemSet_elim0_right]
      exact h1

/-! ### Isotopy classes -/

/-- Isotopic framed links of the thickened surface have the same isotopy class as links of the
surface without marked points. -/
theorem FramedLink.IsotopicB.mk_toMarkedLink_eq [T2Space F] [IsManifold I ∞ F]
    {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : K.IsotopicB K') :
    MarkedLinkClass.mk (K.toMarkedLink (∅ : Set F)) = MarkedLinkClass.mk (K'.toMarkedLink ∅) := by
  induction h with
  | rel K K' h => exact Quot.sound (MarkedLink.isotopic_iff_bandIsotopic.2 h)
  | refl K => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Without marked points, the isotopy classes of links of the marked surface are the isotopy
classes of framed links of the thickened surface: the class of a link is sent to the class of
the same set of points. -/
def MarkedLinkClass.linkClassEquiv [T2Space F] [IsManifold I ∞ F] :
    MarkedLinkClass I (∅ : Set F) ≃ LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) where
  toFun := Quot.lift
    (fun L => Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) L.toFramedLink)
    fun _ _ h => Quotient.sound
      (Relation.EqvGen.rel _ _ (MarkedLink.isotopic_iff_bandIsotopic.1 h))
  invFun := Quotient.lift (fun K => MarkedLinkClass.mk (K.toMarkedLink ∅))
    fun _ _ h => FramedLink.IsotopicB.mk_toMarkedLink_eq h
  left_inv x := by
    induction x using Quot.ind with | _ L => rfl
  right_inv x := by
    induction x using Quotient.ind with | _ K => rfl

/-- The correspondence between isotopy classes sends the class of a link of the surface without
marked points to the class of its framed link. -/
@[simp]
theorem MarkedLinkClass.linkClassEquiv_mk [T2Space F] [IsManifold I ∞ F]
    (L : MarkedLink I (∅ : Set F)) :
    MarkedLinkClass.linkClassEquiv (MarkedLinkClass.mk L) =
      Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) L.toFramedLink :=
  rfl

/-- The correspondence between isotopy classes exchanges the factors of a product: in a product
of classes of links of a marked surface the second factor lies on top, in a product of classes
of framed links the first. -/
theorem MarkedLinkClass.linkClassEquiv_mul [IsManifold I ∞ F] [T2Space F]
    (x y : MarkedLinkClass I (∅ : Set F)) :
    MarkedLinkClass.linkClassEquiv (x * y) =
      MarkedLinkClass.linkClassEquiv y * MarkedLinkClass.linkClassEquiv x := by
  induction x using Quot.ind with | _ L₁ =>
  induction y using Quot.ind with | _ L₂ => rfl

/-- Without marked points, the monoid of isotopy classes of links of the marked surface is
isomorphic to the opposite of the monoid of isotopy classes of framed links of the thickened
surface, the class of a link going to the class of the framed link with the same points. -/
theorem MarkedLinkClass.exists_mulEquiv_linkClass [IsManifold I ∞ F] [T2Space F] :
    ∃ e : MarkedLinkClass I (∅ : Set F) ≃* (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))ᵐᵒᵖ,
      ∀ (L : MarkedLink I (∅ : Set F)) (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (K : Set (F × ℝ)) = L.1 → e (MarkedLinkClass.mk L) =
          MulOpposite.op (Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) K) :=
  ⟨{ MarkedLinkClass.linkClassEquiv.trans MulOpposite.opEquiv with
      map_mul' := fun x y => congrArg MulOpposite.op (MarkedLinkClass.linkClassEquiv_mul x y) },
    fun L K h => by
      obtain rfl : L.toFramedLink = K := FramedLink.ext h.symm
      rfl⟩

/-! ### The skein relations -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

section Relations

variable {o : Manifold.Orientation I F}

/-- Without marked points, three links form a skein triple exactly when they do as framed links
of the thickened surface, with its orientation. -/
theorem MarkedLink.isSkeinTriple_iff_framedLink [T2Space F] {Lp L0 Li : MarkedLink I (∅ : Set F)} :
    MarkedLink.IsSkeinTriple o Lp L0 Li ↔ Skein.IsSkeinTriple (thickenedOrientation o)
      Lp.toFramedLink L0.toFramedLink Li.toFramedLink := by
  constructor
  · rintro ⟨φ, hφ, ⟨n, m, c, a, hP, hL, hover, hunder⟩, h1, h2, h3, h4, h5⟩
    obtain rfl := hP.eq_zero_of_empty
    obtain rfl : a = Fin.elim0 := funext fun j => j.elim0
    refine ⟨φ, hφ, ⟨n, c, hP.1.1, ?_, ?_, ?_⟩, h1, h2, h3, h4, h5⟩
    · rw [coe_toFramedLink, hL, HalfPlaneBand.bandSystemSet_elim0_right]
    · rcases hover with h | ⟨j, -⟩
      · exact h
      · exact j.elim0
    · rcases hunder with h | ⟨j, -⟩
      · exact h
      · exact j.elim0
  · rintro ⟨φ, hφ, ⟨n, b, hb, hL, hover, hunder⟩, h1, h2, h3, h4, h5⟩
    refine ⟨φ, hφ, ⟨n, 0, b, Fin.elim0, isMarkedLinkParam_of_isBandFamily hb, ?_, Or.inl hover,
      Or.inl hunder⟩, h1, h2, h3, h4, h5⟩
    rw [HalfPlaneBand.bandSystemSet_elim0_right]
    exact hL

/-- Without marked points, a link is the union of another with a trivial framed knot exactly
when this holds for them as framed links of the thickened surface. -/
theorem MarkedLink.isTrivialUnion_iff_framedLink [T2Space F] {L L' : MarkedLink I (∅ : Set F)} :
    MarkedLink.IsTrivialUnion o L L' ↔
      Skein.IsTrivialUnion (thickenedOrientation o) L.toFramedLink L'.toFramedLink :=
  Iff.rfl

end Relations

variable (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- Without marked points, the correspondence between isotopy classes carries the skein
relations of the marked surface onto the skein relations of the thickened surface. -/
theorem image_markedSkeinRelators [T2Space F] :
    (Finsupp.domLCongr (MarkedLinkClass.linkClassEquiv (I := I) (F := F)) :
        (MarkedLinkClass I (∅ : Set F) →₀ R) ≃ₗ[R] _) '' markedSkeinRelators o (∅ : Set F) R A =
      skeinRelators (thickenedOrientation o) R A := by
  ext x
  constructor
  · rintro ⟨_, ⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩, rfl⟩
    · refine Or.inl ⟨Lp.toFramedLink, L0.toFramedLink, Li.toFramedLink,
        MarkedLink.isSkeinTriple_iff_framedLink.1 h, ?_⟩
      simp only [map_sub, map_smul, Finsupp.domLCongr_single, MarkedLinkClass.linkClassEquiv_mk]
      rfl
    · refine Or.inr ⟨L.toFramedLink, L'.toFramedLink,
        MarkedLink.isTrivialUnion_iff_framedLink.1 h, ?_⟩
      simp only [map_add, map_smul, Finsupp.domLCongr_single, MarkedLinkClass.linkClassEquiv_mk]
      rfl
  · rintro (⟨Kp, K0, Ki, h, rfl⟩ | ⟨K, K', h, rfl⟩)
    · refine ⟨_, Or.inl ⟨Kp.toMarkedLink ∅, K0.toMarkedLink ∅, Ki.toMarkedLink ∅,
        MarkedLink.isSkeinTriple_iff_framedLink.2 h, rfl⟩, ?_⟩
      simp only [map_sub, map_smul, Finsupp.domLCongr_single, MarkedLinkClass.linkClassEquiv_mk]
      rfl
    · refine ⟨_, Or.inr ⟨K.toMarkedLink ∅, K'.toMarkedLink ∅,
        MarkedLink.isTrivialUnion_iff_framedLink.2 h, rfl⟩, ?_⟩
      simp only [map_add, map_smul, Finsupp.domLCongr_single, MarkedLinkClass.linkClassEquiv_mk]
      rfl

/-- Without marked points, the correspondence between isotopy classes carries the submodule of
skein relations of the marked surface onto that of the thickened surface. -/
theorem map_span_markedSkeinRelators [T2Space F] :
    (Submodule.span R (markedSkeinRelators o (∅ : Set F) R A)).map
        (Finsupp.domLCongr (MarkedLinkClass.linkClassEquiv (I := I) (F := F)) :
          (MarkedLinkClass I (∅ : Set F) →₀ R) ≃ₗ[R] _).toLinearMap =
      skeinSubmodule (thickenedOrientation o) R A := by
  rw [Submodule.map_span, skeinSubmodule]
  exact congrArg (Submodule.span R) (image_markedSkeinRelators o R A)

/-! ### The skein modules and their products -/

/-- Without marked points, the free module on the isotopy classes of links of the marked surface
`(F, ∅)` divided by the skein relations, which is the skein module of `(F, ∅)`, is isomorphic
to the skein module of the thickened surface `F × ℝ`: there is a linear equivalence which sends
the class of a link of `(F, ∅)` to the class of the framed link with the same points, and which
carries the product induced by the stacking of links of `(F, ∅)` to the product of the skein
algebra of `F` with the two factors exchanged: in the first product the second factor lies on
top, in the second the first. -/
theorem exists_linearEquiv_skeinModule [T2Space F] :
    ∃ e : ((MarkedLinkClass I (∅ : Set F) →₀ R) ⧸
        Submodule.span R (markedSkeinRelators o (∅ : Set F) R A)) ≃ₗ[R]
          SkeinModule (thickenedOrientation o) R A,
      (∀ (L : MarkedLink I (∅ : Set F)) (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (K : Set (F × ℝ)) = L.1 →
          e (Submodule.Quotient.mk (Finsupp.single (MarkedLinkClass.mk L) 1)) =
            SkeinModule.mk (thickenedOrientation o) R A K) ∧
      ∀ x y, e (RelatorAlgebra.mul _
          (mapDomain_mul_left_mem_span_markedSkeinRelators o (∅ : Set F) R A)
          (mapDomain_mul_right_mem_span_markedSkeinRelators o (∅ : Set F) R A) x y) =
        e y * e x := by
  refine ⟨RelatorAlgebra.quotientEquiv MarkedLinkClass.linkClassEquiv _ _
    (map_span_markedSkeinRelators o R A), fun L K h => ?_,
    RelatorAlgebra.quotientEquiv_mul _ _ _ _ _ _ _ _ MarkedLinkClass.linkClassEquiv_mul⟩
  obtain rfl : L.toFramedLink = K := FramedLink.ext h.symm
  exact RelatorAlgebra.quotientEquiv_mk_single MarkedLinkClass.linkClassEquiv _ _
    (map_span_markedSkeinRelators o R A) _ _

end Skein
