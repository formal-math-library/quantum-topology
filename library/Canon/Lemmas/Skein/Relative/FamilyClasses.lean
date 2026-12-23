/-
The relative Kauffman bracket skein module of a family of links: classes, relations, universal
property.
-/
import Canon.Skein.Relative.FamilyModule
import Canon.Lemmas.FurtherNotions.TransverseEnds.Classes

/-!
# Classes of links in the relative skein module of a family

The links of a family `𝓛` are the relative framed links which are isotopic to one in `𝓛`.  Their
classes in the skein module `Skein.FamilySkeinModule o N ξ R A 𝓛` depend only on the isotopy class,
satisfy the two Kauffman bracket relations and are spanned by the classes of the links in `𝓛`.  The
module has the expected universal property: a function of subsets which is constant along isotopies
of bands of links of the family and satisfies the two relations between these links is induced by
exactly one linear map.

## Main results

* `Skein.FamilySkeinModule.mk_eq_mk_of_relIsotopic`: isotopic relative framed links have the same
  class.
* `Skein.FamilySkeinModule.mk_eq_of_isRelSkeinTriple`, `mk_eq_of_isRelTrivialUnion`: the relations
  `L₊ = A L₀ + A⁻¹ L∞` and `L ⊔ O = -(A² + A⁻²) L`.
* `Skein.FamilySkeinModule.span_mk_eq_top`, `hom_ext`: the classes of the links in `𝓛` span the
  module.
* `Skein.FamilySkeinModule.lift`, `lift_mk`: the universal property.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein.FamilySkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

section Links

variable {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {𝓛 : Set (Set W)}

/-- A relative framed link in `𝓛`, as a link of the family `𝓛`. -/
def Link.ofMem {L : Set W} (hL : IsRelLink I N ξ L) (h : L ∈ 𝓛) : Link I N ξ 𝓛 :=
  ⟨⟨L, hL⟩, ⟨L, hL⟩, h, .refl _⟩

/-- A relative framed link which is isotopic to a link of the family `𝓛`, as a link of the
family. -/
def Link.ofIsotopic (L : Link I N ξ 𝓛) {L' : RelLink I N ξ} (h : RelIsotopic I N ξ L.1 L') :
    Link I N ξ 𝓛 :=
  ⟨L', L.2.imp fun _ hK => ⟨hK.1, hK.2.trans _ _ _ h⟩⟩

/-- A function of subsets which is constant along isotopies of bands of links of the family takes
the same value on isotopic links of the family. -/
theorem Link.apply_eq {M : Type*} {Φ : Set W → M}
    (hiso : ∀ L L' : Link I N ξ 𝓛, RelBandIsotopic I N ξ L.1.1 L'.1.1 → Φ L.1.1 = Φ L'.1.1)
    {L L' : Link I N ξ 𝓛} (h : RelIsotopic I N ξ L.1 L'.1) : Φ L.1.1 = Φ L'.1.1 := by
  have key : ∀ K K' : RelLink I N ξ, RelIsotopic I N ξ K K' →
      ((∃ K₀ : RelLink I N ξ, K₀.1 ∈ 𝓛 ∧ RelIsotopic I N ξ K₀ K) → Φ K.1 = Φ K'.1) ∧
      ((∃ K₀ : RelLink I N ξ, K₀.1 ∈ 𝓛 ∧ RelIsotopic I N ξ K₀ K') → Φ K.1 = Φ K'.1) := by
    intro K K' hKK'
    induction hKK' with
    | rel K K' hK =>
      exact ⟨fun hm => hiso ⟨K, hm⟩ (Link.ofIsotopic ⟨K, hm⟩ (.rel _ _ hK)) hK,
        fun hm => hiso (Link.ofIsotopic ⟨K', hm⟩ (.symm _ _ (.rel _ _ hK))) ⟨K', hm⟩ hK⟩
    | refl K => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm K K' _ ih => exact ⟨fun hm => (ih.2 hm).symm, fun hm => (ih.1 hm).symm⟩
    | trans K K' K'' h h' ih ih' =>
      refine ⟨fun hm => (ih.1 hm).trans (ih'.1 ?_), fun hm => (ih.2 ?_).trans (ih'.2 hm)⟩
      · exact (Link.ofIsotopic ⟨K, hm⟩ h).2
      · exact (Link.ofIsotopic ⟨K'', hm⟩ (.symm _ _ h')).2
  exact (key _ _ h).1 L.2

end Links

variable (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
  (R : Type*) [CommRing R] (A : Rˣ) (𝓛 : Set (Set W))

/-- The class of a link of the family is the image of the generator of its isotopy class. -/
theorem mk_eq_quotientMk (L : Link I N ξ 𝓛) :
    mk o N ξ R A 𝓛 L.1.1 = Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1) :=
  dif_pos ⟨L.1.2, L.2⟩

/-- A subset which is not a relative framed link isotopic to one in `𝓛` has class zero. -/
theorem mk_eq_zero {L : Set W} (h : ∀ L' : Link I N ξ 𝓛, L'.1.1 ≠ L) : mk o N ξ R A 𝓛 L = 0 :=
  dif_neg fun ⟨hL, hm⟩ => h ⟨⟨L, hL⟩, hm⟩ rfl

/-- Isotopic relative framed links have the same class in the skein module of a family. -/
theorem mk_eq_mk_of_relIsotopic {L L' : RelLink I N ξ} (h : RelIsotopic I N ξ L L') :
    mk o N ξ R A 𝓛 L.1 = mk o N ξ R A 𝓛 L'.1 := by
  by_cases hm : ∃ K : RelLink I N ξ, K.1 ∈ 𝓛 ∧ RelIsotopic I N ξ K L
  · have hc : (Quot.mk _ ⟨L, hm⟩ : LinkClass I N ξ 𝓛) = Quot.mk _ (Link.ofIsotopic ⟨L, hm⟩ h) :=
      Quot.sound h
    exact (mk_eq_quotientMk o N ξ R A 𝓛 ⟨L, hm⟩).trans <|
      (congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R))) hc).trans
        (mk_eq_quotientMk o N ξ R A 𝓛 (Link.ofIsotopic ⟨L, hm⟩ h)).symm
  · rw [mk_eq_zero o N ξ R A 𝓛 fun K hK => hm (by rw [← Subtype.ext hK]; exact K.2),
      mk_eq_zero o N ξ R A 𝓛 fun K hK => hm ?_]
    exact (Link.ofIsotopic K (by rw [Subtype.ext hK]; exact .symm _ _ h)).2

/-- Relative framed links joined by an isotopy of bands have the same class in the skein module of a
family. -/
theorem mk_eq_mk_of_relBandIsotopic {L L' : Set W} (h : RelBandIsotopic I N ξ L L') :
    mk o N ξ R A 𝓛 L = mk o N ξ R A 𝓛 L' :=
  mk_eq_mk_of_relIsotopic o N ξ R A 𝓛 (L := ⟨L, h.isRelLink_fst⟩) (L' := ⟨L', h.isRelLink_snd⟩)
    (.rel _ _ h)

/-- The Kauffman bracket skein relation `L₊ = A L₀ + A⁻¹ L∞` for a skein triple of links of the
family. -/
theorem mk_eq_of_isRelSkeinTriple {Lp L0 Li : Link I N ξ 𝓛}
    (h : IsRelSkeinTriple o N ξ Lp.1.1 L0.1.1 Li.1.1) :
    mk o N ξ R A 𝓛 Lp.1.1 =
      (A : R) • mk o N ξ R A 𝓛 L0.1.1 + ((A⁻¹ : Rˣ) : R) • mk o N ξ R A 𝓛 Li.1.1 := by
  let π : (LinkClass I N ξ 𝓛 →₀ R) →ₗ[R] FamilySkeinModule o N ξ R A 𝓛 :=
    (Submodule.span R (relators o N ξ R A 𝓛)).mkQ
  have key : π _ = 0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o N ξ R A 𝓛))).2
    (Submodule.subset_span (Or.inl ⟨Lp, L0, Li, h, rfl⟩))
  rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at key
  rw [mk_eq_quotientMk, mk_eq_quotientMk, mk_eq_quotientMk]
  exact key

/-- The relation `L ⊔ O = -(A² + A⁻²) L` for a link of the family and its union with a trivial
framed knot, if this union belongs to the family too. -/
theorem mk_eq_of_isRelTrivialUnion {L L' : Link I N ξ 𝓛}
    (h : IsRelTrivialUnion o N ξ L.1.1 L'.1.1) :
    mk o N ξ R A 𝓛 L'.1.1 =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • mk o N ξ R A 𝓛 L.1.1) := by
  let π : (LinkClass I N ξ 𝓛 →₀ R) →ₗ[R] FamilySkeinModule o N ξ R A 𝓛 :=
    (Submodule.span R (relators o N ξ R A 𝓛)).mkQ
  have key : π _ = 0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o N ξ R A 𝓛))).2
    (Submodule.subset_span (Or.inr ⟨L, L', h, rfl⟩))
  rw [map_add, map_smul, add_eq_zero_iff_eq_neg] at key
  rw [mk_eq_quotientMk, mk_eq_quotientMk]
  exact key

/-- The classes of the relative framed links in `𝓛` span the skein module of the family. -/
theorem span_mk_eq_top :
    Submodule.span R {x | ∃ L ∈ 𝓛, IsRelLink I N ξ L ∧ x = mk o N ξ R A 𝓛 L} = ⊤ := by
  let π : (LinkClass I N ξ 𝓛 →₀ R) →ₗ[R] FamilySkeinModule o N ξ R A 𝓛 :=
    (Submodule.span R (relators o N ξ R A 𝓛)).mkQ
  refine top_unique fun x _ => ?_
  obtain ⟨v, rfl⟩ : ∃ v, π v = x := Submodule.Quotient.mk_surjective _ x
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w hv hw => rw [map_add]; exact Submodule.add_mem _ (hv trivial) (hw trivial)
  | single c r =>
    obtain ⟨⟨L, K, hK, hKL⟩, rfl⟩ := Quot.exists_rep c
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨K.1, hK, K.2, ?_⟩)
    rw [mk_eq_mk_of_relIsotopic o N ξ R A 𝓛 hKL]
    exact (mk_eq_quotientMk o N ξ R A 𝓛 ⟨L, K, hK, hKL⟩).symm

variable {o N ξ R A 𝓛}

/-- Two linear maps on the skein module of a family which agree on the classes of the relative
framed links in `𝓛` are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : FamilySkeinModule o N ξ R A 𝓛 →ₗ[R] M}
    (h : ∀ L ∈ 𝓛, IsRelLink I N ξ L → f (mk o N ξ R A 𝓛 L) = g (mk o N ξ R A 𝓛 L)) : f = g :=
  LinearMap.ext_on (span_mk_eq_top o N ξ R A 𝓛) <| by
    rintro _ ⟨L, hm, hL, rfl⟩
    exact h L hm hL

section Lift

variable {M : Type*} [AddCommGroup M] [Module R M] (Φ : Set W → M)
  (hiso : ∀ L L' : Link I N ξ 𝓛, RelBandIsotopic I N ξ L.1.1 L'.1.1 → Φ L.1.1 = Φ L'.1.1)
  (htriple : ∀ Lp L0 Li : Link I N ξ 𝓛, IsRelSkeinTriple o N ξ Lp.1.1 L0.1.1 Li.1.1 →
    Φ Lp.1.1 = (A : R) • Φ L0.1.1 + ((A⁻¹ : Rˣ) : R) • Φ Li.1.1)
  (hunion : ∀ L L' : Link I N ξ 𝓛, IsRelTrivialUnion o N ξ L.1.1 L'.1.1 →
    Φ L'.1.1 = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Φ L.1.1))

/-- **The universal property of the relative skein module of a family.**  A function `Φ` of subsets
of `W` with values in an `R`-module which is constant along isotopies of bands of links of the
family and satisfies the relations `Φ L₊ = A Φ L₀ + A⁻¹ Φ L∞` and `Φ (L ⊔ O) = -(A² + A⁻²) Φ L`
between them induces a linear map; see `Skein.FamilySkeinModule.lift_mk` for its values on the
classes of the links of the family. -/
def lift : FamilySkeinModule o N ξ R A 𝓛 →ₗ[R] M :=
  Submodule.liftQ (Submodule.span R (relators o N ξ R A 𝓛))
    (Finsupp.linearCombination R
      (Quot.lift (fun L : Link I N ξ 𝓛 => Φ L.1.1) fun _ _ h => Link.apply_eq hiso h)) <| by
    refine Submodule.span_le.2 ?_
    rintro x (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
        Finsupp.linearCombination_single, one_smul]
      rw [htriple _ _ _ h]
      abel
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul,
        Finsupp.linearCombination_single, one_smul]
      rw [hunion _ _ h]
      abel

/-- The linear map induced by a function `Φ` of subsets sends the class of a link `L` of the family
to `Φ L`. -/
theorem lift_mk (L : Link I N ξ 𝓛) :
    lift Φ hiso htriple hunion (mk o N ξ R A 𝓛 L.1.1) = Φ L.1.1 := by
  rw [mk_eq_quotientMk o N ξ R A 𝓛 L]
  exact (Submodule.liftQ_apply _ _ _).trans
    ((Finsupp.linearCombination_single R _ _).trans (one_smul R _))

end Lift

end Skein.FamilySkeinModule
