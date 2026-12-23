/-
The relative Kauffman bracket skein module: classes of links, relations, universal property.
-/
import Canon.Lemmas.Skein.Relative.Directed

/-!
# Classes of relative framed links in the relative skein module

The class `Skein.Directed.RelSkeinModule.mk o N ξ R A L` of a relative framed link depends only on
the isotopy class of the link, the classes satisfy the two Kauffman bracket relations, and they span
the module.  The module has the expected universal property: a function of subsets which is constant
along isotopies of bands of relative framed links and satisfies the two relations is induced by
exactly one linear map.

## Main results

* `Skein.Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic`: relative framed links joined by an
  isotopy of bands have the same class.
* `Skein.Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple`, `mk_eq_of_isRelTrivialUnion`: the
  relations `L₊ = A L₀ + A⁻¹ L∞` and `L ⊔ O = -(A² + A⁻²) L`.
* `Skein.Directed.RelSkeinModule.span_mk_eq_top`, `induction_on`, `hom_ext`, `quotient_hom_ext`: the
  classes of the relative framed links span the module.
* `Skein.Directed.RelSkeinModule.lift`, `lift_mk`: the universal property.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

section Links

variable {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- An isotopy of bands starts at a relative framed link. -/
theorem Directed.RelBandIsotopic.isRelLink_fst {L L' : Set W}
    (h : Directed.RelBandIsotopic I N ξ L L') :
    Directed.IsRelLink I N ξ L := by
  obtain ⟨n, m, b, a, -, -, hp, hL, -⟩ := h
  exact ⟨n, m, b 0, a 0, hp 0 (left_mem_Icc.2 zero_le_one), hL⟩

/-- An isotopy of bands ends at a relative framed link. -/
theorem Directed.RelBandIsotopic.isRelLink_snd {L L' : Set W}
    (h : Directed.RelBandIsotopic I N ξ L L') :
    Directed.IsRelLink I N ξ L' := by
  obtain ⟨n, m, b, a, -, -, hp, -, hL'⟩ := h
  exact ⟨n, m, b 1, a 1, hp 1 (right_mem_Icc.2 zero_le_one), hL'⟩

/-- The link with the crossing in a skein triple of relative framed links is a relative framed
link. -/
theorem Directed.IsRelSkeinTriple.isRelLink_pos {o : Manifold.Orientation I W} {Lp L0 Li : Set W}
    (h : Directed.IsRelSkeinTriple o N ξ Lp L0 Li) : Directed.IsRelLink I N ξ Lp := by
  obtain ⟨-, -, φ, -, -, ⟨n, m, b, a, hp, hL, -⟩, -⟩ := h
  exact ⟨n, m, b, a, hp, hL⟩

/-- A function of subsets which is constant along isotopies of bands takes the same value on
isotopic relative framed links. -/
theorem Directed.RelIsotopic.apply_eq {M : Type*} {Φ : Set W → M}
    (hiso : ∀ L L', Directed.RelBandIsotopic I N ξ L L' → Φ L = Φ L')
    {L L' : Directed.RelLink I N ξ}
    (h : Directed.RelIsotopic I N ξ L L') : Φ L.1 = Φ L'.1 := by
  induction h with
  | rel L L' h => exact hiso _ _ h
  | refl L => rfl
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans ih'

end Links

namespace Directed.RelSkeinModule

variable (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a relative framed link is the image of the generator of its isotopy class. -/
theorem mk_eq_quotientMk {L : Set W} (h : Directed.IsRelLink I N ξ L) :
    mk o N ξ R A L = Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨L, h⟩) 1) :=
  dif_pos h

/-- A subset which is not a relative framed link has class zero. -/
theorem mk_eq_zero_of_not_isRelLink {L : Set W} (h : ¬ Directed.IsRelLink I N ξ L) :
    mk o N ξ R A L = 0 :=
  dif_neg h

/-- Isotopic relative framed links have the same class in the relative skein module. -/
theorem mk_eq_mk_of_relIsotopic {L L' : Directed.RelLink I N ξ}
    (h : Directed.RelIsotopic I N ξ L L') :
    mk o N ξ R A L.1 = mk o N ξ R A L'.1 := by
  have hc : (Quot.mk (Directed.RelIsotopic I N ξ) L) = Quot.mk (Directed.RelIsotopic I N ξ) L' :=
    Quot.sound h
  rw [mk_eq_quotientMk o N ξ R A L.2, mk_eq_quotientMk o N ξ R A L'.2, Subtype.coe_eta,
    Subtype.coe_eta, hc]

/-- Relative framed links joined by an isotopy of bands have the same class in the relative
skein module. -/
theorem mk_eq_mk_of_relBandIsotopic {L L' : Set W} (h : Directed.RelBandIsotopic I N ξ L L') :
    mk o N ξ R A L = mk o N ξ R A L' :=
  mk_eq_mk_of_relIsotopic o N ξ R A (L := ⟨L, h.isRelLink_fst⟩) (L' := ⟨L', h.isRelLink_snd⟩)
    (Relation.EqvGen.rel _ _ h)

/-- The Kauffman bracket skein relation: `L₊ = A L₀ + A⁻¹ L∞` in the relative skein module, for
a skein triple of relative framed links. -/
theorem mk_eq_of_isRelSkeinTriple {Lp L0 Li : Set W}
    (h : Directed.IsRelSkeinTriple o N ξ Lp L0 Li) :
    mk o N ξ R A Lp = (A : R) • mk o N ξ R A L0 + ((A⁻¹ : Rˣ) : R) • mk o N ξ R A Li := by
  have hrel : Finsupp.single (Quot.mk (Directed.RelIsotopic I N ξ) ⟨Lp, h.isRelLink_pos⟩) (1 : R) -
      (A : R) • Finsupp.single (Quot.mk _ ⟨L0, h.1⟩) 1 -
      ((A⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ ⟨Li, h.2.1⟩) 1 ∈
      Submodule.span R (Directed.relSkeinRelators o N ξ R A) :=
    Submodule.subset_span (Or.inl ⟨⟨Lp, h.isRelLink_pos⟩, ⟨L0, h.1⟩, ⟨Li, h.2.1⟩, h, rfl⟩)
  have key : (Submodule.Quotient.mk
      (Finsupp.single (Quot.mk (Directed.RelIsotopic I N ξ) ⟨Lp, h.isRelLink_pos⟩) (1 : R)) :
      (Directed.RelLinkClass I N ξ →₀ R) ⧸ Submodule.span R (Directed.relSkeinRelators o N ξ R A)) =
      (A : R) • Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨L0, h.1⟩) 1) +
        ((A⁻¹ : Rˣ) : R) • Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨Li, h.2.1⟩) 1) := by
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.eq, ← sub_sub]
    exact hrel
  rw [mk_eq_quotientMk o N ξ R A h.isRelLink_pos, mk_eq_quotientMk o N ξ R A h.1,
    mk_eq_quotientMk o N ξ R A h.2.1]
  exact key

/-- The relation removing a trivial component: `L ⊔ O = -(A² + A⁻²) L` in the relative skein
module, for the union of a relative framed link with a trivial framed knot. -/
theorem mk_eq_of_isRelTrivialUnion {L L' : Set W} (h : Directed.IsRelTrivialUnion o N ξ L L') :
    mk o N ξ R A L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • mk o N ξ R A L) := by
  have hrel : Finsupp.single (Quot.mk (Directed.RelIsotopic I N ξ) ⟨L', h.2.1⟩) (1 : R) +
      ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        Finsupp.single (Quot.mk _ ⟨L, h.1⟩) 1 ∈ Submodule.span R
          (Directed.relSkeinRelators o N ξ R A) :=
    Submodule.subset_span (Or.inr ⟨⟨L, h.1⟩, ⟨L', h.2.1⟩, h, rfl⟩)
  have key : (Submodule.Quotient.mk
      (Finsupp.single (Quot.mk (Directed.RelIsotopic I N ξ) ⟨L', h.2.1⟩) (1 : R)) :
      (Directed.RelLinkClass I N ξ →₀ R) ⧸ Submodule.span R (Directed.relSkeinRelators o N ξ R A)) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨L, h.1⟩) 1)) := by
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_neg, Submodule.Quotient.eq,
      sub_neg_eq_add]
    exact hrel
  rw [mk_eq_quotientMk o N ξ R A h.1, mk_eq_quotientMk o N ξ R A h.2.1]
  exact key

/-- The classes of the relative framed links span the relative skein module. -/
theorem span_mk_eq_top :
    Submodule.span R {x | ∃ L, Directed.IsRelLink I N ξ L ∧ x = mk o N ξ R A L} = ⊤ := by
  let π : (Directed.RelLinkClass I N ξ →₀ R) →ₗ[R] Directed.RelSkeinModule o N ξ R A :=
    (Submodule.span R (Directed.relSkeinRelators o N ξ R A)).mkQ
  have hπ : ∀ (c : Directed.RelLinkClass I N ξ) (r : R), π (Finsupp.single c r) ∈
      Submodule.span R {x | ∃ L, Directed.IsRelLink I N ξ L ∧ x = mk o N ξ R A L} := by
    intro c r
    obtain ⟨⟨L, hL⟩, rfl⟩ := Quot.exists_rep c
    have hsmul : Finsupp.single (Quot.mk (Directed.RelIsotopic I N ξ) ⟨L, hL⟩) r =
        r • Finsupp.single (Quot.mk (Directed.RelIsotopic I N ξ) ⟨L, hL⟩) (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨L, hL, (mk_eq_quotientMk o N ξ R A hL).symm⟩)
  refine top_unique fun x _ => ?_
  obtain ⟨v, rfl⟩ : ∃ v, π v = x := Submodule.Quotient.mk_surjective _ x
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  exact Submodule.sum_mem _ fun c _ => hπ c _

variable {o N ξ R A}

/-- To prove a property of all elements of the relative skein module it suffices to prove it
for the classes of the relative framed links and to show that it is preserved by sums and by
multiplication with scalars. -/
theorem induction_on {p : Directed.RelSkeinModule o N ξ R A → Prop}
    (x : Directed.RelSkeinModule o N ξ R A)
    (mk : ∀ L, Directed.IsRelLink I N ξ L → p (mk o N ξ R A L)) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (r : R) x, p x → p (r • x)) : p x := by
  have hx : x ∈ Submodule.span R
      {x | ∃ L, Directed.IsRelLink I N ξ L ∧ x = Directed.RelSkeinModule.mk o N ξ R A L} :=
    span_mk_eq_top o N ξ R A ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    exact mk L hL
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul r x _ hx => exact smul r x hx

/-- Two linear maps on the relative skein module which agree on the classes of the relative
framed links are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : Directed.RelSkeinModule o N ξ R A →ₗ[R] M}
    (h : ∀ L, Directed.IsRelLink I N ξ L → f (mk o N ξ R A L) = g (mk o N ξ R A L)) : f = g := by
  refine LinearMap.ext fun x => ?_
  induction x using induction_on with
  | mk L hL => exact h L hL
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

/-- Two linear maps on a quotient of the relative skein module which agree on the classes of
the relative framed links are equal. -/
theorem quotient_hom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {p : Submodule R (Directed.RelSkeinModule o N ξ R A)}
    {f g : (Directed.RelSkeinModule o N ξ R A ⧸ p) →ₗ[R] M}
    (h : ∀ L, Directed.IsRelLink I N ξ L → f (Submodule.Quotient.mk (mk o N ξ R A L)) =
      g (Submodule.Quotient.mk (mk o N ξ R A L))) : f = g :=
  Submodule.linearMap_qext _ (hom_ext fun L hL => h L hL)

section Lift

variable {M : Type*} [AddCommGroup M] [Module R M] (Φ : Set W → M)
  (hiso : ∀ L L', Directed.RelBandIsotopic I N ξ L L' → Φ L = Φ L')
  (htriple : ∀ Lp L0 Li, Directed.IsRelSkeinTriple o N ξ Lp L0 Li →
    Φ Lp = (A : R) • Φ L0 + ((A⁻¹ : Rˣ) : R) • Φ Li)
  (hunion : ∀ L L', Directed.IsRelTrivialUnion o N ξ L L' →
    Φ L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Φ L))

/-- **The universal property of the relative skein module.**  A function `Φ` of subsets of `W`
with values in an `R`-module which is constant along isotopies of bands of relative framed
links and satisfies the relations `Φ L₊ = A Φ L₀ + A⁻¹ Φ L∞` and `Φ (L ⊔ O) = -(A² + A⁻²) Φ L`
induces a linear map on the relative skein module; see `Skein.Directed.RelSkeinModule.lift_mk` for
its values on the classes of the relative framed links. -/
def lift : Directed.RelSkeinModule o N ξ R A →ₗ[R] M :=
  Submodule.liftQ (Submodule.span R (Directed.relSkeinRelators o N ξ R A))
    (Finsupp.linearCombination R
      (Quot.lift (fun L : Directed.RelLink I N ξ => Φ L.1) fun _ _ h => h.apply_eq hiso)) <| by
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

/-- The linear map induced by a function `Φ` of subsets sends the class of a relative framed
link `L` to `Φ L`. -/
theorem lift_mk {L : Set W} (hL : Directed.IsRelLink I N ξ L) :
    lift Φ hiso htriple hunion (mk o N ξ R A L) = Φ L := by
  rw [mk_eq_quotientMk o N ξ R A hL]
  exact (Submodule.liftQ_apply _ _ _).trans
    ((Finsupp.linearCombination_single R _ _).trans (one_smul R _))

end Lift

end Directed.RelSkeinModule

end Skein
