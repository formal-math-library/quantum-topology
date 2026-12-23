import Canon.NumberTheory.Automorphic.TraceFormula.CuspidalDatum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity
import Canon.AlgebraicGeometry.Group.Reductive.Parabolic.Sanity
import Canon.Lemmas.ComplementaryLemmas.Automorphic.LeviFour

universe u

noncomputable section

open MeasureTheory Set AutomorphicForm Matrix.GeneralLinearGroup

namespace CuspidalDatumSanity

theorem set_cases {S : Type*} [Subsingleton S] (Θ : Set S) : Θ = ∅ ∨ Θ = univ := by
  rcases Θ.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · exact Or.inr (eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)

theorem map_equiv_eq_top_iff {N : Type*} [AddCommGroup N] [Module ℝ N] (e : N ≃ₗ[ℝ] N)
    (S : Submodule ℝ N) : S.map e.toLinearMap = ⊤ ↔ S = ⊤ := by
  constructor
  · intro h
    rw [← Submodule.comap_map_eq_of_injective (f := e.toLinearMap) e.injective S, h,
      Submodule.comap_top]
  · rintro rfl
    rw [Submodule.map_top]
    exact LinearEquiv.range e

theorem closure_bot_eq {Q : Type*} [MeasurableSpace Q] (μ : Measure Q) :
    (⊥ : Submodule ℂ (Lp ℂ 2 μ)).topologicalClosure = ⊥ :=
  IsClosed.submodule_topologicalClosure_eq (by rw [Submodule.bot_coe]; exact isClosed_singleton)

theorem isIrreducibleClosedSubspace_top {K : Type*} [Group K] (ρ : Representation ℂ K ℂ) :
    ρ.IsIrreducibleClosedSubspace ⊤ :=
  ⟨by rw [Submodule.top_coe]; exact isClosed_univ, top_ne_bot,
    fun g => by rw [Submodule.comap_top], fun W' _ _ _ => Ideal.eq_bot_or_top W'⟩

open Classical in
theorem relativeMultiplicity_empty {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) : b.relativeMultiplicity ∅ ∅ = 1 := by
  unfold RootPairing.Base.relativeMultiplicity
  rw [Finset.sum_eq_single ∅
    (fun Θ hΘ hne => absurd (by simpa using hΘ) hne) (fun h => (h (by simp)).elim),
    Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun e e' => ?_⟩, ⟨⟨LinearEquiv.refl ℝ _, 1, one_mem _, fun H => rfl⟩⟩⟩
  obtain ⟨e, v, hv, he⟩ := e
  obtain ⟨e', v', hv', he'⟩ := e'
  simp only [image_empty, RootPairing.reflectionSubgroup, Subgroup.closure_empty,
    Subgroup.mem_bot] at hv hv'
  subst hv hv'
  exact Subtype.ext (LinearEquiv.ext fun H => Subtype.ext ((he H).trans (he' H).symm))

/-- The simple root `e₁^* − e₂^*` of `GL(2)`. -/
def i₀ : (standardBase 2).support :=
  ⟨⟨(0, 1), by decide⟩, by simp [standardBase]⟩

theorem eq_i₀ (i : (standardBase 2).support) : i = i₀ := by
  obtain ⟨⟨⟨a, c⟩, hac⟩, hi⟩ := i
  simp only [standardBase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  apply Subtype.ext; apply Subtype.ext
  fin_cases a <;> fin_cases c <;> simp_all [i₀]

instance : Unique (standardBase 2).support := ⟨⟨i₀⟩, eq_i₀⟩

theorem gl2_root_apply (i : (standardBase 2).support) (H : Fin 2 → ℝ) :
    (rootPairing 2).toLinearMap ((rootPairing 2).root i.1) H = H 0 - H 1 := by
  rw [eq_i₀ i]; rfl

/-- `𝔞_Θ = 𝔞₀` exactly for `Θ = ∅` on `GL(2)`. -/
theorem vanishing_eq_top_iff (Θ : Set (standardBase 2).support) :
    (rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ) = ⊤ ↔ Θ = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
    have hm : (Pi.single 0 1 : Fin 2 → ℝ) ∈
        (rootPairing 2).rootVanishingSubspace (Subtype.val '' Θ) := h ▸ Submodule.mem_top
    simp only [RootPairing.rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker] at hm
    have := hm i.1 ⟨i, hi, rfl⟩
    rw [gl2_root_apply] at this
    simp at this
  · rintro rfl
    simp [RootPairing.rootVanishingSubspace]

instance : IsEmpty (standardBase 1).support :=
  ⟨fun ⟨⟨⟨a, c⟩, h⟩, _⟩ => h (Subsingleton.elim a c)⟩

theorem set_eq_empty₁ (Θ : Set (standardBase 1).support) : Θ = ∅ := Set.eq_empty_of_isEmpty Θ

/-- `G = ℤ/2`, written multiplicatively. -/
abbrev G₁ := Multiplicative (ZMod 2)

instance : MeasurableSpace G₁ := ⊤

instance : MeasurableSingletonClass G₁ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The non-identity element of `ℤ/2`. -/
def g₁ : G₁ := Multiplicative.ofAdd 1

theorem g₁_ne_one : g₁ ≠ 1 := by decide

theorem g₁_mul_self : g₁ * g₁ = 1 := by decide

/-- The indicator of `1 ∈ G`. -/
def δ₁ : G₁ → ℂ := fun g => if g = 1 then 1 else 0

/-- `M_P(𝔸)¹ = G` for every `P`. -/
abbrev L₀ : Set (standardBase 2).support → Subgroup G₁ := fun _ => ⊤

/-- `L²(M_P(ℚ)\M_P(𝔸)¹) = ℂ` for every `P`. -/
abbrev E₀ : Set (standardBase 2).support → Type := fun _ => ℂ

/-- The trivial action of `M_P(𝔸)¹` on `ℂ`. -/
abbrev R₀ : ∀ Θ, Representation ℂ (L₀ Θ) (E₀ Θ) := fun Θ => Representation.trivial ℂ (L₀ Θ) ℂ

/-- `L²_cusp = L²`. -/
abbrev C₀ : ∀ Θ, Submodule ℂ (E₀ Θ) := fun _ => ⊤

/-- `w_t = 1`. -/
abbrev w₀ : (rootPairing 2).weylGroup → G₁ := fun _ => 1

/-- The pair `(P₀, 1)`. -/
def pairEmpty : Σ Θ, Submodule ℂ (E₀ Θ) := ⟨∅, ⊤⟩

/-- The pair `(G, 1)`. -/
def pairUniv : Σ Θ, Submodule ℂ (E₀ Θ) := ⟨univ, ⊤⟩

/-- The pair `(P₀, 0)` (not a cuspidal pair: `σ = 0`). -/
def pairBot : Σ Θ, Submodule ℂ (E₀ Θ) := ⟨∅, ⊥⟩

/-- `{(P₀, 1)} ∈ X_G`. -/
def xEmpty : CuspidalDatum R₀ C₀ w₀ ⊤ univ :=
  Quot.mk _ ⟨pairEmpty, subset_univ _, le_top, isIrreducibleClosedSubspace_top _⟩

/-- `{(G, 1)} ∈ X_G`. -/
def xUniv : CuspidalDatum R₀ C₀ w₀ ⊤ univ :=
  Quot.mk _ ⟨pairUniv, subset_univ _, le_top, isIrreducibleClosedSubspace_top _⟩

/-- `{(P₀, 1)} ∈ X_{M_{P₀}}`. -/
def xLevi : CuspidalDatum R₀ C₀ w₀
    ((rootPairing 2).reflectionSubgroup (Subtype.val '' (∅ : Set (standardBase 2).support))) ∅ :=
  Quot.mk _ ⟨pairEmpty, Subset.rfl, le_top, isIrreducibleClosedSubspace_top _⟩

theorem rel_empty_iff {W' : Subgroup (rootPairing 2).weylGroup} {p q : Σ Θ, Submodule ℂ (E₀ Θ)}
    (h : CuspidalPairRel R₀ w₀ W' p q) : p.1 = ∅ ↔ q.1 = ∅ := by
  obtain ⟨t, -, ht, -⟩ := h
  rw [← vanishing_eq_top_iff, ← vanishing_eq_top_iff, ← ht, map_equiv_eq_top_iff]

theorem mk_eq_mk_empty_iff {W' : Subgroup (rootPairing 2).weylGroup}
    {ΘQ : Set (standardBase 2).support}
    {p q : {p : Σ Θ, Submodule ℂ (E₀ Θ) //
      p.1 ⊆ ΘQ ∧ p.2 ≤ C₀ p.1 ∧ (R₀ p.1).IsIrreducibleClosedSubspace p.2}}
    (h : (Quot.mk _ p : CuspidalDatum R₀ C₀ w₀ W' ΘQ) = Quot.mk _ q) :
    p.1.1 = ∅ ↔ q.1.1 = ∅ := by
  have hg := Quot.eqvGen_exact h
  clear h
  induction hg with
  | rel _ _ h => exact rel_empty_iff h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `G(ℚ)\G(𝔸)` a point: `Γ = G`. -/
abbrev Q₁ := Quotient (QuotientGroup.rightRel (⊤ : Subgroup G₁))

instance : Subsingleton Q₁ := ⟨fun a c => Quotient.inductionOn₂ a c fun _ _ =>
  Quotient.sound (QuotientGroup.rightRel_apply.2 (Subgroup.mem_top _))⟩

/-- The point mass on `G(ℚ)\G(𝔸)`. -/
abbrev μ₁ : Measure Q₁ := Measure.dirac (Quotient.mk _ 1)

theorem hμ₁ : ∀ y, MeasurePreserving ((⊤ : Subgroup G₁).rightCosetTranslate y) μ₁ μ₁ := fun y =>
  ⟨Subsingleton.measurable, by
    rw [Measure.map_dirac' Subsingleton.measurable, Subsingleton.elim
      ((⊤ : Subgroup G₁).rightCosetTranslate y (Quotient.mk _ 1)) (Quotient.mk _ 1)]⟩

/-- The constant `1 ∈ L²(G(ℚ)\G(𝔸))`. -/
def one₁ : Lp ℂ 2 μ₁ := (memLp_const (1 : ℂ)).toLp _

theorem one₁_ne_zero : one₁ ≠ 0 := by
  intro h
  have h1 : (one₁ : Q₁ → ℂ) =ᵐ[μ₁] fun _ => 1 := MemLp.coeFn_toLp _
  rw [h] at h1
  have h2 := (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ₁)).symm.trans h1
  have : (ae μ₁).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨_, hx⟩ := h2.exists
  exact zero_ne_one hx

theorem regularRep_one₁ (y : G₁) (φ : Lp ℂ 2 μ₁) :
    TraceFormula.quotientRegularRep (⊤ : Subgroup G₁) μ₁ hμ₁ y φ = φ := by
  have key : ∀ t (ht : MeasurePreserving t μ₁ μ₁), t = id →
      Lp.compMeasurePreservingₗ ℂ t ht φ = φ := by
    rintro t ht rfl; exact Lp.compMeasurePreserving_id_apply φ
  exact key _ _ (funext fun _ => Subsingleton.elim _ _)

/-- `Eψ(P₀, σ) = {1}`, `Eψ(G, σ) = ∅`. -/
def Eψ₁ : (Σ Θ, Submodule ℂ (E₀ Θ)) → Set (Lp ℂ 2 μ₁) := fun q => {φ | q.1 = ∅ ∧ φ = one₁}

/-- `σ = 1` on `M₁ = G`. -/
abbrev σ₁ : Representation ℂ (⊤ : Subgroup G₁) ℂ := Representation.trivial ℂ _ ℂ

/-- The right-invariant (constant) functions on `M₁ = G`. -/
def invariantFns : Submodule ℂ ((⊤ : Subgroup G₁) → ℂ) where
  carrier := {f | ∀ m y, f (y * m) = f y}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg m y => by simp only [Pi.add_apply, hf m y, hg m y]
  smul_mem' := fun c f hf m y => by simp only [Pi.smul_apply, hf m y]

/-- `D = {f | f(1) = 0}` on `M₁ = G`. -/
def D₁ : Submodule ℂ ((⊤ : Subgroup G₁) → ℂ) :=
  LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : (⊤ : Subgroup G₁) => ℂ) 1)

instance dualMeasurableSpace {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (P : RootPairing ι ℝ M N) (S : Set ι) :
    MeasurableSpace (Module.Dual ℝ (P.rootVanishingSubspace S)) := ⊤

instance {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (S : Set ι) :
    MeasurableSingletonClass (Module.Dual ℝ (P.rootVanishingSubspace S)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `dΛ` the point mass at `0` on `i𝔞_P^*`, `GL(1)`. -/
abbrev dΛ₁ : ∀ Θ : Set (standardBase 1).support,
    Measure (Module.Dual ℝ ((rootPairing 1).rootVanishingSubspace (Subtype.val '' Θ))) :=
  fun _ => Measure.dirac 0

/-- `H_P = ℂ`. -/
abbrev V₁ : Set (standardBase 1).support → Type := fun _ => ℂ

/-- The sign character `σ = sgn` of `M₁ = G = ℤ/2` on `ℂ`. -/
def σsign : Representation ℂ (⊤ : Subgroup G₁) ℂ where
  toFun m := if (m : G₁) = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' m n := by
    have h : ∀ a : G₁, a = 1 ∨ a = g₁ := by decide
    obtain ⟨a, -⟩ := m
    obtain ⟨c, -⟩ := n
    rcases h a with rfl | rfl <;> rcases h c with rfl | rfl <;>
      simp [g₁_ne_one, g₁_mul_self]

/-- The Hilbert basis `{1}` of `ℂ`. -/
def e₁ : HilbertBasis Unit ℂ ℂ := (OrthonormalBasis.singleton Unit ℂ).toHilbertBasis

section General

variable {G : Type*} [Group G] {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
  [Module ℝ N] {P : RootPairing ι ℝ M N} {b : P.Base} {L : Set b.support → Subgroup G}
  {E : Set b.support → Type*} [∀ Θ, AddCommGroup (E Θ)] [∀ Θ, Module ℂ (E Θ)]
  [∀ Θ, TopologicalSpace (E Θ)] (R : ∀ Θ, Representation ℂ (L Θ) (E Θ))
  (C : ∀ Θ, Submodule ℂ (E Θ)) (w : P.weylGroup → G)

/-- Reflexivity (`t = 1`, `w_1 = 1`): fails if the `𝔞`-condition or the intertwining is stated
with the wrong composition. Catalogue: nt-def-cuspidal-automorphic-datum. -/
theorem cuspidalPairRel_refl (hw : w 1 = 1) (W' : Subgroup P.weylGroup)
    (p : Σ Θ, Submodule ℂ (E Θ)) : CuspidalPairRel R w W' p p := by
  refine ⟨1, one_mem _, (Submodule.map_symm_eq_iff _).2 (Submodule.map_id _),
    ContinuousLinearEquiv.refl ℂ _, fun m m' hm f g hg => ?_⟩
  rw [hw, one_mul, inv_one, mul_one] at hm
  rw [Subtype.ext hm]
  exact hg

/-- The relation is transitive when `t ↦ w_t` is a homomorphism and `w_t` carries `M_P` into
`M_{P'}` for every `t` that carries `𝔞_P` onto `𝔞_{P'}`: the product of the two Weyl elements
carries the first parabolic subgroup to the third and matches the representations. It fails if one
of the two conditions is stated for the inverse element.
Catalogue: nt-def-cuspidal-automorphic-datum. -/
theorem cuspidalPairRel_trans (w : P.weylGroup →* G)
    (hL : ∀ (t : P.weylGroup) (Θ Θ' : Set b.support),
      (∀ H ∈ P.rootVanishingSubspace (Subtype.val '' Θ'),
        RootPairing.Equiv.coweightEquiv P P t.1 H ∈
          P.rootVanishingSubspace (Subtype.val '' Θ)) → ∀ m ∈ L Θ, w t * m * (w t)⁻¹ ∈ L Θ')
    (W' : Subgroup P.weylGroup) {p q r : Σ Θ, Submodule ℂ (E Θ)}
    (h : CuspidalPairRel R w W' p q) (h' : CuspidalPairRel R w W' q r) :
    CuspidalPairRel R w W' p r := by
  obtain ⟨t, ht, h1, e, he⟩ := h
  obtain ⟨t', ht', h1', e', he'⟩ := h'
  refine ⟨t' * t, mul_mem ht' ht, ?_, e.trans e', fun m m' hm f g hg => ?_⟩
  · rw [Submodule.map_symm_eq_iff] at h1 h1' ⊢
    rw [← h1, ← h1', ← Submodule.map_comp]
    rfl
  · have hmem : w t * m * (w t)⁻¹ ∈ L q.1 := hL t p.1 q.1 (fun H hH => by
      rw [← (Submodule.map_symm_eq_iff _).1 h1]
      exact Submodule.mem_map_of_mem hH) m m.2
    have h2 := he m ⟨_, hmem⟩ rfl f g hg
    have h3 : (m' : G) = w t' * (⟨_, hmem⟩ : L q.1) * (w t')⁻¹ := by
      rw [hm, map_mul]
      group
    exact he' ⟨_, hmem⟩ m' h3 (e f) (e g) h2

/-- With no cusp forms (`L²_cusp = 0`) there is no cuspidal datum: fails if the pairs are not
required to lie in `L²_cusp`. Catalogue: nt-def-cuspidal-automorphic-datum. -/
theorem isEmpty_cuspidalDatum_bot (W' : Subgroup P.weylGroup) (ΘQ : Set b.support) :
    IsEmpty (CuspidalDatum R (fun _ => ⊥) w W' ΘQ) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, -⟩ := Quot.exists_rep x
  exact p.2.2.2.2.1 (le_bot_iff.1 p.2.2.1)

/-- `X_{M_P} → X_G` is `Quot.map` of `(P₁ ∩ M_P, σ₁) ↦ (P₁, σ₁)`: fails if the image forgets
`σ₁`. Catalogue: nt-con-the-map-x-mp-x-g-induced-by-a-standard-parabolic-subgroup-p. -/
theorem induce_eq_quotMap (ΘP : Set b.support)
    (x : CuspidalDatum R C w (P.reflectionSubgroup (Subtype.val '' ΘP)) ΘP) :
    CuspidalDatum.induce R C w ΘP x =
      (Quot.map (fun p => ⟨p.1, subset_univ _, p.2.2⟩)
        (fun _ _ ⟨t, _, h⟩ => ⟨t, Subgroup.mem_top t, h⟩) :
        CuspidalDatum R C w (P.reflectionSubgroup (Subtype.val '' ΘP)) ΘP →
          CuspidalDatum R C w ⊤ univ) x :=
  rfl

end General

/-- A Weyl element `t` that maps `𝔞_P` onto `𝔞_{P'}` carries the representation of `M_P` on a
subspace `S` of a representation of `G` to the one of `M_{P'}` on `w_t S`. -/
theorem cuspidalPairRel_map {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} {b : P.Base} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] (L : Set b.support → Subgroup (V ≃L[ℂ] V))
    (R : ∀ Θ, Representation ℂ (L Θ) V) (hR : ∀ Θ (m : L Θ) v, R Θ m v = m.1 v)
    (w : P.weylGroup → V ≃L[ℂ] V) {t : P.weylGroup} {Θ Θ' : Set b.support}
    (h : (P.rootVanishingSubspace (Subtype.val '' Θ')).map
      (RootPairing.Equiv.coweightEquiv P P t.1).toLinearMap =
        P.rootVanishingSubspace (Subtype.val '' Θ)) (S : Submodule ℂ V) :
    CuspidalPairRel (E := fun _ => V) R w ⊤ ⟨Θ, S⟩ ⟨Θ', S.map (w t).toLinearEquiv.toLinearMap⟩ := by
  refine ⟨t, Subgroup.mem_top t, (Submodule.map_symm_eq_iff _).2 h, (w t).submoduleMap S,
    fun m m' hm f g hg => ?_⟩
  rw [hR] at hg ⊢
  rw [hm]
  change w t (g : V) = w t (m.1 ((w t).symm (w t (f : V))))
  rw [ContinuousLinearEquiv.symm_apply_apply, hg]

open ComplementaryLemmas.LeviFour in
/-- `GL(4)`, `P` of type `(1,1,2)` and `P'` of type `(1,2,1)`: the character `m ↦ m₁₁` of `M_P`
(the line through the first basis vector of `ℂ⁴`) is equivalent to the character `m ↦ m₄₄` of
`M_{P'}` (the line through the last one), by the Weyl element `(a,b,c,c) ↦ (b,c,c,a)`. No Weyl
element whose inverse maps `𝔞_P` onto `𝔞_{P'}` matches the two characters: it fails if the two
conditions are stated for an element and for its inverse.
Catalogue: nt-def-cuspidal-automorphic-datum. -/
theorem cuspidalPairRel_gl4 :
    CuspidalPairRel (b := standardBase 4) (L := levi) (E := fun _ => Space) rep matrix ⊤
      ⟨{β₃}, Submodule.span ℂ {Pi.single 0 1}⟩ ⟨{β₂}, Submodule.span ℂ {Pi.single 3 1}⟩ := by
  obtain ⟨t, ht⟩ := exists_perm_eq (finRotate 4)⁻¹
  have hσ : ∀ j : Fin 4, (perm t).symm j = j + 1 := fun j => by rw [ht]; fin_cases j <;> rfl
  convert cuspidalPairRel_map levi rep (fun _ _ _ => rfl) matrix (map_vanishing ht)
    (Submodule.span ℂ {Pi.single 0 1})
  rw [Submodule.map_span, Set.image_singleton]
  congr 2
  funext j
  change _ = matrix t (Pi.single 0 1) j
  rw [matrix_apply, hσ]
  fin_cases j <;> simp

/-- The toy pairs: `(P₀,1) ~ (P₀,1)`, `(P₀,1) ≁ (G,1)` (`𝔞₀ = ℝ²` is no Weyl image of the line
`𝔞_G`): fails if the `𝔞_P ↦ 𝔞_{P'}` condition is dropped.
Catalogue: nt-def-cuspidal-automorphic-datum. -/
theorem cuspidalPairRel_model :
    CuspidalPairRel R₀ w₀ ⊤ pairEmpty pairEmpty ∧ ¬ CuspidalPairRel R₀ w₀ ⊤ pairEmpty pairUniv :=
  ⟨cuspidalPairRel_refl R₀ w₀ rfl ⊤ pairEmpty,
    fun h => empty_ne_univ ((rel_empty_iff h).1 rfl).symm⟩

/-- `(P₀,1) ≁ (P₀,0)`: fails if the equivalence `σ ≃ σ'` is dropped.
Catalogue: nt-def-cuspidal-automorphic-datum. -/
theorem not_cuspidalPairRel_top_bot : ¬ CuspidalPairRel R₀ w₀ ⊤ pairEmpty pairBot := by
  rintro ⟨-, -, -, e, -⟩
  have h0 : ∀ x : pairBot.2, x = 0 := fun x => Subtype.ext ((Submodule.mem_bot ℂ).1 x.2)
  have h := e.injective ((h0 (e ⟨1, Submodule.mem_top⟩)).trans (h0 (e 0)).symm)
  exact one_ne_zero (congrArg Subtype.val h)

/-- `X_G` of the toy has two points: fails if all pairs are identified.
Catalogue: nt-def-cuspidal-automorphic-datum. -/
theorem xEmpty_ne_xUniv : xEmpty ≠ xUniv := fun h =>
  empty_ne_univ ((mk_eq_mk_empty_iff h).1 rfl).symm

/-- `{(P₀,1)} ∈ X_{M_{P₀}}` goes to `{(P₀,1)} ∈ X_G`.
Catalogue: nt-con-the-map-x-mp-x-g-induced-by-a-standard-parabolic-subgroup-p. -/
theorem induce_model : CuspidalDatum.induce R₀ C₀ w₀ ∅ xLevi = xEmpty ∧
    CuspidalDatum.induce R₀ C₀ w₀ ∅ xLevi ≠ xUniv :=
  ⟨rfl, xEmpty_ne_xUniv⟩

/-- Nothing of `X_{M_{P₀}}` lands on `{(G,1)}`: fails if the map moves `P₁`.
Catalogue: nt-con-the-map-x-mp-x-g-induced-by-a-standard-parabolic-subgroup-p. -/
theorem induce_empty_ne_xUniv (x : CuspidalDatum R₀ C₀ w₀
    ((rootPairing 2).reflectionSubgroup (Subtype.val '' (∅ : Set (standardBase 2).support))) ∅) :
    CuspidalDatum.induce R₀ C₀ w₀ ∅ x ≠ xUniv := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  intro h
  exact empty_ne_univ ((mk_eq_mk_empty_iff h).1 (subset_empty_iff.1 p.2.1)).symm

/-- `L²_χ = 0` for `χ ∋ (G,1)` (its `Eψ` is empty): fails if `L²_χ` is generated by the `Eψ` of
all pairs, not those in `χ`.
Catalogue: nt-def-the-subspace-l-g-q-g-a-attached-to-a-cuspidal-automorphic-da. -/
theorem cuspidalDatumSubspace_mk_univ (p : {p : Σ Θ, Submodule ℂ (E₀ Θ) //
    p.1 ⊆ univ ∧ p.2 ≤ C₀ p.1 ∧ (R₀ p.1).IsIrreducibleClosedSubspace p.2}) (hp : p.1.1 ≠ ∅) :
    cuspidalDatumSubspace R₀ C₀ w₀ hμ₁ Eψ₁ (Quot.mk _ p) = ⊥ := by
  unfold cuspidalDatumSubspace
  rw [Submodule.span_eq_bot.2, closure_bot_eq]
  rintro f ⟨q, hq, -, φ, ⟨hq1, -⟩, -⟩
  exact absurd ((mk_eq_mk_empty_iff hq).1 hq1) hp

/-- `L²_{(P₀,1)} = ℂ·1`. Catalogue:
nt-def-the-subspace-l-g-q-g-a-attached-to-a-cuspidal-automorphic-da. -/
theorem cuspidalDatumSubspace_xEmpty :
    cuspidalDatumSubspace R₀ C₀ w₀ hμ₁ Eψ₁ xEmpty = Submodule.span ℂ {one₁} := by
  rw [cuspidalDatumSubspace, ← (Submodule.span ℂ {one₁}).closed_of_finiteDimensional
    |>.submodule_topologicalClosure_eq]
  congr 2
  ext f
  constructor
  · rintro ⟨p, -, y, φ, ⟨-, rfl⟩, rfl⟩
    exact regularRep_one₁ y one₁
  · rintro rfl
    exact ⟨⟨pairEmpty, subset_univ _, le_top, isIrreducibleClosedSubspace_top _⟩, rfl, 1, one₁,
      ⟨rfl, rfl⟩, (regularRep_one₁ 1 one₁).symm⟩

/-- `L²_{(P₀,1)} ≠ L²_{(G,1)}`. Catalogue:
nt-def-the-subspace-l-g-q-g-a-attached-to-a-cuspidal-automorphic-da. -/
theorem cuspidalDatumSubspace_ne :
    cuspidalDatumSubspace R₀ C₀ w₀ hμ₁ Eψ₁ xEmpty ≠
      cuspidalDatumSubspace R₀ C₀ w₀ hμ₁ Eψ₁ xUniv := by
  rw [cuspidalDatumSubspace_xEmpty, xUniv, cuspidalDatumSubspace_mk_univ _ empty_ne_univ.symm,
    Ne, Submodule.span_singleton_eq_bot]
  exact one₁_ne_zero

/-- `1 ∈ L²_{P₀-cusp}`. Catalogue: nt-con-the-decomposition-of-l-g-q-g-a-by-cuspidal-support-p. -/
theorem one₁_mem_parabolicCuspidalSubspace_empty :
    one₁ ∈ parabolicCuspidalSubspace R₀ C₀ w₀ hμ₁ Eψ₁ (∅ : Set (standardBase 2).support) := by
  apply Submodule.le_topologicalClosure
  refine Submodule.mem_iSup_of_mem xEmpty (Submodule.mem_iSup_of_mem ⟨_, rfl, 1, ?_⟩ ?_)
  · exact Submodule.map_id _
  · rw [cuspidalDatumSubspace_xEmpty]; exact Submodule.mem_span_singleton_self _

/-- `L²_{G-cusp} = 0`: `{(P₀,1)}` has cuspidal support `{P₀}`, not `{G}`; fails if the sum runs
over all `χ`. Catalogue: nt-con-the-decomposition-of-l-g-q-g-a-by-cuspidal-support-p. -/
theorem parabolicCuspidalSubspace_univ :
    parabolicCuspidalSubspace R₀ C₀ w₀ hμ₁ Eψ₁ (univ : Set (standardBase 2).support) = ⊥ := by
  rw [parabolicCuspidalSubspace]
  refine (congrArg Submodule.topologicalClosure
    (iSup_eq_bot.2 fun χ => iSup_eq_bot.2 fun hχ => ?_)).trans (closure_bot_eq _)
  obtain ⟨p, rfl, t, ht⟩ := hχ
  refine cuspidalDatumSubspace_mk_univ p fun h => ?_
  have h1 : (rootPairing 2).rootVanishingSubspace
      (Subtype.val '' (univ : Set (standardBase 2).support)) = ⊤ := by
    rw [← ht, map_equiv_eq_top_iff, vanishing_eq_top_iff]; exact h
  exact empty_ne_univ ((vanishing_eq_top_iff _).1 h1).symm

section General

variable {G : Type*} [Group G] {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
  [Module ℝ N] {P : RootPairing ι ℝ M N} {b : P.Base} {L : Set b.support → Subgroup G}
  {E : Set b.support → Type*} [∀ Θ, AddCommGroup (E Θ)] [∀ Θ, Module ℂ (E Θ)]
  [∀ Θ, TopologicalSpace (E Θ)] (R : ∀ Θ, Representation ℂ (L Θ) (E Θ))
  (C : ∀ Θ, Submodule ℂ (E Θ)) (w : P.weylGroup → G)
  [MeasurableSpace G] {Γ : Subgroup G} {μ : Measure (Quotient (QuotientGroup.rightRel Γ))}
  (hμ : ∀ y, MeasurePreserving (Γ.rightCosetTranslate y) μ μ)
  (Eψ : (Σ Θ, Submodule ℂ (E Θ)) → Set (Lp ℂ 2 μ))

/-- `L²_disc = L²` gives `L²_{disc,χ} = L²_χ`: fails for `⊔` in place of `∩`.
Catalogue: nt-def-the-discrete-spectrum-component-l-disc-g-q-g-a-1. -/
theorem discreteDatumSubspace_top (χ : CuspidalDatum R C w ⊤ univ) :
    discreteDatumSubspace R C w hμ Eψ ⊤ χ = cuspidalDatumSubspace R C w hμ Eψ χ := by
  rw [discreteDatumSubspace, top_inf_eq]

/-- `L²_disc = 0` gives `L²_{disc,χ} = 0`.
Catalogue: nt-def-the-discrete-spectrum-component-l-disc-g-q-g-a-1. -/
theorem discreteDatumSubspace_bot (χ : CuspidalDatum R C w ⊤ univ) :
    discreteDatumSubspace R C w hμ Eψ ⊥ χ = ⊥ := by
  rw [discreteDatumSubspace, bot_inf_eq]

end General

/-- `L²_{disc,(P₀,1)} = ℂ·1` when `L²_disc = L²`.
Catalogue: nt-def-the-discrete-spectrum-component-l-disc-g-q-g-a-1. -/
theorem discreteDatumSubspace_model :
    discreteDatumSubspace R₀ C₀ w₀ hμ₁ Eψ₁ ⊤ xEmpty = Submodule.span ℂ {one₁} := by
  rw [discreteDatumSubspace_top, cuspidalDatumSubspace_xEmpty]

section General

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- `φ ∈ H_{P,cusp}` iff `φ ∈ H_P` and `m ↦ φ(mx)` lies in `D` for a.e. `x`: fails for the
translate `φ(xm)`.
Catalogue: nt-def-the-cuspidal-subspace-h-p-cusp-and-its-isotypic-pieces-h-p-c. -/
theorem mem_inducedFibreSubspace (HP : Submodule ℂ (G → ℂ)) {M₁ : Subgroup G}
    (D : Submodule ℂ (M₁ → ℂ)) (dx : Measure G) (φ : G → ℂ) :
    φ ∈ inducedFibreSubspace HP D dx ↔ φ ∈ HP ∧ ∀ᵐ x ∂dx, (fun m : M₁ => φ (m * x)) ∈ D :=
  Iff.rfl

/-- For `dx = 0` the a.e. condition is empty: `H_{P,cusp} = H_P`; fails if `H_P` is dropped.
Catalogue: nt-def-the-cuspidal-subspace-h-p-cusp-and-its-isotypic-pieces-h-p-c. -/
theorem inducedFibreSubspace_zero (HP : Submodule ℂ (G → ℂ)) {M₁ : Subgroup G}
    (D : Submodule ℂ (M₁ → ℂ)) : inducedFibreSubspace HP D 0 = HP := by
  refine inf_eq_left.2 fun φ _ => ?_
  show ∀ᵐ x ∂(0 : Measure G), _
  simp

/-- `H_{P,χ} ⊆ H_P`.
Catalogue: nt-def-the-subspace-h-p-and-the-orthogonal-and-algebraic-direct-sum. -/
theorem inducedDatumSubspace_le {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} {b : P.Base} {L : Set b.support → Subgroup G}
    {E : Set b.support → Type*} [∀ Θ, AddCommGroup (E Θ)] [∀ Θ, Module ℂ (E Θ)]
    [∀ Θ, TopologicalSpace (E Θ)] (R : ∀ Θ, Representation ℂ (L Θ) (E Θ))
    (C : ∀ Θ, Submodule ℂ (E Θ)) (w : P.weylGroup → G) (HP : Submodule ℂ (G → ℂ))
    (ΘP : Set b.support) {M₁ : Subgroup G}
    (Ddisc : CuspidalDatum R C w (P.reflectionSubgroup (Subtype.val '' ΘP)) ΘP →
      Submodule ℂ (M₁ → ℂ)) (dx : Measure G) (χ : CuspidalDatum R C w ⊤ univ) :
    inducedDatumSubspace R C w HP ΘP Ddisc dx χ ≤ HP :=
  fun _ h => (Submodule.mem_inf.1 h).1

/-- `I_{P,χ}(λ,f) = 0` for `dy = 0`. Catalogue: nt-not-the-operator-i-p-f. -/
theorem inducedDatumOperator_zero {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] (H : G → 𝔞)
    (ρP : Module.Dual ℝ 𝔞) (ν : 𝔞 →ₗ[ℝ] ℂ) (Hχ : Submodule ℂ (G → ℂ)) (f : G → ℂ) (φ : Hχ) :
    inducedDatumOperator H ρP ν Hχ f 0 φ = 0 := by
  funext x
  simp [inducedDatumOperator]

end General

/-- `D = {f(1) = 0}`, `dx = δ_g`: `φ ∈ H_{P,cusp}` iff `φ(g) = 0`.
Catalogue: nt-def-the-cuspidal-subspace-h-p-cusp-and-its-isotypic-pieces-h-p-c. -/
theorem inducedFibreSubspace_model (φ : G₁ → ℂ) :
    φ ∈ inducedFibreSubspace ⊤ D₁ (Measure.dirac g₁) ↔ φ g₁ = 0 := by
  show φ ∈ (⊤ : Submodule ℂ (G₁ → ℂ)) ∧
    (∀ᵐ x ∂Measure.dirac g₁, (fun m : (⊤ : Subgroup G₁) => φ (m * x)) ∈ D₁) ↔ _
  rw [ae_dirac_eq, Filter.eventually_pure]
  simp [D₁]

/-- The `σ = 1`-isotypic part consists of right-invariant functions.
Catalogue: nt-def-the-cuspidal-subspace-h-p-cusp-and-its-isotypic-pieces-h-p-c. -/
theorem isotypic_le_invariantFns (D : Submodule ℂ ((⊤ : Subgroup G₁) → ℂ)) :
    AutomorphicRepresentation.isotypicSubspace (fun m => σ₁ m)
      (fun m (f : (⊤ : Subgroup G₁) → ℂ) y => f (y * m)) D ≤ invariantFns := by
  refine iSup₂_le fun W hc => ?_
  obtain ⟨hW, e, -, he⟩ := hc
  intro f hf m y
  have := congrArg Subtype.val (he m ⟨f, hf⟩)
  simp only [Representation.trivial_apply, LinearEquiv.apply_symm_apply] at this
  exact congrFun this.symm y

/-- The constants are `σ = 1`-isotypic.
Catalogue: nt-def-the-cuspidal-subspace-h-p-cusp-and-its-isotypic-pieces-h-p-c. -/
theorem one_mem_isotypic : (fun _ => (1 : ℂ)) ∈ AutomorphicRepresentation.isotypicSubspace
    (fun m => σ₁ m) (fun m (f : (⊤ : Subgroup G₁) → ℂ) y => f (y * m)) ⊤ := by
  have h1 : (fun _ => (1 : ℂ)) ≠ (0 : (⊤ : Subgroup G₁) → ℂ) := fun h =>
    one_ne_zero (congrFun h 1)
  have hW : ∀ m : (⊤ : Subgroup G₁), ∀ f ∈ ℂ ∙ (fun _ => (1 : ℂ)),
      (fun y => f (y * m)) ∈ ℂ ∙ (fun _ : (⊤ : Subgroup G₁) => (1 : ℂ)) := by
    intro m f hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩
  refine Submodule.mem_iSup_of_mem (ℂ ∙ fun _ => (1 : ℂ)) (Submodule.mem_iSup_of_mem
    ⟨hW, LinearEquiv.toSpanNonzeroSingleton ℂ _ _ h1, le_top, fun m w => ?_⟩
    (Submodule.mem_span_singleton_self _))
  simp only [Representation.trivial_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨f, hf⟩ := w
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
  rfl

/-- `H_{P,cusp,1}` on `M₁ = G = ℤ/2` contains the constants and not the point indicator: fails if
the fibres are only required to be in `L²_cusp` (the `σ`-isotypic cut dropped).
Catalogue: nt-def-the-cuspidal-subspace-h-p-cusp-and-its-isotypic-pieces-h-p-c. -/
theorem cuspidalIsotypicInducedSubspace_model :
    (fun _ => (1 : ℂ)) ∈ cuspidalIsotypicInducedSubspace ⊤ σ₁ ⊤ (Measure.dirac (1 : G₁)) ∧
      δ₁ ∉ cuspidalIsotypicInducedSubspace ⊤ σ₁ ⊤ (Measure.dirac (1 : G₁)) := by
  constructor
  · refine ⟨Submodule.mem_top, ?_⟩
    show ∀ᵐ x ∂Measure.dirac (1 : G₁), _
    exact Filter.Eventually.of_forall fun _ => one_mem_isotypic
  · intro h
    have h2 := (Submodule.mem_inf.1 h).2
    change ∀ᵐ x ∂Measure.dirac (1 : G₁), _ at h2
    rw [ae_dirac_eq, Filter.eventually_pure] at h2
    have := isotypic_le_invariantFns ⊤ h2 ⟨g₁, Subgroup.mem_top g₁⟩ 1
    simp [δ₁, g₁_ne_one] at this

/-- `σ = sgn` does not occur in `D` = the constants on `M₁ = G = ℤ/2`, so for `dx = δ₁`
`H_{P,cusp,sgn} = {φ | φ = 0}`: the constant `1` is excluded. Fails if the `σ`-isotypic cut is
dropped (fibres only in `D`) or if it keeps every constituent of `D`.
Catalogue: nt-def-the-cuspidal-subspace-h-p-cusp-and-its-isotypic-pieces-h-p-c. -/
theorem cuspidalIsotypicInducedSubspace_sign :
    cuspidalIsotypicInducedSubspace ⊤ σsign invariantFns (Measure.dirac (1 : G₁)) = ⊥ := by
  have hiso : AutomorphicRepresentation.isotypicSubspace (fun m => σsign m)
      (fun m (f : (⊤ : Subgroup G₁) → ℂ) y => f (y * m)) invariantFns = ⊥ := by
    refine eq_bot_iff.2 (iSup₂_le fun W hc => ?_)
    obtain ⟨_hW, e, hWD, he⟩ := hc
    intro f hf
    have h1 := congrArg Subtype.val (he ⟨g₁, Subgroup.mem_top g₁⟩ ⟨f, hf⟩)
    have hσ : σsign ⟨g₁, Subgroup.mem_top g₁⟩ = -1 := if_neg (t := (1 : Module.End ℂ ℂ)) g₁_ne_one
    simp only [hσ, LinearMap.neg_apply, Module.End.one_apply, map_neg,
      LinearEquiv.apply_symm_apply, Submodule.coe_neg] at h1
    have hinv : (fun y => f (y * ⟨g₁, Subgroup.mem_top g₁⟩)) = f :=
      funext fun y => hWD hf _ y
    rw [hinv] at h1
    refine (Submodule.mem_bot ℂ).2 (funext fun y => ?_)
    have := congrFun h1 y
    simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
    linear_combination -this / 2
  refine eq_bot_iff.2 fun φ h => (Submodule.mem_bot ℂ).2 (funext fun x => ?_)
  have h2 := (Submodule.mem_inf.1 h).2
  change ∀ᵐ x ∂Measure.dirac (1 : G₁), _ at h2
  rw [ae_dirac_eq, Filter.eventually_pure, hiso] at h2
  have := congrFun ((Submodule.mem_bot ℂ).1 h2) ⟨x, Subgroup.mem_top x⟩
  simpa using this

/-- `H_{P₀,χ}` (`Ddisc = everything`, `dx = δ_1`): all of `H_P` for `χ = {(P₀,1)}`, and `0` for
`χ = {(G,1)}`, which no datum of `M_{P₀}` induces; fails if `χ_P ↦ χ` is not imposed.
Catalogue: nt-def-the-subspace-h-p-and-the-orthogonal-and-algebraic-direct-sum. -/
theorem inducedDatumSubspace_model :
    (fun _ => (1 : ℂ)) ∈ inducedDatumSubspace R₀ C₀ w₀ ⊤ ∅ (M₁ := (⊤ : Subgroup G₁))
      (fun _ => ⊤) (Measure.dirac 1) xEmpty ∧
    (fun _ => (1 : ℂ)) ∉ inducedDatumSubspace R₀ C₀ w₀ ⊤ ∅ (M₁ := (⊤ : Subgroup G₁))
      (fun _ => ⊤) (Measure.dirac 1) xUniv := by
  constructor
  · refine ⟨Submodule.mem_top, ?_⟩
    show ∀ᵐ x ∂Measure.dirac (1 : G₁), _
    refine Filter.Eventually.of_forall fun _ => ?_
    exact Submodule.mem_iSup_of_mem xLevi (Submodule.mem_iSup_of_mem rfl Submodule.mem_top)
  · intro h
    have h2 := (Submodule.mem_inf.1 h).2
    change ∀ᵐ x ∂Measure.dirac (1 : G₁), _ at h2
    rw [ae_dirac_eq, Filter.eventually_pure] at h2
    have hbot : (⨆ (χP) (_ : CuspidalDatum.induce R₀ C₀ w₀ ∅ χP = xUniv),
        (⊤ : Submodule ℂ ((⊤ : Subgroup G₁) → ℂ))) = ⊥ :=
      iSup_eq_bot.2 fun χP => iSup_eq_bot.2 fun hχ => absurd hχ (induce_empty_ne_xUniv χP)
    rw [hbot] at h2
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℂ).1 h2) 1)

/-- `I_{P,χ}(λ,f)φ(g) = ∫ f(y) φ(gy) dδ_g(y) = i·δ₁(g²) = i` for `f = i`, `H = ρ = λ = 0`: fails
for `conj f` (the adjoint) or a missing `f`. Catalogue: nt-not-the-operator-i-p-f. -/
theorem inducedDatumOperator_model :
    inducedDatumOperator (0 : G₁ → ℝ) 0 0 ⊤ (fun _ => Complex.I) (Measure.dirac g₁)
      ⟨δ₁, Submodule.mem_top⟩ g₁ = Complex.I := by
  simp only [inducedDatumOperator]
  rw [integral_dirac]
  show Complex.I * (δ₁ (g₁ * g₁) * Complex.exp _) = _
  simp [δ₁, g₁_mul_self]

section General

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} {b : P.Base}
  {V : Set b.support → Type*} [∀ Θ, NormedAddCommGroup (V Θ)] [∀ Θ, NormedSpace ℂ (V Θ)]
  [∀ Θ : Set b.support,
    MeasurableSpace (Module.Dual ℝ (P.rootVanishingSubspace (Subtype.val '' Θ)))]
  (dΛ : ∀ Θ : Set b.support, Measure (Module.Dual ℝ (P.rootVanishingSubspace (Subtype.val '' Θ))))

/-- `M(s,λ) = 0` forces `F = 0` (take `s = 1`): fails if the symmetry condition is dropped.
Catalogue: nt-def-hilbert-space-l-p-of-families-of-sections-for-an-associated. -/
theorem sectionFamilySpace_zero (𝔓 : Set (Set b.support)) :
    sectionFamilySpace dΛ (V := V) 𝔓 (fun _ _ _ _ => 0) = ⊥ := by
  refine eq_bot_iff.2 fun F hF => (Submodule.mem_bot ℂ).2 (funext fun Θ => funext fun μ => ?_)
  have := hF.2 Θ Θ (LinearEquiv.refl ℝ _) ⟨1, fun _ => rfl⟩ μ
  simpa using this

omit [∀ Θ, NormedSpace ℂ (V Θ)] in
/-- `‖0‖² = 0`. Catalogue: nt-def-hilbert-space-l-p-of-families-of-sections-for-an-associated. -/
theorem sectionFamilyNormSq_zero (𝔓 : Set (Set b.support)) :
    sectionFamilyNormSq dΛ (V := V) 𝔓 0 = 0 := by
  simp [sectionFamilyNormSq]

/-- `K_{P,χ} = 0` when every `B_{P₁,χ}` is empty.
Catalogue: nt-con-the-component-kernel-k-x-y-and-its-relative-version-k-p-x-y. -/
theorem datumKernel_empty {G : Type*} (ΘP : Set b.support)
    (Eis I : ∀ Θ : Set b.support, (P.rootVanishingSubspace (Subtype.val '' Θ) →ₗ[ℝ] ℂ) →
      (G → ℂ) → G → ℂ) (x y : G) : datumKernel dΛ ΘP (fun _ => ∅) Eis I x y = 0 := by
  simp [datumKernel]

end General

/-- `GL(1)`, `𝔓 = {G}`, `M = 1`: the constant family `1` lies in `L̂_𝔓`.
Catalogue: nt-def-hilbert-space-l-p-of-families-of-sections-for-an-associated. -/
theorem sectionFamilySpace_model :
    (fun _ _ => (1 : ℂ)) ∈ sectionFamilySpace dΛ₁ (V := V₁) {∅} (fun _ _ _ _ => LinearMap.id) :=
  ⟨fun _ => memLp_const _, fun _ _ _ _ _ => rfl⟩

/-- `GL(1)`, `n_G = 1`, `dΛ = δ₀`: `‖2‖² = 4`; fails for `‖F‖` in place of `‖F‖²`.
Catalogue: nt-def-hilbert-space-l-p-of-families-of-sections-for-an-associated. -/
theorem sectionFamilyNormSq_model :
    sectionFamilyNormSq dΛ₁ (V := V₁) {∅} (fun _ _ => (2 : ℂ)) = 4 := by
  have h : ∀ Θ Θ' : Set (standardBase 1).support, (standardBase 1).relativeMultiplicity Θ Θ' = 1 :=
    fun Θ Θ' => by rw [set_eq_empty₁ Θ, set_eq_empty₁ Θ']; exact relativeMultiplicity_empty _
  rw [sectionFamilyNormSq, finsum_unique, h, Nat.cast_one, inv_one, one_mul, integral_dirac]
  norm_num

open Classical in
/-- `GL(1)`, `B = {1}`, `E = id`, `I_{P,χ}(λ,f) = i·`: `K_χ(1,1) = i · conj 1 = i`; fails if the
conjugate is put on the `I_{P,χ}` factor.
Catalogue: nt-con-the-component-kernel-k-x-y-and-its-relative-version-k-p-x-y. -/
theorem datumKernel_model :
    datumKernel dΛ₁ ∅ (fun _ => {fun _ : G₁ => (1 : ℂ)}) (fun _ _ φ => φ)
      (fun _ _ φ => Complex.I • φ) 1 1 = Complex.I := by
  rw [datumKernel, Finset.sum_eq_single_of_mem ∅ ?_ fun Θ _ h => absurd (set_eq_empty₁ Θ) h,
    relativeMultiplicity_empty, Nat.cast_one, inv_one, one_mul, integral_dirac]
  · simp
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Subset.rfl⟩

section General

variable {G : Type*} [Group G] {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
  [Module ℝ N] {P : RootPairing ι ℝ M N} {b : P.Base}

/-- No cuspidal representation inside `0`: fails if `W ≤ L²_cusp` is dropped.
Catalogue: nt-not-oanis-anis-g-and-cusp-g. -/
theorem isEmpty_cuspidalSpectrum_bot {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (ρ : Representation ℂ G Y) : IsEmpty (CuspidalSpectrum ρ ⊥) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨W, -⟩ := Quot.exists_rep x
  exact W.2.2.2.1 (le_bot_iff.1 W.2.1)

/-- `f_G(π) = 0` for `dx = 0`. Catalogue:
nt-not-the-character-fg-and-multiplicity-ag-for-a-cuspidal-represen. -/
theorem cuspidalCharacter_zero [MeasurableSpace G] {H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis κ ℂ H) (π : Representation ℂ G H) (f : G → ℂ) :
    cuspidalCharacter e π 0 f = 0 := by
  simp [cuspidalCharacter]

end General

/-- `Π_cusp` of the trivial representation on `ℂ` is one point.
Catalogue: nt-not-oanis-anis-g-and-cusp-g. -/
theorem cuspidalSpectrum_model : Nonempty (CuspidalSpectrum (Representation.trivial ℂ G₁ ℂ) ⊤) ∧
    Subsingleton (CuspidalSpectrum (Representation.trivial ℂ G₁ ℂ) ⊤) := by
  refine ⟨⟨Quot.mk _ ⟨⊤, le_top, isIrreducibleClosedSubspace_top _⟩⟩, ⟨fun x y => ?_⟩⟩
  obtain ⟨W, rfl⟩ := Quot.exists_rep x
  obtain ⟨W', rfl⟩ := Quot.exists_rep y
  have hW : W = W' := Subtype.ext (((Ideal.eq_bot_or_top W.1).resolve_left W.2.2.2.1).trans
    ((Ideal.eq_bot_or_top W'.1).resolve_left W'.2.2.2.1).symm)
  rw [hW]

/-- `f_G(1) = ⟨1, ∫ i dδ₁ · 1⟩ = i`: fails if the inner product is taken in the other order
(giving `−i`). Catalogue: nt-not-the-character-fg-and-multiplicity-ag-for-a-cuspidal-represen. -/
theorem cuspidalCharacter_model : cuspidalCharacter e₁ (Representation.trivial ℂ G₁ ℂ)
    (Measure.dirac 1) (fun _ => Complex.I) = Complex.I := by
  rw [cuspidalCharacter, tsum_fintype]
  simp [e₁, RCLike.inner_apply]

end CuspidalDatumSanity

