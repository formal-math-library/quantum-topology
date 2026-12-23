import Canon.NumberTheory.RationalPoints.Adelic
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic

universe u

noncomputable section

open CategoryTheory AbsoluteValue Filter Topology
open scoped RestrictedProduct

namespace AlgebraicGeometry.Scheme.AdelicSanity

/-- The place of `ℚ` of the `p`-adic absolute value `Rat.AbsoluteValue.padic p`. -/
def padicPlace (p : ℕ) [Fact p.Prime] : Place ℚ :=
  Place.mk (Rat.AbsoluteValue.padic p) ⟨p, by exact_mod_cast (Fact.out : p.Prime).ne_zero, by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime]
    push_cast
    exact inv_ne_one.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)⟩

/-- The chosen representative of `padicPlace p` is equivalent to the `p`-adic absolute value. -/
theorem out_padicPlace_isEquiv (p : ℕ) [Fact p.Prime] :
    (Quotient.out (s := placeSetoid ℚ) (padicPlace p)).1.IsEquiv (Rat.AbsoluteValue.padic p) :=
  Quotient.mk_out (s := placeSetoid ℚ) _

/-- `padicPlace p` is nonarchimedean. -/
theorem padicPlace_isNonarchimedean (p : ℕ) [Fact p.Prime] : (padicPlace p).IsNonarchimedean := by
  have h := out_padicPlace_isEquiv p
  intro x y
  have hna : Rat.AbsoluteValue.padic p (x + y) ≤
      max (Rat.AbsoluteValue.padic p x) (Rat.AbsoluteValue.padic p y) := by
    simp only [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.nonarchimedean
  rcases le_total (Rat.AbsoluteValue.padic p x) (Rat.AbsoluteValue.padic p y) with hxy | hxy
  · rw [max_eq_right hxy] at hna
    exact (h.le_iff_le.2 hna).trans le_sup_right
  · rw [max_eq_left hxy] at hna
    exact (h.le_iff_le.2 hna).trans le_sup_left

/-- Distinct primes give distinct places of `ℚ`. -/
theorem padicPlace_injective {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h : padicPlace p = padicPlace q) : p = q := by
  have he : (Rat.AbsoluteValue.padic p).IsEquiv (Rat.AbsoluteValue.padic q) := Quotient.exact h
  by_contra hpq
  have h1 : Rat.AbsoluteValue.padic p (p : ℚ) < 1 := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.padicNorm_p_lt_one_of_prime
  have h2 : Rat.AbsoluteValue.padic q (p : ℚ) = 1 := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_of_prime_of_ne (Ne.symm hpq)]
    simp only [Rat.cast_one]
  exact absurd (he.lt_one_iff.mp h1) (by rw [h2]; exact lt_irrefl 1)

/-- The `2`-adic and `3`-adic places of `ℚ` are distinct. -/
theorem padicPlace_two_ne_three : padicPlace 2 ≠ padicPlace 3 := fun h => by
  have := padicPlace_injective h
  omega

/-- The element `1/p` of the completion at `padicPlace p`. -/
def invPrime (p : ℕ) [Fact p.Prime] : (padicPlace p).Completion :=
  UniformSpace.Completion.coe' (WithAbs.toAbs _ ((p : ℚ)⁻¹))

/-- `1/p` is not in `O_v` at the place `v = padicPlace p`. -/
theorem inv_not_mem_completionIntegers (p : ℕ) [Fact p.Prime] :
    invPrime p ∉ (padicPlace p).completionIntegers := by
  unfold Place.completionIntegers
  rw [dif_pos (padicPlace_isNonarchimedean p)]
  intro hmem
  change ‖_‖ ≤ 1 at hmem
  have hn : ‖invPrime p‖ =
      (Quotient.out (s := placeSetoid ℚ) (padicPlace p)).1 ((p : ℚ)⁻¹) :=
    (UniformSpace.Completion.norm_coe (WithAbs.toAbs
      (Quotient.out (s := placeSetoid ℚ) (padicPlace p)).1 ((p : ℚ)⁻¹))).trans
      (WithAbs.norm_toAbs_eq _ _)
  have h := (out_padicPlace_isEquiv p).le_one_iff.mp (hn.symm.le.trans hmem)
  rw [map_inv₀, Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime] at h
  have h' : (p : ℝ) ≤ 1 := by
    simpa only [Nat.cast_le_one, Rat.cast_inv, Rat.cast_natCast, inv_inv] using h
  exact absurd h' (not_le.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt))

/-- The places `padicPlace p`, `p` prime, form an infinite set. -/
theorem infinite_range_padicPlace :
    (Set.range fun p : {p : ℕ // p.Prime} => haveI := Fact.mk p.2; padicPlace p.1).Infinite := by
  have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  refine Set.infinite_range_of_injective ?_
  rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
  have := Fact.mk hp
  have := Fact.mk hq
  exact Subtype.ext (padicPlace_injective (p := p) (q := q) hpq)

/-- `O_v` is open in `k_v` at every place `v` of every field `k`. -/
theorem isOpen_completionIntegers {K : Type*} [Field K] (v : Place K) :
    IsOpen (v.completionIntegers : Set v.Completion) := by
  unfold Place.completionIntegers
  split_ifs with h
  · have hna : ∀ a b : v.Completion, ‖a + b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by
      refine UniformSpace.Completion.induction_on₂ (p := fun a b => ‖a + b‖ ≤ max ‖a‖ ‖b‖) a b
        (isClosed_le (by fun_prop) (by fun_prop)) fun x y => ?_
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact h x.ofAbs y.ofAbs
    have : IsUltrametricDist v.Completion :=
      IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hna
    have hball : ({x | ‖x‖ ≤ 1} : Set v.Completion) = Metric.closedBall 0 1 := by
      ext; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    change IsOpen {x : v.Completion | ‖x‖ ≤ 1}
    rw [hball]
    exact IsUltrametricDist.isOpen_closedBall (0 : v.Completion) one_ne_zero
  · exact isOpen_univ

section Affine

variable {k A L : Type} [Field k] [CommRing A] [Algebra k A] [Field L] [Algebra k L]

/-- The `L`-point of `Spec A` given by a `k`-algebra map `A → L`. -/
def pointOf (g : A →ₐ[k] L) :
    ValuedPoints (Spec (.of A)) (Spec.map (CommRingCat.ofHom (algebraMap k A))) L :=
  ⟨Spec.map (CommRingCat.ofHom (g : A →+* L)), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, g.comp_algebraMap]⟩

omit [Algebra k A] in
/-- A regular function `a ∈ A = Γ(Spec A, ⊤)` evaluated at the point `Spec.map g` is `g a`. -/
theorem eval_of_eq_specMap {s : Spec (.of A) ⟶ Spec (.of k)} (p : ValuedPoints (Spec (.of A)) s L)
    (g : CommRingCat.of A ⟶ CommRingCat.of L) (hp : p.1 = Spec.map g) (a : A)
    (h : ⊤ ≤ p.1 ⁻¹ᵁ ⊤) :
    ValuedPoints.eval ((ΓSpecIso (.of A)).inv.hom a) p h = g.hom a := by
  obtain ⟨p, hp'⟩ := p
  obtain rfl : p = Spec.map g := hp
  change ((Spec.map g).appLE ⊤ ⊤ h ≫ (ΓSpecIso (.of L)).hom).hom ((ΓSpecIso (.of A)).inv.hom a) =
    g.hom a
  have e : (Spec.map g).appLE ⊤ ⊤ h = (Spec.map g).appTop := Scheme.Hom.appLE_eq_app _
  rw [e, ΓSpecIso_naturality]
  simp

end Affine

/-- Every point `q` of a scheme lies in `⊤(L)`. -/
theorem top_le_preimage_top {Y : Scheme} {R L : Type} [CommRing R] [Field L] [Algebra R L]
    {t : Y ⟶ Spec (.of R)} (q : ValuedPoints Y t L) : ⊤ ≤ q.1 ⁻¹ᵁ ⊤ :=
  (Scheme.Hom.preimage_top _).ge

/-- The affine line `𝔸¹_ℚ = Spec ℚ[t]` as a `ℚ`-scheme. -/
abbrev sLine : Spec (.of (Polynomial ℚ)) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))

/-- The coordinate `t ∈ Γ(𝔸¹, ⊤)`. -/
def tΓ : Γ(Spec (.of (Polynomial ℚ)), ⊤) := (ΓSpecIso (.of (Polynomial ℚ))).inv.hom Polynomial.X

/-- The chart `(⊤, {t})` of `𝔸¹_ℚ`: the model `Spec ℤ[t]`. -/
abbrev lineCharts : ∀ _ : Unit, Finset Γ(Spec (.of (Polynomial ℚ)), (fun _ : Unit => ⊤) ()) :=
  fun _ => {tΓ}

/-- The point `a ∈ 𝔸¹(L) = L`. -/
def linePoint (L : Type) [Field L] [Algebra ℚ L] (a : L) :
    ValuedPoints (Spec (.of (Polynomial ℚ))) sLine L :=
  pointOf (Polynomial.aeval a)

/-- The coordinate `t` takes the value `a` at the point `a ∈ 𝔸¹(L)`. -/
theorem eval_linePoint (L : Type) [Field L] [Algebra ℚ L] (a : L)
    (h : ⊤ ≤ (linePoint L a).1 ⁻¹ᵁ ⊤) :
    ValuedPoints.eval tΓ (linePoint L a) h = a :=
  (eval_of_eq_specMap (linePoint L a) _ rfl Polynomial.X h).trans (by simp)

/-- The two-point scheme `Spec (ℚ × ℚ)` as a `ℚ`-scheme. -/
abbrev sTwo : Spec (.of (ℚ × ℚ)) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))

/-- The idempotent `e = (1, 0) ∈ Γ(Spec (ℚ × ℚ), ⊤)`. -/
def eΓ : Γ(Spec (.of (ℚ × ℚ)), ⊤) := (ΓSpecIso (.of (ℚ × ℚ))).inv.hom (1, 0)

/-- The first point of `Spec (ℚ × ℚ)` over `L`. -/
def ptOne (L : Type) [Field L] [Algebra ℚ L] : ValuedPoints (Spec (.of (ℚ × ℚ))) sTwo L :=
  pointOf ((Algebra.ofId ℚ L).comp (AlgHom.fst ℚ ℚ ℚ))

/-- The second point of `Spec (ℚ × ℚ)` over `L`. -/
def ptTwo (L : Type) [Field L] [Algebra ℚ L] : ValuedPoints (Spec (.of (ℚ × ℚ))) sTwo L :=
  pointOf ((Algebra.ofId ℚ L).comp (AlgHom.snd ℚ ℚ ℚ))

/-- `e` is `1` at the first point. -/
theorem eval_ptOne (L : Type) [Field L] [Algebra ℚ L] (h : ⊤ ≤ (ptOne L).1 ⁻¹ᵁ ⊤) :
    ValuedPoints.eval eΓ (ptOne L) h = 1 :=
  (eval_of_eq_specMap (ptOne L) _ rfl (1, 0) h).trans (by simp)

/-- `e` is `0` at the second point. -/
theorem eval_ptTwo (L : Type) [Field L] [Algebra ℚ L] (h : ⊤ ≤ (ptTwo L).1 ⁻¹ᵁ ⊤) :
    ValuedPoints.eval eΓ (ptTwo L) h = 0 :=
  (eval_of_eq_specMap (ptTwo L) _ rfl (1, 0) h).trans (by simp)

/-- The two rational points of `Spec (ℚ × ℚ)` cannot approximate the first point at `v₁` and the
second at `v₂` simultaneously: a set `D` all of whose elements have components at `v₁` and `v₂`
coming from one rational point is not dense, once some `y₀` has components `(pt₁, pt₂)` there. -/
theorem not_dense_twoPoints {Y : Type} [TopologicalSpace Y] {D : Set Y} {v₁ v₂ : Place ℚ}
    (π₁ : Y → ValuedPoints (Spec (.of (ℚ × ℚ))) sTwo v₁.Completion)
    (π₂ : Y → ValuedPoints (Spec (.of (ℚ × ℚ))) sTwo v₂.Completion)
    (h₁ : Continuous π₁) (h₂ : Continuous π₂) (y₀ : Y) (hy₁ : π₁ y₀ = ptOne _)
    (hy₂ : π₂ y₀ = ptTwo _)
    (hD : ∀ y ∈ D, ∃ p : ValuedPoints (Spec (.of (ℚ × ℚ))) sTwo ℚ,
      (π₁ y).1 = Spec.map (CommRingCat.ofHom (algebraMap ℚ v₁.Completion)) ≫ p.1 ∧
      (π₂ y).1 = Spec.map (CommRingCat.ofHom (algebraMap ℚ v₂.Completion)) ≫ p.1) :
    ¬ Dense D := by
  intro hd
  let O₁ : Set (ValuedPoints (Spec (.of (ℚ × ℚ))) sTwo v₁.Completion) :=
    {q | ∃ h : ⊤ ≤ q.1 ⁻¹ᵁ ⊤, ValuedPoints.eval eΓ q h ∈ ({0}ᶜ : Set v₁.Completion)}
  let O₂ : Set (ValuedPoints (Spec (.of (ℚ × ℚ))) sTwo v₂.Completion) :=
    {q | ∃ h : ⊤ ≤ q.1 ⁻¹ᵁ ⊤, ValuedPoints.eval eΓ q h ∈ ({1}ᶜ : Set v₂.Completion)}
  have hO₁ : IsOpen O₁ :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨⊤, eΓ, _, isOpen_compl_singleton, rfl⟩
  have hO₂ : IsOpen O₂ :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨⊤, eΓ, _, isOpen_compl_singleton, rfl⟩
  have hy₀ : y₀ ∈ π₁ ⁻¹' O₁ ∩ π₂ ⁻¹' O₂ := by
    refine ⟨?_, ?_⟩
    · show ∃ h, _
      rw [hy₁]
      exact ⟨top_le_preimage_top _, by rw [eval_ptOne]; exact one_ne_zero⟩
    · show ∃ h, _
      rw [hy₂]
      exact ⟨top_le_preimage_top _, by rw [eval_ptTwo]; exact zero_ne_one⟩
  obtain ⟨y, ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩, hyD⟩ :=
    hd.inter_open_nonempty _ ((hO₁.preimage h₁).inter (hO₂.preimage h₂)) ⟨y₀, hy₀⟩
  obtain ⟨p, e₁, e₂⟩ := hD y hyD
  obtain ⟨G, hG⟩ := Spec.map_surjective p.1
  have E₁ := eval_of_eq_specMap (π₁ y) (G ≫ CommRingCat.ofHom (algebraMap ℚ v₁.Completion))
    (by rw [e₁, ← hG, Spec.map_comp]) (1, 0) k₁
  have E₂ := eval_of_eq_specMap (π₂ y) (G ≫ CommRingCat.ofHom (algebraMap ℚ v₂.Completion))
    (by rw [e₂, ← hG, Spec.map_comp]) (1, 0) k₂
  have hid : IsIdempotentElem (G.hom (1, 0)) := by
    unfold IsIdempotentElem
    rw [← map_mul]
    congr 1
    simp
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hid with h0 | h1
  · apply hk₁
    change ValuedPoints.eval ((ΓSpecIso (.of (ℚ × ℚ))).inv.hom (1, 0)) (π₁ y) k₁ = 0
    rw [E₁, CommRingCat.hom_comp, RingHom.comp_apply, h0, map_zero]
  · apply hk₂
    change ValuedPoints.eval ((ΓSpecIso (.of (ℚ × ℚ))).inv.hom (1, 0)) (π₂ y) k₂ = 1
    rw [E₂, CommRingCat.hom_comp, RingHom.comp_apply, h1, map_one]

/-- The point `Spec ℚ` as a `ℚ`-scheme, and its unique rational point. -/
def ptSelf : ValuedPoints (Spec (.of ℚ)) (𝟙 _) ℚ :=
  ⟨𝟙 _, by rw [Category.comp_id, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]⟩

/-- Every point of `Spec ℚ` over `L` comes from the rational point. -/
theorem eq_comp_ptSelf {L : Type} [Field L] [Algebra ℚ L]
    (q : ValuedPoints (Spec (.of ℚ)) (𝟙 _) L) :
    q.1 = Spec.map (CommRingCat.ofHom (algebraMap ℚ L)) ≫ ptSelf.1 :=
  ((Category.comp_id _).symm.trans q.2).trans (Category.comp_id _).symm

/-- On the affine line with the chart `(⊤, {t})`, the point `a ∈ k_v` lies in `X(O_v)` exactly when
`a ∈ O_v`.
Catalogue: nt-def-adelic-points-of-a-variety. -/
theorem mem_integralPoints_linePoint_iff (v : Place ℚ) (a : v.Completion) :
    linePoint _ a ∈ ValuedPoints.integralPoints v (fun _ : Unit => ⊤) lineCharts ↔
      a ∈ v.completionIntegers := by
  constructor
  · rintro ⟨_, h, H⟩
    rw [← eval_linePoint _ a h]
    exact H tΓ (Finset.mem_singleton_self _)
  · intro ha
    refine ⟨(), top_le_preimage_top _, fun g hg => ?_⟩
    rw [Finset.mem_singleton.mp hg, eval_linePoint]
    exact ha

/-- At the `2`-adic place, the point `1/2 ∈ 𝔸¹(ℚ₂)` is not in `𝔸¹(ℤ₂)`.
Catalogue: nt-def-adelic-points-of-a-variety. -/
theorem linePoint_invPrime_not_mem_integralPoints :
    linePoint _ (invPrime 2) ∉
      ValuedPoints.integralPoints (padicPlace 2) (fun _ : Unit => ⊤) lineCharts := by
  rw [mem_integralPoints_linePoint_iff]
  exact inv_not_mem_completionIntegers 2

/-- `𝔸¹(𝔸_ℚ)` is a proper restricted product: the family equal to a non-integral point at every
place where there is one is not an adelic point.
Catalogue: nt-def-adelic-points-of-a-variety. -/
theorem not_forall_exists_adelicPoint_line :
    ¬ ∀ y : (∀ v : Place ℚ, ValuedPoints (Spec (.of (Polynomial ℚ))) sLine v.Completion),
      ∃ x : AdelicPoints sLine (fun _ : Unit => ⊤) lineCharts, ∀ v, x v = y v := by
  classical
  intro H
  obtain ⟨x, hx⟩ := H fun v => linePoint _
    (if h : ∃ a : v.Completion, a ∉ v.completionIntegers then h.choose else 0)
  refine infinite_range_padicPlace ((Filter.eventually_cofinite.mp x.2).subset ?_)
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  have := Fact.mk hp
  have h : ∃ a : (padicPlace p).Completion, a ∉ (padicPlace p).completionIntegers :=
    ⟨_, inv_not_mem_completionIntegers p⟩
  show x (padicPlace p) ∉ ValuedPoints.integralPoints (padicPlace p) (fun _ : Unit => ⊤) lineCharts
  rw [hx, dif_pos h, mem_integralPoints_linePoint_iff]
  exact h.choose_spec

/-- Away from any finite set `S` of places, `𝔸¹(𝔸^S_ℚ)` is still a proper restricted product.
Catalogue: nt-def-strong-approximation. -/
theorem not_forall_exists_adelicPointAwayFrom_line (S : Finset (Place ℚ)) :
    ¬ ∀ y : (∀ v : ↥((S : Set (Place ℚ))ᶜ),
        ValuedPoints (Spec (.of (Polynomial ℚ))) sLine (v : Place ℚ).Completion),
      ∃ x : AdelicPointsAwayFrom sLine (fun _ : Unit => ⊤) lineCharts S, ∀ v, x v = y v := by
  classical
  intro H
  obtain ⟨x, hx⟩ := H fun v => linePoint _
    (if h : ∃ a : (v : Place ℚ).Completion, a ∉ (v : Place ℚ).completionIntegers then h.choose
      else 0)
  refine (infinite_range_padicPlace.sdiff S.finite_toSet)
    (((Filter.eventually_cofinite.mp x.2).image Subtype.val).subset ?_)
  rintro _ ⟨⟨⟨p, hp⟩, rfl⟩, hS⟩
  have := Fact.mk hp
  refine ⟨⟨padicPlace p, hS⟩, ?_, rfl⟩
  have h : ∃ a : (padicPlace p).Completion, a ∉ (padicPlace p).completionIntegers :=
    ⟨_, inv_not_mem_completionIntegers p⟩
  show x ⟨padicPlace p, hS⟩ ∉
    ValuedPoints.integralPoints (padicPlace p) (fun _ : Unit => ⊤) lineCharts
  rw [hx]
  show linePoint _ (if h : ∃ a : (padicPlace p).Completion, a ∉ (padicPlace p).completionIntegers
      then h.choose else 0) ∉ _
  rw [dif_pos h, mem_integralPoints_linePoint_iff]
  exact h.choose_spec

/-- Degenerate case: the point `X = Spec ℚ` with the chart `(⊤, ∅)` has exactly one adelic point.
Catalogue: nt-def-adelic-points-of-a-variety. -/
theorem nonempty_unique_adelicPoints_self :
    Nonempty (Unique (AdelicPoints (𝟙 (Spec (.of ℚ))) (fun _ : Unit => ⊤)
      (fun _ => (∅ : Finset Γ(Spec (.of ℚ), ⊤))))) :=
  ⟨{ default := ⟨fun v => ⟨Spec.map (CommRingCat.ofHom (algebraMap ℚ v.Completion)),
        Category.comp_id _⟩,
        Eventually.of_forall fun _ =>
          ⟨(), top_le_preimage_top _, fun g hg => (Finset.notMem_empty g hg).elim⟩⟩
     uniq := fun x => by
        ext v
        exact Subtype.ext ((eq_comp_ptSelf (x v)).trans (eq_comp_ptSelf _).symm) }⟩

/-- Degenerate case: the empty scheme has no adelic points over `ℚ` (which has a place), whatever
the finitely many charts.
Catalogue: nt-def-adelic-points-of-a-variety. -/
theorem isEmpty_adelicPoints_empty {J : Type} [Finite J] (U : J → (∅ : Scheme).Opens)
    (f : ∀ j, Finset Γ((∅ : Scheme), U j)) :
    IsEmpty (AdelicPoints (Scheme.emptyTo (Spec (.of ℚ))) U f) :=
  ⟨fun x => isEmptyElim ((x (padicPlace 2)).1.base (Nonempty.some inferInstance))⟩

/-- `X(O_v)` is open in `X(k_v)` for the analytic topology, for every `k`-scheme and every chart.
Catalogue: nt-def-adelic-points-of-a-variety. -/
theorem isOpen_integralPoints {k : Type u} [Field k] {X : Scheme.{u}} {s : X ⟶ Spec (.of k)}
    (v : Place k) {J : Type*} [Finite J] (U : J → X.Opens) (f : ∀ j, Finset Γ(X, U j)) :
    IsOpen (ValuedPoints.integralPoints (s := s) v U f) := by
  have e : ValuedPoints.integralPoints (s := s) v U f = ⋃ j,
      ({p : ValuedPoints X s v.Completion | ∃ h : ⊤ ≤ p.1 ⁻¹ᵁ U j,
          ValuedPoints.eval (1 : Γ(X, U j)) p h ∈
          (Set.univ : Set v.Completion)} ∩
        ⋂ g ∈ f j, {p : ValuedPoints X s v.Completion | ∃ h : ⊤ ≤ p.1 ⁻¹ᵁ U j,
          ValuedPoints.eval g p h ∈
          (v.completionIntegers : Set v.Completion)}) := by
    ext p
    constructor
    · rintro ⟨j, h, H⟩
      exact Set.mem_iUnion.2 ⟨j, ⟨h, trivial⟩, Set.mem_iInter₂.2 fun g hg => ⟨h, H g hg⟩⟩
    · intro hp
      obtain ⟨j, ⟨h, -⟩, H⟩ := Set.mem_iUnion.1 hp
      exact ⟨j, h, fun g hg => (Set.mem_iInter₂.1 H g hg).elim fun _ hh => hh⟩
  rw [e]
  refine isOpen_iUnion fun j => IsOpen.inter
    (TopologicalSpace.isOpen_generateFrom_of_mem ⟨U j, 1, _, isOpen_univ, rfl⟩)
    (isOpen_biInter_finset fun g _ => TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨U j, g, _, isOpen_completionIntegers v, rfl⟩)

/-- Agreement with Mathlib's restricted-product topology: in `X(𝔸)` with
`RestrictedProduct.topologicalSpace`, the subset `∏_v X(O_v)` is open, as in Poonen's basic opens
`∏_{v ∈ T} U_v × ∏_{v ∉ T} X(O_v)`.
Catalogue: nt-con-adelic-topology. -/
theorem isOpen_forall_mem_integralPoints {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) {J : Type*} [Finite J] (U : J → X.Opens) (f : ∀ j, Finset Γ(X, U j)) :
    IsOpen[RestrictedProduct.topologicalSpace _ _ Filter.cofinite]
      {x : AdelicPoints s U f | ∀ v, x v ∈ ValuedPoints.integralPoints v U f} :=
  RestrictedProduct.isOpen_forall_mem fun v => isOpen_integralPoints v U f

/-- The same for `X(𝔸^S)`: `∏_{v ∉ S} X(O_v)` is open in `X(𝔸^S)`.
Catalogue: nt-con-adelic-topology. -/
theorem isOpen_forall_mem_integralPoints_awayFrom {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) {J : Type*} [Finite J] (U : J → X.Opens) (f : ∀ j, Finset Γ(X, U j))
    (S : Finset (Place k)) :
    IsOpen {x : AdelicPointsAwayFrom s U f S |
      ∀ v : ↥((S : Set (Place k))ᶜ), x v ∈ ValuedPoints.integralPoints (v : Place k) U f} :=
  RestrictedProduct.isOpen_forall_mem fun v => isOpen_integralPoints (v : Place k) U f

/-- The chart `(⊤, ∅)` of `Spec (ℚ × ℚ)`, whose `X(O_v)` is all of `X(k_v)`. -/
theorem mem_integralPoints_twoPoints (v : Place ℚ)
    (q : ValuedPoints (Spec (.of (ℚ × ℚ))) sTwo v.Completion) :
    q ∈ ValuedPoints.integralPoints v (fun _ : Unit => ⊤)
      (fun _ => (∅ : Finset Γ(Spec (.of (ℚ × ℚ)), ⊤))) :=
  ⟨(), top_le_preimage_top _, fun g hg => (Finset.notMem_empty g hg).elim⟩

/-- The two-point scheme `Spec (ℚ × ℚ)` fails weak approximation.
Catalogue: nt-def-weak-approximation. -/
theorem not_satisfiesWeakApproximation_twoPoints : ¬ SatisfiesWeakApproximation sTwo := by
  classical
  intro hd
  refine not_dense_twoPoints (fun x => x (padicPlace 2)) (fun x => x (padicPlace 3))
    (continuous_apply _) (continuous_apply _)
    (fun v => if v = padicPlace 3 then ptTwo _ else ptOne _) (if_neg padicPlace_two_ne_three)
    (if_pos rfl) ?_ hd
  rintro _ ⟨p, hp⟩
  exact ⟨p, hp _, hp _⟩

/-- The point `Spec ℚ` satisfies weak approximation.
Catalogue: nt-def-weak-approximation. -/
theorem satisfiesWeakApproximation_self : SatisfiesWeakApproximation (𝟙 (Spec (.of ℚ))) :=
  Dense.mono (fun x _ => ⟨ptSelf, fun v => eq_comp_ptSelf (x v)⟩) dense_univ

/-- The two-point scheme `Spec (ℚ × ℚ)` fails adelic approximation.
Catalogue: nt-def-adelic-approximation. -/
theorem not_satisfiesAdelicApproximation_twoPoints :
    ¬ SatisfiesAdelicApproximation sTwo (fun _ : Unit => ⊤)
      (fun _ => (∅ : Finset Γ(Spec (.of (ℚ × ℚ)), ⊤))) := by
  classical
  intro hd
  refine not_dense_twoPoints
    (fun x : AdelicPoints sTwo (fun _ : Unit => ⊤) (fun _ => ∅) => x (padicPlace 2))
    (fun x => x (padicPlace 3)) (RestrictedProduct.continuous_eval _)
    (RestrictedProduct.continuous_eval _)
    ⟨fun v => if v = padicPlace 3 then ptTwo _ else ptOne _,
      Eventually.of_forall fun v => mem_integralPoints_twoPoints v _⟩
    (if_neg padicPlace_two_ne_three) (if_pos rfl) ?_ hd
  rintro _ ⟨p, hp⟩
  exact ⟨p, hp _, hp _⟩

/-- The point `Spec ℚ` satisfies adelic approximation.
Catalogue: nt-def-adelic-approximation. -/
theorem satisfiesAdelicApproximation_self :
    SatisfiesAdelicApproximation (𝟙 (Spec (.of ℚ))) (fun _ : Unit => ⊤)
      (fun _ => (∅ : Finset Γ(Spec (.of ℚ), ⊤))) :=
  Dense.mono (fun x _ => ⟨ptSelf, fun v => eq_comp_ptSelf (x v)⟩) dense_univ

/-- The two-point scheme `Spec (ℚ × ℚ)` fails strong approximation with respect to `S = ∅`.
Catalogue: nt-def-strong-approximation. -/
theorem not_satisfiesStrongApproximation_twoPoints :
    ¬ SatisfiesStrongApproximation sTwo (fun _ : Unit => ⊤)
      (fun _ => (∅ : Finset Γ(Spec (.of (ℚ × ℚ)), ⊤))) ∅ := by
  classical
  intro hd
  have hv : ∀ v : Place ℚ, v ∈ ((∅ : Finset (Place ℚ)) : Set (Place ℚ))ᶜ := fun v => by simp
  refine not_dense_twoPoints
    (fun x : AdelicPointsAwayFrom sTwo (fun _ : Unit => ⊤) (fun _ => ∅) ∅ =>
      x ⟨padicPlace 2, hv _⟩)
    (fun x => x ⟨padicPlace 3, hv _⟩) (RestrictedProduct.continuous_eval _)
    (RestrictedProduct.continuous_eval _)
    ⟨fun v => if (v : Place ℚ) = padicPlace 3 then ptTwo _ else ptOne _,
      Eventually.of_forall fun v => mem_integralPoints_twoPoints (v : Place ℚ) _⟩
    (if_neg padicPlace_two_ne_three) (if_pos rfl) ?_ hd
  rintro _ ⟨p, hp⟩
  exact ⟨p, hp _, hp _⟩

/-- The point `Spec ℚ`, over itself, satisfies strong approximation with respect to any finite
set of places `S`.
Catalogue: nt-def-strong-approximation. -/
theorem satisfiesStrongApproximation_self (S : Finset (Place ℚ)) :
    SatisfiesStrongApproximation (𝟙 (Spec (.of ℚ))) (fun _ : Unit => ⊤)
      (fun _ => (∅ : Finset Γ(Spec (.of ℚ), ⊤))) S :=
  Dense.mono (fun x _ => ⟨ptSelf, fun v => eq_comp_ptSelf (x v)⟩) dense_univ

end AlgebraicGeometry.Scheme.AdelicSanity

namespace MvPolynomial.AdelicSanity

/-- Over `ℤ₂` with `π = 2`, chasing denominators sends the equation `t/2 + 1` to `t`: scale by `2`
to get `t + 2`, then reduce.
Catalogue: nt-con-chasing-denominators. -/
theorem isLowbrowReduction_two :
    IsLowbrowReduction (R := ℤ_[2]) (K := ℚ_[2]) 2
      (fun _ : Unit => C (2⁻¹ : ℚ_[2]) * X () + 1) (fun _ => X ()) := by
  intro _
  refine ⟨1, X () + C 2, ?_, Or.inr ⟨Finsupp.single () 1, ?_⟩, ?_⟩
  · simp only [map_add, map_X, map_ofNat, zpow_one]
    rw [smul_eq_C_mul, mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel₀ two_ne_zero, C_1, one_mul,
      mul_one]
    exact congrArg _ (map_ofNat C 2).symm
  · rw [coeff_add, coeff_X, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, add_zero,
      if_pos rfl]
    exact isUnit_one
  · have h2 : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
      refine (IsLocalRing.mem_maximalIdeal _).2 (PadicInt.mem_nonunits.2 ?_)
      have := PadicInt.norm_p (p := 2)
      push_cast at this
      rw [this]
      norm_num
    rw [map_add, map_X, map_C, (IsLocalRing.residue_eq_zero_iff _).2 h2, C_0, add_zero]

/-- Chasing denominators never turns the equation `t` into the zero equation: the scaled equation
must keep a unit coefficient.
Catalogue: nt-con-chasing-denominators. -/
theorem not_isLowbrowReduction_zero :
    ¬ IsLowbrowReduction (R := ℤ_[2]) (K := ℚ_[2]) 2 (fun _ : Unit => X ()) (fun _ => 0) := by
  intro H
  obtain ⟨n, F, hF, hu, hg⟩ := H ()
  rcases hu with rfl | ⟨m, hm⟩
  · have := congrArg (coeff (Finsupp.single () 1)) hF
    rw [map_zero, coeff_zero, coeff_smul, coeff_X, smul_eq_mul, if_pos rfl, mul_one] at this
    exact zpow_ne_zero n (by simp : algebraMap ℤ_[2] ℚ_[2] 2 ≠ 0) this.symm
  · have := congrArg (coeff m) hg
    rw [coeff_zero, coeff_map, eq_comm, IsLocalRing.residue_eq_zero_iff] at this
    exact (IsLocalRing.mem_maximalIdeal _ |>.1 this) hm

/-- Degenerate case: over `ℤ₂`, the zero equation reduces to the zero equation, for every `π`.
Catalogue: nt-con-chasing-denominators. -/
theorem isLowbrowReduction_zero_zero (π : ℤ_[2]) :
    IsLowbrowReduction (K := ℚ_[2]) π (fun _ : Unit => (0 : MvPolynomial Unit ℚ_[2]))
      (fun _ => 0) := fun _ => ⟨0, 0, by simp, Or.inl rfl, by simp⟩

end MvPolynomial.AdelicSanity

