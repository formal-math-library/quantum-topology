import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.CharacterVariety.CurveLift
import Canon.Other.Proofs.CharacterVariety.IdealPoint
import Canon.Other.Proofs.Lemmas.CharacterVariety.ConjugationInvariance
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Curves in the representation variety with a pole of a trace

When the character variety of a finitely generated group has a component of dimension at least
one, some trace function is non-constant on a component of the representation variety. A prime
maximal among those on whose zero set it is non-constant is a curve, and the function has a pole
at one of the ideal points of that curve.
-/

noncomputable section

namespace Canon.CharacterVariety

universe u

/-- An element of a `ℂ`-domain that is no constant is transcendental. -/
theorem transcendental_of_sub_ne_zero {A : Type u} [CommRing A] [IsDomain A] [Algebra ℂ A]
    {t : A} (ht : ∀ c : ℂ, t - algebraMap ℂ A c ≠ 0) : Transcendental ℂ t := fun h => by
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ t
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible h.isIntegral))
  exact ht c (by rw [hc, sub_self])

/-- A `ℂ`-algebra of finite type with a non-constant function `t` on the zero set of a prime has
a prime above that one which is a curve on which `t` is non-constant. -/
theorem exists_curve_ge {R : Type u} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (P : Ideal R) [P.IsPrime] (t : R) (ht : ∀ c : ℂ, t - algebraMap ℂ R c ∉ P) :
    ∃ Q : Ideal R, Q.IsPrime ∧ IsCurve Q ∧ P ≤ Q ∧ ∀ c : ℂ, t - algebraMap ℂ R c ∉ Q := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  obtain ⟨Q, ⟨hQp, hPQ, hQt⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance
    {Q : Ideal R | Q.IsPrime ∧ P ≤ Q ∧ ∀ c : ℂ, t - algebraMap ℂ R c ∉ Q}
    ⟨P, inferInstance, le_rfl, ht⟩
  refine ⟨Q, hQp, ⟨hQp, inferInstance, ?_⟩, hPQ, hQt⟩
  set τ : R ⧸ Q := Ideal.Quotient.mk Q t with hτ
  have hτ0 : ∀ c : ℂ, τ - algebraMap ℂ (R ⧸ Q) c ≠ 0 := fun c h => hQt c <| by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    exact h
  have hmeet : ∀ p : Ideal (R ⧸ Q), p ≠ ⊥ → p.IsPrime →
      ∃ c : ℂ, τ - algebraMap ℂ (R ⧸ Q) c ∈ p := by
    intro p hp hpp
    have hle : Q ≤ p.comap (Ideal.Quotient.mk Q) := fun x hx => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
      exact p.zero_mem
    by_contra hno
    push Not at hno
    refine hmax _ ⟨inferInstance, hPQ.trans hle, fun c hc => hno c ?_⟩ (hle.lt_of_ne fun he => ?_)
    · simpa [hτ] using hc
    · refine hp (eq_bot_iff.2 fun x hx => ?_)
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, he]
      exact hx
  have hle : Ring.KrullDimLE 1 (R ⧸ Q) := by
    refine Ring.krullDimLE_one_iff_of_noZeroDivisors.2 fun p hp hpp => ?_
    obtain ⟨c, hc⟩ := hmeet p hp hpp
    obtain ⟨q, hqm, hpq⟩ := p.exists_le_maximal hpp.ne_top
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact hqm
    exfalso
    set I : Ideal (R ⧸ Q) := Ideal.span {τ - algebraMap ℂ (R ⧸ Q) c} with hI
    have hIp : I ≤ p := (Ideal.span_singleton_le_iff_mem _).2 hc
    obtain ⟨s₀, hs₀, hs₀p⟩ := Ideal.exists_minimalPrimes_le hIp
    have hnot : ¬ (q : Set (R ⧸ Q)) ⊆
        ⋃ s ∈ (↑(I.finite_minimalPrimes_of_isNoetherianRing (R ⧸ Q)).toFinset :
          Set (Ideal (R ⧸ Q))), s := by
      intro hsub
      obtain ⟨s, hs, hqs⟩ := (Ideal.subset_union_prime (f := fun s : Ideal (R ⧸ Q) => s) s₀ s₀
        fun s hs _ _ => ((Set.Finite.mem_toFinset _).1 hs : s ∈ I.minimalPrimes).1.1).1 hsub
      have hs' : s ∈ I.minimalPrimes := (Set.Finite.mem_toFinset _).1 hs
      have hsp : s ≤ p := hs'.2 ⟨hpp, hIp⟩ (hpq.trans hqs)
      exact hlt.not_ge (le_trans hqs hsp)
    obtain ⟨x, hxq, hxs⟩ := Set.not_subset.1 hnot
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset, not_exists] at hxs
    obtain ⟨p', hp', hp'q⟩ :=
      Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem q).2 hxq)
    have hxp' : x ∈ p' := (Ideal.span_singleton_le_iff_mem p').1 hp'.1.2
    have hp'0 : p' ≠ ⊥ := fun h => hxs s₀ hs₀ <| by
      rw [h, Ideal.mem_bot] at hxp'
      rw [hxp']
      exact s₀.zero_mem
    obtain ⟨c', hc'⟩ := hmeet p' hp'0 hp'.1.1
    have hcc : c' = c := by
      by_contra hne
      refine hqm.ne_top (q.eq_top_of_isUnit_mem (x := algebraMap ℂ (R ⧸ Q) (c' - c)) ?_
        ((IsUnit.mk0 _ (sub_ne_zero.2 hne)).map _))
      convert q.sub_mem (hpq hc) (hp'q hc') using 1
      rw [map_sub]
      ring
    subst hcc
    have := hp'.1.1
    obtain ⟨s, hs, hsp'⟩ :=
      Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem p').2 hc' : I ≤ p')
    have hslt : s < p' := hsp'.lt_of_ne fun h => hxs s hs (h ▸ hxp')
    have hs0 : ⊥ < s := bot_lt_iff_ne_bot.2 fun h => hτ0 c' <| by
      simpa [h, hI] using hs.1.2 (Ideal.subset_span rfl)
    have := hs.1.1
    have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p' hp'
    have h2 := Ideal.height_strict_mono_of_isPrime_of_isPrime hslt
    have h3 := Ideal.height_strict_mono_of_isPrime_of_isPrime hs0
    rw [Ideal.height_bot] at h3
    exact absurd (h2.trans_le h1) (not_lt.2 (Order.one_le_iff_pos.2 h3))
  refine le_antisymm (Ring.krullDimLE_iff.1 hle) ?_
  have hnf : ¬ IsField (R ⧸ Q) := fun hF => by
    let := hF.toField
    have : Module.Finite ℂ (R ⧸ Q) := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ Q)
    have : Algebra.IsAlgebraic ℂ (R ⧸ Q) := Algebra.IsAlgebraic.of_finite ℂ _
    exact transcendental_of_sub_ne_zero hτ0 (Algebra.IsAlgebraic.isAlgebraic τ)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (R ⧸ Q)
  have hpos := Ideal.height_strict_mono_of_isPrime_of_isPrime (Ideal.bot_lt_of_maximal m hnf)
  rw [Ideal.height_bot] at hpos
  exact le_trans (WithBot.coe_le_coe.2 (Order.one_le_iff_pos.2 hpos))
    Ideal.height_le_ringKrullDim_of_isPrime

variable {G : Type u} [Group G]

/-- A finitely generated group whose character variety has a component of positive dimension has
a curve of representations with an ideal point at which some trace has a pole. -/
theorem exists_idealPoint_trace_pole [Group.FG G]
    (h : ∃ P ∈ componentIdeals G, 1 ≤ subvarietyDim G P) :
    ∃ (Q : Ideal (representationRing G)) (_ : Q.IsPrime) (y : ValuationSubring Q.ResidueField),
      IsIdealPoint Q y ∧
        ∃ g : G, (tautologicalRepresentation Q g : Matrix (Fin 2) (Fin 2) _).trace ∉ y := by
  obtain ⟨S, hS⟩ := Group.fg_iff.1 ‹Group.FG G›
  obtain ⟨n, a, rfl⟩ := Set.Finite.fin_embedding hS.2
  have : Algebra.FiniteType ℂ (representationRing G) := finiteType_representationRing hS.1
  have : IsNoetherianRing (representationRing G) :=
    Algebra.FiniteType.isNoetherianRing ℂ (representationRing G)
  obtain ⟨P, hP, hdim⟩ := h
  have hPp : P.IsPrime := hP.1.1
  -- some trace function is non-constant on the component
  obtain ⟨g, hg⟩ : ∃ g, ∀ c : ℂ, (regularTraceFunction G g : coordinateRing G) -
      algebraMap ℂ (coordinateRing G) c ∉ P := by
    by_contra hno
    push Not at hno
    have hconst : ∀ x : coordinateRing G, ∃ c : ℂ, x - algebraMap ℂ _ c ∈ P := by
      rintro ⟨f, hf⟩
      induction hf using Algebra.adjoin_induction with
      | mem f hf =>
        obtain ⟨g, rfl⟩ := hf
        exact hno g
      | algebraMap c => exact ⟨c, by convert P.zero_mem; exact sub_self _⟩
      | add f f' hf hf' ih ih' =>
        obtain ⟨a, ha⟩ := ih
        obtain ⟨b, hb⟩ := ih'
        refine ⟨a + b, ?_⟩
        convert P.add_mem ha hb using 1
        rw [map_add, ← add_sub_add_comm]
        rfl
      | mul f f' hf hf' ih ih' =>
        obtain ⟨a, ha⟩ := ih
        obtain ⟨b, hb⟩ := ih'
        refine ⟨a * b, ?_⟩
        convert P.add_mem (P.mul_mem_left ⟨f, hf⟩ hb)
          (P.mul_mem_right (algebraMap ℂ _ b) ha) using 1
        rw [map_mul, mul_sub, sub_mul, sub_add_sub_cancel]
        rfl
    have hsurj : Function.Surjective (algebraMap ℂ (coordinateRing G ⧸ P)) := fun x => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hc⟩ := hconst f
      exact ⟨c, ((Ideal.Quotient.eq).2 hc).symm⟩
    have hfield : IsField (coordinateRing G ⧸ P) :=
      MulEquiv.isField (Field.toIsField ℂ) (RingEquiv.ofBijective (algebraMap ℂ _)
        ⟨(algebraMap ℂ (coordinateRing G ⧸ P)).injective, hsurj⟩).symm.toMulEquiv
    have h0 : ringKrullDim (coordinateRing G ⧸ P) = 0 :=
      ringKrullDim_eq_zero_of_isField (F := coordinateRing G ⧸ P) hfield
    exact absurd (hdim.trans h0.le) (by norm_num)
  -- the same trace is non-constant on a component of the representation variety
  set t : representationRing G := (traceElement G g : representationRing G)
  obtain ⟨P₀, hP₀, ht⟩ : ∃ P₀ ∈ minimalPrimes (representationRing G),
      ∀ c : ℂ, t - algebraMap ℂ _ c ∉ P₀ := by
    by_contra hno
    push Not at hno
    choose c hc using hno
    let F := (Ideal.finite_minimalPrimes_of_isNoetherianRing (representationRing G)
      (⊥ : Ideal (representationRing G))).toFinset.attach
    have hnil : IsNilpotent (∏ p ∈ F, (t - algebraMap ℂ _
        (c p.1 ((Set.Finite.mem_toFinset _).1 p.2)))) := by
      rw [nilpotent_iff_mem_prime]
      intro J hJ
      obtain ⟨p, hp, hpJ⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := J))
      exact hpJ (Ideal.prod_mem (I := p) (i := ⟨p, (Set.Finite.mem_toFinset _).2 hp⟩)
        (Finset.mem_attach _ _) (hc p hp))
    have hzero : (∏ p ∈ F, ((regularTraceFunction G g : coordinateRing G) - algebraMap ℂ _
        (c p.1 ((Set.Finite.mem_toFinset _).1 p.2)))) = 0 := by
      refine Subtype.ext (funext fun χ => ?_)
      obtain ⟨ρ, hρ⟩ := χ.2
      have h0 : evalRepresentation ρ (∏ p ∈ F, (t - algebraMap ℂ _
          (c p.1 ((Set.Finite.mem_toFinset _).1 p.2)))) = 0 := (hnil.map _).eq_zero
      rw [← map_zero (evalRepresentation ρ)] at h0
      simp only [map_prod, map_sub, AlgHom.commutes, map_zero] at h0
      rw [SubmonoidClass.coe_finsetProd, Finset.prod_apply]
      refine Eq.trans (Finset.prod_congr rfl fun p _ => ?_) h0
      show χ.1 g - _ = _
      rw [← hρ, character, ← evalRepresentation_trace ρ g]
      rfl
    obtain ⟨p, -, hp⟩ := hPp.prod_mem_iff.1 (hzero ▸ P.zero_mem)
    exact hg _ hp
  have := hP₀.isPrime
  obtain ⟨Q, hQp, hQ, -, hQt⟩ := exists_curve_ge P₀ t ht
  set τ : Q.ResidueField := algebraMap _ Q.ResidueField t with hτdef
  have hτ : Transcendental ℂ τ := transcendental_of_sub_ne_zero fun c h => hQt c <| by
    rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, ← IsScalarTower.algebraMap_apply]
    exact h
  let A : Subalgebra ℂ Q.ResidueField := Algebra.adjoin ℂ {τ⁻¹}
  have hne : Ideal.span {(⟨τ⁻¹, Algebra.subset_adjoin rfl⟩ : A.toSubring)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro h
    obtain ⟨⟨b, hb⟩, hb1⟩ := isUnit_iff_exists_inv.1 h
    obtain ⟨f, rfl⟩ : ∃ f : Polynomial ℂ, Polynomial.aeval τ⁻¹ f = b :=
      (Algebra.adjoin_singleton_eq_range_aeval ℂ τ⁻¹).le hb
    have halg : IsAlgebraic ℂ τ⁻¹ := by
      refine ⟨Polynomial.X * f - 1, fun h0 => ?_, ?_⟩
      · simpa using congrArg (Polynomial.eval 0) h0
      · simpa [sub_eq_zero] using congrArg Subtype.val hb1
    exact hτ (by simpa using halg.inv)
  obtain ⟨y, hy, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring _ hne
  have hτy : τ ∉ y := fun hmem => by
    have h0 := hnon ⟨_, Ideal.subset_span rfl, rfl⟩
    rw [← ValuationSubring.image_maximalIdeal] at h0
    obtain ⟨⟨z, hz⟩, hzm, hzeq⟩ := h0
    obtain rfl : z = τ⁻¹ := hzeq
    exact hzm (IsUnit.of_mul_eq_one ⟨τ, hmem⟩ (Subtype.ext
      (inv_mul_cancel₀ fun h => hτ (h ▸ isAlgebraic_zero))))
  exact ⟨Q, hQp, y, ⟨⟨hQ, fun c => hy (A.algebraMap_mem c),
    fun h => hτy (h ▸ ValuationSubring.mem_top τ)⟩, t, hτy⟩, g, by
      convert hτy
      simp [tautologicalRepresentation, hτdef, t, traceElement, Matrix.trace_fin_two]
      rfl⟩

end Canon.CharacterVariety
