/-
Leading exponents of the monomials of diagrams, and the reduction of the curves around punctures.
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.LeadingExponent
import Canon.Lemmas.Skein.OrderlyGeneration.Triangulated
import Canon.Lemmas.Skein.RogerYang.Quantum.PeripheralQuotient

/-!
# Leading exponents of diagrams modulo the loops around the punctures

Let `lam` be a smooth ideal triangulation of a punctured surface.  Under the quantum trace the
monomials of the diagrams with positive integers have pairwise different leading exponents, with
nonnegative entries, which add up when monomials multiply.  So in the lexicographic order headed
by the total degree, the monomials form a basis with leading exponents, and setting the loops
around the punctures to a scalar sends a monomial which contains such loops to a multiple of a
monomial of smaller exponent that contains none.

## Main results

* `Skein.ThreadedDiagram.exists_exponent`: the leading exponents of the monomials.
* `Skein.ThreadedDiagram.exists_peripheralExponent`: the ordered exponents and the reduction.
-/

open scoped Manifold ContDiff
open Set Surface MulOpposite

universe u v t

noncomputable section

namespace Skein.ThreadedDiagram

variable {F : Type u} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] [BoundarylessManifold (𝓡∂ 2) F] {Δ : Type v} {E : Type t} [Fintype Δ]
  [Fintype E]

/-- **The leading exponents of the monomials.**  For a smooth ideal triangulation, the quantum
trace reverses products and sends the monomials of diagrams with positive integers to elements
with leading exponents that are nonnegative and agree exactly for isotopic diagrams. -/
theorem exists_exponent {R : Type*} [CommRing R] [Nontrivial R] (w : Rˣ)
    (o : Manifold.Orientation (𝓡∂ 2) F) (lam : IdealTriangulation F Δ E)
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ (T : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₗ[R]
        QuantumTorus R w (edgeForm lam.side))
      (κ : {d : ThreadedDiagram F // ∀ i, 1 ≤ d.colour i} → E → ℤ),
      T 1 = 1 ∧ (∀ x y, T (x * y) = T y * T x) ∧
      (∀ d, QuantumTorus.HasLeading (totalDegree E) (T (d.1.monomial o R (w⁻¹ ^ 2))) (κ d)) ∧
      (∀ d d', κ d = κ d' ↔ d.1.IsotopicB d'.1) ∧ ∀ d, 0 ≤ κ d := by
  obtain ⟨Tr, hTr⟩ := IsQuantumTrace.exists_forall_isFaceTrace.{u, v, t} w
  set T₀ := Tr F o Δ E lam h
  have hT : IsFaceTrace w o lam T₀ := hTr F o Δ E lam h
  obtain ⟨B, -, hB⟩ := exists_algHom_skeinModule_coarseStatedSkein o R (w⁻¹ ^ 2)
  obtain ⟨β, hβ⟩ := exists_basis_curveClass_smoothMulticurveClass o R (w⁻¹ ^ 2)
  let T : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₗ[R]
      QuantumTorus R w (edgeForm lam.side) :=
    (ChekhovFock.balanced w lam.side).val.toLinearMap ∘ₗ T₀.toLinearMap ∘ₗ
      (MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ B.toLinearMap
  have hTapply : ∀ x, T x = (T₀ (op (B x)) : ChekhovFock R w lam.side) := fun _ => rfl
  have hmul : ∀ x y, T (x * y) = T y * T x := fun x y => by
    rw [hTapply, hTapply, hTapply, map_mul, op_mul, map_mul]
    rfl
  have hex : ∀ d : {d : ThreadedDiagram F // ∀ i, 1 ≤ d.colour i}, ∃ (C : Set F) (k : E → ℤ),
      lam.IsNormalCurve C k ∧ ∃ c : SmoothMulticurveClass F, C ∈ c ∧
        d.1.monomial o R (w⁻¹ ^ 2) = β c := fun d => by
    obtain ⟨b, -, -, hmc, hcl⟩ := exists_pushoff_monomial o R (w⁻¹ ^ 2) d.1
    obtain ⟨C, hCc, k, hk⟩ :=
      IdealTriangulation.IsNormalCurve.exists_mem h (SmoothMulticurveClass.mk _ hmc)
    exact ⟨C, k, hk, _, hCc, hcl.symm.trans (hβ _ _ ⟨hmc, rfl⟩).symm⟩
  choose C κ hκ c hCc hc using hex
  have hlead : ∀ d, QuantumTorus.HasLeading (totalDegree E)
      (T (d.1.monomial o R (w⁻¹ ^ 2))) (κ d) := fun d => by
    rw [hc d, hβ _ _ (hCc d)]
    exact hT.hasLeading_curveClass h B hB (hκ d)
  refine ⟨T, κ, ?_, hmul, hlead, fun d d' => ⟨fun e => ?_, fun e => ?_⟩, fun d x => ?_⟩
  · rw [hTapply, map_one, op_one, map_one]
    rfl
  · obtain ⟨h₁, e₁⟩ := hCc d
    obtain ⟨h₂, e₂⟩ := hCc d'
    have hcc : c d = c d' := by
      rw [← e₁, ← e₂]
      exact IdealTriangulation.IsNormalCurve.mk_eq_mk h h₁ h₂ (hκ d) (e ▸ hκ d')
    exact isotopic_of_monomial_eq o R _ d.2 d'.2 (by rw [hc, hc, hcc])
  · refine QuantumTorus.HasLeading.unique (hlead d) ?_
    rw [e.monomial_eq o R (w⁻¹ ^ 2)]
    exact hlead d'
  · obtain ⟨n, γ, -, -, hk⟩ := hκ d
    rw [hk x]
    exact Int.natCast_nonneg _

variable {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} {ι : F → Sbar} {𝕜 : Type*} [Field 𝕜]
  (o : Manifold.Orientation (𝓡∂ 2) F) (w : 𝕜ˣ) (lam : IdealTriangulation F Δ E)
  (h : lam.IsSmooth (𝓡∂ 2) o) (hS : IsPuncturedSurface ι g s)
  (hgs : (Set.range ι)ᶜ.Nonempty → ¬ (g = 0 ∧ s ≤ 2)) [Fintype ↥(Set.range ι)ᶜ]
  (P : ↥(Set.range ι)ᶜ → Subalgebra.center 𝕜 (SkeinModule (thickenedOrientation o) 𝕜 (w⁻¹ ^ 2)))
  (hP : ∀ v : ↥(Set.range ι)ᶜ, ∃ C : Set F, IsSmoothSimpleClosedCurve C ∧
    IsPeripheralLoopAround (Set.range ι)ᶜ (v : Sbar) (ι '' C) ∧
    (P v : SkeinModule (thickenedOrientation o) 𝕜 (w⁻¹ ^ 2)) = curveClass o 𝕜 (w⁻¹ ^ 2) C)
  (δ : 𝕜)

/-- A diagram is peripheral free when none of its curves has the class of a loop around a
puncture. -/
def IsPeripheralFree {R : Type*} [CommRing R] (A : Rˣ) {V : Type*}
    (P : V → SkeinModule (thickenedOrientation o) R A) (d : ThreadedDiagram F) : Prop :=
  ∀ i v, P v ≠ d.componentClass o R A i

include h hS hgs hP

/-- **The ordered exponents and the reduction of the loops around punctures.**  A basis of
monomials with leading exponents in a lexicographically ordered group, and the linear map setting
the loops around the punctures to `δ`, which fixes the free monomials and lowers the exponent of
the others. -/
theorem exists_peripheralExponent :
    ∃ (b : Module.Basis
        (Quot fun d d' : {d : ThreadedDiagram F // ∀ i, 1 ≤ d.colour i} => d.1.IsotopicB d'.1)
        𝕜 (SkeinModule (thickenedOrientation o) 𝕜 (w⁻¹ ^ 2)))
      (Free : Set
        (Quot fun d d' : {d : ThreadedDiagram F // ∀ i, 1 ≤ d.colour i} => d.1.IsotopicB d'.1))
      (N : ℕ) (κ : (Quot fun d d' : {d : ThreadedDiagram F // ∀ i, 1 ≤ d.colour i} =>
        d.1.IsotopicB d'.1) → Lex (Fin N → ℤ))
      (r : SkeinModule (thickenedOrientation o) 𝕜 (w⁻¹ ^ 2) →ₗ[𝕜]
        SkeinModule (thickenedOrientation o) 𝕜 (w⁻¹ ^ 2)),
      (∀ d, b (Quot.mk _ d) = d.1.monomial o 𝕜 (w⁻¹ ^ 2)) ∧
      (∀ d, Quot.mk _ d ∈ Free ↔ d.1.IsPeripheralFree o (w⁻¹ ^ 2) fun v => (P v).1) ∧
      Function.Injective κ ∧
      (∀ c d, ∃ e, ∃ u : 𝕜, u ≠ 0 ∧ κ e = κ c + κ d ∧
        b c * b d - u • b e ∈ Submodule.span 𝕜 (b '' {q | κ q < κ c + κ d})) ∧
      (∀ q ∈ Free, r (b q) = b q) ∧
      (∀ q ∉ Free, r (b q) ∈ Submodule.span 𝕜 (b '' {p | p ∈ Free ∧ κ p < κ q})) ∧
      (∀ q ∈ Free, ∀ n : ℕ, ∃ e ∈ Free, κ e = n • κ q) ∧ (∀ q, 0 ≤ κ q) ∧
      (∀ v y, r ((P v : SkeinModule (thickenedOrientation o) 𝕜 (w⁻¹ ^ 2)) * y) = δ • r y) ∧
      ∀ x, x - r x ∈ ⨆ v, LinearMap.range
        (LinearMap.mulLeft 𝕜 (P v : SkeinModule (thickenedOrientation o) 𝕜 (w⁻¹ ^ 2)) -
          δ • LinearMap.id) := by
  classical
  obtain ⟨T, κ₀, hT1, hTmul, hlead, hiff, hnonneg⟩ := exists_exponent w o lam h
  obtain ⟨r, hrP, hrJ, hrm⟩ := exists_peripheralProjection_monomial o 𝕜 _ hS hgs P hP δ
  obtain ⟨b, hb⟩ := exists_basis_monomial (F := F) o 𝕜 (w⁻¹ ^ 2)
  let Fr := fun d : ThreadedDiagram F => d.IsPeripheralFree o (w⁻¹ ^ 2) fun v => (P v).1
  have hFr : ∀ d d' : ThreadedDiagram F, d.IsotopicB d' → Fr d' → Fr d := fun d d' hdd hfree i v => by
    obtain ⟨σ, hσ⟩ := hdd.exists_equiv_componentClass o 𝕜 (w⁻¹ ^ 2)
    rw [← (hσ i).1]
    exact hfree (σ i) v
  set k := Quot.lift κ₀ fun d d' hd => (hiff d d').2 hd with hk
  have hk' : ∀ d, k (Quot.mk _ d) = κ₀ d := fun _ => rfl
  have hkinj : Function.Injective k := fun q q' => by
    induction q using Quot.inductionOn with
    | _ d => induction q' using Quot.inductionOn with
      | _ d' => exact fun e => Quot.sound ((hiff d d').1 e)
  have hlead' : ∀ q, QuantumTorus.HasLeading (totalDegree E) (T (b q)) (k q) := fun q =>
    Quot.inductionOn q fun d => by rw [hb]; exact hlead d
  let toLam : (E → ℤ) → Lex (Fin (Fintype.card E + 1) → ℤ) := fun a =>
    toLex (Fin.cons (totalDegree E a) fun i => a ((Fintype.equivFin E).symm i))
  have hadd : ∀ a a', toLam (a + a') = toLam a + toLam a' := fun a a' => by
    refine congrArg toLex (?_ : (Fin.cons _ _ : Fin _ → ℤ) = Fin.cons _ _ + Fin.cons _ _)
    funext i
    cases i using Fin.cases <;> simp
  have hnsmul : ∀ (n : ℕ) a, toLam (n • a) = n • toLam a := fun n a =>
    map_nsmul (AddMonoidHom.mk' toLam hadd) n a
  have hlt : ∀ a a', totalDegree E a < totalDegree E a' → toLam a < toLam a' := fun a a' hd =>
    ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simpa [toLam] using hd⟩
  have hinj : Function.Injective toLam := fun a a' e => funext fun x => by
    have := congrFun (toLex.injective e) (Fintype.equivFin E x).succ
    simpa using this
  -- the diagram of the multiples of the exponents
  have hpos : ∀ (d : ThreadedDiagram F) (j : Fin d.n → ℕ),
      ∃ e : {e : ThreadedDiagram F // ∀ i, 1 ≤ e.colour i},
        e.1.monomial o 𝕜 (w⁻¹ ^ 2) = d.monomialOf o 𝕜 (w⁻¹ ^ 2) j ∧
        (∀ i, ∃ l, j l ≠ 0 ∧ e.1.componentClass o 𝕜 (w⁻¹ ^ 2) i =
          d.componentClass o 𝕜 (w⁻¹ ^ 2) l) ∧ (e.1.n = 0 → j = 0) := fun d j => by
    obtain ⟨e, emb, hp, hemb, hcol, hoff⟩ := exists_pos_embedding d j
    refine ⟨⟨e, hp⟩, ?_, fun i => ⟨emb i, ?_, ?_⟩, fun h0 => funext fun l => hoff l ?_⟩
    · rw [monomial_eq_monomialOf]
      exact monomialOf_eq_of_pos_embedding o 𝕜 _ emb hemb j hcol hoff (fun _ k => k) fun _ => rfl
    · rw [hcol i]
      exact Nat.one_le_iff_ne_zero.1 (hp i)
    · exact congrArg (curveClass o 𝕜 _) (hemb i).symm
    · rintro ⟨i, -⟩
      exact (Fin.cast h0 i).elim0
  have hpowlead : ∀ (n : ℕ) x a, QuantumTorus.HasLeading (totalDegree E) (T x) a →
      QuantumTorus.HasLeading (totalDegree E) (T (x ^ n)) (n • a) := fun n x a hx => by
    induction n with
    | zero => rw [pow_zero x, hT1, zero_smul]; exact QuantumTorus.hasLeading_one
    | succ n ih => rw [pow_succ x, hTmul, succ_nsmul, add_comm]; exact hx.mul ih
  refine ⟨b, {q | ∀ d, Quot.mk _ d = q → Fr d.1}, _, toLam ∘ k, r, hb, fun d => ⟨fun hd =>
    hd d rfl, fun hd d' e => hFr _ _ (quot_mk_subtype_eq_iff.1 e) hd⟩, hinj.comp hkinj,
    fun c d => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq n => ?_, fun q => ?_, hrP, hrJ⟩
  · have hcd : QuantumTorus.HasLeading (totalDegree E) (T (b c * b d)) (k c + k d) := by
      rw [hTmul, add_comm]
      exact (hlead' d).mul (hlead' c)
    obtain ⟨e, he⟩ := QuantumTorus.exists_eq_of_hasLeading hkinj hlead' hcd
    obtain ⟨u, hu⟩ := QuantumTorus.exists_sub_smul_mem_degreeLE hcd (he ▸ hlead' e)
    refine ⟨e, u, fun hu0 => ?_, (congrArg toLam he).trans (hadd _ _), ?_⟩
    · rw [hu0, zero_smul, sub_zero] at hu
      exact hcd.isUnit_repr.ne_zero
        (QuantumTorus.repr_eq_zero_of_mem_degreeLE hu (by omega))
    · rw [← map_smul, ← map_sub] at hu
      refine Submodule.span_mono (image_mono ?_)
        (QuantumTorus.mem_span_basis_of_map_mem_degreeLE hkinj hlead' hu)
      intro q (hq : totalDegree E (k q) ≤ _)
      show toLam (k q) < toLam (k c) + toLam (k d)
      rw [← hadd]
      exact hlt _ _ (by omega)
  · obtain ⟨d, rfl⟩ := Quot.exists_rep q
    have hn : ∀ i, ¬ ∃ v, (P v : SkeinModule (thickenedOrientation o) 𝕜 (w⁻¹ ^ 2)) =
        d.1.componentClass o 𝕜 (w⁻¹ ^ 2) i := fun i ⟨v, hv⟩ => hq d rfl i v hv
    rw [hb, hrm d.1 d.2]
    simp only [if_neg (hn _), Finset.sum_const_zero, pow_zero, one_smul]
    rfl
  · obtain ⟨d, rfl⟩ := Quot.exists_rep q
    obtain ⟨i₀, v₀, hi₀⟩ : ∃ i v, (P v : SkeinModule (thickenedOrientation o) 𝕜 (w⁻¹ ^ 2)) =
        d.1.componentClass o 𝕜 (w⁻¹ ^ 2) i := by
      by_contra hcon
      push Not at hcon
      exact hq fun d' e => hFr _ _ (quot_mk_subtype_eq_iff.1 e) hcon
    set keep : Fin d.1.n → ℕ := fun i => if ∃ v, (P v : SkeinModule (thickenedOrientation o) 𝕜
      (w⁻¹ ^ 2)) = d.1.componentClass o 𝕜 (w⁻¹ ^ 2) i then 0 else d.1.colour i with hkeep
    set drop : Fin d.1.n → ℕ := fun i => if ∃ v, (P v : SkeinModule (thickenedOrientation o) 𝕜
      (w⁻¹ ^ 2)) = d.1.componentClass o 𝕜 (w⁻¹ ^ 2) i then d.1.colour i else 0 with hdrop
    obtain ⟨d', hd', hd'c, -⟩ := hpos d.1 keep
    obtain ⟨d'', hd'', -, hd''n⟩ := hpos d.1 drop
    obtain ⟨e₀, he₀, he₀c, -⟩ := hpos d.1 0
    -- the exponents add up and those of the loops are positive
    have hsum : κ₀ d = κ₀ d' + κ₀ d'' := by
      refine QuantumTorus.HasLeading.unique (hlead d) ?_
      have : d.1.monomial o 𝕜 (w⁻¹ ^ 2) =
          d''.1.monomial o 𝕜 (w⁻¹ ^ 2) * d'.1.monomial o 𝕜 (w⁻¹ ^ 2) := by
        rw [hd', hd'', ← monomialOf_add, monomial_eq_monomialOf]
        congr 1
        funext i
        simp only [keep, drop, Pi.add_apply]
        split_ifs <;> simp
      rw [this, hTmul]
      exact (hlead d').mul (hlead d'')
    have hne : κ₀ d'' ≠ 0 := fun h0 => by
      have he : κ₀ e₀ = 0 := by
        refine QuantumTorus.HasLeading.unique (hlead e₀) ?_
        rw [he₀, monomialOf_zero, hT1]
        exact QuantumTorus.hasLeading_one
      obtain ⟨σ, -⟩ := ((hiff d'' e₀).1 (h0.trans he.symm)).exists_equiv_componentClass o 𝕜
        (w⁻¹ ^ 2)
      have he0n : e₀.1.n = 0 := by
        by_contra hn
        obtain ⟨l, hl, -⟩ := he₀c ⟨0, Nat.pos_of_ne_zero hn⟩
        exact hl rfl
      have h1 := congrFun (hd''n ((Fin.equiv_iff_eq.1 ⟨σ⟩).trans he0n)) i₀
      rw [Pi.zero_apply, hdrop] at h1
      dsimp only at h1
      rw [if_pos ⟨v₀, hi₀⟩] at h1
      exact absurd (d.2 i₀) (by omega)
    have hfree : Fr d'.1 := fun i v hv => by
      obtain ⟨l, hl, hcl⟩ := hd'c i
      exact hl (if_pos ⟨v, hv.trans hcl⟩)
    have hless : toLam (κ₀ d') < toLam (κ₀ d) := hlt _ _ <| by
      rw [hsum, map_add, lt_add_iff_pos_right]
      have := strictMono_totalDegree E (lt_of_le_of_ne (hnonneg d'') hne.symm)
      rwa [map_zero] at this
    rw [hb, hrm d.1 d.2, ← hd', ← hb]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, ⟨fun d₁ e => hFr _ _ (quot_mk_subtype_eq_iff.1 e) hfree, hless⟩, rfl⟩)
  · obtain ⟨d, rfl⟩ := Quot.exists_rep q
    obtain ⟨e, he, hec, -⟩ := hpos d.1 (n • d.1.colour)
    have hfree : Fr e.1 := fun i v hv => by
      obtain ⟨l, -, hcl⟩ := hec i
      exact hq d rfl l v (hv.trans hcl)
    refine ⟨Quot.mk _ e, fun d₁ e₁ => hFr _ _ (quot_mk_subtype_eq_iff.1 e₁) hfree, ?_⟩
    have hmon : ∀ m : ℕ, d.1.monomialOf o 𝕜 (w⁻¹ ^ 2) (m • d.1.colour) =
        d.1.monomial o 𝕜 (w⁻¹ ^ 2) ^ m := fun m => by
      induction m with
      | zero => rw [zero_smul, monomialOf_zero, pow_zero]
      | succ m ih => rw [succ_nsmul, monomialOf_add, ih, pow_succ]; rfl
    refine (congrArg toLam (QuantumTorus.HasLeading.unique (hlead e) ?_)).trans (hnsmul n _)
    rw [he, hmon]
    exact hpowlead n _ _ (hlead d)
  · obtain ⟨d, rfl⟩ := Quot.exists_rep q
    have h0 : toLam 0 = 0 := by simpa using hnsmul 0 0
    show 0 ≤ toLam (κ₀ d)
    rcases eq_or_ne (κ₀ d) 0 with e | e
    · rw [e, h0]
    · rw [← h0]
      exact (hlt _ _ (strictMono_totalDegree E (lt_of_le_of_ne (hnonneg d) e.symm))).le

end Skein.ThreadedDiagram
