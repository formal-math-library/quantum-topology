import Canon.Lemmas.ClassicalLanglands.CurveBridge.DetFibre
import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Pushed
import Mathlib.Data.Sigma.Order
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Scalars of relative determinants at one stage

An endomorphism that is triangular on generators of a module acts on the top exterior power by the
product of the diagonal entries.  So maps of two lattices that keep a stage of their relative
determinant and scale the vectors of bases multiply it by a product of powers of the values of the
scalars.

## Main results

* `SatakeTheory.exteriorPower_map_eq_prod_smul`: triangular maps.
* `SatakeTheory.exteriorPower_map_quotient_eq_prod_smul`: maps that scale a basis.
* `SatakeTheory.smul_apply_eq_of_isPushedBy`: the relative determinant.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace SatakeTheory

/-- **A triangular map acts on the top exterior power** by the product of its diagonal entries,
for as many generators as the degree. -/
theorem exteriorPower_map_eq_prod_smul {R Q κ : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    [Fintype κ] [LinearOrder κ] {n : ℕ} (hn : Fintype.card κ = n) {x : κ → Q}
    (hx : Submodule.span R (Set.range x) = ⊤) (g : Q →ₗ[R] Q) {c : κ → R}
    (hg : ∀ q, g (x q) - c q • x q ∈ Submodule.span R (x '' {p | q < p})) (z : ⋀[R]^n Q) :
    exteriorPower.map n g z = (∏ q, c q) • z := by
  classical
  let L : (κ → R) →ₗ[R] Q := Fintype.linearCombination R x
  have hL : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hx]
  have hLs : ∀ q, L (Pi.single q 1) = x q := fun q => by simp [L]
  choose a ha ha' using fun q => (Finsupp.mem_span_image_iff_linearCombination R).1 (hg q)
  have hLa : ∀ q, L (a q) = g (x q) - c q • x q := fun q => by
    rw [← ha' q, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype (a q) (fun p r => r • x p) fun _ => zero_smul _ _]
    rfl
  let M : Matrix κ κ R := Matrix.of fun p q => a q p + if p = q then c q else 0
  have hM : M.det = ∏ q, c q := by
    rw [Matrix.det_of_isLowerTriangular M fun p q (hpq : p < q) => ?_]
    · refine Finset.prod_congr rfl fun q _ => ?_
      have h : a q q = 0 := Finsupp.notMem_support_iff.1 fun h => lt_irrefl q (ha q h)
      simp [M, h]
    · have h : a q p = 0 := Finsupp.notMem_support_iff.1 fun h => lt_asymm hpq (ha q h)
      simp [M, h, hpq.ne]
  have hcomp : g ∘ₗ L = L ∘ₗ M.toLin' := by
    refine LinearMap.pi_ext' fun q => LinearMap.ext_ring ?_
    have h : M.toLin' (Pi.single q 1) = (a q : κ → R) + c q • Pi.single q 1 := by
      funext p
      simp [M, Pi.single_apply]
    change g (L (Pi.single q 1)) = L (M.toLin' (Pi.single q 1))
    rw [hLs, h, map_add, map_smul, hLs, hLa, sub_add_cancel]
  let b : Module.Basis (Fin n) R (κ → R) :=
    (Pi.basisFun R κ).reindex (Fintype.equivFinOfCardEq hn)
  obtain ⟨w, rfl⟩ := exteriorPower.map_surjective hL z
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hcomp, exteriorPower.map_comp,
    LinearMap.comp_apply, ← map_smul]
  congr 1
  induction (ιMulti_span R n (κ → R)).ge (Submodule.mem_top (x := w)) using
    Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [map_apply_ιMulti, exteriorPower.ιMulti_eq_det_smul b (M.toLin' ∘ v), b.det_comp,
      LinearMap.det_toLin', hM, mul_smul, ← exteriorPower.ιMulti_eq_det_smul b v]
  | zero => simp
  | add w w' _ _ h h' => rw [map_add, smul_add, h, h']
  | smul r w _ h => rw [map_smul, h, smul_comm]

section Quotient

variable {R A N : Type u} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup N] [Module A N]
  [Module R N] [IsScalarTower R A N]

/-- **A map that scales the vectors of a basis acts on the top exterior power** of the quotient by
powers of one element of each of them by the product of powers of the values of the scalars. -/
theorem exteriorPower_map_quotient_eq_prod_smul {d n : ℕ} (e : Module.Basis (Fin d) A N)
    {K : Submodule A N} {ϖ : A} (π : A →ₐ[R] R) (hπ : ∀ s, π s = 0 → ϖ ∣ s) {m : Fin d → ℕ}
    (hm : ∀ i, ϖ ^ m i • e i ∈ K) (hn : ∑ i, m i = n) {a : Fin d → A} {g : N ⧸ K →ₗ[R] N ⧸ K}
    (hg : ∀ i s, g (Submodule.Quotient.mk (s • e i)) = Submodule.Quotient.mk ((a i * s) • e i))
    (z : ⋀[R]^n (N ⧸ K)) : exteriorPower.map n g z = (∏ i, π (a i) ^ m i) • z := by
  classical
  let κ := Lex (Σ i, Fin (m i))
  let x (q : κ) : N ⧸ K := Submodule.Quotient.mk (ϖ ^ ((ofLex q).2 : ℕ) • e (ofLex q).1)
  have hdvd : ∀ s, ∃ t, s = algebraMap R A (π s) + ϖ * t := fun s => by
    obtain ⟨t, ht⟩ := hπ (s - algebraMap R A (π s)) (by simp)
    exact ⟨t, by rw [← ht, add_sub_cancel]⟩
  have key : ∀ (i : Fin d) (t : ℕ) (s : A) (j : ℕ), m i ≤ j + t →
      (Submodule.Quotient.mk ((s * ϖ ^ j) • e i) : N ⧸ K) ∈ Submodule.span R
        (x '' {p | (ofLex p).1 = i ∧ j ≤ (ofLex p).2}) := by
    intro i t
    have h₀ (s : A) (j : ℕ) (hj : m i ≤ j) :
        (Submodule.Quotient.mk ((s * ϖ ^ j) • e i) : N ⧸ K) = 0 :=
      (Submodule.Quotient.mk_eq_zero K).2 (by
        rw [← Nat.sub_add_cancel hj, pow_add, ← mul_assoc, mul_smul]
        exact K.smul_mem _ (hm i))
    induction t with
    | zero => exact fun s j hj => h₀ s j hj ▸ zero_mem _
    | succ t ih =>
      intro s j hj
      by_cases hj' : m i ≤ j
      · exact h₀ s j hj' ▸ zero_mem _
      obtain ⟨s', hs'⟩ := hdvd s
      have e₁ : (s * ϖ ^ j) • e i = π s • (ϖ ^ j • e i) + (s' * ϖ ^ (j + 1)) • e i := by
        rw [← algebraMap_smul A (π s), smul_smul, ← add_smul]
        exact congrArg (· • e i) (by linear_combination ϖ ^ j * hs')
      have hj'' : x (toLex ⟨i, ⟨j, not_le.1 hj'⟩⟩) ∈
          x '' {p | (ofLex p).1 = i ∧ j ≤ (ofLex p).2} :=
        Set.mem_image_of_mem x ⟨rfl, le_refl j⟩
      rw [e₁, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
      refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span hj'')) ?_
      refine Submodule.span_mono (Set.image_mono ?_) (ih s' (j + 1) (by omega))
      exact fun p hp => ⟨hp.1, (Nat.le_succ j).trans hp.2⟩
  refine (exteriorPower_map_eq_prod_smul (x := x) (c := fun q => π (a (ofLex q).1)) ?_ ?_ g
    (fun q => ?_) z).trans ?_
  · rw [← hn, Fintype.card_congr (ofLex : κ ≃ Σ i, Fin (m i)), Fintype.card_sigma]
    simp
  · refine top_unique fun v _ => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K v
    rw [← e.sum_repr v, ← Submodule.mkQ_apply, map_sum]
    refine sum_mem fun i _ => ?_
    have h := key i (m i) (e.repr v i) 0 (by omega)
    rw [pow_zero, mul_one] at h
    exact Submodule.span_mono (Set.image_subset_range _ _) h
  · obtain ⟨i, j⟩ := q
    obtain ⟨s', hs'⟩ := hdvd (a i)
    have h := key i (m i) s' (j + 1) (by omega)
    have e₁ : (a i * ϖ ^ (j : ℕ)) • e i - π (a i) • (ϖ ^ (j : ℕ) • e i) =
        (s' * ϖ ^ ((j : ℕ) + 1)) • e i := by
      rw [← algebraMap_smul A (π (a i)), smul_smul, ← sub_smul]
      exact congrArg (· • e i) (by linear_combination ϖ ^ (j : ℕ) * hs')
    have e₂ : g (x (toLex ⟨i, j⟩)) - π (a i) • x (toLex ⟨i, j⟩) =
        Submodule.Quotient.mk ((s' * ϖ ^ ((j : ℕ) + 1)) • e i) := by
      rw [← e₁, Submodule.Quotient.mk_sub, ← hg]
      rfl
    refine (congrArg (· ∈ _) e₂).mpr (Submodule.span_mono (Set.image_mono fun p hp => ?_) h)
    obtain ⟨i', j'⟩ := p
    obtain ⟨rfl, hj⟩ := hp
    exact Sigma.Lex.lt_def.2 (Or.inr ⟨rfl, hj⟩)
  · congr 1
    rw [Fintype.prod_equiv (ofLex : κ ≃ Σ i, Fin (m i)) _ (fun q => π (a q.1)) fun _ => rfl,
      Fintype.prod_sigma]
    simp

/-- The same before passing to the quotient, for a map that keeps the submodule. -/
theorem exteriorPower_map_semilinearMap_eq_prod_smul {d n : ℕ} (e : Module.Basis (Fin d) A N)
    {K : Submodule A N} {ϖ : A} (π : A →ₐ[R] R) (hπ : ∀ s, π s = 0 → ϖ ∣ s) {m : Fin d → ℕ}
    (hm : ∀ i, ϖ ^ m i • e i ∈ K) (hn : ∑ i, m i = n) {a : Fin d → A} {σ : R →+* R}
    (hσ : ∀ r, σ r = r) {f : N →ₛₗ[σ] N} (hf : ∀ i s, f (s • e i) = (a i * s) • e i)
    (hK : ∀ v ∈ K, f v ∈ K) (z : ⋀[R]^n N) :
    exteriorPower.map n (K.mkQ.restrictScalars R) (semilinearMap σ n f z) =
      (∏ i, π (a i) ^ m i) • exteriorPower.map n (K.mkQ.restrictScalars R) z := by
  let f' : N →ₗ[R] N :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun r v => (f.map_smulₛₗ r v).trans (by rw [hσ]; rfl) }
  let g : N ⧸ K →ₗ[R] N ⧸ K :=
    (K.restrictScalars R).mapQ (K.restrictScalars R) f' fun v hv => hK v hv
  rw [← exteriorPower_map_quotient_eq_prod_smul e π hπ hm hn (g := g) fun i s =>
    congrArg Submodule.Quotient.mk (hf i s)]
  induction (ιMulti_span R n N).ge (Submodule.mem_top (x := z)) using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, rfl⟩ := hz
    rw [semilinearMap_ιMulti, map_apply_ιMulti, map_apply_ιMulti, map_apply_ιMulti]
    rfl
  | zero => simp
  | add z z' _ _ h h' => simp only [map_add, h, h']
  | smul r z _ h => rw [map_smulₛₗ, hσ, map_smul, h, map_smul, map_smul]

end Quotient

/-- An element of the relative determinant is known from one stage. -/
theorem eq_smul_of_atStage {R A N₀ N₁ : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
    [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}
    {s : Stage R J Γ} (hs : Function.Injective (atStage R J Γ s)) {r : R}
    {ω ω' : rankedDetLine R J Γ} (h : ∀ z, (1 : R) • ω'.1 s z = r • ω.1 s z) : ω' = r • ω :=
  hs (LinearMap.ext fun z => (one_smul R (ω'.1 s z)).symm.trans (h z))

/-- **Maps of the lattices that keep a stage and scale bases** multiply the relative determinant,
at that stage, by a quotient of products of powers of the values of the scalars. -/
theorem smul_apply_eq_of_isPushedBy {R A N₀ N₁ : Type u} [CommRing R] [Nontrivial R] [CommRing A]
    [Algebra R A] [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
    [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A}
    {Γ : Submodule A (N₀ × N₁)} (hΓ : ∀ p ∈ Γ, p.1 = 0 → p = 0) {σ : R →+* R} (hσ : ∀ r, σ r = r)
    {f₀ : N₀ →ₛₗ[σ] N₀} {f₁ : N₁ →ₛₗ[σ] N₁} {K : Submodule A (N₀ × N₁)} {n : ℕ}
    (hK : IsStage R J Γ K n) (hfK : ∀ p ∈ K, (f₀ p.1, f₁ p.2) ∈ K)
    (hKf : ∀ p ∈ K, ∃ q ∈ K, (f₀ q.1, f₁ q.2) = p) {d : ℕ} (e₀ : Module.Basis (Fin d) A N₀)
    (e₁ : Module.Basis (Fin d) A N₁) {ϖ : A} (π : A →ₐ[R] R) (hπ : ∀ s, π s = 0 → ϖ ∣ s)
    {m₀ m₁ : Fin d → ℕ} (hn₀ : ∑ i, m₀ i = n) (hn₁ : ∑ i, m₁ i = n)
    (hm₀ : ∀ i, ϖ ^ m₀ i • e₀ i ∈ K.map (LinearMap.fst A N₀ N₁))
    (hm₁ : ∀ i, ϖ ^ m₁ i • e₁ i ∈ K.map (LinearMap.snd A N₀ N₁)) {a : Fin d → A}
    (hf₀ : ∀ i s, f₀ (s • e₀ i) = (a i * s) • e₀ i) (hf₁ : ∀ i s, f₁ (s • e₁ i) = (a i * s) • e₁ i)
    {r₀ r₁ : R} (hr₀ : ∏ i, π (a i) ^ m₀ i = r₀) (hr₁ : ∏ i, π (a i) ^ m₁ i = r₁)
    {ω ω' : Family R J Γ} (h : IsPushedBy f₀ f₁ ω ω')
    (z : ⋀[R]^n (N₀ ⧸ K.map (LinearMap.fst A N₀ N₁))) :
    r₀ • ω' ⟨(K, n), hK⟩ z = r₁ • ω ⟨(K, n), hK⟩ z := by
  have h₀ := exteriorPower_map_semilinearMap_eq_prod_smul e₀ π hπ hm₀ hn₀ hσ hf₀ (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hfK p hp, rfl⟩)
  have h₁ := exteriorPower_map_semilinearMap_eq_prod_smul e₁ π hπ hm₁ hn₁ hσ hf₁ (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hfK p hp, rfl⟩)
  subst hr₀ hr₁
  obtain ⟨T, hT, hmap, hrel⟩ := h ⟨(K, n), hK⟩
  obtain rfl : K = T := eq_of_le_of_isStage hΓ hT hK fun p hp => by
    obtain ⟨q, hq, rfl⟩ := hKf p hp
    exact hmap q hq
  obtain ⟨z, rfl⟩ := exteriorPower.map_surjective
    (f := (K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) z
  obtain ⟨y, hy⟩ := exteriorPower.map_surjective
    (f := (K.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ω ⟨(K, n), hK⟩ (exteriorPower.map n
      ((K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) z))
  have h := hrel z y hy.symm
  rw [Relates, h₀, h₁, hy, map_smul] at h
  exact h

end SatakeTheory
