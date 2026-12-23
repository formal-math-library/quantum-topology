/-
Primitives glued from compatible families on an open cover.
-/
import Canon.Lemmas.Manifold.Propagator.ZeroForms
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing primitives along an open cover

Primitives of a form on the members of an open cover, primitives of their differences on the
pairs, and primitives of the alternating sums of those on the triples whose own alternating sums
vanish glue to a global primitive, with a partition of unity.  Constants on the pairs that add up
on the triples are differences of constants when closed one-forms are exact.

## Main results

* `Manifold.exists_extDeriv_eq_of_cech`: the global primitive.
* `Manifold.exists_sub_eq_of_cocycle`: real cocycles of degree one are coboundaries.
* `exists_sub_eq_of_cocycle_module`: the same with values in a vector space.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

/-- If real cocycles of degree one on a finite index set, defined where `R` holds, are
coboundaries there, so are those with values in a vector space. -/
theorem exists_sub_eq_of_cocycle_module {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    (R : ι → ι → Prop) (R₃ : ι → ι → ι → Prop)
    (h : ∀ c : ι → ι → ℝ, (∀ i j k, R₃ i j k → c i k = c i j + c j k) →
      ∃ l : ι → ℝ, ∀ i j, R i j → c i j = l j - l i)
    (c : ι → ι → V) (hc : ∀ i j k, R₃ i j k → c i k = c i j + c j k) :
    ∃ l : ι → V, ∀ i j, R i j → c i j = l j - l i := by
  classical
  cases nonempty_fintype ι
  let B := Module.Basis.ofVectorSpace ℝ V
  choose l hl using fun b => h (fun i j => B.repr (c i j) b) fun i j k hr => by
    rw [hc i j k hr, map_add, Finsupp.add_apply]
  set S := (Finset.univ : Finset (ι × ι)).biUnion fun p => (B.repr (c p.1 p.2)).support with hS
  refine ⟨fun i => ∑ b ∈ S, l b i • B b, fun i j hr => ?_⟩
  rw [← Finset.sum_sub_distrib]
  conv_lhs => rw [← B.linearCombination_repr (c i j), Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun p : ι × ι => (B.repr (c p.1 p.2)).support)
        (Finset.mem_univ (i, j))) _ (fun b _ => zero_smul ℝ (B b))]
  exact Finset.sum_congr rfl fun b _ => by rw [← sub_smul, ← hl b i j hr]

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {U : ι → Set M} {k : ℕ}

variable (I) in
/-- Forms on the members of a cover combined with weights supported in the members. -/
def weightedSum (ρ : ι → M → ℝ) (F : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
  ∑ i, fun x => ρ i x • F i x

omit [IsManifold I ∞ M] in
/-- The value of a weighted sum. -/
theorem weightedSum_apply (ρ : ι → M → ℝ)
    (F : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (x : M) :
    weightedSum I ρ F x = ∑ i, ρ i x • F i x :=
  Finset.sum_apply x _ _

/-- A weighted sum is smooth on a set if each form is smooth on the part of it in the member. -/
theorem isSmoothFormOn_weightedSum {ρ : ι → M → ℝ}
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ i)) (hsupp : ∀ i, tsupport (ρ i) ⊆ U i) {W : Set M}
    {F : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hF : ∀ i, IsSmoothFormOn I (W ∩ U i) (F i)) : IsSmoothFormOn I W (weightedSum I ρ F) :=
  isSmoothFormOn_sum _ fun i _ => (hF i).fun_smul (hρ i) (hsupp i)

omit [IsManifold I ∞ M] in
/-- A weighted sum of forms that agree with one form where the weights are not zero. -/
theorem weightedSum_eq_of_forall {ρ : ι → M → ℝ} {x : M} (hsum : ∑ i, ρ i x = 1)
    {F : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    {a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (h : ∀ i, ρ i x ≠ 0 → F i x = a) :
    weightedSum I ρ F x = a := by
  rw [weightedSum_apply, ← one_smul ℝ a, ← hsum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : ρ i x = 0
  · rw [hi, zero_smul, zero_smul]
  · rw [h i hi]

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

variable (I) in
/-- A finite open cover has smooth weights of sum one supported in its members. -/
theorem exists_weights (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ ρ : ι → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧ (∀ i, tsupport (ρ i) ⊆ U i) ∧
      (∀ x, ∑ i, ρ i x = 1) ∧ ∀ i x, ρ i x ≠ 0 → x ∈ U i := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (M := M) isClosed_univ U hU
    fun x _ => mem_iUnion.2 (hcov x)
  refine ⟨fun i => f i, fun i => (f i).contMDiff, hf, fun x => ?_,
    fun i x hx => hf i (subset_tsupport _ hx)⟩
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one (mem_univ x)

/-- **A global primitive from Čech data.** -/
theorem exists_extDeriv_eq_of_cech {p : ℕ} (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {T : (x : M) → TangentSpace I x [⋀^Fin (p + 3)]→L[ℝ] ℝ}
    {θ : ι → (x : M) → TangentSpace I x [⋀^Fin (p + 2)]→L[ℝ] ℝ}
    {φ : ι → ι → (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    {f : ι → ι → ι → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (hθ : ∀ i, IsSmoothFormOn I (U i) (θ i))
    (hθd : ∀ i, ∀ x ∈ U i, extDeriv I (θ i) x = T x)
    (hφ : ∀ i j, IsSmoothFormOn I (U i ∩ U j) (φ i j))
    (hφd : ∀ i j, ∀ x ∈ U i ∩ U j, extDeriv I (φ i j) x = θ j x - θ i x)
    (hf : ∀ i j k, IsSmoothFormOn I (U i ∩ U j ∩ U k) (f i j k))
    (hfd : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k,
      extDeriv I (f i j k) x = φ j k x - φ i k x + φ i j x)
    (hc : ∀ i j k l, ∀ x ∈ U i ∩ U j ∩ U k ∩ U l,
      f j k l x - f i k l x + f i j l x - f i j k x = 0) :
    ∃ β : (x : M) → TangentSpace I x [⋀^Fin (p + 2)]→L[ℝ] ℝ,
      IsSmoothForm I β ∧ ∀ x, extDeriv I β x = T x := by
  classical
  obtain ⟨ρ, hρ, hρs, hρ1, hρU⟩ := exists_weights I hU hcov
  set g := fun j k => weightedSum I ρ fun i => f i j k with hgdef
  have hg : ∀ j k, IsSmoothFormOn I (U j ∩ U k) (g j k) := fun j k =>
    isSmoothFormOn_weightedSum hρ hρs fun i => (hf i j k).mono fun x hx => ⟨⟨hx.2, hx.1.1⟩, hx.1.2⟩
  have hgδ : ∀ j k l, ∀ x ∈ U j ∩ U k ∩ U l, g k l x - g j l x + g j k x = f j k l x := by
    intro j k l x hx
    have h : ∀ i, ρ i x • f i k l x - ρ i x • f i j l x + ρ i x • f i j k x =
        ρ i x • f j k l x := by
      intro i
      by_cases hi : ρ i x = 0
      · simp [hi]
      · have e := hc i j k l x ⟨⟨⟨hρU i x hi, hx.1.1⟩, hx.1.2⟩, hx.2⟩
        rw [← smul_sub, ← smul_add]
        congr 1
        linear_combination (norm := abel) -e
    simp only [hgdef, weightedSum_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_smul, hρ1, one_smul]
  set φ' := fun j k => φ j k - extDeriv I (g j k) with hφ'def
  have hφ' : ∀ j k, IsSmoothFormOn I (U j ∩ U k) (φ' j k) := fun j k =>
    (hφ j k).sub ((hg j k).extDeriv ((hU j).inter (hU k)))
  have hφ'δ : ∀ j k l, ∀ x ∈ U j ∩ U k ∩ U l, φ' k l x - φ' j l x + φ' j k x = 0 := by
    intro j k l x hx
    have hW := ((hU j).inter (hU k)).inter (hU l)
    have h1 := (hg k l).mono (V := U j ∩ U k ∩ U l) fun y hy => ⟨hy.1.2, hy.2⟩
    have h2 := (hg j l).mono (V := U j ∩ U k ∩ U l) fun y hy => ⟨hy.1.1, hy.2⟩
    have h3 := (hg j k).mono (V := U j ∩ U k ∩ U l) fun y hy => hy.1
    have e : extDeriv I (g k l) x - extDeriv I (g j l) x + extDeriv I (g j k) x =
        φ k l x - φ j l x + φ j k x := by
      rw [← hfd j k l x hx, ← h1.extDeriv_sub h2 hx, ← (h1.sub h2).extDeriv_add h3 hx]
      exact extDeriv_congr_of_eqOn hW (fun y hy => hgδ j k l y hy) hx
    simp only [hφ'def, Pi.sub_apply]
    linear_combination (norm := abel) -e
  set ψ := fun k => weightedSum I ρ fun j => φ' j k with hψdef
  have hψ : ∀ k, IsSmoothFormOn I (U k) (ψ k) := fun k =>
    isSmoothFormOn_weightedSum hρ hρs fun j => (hφ' j k).mono fun x hx => ⟨hx.2, hx.1⟩
  have hψδ : ∀ k l, ∀ x ∈ U k ∩ U l, ψ l x - ψ k x = φ' k l x := by
    intro k l x hx
    have h : ∀ j, ρ j x • φ' j l x - ρ j x • φ' j k x = ρ j x • φ' k l x := by
      intro j
      by_cases hj : ρ j x = 0
      · simp [hj]
      · have e := hφ'δ j k l x ⟨⟨hρU j x hj, hx.1⟩, hx.2⟩
        rw [← smul_sub]
        congr 1
        linear_combination (norm := abel) -e
    simp only [hψdef, weightedSum_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_smul, hρ1, one_smul]
  set θ' := fun k => θ k - extDeriv I (ψ k) with hθ'def
  have hθ' : ∀ k, IsSmoothFormOn I (U k) (θ' k) := fun k =>
    (hθ k).sub ((hψ k).extDeriv (hU k))
  have hagree : ∀ k l, ∀ x ∈ U k ∩ U l, θ' l x = θ' k x := by
    intro k l x hx
    have hW := (hU k).inter (hU l)
    have e : extDeriv I (ψ l) x - extDeriv I (ψ k) x = θ l x - θ k x := by
      have h1 : extDeriv I (ψ l - ψ k) x = extDeriv I (φ' k l) x :=
        extDeriv_congr_of_eqOn hW (fun y hy => hψδ k l y hy) hx
      rw [← ((hψ l).mono inter_subset_right).extDeriv_sub ((hψ k).mono inter_subset_left) hx, h1]
      simp only [hφ'def]
      rw [(hφ k l).extDeriv_sub ((hg k l).extDeriv hW) hx,
        extDeriv_extDeriv_apply hW (hg k l) hx, sub_zero, hφd k l x hx]
    simp only [hθ'def, Pi.sub_apply]
    linear_combination (norm := abel) -e
  have hβ : IsSmoothForm I (weightedSum I ρ θ') :=
    (isSmoothFormOn_weightedSum hρ hρs fun k => (hθ' k).mono inter_subset_right).isSmoothForm
  refine ⟨weightedSum I ρ θ', hβ, fun x => ?_⟩
  obtain ⟨k, hk⟩ := hcov x
  rw [extDeriv_congr_of_eqOn (hU k) (η' := θ' k) (fun y hy =>
    weightedSum_eq_of_forall (hρ1 y) fun i hi => hagree k i y ⟨hy, hρU i y hi⟩) hk]
  simp only [hθ'def]
  rw [(hθ k).extDeriv_sub ((hψ k).extDeriv (hU k)) hk, hθd k x hk,
    extDeriv_extDeriv_apply (hU k) (hψ k) hk, sub_zero]

/-- **Real cocycles of degree one are coboundaries** on a cover by open preconnected sets, when
closed one-forms are exact. -/
theorem exists_sub_eq_of_cocycle (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hpc : ∀ i, IsPreconnected (U i))
    (hH1 : ∀ ν : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I ν →
      extDeriv I ν = 0 → ∃ g, IsSmoothForm I g ∧ extDeriv I g = ν)
    (c : ι → ι → ℝ) (hc : ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → c i k = c i j + c j k) :
    ∃ l : ι → ℝ, ∀ i j, (U i ∩ U j).Nonempty → c i j = l j - l i := by
  classical
  obtain ⟨ρ, hρ, hρs, hρ1, hρU⟩ := exists_weights I hU hcov
  let K : ℝ → (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ := fun a x =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) a
  have hKv : ∀ a x, K a x ![] = a := fun a x => rfl
  have hK : ∀ a (W : Set M), IsSmoothFormOn I W (K a) := fun a W =>
    (isSmoothForm_constOfIsEmpty_const a).isSmoothFormOn W
  set G := fun j => weightedSum I ρ fun k => K (c k j) with hGdef
  have hG : ∀ j, IsSmoothFormOn I univ (G j) := fun j =>
    isSmoothFormOn_weightedSum hρ hρs fun k => hK _ _
  have hGd : ∀ i j, ∀ x ∈ U i ∩ U j, G j x = (G i + K (c i j)) x := by
    intro i j x hx
    have h : ∀ k, ρ k x • K (c k j) x = ρ k x • K (c k i) x + ρ k x • K (c i j) x := by
      intro k
      by_cases hk : ρ k x = 0
      · simp [hk]
      · rw [← smul_add, hc k i j ⟨x, ⟨hρU k x hk, hx.1⟩, hx.2⟩]
        congr 1
    simp only [hGdef, Pi.add_apply, weightedSum_apply]
    rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, ← Finset.sum_smul, hρ1,
      one_smul]
  have hdG : ∀ i j, ∀ x ∈ U i ∩ U j, extDeriv I (G j) x = extDeriv I (G i) x := fun i j x hx => by
    rw [extDeriv_congr_of_eqOn ((hU i).inter (hU j)) (fun y hy => hGd i j y hy) hx,
      (hG i).extDeriv_add (hK (c i j) univ) (mem_univ x)]
    simp only [K, extDeriv_constOfIsEmpty_const, Pi.zero_apply, add_zero]
  set ν := weightedSum I ρ fun j => extDeriv I (G j) with hνdef
  have hν : ∀ i, ∀ x ∈ U i, ν x = extDeriv I (G i) x := fun i x hx =>
    weightedSum_eq_of_forall (hρ1 x) fun j hj => hdG i j x ⟨hx, hρU j x hj⟩
  have hνs : IsSmoothForm I ν :=
    (isSmoothFormOn_weightedSum hρ hρs fun j =>
      ((hG j).extDeriv isOpen_univ).mono (subset_univ _)).isSmoothForm
  have hνd : extDeriv I ν = 0 := funext fun x => by
    obtain ⟨i, hi⟩ := hcov x
    rw [extDeriv_congr_of_eqOn (hU i) (hν i) hi,
      extDeriv_extDeriv_apply isOpen_univ (hG i) (mem_univ x)]
    rfl
  obtain ⟨h, hh, hhd⟩ := hH1 ν hνs hνd
  refine ⟨fun i => if hi : (U i).Nonempty then (G i - h) hi.some ![] else 0, fun i j hij => ?_⟩
  obtain ⟨x, hxi, hxj⟩ := hij
  have hconst : ∀ i, ∀ y ∈ U i, (G i - h) y ![] =
      if hi : (U i).Nonempty then (G i - h) hi.some ![] else 0 := fun i y hy => by
    rw [dif_pos ⟨y, hy⟩]
    refine (((hG i).mono (subset_univ _)).sub (hh.isSmoothFormOn (U i))).eq_of_isPreconnected
      (hU i) (hpc i) (fun z hz => ?_) hy (Exists.choose_spec (⟨y, hy⟩ : (U i).Nonempty))
    rw [((hG i).mono (subset_univ _)).extDeriv_sub (hh.isSmoothFormOn (U i)) hz, hhd, hν i z hz,
      sub_self]
  beta_reduce
  rw [← hconst i x hxi, ← hconst j x hxj]
  have e := congrArg (fun a : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ => a ![]) (hGd i j x ⟨hxi, hxj⟩)
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, hKv] at e
  simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
  linarith

end Manifold
