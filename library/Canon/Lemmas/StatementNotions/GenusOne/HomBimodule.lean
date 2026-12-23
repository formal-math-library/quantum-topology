/-
The homomorphisms from one vector bundle to a twist of another one, as a module over the
endomorphisms of the second.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Bundles
import Canon.Lemmas.StatementNotions.GenusOne.ChartRegular
import Canon.Lemmas.StatementNotions.GenusOne.HomLattices
import Canon.Lemmas.StatementNotions.GenusOne.LocalSequences
import Canon.Lemmas.StatementNotions.GenusOne.SelfExtensions
import Canon.Lemmas.StatementNotions.GenusOne.SmallFibres

/-!
# The bimodule of two vector bundles

Lemmas only: let a lattice `Q` and a graded lattice `Z` generate two vector bundles on a projective
scheme with small fibres over a regular domain. Over the ring `B` of the endomorphisms of the second
bundle, the module of the homomorphisms from `Q` to `Z n` has the endomorphisms of the first bundle
and no self-extensions, if `n` is large.

## Main results

* `StatementNotions.GenusOne.exists_forall_isWeaklyRegular_homLattice`: its depth at all primes.
* `StatementNotions.GenusOne.exists_forall_homLattice`: **its endomorphisms and extensions.**
-/

universe u

open RingTheory.Sequence CategoryTheory Abelian

namespace StatementNotions.GenusOne

variable {R K : Type u} [CommRing R] [IsDomain R] [IsRegularRing R] [Field K] [Algebra R K]
  [FaithfulSMul R K] [Algebra.IsAlgebraic R K] {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → K}
  (hx : ∀ i, x i ≠ 0) (hsmall : HasSmallFibres R x) (hO : ∀ i, IsRegularRing (chartRing R x i))
  (hO' : ∀ i, IsIntegrallyClosedIn (chartRing R x i) K) {d : ℕ} (hd : ringKrullDim R ≤ d)
  {V : Type u} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {C : ∀ i, Submodule (chartRing R x i) V} (hC : ∀ i, Module.Projective (chartRing R x i) (C i))
  {Q : Submodule R V} (hQ : Q.FG) (hQV : Submodule.span K (Q : Set V) = ⊤) {k : ℕ}
  (hQC : ∀ i, C i = Submodule.span (chartRing R x i) ((fun v => (x i ^ k)⁻¹ • v) '' (Q : Set V)))
  {W B : Type u} [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W] [Ring B]
  [Algebra R B] [Module B W] [SMulCommClass K B W] [IsScalarTower R B W]
  {C' : ∀ i, Submodule (chartRing R x i) W} (hC' : IsBundle x C') {Z : ℕ → Submodule B W}
  (hZ : ∀ i n, ∀ w ∈ Z n, x i • w ∈ Z (n + 1)) {m : ℕ} (hZm : ((Z m).restrictScalars R).FG)
  (hgen : ∀ n ≥ m, ∀ w ∈ Z (n + 1), ∃ v : ι → W, (∀ i, v i ∈ Z n) ∧ w = ∑ i, x i • v i)
  (hZC : ∀ i w, w ∈ C' i ↔ ∃ n, x i ^ n • w ∈ Z n)

include hx hsmall hO hO' hd hC hQ hQV hQC hC' hZ hZm hgen hZC

omit [Nonempty ι] in
/-- **The depth of the module of homomorphisms** at all primes. -/
theorem exists_forall_isWeaklyRegular_homLattice :
    ∃ n₀, ∀ n ≥ n₀, ∀ (ξ : Ideal R) [ξ.IsPrime], ∃ e : ℕ, (e = 0 ∨ (2 * e + 1 : ℕ) ≤ ξ.height) ∧
      ∃ rs : List R, (∀ r ∈ rs, r ∈ ξ) ∧ ξ.height ≤ (rs.length + e : ℕ) ∧
        IsWeaklyRegular (LocalizedModule ξ.primeCompl (homLattice K Q (Z n))) rs := by
  have hCV (i) := span_eq_top_of_eq_span hQV (inv_ne_zero (pow_ne_zero k (hx i))) (hQC i)
  obtain ⟨m', hfg, hgen'⟩ := exists_fg_homLattice hQ hQV hZ hZm hgen
  obtain ⟨n₀, h₀⟩ := exists_forall_isWeaklyRegular hx
    (fun n => (homLattice K Q (Z n)).restrictScalars R)
    (fun i n φ hφ v hv => hZ i n _ (hφ v hv)) hfg hgen' d
  refine ⟨n₀, fun n hn ξ _ => ?_⟩
  obtain ⟨e, -, he, -, -, h⟩ := hsmall.exists_height_le hx ξ
  refine ⟨e, mod_cast he, ?_⟩
  have hfin : ξ.height ≤ d := mod_cast (Ideal.height_le_ringKrullDim_of_ne_top
    (Ideal.IsPrime.ne_top ‹ξ.IsPrime›)).trans hd
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hfin)
  obtain ⟨rs, hrs, hlen, hw⟩ := exists_forall_isWeaklyRegular_localized (ξ := ξ) (n := c - e)
    (O := fun i => chartRing R x i) fun i P hP hPξ => by
      rw [ENat.natCast_sub, hc]
      exact tsub_le_iff_right.2 (h i P hP hPξ)
  refine ⟨rs, hrs, by rw [← hc, hlen]; exact_mod_cast Nat.le_add_of_sub_le le_rfl, ?_⟩
  have h1 : IsWeaklyRegular (atPrime ξ ((homLattice K Q (Z n)).restrictScalars R)) rs := by
    refine h₀ n hn ξ rs ?_ fun i D hD => ?_
    · have : c ≤ d := by exact_mod_cast hc ▸ hfin
      omega
    have := hC i
    have := hC'.projective i
    refine isWeaklyRegular_atPrime_hom (O := chartRing R x i) (C := C i) (C' := C' i)
      (c := x i ^ k / x i ^ n) (integralClosure_le_of_isIntegrallyClosedIn (hO' i))
      (fg_of_eq_span hQ (hQC i)) (hCV i) (hC'.fg i) (hC'.span_eq_top i) (hw i)
      (div_ne_zero (pow_ne_zero _ (hx i)) (pow_ne_zero _ (hx i))) fun φ => (hD φ).trans ?_
    have hφ (v : V) : (x i ^ k / x i ^ n) • φ ((x i ^ k)⁻¹ • v) = (x i ^ n)⁻¹ • φ v := by
      have := hx i
      rw [map_smul, smul_smul]
      congr 1
      field_simp
    constructor
    · rintro ⟨l, hl⟩ v hv
      rw [hQC i] at hv
      refine (Submodule.span_le (p := (C' i).comap
        (((x i ^ k / x i ^ n) • φ).restrictScalars (chartRing R x i)))).2 ?_ hv
      rintro _ ⟨v, hv, rfl⟩
      refine (hZC i _).2 ⟨n + l, ?_⟩
      change x i ^ (n + l) • (x i ^ k / x i ^ n) • φ ((x i ^ k)⁻¹ • v) ∈ _
      rw [hφ, pow_add, mul_comm, mul_smul, smul_inv_smul₀ (pow_ne_zero n (hx i))]
      exact hl v hv
    · intro h
      obtain ⟨T, hT⟩ := hQ
      have h2 (v : V) (hv : v ∈ T) : ∃ l, ∀ l' ≥ l, x i ^ l' • (x i ^ n)⁻¹ • φ v ∈ Z l' := by
        have h3 := h ((x i ^ k)⁻¹ • v)
          (hQC i ▸ Submodule.subset_span ⟨v, hT ▸ Submodule.subset_span hv, rfl⟩)
        rw [hφ] at h3
        obtain ⟨l, hl⟩ := (hZC i _).1 h3
        exact mem_chartLattice (A := fun n => (Z n).restrictScalars R) (hZ i) hl
      choose! l hl using h2
      refine ⟨T.sup l, fun v hv => ?_⟩
      have h3 : Q ≤ ((Z (n + T.sup l)).restrictScalars R).comap
          ((x i ^ T.sup l • φ).restrictScalars R) := by
        rw [← hT, Submodule.span_le]
        intro v hv
        have := hl v hv (n + T.sup l) ((Finset.le_sup hv).trans (Nat.le_add_left _ _))
        rwa [pow_add, mul_comm, mul_smul, smul_inv_smul₀ (pow_ne_zero n (hx i))] at this
      exact h3 hv
  have := isLocalizedModule_atPrime (K := K) ξ ((homLattice K Q (Z n)).restrictScalars R)
  exact ((IsLocalizedModule.iso ξ.primeCompl (Submodule.inclusion (le_atPrime ξ
    ((homLattice K Q (Z n)).restrictScalars R)))).isWeaklyRegular_congr rs).2 h1

/-- **The module of the homomorphisms** from one bundle to a large twist of another one, over the
endomorphisms `B` of the second: its endomorphisms are those of the first bundle, and it has no
self-extensions. -/
theorem exists_forall_homLattice
    [Module.Projective R (⨅ i, homLattice K ((C i).restrictScalars R) ((C i).restrictScalars R) :
      Submodule R (V →ₗ[K] V))]
    [Nontrivial W] [Module.Projective R B] [Module.Finite R B] (τ : B →ₗ[R] R)
    (hτ : ∀ f : B →ₗ[R] R, ∃! c : B, ∀ b, f b = τ (b * c))
    (hB : ∀ M : ModuleCat.{u} B, Module.Finite B M → ∃ n : ℕ, HasProjectiveDimensionLE M n)
    (hBW : ∀ g : Module.End K W, (∀ i, ∀ w ∈ C' i, g w ∈ C' i) → ∃ b : B, ∀ w, g w = b • w) :
    ∃ n₀, ∀ n ≥ n₀, Module.Finite R (homLattice K Q (Z n)) ∧
      (∀ g : Module.End K V, (∀ i, ∀ v ∈ C i, g v ∈ C i) → ∀ φ ∈ homLattice K Q (Z n),
        φ ∘ₗ g ∈ homLattice K Q (Z n)) ∧
      (∀ f : homLattice K Q (Z n) →ₗ[B] homLattice K Q (Z n), ∃! g : Module.End K V,
        (∀ i, ∀ v ∈ C i, g v ∈ C i) ∧ ∀ φ, (f φ : V →ₗ[K] W) = φ ∘ₗ g) ∧
      ∀ i, Subsingleton (Ext (ModuleCat.of B (homLattice K Q (Z n)))
        (ModuleCat.of B (homLattice K Q (Z n))) (i + 1)) := by
  have hCV (i) := span_eq_top_of_eq_span hQV (inv_ne_zero (pow_ne_zero k (hx i))) (hQC i)
  have : FiniteDimensional K V := by
    obtain ⟨T, rfl⟩ := hQ
    exact ⟨T, by rw [← hQV, Submodule.span_span_of_tower]⟩
  obtain ⟨m', hfg, hgen'⟩ := exists_fg_homLattice hQ hQV hZ hZm hgen
  obtain ⟨n₀, h₀⟩ := exists_forall_isWeaklyRegular_homLattice hx hsmall hO hO' hd hC hQ hQV hQC hC'
    hZ hZm hgen hZC
  obtain ⟨n₁, h₁⟩ := exists_forall_mem_of_pow_smul_mem hx
    (N := fun n => (Z n).restrictScalars R) hZ hZm hgen
  refine ⟨max m' (max n₀ n₁), fun n hn => ?_⟩
  have hfin : ∀ n ≥ m', ((homLattice K Q (Z n)).restrictScalars R).FG := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact hfg
    | succ n hn ih =>
      exact fg_of_eq_sum_smul ih (fun i φ hφ v hv => hZ i n _ (hφ v hv)) (hgen' n hn)
  have hfin : Module.Finite R (homLattice K Q (Z n)) :=
    Module.Finite.iff_fg.2 (hfin n ((le_max_left _ _).trans hn))
  have hY (i) := forall_mem_iff_mem_span_homLattice hx hQ hZ (n := n)
    (fun l hl => hgen' l (by omega)) (hQC i) (hZC i)
  have hcomp (g : Module.End K V) (hg : ∀ i, ∀ v ∈ C i, g v ∈ C i) :
      ∀ φ ∈ homLattice K Q (Z n), φ ∘ₗ g ∈ homLattice K Q (Z n) := fun φ hφ v hv => by
    refine h₁ n (by omega) _ fun i => ?_
    have h2 := (hY i ((x i ^ k / x i ^ n) • φ)).2 (Submodule.subset_span ⟨φ, hφ, rfl⟩) _
      (hg i ((x i ^ k)⁻¹ • v) (by rw [hQC i]; exact Submodule.subset_span ⟨v, hv, rfl⟩))
    obtain ⟨l, hl⟩ := (hZC i _).1 h2
    obtain ⟨l, hl⟩ := mem_chartLattice (A := fun n => (Z n).restrictScalars R) (hZ i) hl
    refine ⟨l, ?_⟩
    convert hl (n + l) (by omega) using 1
    have := hx i
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul, LinearMap.comp_apply]
    congr 1
    field_simp
    ring
  -- the lattice separates vectors
  have hsep (v : V) (hv : ∀ φ ∈ homLattice K Q (Z n), φ v = 0) : v = 0 := by
    by_contra hv0
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨l, hl⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K v).1 hv0)
    let i := Classical.arbitrary ι
    obtain ⟨s, hs, h⟩ := exists_forall_smul_apply_mem
      (integralClosure_le_of_isIntegrallyClosedIn (hO' i)) (fg_of_eq_span hQ (hQC i))
      (hC'.span_eq_top i) (l.smulRight w)
    have h1 := Submodule.span_le (p := LinearMap.ker ((LinearMap.applyₗ (R := K) (M₂ := W)
      v).restrictScalars (chartRing R x i))).2 ?_ ((hY i (algebraMap R K s • _)).1 h)
    · exact smul_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).2 hs)
        (smul_ne_zero hl hw) h1
    · rintro _ ⟨φ, hφ, rfl⟩
      change (x i ^ k / x i ^ n) • φ v = 0
      rw [hv φ hφ, smul_zero]
  have hend (f : homLattice K Q (Z n) →ₗ[B] homLattice K Q (Z n)) : ∃! g : Module.End K V,
      (∀ i, ∀ v ∈ C i, g v ∈ C i) ∧ ∀ φ, (f φ : V →ₗ[K] W) = φ ∘ₗ g := by
    obtain ⟨g, hg, hf⟩ := exists_forall_eq_comp_of_charts (fun i => chartRing R x i) hO' C C'
      (fun i => ⟨fg_of_eq_span hQ (hQC i), hC i, hCV i⟩) (fun i => ⟨hC'.fg i, hC'.span_eq_top i⟩)
      hBW _ hY f
    refine ⟨g, ⟨hg, hf⟩, fun g' hg' => LinearMap.ext fun v => sub_eq_zero.1 (hsep _ fun φ hφ => ?_)⟩
    have := LinearMap.congr_fun ((hf ⟨φ, hφ⟩).symm.trans (hg'.2 ⟨φ, hφ⟩)) v
    rw [map_sub]
    exact sub_eq_zero.2 this.symm
  refine ⟨hfin, hcomp, hend, fun i => ?_⟩
  let E : Submodule R (V →ₗ[K] V) :=
    ⨅ i, homLattice K ((C i).restrictScalars R) ((C i).restrictScalars R)
  have hE (g : V →ₗ[K] V) : g ∈ E ↔ ∀ i, ∀ v ∈ C i, g v ∈ C i := Submodule.mem_iInf _
  let F : E →ₗ[R] (homLattice K Q (Z n) →ₗ[B] homLattice K Q (Z n)) :=
    { toFun := fun g =>
        { toFun := fun φ => ⟨(φ : V →ₗ[K] W) ∘ₗ (g : V →ₗ[K] V), hcomp g ((hE g).1 g.2) φ φ.2⟩
          map_add' := fun φ ψ => rfl
          map_smul' := fun b φ => rfl }
      map_add' := fun g h => LinearMap.ext fun φ => Subtype.ext (LinearMap.comp_add _ _ _)
      map_smul' := fun r g => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun v =>
        map_smul ((φ : V →ₗ[K] W).restrictScalars R) r ((g : V →ₗ[K] V) v)) }
  have hF : Function.Bijective F := by
    refine ⟨fun g h hgh => Subtype.ext ((hend (F g)).unique ⟨(hE g).1 g.2, fun φ => rfl⟩
      ⟨(hE h).1 h.2, fun φ => by rw [hgh]; rfl⟩), fun f => ?_⟩
    obtain ⟨g, hg, -⟩ := hend f
    exact ⟨⟨g, (hE g).2 hg.1⟩, LinearMap.ext fun φ => Subtype.ext (hg.2 φ).symm⟩
  have : Module.Projective R (homLattice K Q (Z n) →ₗ[B] homLattice K Q (Z n)) :=
    .of_equiv (LinearEquiv.ofBijective F hF)
  have : Module.Finite B (homLattice K Q (Z n)) := .of_restrictScalars_finite R _ _
  exact subsingleton_ext_self (fun ξ _ => inferInstance) τ hτ hB (h₀ n (by omega)) i

end StatementNotions.GenusOne
