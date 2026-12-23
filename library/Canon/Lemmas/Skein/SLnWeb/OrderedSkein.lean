/-
The skein module of n-webs with cyclic orders as data.
-/
import Canon.Lemmas.Skein.SLnWeb.FullTwist

/-!
# The skein module of `n`-webs with cyclic orders as data

The source spans the stated `SLₙ` skein module by its `n`-webs up to isotopy, modulo relations that
are drawn as diagrams.  In a diagram the half-edges at every vertex leave counterclockwise in their
cyclic order.

If isotopies stay among the webs in this position, then the module is that of the library.  If they
may run through all `n`-webs, then half-edges at a vertex can pass over each other, and the module
is zero over every field in which a full twist of the framing does not have the value `1`.

## Main results

* `Skein.OrderedWeb.exists_linearEquiv_statedSLnSkein`: isotopy through webs in the position of the
  diagrams.
* `Skein.OrderedWeb.twist_smul_eq_of_isotopic_univ`,
  `Skein.OrderedWeb.subsingleton_quotient_isotopic_univ`: isotopy through all webs.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace OrderedWeb

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S] {R : Type*} [CommRing R]

/-- **The stated `SLₙ` skein algebra of the library is the skein module of the source** for webs in
the position of its diagrams: it is spanned by the stated `n`-webs of the source whose half-edges
leave counterclockwise in their cyclic orders, up to isotopy through such webs, modulo the
relations. -/
theorem exists_linearEquiv_statedSLnSkein (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (n : ℕ) (v : Rˣ) :
    ∃ Θ : (({P : OrderedWeb I S n // P.IsCounterclockwise o} →₀ R) ⧸ Submodule.span R
        ({x | ∃ P P' : {P : OrderedWeb I S n // P.IsCounterclockwise o},
            Isotopic {P | P.IsCounterclockwise o} P.1 P'.1 ∧
              x = Finsupp.single P 1 - Finsupp.single P' 1} ∪
          {c | (c.mapDomain toFramedWeb : FramedWeb I S n →₀ R) ∈
            FramedWeb.interiorRelators n o (v ^ 2) ∪ FramedWeb.wallRelators n o v})) ≃ₗ[R]
        StatedSLnSkein n o R v,
      ∀ P, Θ (Submodule.Quotient.mk (Finsupp.single P 1)) =
        StatedSLnSkein.mk o R v (toFramedWeb P) := by
  let B := Submodule.span R ({x | ∃ W W' : FramedWeb I S n, W.Isotopic W' ∧
    x = Finsupp.single W (1 : R) - Finsupp.single W' 1} ∪
      (FramedWeb.interiorRelators n o (v ^ 2) ∪ FramedWeb.wallRelators n o v))
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : (_ ⧸ B) ≃ₗ[R] StatedSLnSkein n o R v, _ :=
    StatedSLnSkein.exists_linearEquiv
  set A := Submodule.span R ({x | ∃ P P' : {P : OrderedWeb I S n // P.IsCounterclockwise o},
    Isotopic {P | P.IsCounterclockwise o} P.1 P'.1 ∧
      x = Finsupp.single P (1 : R) - Finsupp.single P' 1} ∪
        {c | (c.mapDomain toFramedWeb : FramedWeb I S n →₀ R) ∈
          FramedWeb.interiorRelators n o (v ^ 2) ∪ FramedWeb.wallRelators n o v})
  let π : ({P : OrderedWeb I S n // P.IsCounterclockwise o} →₀ R) →ₗ[R] FramedWeb I S n →₀ R :=
    Finsupp.lmapDomain R R toFramedWeb
  obtain ⟨g, hg⟩ := (surjective_toFramedWeb hE o n).hasRightInverse
  let γ : (FramedWeb I S n →₀ R) →ₗ[R] {P : OrderedWeb I S n // P.IsCounterclockwise o} →₀ R :=
    Finsupp.lmapDomain R R g
  have hπγ : ∀ y, π (γ y) = y := fun y => by
    show (Finsupp.mapDomain g y).mapDomain toFramedWeb = y
    rw [← Finsupp.mapDomain_comp, hg.comp_eq_id, Finsupp.mapDomain_id]
  have hAB : A ≤ B.comap π := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨P, P', h, rfl⟩ | hx)
    · exact Submodule.subset_span (.inl ⟨_, _, (isotopic_toFramedWeb_iff hE P P').2 h,
        by rw [map_sub]; simp [π]⟩)
    · exact Submodule.subset_span (.inr hx)
  have hBA : B ≤ A.comap γ := by
    refine Submodule.span_le.2 ?_
    rintro y (⟨W, W', h, rfl⟩ | hy)
    · exact Submodule.subset_span (.inl ⟨g W, g W', (isotopic_toFramedWeb_iff hE _ _).1
        (by rwa [hg, hg]), by rw [map_sub]; simp [γ]⟩)
    · exact Submodule.subset_span (.inr (show π (γ y) ∈ _ by rwa [hπγ]))
  have hγπ : ∀ x, γ (π x) - x ∈ A := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact A.add_mem hx hy
    | single P r =>
      have h : γ (π (Finsupp.single P r)) - Finsupp.single P r =
          r • (Finsupp.single (g (toFramedWeb P)) 1 - Finsupp.single P 1) := by
        simp [π, γ, smul_sub]
      rw [h]
      exact A.smul_mem _ (Submodule.subset_span (.inl ⟨_, P, .rel _ _
        (deformation_of_toFramedWeb_eq hE (hg _)), rfl⟩))
  let e : (_ ⧸ A) ≃ₗ[R] _ ⧸ B := .ofLinearMap (A.mapQ B π hAB) (B.mapQ A γ hBA)
    (Submodule.linearMap_qext _ (LinearMap.ext fun y => congrArg Submodule.Quotient.mk (hπγ y)))
    (Submodule.linearMap_qext _ (LinearMap.ext fun x => (Submodule.Quotient.eq A).2 (hγπ x)))
  exact ⟨e.trans Θ, fun P => (congrArg (fun y => Θ (Submodule.Quotient.mk y))
    Finsupp.mapDomain_single).trans (hΘ _)⟩

end

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ}

/-- **Isotopy through all `n`-webs contradicts the relations of the source.**  Let a function on the
stated `n`-webs of the source, over a surface with boundary, have equal values on webs that are
isotopic through all `n`-webs, and let it satisfy the relations, which are drawn for webs whose
half-edges leave counterclockwise.  Then its values do not change when they are multiplied by the
value `(-1)^(n-1) q^((n²-1)/n)` of a full twist.  The deformations here are smooth; continuous ones
identify more webs. -/
theorem twist_smul_eq_of_isotopic_univ {R : Type*} [CommRing R] {v : Rˣ} {M : Type*}
    [AddCommGroup M] [Module R M] (hS : ((𝓡∂ 2).boundary S).Nonempty)
    {F : OrderedWeb (𝓡∂ 2) S n → M} (hiso : ∀ P P', P.Isotopic univ P' → F P = F P')
    (hrel : ∀ c : {P : OrderedWeb (𝓡∂ 2) S n // P.IsCounterclockwise o} →₀ R,
      (c.mapDomain toFramedWeb : FramedWeb (𝓡∂ 2) S n →₀ R) ∈
        FramedWeb.interiorRelators n o (v ^ 2) ∪ FramedWeb.wallRelators n o v →
          (c.sum fun P r => r • F P) = 0) (P : OrderedWeb (𝓡∂ 2) S n) :
    ((-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R)) • F P = F P := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨g, hg⟩ := (surjective_toFramedWeb hE o n).hasRightInverse
  have hF : ∀ P : {P : OrderedWeb (𝓡∂ 2) S n // P.IsCounterclockwise o},
      F (g (toFramedWeb P)) = F P := fun P =>
    hiso _ _ (Isotopic.isotopic_univ (.rel _ _ (deformation_of_toFramedWeb_eq hE (hg _))))
  obtain ⟨P', hP', h, -⟩ := exists_isotopic_isCounterclockwise hE o P
  rw [hiso _ _ h, ← hF ⟨P', hP'⟩]
  refine FramedWeb.twist_smul_eq_of_isotopic_univ hS (f := fun W => F (g W)) (fun c hc => ?_)
    (fun P P' h => by rw [hF, hF, hiso _ _ h]) _
  have h1 := hrel (c.mapDomain g) (by
    rwa [← Finsupp.mapDomain_comp, hg.comp_eq_id, Finsupp.mapDomain_id])
  rwa [Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])] at h1

/-- **With isotopies through all `n`-webs the skein module of the source would be zero**, over every
surface with boundary and every field in which a full twist does not have the value `1`. -/
theorem subsingleton_quotient_isotopic_univ {K : Type*} [Field K] {v : Kˣ}
    (hS : ((𝓡∂ 2).boundary S).Nonempty)
    (hv : (-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Kˣ) : K) ≠ 1) :
    Subsingleton ((OrderedWeb (𝓡∂ 2) S n →₀ K) ⧸ Submodule.span K
      ({x | ∃ P P' : OrderedWeb (𝓡∂ 2) S n, P.Isotopic univ P' ∧
          x = Finsupp.single P 1 - Finsupp.single P' 1} ∪
        {x | ∃ c : {P : OrderedWeb (𝓡∂ 2) S n // P.IsCounterclockwise o} →₀ K,
          (c.mapDomain toFramedWeb : FramedWeb (𝓡∂ 2) S n →₀ K) ∈
              FramedWeb.interiorRelators n o (v ^ 2) ∪ FramedWeb.wallRelators n o v ∧
            x = c.mapDomain Subtype.val})) := by
  set A := Submodule.span K ({x | ∃ P P' : OrderedWeb (𝓡∂ 2) S n, P.Isotopic univ P' ∧
    x = Finsupp.single P (1 : K) - Finsupp.single P' 1} ∪
      {x | ∃ c : {P : OrderedWeb (𝓡∂ 2) S n // P.IsCounterclockwise o} →₀ K,
        (c.mapDomain toFramedWeb : FramedWeb (𝓡∂ 2) S n →₀ K) ∈
            FramedWeb.interiorRelators n o (v ^ 2) ∪ FramedWeb.wallRelators n o v ∧
          x = c.mapDomain Subtype.val})
  have h0 : ∀ P : OrderedWeb (𝓡∂ 2) S n, A.mkQ (Finsupp.single P 1) = 0 := fun P => by
    have h1 := twist_smul_eq_of_isotopic_univ (o := o) (v := v) hS
      (F := fun P => A.mkQ (Finsupp.single P 1)) (fun P P' h => (Submodule.Quotient.eq A).2
        (Submodule.subset_span (.inl ⟨P, P', h, rfl⟩))) (fun c hc => ?_) P
    · rw [← sub_eq_zero, ← one_smul K (A.mkQ _), smul_smul, ← sub_smul, mul_one] at h1
      exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hv)
    · have h2 : A.mkQ (c.mapDomain Subtype.val) = 0 :=
        (Submodule.Quotient.mk_eq_zero A).2 (Submodule.subset_span (.inr ⟨c, hc, rfl⟩))
      rw [Finsupp.mapDomain, map_finsuppSum] at h2
      exact (Finsupp.sum_congr fun P _ => by
        rw [← map_smul, Finsupp.smul_single_one]).trans h2
  have h1 : A.mkQ = 0 := Finsupp.lhom_ext fun P r => by
    rw [← Finsupp.smul_single_one, map_smul, h0, smul_zero, LinearMap.zero_apply]
  rw [Submodule.Quotient.subsingleton_iff, ← A.ker_mkQ, h1, LinearMap.ker_zero]

end OrderedWeb

end Skein

end
