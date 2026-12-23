/-
Areas in the factors of a symmetric product that are nearly positive.
-/
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Lemmas.FloerAnalysis.EN.Bound
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Nearly positive areas

Let `J₀` be a path of almost complex structures on the symmetric product of a compact surface
that is the complex structure at the tuples with a point in a closed set `C`.  Two tangent vectors
`v` and `w` of the product with `dq w = J₀ (dq v)` span areas of the right sign in the factors
whose points lie in `C`.  For paths near `J₀` these areas are at least `-ε` times the sum of the
squares of `v` and `w`, off a neighbourhood of the diagonal.

* `RefinedNotions.SignedNaturality.eventually_neg_inner_le`: the bound near a path.
-/

open scoped Manifold ContDiff Topology
open Bundle FloerAnalysis HeegaardFloer HeegaardFloer.PathCoefficients Set Filter Function

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}

/-- **Nearly positive areas.**  Near a path that is the complex structure at the tuples with a
point in `C`, the areas in the factors at the points of `C` are not very negative. -/
theorem eventually_neg_inner_le [CompactSpace S] {V : Set (SymmetricProductSpace S d)}
    (hV : IsOpen V) (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {C : Set S} (hC : IsClosed C)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀)
    (hJC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S, (∃ k, p k ∈ C) → ∀ ξ : Fin d → ℂ,
      J₀ s (SymmetricProductSpace.mk p) ξ = Complex.I • ξ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in 𝓝[{A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
        IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) A}] J₀,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
        ∀ v w : Fin d → ℂ, mkDeriv p w = J s (SymmetricProductSpace.mk p) (mkDeriv p v) →
        ∀ k, p k ∈ C → -g.inner (p k) (Complex.I * v k) (w k) ≤
          ε * ∑ j, (g.inner (p j) (v j) (v j) + g.inner (p j) (w j) (w j)) := by
  set Q := {A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) A}
  set q : Q := ⟨J₀, hJ₀⟩
  have hc := PathSpace.continuous_action (Q := Q) fun J hJ => contDiffOn_coefficients hJ.2
  have : T2Space (TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
    FurtherTheory.VectorBundleCharts.t2Space_totalSpace (Fin d → ℂ)
      (TangentSpace 𝓘(ℝ, Fin d → ℂ) : SymmetricProductSpace S d → Type _)
  have hI : Continuous fun z : TangentBundle 𝓘(ℝ, ℂ) S =>
      (⟨z.1, Complex.I * (show ℂ from z.2)⟩ : TangentBundle 𝓘(ℝ, ℂ) S) :=
    (ComplexStructurePath.contMDiff_tangent_smul_I (E := ℂ) (X := S)).continuous
  let P : Fin d → Q → Icc (0 : ℝ) 1 × (Fin d → S) → Prop := fun k J c => ∀ v w : Fin d → ℂ,
    mkDeriv c.2 w = J.1 c.1 (SymmetricProductSpace.mk c.2) (mkDeriv c.2 v) →
      -g.inner (c.2 k) (Complex.I * v k) (w k) ≤
        ε * ∑ j, (g.inner (c.2 j) (v j) (v j) + g.inner (c.2 j) (w j) (w j))
  -- near one parameter and one tuple
  have key : ∀ (k : Fin d) (c : Icc (0 : ℝ) 1 × (Fin d → S)),
      SymmetricProductSpace.mk c.2 ∉ V ∧ c.2 k ∈ C → ∀ᶠ z in 𝓝 (q, c), P k z.1 z.2 := by
    rintro k ⟨s₀, p₀⟩ ⟨hpV, hpC⟩
    have hinj : Injective p₀ := not_not.1 fun h => hpV (hdiag ⟨p₀, h, rfl⟩)
    set e := trivializationAt (Fin d → ℂ) (TangentSpace (tupleModel d)) p₀ with he
    have he₀ : p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₀
    have hbase : (fun z : Q × (Icc (0 : ℝ) 1 × (Fin d → S)) => z.2.2) ⁻¹' e.baseSet ∈
        𝓝 (q, (s₀, p₀)) :=
      continuous_snd.snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he₀)
    have hzero : ∀ v, tupleVector p₀ p₀ v = 0 → v = 0 := fun v h0 => by
      rw [← e.continuousLinearMapAt_symmL (R := ℝ) he₀ v]
      exact (congrArg _ h0).trans (map_zero _)
    have h1 : ∀ a : (Fin d → ℂ) × (Fin d → ℂ), ContinuousAt
        (fun b : (Q × (Icc (0 : ℝ) 1 × (Fin d → S))) × ((Fin d → ℂ) × (Fin d → ℂ)) =>
          (b.1.2.2, b.2.1)) ((q, (s₀, p₀)), a) := fun a =>
      (continuous_fst.snd.snd.prodMk continuous_snd.fst).continuousAt
    have h2 : ∀ a : (Fin d → ℂ) × (Fin d → ℂ), ContinuousAt
        (fun b : (Q × (Icc (0 : ℝ) 1 × (Fin d → S))) × ((Fin d → ℂ) × (Fin d → ℂ)) =>
          (b.1.2.2, b.2.2)) ((q, (s₀, p₀)), a) := fun a =>
      (continuous_fst.snd.snd.prodMk continuous_snd.snd).continuousAt
    have hD : ∀ a : Fin d → ℂ, ContinuousAt (fun b : (Fin d → S) × (Fin d → ℂ) =>
        (⟨SymmetricProductSpace.mk b.1, mkDeriv b.1 (tupleVector p₀ b.1 b.2)⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (p₀, a) := fun a =>
      (contMDiff_mk_real.continuous_tangentMap le_rfl).continuousAt.comp
        (continuousAt_tupleVector p₀ a)
    set F := fun b : (Q × (Icc (0 : ℝ) 1 × (Fin d → S))) × ((Fin d → ℂ) × (Fin d → ℂ)) =>
      ∑ j, (g.inner (b.1.2.2 j) (tupleVector p₀ b.1.2.2 b.2.1 j)
          (tupleVector p₀ b.1.2.2 b.2.1 j) +
        g.inner (b.1.2.2 j) (tupleVector p₀ b.1.2.2 b.2.2 j) (tupleVector p₀ b.1.2.2 b.2.2 j))
      with hF
    have hFc : ∀ a, ContinuousAt F ((q, (s₀, p₀)), a) := fun a =>
      tendsto_finsetSum _ fun j _ => (continuousAt_inner_surface g
        ((continuousAt_tupleVector_apply p₀ a.1 j).comp_of_eq (h1 a) rfl)
        ((continuousAt_tupleVector_apply p₀ a.1 j).comp_of_eq (h1 a) rfl)).add
        (continuousAt_inner_surface g
          ((continuousAt_tupleVector_apply p₀ a.2 j).comp_of_eq (h2 a) rfl)
          ((continuousAt_tupleVector_apply p₀ a.2 j).comp_of_eq (h2 a) rfl))
    have hFh : ∀ x a, ∀ c : ℝ, F (x, c • a) = c ^ 2 * F (x, a) := fun x a c => by
      simp only [hF, Prod.smul_fst, Prod.smul_snd, map_smul, Finset.mul_sum, Pi.smul_apply,
        inner_smul_smul, mul_add]
    refine (exists_eventually_forall_le_mul (x₀ := (q, (s₀, p₀))) hbase
      (F := (Fin d → ℂ) × (Fin d → ℂ)) (f := F)
      (h := fun b => ε * F b + g.inner (b.1.2.2 k) (Complex.I * tupleVector p₀ b.1.2.2 b.2.1 k)
        (tupleVector p₀ b.1.2.2 b.2.2 k))
      (R := {b | mkDeriv b.1.2.2 (tupleVector p₀ b.1.2.2 b.2.2) = b.1.1.1 b.1.2.1
        (SymmetricProductSpace.mk b.1.2.2) (mkDeriv b.1.2.2 (tupleVector p₀ b.1.2.2 b.2.1))})
      hFc
      (fun a => ((hFc a).const_mul ε).add (continuousAt_inner_surface g
        (hI.continuousAt.comp ((continuousAt_tupleVector_apply p₀ a.1 k).comp_of_eq (h1 a) rfl))
        ((continuousAt_tupleVector_apply p₀ a.2 k).comp_of_eq (h2 a) rfl)))
      (fun a ha => ?_) (fun x _ a c h => ?_) (fun x _ a c => hFh x a c) (fun x _ a c => ?_)
      (fun a ha hmem => ?_)).elim fun M hM => ?_
    · have hl := (hD a.2).comp_of_eq (h2 a) rfl
      have hr := hc.continuousAt.comp_of_eq
        ((continuous_fst.fst.prodMk continuous_fst.snd.fst).continuousAt.prodMk
          ((hD a.1).comp_of_eq (h1 a) rfl)) rfl
      filter_upwards [(hl.prodMk hr).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds
        fun h => ha (TotalSpace.mk_injective _ h))] with b hb hbR
      exact hb (congrArg (TotalSpace.mk' _ _) hbR)
    · change mkDeriv x.2.2 (tupleVector p₀ x.2.2 (c • a.2)) = x.1.1 x.2.1 _ (mkDeriv x.2.2
        (tupleVector p₀ x.2.2 (c • a.1)))
      rw [map_smul (tupleVector _ _), map_smul (tupleVector _ _), map_smul (mkDeriv _),
        map_smul (mkDeriv _)]
      suffices hs : ∀ L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ∀ y, c • L y = L (c • y) from
        (congrArg (c • ·) h).trans (hs _ _)
      exact fun L y => (map_smul L c y).symm
    · dsimp only
      rw [hFh, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply,
        mul_smul_comm, inner_smul_smul]
      ring
    · have hw : tupleVector p₀ p₀ a.2 = Complex.I • tupleVector p₀ p₀ a.1 :=
        (bijective_mkDeriv hinj).1 (hmem.trans ((hJC s₀ s₀.2 p₀ ⟨k, hpC⟩ _).trans
          (mkDeriv_smul_I p₀ _).symm))
      have hv : tupleVector p₀ p₀ a.1 ≠ 0 := fun h =>
        ha (Prod.ext (hzero _ h) (hzero _ (by rw [hw, h, smul_zero])))
      have h3 : 0 < F ((q, (s₀, p₀)), a) := by
        simp only [hF, Finset.sum_add_distrib]
        exact add_pos_of_pos_of_nonneg (sum_inner_self_pos g p₀ hv)
          (Finset.sum_nonneg fun j _ => inner_surface_self_nonneg g _ _)
      refine add_pos_of_pos_of_nonneg (mul_pos hε h3) ?_
      dsimp only
      rw [hw]
      exact inner_surface_self_nonneg g _ _
    · filter_upwards [hM.2, hbase] with x hx hxe v w hvw
      obtain ⟨a, rfl⟩ := exists_tupleVector_eq hxe v
      obtain ⟨a', rfl⟩ := exists_tupleVector_eq hxe w
      have h0 : 0 ≤ F (x, (a, a')) := Finset.sum_nonneg fun j _ =>
        add_nonneg (inner_surface_self_nonneg g _ _) (inner_surface_self_nonneg g _ _)
      have := nonneg_of_mul_nonneg_right (h0.trans (hx (a, a') hvw)) hM.1
      exact neg_le_iff_add_nonneg.2 this
  have hK : ∀ k, IsCompact ((univ : Set (Icc (0 : ℝ) 1)) ×ˢ
      {p : Fin d → S | SymmetricProductSpace.mk p ∉ V ∧ p k ∈ C}) := fun k =>
    isCompact_univ.prod ((hV.preimage SymmetricProductSpace.mk.continuous).isClosed_compl.inter
      (hC.preimage (continuous_apply k))).isCompact
  rw [nhdsWithin_eq_map_subtype_coe (show J₀ ∈ Q from hJ₀)]
  refine eventually_map.2 ?_
  filter_upwards [eventually_all.2 fun k => (hK k).eventually_forall_of_forall_eventually
    (x₀ := q) (P := P k) fun c hc => key k c hc.2] with J hJ s hs p hp v w hvw k hk
  exact hJ k (⟨s, hs⟩, p) ⟨mem_univ _, hp, hk⟩ v w hvw

end RefinedNotions.SignedNaturality
