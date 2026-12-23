import Canon.Lemmas.Published5.ClosedDomain
import Canon.Published5.StarRepresentation

/-!
# Closed representations of a ∗-ring are the complete ones

The operators of a representation by unbounded operators have closures.  Their common domain is the
domain of the representation exactly if this domain is complete for the norms `x ↦ ‖ρ a x‖`.

## Main results

* `Published5.isStarRepresentation_iff_completeSpace`
-/

open Filter Topology
open scoped InnerProductSpace

namespace Published5

variable {A V : Type*} [Ring A] [StarRing A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {D : Submodule ℂ V}

/-- An adjoint of an operator is one of its closure. -/
theorem inner_eq_of_mem_closure {f g : Module.End ℂ D}
    (h : ∀ x y : D, ⟪(f x : V), (y : V)⟫_ℂ = ⟪(x : V), (g y : V)⟫_ℂ) {p : V × V}
    (hp : p ∈ closure (Set.range fun z : D => ((z : V), (f z : V)))) (y : D) :
    ⟪p.2, (y : V)⟫_ℂ = ⟪p.1, (g y : V)⟫_ℂ :=
  closure_minimal (t := {p : V × V | ⟪p.2, (y : V)⟫_ℂ = ⟪p.1, (g y : V)⟫_ℂ})
    (Set.range_subset_iff.2 fun z => h z y)
    (isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)) hp

variable {ρ : A →+* Module.End ℂ D}

/-- The norms of finitely many operators are bounded by that of one more. -/
theorem norm_apply_sq_le
    (h : ∀ a (x y : D), ⟪(ρ a x : V), (y : V)⟫_ℂ = ⟪(x : V), (ρ (star a) y : V)⟫_ℂ) {s : Finset A}
    {a : A} (ha : a ∈ s) (x : D) :
    ‖(ρ a x : V)‖ ^ 2 ≤ ‖(ρ (∑ c ∈ s, star c * c) x : V)‖ * ‖(x : V)‖ := by
  have key (c : A) : (⟪(ρ (star c * c) x : V), (x : V)⟫_ℂ).re = ‖(ρ c x : V)‖ ^ 2 := by
    rw [map_mul, Module.End.mul_apply, h, star_star]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  calc ‖(ρ a x : V)‖ ^ 2 ≤ ∑ c ∈ s, ‖(ρ c x : V)‖ ^ 2 :=
        Finset.single_le_sum (f := fun c => ‖(ρ c x : V)‖ ^ 2) (fun c _ => sq_nonneg _) ha
    _ = (⟪(ρ (∑ c ∈ s, star c * c) x : V), (x : V)⟫_ℂ).re := by
        simp only [map_sum, LinearMap.sum_apply, Submodule.coe_sum, sum_inner, Complex.re_sum, key]
    _ ≤ _ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

variable [CompleteSpace V]

/-- **Closed ∗-representations are the complete ones.**  The operators `ρ a` on the subspace `D` of
a Hilbert space are a ∗-representation, `Published5.IsStarRepresentation`, exactly if `D` is dense,
conjugate elements have adjoint operators, and `D` is complete for the norms `x ↦ ‖ρ a x‖`. -/
theorem isStarRepresentation_iff_completeSpace :
    IsStarRepresentation D ρ ↔ Dense (D : Set V) ∧
      (∀ a (x y : D), ⟪(ρ a x : V), (y : V)⟫_ℂ = ⟪(x : V), (ρ (star a) y : V)⟫_ℂ) ∧
      @CompleteSpace D (⨅ a, .comap (fun x => (ρ a x : V)) inferInstance) := by
  have hn (F : Filter D) (x : D) : F ≤ @nhds D (⨅ a, UniformSpace.comap (fun x => (ρ a x : V))
      inferInstance).toTopologicalSpace x ↔ ∀ a, Tendsto (fun y => (ρ a y : V)) F (𝓝 (ρ a x)) := by
    rw [UniformSpace.toTopologicalSpace_iInf, nhds_iInf, le_iInf_iff]
    refine forall_congr' fun a => ?_
    rw [UniformSpace.toTopologicalSpace_comap, nhds_induced, tendsto_iff_comap]
  have hc (F : Filter D) : @Cauchy D (⨅ a, UniformSpace.comap (fun x => (ρ a x : V)) inferInstance)
      F ↔ ∀ a, Cauchy (F.map fun x => (ρ a x : V)) := by
    rw [cauchy_iInf_uniformSpace]
    exact forall_congr' fun a => cauchy_comap_uniformSpace
  constructor
  · intro h
    refine ⟨h.dense, h.inner_apply, @CompleteSpace.mk _ (_) fun {F} hF => ?_⟩
    rw [hc] at hF
    have : F.NeBot := map_neBot_iff _ |>.1 (hF 1).1
    choose y hy using fun a => CompleteSpace.complete (hF a)
    have hy (a) : Tendsto (fun x => (ρ a x : V)) F (𝓝 (y a)) := hy a
    have h1 : Tendsto (fun x : D => (x : V)) F (𝓝 (y 1)) := by simpa using hy 1
    have hm (a) : (y 1, y a) ∈ closure (Set.range fun z : D => ((z : V), (ρ a z : V))) :=
      mem_closure_of_tendsto (h1.prodMk_nhds (hy a)) (.of_forall fun n => Set.mem_range_self n)
    have hx : y 1 ∈ D := h.closure_domain_le ((Submodule.mem_iInf _).2 fun a =>
      (mem_closure_domain_iff (isClosable_of_inner_apply h.dense (h.inner_apply a))).2 ⟨_, hm a⟩)
    refine ⟨⟨y 1, hx⟩, (hn _ _).2 fun a => ?_⟩
    convert hy a
    exact h.dense.eq_of_inner_left (𝕜 := ℂ) fun z hz => (h.inner_apply a ⟨_, hx⟩ ⟨z, hz⟩).trans
      (inner_eq_of_mem_closure (h.inner_apply a) (hm a) ⟨z, hz⟩).symm
  · rintro ⟨hD, h, hC⟩
    refine ⟨hD, h, fun x hx => ?_⟩
    choose y hy using fun a => (mem_closure_domain_iff (isClosable_of_inner_apply hD (h a))).1
      ((Submodule.mem_iInf _).1 hx a)
    have hu {a : A} {w : V}
        (hw : (x, w) ∈ closure (Set.range fun z : D => ((z : V), (ρ a z : V)))) : w = y a :=
      hD.eq_of_inner_left (𝕜 := ℂ) fun z hz => (inner_eq_of_mem_closure (h a) hw ⟨z, hz⟩).trans
        (inner_eq_of_mem_closure (h a) (hy a) ⟨z, hz⟩).symm
    let f (s : Finset A) : Filter D := ⨅ a ∈ s, comap (fun z => (ρ a z : V)) (𝓝 (y a))
    have hf (s) : (f s).NeBot := by
      obtain ⟨u, hu', hux⟩ := mem_closure_iff_seq_limit.1 (hy (∑ c ∈ s, star c * c))
      choose z hz using hu'
      have h1 : Tendsto (fun n => (z n : V)) atTop (𝓝 x) :=
        hux.fst_nhds.congr fun n => (congrArg Prod.fst (hz n)).symm
      have h2 : Tendsto (fun n => (ρ (∑ c ∈ s, star c * c) (z n) : V)) atTop
          (𝓝 (y (∑ c ∈ s, star c * c))) :=
        hux.snd_nhds.congr fun n => (congrArg Prod.snd (hz n)).symm
      refine neBot_of_le (f := map z atTop) (le_iInf₂ fun a ha => tendsto_iff_comap.1 ?_)
      have h3 : CauchySeq fun n => (ρ a (z n) : V) := by
        refine cauchySeq_iff_tendsto_dist_atTop_0.2 ?_
        have h4 := (cauchySeq_iff_tendsto_dist_atTop_0.1 h2.cauchySeq).mul
          (cauchySeq_iff_tendsto_dist_atTop_0.1 h1.cauchySeq)
        rw [mul_zero] at h4
        refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_)
          ((Real.continuous_sqrt.tendsto' _ _ Real.sqrt_zero).comp h4)
        refine Real.le_sqrt_of_sq_le ?_
        simpa [dist_eq_norm] using norm_apply_sq_le h ha (z p.1 - z p.2)
      obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete h3
      rwa [← hu (mem_closure_of_tendsto (h1.prodMk_nhds hw)
        (.of_forall fun n => Set.mem_range_self (z n)))]
    have hF : (⨅ s, f s).NeBot := iInf_neBot_of_directed'
      (Antitone.directed_ge fun s t hst => biInf_mono fun a ha => Finset.mem_of_subset hst ha) hf
    have ht (a) : Tendsto (fun z => (ρ a z : V)) (⨅ s, f s) (𝓝 (y a)) :=
      tendsto_iff_comap.2 ((iInf_le _ {a}).trans (by simp [f]))
    obtain ⟨x', hx'⟩ := @CompleteSpace.complete _ (_) hC _ ((hc _).2 fun a => (ht a).cauchy_map)
    have h1 := tendsto_nhds_unique ((hn _ _).1 hx' 1) (ht 1)
    have h2 : x = y 1 := hD.eq_of_inner_left (𝕜 := ℂ) fun z hz => by
      simpa using (inner_eq_of_mem_closure (h 1) (hy 1) ⟨z, hz⟩).symm
    rw [h2, ← h1, map_one]
    exact x'.2

end Published5
