/-
Monomials reached by functions with conditions at some of the points.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.GlobalTails
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.MarkedFunctions

/-!
# Monomials up to poles of bounded order

The expansions of the functions with poles at the marked points have finite codimension modulo
power series.  So have, among the tuples without poles at some of the points, those of the
functions without poles there which satisfy finitely many linear conditions: every monomial at
one of the other points is the tuple of such a function up to poles of bounded order.

## Main results

* `FarTopology.ConformalBlocks.exists_function_monomial`.
-/

open Set Filter CFT
open scoped Manifold

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A submodule is spanned by finitely many of its elements and the kernel in it of a map to a
space of finite dimension. -/
theorem exists_finset_le_inf_ker_sup_span {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] (Φ : Submodule K M) (f : M →ₗ[K] N) :
    ∃ s : Finset M, (s : Set M) ⊆ Φ ∧ Φ ≤ Φ ⊓ LinearMap.ker f ⊔ Submodule.span K s := by
  classical
  let g := f ∘ₗ Φ.subtype
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  have : Module.Finite K (Φ ⧸ LinearMap.ker g) := Module.Finite.equiv g.quotKerEquivRange.symm
  have : Module.Finite K Q :=
    Module.Finite.equiv (Submodule.quotientEquivOfIsCompl _ Q hQ)
  obtain ⟨t, ht⟩ := (Module.Finite.iff_fg.1 this).map Φ.subtype
  refine ⟨t, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 (ht ▸ Submodule.subset_span hx :
      x ∈ Submodule.map Φ.subtype Q)
    exact y.2
  · obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1
      (hQ.sup_eq_top ▸ Submodule.mem_top : (⟨x, hx⟩ : Φ) ∈ LinearMap.ker g ⊔ Q)
    exact Submodule.mem_sup.2 ⟨y, ⟨y.2, hy⟩, z, ht ▸ Submodule.mem_map_of_mem hz,
      congrArg Subtype.val hyz⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {κ : Type*} [Finite κ] [DecidableEq κ]

/-- **Finitely many orders remain**: if `W` holds the functions without poles at the points in `T`
which satisfy the finitely many conditions `L`, then every monomial at a point off `T` is, up to
poles of bounded order, the tuple of a member of `W`. -/
theorem exists_function_monomial (P : InsertionData X κ) (T : Set κ) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (L : markedFunctions P →ₗ[ℂ] V)
    {W : Submodule ℂ (markedFunctions P)}
    (hW : ∀ f : markedFunctions P, (∀ i ∈ T, ∀ j < 0, (expansionHom P f i).coeff j = 0) →
      L f = 0 → f ∈ W) :
    ∃ n₀ : ℤ, n₀ ≤ 0 ∧ ∀ i ∉ T, ∀ k : ℤ, ∃ f ∈ W, ∀ j, ∀ n < n₀,
      ((Pi.single i (HahnSeries.single k (1 : ℂ)) : κ → LaurentSeries ℂ) j -
        expansionHom P f j).coeff n = 0 := by
  classical
  let := Fintype.ofFinite κ
  let regular : Submodule ℂ (κ → LaurentSeries ℂ) :=
    { carrier := {c | ∀ i ∈ T, ∀ n < 0, (c i).coeff n = 0}
      zero_mem' := by simp
      add_mem' := fun hc hd i hi n hn => by simp [hc i hi n hn, hd i hi n hn]
      smul_mem' := fun a c hc i hi n hn => by simp [hc i hi n hn] }
  have := P.finite_quotient_expansions_sup_powerTuples
  obtain ⟨s₁, hs₁, hle₁⟩ := exists_finset_le_inf_ker_sup_span regular
    (P.expansions ⊔ InsertionData.powerTuples κ).mkQ
  obtain ⟨s₂, hs₂, hle₂⟩ := exists_finset_le_inf_ker_sup_span (regular.comap (expansionHom P)) L
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : (↥s₁ ⊕ ↥s₂) × κ =>
    -((p.1.elim (fun y : ↥s₁ => y.1) fun f : ↥s₂ => expansionHom P f.1) p.2).order
  refine ⟨min 0 (-B), min_le_left _ _, fun i hi k => ?_⟩
  set e : κ → LaurentSeries ℂ := Pi.single i (HahnSeries.single k (1 : ℂ))
  have he : e ∈ regular := fun j hj n _ => by
    simp [e, Pi.single_eq_of_ne (fun h : j = i => hi (h ▸ hj))]
  obtain ⟨d, ⟨hd, hdker⟩, y, hy, hey⟩ := Submodule.mem_sup.1 (hle₁ he)
  rw [SetLike.mem_coe, LinearMap.mem_ker, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hdker
  obtain ⟨d', hd', p, hp, hdp⟩ := Submodule.mem_sup.1 hdker
  obtain ⟨f, rfl⟩ := (mem_expansions_iff_expansionHom P).1 hd'
  have hf : f ∈ regular.comap (expansionHom P) := fun j hj n hn => by
    have := congrArg (fun c => (c j).coeff n) hdp
    simp only [Pi.add_apply, HahnSeries.coeff_add, hp j n hn, add_zero] at this
    exact this.trans (hd j hj n hn)
  obtain ⟨f₁, ⟨hf₁, hL⟩, f₂, hf₂, hff⟩ := Submodule.mem_sup.1 (hle₂ hf)
  refine ⟨f₁, hW f₁ hf₁ hL, fun j n hn => ?_⟩
  obtain ⟨hn0, hnB⟩ := lt_min_iff.1 hn
  let co : (κ → LaurentSeries ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun c => (c j).coeff n
      map_add' := fun c c' => by simp
      map_smul' := fun x c => by simp }
  have hyn : (y j).coeff n = 0 := (Submodule.span_le (p := LinearMap.ker co)).2 (fun z hz =>
    HahnSeries.coeff_eq_zero_of_lt_order (by
      have := hB (Sum.inl ⟨z, hz⟩, j)
      simp only [Sum.elim_inl] at this
      exact hnB.trans_le (neg_le.2 this))) hy
  have hfn : (expansionHom P f₂ j).coeff n = 0 :=
    (Submodule.span_le (p := LinearMap.ker (co ∘ₗ expansionHom P))).2 (fun z hz =>
      HahnSeries.coeff_eq_zero_of_lt_order (by
        have := hB (Sum.inr ⟨z, hz⟩, j)
        simp only [Sum.elim_inr] at this
        exact hnB.trans_le (neg_le.2 this))) hf₂
  rw [← hey, ← hdp, ← hff, map_add]
  simp [hyn, hfn, hp j n hn0]

end FarTopology.ConformalBlocks

end
