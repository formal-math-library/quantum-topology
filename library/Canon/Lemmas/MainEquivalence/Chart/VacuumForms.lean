import Canon.Lemmas.MainEquivalence.Chart.TwistedGrading

/-!
# Linear forms of one weight on the adjoint bundle

Let the multiplicative group act on a torsor on a curve and let `f` be a linear form on the vertical
derivations over the overlap that kills those which extend to a chart and those of weights other
than 2. We show when a linear form `l` for a twisted torsor is equal to `f`.

## Main results

* `SatakeTheory.CoarseFunctor.apply_eq_of_mem_raising`: on derivations of positive weight.
* `SatakeTheory.CoarseFunctor.apply_eq_of_commutator`: on all derivations, for the torsor itself.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : TwoChartCurve k} {T : TwoChartTorsor H C k}
  {e₀ : Module.End k T.P₀} {e₁ : Module.End k T.P₁} {e : Module.End k T.P}
  (he : IsFamilyGrading T e₀ e₁ e) {f l : Module.Dual k (Module.End k T.P)}
  (hf : extensions T.ι₀ ⊔ extensions T.ι₁ ≤ LinearMap.ker f)
  (hfe : ∀ m ≠ 2, weightDerivations T.P e m ≤ LinearMap.ker f)

include he hfe in
theorem apply_eq_zero_of_mem_raising {η : Module.End k T.P} (hη : η ∈ verticalDerivations T.P)
    (h : η ∈ e.raising 3) : f η = 0 := by
  have h₁ : ⨆ m : Set.Ici (3 : ℤ), weightDerivations T.P e m ≤ LinearMap.ker f :=
    iSup_le fun m ↦ hfe m (by have := Set.mem_Ici.1 m.2; omega)
  exact h₁ (he.isGrading.mem_iSup_weightDerivations hη h)

include he hf hfe in
/-- **Forms that agree on classes of positive weight**: let the torsor be twisted by an automorphism
`θ` that raises the weights and let `l` be a form for the twisted torsor. Let the `η i` span the
cohomology of weights other than zero, and let `κ i` be `η i` up to terms of higher weight. If `l`
has the value `f (η i)` at each `κ i` of positive weight, then `l` and `f` agree on all derivations
of positive weight. -/
theorem apply_eq_of_mem_raising {θ : AffineTorsor.Hom (AlgHom.id k (k ⊗[k] C.A)) T.P T.P}
    (hθ : θ.toAlgHom.toLinearMap - 1 ∈ e.raising 1)
    (hl : extensions (T.twist θ).ι₀ ⊔ extensions (T.twist θ).ι₁ ≤ LinearMap.ker l)
    {n : ℕ} {η κ : Fin n → Module.End k T.P}
    {w : Fin n → ℤ} (hη : ∀ i, η i ∈ weightDerivations T.P e (2 * w i))
    (hspan : ∀ m ≠ 0, weightDerivations T.P e m ≤
      extensions T.ι₀ ⊔ extensions T.ι₁ ⊔ Submodule.span k (Set.range η))
    (hκ : ∀ i, κ i ∈ verticalDerivations T.P) (hκη : ∀ i, κ i - η i ∈ e.raising (2 * w i + 1))
    (h : ∀ i, 0 < w i → l (κ i) = f (η i)) {v : Module.End k T.P}
    (hv : v ∈ verticalDerivations T.P) (hv₂ : v ∈ e.raising 2) : l v = f v := by
  obtain ⟨N, hN⟩ := he.isGrading.exists_eq_zero_of_mem_raising
  have hE : verticalDerivations T.P ≤ ⨆ μ : k, e.commutator.eigenspace μ :=
    he.isGrading.verticalDerivations_le.trans (iSup_le fun m ↦ le_iSup _ (m : k))
  have hs₀ (v) (hv : v ∈ extensions T.ι₀) : e.commutator v ∈ extensions T.ι₀ :=
    commutator_mem_extensions he.mem_extensions₀ hv
  have hs₁ (v) (hv : v ∈ extensions T.ι₁) : e.commutator v ∈ extensions T.ι₁ :=
    commutator_mem_extensions he.mem_extensions₁ hv
  have hle₀ : extensions T.ι₀ ≤ verticalDerivations T.P := fun _ h ↦ h.1
  have hle₁ : extensions T.ι₁ ≤ verticalDerivations T.P := fun _ h ↦ h.1
  have hs₂ : ∀ v ∈ Submodule.span k (Set.range η),
      e.commutator v ∈ Submodule.span k (Set.range η) := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      rw [Module.End.mem_eigenspace_iff.1 (mem_weightDerivations.1 (hη i)).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add v v' _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul c v _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  have hs₃ : ∀ v ∈ extensions T.ι₀ ⊔ extensions T.ι₁,
      e.commutator v ∈ extensions T.ι₀ ⊔ extensions T.ι₁ := fun v hv ↦ by
    obtain ⟨c₀, h₀, c₁, h₁, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (hs₀ _ h₀)) (Submodule.mem_sup_right (hs₁ _ h₁))
  have hle₂ : Submodule.span k (Set.range η) ≤ ⨆ μ : k, e.commutator.eigenspace μ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (mem_weightDerivations.1 (hη i)).2
  have key (n : ℕ) : ∀ m ≥ 2, N ≤ m + n → ∀ v ∈ verticalDerivations T.P, v ∈ e.raising m →
      l v = f v := by
    induction n with
    | zero =>
      intro m hm hn v hv h
      rw [hN v hv (Module.End.raising_anti (by simpa using hn) h), map_zero, map_zero]
    | succ n ih =>
      intro m hm hn v hv hvm
      replace ih := ih (m + 1) (by omega) (by push_cast at hn; omega)
      obtain ⟨v₀, hv₀, h₀⟩ := he.isGrading.exists_sub_mem_raising hv hvm
      rw [← sub_add_cancel v v₀, map_add, map_add, ih _ (sub_mem hv hv₀.1) h₀]
      congr 1
      clear! v
      obtain ⟨c, ⟨hcm, hc⟩, s, ⟨hsm, hs⟩, rfl⟩ := Submodule.mem_sup.1 <|
        Module.End.eigenspace_inf_sup_le (E := e.commutator) hs₃ hs₂
          ((sup_le hle₀ hle₁).trans hE) hle₂ (m : k)
          ⟨(mem_weightDerivations.1 hv₀).2, hspan m (by omega) hv₀⟩
      obtain ⟨c₀, ⟨-, hc₀⟩, c₁, ⟨hc₁m, hc₁⟩, rfl⟩ := Submodule.mem_sup.1 <|
        Module.End.eigenspace_inf_sup_le (E := e.commutator) hs₀ hs₁ (hle₀.trans hE)
          (hle₁.trans hE) (m : k) ⟨hcm, hc⟩
      -- the part that extends to the second chart, conjugated by `θ`
      have h₁ : l c₁ = 0 := by
        obtain ⟨y, hy, hyθ⟩ := exists_mem_extensions_comp θ hc₁
        obtain ⟨r, hr⟩ := Module.End.exists_mem_eigenspaceGE
          (he.isGrading.verticalDerivations_le hy.1)
        have h₂ := Module.End.sub_mem_raising le_rfl hθ hyθ
          (mem_raising_of_mem_weightDerivations (mem_weightDerivations.2 ⟨hc₁.1, hc₁m⟩))
          ⟨r, Module.End.mem_raising_of_mem_eigenspaceGE hr⟩
        have h₃ := ih _ (sub_mem hy.1 hc₁.1) h₂
        rwa [map_sub, show l y = 0 from hl (Submodule.mem_sup_right hy), zero_sub,
          apply_eq_zero_of_mem_raising he hfe (sub_mem hy.1 hc₁.1)
            (Module.End.raising_anti (by omega) h₂), neg_eq_zero] at h₃
      -- the part in the span of the `η i`
      have h₂ : l s = f s := by
        obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hs
        have h₃ : ∑ i with 2 * w i ≠ m, b i • η i = 0 := by
          refine Submodule.disjoint_def.1 (e.commutator.eigenspaces_iSupIndep (m : k)) _ ?_ ?_
          · rw [← Finset.sum_filter_add_sum_filter_not _ fun i ↦ 2 * w i = m] at hsm
            refine (Submodule.add_mem_iff_right _ (sum_mem fun i hi ↦ ?_)).1 hsm
            rw [← (Finset.mem_filter.1 hi).2]
            exact Submodule.smul_mem _ _ (mem_weightDerivations.1 (hη i)).2
          · refine sum_mem fun i hi ↦ Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _
              (Submodule.mem_iSup_of_mem ?_ (mem_weightDerivations.1 (hη i)).2))
            exact Int.cast_injective.ne (Finset.mem_filter.1 hi).2
        rw [← Finset.sum_filter_add_sum_filter_not _ fun i ↦ 2 * w i = m, h₃, add_zero, map_sum,
          map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi := (Finset.mem_filter.1 hi).2
        have h₄ := apply_eq_zero_of_mem_raising he hfe (sub_mem (hκ i) (hη i).1)
          (Module.End.raising_anti (by omega) (hκη i))
        have h₅ := ih _ (sub_mem (hκ i) (hη i).1) (hi ▸ hκη i)
        rw [h₄, map_sub, sub_eq_zero, h i (by omega)] at h₅
        rw [map_smul, map_smul, h₅]
      have h₀ : l c₀ = 0 := hl (Submodule.mem_sup_left hc₀)
      have h₃ : f (c₀ + c₁) = 0 := hf hc
      rw [map_add, map_add, map_add, h₀, h₁, h₂, h₃, add_zero]
  exact key (N - 2).toNat 2 le_rfl (by have := Int.self_le_toNat (N - 2); omega) v hv hv₂

include he hfe in
/-- **Forms of weight 2 for a second action**: let `l` agree with `f` on derivations of positive
weight, and let it have weight 2 for a vertical derivation `x` that extends to both charts and is
that of the action up to terms of positive weight. If `l` vanishes on some `κ j` of different
weights and each infinitesimal automorphism `h` of positive weight is zero if `f` vanishes on the
commutators of `h` with the `κ j`, then `l` is equal to `f`. -/
theorem apply_eq_of_commutator {x : Module.End k T.P} (hx₀ : x ∈ extensions T.ι₀)
    (hx₁ : x ∈ extensions T.ι₁) (hxe : x - e ∈ e.raising 1)
    (hxl : ∀ v ∈ verticalDerivations T.P, l (x.commutator v) = 2 * l v)
    (hl : ∀ v ∈ verticalDerivations T.P, v ∈ e.raising 2 → l v = f v) {J : Type*}
    {κ : J → Module.End k T.P} (hκ : ∀ j, ∃ m, κ j ∈ weightDerivations T.P e m)
    (hκl : ∀ j, l (κ j) = 0)
    (hJ : ∀ s ≥ 1, ∀ h ∈ weightDerivations T.P e s, h ∈ extensions T.ι₀ → h ∈ extensions T.ι₁ →
      (∀ j, f (h.commutator (κ j)) = 0) → h = 0) {v : Module.End k T.P}
    (hv : v ∈ verticalDerivations T.P) : l v = f v := by
  obtain ⟨N, hN⟩ := he.isGrading.exists_eq_zero_of_mem_raising
  have hxe₀ := sub_mem hx₀ he.mem_extensions₀
  have hxe₁ := sub_mem hx₁ he.mem_extensions₁
  have hu : x - e = 0 := by
    refine hN _ hxe₀.1 ?_
    have key (n : ℕ) : x - e ∈ e.raising (n + 1) := by
      induction n with
      | zero => simpa using hxe
      | succ n ih =>
        obtain ⟨h, hh, hh'⟩ := he.isGrading.exists_sub_mem_raising hxe₀.1 ih
        suffices h = 0 by
          rw [this, sub_zero] at hh'
          exact_mod_cast hh'
        have hy := sub_mem hxe₀.1 hh.1
        have hy' := Module.End.mem_eigenspaceGE_of_mem_raising he.isGrading.iSup_eigenspace
          (he.isGrading.verticalDerivations_le hy) hh'
        have hm {W : Submodule k (Module.End k T.P)} (hW : ∀ v ∈ W, e.commutator v ∈ W)
            (h₁ : x - e ∈ W) : h ∈ W :=
          Module.End.mem_of_add_mem hW (mem_weightDerivations.1 hh).2 hy' (by simpa using h₁)
        refine hJ _ (by omega) h hh
          (hm (fun _ ↦ commutator_mem_extensions he.mem_extensions₀) hxe₀)
          (hm (fun _ ↦ commutator_mem_extensions he.mem_extensions₁) hxe₁) fun j ↦ ?_
        obtain ⟨m, hm⟩ := hκ j
        have h₁ := commutator_mem_weightDerivations hh hm
        obtain h₂ | h₂ := ne_or_eq (n + 1 + m : ℤ) 2
        · exact hfe _ h₂ h₁
        have h₃ := hxl _ hm.1
        have h₄ : x.commutator (κ j) = e.commutator (κ j) + h.commutator (κ j) +
            (x - e - h).commutator (κ j) := by
          show x * _ - _ * x = e * _ - _ * e + (h * _ - _ * h) + ((x - e - h) * _ - _ * (x - e - h))
          simp only [sub_mul, mul_sub]
          abel
        have h₅ := commutator_mem_verticalDerivations hy hm.1
        have h₆ : (x - e - h).commutator (κ j) ∈ e.raising 3 := by
          have h₇ := mem_raising_of_mem_weightDerivations hm
          exact sub_mem (Module.End.raising_anti (by omega) (Module.End.mul_mem_raising hh' h₇))
            (Module.End.raising_anti (by omega) (Module.End.mul_mem_raising h₇ hh'))
        rw [h₄, map_add, map_add, Module.End.mem_eigenspace_iff.1 (mem_weightDerivations.1 hm).2,
          map_smul, hκl, smul_zero, mul_zero, zero_add,
          hl _ h₅ (Module.End.raising_anti (by omega) h₆),
          apply_eq_zero_of_mem_raising he hfe h₅ h₆, add_zero,
          hl _ h₁.1 (Module.End.raising_anti h₂.ge (mem_raising_of_mem_weightDerivations h₁))] at h₃
        exact h₃
    exact Module.End.raising_anti (by have := Int.self_le_toNat N; omega) (key N.toNat)
  obtain rfl := sub_eq_zero.1 hu
  rw [← he.isGrading.iSup_weightDerivations] at hv
  induction hv using Submodule.iSup_induction' with
  | mem m v hv =>
    obtain rfl | hm := eq_or_ne m 2
    · exact hl v hv.1 (mem_raising_of_mem_weightDerivations hv)
    · have h := hxl v hv.1
      rw [Module.End.mem_eigenspace_iff.1 (mem_weightDerivations.1 hv).2, map_smul, smul_eq_mul,
        mul_eq_mul_right_iff] at h
      exact (h.resolve_left fun h ↦ hm (by exact_mod_cast h)).trans (hfe m hm hv).symm
  | zero => simp
  | add v v' _ _ h h' => rw [map_add, map_add, h, h']

end SatakeTheory.CoarseFunctor
