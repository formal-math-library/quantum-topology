import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Homogeneous bases adapted to linear forms

Let linear forms on a vector space vanish on all but one of given parts `E m`, for integers `m`, and
let them be linearly independent on the sum of these. Modulo a subspace on which they vanish and in
which this sum has finite dimension, the parts other than `E 0` have a homogeneous basis that
contains vectors dual to the linear forms, and given independent vectors from other parts.

## Main results

* `Submodule.exists_adapted_basis`
-/

open Module

/-- Given members of a finite type come first in a suitable numbering. -/
theorem Finite.exists_equiv_fin_add {α : Type*} [Finite α] {m : ℕ} (f : Fin m ↪ α) :
    ∃ (n : ℕ) (e : α ≃ Fin (m + n)), ∀ i, e (f i) = i.castAdd n := by
  classical
  let g : ↥(Set.range f)ᶜ ≃ Fin _ := Finite.equivFin _
  refine ⟨_, (Equiv.Set.sumCompl (Set.range f)).symm.trans
    (((Equiv.ofInjective f f.injective).symm.sumCongr g).trans finSumFinEquiv), fun i ↦ ?_⟩
  show finSumFinEquiv (Sum.map _ g ((Equiv.Set.sumCompl (Set.range f)).symm (f i))) = _
  rw [Equiv.Set.sumCompl_symm_apply_of_mem (Set.mem_range_self i), Sum.map_inl,
    Equiv.ofInjective_symm_apply]
  rfl

namespace Submodule

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Linearly independent forms have dual vectors. -/
theorem exists_dual_vectors {ι : Type*} [Finite ι] [DecidableEq ι] {s : ι → Dual k V}
    (hs : LinearIndependent k s) : ∃ v : ι → V, ∀ i j, s i (v j) = if i = j then 1 else 0 := by
  have h : LinearMap.range (LinearMap.pi s) = ⊤ := by
    have h₁ := span_flip_eq_top_iff_linearIndependent (f := fun i v ↦ s i v).2
      (hs.map' (LinearMap.ltoFun k V k k) (LinearMap.ker_eq_bot.2 DFunLike.coe_injective))
    rw [eq_top_iff, ← h₁, span_le]
    rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  choose v hv using fun j : ι ↦ LinearMap.range_eq_top.1 h (Pi.single j 1)
  exact ⟨v, fun i j ↦ (congrFun (hv j) i).trans (Pi.single_apply _ _ _)⟩

/-- Linearly independent forms on a subspace that vanish on a subspace modulo which it is
finite-dimensional are finite in number. -/
theorem finite_of_linearIndependent_domRestrict {W B : Submodule k V} (hW : (W.map B.mkQ).FG)
    {ι : Type*} {s : ι → Dual k V} (hs : LinearIndependent k fun i ↦ (s i).domRestrict W)
    (hB : ∀ i, B ≤ LinearMap.ker (s i)) : Finite ι := by
  have := Module.Finite.iff_fg.2 hW
  let g : W →ₗ[k] W.map B.mkQ := B.mkQ.restrict fun x hx ↦ mem_map_of_mem hx
  exact (LinearIndependent.of_comp (v := fun i ↦ (B.liftQ (s i) (hB i)).domRestrict (W.map B.mkQ))
    g.dualMap hs).finite

/-- If a family is independent modulo a subspace, then no member of it is a combination of others. -/
theorem notMem_sup_span {B : Submodule k V} {ι κ : Type*} {η : ι → V}
    (hη : LinearIndependent k fun l ↦ B.mkQ (η l)) {τ : κ → ι} {θ : κ → V} (hτ : ∀ i, η (τ i) = θ i)
    {l : ι} (hl : ∀ i, τ i ≠ l) : η l ∉ B ⊔ span k (Set.range θ) := fun h ↦ by
  refine hη.notMem_span_image (s := Set.range τ) (fun ⟨i, hi⟩ ↦ hl i hi) ?_
  have h₂ := mem_map_of_mem (f := B.mkQ) h
  rw [map_sup, mkQ_map_self, bot_sup_eq, map_span] at h₂
  refine span_mono ?_ h₂
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨τ i, ⟨i, rfl⟩, congrArg _ (hτ i)⟩

/-- **Homogeneous bases adapted to linear forms.** -/
theorem exists_adapted_basis {E : ℤ → Submodule k V} {B : Submodule k V}
    (hE : ((⨆ m, E m).map B.mkQ).FG) {ι : Type*} {s : ι → Dual k V}
    (hs : LinearIndependent k fun i ↦ (s i).domRestrict (⨆ m, E m))
    (hB : ∀ i, B ≤ LinearMap.ker (s i)) {a : ι → ℤ}
    (ha : ∀ i, ∀ m ≠ a i, E m ≤ LinearMap.ker (s i)) {r : ℕ} {θ : Fin r → V} {c : Fin r → ℤ}
    (hθ : ∀ i, θ i ∈ E (c i)) (hc : ∀ i, c i ≠ 0) (hca : ∀ i j, c i ≠ a j)
    (hθB : LinearIndependent k fun i ↦ B.mkQ (θ i)) :
    ∃ (n : ℕ) (η : Fin (r + n) → V) (w : Fin (r + n) → ℤ) (σ : {i // a i ≠ 0} ↪ Fin (r + n)),
      (∀ l, w l ≠ 0) ∧ (∀ l, η l ∈ E (w l)) ∧ (∀ i, w (σ i) = a i) ∧
        (∀ m ≠ 0, E m ≤ B ⊔ span k (Set.range η)) ∧ LinearIndependent k (fun l ↦ B.mkQ (η l)) ∧
          (∀ i, s i.1 (η (σ i)) = 1) ∧
            (∀ i l, (∀ h : a i ≠ 0, σ ⟨i, h⟩ ≠ l) → s i (η l) = 0) ∧
              ∀ i, η (i.castAdd n) = θ i ∧ w (i.castAdd n) = c i := by
  classical
  have := finite_of_linearIndependent_domRestrict hE hs hB
  -- homogeneous vectors dual to the forms
  obtain ⟨v, hv, hsv⟩ : ∃ v : ι → V, (∀ j, v j ∈ E (a j)) ∧
      ∀ i j, s i (v j) = if i = j then 1 else 0 := by
    obtain ⟨v, hv⟩ := exists_dual_vectors hs
    choose x hx y hy hxy using fun j ↦ mem_sup.1
      (show (v j : V) ∈ E (a j) ⊔ ⨆ (m) (_ : m ≠ a j), E m from
        iSup_split_single E (a j) ▸ (v j).2)
    refine ⟨x, hx, fun i j ↦ ?_⟩
    by_cases h : a j = a i
    · have h₁ : s i (y j) = 0 := (iSup₂_le fun m hm ↦ ha i m (h ▸ hm)) (hy j)
      rw [← hv, LinearMap.domRestrict_apply, ← hxy, map_add, h₁, add_zero]
    · rw [if_neg fun h' ↦ h (by rw [h'])]
      exact ha i _ h (hx j)
  -- homogeneous vectors on which the forms vanish
  let S : Set V := {x | (∀ i, s i x = 0) ∧ ∃ m ≠ 0, x ∈ E m}
  have hθS (i : Fin r) : θ i ∈ S := ⟨fun j ↦ ha j _ (hca i j) (hθ i), c i, hc i, hθ i⟩
  obtain ⟨b, hbS, hθb, hb', hbi⟩ := exists_linearIndepOn_id_extension hθB.linearIndepOn_id
    (Set.range_subset_iff.2 fun i ↦ Set.mem_image_of_mem B.mkQ (hθS i))
  have hb : span k b = span k (B.mkQ '' S) := (span_eq_of_le _ hb' (span_mono hbS)).symm
  have : Finite b := by
    have := Module.Finite.iff_fg.2 hE
    let f (x : b) : (⨆ m, E m).map B.mkQ := ⟨x, by
      obtain ⟨y, ⟨-, m, -, hy⟩, h⟩ := hbS x.2
      exact ⟨y, mem_iSup_of_mem m hy, h⟩⟩
    exact (LinearIndependent.of_comp (v := f) ((⨆ m, E m).map B.mkQ).subtype hbi).finite
  have hg (x : b) : ∃ (y : V) (m : ℤ), B.mkQ y = x ∧ (∀ i, s i y = 0) ∧ m ≠ 0 ∧ y ∈ E m ∧
      ∀ i, B.mkQ (θ i) = x → y = θ i ∧ m = c i := by
    by_cases h : ∃ i, B.mkQ (θ i) = x
    · obtain ⟨i, hi⟩ := h
      exact ⟨θ i, c i, hi, (hθS i).1, hc i, hθ i, fun j hj ↦ by
        rw [hθB.injective (hi.trans hj.symm)]
        exact ⟨rfl, rfl⟩⟩
    · obtain ⟨y, ⟨hy, m, hm, hym⟩, h'⟩ := hbS x.2
      exact ⟨y, m, h', hy, hm, hym, fun i hi ↦ absurd ⟨i, hi⟩ h⟩
  choose g m hg hgs hm hgm hgθ using hg
  let J := {i // a i ≠ 0}
  obtain ⟨n, e, he⟩ := Finite.exists_equiv_fin_add (α := J ⊕ b)
    ⟨fun i ↦ .inr ⟨B.mkQ (θ i), hθb ⟨i, rfl⟩⟩, fun i j h ↦ hθB.injective (by simpa using h)⟩
  let η' : J ⊕ b → V := Sum.elim (fun j ↦ v j) g
  let w' : J ⊕ b → ℤ := Sum.elim (fun j ↦ a j) m
  refine ⟨n, η' ∘ e.symm, w' ∘ e.symm, ⟨fun j ↦ e (.inl j), fun j j' h ↦ by simpa using h⟩,
    fun l ↦ ?_, fun l ↦ ?_, fun i ↦ ?_, fun n hn x hx ↦ ?_, ?_, fun i ↦ ?_, fun i l h ↦ ?_,
    fun i ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective l
    rw [Function.comp_apply, e.symm_apply_apply]
    exact x.rec (fun j ↦ j.2) fun x ↦ hm x
  · obtain ⟨x, rfl⟩ := e.surjective l
    rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
    exact x.rec (fun j ↦ hv j) fun x ↦ hgm x
  · show w' (e.symm (e (.inl i))) = _
    rw [e.symm_apply_apply]
    rfl
  · have hη (y : J ⊕ b) : η' y ∈ span k (Set.range (η' ∘ e.symm)) :=
      subset_span ⟨e y, by simp⟩
    have := Fintype.ofFinite ι
    have h₁ (i : ι) (h : n ≠ a i) : s i x = 0 := ha i n h hx
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ span k (Set.range g), B.mkQ y = B.mkQ (x - ∑ i, s i x • v i) := by
      rw [← mem_map, map_span, ← Set.range_comp, show B.mkQ ∘ g = Subtype.val from funext hg,
        Subtype.range_coe, hb]
      refine subset_span ⟨_, ⟨fun i ↦ ?_, n, hn, ?_⟩, rfl⟩
      · simp [map_sum, hsv]
      · refine sub_mem hx (sum_mem fun i _ ↦ ?_)
        by_cases h : n = a i
        · exact smul_mem _ _ (h ▸ hv i)
        · rw [h₁ i h, zero_smul]
          exact zero_mem _
    rw [← sub_eq_zero, ← map_sub, mkQ_apply, Quotient.mk_eq_zero] at hxy
    rw [← neg_mem_iff, neg_sub] at hxy
    have h₂ : x = (x - ∑ i, s i x • v i - y) + (y + ∑ i, s i x • v i) := by abel
    rw [h₂]
    refine add_mem (mem_sup_left hxy) (mem_sup_right (add_mem ?_ (sum_mem fun i _ ↦ ?_)))
    · refine span_le.2 ?_ hy
      rintro _ ⟨z, rfl⟩
      exact hη (.inr z)
    · by_cases h : n = a i
      · exact smul_mem _ _ (hη (.inl ⟨i, h ▸ hn⟩))
      · rw [h₁ i h, zero_smul]
        exact zero_mem _
  · have := Fintype.ofFinite J
    have := Fintype.ofFinite b
    refine (linearIndependent_equiv e.symm (f := B.mkQ ∘ η')).2
      (Fintype.linearIndependent_iff.2 fun c hc ↦ ?_)
    rw [Fintype.sum_sum_type] at hc
    have h₁ (i : J) : c (.inl i) = 0 := by
      have hl (x : V) : B.liftQ (s i) (hB i) (B.mkQ x) = s i x := rfl
      have := congrArg (B.liftQ (s i) (hB i)) hc
      simp only [map_add, map_sum, map_smul, Function.comp_apply, hl, η', Sum.elim_inl,
        Sum.elim_inr, hsv, hgs, smul_zero, Finset.sum_const_zero, add_zero, map_zero] at this
      rw [Finset.sum_eq_single i (fun j _ h ↦ by rw [if_neg fun h' ↦ h (Subtype.ext h'.symm),
        smul_zero]) (by simp)] at this
      simpa using this
    have h₂ : ∑ x : b, c (.inr x) • (x : V ⧸ B) = 0 := by
      simpa [h₁, η', ← mkQ_apply, hg] using hc
    exact fun x ↦ x.rec h₁ (Fintype.linearIndependent_iff.1 hbi _ h₂)
  · show s i.1 (η' (e.symm (e (.inl i)))) = _
    rw [e.symm_apply_apply]
    exact (hsv i i).trans (if_pos rfl)
  · obtain ⟨x, rfl⟩ := e.surjective l
    rw [Function.comp_apply, e.symm_apply_apply]
    rcases x with j | x
    · refine (hsv i j).trans (if_neg ?_)
      rintro rfl
      exact h j.2 rfl
    · exact hgs x i
  · rw [Function.comp_apply, Function.comp_apply, ← he, e.symm_apply_apply]
    exact hgθ _ i rfl

end Submodule
