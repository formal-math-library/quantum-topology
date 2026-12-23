import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Sector

/-!
# The projection on a sector

When the summands make up `Z`, an explicit sum of products of projections on summands and on
weights of the first factors is an idempotent whose range is the sector.

## Main definitions

* `Canon.WeightRepresentation.Summands.sectorProjection`

## Main results

* `Canon.WeightRepresentation.Summands.range_sectorProjection`
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

variable {Z : WeightRepresentation D.weightLattice q}

namespace Summands

variable {R : Type} (S : Summands Z R) (tok : I → R)

/-- Summands everywhere, and the weights of the first factors up to each token. -/
def sectorSlots (η : List I) {m : ℕ} (r : Fin m → R) (μ : I → ℤ) :
    List (R × Option (I → ℤ)) :=
  cumulate ((η.map fun i => S.wt (tok i)).sum + μ) (η.map fun i => (tok i, S.wt (tok i))) ++
    ((List.ofFn r).map (fun s => (s, none)) ++
      cumulate 0 (η.map fun i => (tok i, S.wt (tok i))))

open Classical in
/-- The projection on the sector. -/
def sectorProjection [Fintype R] (n : ℕ) (η : List I) (V : Set R) {m : ℕ} (col : Fin m → I → ℤ)
    (μ : I → ℤ) : Module.End k (Z.tensorPower n).space :=
  prefixProj Z (η.length + m) ((η.map fun i => S.wt (tok i)).sum + μ) n *
    ∑ r ∈ Finset.univ.filter (fun r : Fin m → R =>
      (∀ j, r j ∈ V) ∧ ((List.ofFn r).map S.wt).Perm (List.ofFn col)),
      S.slotProjection n (S.sectorSlots tok η r μ)

/-- When the summands make up `Z`, products of weight vectors of the summands span its powers. -/
theorem powerVec_span_eq_top [Fintype R]
    (hsum : ∀ z, ∑ r, (S.incl r).toLinearMap ((S.proj r).toLinearMap z) = z) : ∀ n,
    Submodule.span k {x | ∃ (xs : List Z.space) (σ : List (R × (I → ℤ))), xs.length = n ∧
      List.Forall₂ S.Fits xs σ ∧ x = powerVec Z n xs} = (⊤ : Submodule k (Z.tensorPower n).space)
  | 0 => eq_top_iff.2 fun x _ => by
    have : x = (show k from x) • powerVec Z 0 [] := (mul_one (show k from x)).symm
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], [], rfl, List.Forall₂.nil, rfl⟩)
  | n + 1 => eq_top_iff.2 fun x hx => by
    clear hx
    classical
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | tmul p z =>
      have hp : p ∈ (⊤ : Submodule k (Z.tensorPower n).space) := trivial
      rw [← powerVec_span_eq_top hsum n] at hp
      induction hp using Submodule.span_induction with
      | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
      | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact add_mem ha hb
      | smul t a _ ha =>
        rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ t ha
      | mem p hp =>
        obtain ⟨xs, σ, hlen, hfit, rfl⟩ := hp
        rw [← hsum z, TensorProduct.tmul_sum]
        refine sum_mem fun r _ => ?_
        obtain ⟨T, hT⟩ := (S.rep r).exists_weights
        have := LinearMap.congr_fun ((S.rep r).sum_weightProj hT) ((S.proj r).toLinearMap z)
        rw [Module.End.one_apply] at this
        rw [← this, LinearMap.sum_apply, map_sum, TensorProduct.tmul_sum]
        exact sum_mem fun ρ _ => Submodule.subset_span ⟨_, (r, ρ) :: σ, by simp [hlen],
          List.Forall₂.cons (S.fits_incl ((S.rep r).weightProj_mem ρ _)) hfit, rfl⟩

variable {c : Z.tensor Z ⟶ Z.tensor Z}
  {J : ∀ m, Module.End k ((Z.tensorPower m).space ⊗[k] Z.space)} {n : ℕ} [Fintype R]
  {η : List I} {V : Set R} {m : ℕ} {col : Fin m → I → ℤ} {μ : I → ℤ}
  (hn : n = η.length + (m + η.length))

include hn

variable (hD : D.IsFiniteType)
  (horth : ∀ r s, r ≠ s → ∀ x, (S.proj r).toLinearMap ((S.incl s).toLinearMap x) = 0)

include horth

open Classical in
/-- The projection on the sector, on a product of weight vectors of the summands. -/
theorem sectorProjection_powerVec {xs : List Z.space} {σ : List (R × (I → ℤ))}
    (hlen : xs.length = n) (hfit : List.Forall₂ S.Fits xs σ) :
    S.sectorProjection tok n η V col μ (powerVec Z n xs) =
      if ∃ (r : Fin m → R) (ν : Fin m → I → ℤ), (∀ j, r j ∈ V) ∧
          ((List.ofFn r).map S.wt).Perm (List.ofFn col) ∧ ∑ j, ν j = μ ∧ σ = S.slots tok η r ν
      then powerVec Z n xs else 0 := by
  have hlσ : σ.length = n := hfit.length_eq.symm.trans hlen
  obtain ⟨σa, σr, hσ, hla⟩ : ∃ σa σr, σ = σa ++ σr ∧ σa.length = η.length :=
    ⟨σ.take η.length, σ.drop η.length, (List.take_append_drop ..).symm, by simp; omega⟩
  obtain ⟨σm, σb, hσr, hlm⟩ : ∃ σm σb, σr = σm ++ σb ∧ σm.length = m :=
    ⟨σr.take m, σr.drop m, (List.take_append_drop ..).symm, by
      have := congrArg List.length hσ; simp at this ⊢; omega⟩
  subst hσr hσ
  have hlb : σb.length = η.length := by simp at hlσ; omega
  have hA : List.Forall₂ S.Fits (xs.drop η.length) (σm ++ σb) := by
    have := List.forall₂_drop η.length hfit
    rwa [List.drop_left' hla] at this
  set A := xs.drop η.length
  have hAl : A.length = η.length + m := by simp [A]; omega
  have key : ∀ r : Fin m → R, Matches 0 (S.sectorSlots tok η r μ) (σa ++ (σm ++ σb)) ↔
      Matches (((σm ++ σb).map Prod.snd).sum)
        (cumulate ((η.map fun i => S.wt (tok i)).sum + μ) (η.map fun i => (tok i,
        S.wt (tok i)))) σa ∧
      σm.map Prod.fst = List.ofFn r ∧ σb = η.map fun i => (tok i, S.wt (tok i)) := fun r => by
    rw [sectorSlots, matches_append_iff 0 (by simp [length_cumulate, hla]),
      matches_append_iff 0 (by simp [hlm]), zero_add, matches_none_iff, matches_cumulate_iff]
  have hpre : ∀ x, x = powerVec Z n xs ∨ x = 0 →
      prefixProj Z (η.length + m) ((η.map fun i => S.wt (tok i)).sum + μ) n x =
        if ((σm ++ σb).map Prod.snd).sum = (η.map fun i => S.wt (tok i)).sum + μ then x else 0 := by
    rintro x (rfl | rfl)
    · have := S.prefixProj_powerVec_append hA ((η.map fun i => S.wt (tok i)).sum + μ)
        (xs.take η.length) (n := n) (by simp [A]; omega)
      rw [List.take_append_drop, hAl] at this
      exact this
    · simp
  have hslot : ∀ r : Fin m → R,
      S.slotProjection n (S.sectorSlots tok η r μ) (powerVec Z n xs) =
        if Matches 0 (S.sectorSlots tok η r μ) (σa ++ (σm ++ σb)) then powerVec Z n xs else 0 :=
    fun r => by
      simpa using S.slotProjection_powerVec horth (B := []) (n := n)
        (σ := S.sectorSlots tok η r μ)
        (by simpa using hlen.symm) (by simp [sectorSlots, length_cumulate]; omega) hfit
  rw [sectorProjection, Module.End.mul_apply, LinearMap.sum_apply,
    Finset.sum_congr rfl fun r _ => hslot r]
  by_cases hP : ∃ (r : Fin m → R) (ν : Fin m → I → ℤ), (∀ j, r j ∈ V) ∧
      ((List.ofFn r).map S.wt).Perm (List.ofFn col) ∧ ∑ j, ν j = μ ∧
        σa ++ (σm ++ σb) = S.slots tok η r ν
  · obtain ⟨r, ν, hV, hperm, hν, e⟩ := hP
    rw [if_pos ⟨r, ν, hV, hperm, hν, e⟩]
    obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp [hla])
    obtain ⟨e₃, e₄⟩ := List.append_inj e₂ (by simp [hlm])
    have hs : ((σm ++ σb).map Prod.snd).sum = (η.map fun i => S.wt (tok i)).sum + μ := by
      rw [e₃, e₄, List.map_append, List.sum_append, List.map_ofFn, List.map_map]
      simp [Function.comp_def, List.sum_ofFn, hν, add_comm]
    rw [Finset.sum_eq_single r, if_pos ((key r).2 ⟨?_, ?_, e₄⟩), hpre _ (Or.inl rfl), if_pos hs]
    · rw [hs, matches_cumulate_iff]; exact e₁
    · rw [e₃, List.map_ofFn]; rfl
    · intro r' _ hne
      rw [if_neg]
      intro h'
      have := ((key r').1 h').2.1
      rw [e₃, List.map_ofFn] at this
      exact hne (List.ofFn_inj.1 this).symm
    · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hV, hperm⟩) h
  · rw [if_neg hP]
    by_cases hex : ∃ r : Fin m → R, ((∀ j, r j ∈ V) ∧ ((List.ofFn r).map S.wt).Perm
      (List.ofFn col)) ∧
        Matches 0 (S.sectorSlots tok η r μ) (σa ++ (σm ++ σb))
    swap
    · push Not at hex
      rw [Finset.sum_eq_zero fun r hr => if_neg (hex r (by simpa using hr)), map_zero]
    obtain ⟨r, hr, hM⟩ := hex
    rw [Finset.sum_eq_single r, if_pos hM, hpre _ (Or.inl rfl), if_neg]
    · intro hs
      obtain ⟨h₁, h₂, h₃⟩ := (key r).1 hM
      rw [hs, matches_cumulate_iff] at h₁
      refine hP ⟨r, fun j => (σm[(j : ℕ)]'(by omega)).2, hr.1, hr.2, ?_, ?_⟩
      · have e : σm.map Prod.snd = List.ofFn fun j : Fin m => (σm[(j : ℕ)]'(by omega)).2 :=
          List.ext_getElem (by simpa using hlm) fun j _ _ => by simp
        rw [List.map_append, List.sum_append, h₃, List.map_map, e, List.sum_ofFn, add_comm] at hs
        exact add_left_cancel hs
      · subst h₁ h₃
        rw [slots]
        congr 2
        refine List.ext_getElem (by simpa using hlm) fun j hj _ => ?_
        have := congrArg (fun l : List R => l[j]?) h₂
        simp [List.getElem?_eq_getElem hj, show j < m by omega] at this ⊢
        exact Prod.ext this rfl
    · intro r' _ hne
      rw [if_neg]
      exact fun h' => hne (List.ofFn_inj.1 (((key r').1 h').2.1.symm.trans ((key r).1 hM).2.1))
    · exact fun h => absurd (by simpa using hr) h

include hD

variable (hsum : ∀ z, ∑ r, (S.incl r).toLinearMap ((S.proj r).toLinearMap z) = z)

omit hD in
/-- The projection on the sector fixes it. -/
theorem sectorProjection_apply_of_mem {x : (Z.tensorPower n).space}
    (hx : x ∈ S.sector tok n η V col μ) : S.sectorProjection tok n η V col μ x = x := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, ν, u, hV, hperm, hν, rfl⟩ := hx
    rw [S.sectorProjection_powerVec tok hn horth (by simp [between]; omega)
      (S.forall₂_between tok η r ν u), if_pos ⟨r, ν, hV, hperm, hν, rfl⟩]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul t a _ ha => rw [map_smul, ha]

include hsum

/-- The range of the projection on the sector is the sector. -/
theorem range_sectorProjection :
    LinearMap.range (S.sectorProjection tok n η V col μ) = S.sector tok n η V col μ := by
  classical
  refine le_antisymm ?_ fun x hx => ⟨x, S.sectorProjection_apply_of_mem tok hn horth hx⟩
  rw [LinearMap.range_eq_map, ← S.powerVec_span_eq_top hsum n, Submodule.map_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨xs, σ, hlen, hfit, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, S.sectorProjection_powerVec tok hn horth hlen hfit]
  split_ifs with hP
  swap
  · exact zero_mem _
  obtain ⟨r, ν, hV, hperm, hν, rfl⟩ := hP
  let G : Z.space × (R × (I → ℤ)) → Set Z.space := fun p =>
    if p.2.2 = S.wt p.2.1 then {S.topVec p.2.1} else {p.1}
  have hmem : ∀ p : Z.space × (R × (I → ℤ)), S.Fits p.1 p.2 → p.1 ∈ Submodule.span k (G p) := by
    rintro ⟨x, r, ρ⟩ hp
    change S.Fits x (r, ρ) at hp
    change x ∈ Submodule.span k (G (x, r, ρ))
    obtain ⟨u, hu, rfl⟩ := hp
    by_cases e : ρ = S.wt r
    · subst e
      simp only [G, if_pos]
      rw [(S.isHighest r).eq_smul_top hD hu, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · simp only [G, if_neg e]
      exact Submodule.mem_span_singleton_self _
  have hl := hfit.length_eq
  let x' : Z.space × (R × (I → ℤ)) → Z.space := fun p => if S.Fits p.1 p.2 then p.1 else 0
  have hx' : (xs.zip (S.slots tok η r ν)).map x' = xs := by
    refine List.ext_getElem (by simp [hl]) fun j h₁ h₂ => ?_
    have := (List.forall₂_iff_get.1 hfit).2 j h₂ (by omega)
    simp only [List.get_eq_getElem] at this
    simp [x', this]
  have main := powerVec_mem_of_span (K := S.sector tok n η V col μ) (n := n) G
    (xs.zip (S.slots tok η r ν)) x' [] [] (by simp [hl] at hlen ⊢; omega) (fun p => by
      simp only [x']
      split_ifs with hp
      · exact hmem p hp
      · exact zero_mem _) fun g hg => ?_
  · rw [List.nil_append, List.append_nil, hx'] at main
    exact main
  rw [List.nil_append, List.append_nil]
  obtain ⟨hgl, hg⟩ := List.forall₂_iff_get.1 hg
  have hgn : g.length = n := by rw [hgl]; simp [hl] at hlen ⊢; omega
  have hgfit : ∀ j (h : j < n),
      S.Fits g[j] ((S.slots tok η r ν)[j]'(by omega)) ∧
        (((S.slots tok η r ν)[j]'(by omega)).2 = S.wt ((S.slots tok η r ν)[j]'(by omega)).1 →
          g[j] = S.topVec ((S.slots tok η r ν)[j]'(by omega)).1) := fun j h => by
    have h₀ := hg j (by omega) (by simp; omega)
    simp only [List.get_eq_getElem, List.getElem_zip, G] at h₀
    have hfj := (List.forall₂_iff_get.1 hfit).2 j (by omega) (by omega)
    simp only [List.get_eq_getElem] at hfj
    split_ifs at h₀ with e
    · rw [Set.mem_singleton_iff] at h₀
      refine ⟨?_, fun _ => h₀⟩
      rw [h₀, show (S.slots tok η r ν)[j] = (((S.slots tok η r ν)[j]).1,
        S.wt ((S.slots tok η r ν)[j]).1) from Prod.ext rfl e]
      exact S.fits_incl (S.isHighest _).mem
    · rw [Set.mem_singleton_iff] at h₀
      exact ⟨h₀ ▸ hfj, fun e' => absurd e' e⟩
  have hu : ∀ j : Fin m, ∃ u : (S.rep (r j)).weightSpace (ν j),
      (S.incl (r j)).toLinearMap u = g[η.length + j]'(by omega) := fun j => by
    have hs : (S.slots tok η r ν)[η.length + j]'(by omega) = (r j, ν j) := by
      simp [slots, List.getElem_append_right, List.getElem_append_left]
    have hfit' := (hgfit (η.length + j) (by omega)).1
    rw [hs] at hfit'
    obtain ⟨u, hu, e⟩ := hfit'
    exact ⟨⟨u, hu⟩, e⟩
  choose u hu using hu
  refine Submodule.subset_span ⟨r, ν, u, hV, hperm, hν, congrArg _ ?_⟩
  refine List.ext_getElem (by simp [between]; omega) fun j h₁ h₂ => ?_
  rcases lt_or_ge j η.length with hj | hj
  · have hs : (S.slots tok η r ν)[j]'(by omega) = (tok η[j], S.wt (tok η[j])) := by
      simp [slots, List.getElem_append_left, hj]
    have := (hgfit j (by omega)).2
    rw [hs] at this
    simp [this rfl, between, List.getElem_append_left, hj]
  rcases lt_or_ge j (η.length + m) with hj' | hj'
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
    simp [← hu ⟨j, by omega⟩, between, List.getElem_append_right, List.getElem_append_left,
      show j < m by omega]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj'
    have hs : (S.slots tok η r ν)[η.length + m + j]'(by omega) =
        (tok (η[j]'(by omega)), S.wt (tok (η[j]'(by omega)))) := by
      simp [slots, List.getElem_append_right, show η.length ≤ η.length + m + j by omega,
        show η.length + m + j - η.length = m + j by omega]
    have := (hgfit (η.length + m + j) (by omega)).2
    rw [hs] at this
    simp [this rfl, between, List.getElem_append_right, show η.length ≤ η.length + m + j by omega,
      show η.length + m + j - η.length = m + j by omega]

end Summands

end WeightRepresentation

end Canon
