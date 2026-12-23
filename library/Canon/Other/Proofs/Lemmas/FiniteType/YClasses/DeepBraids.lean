import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.ClosedBraid
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Group
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass

/-!
# Deep pure braids in a surgery braid

A function of the classes of homology spheres presented by closed braids with numbers that does not
change when the Brunnian braid of degree `n` is inserted on the first strands does not change when
a pure braid of depth `n` is inserted: the closed braids with numbers form a value of labelled
braids that the labelled Markov moves keep.

## Main results

* `Canon.BraidGroup.closureClass_eq_of_labelEquiv`
* `Canon.BraidGroup.apply_closureClass_mul_of_mem_lowerCentralSeries`
-/

noncomputable section

namespace Canon.BraidGroup

open TracedBraid BraidWord

variable {m n N : ℕ}

/-- Braids with numbers that labelled Markov moves join present the same classes. -/
theorem isClosureClass_iff_of_labelEquiv {β : BraidGroup N} {γ : BraidGroup m} {f g : ℕ → ℤ}
    (h : LabelEquiv 0 ((⟨N, β⟩ : Σ k, BraidGroup k), f) (⟨m, γ⟩, g))
    (hf : IsConsistent 0 ((⟨N, β⟩ : Σ k, BraidGroup k), f)) {c : HomologySphereClass} :
    IsClosureClass β (fun p => f p) c ↔ IsClosureClass γ (fun q => g q) c := by
  suffices key : ∀ {k l : ℕ} {β : BraidGroup k} {γ : BraidGroup l} {f g : ℕ → ℤ},
      LabelEquiv 0 ((⟨k, β⟩ : Σ k, BraidGroup k), f) (⟨l, γ⟩, g) →
      IsConsistent 0 ((⟨k, β⟩ : Σ k, BraidGroup k), f) →
      IsClosureClass β (fun p => f p) c → IsClosureClass γ (fun q => g q) c from
    ⟨key h hf, key h.symm (h.isConsistent_iff.1 hf)⟩
  intro k l β γ f g h hf hc
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨w, rfl⟩ := ofWord_surjective γ
  have hconst : ∀ {k : ℕ} (u : BraidWord k) (f : ℕ → ℤ),
      IsConsistent 0 ((⟨k, ofWord u⟩ : Σ k, BraidGroup k), f) →
      ∃ F : Fin u.closedLink.numComponents → ℤ, ∀ p : Fin k, f p = F (u.componentAt p) :=
    fun {k} u f hu => by
    refine ⟨fun i => f (Function.surjInv u.componentAt_surjective i : Fin k), fun p => ?_⟩
    have hs := (u.componentAt_eq_iff _ _).1
      (Function.surjInv_eq u.componentAt_surjective (u.componentAt p))
    obtain ⟨i, -, hi⟩ := hs.exists_pow_eq'
    conv_lhs => rw [← hi]
    clear hi hs
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← strandPerm_apply _ (Fin.isLt _)]
      exact (hu _ (Nat.zero_le _) (Fin.isLt _)).trans ih
  obtain ⟨F, hF⟩ := hconst v f hf
  obtain ⟨G, hG⟩ := hconst w g (h.isConsistent_iff.1 hf)
  obtain ⟨e, ⟨e', ψ, c', hc', he'⟩, hFG⟩ := exists_isIsotopicMatching_of_labelEquiv hF hG h
  let r : Fin l → Fin k := fun q =>
    Function.surjInv v.componentAt_surjective (e'.symm (w.componentAt q))
  have hr : ∀ q, v.componentAt (r q) = e'.symm (w.componentAt q) := fun q =>
    Function.surjInv_eq v.componentAt_surjective _
  have hm : v.closedLink.IsIsotopicMatching w.closedLink (v.componentAt ∘ r) w.componentAt :=
    ⟨e', ψ, c', hc', fun q => by simp [hr]⟩
  convert hc.of_isIsotopicMatching hm using 1
  funext q
  rw [Function.comp_apply, hF, hr, hFG, Function.comp_apply, ← he', id_eq,
    Equiv.apply_symm_apply, hG]

theorem closureClass_eq_of_labelEquiv {β : BraidGroup N} {γ : BraidGroup m} {f g : ℕ → ℤ}
    (h : LabelEquiv 0 ((⟨N, β⟩ : Σ k, BraidGroup k), f) (⟨m, γ⟩, g))
    (hf : IsConsistent 0 ((⟨N, β⟩ : Σ k, BraidGroup k), f)) :
    closureClass β (fun p => f p) = closureClass γ (fun q => g q) :=
  closureClass_congr fun _ => isClosureClass_iff_of_labelEquiv h hf

/-- A function of the presented classes that does not change when the Brunnian braid of degree `n`
is inserted does not change when a pure braid of depth `n` is inserted. -/
theorem apply_closureClass_mul_of_mem_lowerCentralSeries {X : Type*}
    (Φ : (HomologySphereClass →₀ ℚ) → X)
    (hbox : ∀ {N : ℕ} (h : n + 2 ≤ N) (β : BraidGroup N) (φ : Fin N → ℤ),
      Φ (closureClass (β * inclusion h (ofWord (brunnianWord n))) φ) = Φ (closureClass β φ))
    (β : BraidGroup N) {x : BraidGroup N} (hx : x ∈ (pureBraidGroup N).lowerCentralSeries n)
    (φ : Fin N → ℤ) : Φ (closureClass (β * x) φ) = Φ (closureClass β φ) := by
  have hxp : toPerm x = 1 := MonoidHom.mem_ker.1 (lowerCentralSeries_le_pure n N hx)
  by_cases hφ : ∀ p, φ (toPerm β p) = φ p
  swap
  · rw [closureClass_of_not fun ⟨c, hc⟩ => hφ fun p => by simpa [hxp] using hc.apply_toPerm p,
      closureClass_of_not fun ⟨c, hc⟩ => hφ hc.apply_toPerm]
  let f : ℕ → ℤ := fun q => if h : q < N then φ ⟨q, h⟩ else 0
  have hfφ : (fun p : Fin N => f p) = φ := funext fun p => dif_pos p.isLt
  have hf : IsConsistent 0 ((⟨N, β⟩ : Σ k, BraidGroup k), f) := fun q _ hq => by
    show f (strandPerm N β q) = f q
    rw [strandPerm_apply β hq]
    exact ((congrFun hfφ _).trans (hφ ⟨q, hq⟩)).trans (congrFun hfφ ⟨q, hq⟩).symm
  have key := apply_mul_of_mem_lowerCentralSeries (n := n)
    (F := fun y : Labelled ℤ => Φ (closureClass y.1.2 fun p => y.2 p))
    (fun y z h hy => congrArg Φ (closureClass_eq_of_labelEquiv h hy)) ?_ β
    (conj_mem_lowerCentralSeries hx β) hf
  · simpa [hfφ] using key
  intro N h c γ g _
  show Φ (closureClass (c * inclusion h (ofWord (brunnianWord n)) * c⁻¹ * γ) fun p => g p) =
    Φ (closureClass γ fun p => g p)
  set B := inclusion h (ofWord (brunnianWord n))
  have hB : toPerm B = 1 := toPerm_inclusion _ _ (toPerm_brunnianWord n)
  have e₁ := closureClass_conj (c * B * c⁻¹ * γ) c fun p : Fin N => g p
  have e₂ := closureClass_conj (B * (c⁻¹ * γ * c)) B ((fun p : Fin N => g p) ∘ toPerm c)
  have e₃ := closureClass_conj γ c fun p : Fin N => g p
  rw [show c⁻¹ * (c * B * c⁻¹ * γ) * c = B * (c⁻¹ * γ * c) by group] at e₁
  rw [show B⁻¹ * (B * (c⁻¹ * γ * c)) * B = c⁻¹ * γ * c * B by group, hB, Equiv.Perm.coe_one,
    Function.comp_id] at e₂
  rw [← e₁, ← e₂, hbox h, e₃]

end Canon.BraidGroup
