/-
The baby Verma modules of the specialised De Concini-Kac form.
-/
import Canon.Lemmas.QuantumGroup.DCK.DepthGrading
import Canon.Lemmas.QuantumGroup.DCK.MonomialDegrees
import Canon.Lemmas.QuantumGroup.DCK.VermaCoordinates
import Canon.Lemmas.QuantumGroup.DCK.VermaReduction

/-!
# Baby Verma modules

The quotient of the specialised De Concini-Kac form by the left ideal of a baby Verma module has as
basis the classes of the PBW monomials in the `F_β` with exponents less than `l`.  So it is graded
by depths, and the class of the unit is its only vector of depth `0` up to scalars.

## Main results

* `QuantumGroup.Uq.exists_babyVerma`: the module with its grading and its highest weight vector.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace Uq

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] {C : CartanDatum I} {ζ : kˣ}
  {l : ℕ} {w : List I}

/-- **The baby Verma module** of a point of the torus, with its grading by depths. -/
theorem exists_babyVerma (hC : C.IsFiniteType) (hg : IsGoodValue C ζ) (hl : 1 < l)
    (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (hw : C.IsLongestWord w) {χ : (I →₀ ℤ) → k} (h0 : χ 0 = 1) (hχ : ∀ μ ν, χ (μ + ν) = χ μ * χ ν) :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module k L)
      (ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k L) (P : (I →₀ ℤ) → Submodule k L)
      (v : L), IsDepthGrading ρ P (AddMonoidHom.id _) ∧ iSup P = ⊤ ∧ IsHighest ρ P 0 v χ ∧
      P 0 = Submodule.span k {v} ∧
      (∀ N : Submodule k L, (∀ u, N ≤ N.comap (ρ u)) → v ∈ N → N = ⊤) ∧
      (∀ γ, P γ ≠ ⊥ → ∃ n : Fin w.length → ℕ, (∀ r, n r < l) ∧ γ = ∑ r, n r • C.wordRoot w r) ∧
      ∀ x, ρ x v = 0 ↔ x ∈ vermaIdeal C ζ w l χ := by
  classical
  let U := deConciniKacSpecialization k C ζ
  let J : Submodule U U := vermaIdeal C ζ w l χ
  let π : U →ₗ[k] U ⧸ J := J.mkQ.restrictScalars k
  let m (a : {a : Fin w.length → ℕ // ∀ r, a r < l}) : U ⧸ J :=
    π (specMonomial hC hg hw (a.1, 0, 0))
  let S (δ : I →₀ ℤ) : Set {a : Fin w.length → ℕ // ∀ r, a r < l} := {a | C.wordWeight w a.1 = δ}
  have hπ (x : U) : π x = 0 ↔ x ∈ J := Submodule.Quotient.mk_eq_zero J
  have hind : LinearIndependent k m := by
    obtain ⟨Φ, hΦ, hΦm⟩ := exists_vermaCoordinates hC hg hl hodd hd hζ hw h0 hχ
    let Ψ : (U ⧸ J) →ₗ[k] (Fin w.length → ℕ) →₀ k :=
      (J.restrictScalars k).liftQ Φ hΦ
    refine LinearIndependent.of_comp Ψ ?_
    have e : Ψ ∘ m = fun a => single a.1 (1 : k) := funext fun a => hΦm a.1 a.2
    rw [e]
    exact (Finsupp.linearIndependent_single_one k _).comp _ Subtype.val_injective
  have hle (δ : I →₀ ℤ) : (specPart hg (-δ)).map π ≤ Submodule.span k (m '' S δ) := by
    refine (Submodule.map_mono (specPart_le_span_specMonomial hC hg hw _)).trans ?_
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rcases specMonomial_mem_or_sub_smul_mem_vermaIdeal hC hg hl hodd hd hζ hw χ p with
      h | ⟨h, ha, h'⟩
    · exact ((hπ _).2 h).symm ▸ zero_mem _
    · have h₁ : π (specMonomial hC hg hw p) = χ p.2.1 • m ⟨p.1, ha⟩ :=
        sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((hπ _).2 h'))
      have h₂ : C.wordWeight w p.1 = δ := by
        have hp' : C.wordWeight w p.2.2 - C.wordWeight w p.1 = -δ := hp
        rwa [h, map_zero, zero_sub, neg_inj] at hp'
      exact h₁.symm ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h₂, rfl⟩)
  have hone : specMonomial hC hg hw (0, 0, 0) = 1 := by
    rw [specMonomial_torus hC hg hw, ← specHom_K hg, K_zero, map_one]
  have hv : π 1 = m ⟨0, fun _ => Nat.zero_lt_of_lt hl⟩ := congrArg π hone.symm
  have happ (x : U) : Algebra.lsmul k k (U ⧸ J) x (π 1) = π x := congrArg π (mul_one x)
  have hex (δ : I →₀ ℤ) (hδ : (specPart hg (-δ)).map π ≠ ⊥) :
      ∃ a : {a : Fin w.length → ℕ // ∀ r, a r < l}, C.wordWeight w a.1 = δ := by
    by_contra! h
    refine hδ (le_bot_iff.1 ((hle δ).trans ?_))
    rw [show S δ = ∅ from Set.eq_empty_iff_forall_notMem.2 h, Set.image_empty,
      Submodule.span_empty]
  refine ⟨U ⧸ J, inferInstance, inferInstance, Algebra.lsmul k k (U ⧸ J),
    fun δ => (specPart hg (-δ)).map π, π 1, ⟨fun δ => ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_,
    ?_, ?_, ?_⟩
  · refine (hind.disjoint_span_image (disjoint_compl_right (a := S δ))).mono (hle δ)
      (iSup₂_le fun ε hε => (hle ε).trans (Submodule.span_mono (Set.image_mono fun a ha ha' =>
        hε (ha.symm.trans ha'))))
  · have : Finite {a : Fin w.length → ℕ // ∀ r, a r < l} :=
      Set.finite_coe_iff.2 (Set.Finite.pi' fun _ => Set.finite_Iio l)
    exact (Set.finite_range fun a : {a : Fin w.length → ℕ // ∀ r, a r < l} =>
      C.wordWeight w a.1).subset fun δ hδ => hex δ hδ
  · rintro i δ _ ⟨x, hx, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have := mul_mem_specPart hg (E_mem_specPart hg i) hx
    simpa using this
  · rintro i δ _ ⟨x, hx, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have := mul_mem_specPart hg (F_mem_specPart hg i) hx
    simpa [add_comm] using this
  · rintro μ δ _ ⟨x, hx, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have := mul_mem_specPart hg (K_mem_specPart hg μ) hx
    simpa using this
  · have e : ⨆ δ, specPart hg (-δ) = ⊤ :=
      ((Equiv.neg (I →₀ ℤ)).iSup_comp (g := specPart hg)).trans (iSup_specPart hg)
    rw [← Submodule.map_iSup, e, Submodule.map_top]
    exact LinearMap.range_eq_top.2 J.mkQ_surjective
  · exact ⟨1, by simpa using one_mem_specPart hg, rfl⟩
  · exact hv ▸ hind.ne_zero _
  · exact fun i => (happ _).trans ((hπ _).2 (Ideal.subset_span (.inl (.inl ⟨i, rfl⟩))))
  · refine fun μ => (happ _).trans (sub_eq_zero.1 ?_)
    rw [← map_smul, ← map_sub, hπ, ← Algebra.algebraMap_eq_smul_one]
    exact Ideal.subset_span (.inl (.inr ⟨μ, rfl⟩))
  · refine le_antisymm ((hle 0).trans (Submodule.span_le.2 ?_))
      ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨1, by simpa using one_mem_specPart hg, rfl⟩)
    rintro _ ⟨a, ha, rfl⟩
    replace ha : ∑ r, a.1 r • C.wordRoot w r = 0 := ha
    have : a = ⟨0, fun _ => Nat.zero_lt_of_lt hl⟩ := Subtype.ext (funext fun r =>
      (smul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        nsmul_nonneg (CartanDatum.IsReducedWord.wordRoot_nonneg C hw.1 r) (a.1 r)).1 ha r
          (Finset.mem_univ r))).resolve_right (C.wordRoot_ne_zero w r))
    exact this ▸ hv ▸ Submodule.mem_span_singleton_self _
  · refine fun N hN hvN => eq_top_iff.2 fun y _ => ?_
    obtain ⟨x, rfl⟩ := J.mkQ_surjective y
    exact (happ x).symm ▸ hN x hvN
  · intro δ hδ
    obtain ⟨a, ha⟩ := hex δ hδ
    exact ⟨a.1, a.2, ha.symm⟩
  · exact fun x => (happ x).symm ▸ hπ x

end Uq

end QuantumGroup

end
