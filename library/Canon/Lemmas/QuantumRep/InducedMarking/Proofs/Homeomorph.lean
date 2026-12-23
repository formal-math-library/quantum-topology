/-
Homeomorphisms of a closed surface with given deck transformations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.SurfaceGroup
import Canon.Lemmas.QuantumRep.InducedMarking.Deck
import Canon.Lemmas.Surface.PunctureMarking
import Canon.Surface.DehnNielsenBaer.Proofs

/-!
# Homeomorphisms with given deck transformations

By the theorem of Dehn, Nielsen and Baer every isomorphism of the fundamental group of a closed
surface with the group of a simply connected covering is given by the deck transformations, once the
surface is changed by a homeomorphism.

## Main results

* `LaszloTransport.exists_homeomorph_puncturedDeck`
-/

open MulOpposite Surface Surface.PunctureMarking

noncomputable section

namespace LaszloTransport

variable {S E G : Type*} [TopologicalSpace S] [TopologicalSpace E] [SimplyConnectedSpace E]
  [Group G] [MulAction G E] {π : E → S}

/-- Two surjective homomorphisms with one kernel differ by an isomorphism. -/
theorem exists_mulEquiv_of_ker_eq {A B C : Type*} [Group A] [Group B] [Group C] {J : A →* B}
    {M : A →* C} (hJ : Function.Surjective J) (hM : Function.Surjective M) (h : J.ker = M.ker) :
    ∃ φ : B ≃* C, ∀ y, φ (J y) = M y := by
  refine ⟨(QuotientGroup.quotientKerEquivOfSurjective J hJ).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans
      (QuotientGroup.quotientKerEquivOfSurjective M hM)), fun y => ?_⟩
  have hy : (QuotientGroup.quotientKerEquivOfSurjective J hJ).symm (J y) = QuotientGroup.mk y :=
    (MulEquiv.symm_apply_eq _).2 rfl
  rw [MulEquiv.trans_apply, hy]
  rfl

/-- **Every isomorphism with the deck group is geometric.**  A homomorphism of the extension onto
the deck group, with the loops that die in the surface as its kernel, is given by the deck
transformations after a homeomorphism of the surface. -/
theorem exists_homeomorph_puncturedDeck [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g : ℕ}
    (hg : 0 < g) (hS : IsOfType S g 0 0) {p : S} {q : ({p}ᶜ : Set S)}
    (hπ : IsQuotientCoveringMap π G) (M : PuncturedExtension p q →* G)
    (hM : Function.Surjective M)
    (hker : ∀ y, M (QuotientGroup.mk y) = 1 ↔ y ∈ punctureKernel p q) :
    ∃ (f : S ≃ₜ S) (e : (f.symm ∘ π) ⁻¹' {(q : S)}),
      ∀ y, puncturedDeck (hπ.homeomorph_comp f.symm) e y = M y := by
  have : PathConnectedSpace S := hπ.surjective.pathConnectedSpace hπ.continuous
  obtain ⟨z, hz⟩ := hπ.surjective (q : S)
  let δ : FundamentalGroup.Concat S (q : S) ≃* G :=
    (MulEquiv.op (hπ.fundamentalGroupEquiv ⟨z, hz⟩)).trans (MulEquiv.opOp G).symm
  have hδ : ∀ (a : G) (γ : Path (q : S) q) (L : Path z (a • z)), (∀ t, π (L t) = γ t) →
      δ (FundamentalGroup.Concat.mk γ) = a := fun a γ L hL => by
    have h : hπ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) ⟨z, hz⟩ =
        ⟨a • z, (hπ.map_smul a).trans hz⟩ :=
      hπ.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk L)
        (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hL)))
    exact congrArg unop (hπ.fundamentalGroupToMulOpposite_apply_eq_Iff.2
      (congrArg Subtype.val h).symm)
  -- the isomorphism of the fundamental group
  let J : FundamentalGroup.Concat ({p}ᶜ : Set S) q →* FundamentalGroup.Concat S (q : S) :=
    FundamentalGroup.Concat.map (inclusion p) rfl
  have hJ : Function.Surjective J := fun x => by
    obtain ⟨μ, m, hl⟩ := exists_liesOver hg hS p q
    obtain ⟨w, hw⟩ := FurtherTheory.Faithful.Marking.toSurfaceGroup_surjective g (m x)
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (μ.symm w)
    exact ⟨y, m.injective ((hl y).symm.trans (by rw [hy, μ.apply_symm_apply, hw]))⟩
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_of_ker_eq (M := M.comp (QuotientGroup.mk' _)) hJ
    (hM.comp QuotientGroup.mk_surjective) (Subgroup.ext fun y => (hker y).symm)
  obtain ⟨f, hf, c, hc⟩ := (toOuterMulAut_surjective_proved hg hS (q : S)).1 (φ.trans δ.symm)
  have hπ' := hπ.homeomorph_comp f.symm
  have hz' : f.symm (π z) = q := by rw [hz, f.symm_apply_eq, hf]
  refine ⟨f, ⟨δ c • z, (hπ'.map_smul _).trans hz'⟩, fun y => ?_⟩
  obtain ⟨a, ha, haD⟩ := exists_puncturedDeck_conj hπ' ⟨z, hz'⟩
    ⟨δ c • z, (hπ'.map_smul _).trans hz'⟩
  have := hπ.isCancelSMul
  obtain rfl := IsCancelSMul.right_cancel _ _ _ ha
  rw [haD]
  obtain ⟨γ, rfl⟩ := surjective_loopInExtension y
  obtain ⟨L, hL⟩ := exists_lift_puncturedDeck hπ' ⟨z, hz'⟩ γ
  let γ' : Path (q : S) q := γ.map continuous_subtype_val
  have h1 := hδ _ ((γ'.map f.continuous).cast hf.symm hf.symm) L
    fun t => f.symm_apply_eq.1 (hL t)
  have h2 : φ (FundamentalGroup.Concat.mk γ') = _ :=
    (δ.apply_symm_apply _).symm.trans (congrArg δ (hc γ'))
  rw [map_mul, map_mul, map_inv, h1] at h2
  rw [← h2]
  exact (congrArg φ (concatMap_rfl (inclusion p) q (FundamentalGroup.Concat.mk γ)).symm).trans
    (hφ _)

end LaszloTransport
