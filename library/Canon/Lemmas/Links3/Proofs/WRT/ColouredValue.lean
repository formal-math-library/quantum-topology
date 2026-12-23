import Canon.Bridge.Proofs.QuantumLie.StrongKirby
import Canon.Lemmas.Checks.KirbyColours.LevelOneColours
import Canon.Lemmas.Links3.Proofs.Kirby.Moves
import Canon.Lemmas.Links3.QuantumInvariant.RelabelledLink
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Published3.WRT.KirbyColour

/-!
# Values of coloured framed links

The components of a framed link carry colours: combinations of the irreducible modules of a simple
Lie algebra.  Some proofs take the value of such a link at `v ^ (1 / D) = ζ` from closed braids in
space and Weyl modules of Lusztig's form at `ζ`; their colours have complex coefficients.  The
official value is that of the generic quantum invariant at `ζ`, and the coefficients of the
colours are Laurent polynomials in `v`.

## Main results

* `Published3.Links.ColouredValue.isColouredInvariant_eval`: one module on each component.
* `Published3.Links.ColouredValue.isLinkColourValue_iff`: the two values agree.
* `Published3.Links.ColouredValue.officialColour`: the colours of the proofs as official colours.
-/

noncomputable section

open scoped Manifold
open Metric QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue WRT.Lie
open Canon.LusztigSpecialisation (IsColouredInvariant WeylModule)

namespace Published3.Links.ColouredValue

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **One module on each component.**  Let a framed link be the closure of a braid word, whose
components carry the modules of the weights `g`.  The quantum invariant of the link is an integral
Laurent polynomial in `v ^ (1 / D)`, and its value at `ζ` is the number of the closed braid with the
Weyl modules of these weights. -/
theorem isColouredInvariant_eval {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {e : Fin m → ReshetikhinTuraev.Component w} (hw : Braid.IsFramedClosure w L e)
    (hC : C.IsFiniteType) (hd : ∃ i, C.d i = 1) (ζ : ℂˣ) (g : ReshetikhinTuraev.Component w → I → ℕ)
    {x : RatFunc ℂ} (hx : IsLinkValue C ratParam L (fun a i => (g (e a) i : ℤ)) x) :
    x ∈ laurentRing ℂ ∧
      IsColouredInvariant C.toOther (C.toOther.quantumParameter ζ) (C.toOther.rMatrixRoot ζ)
        (fun k => WeylModule C.toOther (C.toOther.quantumParameter ζ) (g k))
        (Canon.BraidGroup.ofWord w) (ReshetikhinTuraev.Component.mk w)
        (RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) x) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hw₀
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum_of_isDominant C ratParam hC
    (pow_index_pow_ne_one C ratParam hC not_isOfFinOrder_ratFuncX)
    (fun a => -C.weightWord w₀ fun i => (g (e a) i : ℤ)) fun a i => by simp [hσ]
  have hr : ∀ k, (-C.weightWord w₀ fun i => (g k i : ℤ)) ∈ Set.range col := fun k => by
    obtain ⟨a, rfl⟩ := hw.bijective.2 k
    exact hcol a
  have h := (hx.neg_weightWord hw₀).unique
    ⟨not_isOfFinOrder_ratFuncX, n, w, e, hw, N, ρ, col, hρ, hcol, w₀, hw₀, rfl⟩
  have hω : (fun k μ => if ∃ c, e c = k ∧ (-C.weightWord w₀ fun i => (g (e c) i : ℤ)) = μ then
      (1 : RatFunc ℂ) else 0) =
        fun k μ => if (-C.weightWord w₀ fun i => (g k i : ℤ)) = μ then 1 else 0 := by
    funext k μ
    obtain ⟨a, rfl⟩ := hw.bijective.2 k
    exact if_congr ⟨fun ⟨c, hc, h⟩ => hw.bijective.1 hc ▸ h, fun h => ⟨a, rfl, h⟩⟩ rfl rfl
  rw [h, hω]
  exact isColouredInvariant_eval_braidValue hρ hw₀ hd w ζ g hr

/-- The value at `ζ` of a sum of products of rational functions without a pole there. -/
theorem eval_sum_prod_mul {ζ : ℂ} {α β : Type*} [Fintype β] (S : Finset α)
    {x : α → β → RatFunc ℂ} {y : α → RatFunc ℂ}
    (hx : ∀ i ∈ S, ∀ b, Polynomial.eval₂ (RingHom.id ℂ) ζ (x i b).denom ≠ 0)
    (hy : ∀ i ∈ S, Polynomial.eval₂ (RingHom.id ℂ) ζ (y i).denom ≠ 0) :
    RatFunc.eval (RingHom.id ℂ) ζ (∑ i ∈ S, (∏ b, x i b) * y i) =
      ∑ i ∈ S, (∏ b, RatFunc.eval (RingHom.id ℂ) ζ (x i b)) *
        RatFunc.eval (RingHom.id ℂ) ζ (y i) := by
  obtain ⟨R, ev, hR, hev⟩ := Checks.KirbyColours.exists_evalHom ζ
  have h : ∑ i ∈ S, (∏ b, x i b) * y i = ((∑ i : S, (∏ b, (⟨x i b, (hR _).2 (hx i i.2 b)⟩ : R)) *
      ⟨y i, (hR _).2 (hy i i.2)⟩ : R) : RatFunc ℂ) := by
    rw [← Finset.sum_coe_sort]
    simp
  rw [h, ← hev, map_sum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_prod]
  simp only [hev]

open Published3.WRT.Lie (IsColour IsColouredValue)

/-- **Values of coloured links.**  Let the framed link `F` of `ℝ³` carry the colours `Γ` of the
proofs, and the framed link that it gives in the sphere the official colours `κ`, such that the
coefficients of `Γ` are those of `κ` at `ζ`.  Then the proofs and the official definition give the
link the same value at `ζ`. -/
theorem isLinkColourValue_iff (hC : C.IsFiniteType) (hd : ∃ i, C.d i = 1) (ζ : ℂˣ)
    {F : Canon.SpatialFramedLink} (a : Fin m ≃ Fin F.numComponents)
    {κ : Fin m → (I → ℤ) → RatFunc ℂ} (hκ : ∀ b, IsColour C (κ b))
    {Γ : Fin F.numComponents → Canon.CartanDatum.Colour I ℂ}
    (hΓ : ∀ b g, Γ (a b) g = RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (κ b fun i => (g i : ℤ)))
    (x : ℂ) :
    C.toOther.IsLinkColourValue ζ F Γ x ↔ IsColouredValue C (ζ : ℂ) (Kirby.sphereLink F a) κ x := by
  classical
  have hD := C.isFiniteType_toOther hC
  have key : ∀ {z}, IsColouredValue C (ζ : ℂ) (Kirby.sphereLink F a) κ z →
      C.toOther.IsLinkColourValue ζ F Γ z := by
    rintro _ ⟨-, -, J, hJ, rfl⟩
    obtain ⟨n, w, e, hw⟩ := (Kirby.sphereLink F a).exists_isFramedClosure
    set q := Equiv.ofBijective e hw.bijective
    let Γ' : ReshetikhinTuraev.Component w → Canon.CartanDatum.Colour I ℂ :=
      fun k => Γ (a (q.symm k))
    let φ : (ReshetikhinTuraev.Component w → I → ℕ) → Fin m → I → ℤ := fun g b i => g (e b) i
    have hφ : Function.Injective φ := fun g g' h => funext fun k => funext fun i => by
      obtain ⟨b, rfl⟩ := hw.bijective.2 k
      exact Int.ofNat_inj.1 (congrFun (congrFun h b) i)
    have hΓ' : ∀ g b, Γ' (e b) (g (e b)) = RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (κ b (φ g b)) :=
      fun g b => by
        show Γ (a (q.symm (q b))) _ = _
        rw [q.symm_apply_apply, hΓ]
    have hval : C.toOther.IsColourValue ζ (Canon.BraidGroup.ofWord w)
        (ReshetikhinTuraev.Component.mk w) Γ'
        (RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (∑ᶠ μ, (∏ b, κ b (μ b)) * J μ)) := by
      have hS : ∀ b, {g : I → ℕ | κ b (fun i => (g i : ℤ)) ≠ 0}.Finite := fun b =>
        (hκ b).1.preimage (Function.Injective.injOn fun g g' h =>
          funext fun i => Int.ofNat_inj.1 (congrFun h i))
      let S := Fintype.piFinset fun k => (hS (q.symm k)).toFinset
      have hmem : ∀ g, g ∈ S ↔ ∀ b, κ b (φ g b) ≠ 0 := fun g => by
        simp only [S, Fintype.mem_piFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        refine q.forall_congr_right.symm.trans (forall_congr' fun b => ?_)
        rw [q.symm_apply_apply]
        rfl
      have hsum : ∑ᶠ μ, (∏ b, κ b (μ b)) * J μ = ∑ g ∈ S, (∏ b, κ b (φ g b)) * J (φ g) := by
        rw [finsum_eq_sum_of_support_subset (s := S.image φ) _ fun μ hμ => ?_,
          Finset.sum_image fun _ _ _ _ h => hφ h]
        have hb : ∀ b, κ b (μ b) ≠ 0 := fun b h =>
          hμ (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ b) h) _)
        obtain ⟨g, rfl⟩ : ∃ g, φ g = μ := ⟨fun k i => (μ (q.symm k) i).toNat, funext fun b =>
          funext fun i => by
            show ((μ (q.symm (q b)) i).toNat : ℤ) = μ b i
            rw [q.symm_apply_apply, Int.toNat_of_nonneg ((hκ b).2.1 _ (hb b) i)]⟩
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem φ ((hmem g).2 hb))
      have hsub : ∀ g, (∀ k, g k ∈ (Γ' k).support) → g ∈ S := fun g hg => by
        refine (hmem g).2 fun b h => ?_
        have h1 := Finsupp.mem_support_iff.1 (hg (e b))
        rw [hΓ', h, RatFunc.eval_zero] at h1
        exact h1 rfl
      refine ⟨⟨ReshetikhinTuraev.Component.mk_surjective w, fun p q => ?_⟩,
        fun g => RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (J (φ g)), fun g hg => ?_, ?_⟩
      · rw [← Equiv.Perm.sameCycle_inv, Braid.inv_toPerm_ofWord]
        exact Quotient.eq''
      · simp only [Fintype.mem_piFinset] at hg
        exact (isColouredInvariant_eval hw hC hd ζ g (hJ (φ g) ((hmem g).1 (hsub g hg)))).2
      · rw [hsum, eval_sum_prod_mul S]
        · refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (Finset.sum_subset (fun g hg => ?_)
            fun g _ hg => ?_).symm
          · simp only [← q.prod_comp, ← hΓ']
            rfl
          · simp only [Fintype.mem_piFinset] at hg
            exact hsub g hg
          · simp only [Fintype.mem_piFinset, not_forall] at hg
            obtain ⟨k, hk⟩ := hg
            exact mul_eq_zero_of_left (Finset.prod_eq_zero (f := fun k => Γ' k (g k))
              (Finset.mem_univ k) (Finsupp.notMem_support_iff.1 hk)) _
        · exact fun g _ b => Checks.KirbyColours.regular_of_mem_coeffRing ζ.ne_zero ((hκ b).2.2 _)
        · exact fun g hg => eval₂_denom_ne_zero_of_mem_laurentRing
            (isColouredInvariant_eval hw hC hd ζ g (hJ (φ g) ((hmem g).1 hg))).1 ζ.ne_zero
    obtain ⟨L₀, v, hv, g, hiso, hlab, heg, hfr⟩ := hw.exists_isLabelledClosure
    have hg : q.symm ∘ ReshetikhinTuraev.Component.mk w = g :=
      funext fun p => (Equiv.symm_apply_eq q).2 (heg p).symm
    have hval' := hval.rename hD q.symm
    rw [hg] at hval'
    have hG : C.toOther.IsLinkColourValue ζ ⟨L₀.toPeriodOne, v, hv⟩ (Γ' ∘ q.symm.symm) _ :=
      ⟨hD, n, _, g, hlab, hval'⟩
    have hGF := hG.of_isIsotopicVia (Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink
      (F := ⟨L₀.toPeriodOne, v, hv⟩) (a := Equiv.refl (Fin m)) (b := a)
      (Knot.Link.IsotopicB.trans (Knot.Link.IsotopicB.of_eq
        (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀))) hiso.symm) hfr)
    convert hGF using 1
    funext c
    show Γ c = Γ (a (q.symm (q (a.symm c))))
    rw [q.symm_apply_apply, a.apply_symm_apply]
  refine ⟨fun hx => ?_, key⟩
  have h1 : ∀ μ : Fin m → I → ℤ, ∃ y, (∀ b, κ b (μ b) ≠ 0) →
      IsLinkValue C ratParam (Kirby.sphereLink F a) μ y := fun μ => by
    by_cases hμ : ∀ b, κ b (μ b) ≠ 0
    · obtain ⟨y, hy⟩ := exists_isLinkValue C ratParam hC not_isOfFinOrder_ratFuncX
        (Kirby.sphereLink F a) μ fun b => (hκ b).2.1 _ (hμ b)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hμ⟩
  choose J hJ using h1
  have hz : IsColouredValue C (ζ : ℂ) (Kirby.sphereLink F a) κ _ := ⟨ζ.ne_zero, hκ, J, hJ, rfl⟩
  exact hx.unique (key hz) ▸ hz

section Colours

variable {I : Type*} (Ω : Canon.CartanDatum.Colour I ℂ)

/-- The official colour with the constant coefficients of a colour of the proofs. -/
def officialColour : (I → ℤ) → RatFunc ℂ :=
  Function.extend (fun (g : I → ℕ) i => (g i : ℤ)) (fun g => algebraMap ℂ (RatFunc ℂ) (Ω g)) 0

/-- The coefficient of the official colour at a dominant weight. -/
theorem officialColour_natCast (g : I → ℕ) :
    officialColour Ω (fun i => (g i : ℤ)) = algebraMap ℂ (RatFunc ℂ) (Ω g) :=
  Function.Injective.extend_apply
    (fun _ _ h => funext fun i => Int.ofNat_inj.1 (congrFun h i)) _ _ g

/-- The official colour of a colour of the proofs has its coefficients as values. -/
theorem eval_officialColour (ζ : ℂ) (g : I → ℕ) :
    RatFunc.eval (RingHom.id ℂ) ζ (officialColour Ω fun i => (g i : ℤ)) = Ω g := by
  rw [officialColour_natCast]
  simp

/-- The weights of the official colour are those of the colour. -/
theorem exists_of_officialColour_ne_zero {μ : I → ℤ} (h : officialColour Ω μ ≠ 0) :
    ∃ g ∈ Ω.support, (fun i => (g i : ℤ)) = μ := by
  by_cases hμ : ∃ g : I → ℕ, (fun i => (g i : ℤ)) = μ
  · obtain ⟨g, rfl⟩ := hμ
    rw [officialColour_natCast] at h
    exact ⟨g, Finsupp.mem_support_iff.2 fun h0 => h (by rw [h0, map_zero]), rfl⟩
  · exact absurd (Function.extend_apply' _ _ _ hμ) h

/-- The official colour of a colour of the proofs is a colour. -/
theorem isColour_officialColour [Fintype I] [DecidableEq I] (C : CartanDatum I) :
    IsColour C (officialColour Ω) := by
  refine ⟨(Ω.support.finite_toSet.image fun (g : I → ℕ) (i : I) => (g i : ℤ)).subset
    fun μ hμ => exists_of_officialColour_ne_zero Ω hμ, fun μ hμ i => ?_, fun μ => ?_⟩
  · obtain ⟨g, -, rfl⟩ := exists_of_officialColour_ne_zero Ω hμ
    exact Int.natCast_nonneg _
  · by_cases hμ : officialColour Ω μ = 0
    · exact hμ ▸ Subalgebra.zero_mem _
    · obtain ⟨g, -, rfl⟩ := exists_of_officialColour_ne_zero Ω hμ
      exact officialColour_natCast Ω g ▸ Subalgebra.algebraMap_mem _ _

end Colours

end Published3.Links.ColouredValue

end
