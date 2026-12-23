import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.FilledInterior
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain

/-!
# Recognising the interior of a filling

A three-manifold into which a truncated quotient embeds openly with circles as the complement is
the interior of a filling when, along each filled cusp, the embedding extends over a solid torus in
the coordinates of the gluing, possibly twisted by a turning that depends on the height.

## Main results

* `Canon.IsFilledModel.exists_completion`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon

open SolidTorus
open Manifold.CollaredDisc (direction)

variable {ι M N Z : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace Z] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
  {e : ι → Torus → M} {η : ι → ℝ}
  {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {F : Set ι}
  {s : F → Slope} {jN : M → N} {tori : F → SolidTorus → N} {A : F → Torus ≃ₜ Torus}
  {k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N}

namespace IsFilledModel

/-- The interior of a filling is any manifold into which the quotient embeds with the core circles
as complement and which, at each filled cusp, is parametrised by the solid torus compatibly with
the twisted gluing. -/
theorem exists_completion (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    (H : IsHoroballTruncationBy Γ g h a b j e) (hZ : ∀ y : Z, y ∈ manifoldInterior 3 Z)
    {Φ : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → Z} (hΦ : IsOpenEmbedding Φ)
    (ψ : F → C(SolidTorus, Z)) (c : F → ℝ → Torus) (hc : ∀ i, c i 1 = 1)
    (hψ : ∀ (i : F) (z : Circle) (w : ClosedDisc), (w : ℂ) ≠ 0 → ψ i (z, w) =
      Φ (E i (A i ((z, direction w) * c i ‖(w : ℂ)‖), h i / ‖(w : ℂ)‖)))
    (hcore : ∀ y, y ∉ range Φ ↔ ∃ i z, ψ i (core z) = y)
    (hinj : ∀ i l z z', ψ i (core z) = ψ l (core z') → i = l ∧ z = z') :
    ∃ (φ' : manifoldInterior 3 N ≃ₜ Z)
      (κ : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → manifoldInterior 3 N),
      IsOpenEmbedding κ ∧
      Subtype.val '' range κ = manifoldInterior 3 N \ ⋃ i, tori i '' range core ∧
      (∀ q, φ' (κ q) = Φ q) ∧ (∀ q ∈ filledDomain F h E, (κ q : N) = k q) ∧
      ∀ i z, ∃ hn : tori i (core z) ∈ manifoldInterior 3 N,
        φ' ⟨tori i (core z), hn⟩ = ψ i (core z) := by
  classical
  set D := filledDomain F h E
  have hunion := hm.manifoldInterior_eq_union H
  have hti : ∀ i, Function.Injective (tori i) := fun i =>
    (hm.filling.isClosedEmbedding_solidTorus i).injective
  have hdisj : ∀ i l p p', tori i p = tori l p' → i = l ∧ p = p' := fun i l p p' hp => by
    have hil : i = l := by_contra fun hne =>
      disjoint_left.1 (hm.filling.disjoint hne) (mem_range_self p) (hp ▸ mem_range_self p')
    exact ⟨hil, hti i (by subst hil; exact hp)⟩
  have hEinj := hm.ends.isOpenEmbedding.injective
  have hh : ∀ i : ι, 0 < h i := H.height_pos
  -- the map to `Z`
  let P : N → Z := fun n =>
    if hn : ∃ x : Σ _ : F, SolidTorus, tori x.1 x.2 = n then ψ hn.choose.1 hn.choose.2
    else Φ (Function.invFunOn k D n)
  have hPtori : ∀ i p, P (tori i p) = ψ i p := fun i p => by
    have hn : ∃ x : Σ _ : F, SolidTorus, tori x.1 x.2 = tori i p := ⟨⟨i, p⟩, rfl⟩
    simp only [P, dif_pos hn]
    obtain ⟨h1, h2⟩ := hdisj _ _ _ _ hn.choose_spec
    rw [h1, h2]
  have hnorm : ∀ t : Torus, ‖((boundaryMap t).2 : ℂ)‖ = 1 := fun t => Circle.norm_coe t.2
  have hψb : ∀ i t, ψ i (boundaryMap t) = Φ (E i (A i t, h i)) := fun i t => by
    refine (hψ i t.1 (boundaryMap t).2
      (norm_ne_zero_iff.1 (by rw [hnorm t]; exact one_ne_zero))).trans ?_
    rw [hnorm t, hc, mul_one, div_one]
    exact congrArg (fun θ => Φ (E i (A i (t.1, θ), h i))) (direction_coe t.2)
  have hPk : ∀ q ∈ D, P (k q) = Φ q := fun q hq => by
    by_cases hn : ∃ x : Σ _ : F, SolidTorus, tori x.1 x.2 = k q
    · obtain ⟨⟨i, p⟩, hp⟩ := hn
      obtain ⟨t, rfl, rfl⟩ := hm.eq_boundaryMap_of_tori_eq hq hp
      rw [← hp, hPtori, hψb]
    · simp only [P, dif_neg hn]
      rw [hm.injOn.leftInvOn_invFunOn hq]
  -- continuity on the pieces
  have hPc : ContinuousOn P (manifoldInterior 3 N) := by
    have htor : ∀ i, ContinuousOn P (range (tori i)) := fun i => by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((ψ i).continuous.comp
        (hm.filling.isClosedEmbedding_solidTorus i).isEmbedding.toHomeomorph.symm.continuous).congr
        fun x => ?_
      obtain ⟨p, hp⟩ := x.2
      have hx : x = (hm.filling.isClosedEmbedding_solidTorus i).isEmbedding.toHomeomorph p :=
        Subtype.ext hp.symm
      subst hx
      rw [Function.comp_apply, Homeomorph.symm_apply_apply]
      exact (hPtori i p).symm
    have hk : ContinuousOn P (k '' D) := by
      have : ContinuousOn (Function.invFunOn k D) (k '' D) := continuousOn_iff'.2 fun U hU => by
        obtain ⟨V, hV, hkV⟩ := hm.image_inter U hU
        refine ⟨V, hV, ?_⟩
        rw [inter_comm V, ← hkV]
        ext n
        constructor
        · rintro ⟨hnU, q, hq, rfl⟩
          rw [mem_preimage, hm.injOn.leftInvOn_invFunOn hq] at hnU
          exact mem_image_of_mem k ⟨hq, hnU⟩
        · rintro ⟨q, ⟨hq, hqU⟩, rfl⟩
          refine ⟨?_, mem_image_of_mem k hq⟩
          rwa [mem_preimage, hm.injOn.leftInvOn_invFunOn hq]
      refine (hΦ.continuous.comp_continuousOn this).congr ?_
      rintro _ ⟨q, hq, rfl⟩
      rw [hPk q hq, Function.comp_apply, hm.injOn.leftInvOn_invFunOn hq]
    have hjc : ContinuousOn P (range jN ∩ manifoldInterior 3 N) := by
      rwa [hm.manifoldInterior_eq H, ← Set.sdiff_eq, ← hm.image_eq]
    rw [continuousOn_iff_continuous_domRestrict]
    let S : Option F → Set (manifoldInterior 3 N) := fun o => o.elim
      (Subtype.val ⁻¹' range jN) fun i => Subtype.val ⁻¹' range (tori i)
    refine (locallyFinite_of_finite S).continuous ?_ (fun o => ?_) fun o => ?_
    · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      rcases (hm.filling.union_eq_univ ▸ mem_univ x.1 :
        x.1 ∈ range jN ∪ ⋃ i, range (tori i)) with hx | hx
      · exact ⟨none, hx⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact ⟨some i, hi⟩
    · cases o with
      | none => exact hm.filling.isClosedEmbedding.isClosed_range.preimage continuous_subtype_val
      | some i =>
        exact (hm.filling.isClosedEmbedding_solidTorus i).isClosed_range.preimage
          continuous_subtype_val
    · cases o with
      | none => exact hjc.comp continuous_subtype_val.continuousOn fun x hx => ⟨hx, x.2⟩
      | some i => exact (htor i).comp continuous_subtype_val.continuousOn fun x hx => hx
  -- the punctured tori lie over the filled horoballs
  have hhigh : ∀ (i : F) (w : ClosedDisc), (w : ℂ) ≠ 0 → h i ≤ h i / ‖(w : ℂ)‖ := fun i w hw => by
    rw [le_div_iff₀ (norm_pos_iff.2 hw)]
    exact mul_le_of_le_one_right (hh i).le (mem_closedBall_zero_iff.1 w.2)
  have hcase : ∀ n ∈ manifoldInterior 3 N, (∃ i p, tori i p = n) ∨
      ∃ q ∈ D, k q = n ∧ ∀ i p, tori i p ≠ n := fun n hn => by
    by_cases ht : ∃ i p, tori i p = n
    · exact .inl ht
    · obtain ⟨q, hq, rfl⟩ | hn := hunion ▸ hn
      · exact .inr ⟨q, hq, rfl, fun i p hp => ht ⟨i, p, hp⟩⟩
      · obtain ⟨i, p, hp⟩ := mem_iUnion.1 hn
        exact absurd ⟨i, p, hp⟩ ht
  have hmixed : ∀ (i : F) (p : SolidTorus) (q), q ∈ D → (∀ l p', tori l p' ≠ k q) →
      ψ i p ≠ Φ q := by
    rintro i ⟨z, w⟩ q hq hnot heq
    by_cases hw : (w : ℂ) = 0
    · have hwc : (z, w) = core z := Prod.ext rfl (Subtype.ext hw)
      exact (hcore _).2 ⟨i, z, rfl⟩ ⟨q, by rw [← hwc, heq]⟩
    · rw [hψ i z w hw] at heq
      have hq' := hΦ.injective heq
      have hle : h i / ‖(w : ℂ)‖ ≤ h i := (hm.ends.mem_filledDomain_iff
        (p := (_, h i / ‖(w : ℂ)‖)) ((hm.ends.eta_lt i).trans_le (hhigh i w hw))).1 (hq' ▸ hq) i.2
      rw [le_antisymm hle (hhigh i w hw)] at hq'
      refine hnot i (boundaryMap ((z, direction w) * c i ‖(w : ℂ)‖)) ?_
      rw [← hq', hm.tori_eq]
  have hPinj : InjOn P (manifoldInterior 3 N) := by
    intro n hn n' hn' heq
    rcases hcase n hn with ⟨i, p, rfl⟩ | ⟨q, hq, rfl, hnot⟩ <;>
      rcases hcase n' hn' with ⟨l, p', rfl⟩ | ⟨q', hq', rfl, hnot'⟩
    · rw [hPtori, hPtori] at heq
      obtain ⟨z, w⟩ := p
      obtain ⟨z', w'⟩ := p'
      by_cases hw : (w : ℂ) = 0 <;> by_cases hw' : (w' : ℂ) = 0
      · obtain ⟨rfl, rfl⟩ := hinj i l z z' (by
          rwa [show core z = (z, w) from Prod.ext rfl (Subtype.ext hw.symm),
            show core z' = (z', w') from Prod.ext rfl (Subtype.ext hw'.symm)])
        rw [show w = w' from Subtype.ext (hw.trans hw'.symm)]
      · rw [show (z, w) = core z from Prod.ext rfl (Subtype.ext hw), hψ l z' w' hw'] at heq
        exact absurd ⟨_, heq.symm⟩ ((hcore _).2 ⟨i, z, rfl⟩)
      · rw [show (z', w') = core z' from Prod.ext rfl (Subtype.ext hw'), hψ i z w hw] at heq
        exact absurd ⟨_, heq⟩ ((hcore _).2 ⟨l, z', rfl⟩)
      · rw [hψ i z w hw, hψ l z' w' hw'] at heq
        have := hEinj (a₁ := ⟨i, _, (hm.ends.eta_lt i).trans_le (hhigh i w hw)⟩)
          (a₂ := ⟨l, _, (hm.ends.eta_lt l).trans_le (hhigh l w' hw')⟩) (hΦ.injective heq)
        obtain rfl : i = l := Subtype.ext (congrArg Sigma.fst this)
        obtain ⟨hA, ht⟩ : A i ((z, direction w) * c i ‖(w : ℂ)‖) =
              A i ((z', direction w') * c i ‖(w' : ℂ)‖) ∧
            h i / ‖(w : ℂ)‖ = h i / ‖(w' : ℂ)‖ :=
          Prod.ext_iff.1 (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 this).2))
        have hn0 : ‖(w : ℂ)‖ = ‖(w' : ℂ)‖ := by
          have h1 := norm_pos_iff.2 hw
          have h2 := norm_pos_iff.2 hw'
          field_simp [(hh i).ne'] at ht
          exact ht.symm
        rw [hn0] at hA
        obtain ⟨hz, hd⟩ := Prod.ext_iff.1 (mul_right_cancel ((A i).injective hA))
        refine congrArg (tori i) (Prod.ext hz (Subtype.ext ?_))
        rw [← norm_smul_direction (w : ℂ), ← norm_smul_direction (w' : ℂ), hn0,
          show direction (w : ℂ) = direction (w' : ℂ) from hd]
    · rw [hPtori, hPk q' hq'] at heq
      exact absurd heq (hmixed i p q' hq' hnot')
    · rw [hPtori, hPk q hq] at heq
      exact absurd heq.symm (hmixed l p' q hq hnot)
    · rw [hPk q hq, hPk q' hq'] at heq
      rw [hΦ.injective heq]
  have hPsurj : ∀ y, ∃ n ∈ manifoldInterior 3 N, P n = y := by
    intro y
    by_cases hy : y ∈ range Φ
    · obtain ⟨q, rfl⟩ := hy
      by_cases hq : q ∈ D
      · exact ⟨k q, hunion ▸ .inl (mem_image_of_mem k hq), hPk q hq⟩
      · simp only [D, filledDomain, notMem_compl_iff, mem_iUnion] at hq
        obtain ⟨i, hi, ⟨z, t⟩, ht, rfl⟩ := hq
        change h i < t at ht
        have ht0 : 0 < t := (hh i).trans ht
        set ρ := h i / t with hρ
        have hρ0 : 0 < ρ := div_pos (hh i) ht0
        have hρ1 : ρ ≤ 1 := (div_le_one ht0).2 ht.le
        set x := (A ⟨i, hi⟩).symm z * (c ⟨i, hi⟩ ρ)⁻¹
        have hn : ‖(ρ : ℂ) * (x.2 : ℂ)‖ = ρ := by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hρ0]
        have hd : direction ((ρ : ℂ) * (x.2 : ℂ)) = x.2 := by
          have h' := norm_smul_direction ((ρ : ℂ) * (x.2 : ℂ))
          rw [hn, Complex.real_smul] at h'
          exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ0.ne') h')
        refine ⟨tori ⟨i, hi⟩ (x.1, ⟨(ρ : ℂ) * x.2, mem_closedBall_zero_iff.2 (hn.trans_le hρ1)⟩),
          hunion ▸ .inr (mem_iUnion.2 ⟨_, mem_range_self _⟩), ?_⟩
        rw [hPtori, hψ _ _ _ (norm_ne_zero_iff.1 (hn.trans_ne hρ0.ne'))]
        simp only [hn, hd, Prod.mk.eta, x, inv_mul_cancel_right, Homeomorph.apply_symm_apply]
        rw [hρ, div_div_cancel₀ (hh i).ne']
    · obtain ⟨i, z, rfl⟩ := (hcore y).1 hy
      exact ⟨tori i (core z), hunion ▸ .inr (mem_iUnion.2 ⟨_, mem_range_self _⟩), hPtori _ _⟩
  -- the homeomorphism
  have hint : ∀ x : manifoldInterior 3 N, x ∈ manifoldInterior 3 (manifoldInterior 3 N) :=
      fun x => by
    have : Nonempty (manifoldInterior 3 N) := ⟨x⟩
    exact (OpenPartialHomeomorph.mem_manifoldInterior_iff
      (isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) trivial).2 x.2
  set P' : manifoldInterior 3 N → Z := fun x => P x
  have hPc' : Continuous P' := hPc.domRestrict
  have hPi' : Function.Injective P' := fun x y hxy => Subtype.ext (hPinj x.2 y.2 hxy)
  have hPs' : Function.Surjective P' := fun y =>
    let ⟨n, hn, hy⟩ := hPsurj y; ⟨⟨n, hn⟩, hy⟩
  let φ' : manifoldInterior 3 N ≃ₜ Z :=
    (Equiv.ofBijective P' ⟨hPi', hPs'⟩).toHomeomorphOfContinuousOpen hPc'
      (isOpenMap_of_injective_interior hint hZ hPc' hPi')
  refine ⟨φ', φ'.symm ∘ Φ, φ'.symm.isOpenEmbedding.comp hΦ, ?_, fun q => φ'.apply_symm_apply _,
    fun q hq => ?_, fun i z => ⟨hunion ▸ .inr (mem_iUnion.2 ⟨i, mem_range_self _⟩), hPtori _ _⟩⟩
  · ext n
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      refine ⟨(φ'.symm (Φ q)).2, fun hn => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hn
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hi
      refine (hcore (Φ q)).2 ⟨i, z, ?_⟩ (mem_range_self q)
      rw [← hPtori, hz]
      exact φ'.apply_symm_apply _
    · rintro ⟨hn, hnc⟩
      by_cases hy : φ' ⟨n, hn⟩ ∈ range Φ
      · obtain ⟨q, hq⟩ := hy
        exact ⟨_, ⟨q, rfl⟩, by rw [Function.comp_apply, hq, φ'.symm_apply_apply]⟩
      · obtain ⟨i, z, hz⟩ := (hcore _).1 hy
        refine absurd (show n ∈ ⋃ i, tori i '' range core from
          mem_iUnion.2 ⟨i, _, ⟨z, rfl⟩, hPinj ?_ hn ?_⟩) hnc
        · exact hunion ▸ .inr (mem_iUnion.2 ⟨_, mem_range_self _⟩)
        · rw [hPtori]
          exact hz
  · have hkq : k q ∈ manifoldInterior 3 N := hunion ▸ .inl (mem_image_of_mem k hq)
    rw [Function.comp_apply, ← hPk q hq, show P (k q) = φ' ⟨k q, hkq⟩ from rfl,
      φ'.symm_apply_apply]

end IsFilledModel

end Canon

end
