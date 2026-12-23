import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.RimBand
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Transplant
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Circles
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing

/-!
# The Euler characteristic of cobordisms that agree over a disc

A supported cobordism is its part over the open disc glued along a band inside the rim to a
product outside. The outside of a link has the Euler characteristic of the band less that of the
part inside, so cobordisms that agree over the disc have the same Euler characteristic.

## Main results

* `LinkCobordism.AgreesOver.hasEulerChar`, `LinkCobordism.AgreesOver.eulerCharacteristic_eq`.
-/

noncomputable section

open Set

namespace Canon

section Split

variable {E : Type} [TopologicalSpace E] {A U V : Set E}

/-- The part of a subspace in a set, as a subspace of the whole. -/
def interSubtypeHomeomorph (A U : Set E) : ↥(Subtype.val ⁻¹' U : Set A) ≃ₜ ↥(A ∩ U) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A subspace under two open sets: its two parts have Euler characteristics when it and their
common part do, and inclusion and exclusion holds. -/
theorem HasEulerChar.exists_split (hU : IsOpen U) (hV : IsOpen V) (hA : A ⊆ U ∪ V) {a c : ℤ}
    (ha : HasEulerChar A a) (hc : HasEulerChar ↥(A ∩ (U ∩ V)) c) :
    ∃ u v, HasEulerChar ↥(A ∩ U) u ∧ HasEulerChar ↥(A ∩ V) v ∧ a = u + v - c := by
  have hU' : IsOpen (Subtype.val ⁻¹' U : Set A) := hU.preimage continuous_subtype_val
  have hV' : IsOpen (Subtype.val ⁻¹' V : Set A) := hV.preimage continuous_subtype_val
  have hcov : (Subtype.val ⁻¹' U : Set A) ∪ Subtype.val ⁻¹' V = univ :=
    eq_univ_of_forall fun x => hA x.2
  have hI := hc.of_homeomorph (interSubtypeHomeomorph A (U ∩ V)).symm
  rw [preimage_inter] at hI
  obtain ⟨u, hu⟩ := ha.exists_of_cover hU' hV' hcov hI
  obtain ⟨v, hv⟩ := ha.exists_of_cover hV' hU' (by rwa [union_comm]) (by rwa [inter_comm])
  exact ⟨u, v, hu.of_homeomorph (interSubtypeHomeomorph A U),
    hv.of_homeomorph (interSubtypeHomeomorph A V), ha.unique (hu.of_cover hU' hV' hcov hv hI)⟩

/-- Inclusion and exclusion for a subspace under two open sets. -/
theorem HasEulerChar.of_split (hU : IsOpen U) (hV : IsOpen V) (hA : A ⊆ U ∪ V) {u v c : ℤ}
    (hu : HasEulerChar ↥(A ∩ U) u) (hv : HasEulerChar ↥(A ∩ V) v)
    (hc : HasEulerChar ↥(A ∩ (U ∩ V)) c) : HasEulerChar A (u + v - c) :=
  (hu.of_homeomorph (interSubtypeHomeomorph A U).symm).of_cover (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (eq_univ_of_forall fun x => hA x.2)
    (hv.of_homeomorph (interSubtypeHomeomorph A V).symm)
    (hc.of_homeomorph (interSubtypeHomeomorph A (U ∩ V)).symm)

/-- A set times the unit interval has the Euler characteristic of the set. -/
theorem HasEulerChar.prod_Icc {χ : ℤ} (h : HasEulerChar A χ) :
    HasEulerChar ↥(A ×ˢ Icc (0 : ℝ) 1) χ :=
  have : ContractibleSpace ↥(Icc (0 : ℝ) 1) :=
    (convex_Icc 0 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  (h.prod_contractible (Y := ↥(Icc (0 : ℝ) 1))).of_homeomorph (Homeomorph.Set.prod _ _).symm

end Split

namespace LinkCobordism

variable {L₀ L₁ M₀ M₁ : Link} {S : LinkCobordism L₀ L₁} {T : LinkCobordism M₀ M₁} {c : ℝ × ℝ}
  {r : ℝ} {k : ℕ} {e : Fin k → PictureEnd}

/-- Supported cobordisms that agree over a disc with transverse rim have the same Euler
characteristic. -/
theorem AgreesOver.hasEulerChar (h : S.AgreesOver T c r) (hS : S.IsSupportedOver c r)
    (hT : T.IsSupportedOver c r) (he : M₀.IsRimList c r e) {χ : ℤ}
    (hχ : HasEulerChar T.carrier χ) : HasEulerChar S.carrier χ := by
  obtain ⟨a, ⟨ha₀, ha⟩, hTa⟩ := hT
  obtain ⟨a', ⟨ha₀', ha'⟩, hSa⟩ := hS
  obtain ⟨ρ, ⟨hρ, hρr⟩, hband⟩ :=
    he.exists_hasEulerChar_band (ha₀.le.trans (le_max_left a a')) (max_lt ha ha')
  have hρ₀ : 0 ≤ ρ := (ha₀.le.trans (le_max_left a a')).trans hρ.le
  -- the two open parts of space and of space-time
  set U' := cylinderOver (openRoundDisc c r)
  set V' := cylinderOver (roundDisc c ρ)ᶜ
  set B' := cylinderOver (openRoundDisc c r \ roundDisc c ρ)
  have hU' : IsOpen U' := (isOpen_openRoundDisc c r).preimage (by fun_prop)
  have hV' : IsOpen V' := (isCompact_roundDisc c ρ).isClosed.isOpen_compl.preimage (by fun_prop)
  have hB : U' ∩ V' = B' := rfl
  have hcov : ∀ x, x ∈ U' ∪ V' := fun x => by
    by_cases hx : (x 0, x 1) ∈ roundDisc c ρ
    · exact Or.inl (roundDisc_subset_openRoundDisc_of_lt c hρ₀ hρr hx)
    · exact Or.inr hx
  set U : Set SpaceTime := Prod.fst ⁻¹' U'
  set V : Set SpaceTime := Prod.fst ⁻¹' V'
  have hU : IsOpen U := hU'.preimage continuous_fst
  have hV : IsOpen V := hV'.preimage continuous_fst
  have hag : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∈ roundDisc c r →
      (x ∈ L₀.image ↔ x ∈ M₀.image) := fun x hx => (Set.ext_iff.1 S.slice_zero.1 x).symm.trans
    ((h.mem_iff (x, 0) hx).trans (Set.ext_iff.1 T.slice_zero.1 x))
  have hin : L₀.image ∩ U' = M₀.image ∩ U' :=
    Set.ext fun x => and_congr_left fun hx => hag x (le_of_lt (α := ℝ) hx)
  have hmid : L₀.image ∩ B' = M₀.image ∩ B' :=
    Set.ext fun x => and_congr_left fun hx => hag x (le_of_lt (α := ℝ) hx.1)
  have hout : ∀ {K₀ K₁ : Link} {R : LinkCobordism K₀ K₁} {q : ℝ}, 0 ≤ q → q ≤ ρ →
      (∀ p : SpaceTime, shadowPoint p ∉ openRoundDisc c q →
        (p ∈ R.carrier ↔ p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 ∈ K₀.image)) →
      ∀ {W : Set (EuclideanSpace ℝ (Fin 3))}, W ⊆ V' →
        R.carrier ∩ Prod.fst ⁻¹' W = (K₀.image ∩ W) ×ˢ Icc (0 : ℝ) 1 := by
    intro K₀ K₁ R q hq hqρ hR W hW
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    by_cases hp : p.1 ∈ W
    · rw [hR p fun hm => hW hp (le_of_lt (α := ℝ) (openRoundDisc_mono c hq hqρ hm))]
      tauto
    · tauto
  have hTB : T.carrier ∩ (U ∩ V) = (M₀.image ∩ B') ×ˢ Icc (0 : ℝ) 1 :=
    hout ha₀.le ((le_max_left a a').trans hρ.le) hTa (W := U' ∩ V') inter_subset_right
  have hSB : S.carrier ∩ (U ∩ V) = (M₀.image ∩ B') ×ˢ Icc (0 : ℝ) 1 :=
    hmid ▸ hout ha₀'.le ((le_max_right a a').trans hρ.le) hSa (W := U' ∩ V') inter_subset_right
  -- the cobordism over the disc
  obtain ⟨u, v, hu, hv, hTsum⟩ := hχ.exists_split hU hV (fun p _ => hcov p.1)
    (hTB ▸ hband.prod_Icc)
  have hin' : S.carrier ∩ U = T.carrier ∩ U :=
    Set.ext fun p => and_congr_left fun hp => h.mem_iff p (le_of_lt (α := ℝ) hp)
  -- the outsides of the two first links
  obtain ⟨w, m, hw, hm, hMsum⟩ := M₀.hasEulerChar_image.exists_split hU' hV' (fun x _ => hcov x)
    (hB ▸ hband)
  obtain ⟨w', l, hw', hl, hLsum⟩ := L₀.hasEulerChar_image.exists_split hU' hV' (fun x _ => hcov x)
    (c := k) (hB ▸ hmid ▸ hband)
  obtain rfl : w' = w := hw'.unique (hin ▸ hw)
  have hv' : HasEulerChar ↥(T.carrier ∩ V) m := by
    rw [hout ha₀.le ((le_max_left a a').trans hρ.le) hTa subset_rfl]
    exact hm.prod_Icc
  obtain rfl : v = m := hv.unique hv'
  have hSV : HasEulerChar ↥(S.carrier ∩ V) l := by
    rw [hout ha₀'.le ((le_max_right a a').trans hρ.le) hSa subset_rfl]
    exact hl.prod_Icc
  rw [show χ = u + l - k by linarith]
  exact HasEulerChar.of_split hU hV (fun p _ => hcov p.1) (hin' ▸ hu) hSV (hSB ▸ hband.prod_Icc)

/-- The same, for the Euler characteristic as a number. -/
theorem AgreesOver.eulerCharacteristic_eq (h : S.AgreesOver T c r) (hS : S.IsSupportedOver c r)
    (hT : T.IsSupportedOver c r) (he : M₀.IsRimList c r e) {χ : ℤ}
    (hχ : HasEulerChar T.carrier χ) :
    eulerCharacteristic S.carrier = eulerCharacteristic T.carrier :=
  (h.hasEulerChar hS hT he hχ).eulerCharacteristic_eq.trans hχ.eulerCharacteristic_eq.symm

end LinkCobordism

end Canon

end
