import Canon.Bordism.Ends
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Port.Topology.Shrinking
import Canon.Lemmas.Topology.Isotopy
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Correcting a homeomorphism in a collar

An isotopy of the outgoing end of a bordism, run down in the collar, gives a homeomorphism of the
bordism which is the isotopy's end on the outgoing end and the identity off the collar.  So a
homeomorphism of bordisms which extends one map of the outgoing ends gives one extending any
isotopic map.

## Main results

* `SimplyConnectedFour.exists_homeomorph_outEnd`: the homeomorphism of one bordism.
* `SimplyConnectedFour.exists_homeomorph_of_isotopicB`: the correction.
-/

open Set Function Topology unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {m : ℕ} {A A' B B' : BordismB.ClosedOrientedManifold m}

/-- A homeomorphism of the outgoing end isotopic to the identity extends over the bordism by a
homeomorphism which is the identity off the outgoing collar. -/
theorem exists_homeomorph_outEnd (W : BordismB A B) {g : B.carrier ≃ₜ B.carrier}
    (hg : g.IsotopicB (Homeomorph.refl B.carrier)) :
    ∃ G : W.carrier ≃ₜ W.carrier, (∀ b, G (W.outEnd b) = W.outEnd (g b)) ∧
      ∀ y ∉ range W.outCollar, G y = y := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopic_iff.1 hg
  -- the isotopy as a homeomorphism over the interval
  have hb : Bijective fun p : I × B.carrier => (p.1, F p) := by
    refine ⟨fun p q hpq => ?_, fun p => ?_⟩
    · obtain ⟨t, x⟩ := p
      obtain ⟨s, y⟩ := q
      obtain ⟨rfl, hpq⟩ := Prod.ext_iff.1 hpq
      exact congrArg (Prod.mk t) ((hF t).injective hpq)
    · obtain ⟨x, hx⟩ := (hF p.1).surjective p.2
      exact ⟨(p.1, x), Prod.ext rfl hx⟩
  let Φ : I × B.carrier ≃ₜ I × B.carrier := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hb) (by show Continuous fun p : I × B.carrier => (p.1, F p); fun_prop)
  have hΦ : ∀ p, Φ p = (p.1, F p) := fun _ => rfl
  have hΦ' : ∀ t x, (Φ.symm (t, x)).1 = t ∧ F (t, (Φ.symm (t, x)).2) = x := fun t x => by
    have h := (hΦ (Φ.symm (t, x))).symm.trans (Φ.apply_symm_apply (t, x))
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    exact ⟨e1, by rw [show (t, (Φ.symm (t, x)).2) = Φ.symm (t, x) from Prod.ext e1.symm rfl]
                  exact e2⟩
  let κ : EuclideanHalfSpace 1 → I := fun r => projIcc 0 1 zero_le_one (r.1 0)
  have hκ : Continuous κ := continuous_projIcc.comp
    ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
  let g' : EuclideanHalfSpace 1 × B.carrier ≃ₜ EuclideanHalfSpace 1 × B.carrier :=
    { toFun := fun p => (p.1, F (κ p.1, p.2))
      invFun := fun p => (p.1, (Φ.symm (κ p.1, p.2)).2)
      left_inv := fun p => Prod.ext rfl ((hF (κ p.1)).injective (hΦ' _ _).2)
      right_inv := fun p => Prod.ext rfl (hΦ' _ _).2
      continuous_toFun := continuous_fst.prodMk
        (F.continuous.comp ((hκ.comp continuous_fst).prodMk continuous_snd))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.comp
        (Φ.symm.continuous.comp ((hκ.comp continuous_fst).prodMk continuous_snd))) }
  set K : Set (EuclideanHalfSpace 1 × B.carrier) :=
    (Manifold.halfLineMk '' Icc 0 1) ×ˢ univ
  have hK : IsCompact K :=
    (isCompact_Icc.image Manifold.continuous_halfLineMk).prod isCompact_univ
  have hfix : ∀ p ∉ K, g' p = p := fun p hp => by
    have h : 1 ≤ p.1.1 0 := le_of_not_gt fun hlt => hp ⟨⟨Manifold.halfLineCoord p.1,
      ⟨Manifold.halfLineCoord_nonneg _, le_of_lt hlt⟩, Manifold.halfLineMk_coord _⟩, mem_univ _⟩
    show (p.1, F (κ p.1, p.2)) = p
    rw [show κ p.1 = 1 from projIcc_of_right_le zero_le_one h, h1]
    rfl
  obtain ⟨G, hG, hGout⟩ := Port.exists_homeomorph_extend
    (W.isLocalDiffeomorph_outCollar.isLocalHomeomorph.isOpenEmbedding_of_injective
      W.injective_outCollar) g' hK hfix
  refine ⟨G, fun b => ?_, fun y hy => hGout y fun hc => hy (image_subset_range _ _ hc)⟩
  show G (W.outCollar (Manifold.halfLineMk 0, b)) = W.outCollar (Manifold.halfLineMk 0, g b)
  rw [hG]
  show W.outCollar (_, F (κ (Manifold.halfLineMk 0), b)) = _
  rw [show κ (Manifold.halfLineMk 0) = 0 from projIcc_of_le_left zero_le_one
    (le_of_eq (Manifold.halfLineCoord_mk_of_nonneg le_rfl)), h0]

/-- **Correcting in a collar.**  A homeomorphism of bordisms which is `h₂` on the outgoing ends
gives, for each `h` isotopic to `h₂`, one which is `h` there and unchanged on the incoming
ends. -/
theorem exists_homeomorph_of_isotopicB {W : BordismB A B} {W' : BordismB A' B'}
    {h₂ h : B.carrier ≃ₜ B'.carrier} (f : W.carrier ≃ₜ W'.carrier)
    (hf : ∀ b, f (W.outEnd b) = W'.outEnd (h₂ b)) (hiso : h₂.IsotopicB h) :
    ∃ f' : W.carrier ≃ₜ W'.carrier, (∀ b, f' (W.outEnd b) = W'.outEnd (h b)) ∧
      ∀ y, f y ∉ range W'.outCollar → f' y = f y := by
  have hg : (h₂.symm.trans h).IsotopicB (Homeomorph.refl B'.carrier) := by
    have := (Homeomorph.IsotopicB.refl h₂.symm).trans_homeomorph hiso.symm
    rwa [Homeomorph.symm_trans_self] at this
  obtain ⟨G, hG, hGout⟩ := exists_homeomorph_outEnd W' hg
  refine ⟨f.trans G, fun b => ?_, fun y hy => hGout _ hy⟩
  rw [Homeomorph.trans_apply, hf, hG, Homeomorph.trans_apply, h₂.symm_apply_apply]

end SimplyConnectedFour
