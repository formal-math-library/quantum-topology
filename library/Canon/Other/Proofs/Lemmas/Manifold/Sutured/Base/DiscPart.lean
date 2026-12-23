import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.CompetitorEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Pushed

/-!
# A taut piece has no disc among the parts of its edge

Let a disc in one part of the edge have its rim in the sutures and its inside off them. The disc
pushed in and the other part with the disc added, pushed in further, are a competitor whose Euler
characteristic is greater by two than that of the other part, unless a component is a sphere.

## Main results

* `Canon.Sutured.Piece.IsTaut.not_sphereFree_union_disc`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N}

/-- The disc and the other part of the edge of a taut piece have a sphere component between
them, if the disc lies in one part with rim in the sutures and inside off them. -/
theorem IsTaut.not_sphereFree_union_disc (hP : P.IsTaut) (hN : IsOrientableManifold 3 N) {a : ℝ}
    (ha : |a| = 1) {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1))
    (hi : InjOn f (closedBall 0 1)) (hfE : MapsTo f (closedBall 0 1) P.edge)
    (hrim : MapsTo f (sphere 0 1) P.sutures)
    (hin : ∀ z ∈ ball (0 : ℂ) 1, 0 < a * P.sign (f z))
    (hR : SphereFree {x | P.height x = 0 ∧ a * P.sign x ≤ 0})
    (hK : SphereFree (f '' closedBall 0 1)) :
    ¬ SphereFree ({x | P.height x = 0 ∧ a * P.sign x ≤ 0} ∪ f '' closedBall 0 1) := fun hRK => by
  have ha' : a = 1 ∨ a = -1 := (abs_eq zero_le_one).1 ha
  set K := f '' closedBall (0 : ℂ) 1
  have hKc : IsCompact K := (isCompact_closedBall 0 1).image_of_continuousOn hf
  have hKR : K ⊆ {x | P.height x = 0 ∧ 0 ≤ a * P.sign x} := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hfE hz, ?_⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact (hin z (mem_ball_zero_iff.2 h)).le
    · rw [(hrim (mem_sphere_zero_iff_norm.2 h)).2, mul_zero]
  obtain ⟨W, hW, hKW, hWK⟩ := P.exists_nhds_part_subset_disc ha hf hi hfE hrim hin
  have hRc : IsClosed {x | P.height x = 0 ∧ 0 ≤ a * P.sign x} :=
    (isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul P.continuous_sign))
  have hKo : IsClosed ({x | P.height x = 0 ∧ 0 ≤ a * P.sign x} \ K) := by
    rw [show {x | P.height x = 0 ∧ 0 ≤ a * P.sign x} \ K =
      {x | P.height x = 0 ∧ 0 ≤ a * P.sign x} ∩ Wᶜ from Set.ext fun x =>
        ⟨fun h => ⟨h.1, fun hx => h.2 (hWK x hx h.1.1 h.1.2)⟩,
          fun h => ⟨h.1, fun hx => h.2 (hKW hx)⟩⟩]
    exact hRc.inter hW.isClosed_compl
  set R := {x | P.height x = 0 ∧ a * P.sign x ≤ 0}
  obtain ⟨g, Z₁, Z₂, hg, hZ₁, hZ₂, hd, hZ, ⟨e₁⟩, ⟨e₂⟩⟩ := P.exists_isCompetitor_swap ha
    hKc.isClosed hKR hKo hK hRK
  obtain ⟨gR, hgR, ⟨eR⟩⟩ := P.exists_isCompetitor_part ha rfl hR
  obtain ⟨b, hb⟩ := hgR.exists_hasEulerChar hN
  obtain ⟨w, hw⟩ := hg.exists_hasEulerChar hN
  have hRb : HasEulerChar R b := hb.of_homeomorph eR
  -- the disc adds one to the other part
  let A : Set N := R ∪ K
  let fA : closedBall (0 : ℂ) 1 → A := fun z => ⟨f z, Or.inr (mem_image_of_mem f z.2)⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hfA : IsClosedEmbedding fA :=
    (hf.domRestrict.subtype_mk _).isClosedEmbedding fun z w h =>
      Subtype.ext (hi z.2 w.2 (congrArg Subtype.val h))
  have hRA : HasEulerChar ↥(Subtype.val ⁻¹' R : Set A) b := hRb.of_homeomorph
    { toFun := fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hJ : ∀ z, fA z ∈ (Subtype.val ⁻¹' R : Set A) ↔
      ∃ p ∈ (univ : Set (sphere (0 : ℂ) 1)), (p : ℂ) = z := fun z => by
    refine ⟨fun h => ?_, ?_⟩
    · rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz
      · exact absurd (hin z (mem_ball_zero_iff.2 hz)) (not_lt.2 h.2)
      · exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, trivial, rfl⟩
    · rintro ⟨p, -, hp⟩
      refine ⟨hfE z.2, ?_⟩
      show a * P.sign (f z) ≤ 0
      rw [(hrim (hp ▸ p.2)).2, mul_zero]
  have hAb : HasEulerChar A (b + 1 - 0) :=
    HasEulerChar.of_disc (((isClosed_eq P.continuous_height continuous_const).inter
        (isClosed_le (continuous_const.mul P.continuous_sign) continuous_const)).preimage
      continuous_subtype_val) hfA
      (eq_univ_of_forall fun x => x.2.imp id fun ⟨z, hz, he⟩ => ⟨⟨z, hz⟩, Subtype.ext he⟩)
      isOpen_univ hJ subset_rfl ⟨Prod.snd, continuous_snd⟩ (fun _ => rfl) (fun _ => trivial)
      (fun _ _ _ => rfl) hRA
      (hasEulerChar_circle.of_homeomorph (Homeomorph.Set.univ _).symm)
  have h₁ : eulerCharacteristic ↥Z₁ = 1 := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    let eK : closedBall (0 : ℂ) 1 ≃ₜ K := Continuous.homeoOfEquivCompactToT2
      (f := (hi.bijOn_image).equiv f) (hf.domRestrict.subtype_mk fun z => mem_image_of_mem f z.2)
    exact ((hasEulerChar_of_contractible.of_homeomorph eK).of_homeomorph
      e₁.symm).eulerCharacteristic_eq
  have h₂ : eulerCharacteristic ↥Z₂ = b + 1 := by
    rw [(hAb.of_homeomorph e₂.symm).eulerCharacteristic_eq, sub_zero]
  have hsum := sum_eulerCharacteristic_of_isClosed (C := fun i : Bool => cond i Z₁ Z₂)
    (fun i => by cases i; exacts [hZ₂, hZ₁])
    (fun i j hij => by
      cases i <;> cases j
      exacts [absurd rfl hij, hd.symm, hd, absurd rfl hij])
    (union_eq_iUnion.symm.trans hZ) hw
  simp only [Fintype.sum_bool, cond_true, cond_false, h₁, h₂] at hsum
  have hle := hP.chi_le g hg
  rw [show eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) = w from hw.eulerCharacteristic_eq] at hle
  have hRp : eulerCharacteristic P.rPlus = b := by
    rcases ha' with rfl | rfl
    · rw [hP.balanced, ← hRb.eulerCharacteristic_eq,
        show P.rMinus = R from Set.ext fun x => by simp [R, rMinus]]
    · rw [← hRb.eulerCharacteristic_eq,
        show P.rPlus = R from Set.ext fun x => by simp [R, rPlus]]
  omega

end Canon.Sutured.Piece

end
