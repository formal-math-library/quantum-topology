import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PowerCharts

/-!
# Products of affine opens in the powers of a scheme

The points of a power of a scheme with entries in given affine opens are an affine open.

## Main results

* `AlgebraicGeometry.isAffine_of_isLimit_fan`: products of affine schemes over an affine one.
* `SatakeTheory.CoarseFunctor.exists_isLimit_powerOpen`: the product of the opens.
* `SatakeTheory.CoarseFunctor.isAffineOpen_powerOpen`: the affine open.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

/-- **Products of affine schemes** over an affine scheme are affine. -/
theorem AlgebraicGeometry.isAffine_of_isLimit_fan {B : Scheme.{u}} [IsAffine B] {I : Type*}
    {X : I → Over B} [∀ i, IsAffine (X i).left] {Z : Over B} {p : ∀ i, Z ⟶ X i}
    (h : IsLimit (Fan.mk Z p)) : IsAffine Z.left := by
  let D := Over.ConstructProducts.widePullbackDiagramOfDiagramOver B (Discrete.functor X)
  have : ∀ i, IsAffine (D.obj i)
    | none => ‹IsAffine B›
    | some i => inferInstanceAs (IsAffine (X i).left)
  exact Scheme.isAffine_of_isLimit _ (IsLimit.ofRightAdjoint
    (Over.ConstructProducts.conesEquiv B (Discrete.functor X)).toAdjunction h)

namespace SatakeTheory.CoarseFunctor

open BeilinsonDrinfeld

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {b : ℕ}

/-- **Points with entries in given opens** are the product of the opens. -/
theorem exists_isLimit_powerOpen (U : Fin (b + 1) → X.left.Opens) :
    ∃ p : ∀ a, openOver (powerOpen U) ⟶ openOver (U a),
      (∀ a, p a ≫ openι (U a) = openι (powerOpen U) ≫ coord (𝟙 _) ⟨a⟩) ∧
        Nonempty (IsLimit (Fan.mk _ p)) := by
  have hle a : powerOpen U ≤ (coord (𝟙 (power X _)) ⟨a⟩).left ⁻¹ᵁ U a := iInf_le _ a
  have hp a : Set.range (openι (powerOpen U) ≫ coord (𝟙 _) ⟨a⟩).left ⊆ (U a : Set X.left) := by
    rintro _ ⟨x, rfl⟩
    exact hle a x.2
  choose p hp' using fun a ↦ (openOver_lift (U a) _ (hp a)).exists
  have hq {T : Over (Spec (CommRingCat.of k))} (q : ∀ a, T ⟶ openOver (U a)) :
      ∃ f : T ⟶ openOver (powerOpen U), ∀ a, f ≫ p a = q a := by
    let t : T ⟶ power X (LanglandsTheory.RanTuples.Labels b) := tuple fun a ↦ q a.down ≫ openι _
    have ht a : t ≫ coord (𝟙 _) ⟨a⟩ = q a ≫ openι (U a) := by
      rw [← coord_comp, Category.comp_id, coord_tuple]
    obtain ⟨f, hf, -⟩ := openOver_lift (powerOpen U) t <| by
      rintro _ ⟨x, rfl⟩
      refine (Set.ext_iff.1 (TopologicalSpace.Opens.coe_iInf _) _).2 (Set.mem_iInter.2 fun a ↦ ?_)
      exact (congrArg (fun f ↦ f.left x ∈ U a) (ht a)).mpr ((q a).left x).2
    exact ⟨f, fun a ↦ openι_cancel (by rw [Category.assoc, hp', ← Category.assoc, hf, ht])⟩
  choose f hf using @hq
  refine ⟨p, hp', ⟨Fan.IsLimit.mk _ (fun s ↦ f s.proj) (fun s ↦ hf s.proj) fun s m hm ↦
    openι_cancel (power_hom_ext fun a ↦ ?_)⟩⟩
  have h' (n : s.pt ⟶ openOver (powerOpen U)) (hn : n ≫ p a.down = s.proj a.down) :
      coord (n ≫ openι (powerOpen U)) a = s.proj a.down ≫ openι (U a.down) := by
    rw [← hn, Category.assoc, hp', ← coord_comp, ← coord_comp, Category.comp_id]
  exact (h' m (hm _)).trans (h' _ (hf _ _)).symm

/-- **Points with entries in affine opens** are an affine open of the power. -/
theorem isAffineOpen_powerOpen {U : Fin (b + 1) → X.left.Opens} (hU : ∀ a, IsAffineOpen (U a)) :
    IsAffineOpen (powerOpen U) := by
  have h a : IsAffine (openOver (U a)).left := hU a
  obtain ⟨p, -, ⟨hp⟩⟩ := exists_isLimit_powerOpen U
  exact isAffine_of_isLimit_fan hp

end SatakeTheory.CoarseFunctor

end
