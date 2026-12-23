/-
Automorphisms of fundamental groups that invert four generators.
-/
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.HalfTurnGenerators
import Canon.Lemmas.Surface.PunctureMarking

/-!
# Automorphisms that invert four generators

An endomorphism `θ` of a group inverts a system when, up to one conjugation, it inverts four
generators `b₁, …, b₄` with `b₁ b₂ b₃ b₄ = b₄ b₃ b₂ b₁`.  A homeomorphism inverts a system at a
point when the automorphisms it gives there do.  This does not depend on the point, is kept
under homotopy and conjugation, and holds for the half turn in genus two.

## Main results

* `QuantisationTheory.HyperellipticKernel.invertsSystemAt_of_semiconj`: conjugation and change of
  point.
* `QuantisationTheory.HyperellipticKernel.invertsSystemAt_of_homotopy`: homotopy.
* `QuantisationTheory.HyperellipticKernel.invertsSystemAt_standardRot`: the half turn.
-/

open Topology

noncomputable section

namespace QuantisationTheory.HyperellipticKernel

/-- Up to one conjugation `θ` inverts four generators whose product equals that in the reversed
order. -/
def InvertsSystem {π : Type*} [Group π] (θ : π →* π) : Prop :=
  ∃ c b₁ b₂ b₃ b₄ : π, Subgroup.closure {b₁, b₂, b₃, b₄} = ⊤ ∧
    b₁ * b₂ * b₃ * b₄ = b₄ * b₃ * b₂ * b₁ ∧
      ∀ b ∈ ({b₁, b₂, b₃, b₄} : Set π), θ b = c * b⁻¹ * c⁻¹

/-- An endomorphism carried by a surjection keeps inverting a system. -/
theorem InvertsSystem.map {π π' : Type*} [Group π] [Group π'] {θ : π →* π} {θ' : π' →* π'}
    (h : InvertsSystem θ) (e : π →* π') (he : Function.Surjective e) (d : π')
    (hθ : ∀ x, θ' (e x) = d * e (θ x) * d⁻¹) : InvertsSystem θ' := by
  obtain ⟨c, b₁, b₂, b₃, b₄, htop, hrel, hinv⟩ := h
  refine ⟨d * e c, e b₁, e b₂, e b₃, e b₄, ?_, by simpa only [← map_mul] using congrArg e hrel,
    ?_⟩
  · have h := congrArg (Subgroup.map e) htop
    rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective e he] at h
    simpa [Set.image_insert_eq] using h
  · intro b hb
    obtain ⟨b', hb', rfl⟩ : ∃ b' ∈ ({b₁, b₂, b₃, b₄} : Set π), e b' = b := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl
      exacts [⟨b₁, by simp, rfl⟩, ⟨b₂, by simp, rfl⟩, ⟨b₃, by simp, rfl⟩, ⟨b₄, by simp, rfl⟩]
    rw [hθ, hinv b' hb', map_mul, map_mul, map_inv, map_inv, mul_inv_rev]
    group

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homeomorphism `f` inverts a system at `x`, along every path from `f x` to `x`. -/
def InvertsSystemAt (f : X ≃ₜ X) (x : X) : Prop :=
  ∀ γ : Path (f x) x, InvertsSystem (f.mulAutFundamentalGroup γ).toMonoidHom

/-- One path is enough. -/
theorem invertsSystemAt_of_path (f : X ≃ₜ X) {x : X} (γ : Path (f x) x)
    (h : InvertsSystem (f.mulAutFundamentalGroup γ).toMonoidHom) : InvertsSystemAt f x := fun γ' =>
  h.map (MonoidHom.id _) Function.surjective_id
    (FundamentalGroup.Concat.mk (γ'.symm.trans γ)) fun y =>
      DFunLike.congr_fun (f.mulAutFundamentalGroup_change_path γ' γ) y

/-- Homotopic homeomorphisms invert systems at the same points. -/
theorem invertsSystemAt_of_homotopy {f g : X ≃ₜ X}
    (H : ContinuousMap.Homotopy (f : C(X, X)) (g : C(X, X))) {x : X} (δ : Path (g x) x)
    (h : InvertsSystemAt g x) : InvertsSystemAt f x := by
  refine invertsSystemAt_of_path f ((H.evalAt x).trans δ) ?_
  rw [Homeomorph.mulAutFundamentalGroup_of_homotopy H δ]
  exact h δ

/-- A homeomorphism that intertwines `f` with `g` and a path carry a system inverted by `f` to
one inverted by `g`. -/
theorem invertsSystemAt_of_semiconj (Φ : X ≃ₜ Y) {f : X ≃ₜ X} {g : Y ≃ₜ Y}
    (hg : ∀ x, g (Φ x) = Φ (f x)) {x : X} {y : Y} (δ : Path (Φ x) y) (γ : Path (f x) x)
    (h : InvertsSystemAt f x) : InvertsSystemAt g y := by
  let γ' : Path (g y) y :=
    (δ.map g.continuous).symm.trans (((γ.map Φ.continuous).cast (hg x) rfl).trans δ)
  refine invertsSystemAt_of_path g γ' ?_
  let e : FundamentalGroup.Concat X x →* FundamentalGroup.Concat Y y :=
    (FundamentalGroup.Concat.basepointChange δ).toMonoidHom.comp
      (FundamentalGroup.Concat.map (Φ : C(X, Y)) rfl)
  have he : ∀ a : Path x x, e (FundamentalGroup.Concat.mk a) =
      FundamentalGroup.Concat.mk (δ.symm.trans ((a.map Φ.continuous).trans δ)) := fun a => by
    change FundamentalGroup.Concat.basepointChange δ
      (FundamentalGroup.Concat.map (Φ : C(X, Y)) rfl (FundamentalGroup.Concat.mk a)) = _
    rw [Surface.PunctureMarking.concatMap_mk]
    rfl
  have hsurj : Function.Surjective e := by
    refine (FundamentalGroup.Concat.basepointChange δ).surjective.comp fun z => ?_
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath z.unop)
    obtain rfl : FundamentalGroup.Concat.mk a = z := by
      rw [FundamentalGroup.Concat.mk, ha]
      rfl
    refine ⟨FundamentalGroup.Concat.mk ((a.map Φ.symm.continuous).cast
      (Φ.symm_apply_apply x).symm (Φ.symm_apply_apply x).symm), ?_⟩
    rw [Surface.PunctureMarking.concatMap_mk]
    refine congrArg FundamentalGroup.Concat.mk ?_
    ext t
    simp
  refine (h γ).map e hsurj 1 fun z => ?_
  obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath z.unop)
  obtain rfl : FundamentalGroup.Concat.mk a = z := by
    rw [FundamentalGroup.Concat.mk, ha]
    rfl
  rw [one_mul, inv_one, mul_one, he]
  change g.mulAutFundamentalGroup γ' _ = e (f.mulAutFundamentalGroup γ _)
  rw [Homeomorph.mulAutFundamentalGroup_concatMk, Homeomorph.mulAutFundamentalGroup_concatMk, he]
  refine Homeomorph.concatMk_eq_concatMk ?_
  have hΦ : (a.map Φ.continuous).map g.continuous =
      ((a.map f.continuous).map Φ.continuous).cast (hg x) (hg x) := by
    ext t
    exact hg (a t)
  have key : ∀ {p p' : Y} (hp : p = p') (A : Path p' p') (G : Path p' (Φ x))
      (D : Path p (g y)),
      Path.Homotopic.Quotient.mk ((D.symm.trans ((G.cast hp rfl).trans δ)).symm.trans
          ((D.symm.trans ((A.cast hp hp).trans D)).trans
            (D.symm.trans ((G.cast hp rfl).trans δ)))) =
        Path.Homotopic.Quotient.mk (δ.symm.trans ((G.symm.trans (A.trans G)).trans δ)) := by
    rintro p p' rfl A G D
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm_trans]
  simp only [Path.map_trans, ← Path.map_symm, hΦ]
  simp only [Path.map_symm]
  exact key (hg x) _ _ _

/-- The half turn of the standard surface of genus two inverts a system at `(-1, 0, 0)`. -/
theorem invertsSystemAt_standardRot :
    InvertsSystemAt (Surface.Hyperelliptic.standardRot 2) basePoint := by
  refine invertsSystemAt_of_path _ ((Path.refl basePoint).cast standardRot_basePoint rfl) ?_
  obtain ⟨b₁, b₂, b₃, b₄, htop, hrel, hinv⟩ := exists_generators_inverted_by_halfTurn
  refine ⟨1, b₁, b₂, b₃, b₄, htop, hrel, fun b hb => ?_⟩
  rw [one_mul, inv_one, mul_one, ← hinv b hb]
  obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath b.unop)
  obtain rfl : FundamentalGroup.Concat.mk a = b := by
    rw [FundamentalGroup.Concat.mk, ha]
    rfl
  change (Surface.Hyperelliptic.standardRot 2).mulAutFundamentalGroup _ _ = _
  rw [Homeomorph.mulAutFundamentalGroup_concatMk, Surface.PunctureMarking.concatMap_mk]
  refine Homeomorph.concatMk_eq_concatMk ?_
  have key : ∀ {p q : Surface.standard 2} (hp : p = q) (A : Path p p),
      Path.Homotopic.Quotient.mk (((Path.refl q).cast hp rfl).symm.trans
        (A.trans ((Path.refl q).cast hp rfl))) =
        Path.Homotopic.Quotient.mk (A.cast hp.symm hp.symm) := by
    rintro p q rfl A
    simp [Path.Homotopic.Quotient.mk_trans]
  exact key standardRot_basePoint _

end QuantisationTheory.HyperellipticKernel

end
