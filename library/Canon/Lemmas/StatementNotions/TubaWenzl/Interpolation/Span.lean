/-
Tangle diagrams span the morphisms of a quotient of the category of interpolation data.
-/
import Canon.Lemmas.KazhdanWenzl.TensorPower
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.Tangles
import Canon.Lemmas.StatementNotions.TubaWenzl.QuotientTangle

/-!
# Quotients of the category of interpolation data

Let the functions of the point act in a quotient of the category by their values at `none`.

* `StatementNotions.Interpolation.exists_iso_lpow`: the objects of the quotient are the powers of the
  generating object.
* `StatementNotions.Interpolation.span_isTangleValue`: its morphisms are combinations of tangles.
-/

namespace StatementNotions

open KazhdanWenzl TubaWenzl CategoryTheory MonoidalCategory

namespace Interpolation

attribute [local instance] fintype decidableEq

variable {D : Interpolation}

/-- The morphisms of the category are combinations of multiples of drawn families. -/
theorem span_gen (X Y : D.Cat) : Submodule.span ℂ {f : X ⟶ Y | ∃ c, ∃ hc : c ∈ D.functions,
    ∃ G, ∃ hG : D.Gen X.as Y.as G, f = homMk _ (smul_mem_hom hc hG.mem_hom)} = ⊤ := by
  refine .trans (congrArg (Submodule.span ℂ) ?_) Submodule.span_span_coe_preimage
  ext f
  exact ⟨fun ⟨c, hc, G, hG, h⟩ => ⟨c, hc, G, hG, congrArg Subtype.val h⟩,
    fun ⟨c, hc, G, hG, h⟩ => ⟨c, hc, G, hG, Subtype.ext h⟩⟩

variable (I : TensorIdeal ℂ D.Cat)

/-- The degree `n` is the `n`-th power of the generating object. -/
noncomputable def quotientLpowIso :
    ∀ n, I.quotientFunctor.obj ⟨n⟩ ≅ lpow (I.quotientFunctor.obj D.gen) n
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (quotientLpowIso n) (I.quotientFunctor.obj D.gen)

/-- Every object of the quotient is a power of the generating object. -/
theorem exists_iso_lpow (Y : I.Quotient) :
    ∃ n, Nonempty (Y ≅ lpow (I.quotientFunctor.obj D.gen) n) := by
  obtain ⟨⟨n⟩, rfl⟩ := I.quotientFunctor_obj_surjective Y
  exact ⟨n, ⟨quotientLpowIso I n⟩⟩

variable {I} {p : ExactPairing (I.quotientFunctor.obj D.gen) (I.quotientFunctor.obj D.gen)}

/-- The morphisms of the quotient are combinations of the values of tangle diagrams. -/
theorem span_isTangleValue
    (hη : p.coevaluation' = I.quotientFunctor.map D.genPairing.coevaluation')
    (hε : p.evaluation' = I.quotientFunctor.map D.genPairing.evaluation')
    (hI : ∀ {X Y : D.Cat} {c : Option D.I → ℂ} (hc : c ∈ D.functions) (f : X ⟶ Y),
      I.quotientFunctor.map (homMk _ (smul_mem_hom hc f.2) : X ⟶ Y) =
        c none • I.quotientFunctor.map f) (n m : ℕ) :
    Submodule.span ℂ {f | IsTangleValue p n m f} = ⊤ := by
  let L := (Linear.homCongr ℂ (quotientPowIso I D.gen n).symm
    (quotientPowIso I D.gen m).symm).toLinearMap ∘ₗ I.quotientFunctor.mapLinearMap ℂ
      (X := BraidRep.tensorPow D.gen n) (Y := BraidRep.tensorPow D.gen m)
  have hL : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2
    ((Linear.homCongr ℂ _ _).surjective.comp (I.quotientFunctor_map_surjective _ _))
  rw [eq_top_iff, ← hL, LinearMap.range_eq_map, ← span_gen, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨c, hc, G, hG, rfl⟩, rfl⟩
  have hG' : D.Gen n m G := by rwa [tensorPow_gen_as, tensorPow_gen_as] at hG
  have h := Submodule.smul_mem _ (c none) (Submodule.subset_span
    (isTangleValue_quotient hη hε (isTangleValue_of_gen hG' (homMk G hG.mem_hom) rfl)))
  rw [← Linear.comp_smul, ← Linear.smul_comp, ← hI hc, ← Category.assoc] at h
  exact h

end Interpolation

end StatementNotions
