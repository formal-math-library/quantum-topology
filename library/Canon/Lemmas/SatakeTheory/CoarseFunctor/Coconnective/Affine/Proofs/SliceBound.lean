import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.FibreBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SliceDimension

/-!
# Chart bounds on slices over a chart

Let `F : W ⟶ V` and `T : W ⟶ Y` be maps of prestacks in groupoids, `T` with fibres of bounded
dimension, and `t` a point of `V` of finite type that has smooth coproducts with all points.  If any
two points of the slice of `F` at `t` under one point over a field come from a third one, inverse
images on this slice of crystals on `Y` have the bounds at charts of the crystals, up to a constant.

## Main results

* `SatakeTheory.exists_forall_hasChartBound_slice`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat LanglandsStatement
  LanglandsTheory
open DerivedGeometry.ClassicalPrestack (dmodPullback elementsProj)
open LanglandsSpectral (sliceTotal)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {W V Y : ClassicalPrestack k}

/-- **Chart bounds on slices over a chart.** -/
theorem exists_forall_hasChartBound_slice (hY : HasIsomorphismAlgebras Y)
    (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {t : V.obj} [Algebra.FiniteType k (V.p.obj t)]
    (ht : ∀ q : V.obj, ∃ (c : V.obj) (m : q ⟶ c) (n : t ⟶ c), (V.p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : V.obj} (f : q ⟶ y) (g : t ⟶ y), ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g)
    (T : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) {r : ℕ}
    (hT : ∀ (b : Y.obj) (w : W.obj), IsDomain (Y.p.obj b) → Algebra.FiniteType k (Y.p.obj b) →
      IsField (W.p.obj w) → Nonempty (b ⟶ T.obj w) → ∃ w' : W.obj,
        Algebra.FiniteType k (W.p.obj w') ∧
          ringKrullDim (W.p.obj w') ≤ ringKrullDim (Y.p.obj b) + r ∧ Nonempty (w' ⟶ w))
    (hF : ∀ {a b z : (sliceTotal F t).obj} (φ : a ⟶ z) (χ : b ⟶ z),
      IsDomain ((sliceTotal F t).p.obj a) → Algebra.FiniteType k ((sliceTotal F t).p.obj a) →
      IsDomain ((sliceTotal F t).p.obj b) → Algebra.FiniteType k ((sliceTotal F t).p.obj b) →
      IsField ((sliceTotal F t).p.obj z) → Function.Injective ((sliceTotal F t).p.map φ).hom →
      Function.Injective ((sliceTotal F t).p.map χ).hom →
        ∃ (c : (sliceTotal F t).obj) (i : c ⟶ a) (j : c ⟶ b),
          Algebra.FiniteType k ((sliceTotal F t).p.obj c) ∧ i ≫ φ = j ≫ χ) :
    ∃ d : ℕ, ∀ (s : ℤ) (K : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌), HasChartBound Y s K →
      HasChartBound (sliceTotal F t) (s + d)
        ((dmodPullback ((elementsProj W _).comp T)).app _ K) := by
  obtain ⟨d, hd⟩ := exists_slicePoint F ht
  refine ⟨r + d, fun s K hK => hK.pullback_of_dimension hY
    fun a z φ b hda hfta hfin hz hφ hdb hftb hb => ?_⟩
  obtain ⟨w, hw, hle, ⟨μ⟩⟩ := hT b z.1 hdb hftb hz hb
  obtain ⟨p, hp, hle', ⟨χ⟩⟩ := hd w z hw μ
  obtain ⟨p', m, χ', hm, hχ', -⟩ := exists_image_factor χ
  let _ : Field ((sliceTotal F t).p.obj z) := hz.toField
  have : Algebra.FiniteType k ((sliceTotal F t).p.obj p) := hp
  have hp' : Algebra.FiniteType k ((sliceTotal F t).p.obj p') := this.of_surjective _ hm
  obtain ⟨c, i, j, hc, h⟩ := hF φ χ' hda hfta (hχ'.isDomain _) hp' hz hφ hχ'
  calc ringKrullDim ((sliceTotal F t).p.obj a) ≤ ringKrullDim ((sliceTotal F t).p.obj p') :=
        ringKrullDim_le_of_common_source hfin hz φ hφ χ' i j h
    _ ≤ ringKrullDim (W.p.obj p.1) := ringKrullDim_le_of_surjective _ hm
    _ ≤ ringKrullDim (W.p.obj w) + d := hle'
    _ ≤ ringKrullDim (Y.p.obj b) + r + d := add_le_add_left hle _
    _ = ringKrullDim (Y.p.obj b) + (r + d : ℕ) := by rw [add_assoc, Nat.cast_add]

end SatakeTheory

end
