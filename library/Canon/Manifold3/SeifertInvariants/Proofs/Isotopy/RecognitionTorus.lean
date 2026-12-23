/-
The excluded symbol over the torus.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.GlobalSection
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Surface.TorusType
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold3.Models.Standard
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Cases

/-!
# Recognition of the symbol over the torus with no pair and Euler number zero

The product fibration of the 3-torus has a section over the whole torus, so every fibration with
that symbol is equivalent to it.

## Main results

* `Manifold3.SeifertFibration.HasInvariants.nonempty_homeomorph_threeTorus`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol}

/-- **The symbol over the torus.** With no pair and Euler number zero the manifold is the
3-torus. -/
theorem HasInvariants.nonempty_homeomorph_threeTorus (h : S.HasInvariants o I)
    (ho : I.orientableBase = true) (hg : I.genus = 1) (hc : Multiset.card I.pairs = 0)
    (he : I.eulerSum = 0) : Nonempty (M ≃ₜ Circle × Circle × Circle) := by
  have hp : I.pairs = 0 := Multiset.card_eq_zero.1 hc
  have hb : I.b = 0 := by simpa [SeifertSymbol.eulerSum, hp] using he
  have hB : Surface.IsOfType (Quotient S.fibres) 1 0 0 := by simpa [ho, hg] using h.1
  let e : Manifold.OverEuclidean 3 ThreeTorus ≃ₜ (Circle × Circle) × Circle :=
    (Manifold.OverEuclidean.diffeomorph 3 ThreeTorus ∞).symm.toHomeomorph.trans ThreeTorus.toProd
  have : T2Space (Manifold.OverEuclidean 3 ThreeTorus) := e.isEmbedding.t2Space
  let S' := (SeifertFibration.prodCircle hasDiscNhds_circle_prod_circle
    isOrientableManifold_torus3).map e.symm
  have hrel : ∀ x y, S'.fibres x y ↔ (e x).1 = (e y).1 := fun _ _ => Iff.rfl
  let sec : Circle × Circle → Manifold.OverEuclidean 3 ThreeTorus := fun b => e.symm (b, 1)
  have hsec : Continuous sec := e.symm.continuous.comp (Continuous.prodMk_left 1)
  let g : Quotient S'.fibres ≃ₜ Circle × Circle :=
    { toFun := Quotient.lift (fun x => (e x).1) fun x y hxy => (hrel x y).1 hxy
      invFun := fun b => S'.fibreMk (sec b)
      left_inv := Quotient.ind fun x => S'.fibreMk_eq_iff.2 ((hrel _ _).2 (by simp [sec]))
      right_inv := fun b => by simp [sec, fibreMk]
      continuous_toFun := (continuous_fst.comp e.continuous).quotient_lift _
      continuous_invFun := S'.continuous_fibreMk.comp hsec }
  obtain ⟨f₀⟩ := Surface.nonempty_homeomorph_of_isOfType hB Surface.isOfType_torus
  obtain ⟨k, -, -⟩ := h.exists_homeomorph_of_section hp hb
    (Manifold.OverEuclidean.orientation 3 ThreeTorus.orientation) (f₀.trans g.symm)
    (s' := sec ∘ g) ⟨finite_empty, (hsec.comp g.continuous).continuousOn,
      fun b _ => g.symm_apply_apply b⟩
  exact ⟨k.trans (e.trans (Homeomorph.prodAssoc Circle Circle Circle))⟩

end Manifold3.SeifertFibration
