import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapBasis
import Canon.Lemmas.NormalSurfaces.SeifertClass.Relators

/-!
# The relator of a closed surface

`NormalSurfaces.SeifertClass.surfaceWord` is the relator of a closed surface, orientable or not, in
the generators of a base with cone points.  In the orientable case it is the official word
`FlatConnection.surfaceWord`, the product of the commutators `[aᵢ, bᵢ]`, with renamed generators.
The official word has no non-orientable case.  There the relator is a product of squares, and it is
the class of a small circle round a point of the official surface `Surface.IsNonorientableOfGenus`.

## Main results

* `Published3.Links.SurfaceWord.surfaceWord_true`: the orientable case.
* `Published3.Links.SurfaceWord.exists_surfaceWord_false`: the non-orientable case.
-/

open Set Topology Metric NormalSurfaces.SeifertClass

namespace Published3.Links.SurfaceWord

/-- The official generators of the group of an orientable surface as generators of the base. -/
def genOf (g r : ℕ) (x : Fin g × Fin 2) : Gen true g r := Sum.inr (x.1, finTwoEquiv x.2)

/-- The renaming is injective. -/
theorem genOf_injective (g r : ℕ) : Function.Injective (genOf g r) := fun x y h => by
  have := Prod.ext_iff.1 (Sum.inr_injective h)
  exact Prod.ext this.1 (finTwoEquiv.injective this.2)

/-- **The relator of an orientable surface is the official word**, up to the names of the
generators. -/
theorem surfaceWord_true (g r : ℕ) :
    surfaceWord true g r =
      FreeGroup.map (genOf g r) (FreeGroup.mk (FlatConnection.surfaceWord g)) := by
  rw [surfaceWord, FlatConnection.surfaceWord]
  induction List.finRange g with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, ← FreeGroup.mul_mk, map_mul]
    rfl

/-- **The relator of a non-orientable surface** is, up to inversion, the class of a small circle
round the point `D 0` of the closed non-orientable surface `B` of genus `g`, when the group of the
surface less this point is identified with the free group on the generators of the base. -/
theorem exists_surfaceWord_false {g : ℕ} {B P : Type} [TopologicalSpace B] [TopologicalSpace P]
    [T2Space B] (hB : Surface.IsNonorientableOfGenus B g) (hplanar : ∀ x : B, Surface.IsPlanarAt x)
    {ι : P → B} (hι : IsEmbedding ι) {D : EuclideanSpace ℝ (Fin 2) → B} (hD : IsOpenEmbedding D)
    (hιr : range ι = {D 0}ᶜ) (x : P) :
    ∃ (ψ : FundamentalGroup P x ≃* FreeGroup (Gen false g 0)) (ε : ℤˣ),
      ∀ c : C(Circle, P), (∀ z, ι (c z) = D (Surface.circlePlane z)) →
        FundamentalGroup.RepresentsLoop (ψ.symm (surfaceWord false g 0 ^ (ε : ℤ))) c := by
  obtain ⟨ψ, hψ, -⟩ := Crosscap.exists_mulEquiv_crosscap_punctured (m := 0) hB hplanar hι
    (D := fun _ => D) (fun _ => hD) (fun i j h => (h (Fin.subsingleton_one.elim i j)).elim)
    (by rw [hιr, range_const]) x
  obtain ⟨ε, hε⟩ := hψ (Fin.last 0)
  let e : Gen false g 0 ≃ Fin g ⊕ Fin 0 :=
    (Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.prodPUnit _) (Equiv.refl _))
  have hw : FreeGroup.freeGroupCongr e (surfaceWord false g 0) =
      Crosscap.boundaryWord g 0 (Fin.last 0) := by
    rw [Crosscap.boundaryWord_last, surfaceWord, map_list_prod, List.map_map]
    simp [e, Function.comp_def]
  refine ⟨ψ.trans (FreeGroup.freeGroupCongr e).symm, ε, fun c hc => ?_⟩
  rw [MulEquiv.symm_trans_apply, MulEquiv.symm_symm, map_zpow, hw]
  exact hε c hc

end Published3.Links.SurfaceWord
