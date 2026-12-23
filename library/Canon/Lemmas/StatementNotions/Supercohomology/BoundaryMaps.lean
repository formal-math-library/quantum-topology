import Canon.Lemmas.SSet.LoopSpacesDiscrete
import Canon.Lemmas.StatementNotions.Supercohomology.Homotopy

/-!
# Maps from the boundary of a simplex to the superspace of supercohomology

The faces of such a map agree where they meet, and pointed faces can be given freely.  The map
extends to the simplex if and only if it is homotopic to a constant map.  For a 3-simplex this is so
if the Majorana layers of the faces add up to zero.
-/

open CategoryTheory Simplicial SSet HigherCat

namespace StatementNotions

open Supercocycle Supersimplex Cochain

/-- A map on the boundary of a simplex is homotopic to the constant map exactly when it extends to
the simplex. -/
theorem mk_eq_mk_const_iff {n : ℕ} {f : (∂Δ[n] : SSet.{0}) ⟶ supercohomologySpace.X} :
    HomotopyClass.mk f = HomotopyClass.mk (const base) ↔
      ∃ τ : Δ[n] ⟶ supercohomologySpace.X, ∂Δ[n].ι ≫ τ = f := by
  have : KanComplex supercohomologySpace.X := kanComplex_supercohomologySpace
  constructor
  · intro h
    exact (exists_extension_iff_of_eqvGen_homotopy ∂Δ[n].ι (HomotopyClass.mk_eq_mk_iff.1 h)).2
      ⟨const base, comp_const _ _⟩
  · rintro ⟨τ, rfl⟩
    obtain ⟨e, h1, h0⟩ := exists_edge_supercohomologySpace base
      (τ.app _ (stdSimplex.obj₀Equiv.symm 0))
    have h := (HomotopyClass.mk_eq_of_homotopy (constHomotopy (Edge.mk e h1 h0))).trans
      (HomotopyClass.mk_eq_of_homotopy (firstVertexHomotopy τ))
    exact (HomotopyClass.mk_comp_congr_right ∂Δ[n].ι h).symm.trans
      (congrArg HomotopyClass.mk (comp_const _ _))

/-- A map on the boundary of a simplex with given pointed faces. -/
theorem exists_boundaryMap {n : ℕ} {g : Fin (n + 2) → Supersimplex (Fin (n + 1))}
    (hg : ∀ j, IsPointed (g j)) : ∃ f : (∂Δ[n + 1] : SSet.{0}) ⟶ supercohomologySpace.X,
      ∀ j, simplexCocycle (boundary.ι j ≫ f) = g j := by
  obtain ⟨R, hR⟩ := exists_boundaryFamily hg
  have h {m : SimplexCategoryᵒᵖ} (σ : (∂Δ[n + 1] : SSet.{0}).obj m) :
      InBoundary (stdSimplex.asOrderHom σ.1) := by
    by_contra! h
    exact σ.2 fun j => by
      by_contra! h'
      exact h ⟨j, h'⟩
  refine ⟨{ app := fun m => ↾fun σ => R.val (stdSimplex.asOrderHom σ.1) (h σ)
            naturality := fun m l θ => ?_ }, fun j => ?_⟩
  · ext σ
    exact R.val_comp _ (h σ) θ.unop.toOrderHom
  · exact hR j id ⟨j, Fin.succAbove_ne j⟩

/-- The faces of a map on the boundary of a simplex agree where they meet. -/
theorem pullback_face_eq {n : ℕ} (f : (∂Δ[n + 2] : SSet.{0}) ⟶ supercohomologySpace.X) {κ : Type}
    {j k : Fin (n + 3)} {w w' : κ → Fin (n + 2)}
    (h : ∀ a, j.succAbove (w a) = k.succAbove (w' a)) :
    pullback w (simplexCocycle (boundary.ι j ≫ f)) =
      pullback w' (simplexCocycle (boundary.ι k ≫ f)) := by
  obtain ⟨i, hi⟩ : ∃ i, i ∉ ({j, k} : Finset (Fin (n + 3))) := by
    by_contra! hi
    have h1 := (Finset.card_le_card fun i (_ : i ∈ Finset.univ) => hi i).trans
      (Finset.card_le_two (a := j) (b := k))
    simp at h1
  have hle : Λ[n + 2, i] ≤ ∂Δ[n + 2] := fun _ x hx h =>
    hx ((congrArg (· ∪ {i}) h.range_eq).trans (Set.univ_union _))
  have hf := horn.IsCompatible.of_hom (Subcomplex.homOfLE hle ≫ f)
  exact pullback_eq hf (by grind) (by grind) w w' h

/-- The cocycles of a map on the boundary of a simplex. -/
theorem exists_family {n : ℕ} (f : (∂Δ[n + 2] : SSet.{0}) ⟶ supercohomologySpace.X) :
    ∃ R : Family fun m (v : Fin m → Fin (n + 3)) => InBoundary v,
      ∀ (j : Fin (n + 3)) {m : ℕ} (w : Fin m → Fin (n + 2)) (h : InBoundary (j.succAbove ∘ w)),
        R.val (j.succAbove ∘ w) h = pullback w (simplexCocycle (boundary.ι j ≫ f)) := by
  choose J W hW using fun (m : ℕ) (v : Fin m → Fin (n + 3)) (hv : InBoundary v) =>
    exists_face_boundary hv
  exact ⟨{
    val := fun {m} v hv => pullback (W m v hv) (simplexCocycle (boundary.ι (J m v hv) ≫ f))
    comp := fun {m l v} ⟨j, h⟩ φ => ⟨j, fun i => h (φ i)⟩
    val_comp := fun {m l} v hv φ => pullback_face_eq f (w' := W m v hv ∘ φ) fun a =>
      congrFun ((hW l _ _).symm.trans (congrArg (· ∘ φ) (hW m v hv))) a },
    fun j {m} w h => pullback_face_eq f fun a => congrFun (hW m _ h).symm a⟩

/-- A map on the boundary of a triangle or a tetrahedron extends to the simplex if its Majorana
layer does. -/
theorem exists_extension_of_majorana {n : ℕ} (hn : n < 2)
    {f : (∂Δ[n + 2] : SSet.{0}) ⟶ supercohomologySpace.X}
    {R : Family fun m (v : Fin m → Fin (n + 3)) => InBoundary v}
    (hR : ∀ (j : Fin (n + 3)) {m : ℕ} (w : Fin m → Fin (n + 2)) (h : InBoundary (j.succAbove ∘ w)),
      R.val (j.succAbove ∘ w) h = pullback w (simplexCocycle (boundary.ι j ≫ f)))
    (hf : ∀ h : 4 = n + 3, coboundary (R.eval fun x => x.majorana 0 1 2) (Fin.cast h) = 0) :
    ∃ τ : Δ[n + 2] ⟶ supercohomologySpace.X, ∂Δ[n + 2].ι ≫ τ = f := by
  obtain ⟨γ, hγ, hγ'⟩ := exists_extension_boundary (R.eval fun x => x.majorana 0 1 2) 0
    (fun v => coboundary_eq_zero fun _ => rfl) (fun v hv => R.coboundary_majorana hv) hf
  let γ' : R.MajoranaExtension := ⟨γ, hγ _, hγ'⟩
  obtain ⟨β, hβ, hβ'⟩ := exists_extension_boundary (R.eval fun x => x.fermion 0 1 2 3) γ'.square
    γ'.square_closed (fun v hv => γ'.coboundary_fermion hv) (by omega)
  let β' : R.FermionExtension γ' := ⟨β, hβ _, hβ'⟩
  obtain ⟨α, hα, hα'⟩ := exists_extension_boundary
    (R.eval fun x => Additive.ofMul (x.phase 0 1 2 3 4)) β'.square β'.square_closed
    (fun v hv => β'.coboundary_phase hv) (by omega)
  obtain ⟨x, -, -, -, hx⟩ := β'.exists_cocycle α hα hα'
  refine ⟨yonedaEquiv.symm x, boundary.hom_ext fun j => yonedaEquiv.injective ?_⟩
  have h : InBoundary (j.succAbove ∘ id) := ⟨j, Fin.succAbove_ne j⟩
  have e := simplexCocycle_delta (yonedaEquiv.symm x : Δ[n + 2] ⟶ supercohomologySpace.X) j
  exact e.trans ((hx _ h).trans (hR j id h))

/-- A map on the boundary of a triangle extends to the triangle. -/
theorem exists_extension_circle (f : (∂Δ[2] : SSet.{0}) ⟶ supercohomologySpace.X) :
    ∃ τ : Δ[2] ⟶ supercohomologySpace.X, ∂Δ[2].ι ≫ τ = f := by
  obtain ⟨R, hR⟩ := exists_family f
  exact exists_extension_of_majorana (by omega) hR nofun

/-- A map on the boundary of a 3-simplex extends to the simplex if the Majorana layers of its faces
add up to zero. -/
theorem exists_extension_sphere_two {f : (∂Δ[3] : SSet.{0}) ⟶ supercohomologySpace.X}
    (hf : faceSum (fun x => x.majorana 0 1 2) (fun j => simplexCocycle (boundary.ι j ≫ f)) = 0) :
    ∃ τ : Δ[3] ⟶ supercohomologySpace.X, ∂Δ[3].ι ≫ τ = f := by
  obtain ⟨R, hR⟩ := exists_family f
  exact exists_extension_of_majorana (by omega) hR fun h => (coboundary_eval_id hR _).trans hf

end StatementNotions
