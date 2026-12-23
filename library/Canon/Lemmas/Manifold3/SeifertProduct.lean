/-
Products of surfaces with the circle are Seifert fibred, and so are the pieces of a vertical
decomposition of such a product.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeModels
import Canon.Lemmas.Manifold3.DiscNhds
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Product Seifert fibrations

For a surface `F` (a space in which every point has a neighbourhood that is an embedded closed
disc, `Manifold3.HasDiscNhds`) whose product `F × S¹` is an orientable 3-manifold, the product
is Seifert fibred by the circles `{x} × S¹`, and so is every subset `U × S¹` with `U` open in
`F`, and every connected component of such a subset. These are the pieces of `F × S¹` cut along
tori that lie over curves of `F`.

* `Manifold3.connectedComponentIn_compl_sUnion_empty`: the pieces of a space cut along the empty
  family are its connected components.
* `Manifold3.connectedComponentIn_preimage_fst`: in a product `X × Y` with `Y` connected, the
  components of the preimage of a set of `X` are the preimages of its components.
* `Manifold3.SeifertFibration.prodCircle`: the product fibration of `F × S¹`.
* `Manifold3.IsOrientableManifold.prod_circle_of_isOpen`: with `F × S¹`, every `U × S¹`, `U` open
  in `F`, is an orientable 3-manifold.
* `Manifold3.nonempty_seifertFibration_preimage_fst`: the open set `U × S¹` of `F × S¹`, as a
  subspace, admits a Seifert fibration.
* `Manifold3.nonempty_seifertFibration_connectedComponentIn_preimage_fst`: so does each of its
  connected components.
-/

open Topology Set

namespace Manifold3

section Pieces

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Cutting along the empty family changes nothing: the pieces are the connected components. -/
theorem connectedComponentIn_compl_sUnion_empty (x : X) :
    connectedComponentIn (⋃₀ (∅ : Set (Set X)))ᶜ x = connectedComponent x := by
  rw [sUnion_empty, compl_empty, connectedComponentIn_univ]

/-- In a product `X × Y` with `Y` connected, the connected component of a point in the preimage
of a set `W` of `X` is the preimage of the component of its first coordinate in `W`. -/
theorem connectedComponentIn_preimage_fst [PreconnectedSpace Y] (W : Set X) (p : X × Y) :
    connectedComponentIn (Prod.fst ⁻¹' W) p = Prod.fst ⁻¹' connectedComponentIn W p.1 := by
  by_cases hp : p.1 ∈ W
  · apply Subset.antisymm
    · intro q hq
      have h1 : IsPreconnected (Prod.fst '' connectedComponentIn (Prod.fst ⁻¹' W) p) :=
        isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
      have h2 : Prod.fst '' connectedComponentIn (Prod.fst ⁻¹' W) p ⊆ W := by
        rintro _ ⟨r, hr, rfl⟩
        exact connectedComponentIn_subset (Prod.fst ⁻¹' W) p hr
      have h3 : p.1 ∈ Prod.fst '' connectedComponentIn (Prod.fst ⁻¹' W) p :=
        ⟨p, mem_connectedComponentIn hp, rfl⟩
      exact h1.subset_connectedComponentIn h3 h2 ⟨q, hq, rfl⟩
    · have h1 : IsPreconnected (connectedComponentIn W p.1 ×ˢ (univ : Set Y)) :=
        isPreconnected_connectedComponentIn.prod isPreconnected_univ
      have h2 : (Prod.fst ⁻¹' connectedComponentIn W p.1 : Set (X × Y)) =
          connectedComponentIn W p.1 ×ˢ (univ : Set Y) := by
        ext q
        simp
      rw [h2]
      refine h1.subset_connectedComponentIn ⟨mem_connectedComponentIn hp, mem_univ _⟩ ?_
      rintro q ⟨hq, -⟩
      exact connectedComponentIn_subset W p.1 hq
  · rw [connectedComponentIn_eq_empty hp, connectedComponentIn_eq_empty (by exact hp),
      preimage_empty]

end Pieces

variable {F : Type*} [TopologicalSpace F]

/-- The fibre `{a} × S¹` of the product `F × S¹` is homeomorphic to the circle. -/
def fibreProdCircleHomeomorph (a : F) : {x : F × Circle | x.1 = a} ≃ₜ Circle where
  toFun x := x.1.2
  invFun w := ⟨(a, w), rfl⟩
  left_inv x := by
    rcases x with ⟨⟨b, w⟩, hb⟩
    change b = a at hb
    subst hb
    rfl
  right_inv w := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- The solid torus `D × S¹` over a subset `D` of `F` that is homeomorphic to the closed unit
disc is homeomorphic to the standard solid torus, by the product of the given homeomorphism
with the identity of the circle. -/
noncomputable def preimageFstHomeomorph {D : Set F} (h : D ≃ₜ Metric.closedBall (0 : ℂ) 1) :
    (Prod.fst ⁻¹' D : Set (F × Circle)) ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle where
  toFun x := (h ⟨x.1.1, x.2⟩, x.1.2)
  invFun y := ⟨((h.symm y.1 : F), y.2), (h.symm y.1).2⟩
  left_inv x := by
    rcases x with ⟨⟨b, w⟩, hb⟩
    simp
  right_inv y := by
    rcases y with ⟨z, w⟩
    simp
  continuous_toFun := by
    refine Continuous.prodMk (h.continuous.comp ?_) (continuous_snd.comp continuous_subtype_val)
    exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp (h.symm.continuous.comp continuous_fst)).prodMk
      continuous_snd

/-- The **product Seifert fibration** of `F × S¹`, whose fibres are the circles `{x} × S¹`, for a
space `F` in which every point has a neighbourhood that is an embedded closed disc (a surface,
with or without boundary) and whose product with the circle is an orientable 3-manifold. Every
fibre has a neighbourhood that is a fibred solid torus of type `(0, 1)`: all fibres are
regular. -/
noncomputable def SeifertFibration.prodCircle (hF : HasDiscNhds F)
    (hM : IsOrientableManifold (F × Circle)) : SeifertFibration (F × Circle) where
  isOrientableManifold := hM
  fibres := Setoid.comap Prod.fst ⊥
  isCircle := by
    rintro c ⟨y, rfl⟩
    exact ⟨fibreProdCircleHomeomorph y.1⟩
  exists_fibredSolidTorus := by
    rintro c ⟨y, rfl⟩
    obtain ⟨g, hg, hgy⟩ := hF y.1
    have h : range g ≃ₜ Metric.closedBall (0 : ℂ) 1 := hg.toHomeomorph.symm
    refine ⟨Prod.fst ⁻¹' range g, 0, 1, preimageFstHomeomorph h, ?_, ?_, ?_, one_ne_zero, ?_⟩
    · rw [mem_nhdsSet_iff_forall]
      intro x hx
      have hx' : x.1 = y.1 := hx
      exact continuous_fst.continuousAt.preimage_mem_nhds (hx' ▸ hgy)
    · rintro d ⟨z, rfl⟩ ⟨x, hx, hxD⟩ x' hx'
      have h1 : x.1 = z.1 := hx
      have h2 : x'.1 = z.1 := hx'
      have h3 : x.1 ∈ range g := hxD
      change x'.1 ∈ range g
      rw [h2, ← h1]
      exact h3
    · exact isCoprime_one_right
    · ext x x'
      constructor
      · intro hxx
        have h1 : x.1.1 = x'.1.1 := hxx
        refine ⟨x'.1.2 / x.1.2, ?_, ?_⟩
        · have : (⟨x'.1.1, x'.2⟩ : range g) = ⟨x.1.1, x.2⟩ := Subtype.ext h1.symm
          simp [preimageFstHomeomorph, this]
        · simp [preimageFstHomeomorph]
      · rintro ⟨θ, h1, -⟩
        have h2 : h ⟨x'.1.1, x'.2⟩ = h ⟨x.1.1, x.2⟩ := by
          apply Subtype.ext
          simpa [preimageFstHomeomorph] using h1
        have h3 := h.injective h2
        have h4 : x'.1.1 = x.1.1 := congrArg Subtype.val h3
        exact h4.symm

/-- The subset `U × S¹` of `F × S¹` is homeomorphic to the product of the subspace `U` with the
circle. -/
def preimageFstProdHomeomorph (U : Set F) : U × Circle ≃ₜ (Prod.fst ⁻¹' U : Set (F × Circle)) where
  toFun x := ⟨(x.1.1, x.2), x.1.2⟩
  invFun y := (⟨y.1.1, y.2⟩, y.1.2)
  left_inv x := rfl
  right_inv y := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
    exact (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- If `F × S¹` is an orientable 3-manifold, then so is `U × S¹` for every open subset `U` of
`F`. -/
theorem IsOrientableManifold.prod_circle_of_isOpen (hM : IsOrientableManifold (F × Circle))
    {U : Set F} (hU : IsOpen U) : IsOrientableManifold (U × Circle) :=
  (hM.of_isOpen (hU.preimage continuous_fst)).of_homeomorph (preimageFstProdHomeomorph U).symm

/-- For an open subset `U` of a surface `F`, the subspace `U × S¹` of `F × S¹` admits a Seifert
fibration (by the circles `{x} × S¹`, `x ∈ U`). -/
theorem nonempty_seifertFibration_preimage_fst (hF : HasDiscNhds F)
    (hM : IsOrientableManifold (F × Circle)) {U : Set F} (hU : IsOpen U) :
    Nonempty (SeifertFibration (Prod.fst ⁻¹' U : Set (F × Circle))) :=
  ⟨(SeifertFibration.prodCircle (hF.of_isOpen hU) (hM.prod_circle_of_isOpen hU)).map
    (preimageFstProdHomeomorph U)⟩

/-- Pieces of a vertical decomposition: for an open subset `W` of a surface `F`, every connected
component of the open set `W × S¹` of `F × S¹` admits a Seifert fibration. -/
theorem nonempty_seifertFibration_connectedComponentIn_preimage_fst (hF : HasDiscNhds F)
    (hM : IsOrientableManifold (F × Circle)) {W : Set F} (hW : IsOpen W) (p : F × Circle) :
    Nonempty (SeifertFibration (connectedComponentIn (Prod.fst ⁻¹' W) p)) := by
  have := hF.locallyConnectedSpace
  rw [connectedComponentIn_preimage_fst]
  exact nonempty_seifertFibration_preimage_fst hF hM hW.connectedComponentIn

/-- Pieces of a vertical decomposition, when only the piece is known to be an orientable
3-manifold: for an open subset `W` of a surface `F`, a connected component of the open set
`W × S¹` of `F × S¹` that is an orientable 3-manifold admits a Seifert fibration. -/
theorem nonempty_seifertFibration_connectedComponentIn_preimage_fst' (hF : HasDiscNhds F)
    {W : Set F} (hW : IsOpen W) (p : F × Circle)
    (hM : IsOrientableManifold (connectedComponentIn (Prod.fst ⁻¹' W) p)) :
    Nonempty (SeifertFibration (connectedComponentIn (Prod.fst ⁻¹' W) p)) := by
  have := hF.locallyConnectedSpace
  rw [connectedComponentIn_preimage_fst] at hM ⊢
  exact ⟨(SeifertFibration.prodCircle (hF.of_isOpen hW.connectedComponentIn)
    (hM.of_homeomorph (preimageFstProdHomeomorph _).symm)).map (preimageFstProdHomeomorph _)⟩

/-- Pieces of a vertical decomposition: for a closed subset `C` of a surface `F`, every connected
component of the complement of `C × S¹` in `F × S¹` admits a Seifert fibration. -/
theorem nonempty_seifertFibration_connectedComponentIn_compl_preimage_fst (hF : HasDiscNhds F)
    (hM : IsOrientableManifold (F × Circle)) {C : Set F} (hC : IsClosed C) (p : F × Circle) :
    Nonempty (SeifertFibration (connectedComponentIn (Prod.fst ⁻¹' C)ᶜ p)) :=
  nonempty_seifertFibration_connectedComponentIn_preimage_fst hF hM hC.isOpen_compl p

/-- The `3`-torus `(S¹ × S¹) × S¹` admits a Seifert fibration. -/
theorem nonempty_seifertFibration_torus3 :
    Nonempty (SeifertFibration ((Circle × Circle) × Circle)) :=
  ⟨SeifertFibration.prodCircle hasDiscNhds_circle_prod_circle isOrientableManifold_torus3⟩

/-- A subset of the complex plane contained in the closed unit disc is homeomorphic to itself as
a subset of the disc. -/
def subsetClosedBallHomeomorph {U : Set ℂ} (hsub : U ⊆ Metric.closedBall 0 1) :
    {w : Metric.closedBall (0 : ℂ) 1 | (w : ℂ) ∈ U} ≃ₜ U where
  toFun v := ⟨v.1.1, v.2⟩
  invFun u := ⟨⟨u.1, hsub u.2⟩, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

/-- The product with the circle of an open subset of the complex plane is an orientable
3-manifold: an open subset of the open solid torus `ℂ × S¹`. -/
theorem isOrientableManifold_prod_circle_of_isOpen {U : Set ℂ} (hU : IsOpen U) :
    IsOrientableManifold (U × Circle) :=
  isOrientableManifold_complex_prod_circle.prod_circle_of_isOpen hU

end Manifold3
