import Canon.Topology.Sheaves.LocalSystem
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Subpath

/-!
# Maps of stalks that respect parallel transport

Let `f : X → Y` be continuous and let `e x : E_x → E'_(f x)` be linear maps between the stalks of
two sheaves with parallel transport. If `e` respects the transport of germs of sections along short
paths, then it respects the transport along all paths.
-/

universe u

open TopologicalSpace Opposite Topology unitInterval Path.Homotopic

noncomputable section

namespace TopCat.Sheaf.Transport

variable {k : Type u} [CommRing k] {X Y : TopCat.{u}} {E : X.Sheaf (ModuleCat.{u} k)}
  {E' : Y.Sheaf (ModuleCat.{u} k)} (T : E.Transport) (T' : E'.Transport)

/-- Transport along a path is injective. -/
theorem injective_map {x y : X} (p : Path.Homotopic.Quotient x y) :
    Function.Injective (T.map p) :=
  Function.LeftInverse.injective (g := T.map p.symm) fun a ↦ by
    rw [← LinearMap.comp_apply, ← T.map_trans, Quotient.trans_symm, T.map_refl, LinearMap.id_apply]

/-- Transport along the image of a path is transport along the images of its two parts. -/
theorem map_map_subpath (f : C(Y, X)) {x y : Y} (γ : Path x y) (r s t : I)
    (a : E.presheaf.stalk (f (γ r))) :
    T.map (.mk ((γ.subpath r t).map f.continuous)) a =
      T.map (.mk ((γ.subpath s t).map f.continuous))
        (T.map (.mk ((γ.subpath r s).map f.continuous)) a) := by
  rw [← LinearMap.comp_apply, ← T.map_trans, ← Quotient.mk_trans, ← Path.map_trans]
  exact congrArg (T.map · a) (Quotient.eq.2
    (Path.Homotopic.map (.intro (Path.Homotopy.subpathTransSubpath γ r s t)) f)).symm

/-- **Maps of stalks that respect transport locally respect it along all paths.** -/
theorem map_map_eq (f : C(X, Y)) (e : ∀ x : X, E.presheaf.stalk x →ₗ[k] E'.presheaf.stalk (f x))
    (he : ∀ (U : Opens X) (s : E.presheaf.obj (op U)) (x : X) (hx : x ∈ U), ∃ N ∈ 𝓝 x,
      ∀ (y : X) (hy : y ∈ U) (γ : Path x y), (∀ t, γ t ∈ N) →
        T'.map (.mk (γ.map f.continuous)) (e x ((E.presheaf.germ U x hx).hom s)) =
          e y ((E.presheaf.germ U y hy).hom s))
    {x y : X} (γ : Path x y) (a : E.presheaf.stalk x) :
    T'.map (.mk (γ.map f.continuous)) (e x a) = e y (T.map (.mk γ) a) := by
  obtain ⟨γ, rfl, rfl⟩ := γ
  let δ : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩
  let P : I → Prop := fun t ↦ T'.map (.mk ((δ.subpath 0 t).map f.continuous)) (e (δ 0) a) =
    e (δ t) (T.map (.mk (δ.subpath 0 t)) a)
  have hP : _root_.IsLocallyConstant P := by
    refine (_root_.IsLocallyConstant.iff_eventually_eq P).2 fun r ↦ ?_
    obtain ⟨U, hU, s, hs⟩ := E.presheaf.exists_germ_eq (T.map (.mk (δ.subpath 0 r)) a)
    obtain ⟨N, hN, h⟩ := he U s (δ r) hU
    have hNU := δ.continuous.continuousAt.preimage_mem_nhds
      (Filter.inter_mem hN (U.isOpen.mem_nhds hU))
    filter_upwards [Set.ordConnectedComponent_mem_nhds.2 hNU] with t ht
    have hδ : ∀ q, δ.subpath r t q ∈ N ∩ U := fun q ↦ by
      obtain ⟨q', hq', e'⟩ := (δ.range_subpath r t).subset ⟨q, rfl⟩
      exact e' ▸ ht hq'
    have ht' : δ t ∈ U := (ht Set.right_mem_uIcc).2
    have h₁ := h (δ t) ht' (δ.subpath r t) fun q ↦ (hδ q).1
    have h₂ := T.map_germ U s hU ht' (δ.subpath r t) fun q ↦ (hδ q).2
    have h₃ : T.map (.mk (δ.subpath 0 t)) a = (E.presheaf.germ U (δ t) ht').hom s := by
      rw [← h₂]
      exact (T.map_map_subpath (.id X) δ 0 r t a).trans (congrArg _ hs.symm)
    refine propext ?_
    change _ = _ ↔ _ = _
    rw [h₃, ← h₁, T'.map_map_subpath f δ 0 r t, (T'.injective_map _).eq_iff]
    exact Eq.congr rfl (congrArg (e (δ r)) hs)
  have h0 : P 0 := by
    have e₁ : δ.subpath 0 0 = .refl (δ 0) := δ.subpath_self 0
    change T'.map (.mk ((δ.subpath 0 0).map f.continuous)) _ = e _ (T.map (.mk (δ.subpath 0 0)) a)
    rw [e₁, Quotient.mk_refl, T.map_refl]
    exact congrArg (· (e (δ 0) a)) (T'.map_refl _)
  have h1 : P 1 := hP.apply_eq_of_preconnectedSpace 0 1 ▸ h0
  have e₁ : δ.subpath 0 1 = δ := δ.subpath_zero_one
  change T'.map (.mk ((δ.subpath 0 1).map f.continuous)) (e (δ 0) a) =
    e (δ 1) (T.map (.mk (δ.subpath 0 1)) a) at h1
  rwa [e₁] at h1

end TopCat.Sheaf.Transport
