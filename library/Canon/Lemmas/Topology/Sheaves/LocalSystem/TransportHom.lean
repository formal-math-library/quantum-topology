import Canon.Lemmas.Topology.Sheaves.LocalSystem.GermFamily
import Canon.Lemmas.Topology.Sheaves.LocalSystem.TransportNatural
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Maps of locally constant sheaves from the monodromy

On a locally path-connected space a family of maps of stalks that respects the parallel transports
is a map of sheaves. On a path-connected one it is given by a map of the stalks at a base point
that respects the monodromy.

## Main results

* `TopCat.Sheaf.Transport.exists_hom_of_forall`: from a family of maps of stalks.
* `TopCat.Sheaf.Transport.exists_hom`: from one map of stalks.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Topology

noncomputable section

namespace CategoryTheory.Groupoid

variable {Γ C : Type*} [Groupoid Γ] [Category C] {P Q : Γ ⥤ C} {x₀ : Γ}

/-- A morphism between the values of two functors at one object of a connected groupoid that
commutes with the automorphisms of this object extends to a natural family. -/
theorem natural_of_forall_end {η : P.obj x₀ ⟶ Q.obj x₀}
    (hη : ∀ g : x₀ ⟶ x₀, P.map g ≫ η = η ≫ Q.map g) (q : ∀ x, x₀ ⟶ x) {x y : Γ} (f : x ⟶ y) :
    P.map f ≫ P.map (inv (q y)) ≫ η ≫ Q.map (q y) =
      (P.map (inv (q x)) ≫ η ≫ Q.map (q x)) ≫ Q.map f := by
  have h := hη (q x ≫ f ≫ inv (q y))
  simp only [Functor.map_comp, Category.assoc] at h
  rw [← cancel_epi (P.map (q x)), reassoc_of% h]
  simp

/-- Conjugation with an automorphism does not change a morphism that commutes with it. -/
theorem map_inv_comp_of_forall_end {η : P.obj x₀ ⟶ Q.obj x₀}
    (hη : ∀ g : x₀ ⟶ x₀, P.map g ≫ η = η ≫ Q.map g) (g : x₀ ⟶ x₀) :
    P.map (inv g) ≫ η ≫ Q.map g = η := by
  rw [← hη, ← Category.assoc, ← Functor.map_comp, Groupoid.inv_comp, Functor.map_id,
    Category.id_comp]

end CategoryTheory.Groupoid

namespace TopCat.Sheaf.Transport

variable {K : Type u} [CommRing K] {X : TopCat.{u}} [LocallyPathConnectedSpace X]
  {F G : X.Sheaf (ModuleCat.{u} K)}

/-- **Maps of stalks that respect the parallel transport are maps of sheaves.** -/
theorem exists_hom_of_forall (T : F.Transport) (T' : G.Transport) (hG : G.IsLocallyConstant)
    (ψ : ∀ x, F.presheaf.stalk x →ₗ[K] G.presheaf.stalk x)
    (h : ∀ {x y : X} (q : Path.Homotopic.Quotient x y) (s : F.presheaf.stalk x),
      ψ y (T.map q s) = T'.map q (ψ x s)) :
    ∃! f : F ⟶ G, ∀ x s, (Presheaf.stalkFunctor (ModuleCat.{u} K) x).map f.hom s = ψ x s := by
  refine existsUnique_hom_of_stalks ψ fun U s y hy ↦ ?_
  obtain ⟨V, hyV, hV⟩ := hG y
  obtain ⟨φ⟩ := nonempty_frame_of_isConstant G V hV
  obtain ⟨W, ⟨hW, hyW, hWc⟩, hWU⟩ := (isOpen_isPathConnected_basis y).mem_iff.1
    ((U ⊓ V).isOpen.mem_nhds ⟨hy, hyV⟩)
  obtain ⟨b, hb⟩ := (φ.equiv y hyV).surjective (ψ y (F.presheaf.germ U y hy s))
  let W' : Opens X := ⟨W, hW⟩
  have hU : W' ≤ U := fun z hz ↦ (hWU hz).1
  have hV' : W' ≤ V := fun z hz ↦ (hWU hz).2
  refine ⟨W', hU, G.presheaf.map (homOfLE hV').op (φ.sec b), hyW, fun z hz ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hWc.joinedIn y hyW z hz
  have e₁ := T.map_germ U s hy (hU hz) γ fun t ↦ hU (hγ t)
  have e₂ := T'.map_germ V (φ.sec b) hyV (hV' hz) γ fun t ↦ hV' (hγ t)
  rw [G.presheaf.germ_res_apply]
  exact e₂.symm.trans ((congrArg _ hb).trans ((h (.mk γ) _).symm.trans (congrArg _ e₁)))

/-- **A map of stalks that respects the monodromy is a map of sheaves.** -/
theorem exists_hom [PathConnectedSpace X] (T : F.Transport) (T' : G.Transport)
    (hF : F.IsLocallyConstant) (hG : G.IsLocallyConstant) {x : X}
    {L : F.presheaf.stalk x →ₗ[K] G.presheaf.stalk x}
    (hL : ∀ g a, L (T.monodromy x g a) = T'.monodromy x g (L a)) :
    ∃! f : F ⟶ G, ((Presheaf.stalkFunctor _ x).map f.hom).hom = L := by
  let q : ∀ y : FundamentalGroupoid X, (⟨x⟩ : FundamentalGroupoid X) ⟶ y := fun y ↦
    .mk (PathConnectedSpace.joined x y.as).some
  have hη : ∀ g : (⟨x⟩ : FundamentalGroupoid X) ⟶ ⟨x⟩, T.functor.map g ≫ ModuleCat.ofHom L =
      ModuleCat.ofHom L ≫ T'.functor.map g := fun g ↦ ModuleCat.hom_ext (LinearMap.ext (hL g))
  let η : ∀ y : X, F.presheaf.stalk y →ₗ[K] G.presheaf.stalk y := fun y ↦
    (T.functor.map (Groupoid.inv (q ⟨y⟩)) ≫ ModuleCat.ofHom L ≫ T'.functor.map (q ⟨y⟩)).hom
  have hn : ∀ {y z : X} (p : Path.Homotopic.Quotient y z) (s : F.presheaf.stalk y),
      η z (T.map p s) = T'.map p (η y s) := fun {y z} p s ↦ by
    have h := Groupoid.natural_of_forall_end (P := T.functor) (Q := T'.functor) hη q
      (x := ⟨y⟩) (y := ⟨z⟩) p
    exact congrArg (fun g ↦ ModuleCat.Hom.hom g s) h
  obtain ⟨f, hf, hu⟩ := T.exists_hom_of_forall T' hG η hn
  have h0 : η x = L := congrArg ModuleCat.Hom.hom
    (Groupoid.map_inv_comp_of_forall_end (P := T.functor) (Q := T'.functor) hη (q ⟨x⟩))
  refine ⟨f, (LinearMap.ext (hf x)).trans h0, fun f' hf' ↦ hu f' fun y s ↦ ?_⟩
  obtain ⟨s, rfl⟩ : ∃ t, T.map (q ⟨y⟩) t = s := ⟨T.map (Groupoid.inv (q ⟨y⟩)) s, by
    have h : T.functor.map (Groupoid.inv (q ⟨y⟩)) ≫ T.functor.map (q ⟨y⟩) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Groupoid.inv_comp, CategoryTheory.Functor.map_id]
    exact congrArg (fun g ↦ ModuleCat.Hom.hom g s) h⟩
  exact (T.map_stalkMap T' hF f' (q ⟨y⟩) s).symm.trans
    ((congrArg _ (LinearMap.congr_fun (hf'.trans h0.symm) s)).trans (hn (q ⟨y⟩) s).symm)

end TopCat.Sheaf.Transport
