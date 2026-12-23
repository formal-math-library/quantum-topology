import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.HomotopyMonomorphism
import Canon.Lemmas.PointedMorita.PointedMaps
import Canon.Lemmas.PointedMorita.Proofs.FlagSpaces
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Parts

/-!
# Algebras that are constructible for fewer hyperplanes

Let `ℝⁿ` be cut by hyperplanes perpendicular to the axes.  The factorization algebras that are
constructible for some of the hyperplanes only are a union of path components of the space of those
that are constructible for all of them, and so are the chains of maps between them.

## Main results

* `InfinityCat.isFullInclusion_mapsOverFunctor_map`: diagrams of maps over a base.
* `FactorizationHomology.isHomotopyPullback_factorizationSpaces_map`: push-forward along a collapse
  map that only adds hyperplanes is a homotopy monomorphism.
-/

universe u v w

open CategoryTheory SSet Simplicial Opposite HigherCat InfinityCat TopologicalSpace Set
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

section

variable {B O O' P P' : SSet.{u}} {p : O ⟶ B} {q : P ⟶ B} {A : Set (O ⟶ P)} {p' : O' ⟶ B}
  {q' : P' ⟶ B} {A' : Set (O' ⟶ P')} (F : O' ⟶ O) (G : P ⟶ P') [IsIso F] [IsIso G]
  (hF : F ≫ p = p') (hG : G ≫ q' = q) (h : ∀ a ∈ A, F ≫ a ≫ G ∈ A')

/-- Maps over a base come from others by composition with isomorphisms on both sides if they do so
as maps. -/
theorem exists_mapsOverMap_app_eq (x : (mapsOver p' q' A' : SSet.{u}) _⦋0⦌)
    (hx : (homVertexEquiv _ _).symm x.1 ∈ (F ≫ · ≫ G) '' A) :
    ∃ y, (mapsOverMap F G hF hG h).app _ y = x := by
  obtain ⟨s, hs⟩ := exists_comp_mapsOverMap F G hF hG h (image_subset_iff.2 h) fun _ h => h
  exact ⟨s.app _ ⟨x.1, x.2.1, (vertex_mem_fullSubcomplex_iff _).2 hx⟩,
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) _⟩

/-- Composition with isomorphisms on both sides is a full inclusion of maps over a base. -/
theorem isFullInclusion_mapsOverMap : IsFullInclusion (mapsOverMap F G hF hG h) := by
  obtain ⟨s, hs⟩ := exists_comp_mapsOverMap F G hF hG h (image_subset_iff.2 h) fun _ h => h
  have : IsIso (ihomMap F G) := ⟨ihomMap (inv F) (inv G), by
    rw [← ihomMap_comp, IsIso.inv_hom_id, IsIso.hom_inv_id, ihomMap_id], by
    rw [← ihomMap_comp, IsIso.hom_inv_id, IsIso.inv_hom_id, ihomMap_id]⟩
  refine ⟨mono_of_mono_fac (mapsOverMap_ι hF hG h), fun f hf => ?_⟩
  obtain ⟨g, hg⟩ := (isFullInclusion_mapsOver (image_subset_iff.2 h)).exists_lift f fun t => by
    obtain ⟨a, ha⟩ := hf t
    exact ⟨(mapsOverMap F G hF hG fun _ => mem_image_of_mem _).app _ a, ha⟩
  exact ⟨g ≫ s, by rw [Category.assoc, hs, hg]⟩

end

variable {B : SSet.{u}} {D : Type v} [Category.{w} D] {S : Dᵒᵖ ⥤ SSet.{u}} {T : D ⥤ SSet.{u}}
  {p : S ⟶ (Functor.const _).obj B} {q : T ⟶ (Functor.const _).obj B}
  {A : ∀ d, Set (S.obj (op d) ⟶ T.obj d)}
  {hA : ∀ ⦃d d' : D⦄ (f : d ⟶ d'), ∀ a ∈ A d, S.map f.op ≫ a ≫ T.map f ∈ A d'} {d d' : D}
  (f : d ⟶ d') [IsIso (S.map f.op)] [IsIso (T.map f)]

/-- Along a map that is an isomorphism on both diagrams, a map over the base comes from the source
if it does so as a map. -/
theorem exists_mapsOverFunctor_map_app_eq (x : ((mapsOverFunctor p q A hA).obj d') _⦋0⦌)
    (hx : (homVertexEquiv _ _).symm x.1 ∈ (S.map f.op ≫ · ≫ T.map f) '' A d) :
    ∃ y, ((mapsOverFunctor p q A hA).map f).app _ y = x :=
  exists_mapsOverMap_app_eq (S.map f.op) (T.map f) ((p.naturality _).trans (Category.comp_id _))
    ((q.naturality _).trans (Category.comp_id _)) (hA f) x hx

/-- Along a map that is an isomorphism on both diagrams, the maps over the base at its source are a
full part of those at its target. -/
theorem isFullInclusion_mapsOverFunctor_map :
    IsFullInclusion ((mapsOverFunctor p q A hA).map f) :=
  isFullInclusion_mapsOverMap (S.map f.op) (T.map f) ((p.naturality _).trans (Category.comp_id _))
    ((q.naturality _).trans (Category.comp_id _)) (hA f)

end InfinityCat

namespace HigherCat

/-- A full inclusion whose image contains the path components that it meets. -/
theorem isComponentwiseMono_of_isFullInclusion {A B : SSet.{u}} {i : A ⟶ B} (hi : IsFullInclusion i)
    (h : ∀ a b, π₀.mk b = π₀.mk (i.app (op ⦋0⦌) a) → b ∈ range (i.app (op ⦋0⦌))) :
    IsComponentwiseMono i := by
  refine ⟨fun L => hi.app_injective, fun L s v ⟨a, ha⟩ =>
    Generation.mem_range_of_isFullInclusion hi s fun w => h a _ ?_⟩
  rw [ha, SimplexCategory.eq_const_of_zero v, SimplexCategory.eq_const_of_zero w]
  exact π₀_mk_vertex_eq s _ _

end HigherCat

namespace FactorizationHomology

namespace Stratification

variable {n m : ℕ} {E : SegalGamma × Stratification n m ⥤ SSet.{u}}
  {x y : SegalGamma × Stratification n m} (g : x ⟶ y) [IsIso ((chainIndex n m).map g)]

/-- If a map of infinity-categories is a full inclusion, and the objects of all chains that are
joined by a path to a chain in the first come from the first, then the map of the spaces of chains
is the inclusion of a union of path components. -/
theorem isComponentwiseMono_chains_map (hg : IsFullInclusion (E.map g))
    (h : ∀ (M : ((chains E).obj y) _⦋0⦌) (N : ((chains E).obj x) _⦋0⦌),
      π₀.mk M = π₀.mk (((chains E).map g).app _ N) →
        ∀ k, ∃ s, (E.map g).app _ s = (SSet.evalAt (E.obj y) k).app _ M.1) :
    IsComponentwiseMono ((chains E).map g) := by
  let ψ := (classifyingSegalSpace.obj (E.obj x)).map ((chainIndex n m).map g)
  let D := (classifyingSegalSpace.map (E.map g)).app ((chainIndex n m).obj y)
  have : IsIso ψ := Functor.map_isIso _ _
  obtain ⟨ψ', -, hψ⟩ := this.out
  have hF : (chains E).map g = ψ ≫ D := ((classifyingSegalSpace.map (E.map g)).naturality _).symm
  have hD' : ψ' ≫ (chains E).map g = D := (congrArg (ψ' ≫ ·) hF).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D) hψ).trans (Category.id_comp D)))
  have hD : IsFullInclusion D := isFullInclusion_coreMap (hg.ihom _)
  have := hD.mono
  refine isComponentwiseMono_of_isFullInclusion ⟨hF ▸ mono_comp ψ D, fun f hf => ?_⟩
    fun N M hM => ?_
  · obtain ⟨f', rfl⟩ := hD.exists_lift f fun a => (hF ▸ hf a).imp' (ψ.app _) fun _ h => h
    exact ⟨f' ≫ ψ', (Category.assoc _ _ _).trans (congrArg (f' ≫ ·) hD')⟩
  · obtain ⟨w, hw⟩ := hg.exists_ihom_app_eq M.1 fun k => (h M N hM k).imp fun _ hs => hs.trans
      (congrArg (fun k => ((ihom.ev _).app (E.obj y)).app _ (k, M.1)) (const_app_zero k M.1))
    exact ⟨ψ'.app _ ⟨w, vertex_mem_core _ w⟩,
      (ConcreteCategory.congr_hom (NatTrans.congr_app hD' _) _).trans (Subtype.ext hw)⟩

end Stratification

open Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {𝒯 : Set (Set (Fin n))}
  {h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))} (r : SegalGamma) {X Y : Stratification n m}
  (f : X ⟶ Y) (hf : ∀ d, f.collapse d = OrderHom.id)

include hf

/-- Let `f` be a collapse map that only adds hyperplanes.  If a path joins a chain of algebras to a
chain that comes from the source of `f`, then its objects come from there. -/
theorem chainObject_mem_image {N : ((factorizationSpaces π 𝒯 h).obj (r, X)) _⦋0⦌}
    {M : ((factorizationSpaces π 𝒯 h).obj (r, Y)) _⦋0⦌}
    (hM : π₀.mk M = π₀.mk
      (((factorizationSpaces π 𝒯 h).map ((𝟙 r, f) : (r, X) ⟶ (r, Y))).app _ N)) (k) :
    chainObject M k ∈ ((opens n m).map (Quiver.Hom.op ((𝟙 r, f) : (r, X) ⟶ (r, Y))) ≫ · ≫
      (rowIndex n m ⋙ 𝒱).map ((𝟙 r, f) : (r, X) ⟶ (r, Y))) '' rowAlgebras π 𝒯 h (r, X) := by
  have hF := opens_map_eq_id.{u} r f hf
  obtain ⟨B, hB, hBk⟩ := chainObject_mem M k
  obtain ⟨A, hA, hAk⟩ := chainObject_mem N
    ((SSet.stdSimplex.map (f.index (Fin.castAdd m (Fin.last n)))).app _ k)
  obtain ⟨v, hv⟩ := exists_chainObject_map_comp (h := h) (𝒯 := 𝒯) (r, Y)
  have e₁ := (hv ((𝟙 r, f) : (r, X) ⟶ (r, Y)) N k A hAk).trans
    ((congrArg (· ≫ A) hF).trans (Category.id_comp A))
  have e₂ : chainObject M k ≫ v = B := by
    have h₀ : (SSet.stdSimplex.map ((𝟙 Y : Y ⟶ Y).index (Fin.castAdd m (Fin.last n)))).app _ k =
        k := ConcreteCategory.congr_hom (NatTrans.congr_app
          (CategoryTheory.Functor.map_id SSet.stdSimplex _) (op ⦋0⦌)) k
    have := hv (𝟙 (r, Y)) M k B (hBk.trans (congrArg (chainObject M) h₀.symm))
    rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id] at this
    exact this.trans (Category.id_comp B)
  have : Quasicategory (𝒱.obj (op (zeroIndex m))) := Operators.quasicategory_total ⟨_, _, h⟩
  refine ⟨_, ⟨B, isConstructible_iff.2 ⟨hB.1, fun s a b hab hle => ?_⟩, rfl⟩, ?_⟩
  · have key := isInvertibleEdge_chainObject_iff hM k v (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE ((copies s).monotone (RnBox.openSet_mono hle)))))
    rw [e₁, e₂] at key
    exact key.2 ((isConstructible_iff.1 hA).2 s a b hab hle)
  · refine (congrArg (· ≫ _) hF).trans ((Category.id_comp _).trans ((Category.assoc _ _ _).trans
      ((congrArg (B ≫ ·) ((𝒱.map_comp _ _).symm.trans ?_)).trans hBk)))
    exact congrArg (fun g => 𝒱.map (Quiver.Hom.op g)) (hom_zeroIndex_ext _ _)

/-- **The algebras that are constructible for fewer hyperplanes** are a union of path components of
the space of those that are constructible for all hyperplanes, and so are the chains of maps between
them. -/
theorem isHomotopyPullback_factorizationSpaces_map (hπ : ∀ l, IsSymmetricMonoidal (π.app l))
    (hi : ∀ i : Fin (n + 1 + m), n ≤ (i : ℕ) → IsIso (f.index i)) :
    IsHomotopyPullback (𝟙 _) (𝟙 _)
      ((factorizationSpaces π 𝒯 h).map ((𝟙 r, f) : (r, X) ⟶ (r, Y)))
      ((factorizationSpaces π 𝒯 h).map ((𝟙 r, f) : (r, X) ⟶ (r, Y))) := by
  let g : (r, X) ⟶ (r, Y) := (𝟙 r, f)
  have : IsIso ((opens.{u} n m).map g.op) := opens_map_eq_id r f hf ▸ IsIso.id _
  have : IsIso ((dropFunctor (n + 1) m).map f.index) :=
    (isIso_pi_iff _).2 fun i => hi _ (by simp; omega)
  have : IsIso ((rowIndex n m ⋙ 𝒱).map g) :=
    inferInstanceAs (IsIso (𝒱.map ((dropFunctor (n + 1) m).map f.index).op))
  have : IsIso (f.index (Fin.castAdd m (Fin.last n))) := hi _ (by simp)
  have : IsIso ((chainIndex n m).map g) := (isIso_op_iff _).2 ((isIso_pi_iff _).2 fun _ => this)
  have hE (x) : Quasicategory ((factorizationCategories π 𝒯 h).obj x) :=
    @quasicategory_mapsOver _ _ _ _ _ (hπ _).isCoCartesianFibration.1 _
  have hK (x) : KanComplex ((factorizationSpaces π 𝒯 h).obj x) :=
    InfinityCat.kanComplex_core ((ihom _).obj ((factorizationCategories π 𝒯 h).obj x))
  have hF : IsComponentwiseMono ((factorizationSpaces π 𝒯 h).map g) :=
    isComponentwiseMono_chains_map g (isFullInclusion_mapsOverFunctor_map (S := opens n m)
      (T := rowIndex n m ⋙ 𝒱) g) fun M N hM k => exists_mapsOverFunctor_map_app_eq
        (S := opens n m) (T := rowIndex n m ⋙ 𝒱) g _ (chainObject_mem_image r f hf hM k)
  have := FurtherProofs.FiniteSets.fibration_of_isComponentwiseMono hF
  have : Mono ((factorizationSpaces π 𝒯 h).map g) := ⟨fun _ _ => hF.eq_of_comp⟩
  exact Bridge.isHomotopyPullback_diag_of_mono _

end FactorizationHomology
