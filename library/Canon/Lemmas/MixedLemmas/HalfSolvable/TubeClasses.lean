/-
Intersection numbers of the classes of embedded surfaces with duals.
-/
import Canon.Lemmas.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.TopologicalTheories.CG.Piece.TubeCocycle
import Canon.Lemmas.TopologicalTheories.Rho.Solution.SurfaceClasses
import Canon.Lemmas.MixedLemmas.HalfSolvable.LiftedTube
import Canon.Lemmas.MixedLemmas.HalfSolvable.PieceIntersection
import Canon.Lemmas.TopManifold.FramingCocycle

/-!
# Intersection numbers of embedded surfaces with duals

Let `L_i` and `D_i` be framed surfaces of an oriented 4-manifold `W` such that `L_i` meets `D_i`
transversely in one point and none of the other surfaces.  Suppose that the tubes of the `L_i`
lift to a covering `E` of `W`.  The intersection number with `L_i` is a cocycle carried by its tube,
and the class `l_i` of `E` dual to the lifted cocycle comes from the lifted tube.  Then

* the intersection number of `l_i` with a translate of `l_j` is zero: the lifted tubes are disjoint
  from the translates, except for a tube and itself, which has disjoint parallel copies;
* the images of the `l_i` in `W` have the classes of the `D_i`, up to signs, as duals;
* the class `l_i` is carried by a lift of the surface `L_i`.

The covering may be `W` itself.

## Main result

* `MixedLemmas.HalfSolvable.exists_tubeClasses`: the classes of the covering.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold Manifold.IsHomologyIntersectionForm

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The second integral homology of a space. -/
abbrev H₂ (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of X)

/-- The map on second homology. -/
abbrev push₂ (f : C(X, Y)) : H₂ X →ₗ[ℤ] H₂ Y :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom f)).hom

/-- Pushing along a composite. -/
theorem push_comp_apply (g : C(Y, Z)) (f : C(X, Y)) (x : H₂ X) :
    push₂ (g.comp f) x = push₂ g (push₂ f x) := by
  rw [push₂, TopCat.ofHom_comp, Functor.map_comp]
  rfl

/-- Pull-backs of relative cocycles. -/
theorem map_mem_relativeCocycles {S : Set X} {T : Set Y} (f : C(X, Y)) (hf : MapsTo f S T)
    {φ : singularCochain Y ℤ 2} (hφ : φ ∈ relativeCocycles ℤ Y ℤ T 2) :
    singularCochainMap ℤ ℤ 2 f φ ∈ relativeCocycles ℤ X ℤ S 2 :=
  (relativeCocycleMap ℤ ℤ 2 f hf ⟨φ, hφ⟩).2

/-- The value of a pulled back cocycle on a class is the value on the image. -/
theorem singularCocycleEval_push (f : C(X, Y)) (φ : singularCocyclesB ℤ Y ℤ 2)
    (ψ : singularCocyclesB ℤ X ℤ 2)
    (h : (ψ : singularCochain X ℤ 2) = singularCochainMap ℤ ℤ 2 f φ) (u : H₂ X) :
    singularCocycleEval ℤ 2 φ (push₂ f u) = singularCocycleEval ℤ 2 ψ u := by
  have e : singularCohomologyB.map ℤ ℤ 2 f (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ψ := by
    rw [singularCohomologyB.map_mk]
    exact congrArg _ (Subtype.ext ((coe_singularCocycleMap ℤ ℤ 2 f φ).trans h.symm))
  have k := singularCohomologyB.kronecker_map (R := ℤ) f (Submodule.Quotient.mk φ) u
  rw [e] at k
  exact k.symm

/-- A relative cocycle vanishes on the classes that come from the subset. -/
theorem singularCocycleEval_push_eq_zero {S : Set Y} {α : singularCochain Y ℤ 2}
    (hα : α ∈ relativeCocycles ℤ Y ℤ S 2) (f : C(X, Y)) (hf : ∀ x, f x ∈ S) (u : H₂ X) :
    singularCocycleEval ℤ 2 ⟨α, hα.2⟩ (push₂ f u) = 0 := by
  rw [singularCocycleEval_push f ⟨α, hα.2⟩ 0 (funext fun σ =>
    (mem_relativeCochains_iff_forall.1 hα.1 _ fun t => by
      rw [toMap_singularSimplexMap]
      exact hf _).symm)]
  exact LinearMap.congr_fun (map_zero (singularCocycleKronecker (X := X) (A := ℤ) ℤ 2)) u

/-- The classes of a product with the plane come from every parallel copy. -/
theorem push_copy {S : Type} [TopologicalSpace S] (v : Framing.Plane)
    (x : H₂ (S × Framing.Plane)) :
    push₂ (⟨fun q => (q.1, v), by fun_prop⟩ : C(S × Framing.Plane, S × Framing.Plane)) x = x := by
  have h : (⟨fun q => (q.1, v), by fun_prop⟩ : C(S × Framing.Plane, S × Framing.Plane)).Homotopic
      (ContinuousMap.id _) :=
    ⟨{ toFun := fun q => (q.2.1, (1 - (q.1 : ℝ)) • v + (q.1 : ℝ) • q.2.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun q => by simp
       map_one_left := fun q => by simp }⟩
  have h1 := congrArg ModuleCat.Hom.hom (singularHomologyFunctor_map_eq_of_homotopic
    (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 (f := TopCat.ofHom _) (g := TopCat.ofHom _) h)
  rw [push₂, h1]
  show (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (𝟙 (TopCat.of (S × Framing.Plane)))).hom x = x
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- **The classes of the lifted tubes.** -/
theorem exists_tubeClasses {W E : Type} [TopologicalSpace W] [TopologicalSpace E] [T2Space W]
    [T2Space E] (hV : IsOpen (manifoldInterior (2 + 2) W)) {o : Orientation (2 + 2) W}
    {O : singularChain ↥(manifoldInterior (2 + 2) W) (2 + 2) →
      ↥(manifoldInterior (2 + 2) W) → Prop} (hO : IsOrientation O)
    (hOo : ∀ z x, O z x → relChainClass {x}ᶜ (2 + 2) z = (o.toFun x).val) {p : C(E, W)}
    {π : C(↥(manifoldInterior (2 + 2) E), ↥(manifoldInterior (2 + 2) W))}
    {o' : Orientation (2 + 2) E} (hπp : ∀ e, (π e : W) = p e) (hπ : IsLocalHomeomorph π)
    (hint : ∀ e, p e ∈ manifoldInterior (2 + 2) W → e ∈ manifoldInterior (2 + 2) E)
    (ho' : ∀ z e, pullbackOrientation π O z e →
      relChainClass {e}ᶜ (2 + 2) z = (o'.toFun e).val) {n n' : ℕ}
    (hlift : ∀ (T : Type) [TopologicalSpace T] [PathConnectedSpace T] [LocallyPathConnectedSpace T]
      (f : C(T, W)) (s : T),
        (FundamentalGroup.map f s).range ≤ derivedSeries (FundamentalGroup W (f s)) n →
          ∃ F : C(T, E), p.comp F = f)
    {k : ℕ} {S : Fin k ⊕ Fin k → Set W} {d : Fin k → H₂ W}
    (hL : ∀ j, IsFramedDerivedSurface n (S (.inl j)))
    (hD : ∀ j, IsFramedDerivedSurface n' (S (.inr j))) (hd : ∀ j, IsSurfaceClass (S (.inr j)) (d j))
    (hS : (∀ i, MeetOnceTransversely (S (.inl i)) (S (.inr i))) ∧
      ∀ i t, t ≠ .inl i → t ≠ .inr i → Disjoint (S (.inl i)) (S t)) :
    ∃ (l : Fin k → H₂ E) (u : Fin k → ℤ),
      (∀ i j (t : E ≃ₜ E), (∀ e, p (t e) = p e) → (t = 1 ∨ ∀ e, t e ≠ e) →
        IsIntersectionNumber o' (l i) (push₂ (t : C(E, E)) (l j)) 0) ∧
      (∀ i j, IsIntersectionNumber o (push₂ p (l i)) (u j • d j) (if i = j then 1 else 0)) ∧
      ∀ i, ∃ (F : C(S (.inl i), E)) (c : H₂ (S (.inl i))), (∀ s, p (F s) = s) ∧
        push₂ F c = l i := by
  classical
  -- the lifted tubes
  choose hcomp ν νE hν hνE hπν hcore using fun j =>
    exists_lifted_tube hV hπ hπp hint hlift (hL j)
  let ι : C(↥(manifoldInterior (2 + 2) W), W) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιE : C(↥(manifoldInterior (2 + 2) E), E) := ⟨Subtype.val, continuous_subtype_val⟩
  have hνW : ∀ j, IsOpenEmbedding (ι.comp (ν j)) := fun j =>
    hV.isOpenEmbedding_subtypeVal.comp (hν j)
  have hT2 : ∀ j, T2Space (↥(S (.inl j)) × Framing.Plane) := fun j => inferInstance
  let A : ∀ j, Set (↥(S (.inl j)) × Framing.Plane) := fun j => univ ×ˢ {0}
  have hA : ∀ j, IsCompact (A j) := fun j =>
    haveI := hcomp j
    isCompact_univ.prod isCompact_singleton
  -- the intersection numbers with the Lagrangian, as cocycles of `W`, of the tubes and of `E`
  have hτ := fun j => haveI := hcomp j
    Framing.exists_cocycle_degree (ι.comp (ν j)) (hνW j) ℤ 0 (A := S (.inl j)) (by
      rintro _ ⟨s, rfl⟩
      exact mem_of_eq_of_mem (hcore j s) s.2)
  choose τ hτ hτd using hτ
  have hα : ∀ j, singularCochainMap ℤ ℤ 2 ι (τ j) ∈
      relativeCocycles ℤ ↥(manifoldInterior (2 + 2) W) ℤ (ν j '' A j)ᶜ 2 := fun j =>
    map_mem_relativeCocycles ι (S := (ν j '' A j)ᶜ) (T := (S (.inl j))ᶜ) (fun x hx hxS =>
      hx ⟨(⟨x, hxS⟩, 0), ⟨mem_univ _, rfl⟩, Subtype.ext (hcore j ⟨x, hxS⟩)⟩) (hτ j)
  have hβ : ∀ j, singularCochainMap ℤ ℤ 2 (ν j) (singularCochainMap ℤ ℤ 2 ι (τ j)) ∈
      relativeCocycles ℤ (↥(S (.inl j)) × Framing.Plane) ℤ (A j)ᶜ 2 := fun j =>
    map_mem_relativeCocycles (ν j) (S := (A j)ᶜ) (T := (ν j '' A j)ᶜ) (fun x hx hxA =>
      hx ((hν j).injective.mem_set_image.1 hxA)) (hα j)
  choose αE hαEd hαEA hαEv using fun j => FarTopology.CG.exists_pushedCochain (hνE j) (hA j)
    (hβ j).2 (mem_relativeCochains_iff_isVanishingOn.1 (hβ j).1)
  have hαE : ∀ j, αE j ∈
      relativeCocycles ℤ ↥(manifoldInterior (2 + 2) E) ℤ (νE j '' A j)ᶜ 2 := fun j =>
    ⟨mem_relativeCochains_iff_isVanishingOn.2 (hαEA j), hαEd j⟩
  -- the dual classes of the tubes
  choose μ hμ using fun j => exists_isOrientedFundamentalChain
    (hO.pullback (hν j).isLocalHomeomorph) (hA j)
  choose x hx using fun j => exists_isCapClass (p := 2) (q := 2) (hβ j) (hμ j).1
  -- the classes of the duals of the Lagrangian in the interior
  have hDV : ∀ j, S (.inr j) ⊆ range ι := fun j s hs =>
    ⟨⟨s, IsFramedSurface.subset_compl_boundary (hD j) hs⟩, rfl⟩
  choose z hz hzS hzb using fun j => FarTopology.Rho.exists_surfaceCycle (hd j)
  choose w hw using fun j => exists_singularChainPush_eq_of_isEmbedding (f := ι)
    IsEmbedding.subtypeVal (singularChainsIn_mono (hDV j) 2 (hzS j))
  have hwd : ∀ j, singularChainBoundary _ 2 (w j) = 0 := fun j =>
    singularChainPush_injective 1 (f := ι) Subtype.val_injective
      ((singularChainBoundary_singularChainPush 2 ι (w j)).symm.trans (by rw [hw, hz, map_zero]))
  let y : Fin k → H₂ ↥(manifoldInterior (2 + 2) W) := fun j =>
    cycleClass ℤ (singularChainComplexB ℤ _) 2 ((singularChainLinearEquivFinsupp ℤ _ 2).symm (w j))
  have hy : ∀ j, push₂ ι (y j) = d j := fun j => by
    refine (homologyMap_cycleClass_symm ι (w j) (hwd j)).trans ?_
    rw [hw, hzb]
  have hval : ∀ i j, singularCocycleEval ℤ 2 ⟨_, (hα i).2⟩ (y j) =
      Finsupp.linearCombination ℤ (τ i) (z j) := fun i j => by
    refine (kronecker_mk_cycleClass_symm (⟨_, (hα i).2⟩ : singularCocyclesB ℤ _ ℤ 2) (w j)
      (hwd j)).trans ?_
    rw [← hw]
    exact linearCombination_singularCochainMap_eq (R := ℤ) 2 ι (τ i) (w j)
  have hne : ∀ i j, i ≠ j → Finsupp.linearCombination ℤ (τ i) (z j) = 0 := fun i j hij =>
    linearCombination_eq_zero_of_mem_relativeCochains (hτ i).1 (singularChainsIn_mono
      (fun s hs hs' => disjoint_left.1 (hS.2 i (.inr j) Sum.inr_ne_inl fun h =>
        hij (Sum.inr_injective h).symm) hs' hs) 2 (hzS j))
  have hunit : ∀ j, IsUnit (Finsupp.linearCombination ℤ (τ j) (z j)) := fun j => by
    have := hcomp j
    obtain ⟨q, hq, Φ, hΦs, hΦL, hΦD⟩ := (hS.1 j).symm
    have hrange : range (fun s => ι.comp (ν j) (s, 0)) = S (.inl j) := by
      rw [show (fun s => ι.comp (ν j) (s, 0)) = Subtype.val from funext (hcore j)]
      exact Subtype.range_coe
    rw [hτd j _ (hz j), hzb]
    exact Framing.isUnit_degree_of_transverse (ι.comp (ν j)) (hνW j) (hd _)
      (by rw [hrange, hq]) Φ hΦs hΦL (by rw [hrange]; exact hΦD)
  let u : Fin k → ℤ := fun j => Finsupp.linearCombination ℤ (τ j) (z j)
  refine ⟨fun j => push₂ (ιE.comp (νE j)) (x j), u, fun i j t hpt ht => ?_, fun i j => ?_,
    fun i => ⟨⟨fun s => νE i (s, 0), by fun_prop⟩, push₂ ⟨Prod.fst, continuous_fst⟩ (x i),
      fun s => ?_, ?_⟩⟩
  · -- the translates of a tube are disjoint from the core of another, up to a parallel copy
    let g : C(↥(S (.inl j)) × Framing.Plane, ↥(manifoldInterior (2 + 2) E)) :=
      ⟨fun q => ⟨t (νE j q), hint _ (by rw [hpt, ← hπp]; exact (π _).2)⟩, by fun_prop⟩
    have hdisj : ∃ v : Framing.Plane, ∀ s, g (s, v) ∈ (νE i '' A i)ᶜ := by
      have hW : ∀ s v s', νE i (s', 0) = g (s, v) → (s' : W) = ν j (s, v) := fun s v s' h => by
        rw [← hcore i s', ← hπν i, h, ← hπν j, hπp, hπp]
        exact hpt _
      by_cases hij : i = j
      · subst hij
        obtain rfl | hn := ht
        · obtain ⟨v, hv⟩ := exists_ne (0 : Framing.Plane)
          refine ⟨v, fun s => ?_⟩
          rintro ⟨⟨s', v'⟩, ⟨-, rfl⟩, h⟩
          refine hv (congrArg Prod.snd ((hνE i).injective (?_ : νE i (s', 0) = νE i (s, v)))).symm
          rw [h]
          exact Subtype.ext rfl
        · refine ⟨0, fun s => ?_⟩
          rintro ⟨⟨s', v'⟩, ⟨-, rfl⟩, h⟩
          have hs : s' = s := Subtype.ext ((hW s 0 s' h).trans (hcore i s))
          subst hs
          exact hn (νE i (s', 0)) (congrArg Subtype.val h).symm
      · refine ⟨0, fun s => ?_⟩
        rintro ⟨⟨s', v'⟩, ⟨-, rfl⟩, h⟩
        refine disjoint_left.1 (hS.2 i (.inl j) (fun h => hij (Sum.inl_injective h).symm)
          Sum.inl_ne_inr) s'.2 ?_
        rw [hW s 0 s' h, hcore j]
        exact s.2
    obtain ⟨v, hv⟩ := hdisj
    have h0 : singularCocycleEval ℤ 2 ⟨αE i, (hαE i).2⟩ (push₂ g (x j)) = 0 := by
      rw [← push_copy v (x j), ← push_comp_apply]
      exact singularCocycleEval_push_eq_zero (hαE i) _ (fun q => hv q.1) (x j)
    have h1 := isIntersectionNumber_of_isCapClass (o := o') ho' (hνE i).injective
      (mapsOrientation_pullbackOrientation_of_comp_eq (hνE i).injective (hνE i).isOpenMap (hπν i))
      (hA i) (hμ i) (hαE i) (x := x i)
      (by rw [show singularCochainMap ℤ ℤ 2 (νE i) (αE i) = _ from funext (hαEv i)]; exact hx i)
      (push₂ g (x j))
    rw [h0] at h1
    have h2 : push₂ ιE (push₂ g (x j)) =
        push₂ (t : C(E, E)) (push₂ (ιE.comp (νE j)) (x j)) := by
      rw [← push_comp_apply, ← push_comp_apply]
    exact h2 ▸ h1
  · -- the intersection numbers with the duals
    have h1 := isIntersectionNumber_of_isCapClass (o := o) hOo
      (hν i).injective (mapsOrientation_pullbackOrientation_self hO (hν i).injective) (hA i) (hμ i)
      (hα i) (hx i) (u j • y j)
    have h2 : push₂ (ι.comp (ν i)) (x i) = push₂ p (push₂ (ιE.comp (νE i)) (x i)) := by
      rw [← push_comp_apply]
      exact congrArg (fun f => push₂ f (x i)) (ContinuousMap.ext fun q =>
        (congrArg Subtype.val (hπν i q)).symm.trans (hπp _))
    have h3 : push₂ ι (u j • y j) = u j • d j := by rw [map_zsmul, hy]
    have h4 : singularCocycleEval ℤ 2 ⟨_, (hα i).2⟩ (u j • y j) = if i = j then 1 else 0 := by
      rw [map_zsmul, hval]
      split_ifs with hij
      · subst hij
        exact Int.isUnit_mul_self (hunit i)
      · rw [hne i j hij, smul_zero]
    rw [h4] at h1
    exact (congrArg₂ (IsIntersectionNumber o · · _) h2 h3).mp h1
  · exact (hπp _).symm.trans ((congrArg Subtype.val (hπν i (s, 0))).trans (hcore i s))
  · refine Eq.trans ?_ (congrArg (push₂ (ιE.comp (νE i))) (push_copy 0 (x i)))
    rw [← push_comp_apply, ← push_comp_apply]

end MixedLemmas.HalfSolvable
