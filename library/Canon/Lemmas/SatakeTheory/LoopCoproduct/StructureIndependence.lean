import Canon.Lemmas.SatakeTheory.PinningPart2.ClassTransport
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.RepresentationStep

/-!
# Pinned identifications of a category with representations

A category with a functor to vector spaces can be identified with the representations of a pinned
group in several ways, for several monoidal structures. If the weights and the principal nilpotent
become the same subspaces and the same endomorphism of the functor, then all of them read the
endomorphisms of the functor in the same way: on an irreducible representation two of them differ by
a linear map that preserves the weights and commutes with the principal nilpotent, and such a map is
a map of representations.

## Main results

* `RootPairing.Base.WeightRep.IsSimple.isHom_of_map_sum`
* `SatakeTheory.exists_hom_of_commute_principalNilpotent`
* `SatakeTheory.conjEnd_eq_of_pinned`
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.FibreFunctor Function HopfAlgebra RootPairing

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {k : Type*}
  [Field k] {b : P.Base} {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ρ : WeightRep k b V} {σ : WeightRep k b W}

/-- A map that preserves weights and commutes with the sum of the raising operators commutes with
each of them. -/
theorem map_e_of_map_sum {g : V →ₗ[k] W} (hg : ∀ μ, ∀ x ∈ ρ.wt μ, g x ∈ σ.wt μ)
    (he : ∀ x, g (∑ i, ρ.e i x) = ∑ i, σ.e i (g x)) (i : b.support) (x : V) :
    g (ρ.e i x) = σ.e i (g x) := by
  classical
  suffices h : g ∘ₗ ρ.e i = σ.e i ∘ₗ g from LinearMap.congr_fun h x
  refine ρ.hom_ext fun μ x hx => ?_
  have hne (j : b.support) (h : j ≠ i) : μ + P.root j ≠ μ + P.root i := fun h' =>
    h (Subtype.ext (P.root.injective (add_left_cancel h')))
  have h := congrArg (σ.component (μ + P.root i)) (he x)
  rw [map_sum, map_sum, map_sum, Finset.sum_eq_single i (fun j _ hj => by
      rw [σ.component_apply_of_mem _ (hg _ _ (ρ.e_mem j μ x hx)), if_neg (hne j hj)]) (by simp),
    Finset.sum_eq_single i (fun j _ hj => by
      rw [σ.component_apply_of_mem _ (σ.e_mem j μ _ (hg μ x hx)), if_neg (hne j hj)]) (by simp),
    σ.component_apply_of_mem _ (hg _ _ (ρ.e_mem i μ x hx)), if_pos rfl,
    σ.component_apply_of_mem _ (σ.e_mem i μ _ (hg μ x hx)), if_pos rfl] at h
  exact h

/-- **An injective map of irreducible representations that preserves weights and commutes with the
sum of the raising operators is a map of representations.** -/
theorem IsSimple.isHom_of_map_sum [Fintype ι] [P.IsReduced] [CharZero k] [FiniteDimensional k V]
    [FiniteDimensional k W] (hρ : ρ.IsSimple) (hσ : σ.IsSimple) {g : V →ₗ[k] W}
    (hinj : Injective g) (hg : ∀ μ, ∀ x ∈ ρ.wt μ, g x ∈ σ.wt μ)
    (he : ∀ x, g (∑ i, ρ.e i x) = ∑ i, σ.e i (g x)) : ρ.IsHom σ g := by
  have hge := map_e_of_map_sum hg he
  have hne {x : V} (hx : x ≠ 0) : g x ≠ 0 := fun h => hx (hinj (h.trans (map_zero g).symm))
  obtain ⟨μ, v, hv, hv0⟩ := hρ.exists_singular
  obtain ⟨h, hh⟩ := hρ.exists_equiv hσ hv hv0
    (x := g v) ⟨hg μ v hv.mem, fun i => by rw [← hge, hv.e_eq_zero, map_zero]⟩ (hne hv0)
  obtain ⟨ν, z, hz, hz0⟩ := hρ.opposite.exists_singular
  have hhz : σ.opposite.IsSingular ν (h z) :=
    ⟨hh.wt_mem _ z hz.mem, fun i => (hh.map_f i z).symm.trans
      ((congrArg h (hz.e_eq_zero i)).trans (map_zero h))⟩
  have hhz0 : h z ≠ 0 := fun h' => hz0 (h.injective (h'.trans (map_zero h).symm))
  obtain ⟨c, hc⟩ : ∃ c : k, c • h z = g z := by
    rcases lowerSpan_component hhz.mem le_rfl
      (hσ.opposite.lowerSpan_eq_top hhz hhz0 ▸ Submodule.mem_top)
      (show g z ∈ σ.opposite.wt ν from hg _ z hz.mem) with h' | ⟨-, h'⟩
    · exact absurd h' (hne hz0)
    · exact Submodule.mem_span_singleton.1 h'
  have key : g = c • h.toLinearMap := by
    have hle : (⊤ : Submodule k V) ≤ LinearMap.eqLocus g (c • h.toLinearMap) := by
      rw [← hρ.opposite.lowerSpan_eq_top hz hz0]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, rfl⟩
      induction w with
      | nil => exact hc.symm
      | cons i w ih =>
        refine (hge i _).trans ((congrArg (σ.e i) ih).trans ?_)
        exact (map_smul (σ.e i) c _).trans (congrArg (c • ·) (hh.map_e i _).symm)
    exact LinearMap.ext fun x => hle Submodule.mem_top
  exact ⟨hg, hge, fun i x => by
    rw [key, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact congrArg (c • ·) (hh.map_f i x)⟩

end RootPairing.Base.WeightRep

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type w} [Field k] {B : Type w} [CommRing B] [HopfAlgebra k B]

section Pinning

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum B)]

/-- Natural families of endomorphisms of the representations of a reductive group that agree on the
irreducible ones agree. -/
theorem eq_of_forall_simple (hB : IsReductive k B) {T T' : ∀ V : FDComod k B, Module.End k V}
    (hT : ∀ {V W : FDComod k B} (f : V ⟶ W),
      FDComod.Hom.toLinearMap f ∘ₗ T V = T W ∘ₗ FDComod.Hom.toLinearMap f)
    (hT' : ∀ {V W : FDComod k B} (f : V ⟶ W),
      FDComod.Hom.toLinearMap f ∘ₗ T' V = T' W ∘ₗ FDComod.Hom.toLinearMap f)
    (h : ∀ (V : FDComod k B) [Simple V], T V = T' V) (V : FDComod k B) : T V = T' V := by
  obtain ⟨n, S, bc, hS, ⟨hbc⟩, ⟨e⟩⟩ := hB.isSemisimple_comod.isSemisimpleObject V
  have hid : ∑ i, (e.hom ≫ bc.π i) ≫ bc.ι i ≫ e.inv = 𝟙 V := by
    rw [Finset.sum_congr rfl fun i _ => show (e.hom ≫ bc.π i) ≫ bc.ι i ≫ e.inv =
        e.hom ≫ (bc.π i ≫ bc.ι i) ≫ e.inv by simp only [Category.assoc],
      ← Preadditive.comp_sum, ← Preadditive.sum_comp, Limits.IsBilimit.total hbc,
      Category.id_comp, e.hom_inv_id]
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap hid) x
  rw [FDComod.toLinearMap_sum, LinearMap.sum_apply] at hx
  rw [show x = FDComod.Hom.toLinearMap (𝟙 V) x from rfl, ← hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hS i
  set y := FDComod.Hom.toLinearMap (e.hom ≫ bc.π i) x
  refine (LinearMap.congr_fun (hT (bc.ι i ≫ e.inv)) y).symm.trans ?_
  refine Eq.trans ?_ (LinearMap.congr_fun (hT' (bc.ι i ≫ e.inv)) y)
  exact congrArg (FDComod.Hom.toLinearMap (bc.ι i ≫ e.inv)) (LinearMap.congr_fun (h (S i)) y)

variable {X : Type w} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **An injective linear map of irreducible representations of a pinned group that preserves the
weights and commutes with the principal nilpotent is a map of representations.** -/
theorem exists_hom_of_commute_principalNilpotent (hB : IsReductive k B) (P : Pinning k B X)
    {V W : FDComod k B} [Simple V] [Simple W] {g : V →ₗ[k] W} (hinj : Injective g)
    (hg : ∀ χ, ∀ x ∈ FDComod.weightSpace P.torus V χ, g x ∈ FDComod.weightSpace P.torus W χ)
    (he : ∀ x, g (PointDerivation.differential V P.principalNilpotent x) =
      PointDerivation.differential W P.principalNilpotent (g x)) :
    ∃ f : V ⟶ W, FDComod.Hom.toLinearMap f = g := by
  have := hB.1
  obtain ⟨ι₀, _, R₀, -, hred, ⟨F⟩⟩ := hB.exists_rootDecomposition P.torus_surjective fun ξ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hB hξ
  obtain ⟨b, -, hb⟩ := F.exists_hasBasedRootDatum
  have := Fintype.ofFinite ι₀
  obtain ⟨T, hT, -⟩ := P.exists_triangularFrame_borel F hb
  have hsum (M : FDComod k B) (x : M) :
      PointDerivation.differential M P.principalNilpotent x = ∑ i, (T.weightRep M).e i x := by
    rw [principalNilpotent_eq_sum P hb, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show (T.weightRep M).e i = M.lieAction (T.e i) from rfl, hT]
      rfl
  have h := (TriangularFrame.simple_iff_isSimple (F := T)).1 ‹Simple V› |>.isHom_of_map_sum
    ((TriangularFrame.simple_iff_isSimple (F := T)).1 ‹Simple W›) hinj hg fun x => by
      rw [← hsum, he, hsum]
  exact ⟨FDComod.ofHom g (TriangularFrame.mem_homSubmodule_iff.2 ⟨h.wt_mem, h.map_e, h.map_f⟩), rfl⟩

end Pinning

variable {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} k) {S S' : FDComod k B ⥤ C}
  (β : S ⋙ F ≅ FDComod.forgetModule) (β' : S' ⋙ F ≅ FDComod.forgetModule) [CharZero k]
  [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum B)] {X : Type w} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **Pinned identifications with representations read endomorphisms of the fibre functor in the
same way.** Let `(S, β)` and `(S', β')` identify a category with the representations of a pinned
group, over the forgetful functor, so that the weights and the principal nilpotent become the same
subspaces `W` and the same endomorphism `c` of the fibre functor `F`. Then an endomorphism of `F`
acts in the same way on every representation. -/
theorem conjEnd_eq_of_pinned (hB : IsReductive k B) (P : Pinning k B X) [S.IsEquivalence]
    [S'.IsEquivalence] {W : ∀ Y : C, X → Submodule k (F.obj Y)}
    (hW : ∀ {Y Z : C} (f : Y ⟶ Z) (χ : X), ∀ v ∈ W Y χ, (F.map f).hom v ∈ W Z χ) {c : F ⟶ F}
    (hw : ∀ V χ, (W (S.obj V) χ).map (β.hom.app V).hom = FDComod.weightSpace P.torus V χ)
    (hw' : ∀ V χ, (W (S'.obj V) χ).map (β'.hom.app V).hom = FDComod.weightSpace P.torus V χ)
    (hc : ∀ V, c.app (S.obj V) ≫ β.hom.app V =
      β.hom.app V ≫ ModuleCat.ofHom (PointDerivation.differential V P.principalNilpotent))
    (hc' : ∀ V, c.app (S'.obj V) ≫ β'.hom.app V =
      β'.hom.app V ≫ ModuleCat.ofHom (PointDerivation.differential V P.principalNilpotent))
    (η : F ⟶ F) (V : FDComod k B) : conjEnd F β η V = conjEnd F β' η V := by
  refine eq_of_forall_simple hB (conjEnd_natural F β η) (conjEnd_natural F β' η) (fun V _ => ?_) V
  let V' := S'.objPreimage (S.obj V)
  let θ : S'.obj V' ≅ S.obj V := S'.objObjPreimageIso (S.obj V)
  have : Simple V' := simple_obj (S ⋙ S'.inv) V
  let t : F.obj (S.obj V) ≃ₗ[k] F.obj (S'.obj V') := (F.mapIso θ.symm).toLinearEquiv
  let g : V ≃ₗ[k] V' := (overEquiv F β V).symm.trans (t.trans (overEquiv F β' V'))
  have hgx (x : F.obj (S.obj V)) : g (overEquiv F β V x) = overEquiv F β' V' (t x) := by simp [g]
  have hη (η : F ⟶ F) (x : F.obj (S.obj V)) :
      t ((η.app (S.obj V)).hom x) = (η.app (S'.obj V')).hom (t x) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (η.naturality θ.inv)) x).symm
  have hhom : ∃ f : V ⟶ V', FDComod.Hom.toLinearMap f = g.toLinearMap := by
    refine exists_hom_of_commute_principalNilpotent hB P g.injective (fun χ y hy => ?_) fun y => ?_
    · rw [← hw] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [← hw']
      exact ⟨t x, hW θ.inv χ x hx, (hgx x).symm⟩
    · obtain ⟨x, rfl⟩ := (overEquiv F β V).surjective y
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hc V)) x
      have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hc' V')) (t x)
      refine (congrArg g h.symm).trans ((hgx _).trans
        ((congrArg (overEquiv F β' V') (hη c x)).trans (h'.trans ?_)))
      exact congrArg (PointDerivation.differential V' P.principalNilpotent) (hgx x).symm
  obtain ⟨f, hf⟩ := hhom
  refine LinearMap.ext fun y => g.injective ?_
  obtain ⟨x, rfl⟩ := (overEquiv F β V).surjective y
  rw [conjEnd_overEquiv, hgx, hη, ← conjEnd_overEquiv, ← hgx]
  have h := LinearMap.congr_fun (conjEnd_natural F β' η f) (overEquiv F β V x)
  rw [hf] at h
  exact h.symm

end SatakeTheory
