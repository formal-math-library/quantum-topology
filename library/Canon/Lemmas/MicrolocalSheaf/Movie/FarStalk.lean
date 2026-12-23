import Canon.Lemmas.MicrolocalSheaf.Assembly.TimeChange
import Canon.Lemmas.MicrolocalSheaf.Manifold.LineEquivalence
import Canon.Lemmas.MicrolocalSheaf.Movie.Basic

/-!
# Stalks of the slices of a movie

The slices of an object at two times have the same stalk at a point with a neighbourhood over which
its micro-support lies in the zero section.

## Main results

* `CategoryTheory.Functor.IsEquivalenceOn.nonempty_iso`: functors that agree after an equivalence of
  classes.
* `MicrolocalSheaf.nonempty_movieStalkIso`: stalks of the slices.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace CategoryTheory.Functor

variable {C D T : Type*} [Category C] [Category D] [Category T] [HasShift C ℤ] {F : C ⥤ D}
  {P : ObjectProperty C} {Q : ObjectProperty D}

/-- Functors that agree after an equivalence of classes agree on the second class. -/
theorem IsEquivalenceOn.nonempty_iso (h : F.IsEquivalenceOn P Q) {A B : D ⥤ T}
    (α : F ⋙ A ≅ F ⋙ B) : Nonempty (Q.ι ⋙ A ≅ Q.ι ⋙ B) := by
  choose X hX e using fun Y : Q.FullSubcategory => h.exists_obj Y.1 Y.2
  refine ⟨NatIso.ofComponents (fun Y => A.mapIso (e Y).some.symm ≪≫ α.app (X Y) ≪≫
    B.mapIso (e Y).some) fun {Y Y'} f => ?_⟩
  obtain ⟨φ, hφ⟩ := (h.isHomBijective _ _ (hX Y) (hX Y')).map_bijective.2
    ((e Y).some.hom ≫ Q.ι.map f ≫ (e Y').some.inv)
  have h1 := α.hom.naturality φ
  simp only [comp_map, hφ, map_comp, Category.assoc] at h1
  rw [← cancel_epi (A.map (e Y).some.hom)]
  simpa [← map_comp, ← map_comp_assoc] using h1 =≫ B.map (e Y').some.hom

end CategoryTheory.Functor

namespace MicrolocalSheaf

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SecondCountableTopology M] (k : Type u) [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

/-- **Stalks of the slices of a movie**: the slices at two times have isomorphic stalks at a point
with a neighbourhood over which there are no covectors of the class. -/
theorem nonempty_movieStalkIso {T : Opens ℝ} {a b : ℝ} (hT : (T : Set ℝ) = Ioo a b) (c d : T)
    {Γ : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (M × T))} {m : M} {W : Opens M}
    (hm : m ∈ W) (hW : ∀ Q ∈ Γ, Q.proj.1 ∉ W) :
    Nonempty ((microClass (k := k) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) Γ).ι ⋙
        derivedPullback k (movieSlice M c) ⋙ derivedStalk k m ≅
      (microClass (k := k) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) Γ).ι ⋙
        derivedPullback k (movieSlice M d) ⋙ derivedStalk k m) := by
  obtain ⟨φ, -⟩ := exists_timeDiffeomorph hT c
  obtain ⟨s, rfl⟩ := φ.surjective c
  obtain ⟨t, rfl⟩ := φ.surjective d
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace E W
  let j : TopCat.of (W × ℝ) ⟶ TopCat.of (M × T) :=
    TopCat.ofHom ⟨Prod.map Subtype.val φ, continuous_subtype_val.prodMap φ.continuous⟩
  have hj : IsSmoothOpenEmbedding (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) j :=
    (IsSmoothOpenEmbedding.subtypeVal W).prodMap (.of_inverse (h := φ.symm)
      (φ.contMDiff.of_le (by simp)) (φ.symm.contMDiff.of_le (by simp)) φ.symm_apply_apply
        φ.apply_symm_apply)
  let P := microClass (k := k) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) Γ
  let Q := microClass (k := k) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))
    (lineLift (∅ : Set (Manifold.CotangentBundle 𝓘(ℝ, E) W)))
  have hmem (G : P.FullSubcategory) : Q ((derivedPullback k j).obj G.1) := by
    refine ⟨(hj.microClass_derivedPullback G.2).1,
      (hj.microClass_derivedPullback G.2).2.trans (union_subset_union_left _ ?_)⟩
    rintro p ⟨q, hq, hqp, -⟩
    refine absurd ?_ (hW q hq)
    rw [hqp]
    exact p.proj.1.2
  obtain ⟨α⟩ := (isEquivalenceOn_projMap (k := k) (I := 𝓘(ℝ, E)) (N := W) ∅).nonempty_iso
    (derivedPullbackStalkIso (R := k) (projMap W) ((⟨m, hm⟩ : W), s) ≪≫
      (derivedPullbackStalkIso (R := k) (projMap W) ((⟨m, hm⟩ : W), t)).symm)
  let L := Q.lift (P.ι ⋙ derivedPullback k j) hmem
  have β (r : ℝ) : P.ι ⋙ derivedPullback k (movieSlice M (φ r)) ⋙ derivedStalk k m ≅
      L ⋙ Q.ι ⋙ derivedStalk k (X := TopCat.of (W × ℝ)) ((⟨m, hm⟩ : W), r) :=
    Functor.isoWhiskerLeft _ (derivedPullbackStalkIso (movieSlice M (φ r)) m ≪≫
      (derivedPullbackStalkIso j ((⟨m, hm⟩ : W), r)).symm)
  exact ⟨β s ≪≫ Functor.isoWhiskerLeft L α ≪≫ (β t).symm⟩

end MicrolocalSheaf
