import Canon.Lemmas.MainEquivalence.Isogeny.EtaleMaps
import Canon.Lemmas.MainEquivalence.Isogeny.KernelAutomorphisms
import Canon.Lemmas.MainEquivalence.Isogeny.SplitTwists
import Canon.Lemmas.MainEquivalence.Isogeny.TorsorDifference
import Canon.MainEquivalence.CentralCovering

/-!
# The map of stacks of bundles of an isogeny is a central covering

Let `G₁ ⟶ G₂` be an isogeny of connected reductive groups with kernel `F`.  Two bundles of `G₁` on a
curve with the same induced bundle differ by exactly one torsor of `F`.  Together with the lifting
of maps along thickenings and the description of the automorphisms in the kernel, this makes the map
of stacks of bundles a central covering.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_twist`: bundles with the same induced bundle.
* `SatakeTheory.MainEquivalence.exists_isCentralCovering`: the map of stacks.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsTheory.BunPicard LanglandsStatement Opposite
open _root_.MainEquivalence (IsIsogeny)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

section Torsors

variable {B : Scheme.{u}} {F G G' : Over B} [GrpObj F] [GrpObj G] [GrpObj G'] {ρ : G ⊗ F ⟶ G}
  [IsMonHom ρ] {π : G ⟶ G'} [IsMonHom π] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] [IsAffineHom G'.hom] [Flat G'.hom]
  [LocallyOfFinitePresentation G'.hom] {Y Y' : Over B} {P : SchemeTorsor G Y} {E : SchemeTorsor F Y}
  {P' : SchemeTorsor G Y'} {E' : SchemeTorsor F Y'} {e : Y ⟶ Y}
  {θ : MapOver e (inducedAlong π (twist ρ P E)) (inducedAlong π P)}
  (hθ : toInducedAlong ρ (P.prod E) ≫ toInducedAlong π (twist ρ P E) ≫ θ.hom =
    P.prodFst E ≫ toInducedAlong π P) {f : Y' ⟶ Y} (s : MapOver f E' E)
  (n : MapOver f (inducedAlong π P') (inducedAlong π P))
  {n' : (inducedAlong π (P.pullback f)).Hom (inducedAlong π P')}
  (hn : n'.hom ≫ n.hom = (inducedMapOver π (.ofPullback P f)).hom)

include hθ

/-- The twist of an inverse image maps to the torsor induced from the torsor. -/
theorem toInducedAlong_twistMap_comp :
    toInducedAlong ρ ((P.pullback f).prod E') ≫ (twistMap ρ (.ofPullback P f) s).hom ≫
        toInducedAlong π (twist ρ P E) ≫ θ.hom =
      (P.pullback f).prodFst E' ≫ toInducedAlong π (P.pullback f) ≫
        (inducedMapOver π (.ofPullback P f)).hom := by
  rw [twistMap, toInducedAlong_inducedMapOver_assoc, hθ, prodMapOver_hom_fst_assoc,
    toInducedAlong_inducedMapOver]

include s hn

/-- A map from the twist of an inverse image gives a map to the twist. -/
theorem exists_mapOver_of_hom (he : e = 𝟙 Y) (g : twist ρ (P.pullback f) E' ⟶ P')
    (hg : toInducedAlong ρ ((P.pullback f).prod E') ≫ g.hom ≫ toInducedAlong π P' =
      (P.pullback f).prodFst E' ≫ toInducedAlong π (P.pullback f) ≫ n'.hom) :
    ∃ m : MapOver f P' (twist ρ P E), (inducedMapOver π m).hom ≫ θ.hom = n.hom := by
  let m : MapOver f P' (twist ρ P E) := (MapOver.ofIso (asIso g).symm).compOver
    (twistMap ρ (.ofPullback P f) s) (Category.id_comp _)
  have hm : g.hom ≫ m.hom = (twistMap ρ (.ofPullback P f) s).hom := by
    change g.hom ≫ (inv g).hom ≫ _ = _
    rw [← Category.assoc, ← comp_hom, IsIso.hom_inv_id, id_hom, Category.id_comp]
  have h : (inducedMapOver π m).compOver θ (f' := f) (by rw [he, Category.comp_id]) = n := by
    refine mapOver_ext_of_equivariant (ρ ≫ π) (E := (P.pullback f).prod E')
      (t := toInducedAlong ρ ((P.pullback f).prod E') ≫ g.hom ≫ toInducedAlong π P') ?_ ?_ ?_
    · simp [prod_proj]
    · rw [← Category.assoc, act_toInducedAlong, Category.assoc, reassoc_of% g.act_hom,
        comp_lift_assoc, act_toInducedAlong, comp_lift_assoc]
      simp
    · change (_ ≫ _ ≫ _) ≫ (inducedMapOver π m).hom ≫ θ.hom = _
      simp only [Category.assoc, toInducedAlong_inducedMapOver_assoc, reassoc_of% hm]
      rw [toInducedAlong_twistMap_comp hθ s, reassoc_of% hg, hn]
  exact ⟨m, congrArg MapOver.hom h⟩

/-- A map to the twist gives a map from the twist of the inverse image. -/
theorem exists_hom_of_mapOver (m : MapOver f P' (twist ρ P E))
    (hm : (inducedMapOver π m).hom ≫ θ.hom = n.hom) :
    ∃ g : (twist ρ (P.pullback f) E').Hom P',
      toInducedAlong ρ ((P.pullback f).prod E') ≫ g.hom ≫ toInducedAlong π P' =
        (P.pullback f).prodFst E' ≫ toInducedAlong π (P.pullback f) ≫ n'.hom := by
  let g := m.lift (twistMap ρ (.ofPullback P f) s) (𝟙 _) (Category.id_comp _)
  have hg : g.hom ≫ m.hom = (twistMap ρ (.ofPullback P f) s).hom := MapOver.lift_hom_fst _ _ _ _
  refine ⟨⟨g.hom, g.isPullback.w.trans (Category.comp_id _), g.act_hom⟩, ?_⟩
  refine n.isPullback.hom_ext ?_ (by simp [g.isPullback.w, prod_proj])
  simp only [Category.assoc, hn]
  rw [← hm, toInducedAlong_inducedMapOver_assoc, reassoc_of% hg]
  exact toInducedAlong_twistMap_comp hθ s

end Torsors

section Bundles

variable {k : Type u} [Field k] {X F G G' : Over (Spec (CommRingCat.of k))} [GrpObj F] [GrpObj G]
  [GrpObj G'] {j : F ⟶ G} [IsMonHom j] (hj : SchemeTorsor.IsCentralPoint j) {π : G ⟶ G'}
  [IsMonHom π] [IsAffineHom F.hom] [Flat F.hom] [LocallyOfFinitePresentation F.hom]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] [IsAffineHom G'.hom]
  [Flat G'.hom] [LocallyOfFinitePresentation G'.hom] [Flat π.left] [Surjective π.left]
  [LocallyOfFinitePresentation π.left] (hπ : IsPullback (centralMul j) (fst G F) π π)

include hπ in
/-- **Two bundles with the same induced bundle** over the ground field differ by exactly one torsor
of the kernel. -/
theorem existsUnique_twist {Ξ : Type*} {ξ : Ξ → SchemeTorsor F X}
    (hξ : ∀ E : SchemeTorsor F X, ∃! i, Nonempty (E.Hom (ξ i))) :
    haveI := isMonHom_centralMul hj
    ∀ {θ : ∀ i, bunStackMap X π ⟶ (bunTwist (centralMul j) (ξ i)).comp (bunStackMap X π)},
      (∀ i (A : BunPoint X G),
        toInducedAlong (centralMul j) (A.torsor.prod ((ξ i).pullback (fst X _))) ≫
            toInducedAlong π (twist (centralMul j) A.torsor ((ξ i).pullback (fst X _))) ≫
              (BunPoint.Hom.torsor ((θ i).toNatTrans.app A)).hom =
          A.torsor.prodFst ((ξ i).pullback (fst X _)) ≫ toInducedAlong π A.torsor) →
      ∀ {a b : BunPoint X G}, Function.Bijective (algebraMap k b.algebra) →
        ∀ n : (bunStackMap X π).obj a ⟶ (bunStackMap X π).obj b,
          ∃! i, ∃ g : (bunTwist (centralMul j) (ξ i)).obj a ⟶ b,
            (θ i).toNatTrans.app a ≫ (bunStackMap X π).map g = n := by
  have := isMonHom_centralMul hj
  intro θ hθ a b hb n
  let S (A : BunPoint X G) := (algSpec (CommRingCat.of k)).obj (op A.algebra)
  let ν : a.algebra ⟶ b.algebra := (BunPoint.Hom.map n :)
  let f : X ⊗ S b ⟶ X ⊗ S a := X ◁ (algSpec (CommRingCat.of k)).map ν.op
  let n₁ : MapOver f (inducedAlong π b.torsor) (inducedAlong π a.torsor) :=
    (BunPoint.Hom.torsor n :)
  have hf : f ≫ fst X (S a) = fst X (S b) := whiskerLeft_fst _ _
  have : IsIso (fst X (S b)) :=
    have : IsIso (CommRingCat.ofHom (algebraMap k b.algebra)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 hb
    have : IsIso (S b).hom :=
      inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap k b.algebra))))
    have : IsIso ((Over.forget _).map (fst X (S b))) :=
      inferInstanceAs (IsIso (Limits.pullback.fst X.hom (S b).hom))
    isIso_of_reflects_iso _ (Over.forget _)
  let n₂ : MapOver (𝟙 _) (inducedAlong π (a.torsor.pullback f)) (inducedAlong π b.torsor) :=
    n₁.lift (inducedMapOver π (.ofPullback a.torsor f)) (𝟙 _) (Category.id_comp f)
  let n' : (inducedAlong π (a.torsor.pullback f)).Hom (inducedAlong π b.torsor) :=
    ⟨n₂.hom, n₂.isPullback.w.trans (Category.comp_id _), n₂.act_hom⟩
  have hn : n'.hom ≫ n₁.hom = (inducedMapOver π (.ofPullback a.torsor f)).hom :=
    MapOver.lift_hom_fst _ _ _ (Category.id_comp f)
  have hmap (i : Ξ) : BunPoint.Hom.map ((θ i).toNatTrans.app a) = 𝟙 a.algebra :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (BunPoint.toAlgebra X G') ((inducedFunctor X π).obj a)
      ((inducedFunctor X π).obj ((twistFunctor (centralMul j) (ξ i)).obj a)) (𝟙 a.algebra)
        ((θ i).toNatTrans.app a) ((θ i).isHomLift' a)).symm
  have he (i : Ξ) : X ◁ (algSpec (CommRingCat.of k)).map
      (BunPoint.Hom.map ((θ i).toNatTrans.app a)).op = 𝟙 (X ⊗ S a) :=
    (congrArg (fun x : a.algebra ⟶ a.algebra =>
      X ◁ (algSpec (CommRingCat.of k)).map x.op) (hmap i)).trans (by simp [S])
  obtain ⟨E, g, hg⟩ := exists_twist_hom hj hπ (P := a.torsor.pullback f) (P' := b.torsor) (n := n')
  obtain ⟨i, ⟨r⟩, hi⟩ := hξ (E.pullback (inv (fst X (S b))))
  refine ⟨i, ?_, fun i' ⟨⟨v, m⟩, hm⟩ => hi i' ?_⟩
  · let s₁ : MapOver (fst X (S b)) E (E.pullback (inv (fst X (S b)))) :=
      (MapOver.ofPullback E (inv (fst X (S b)))).lift (.idMap E rfl) (fst X (S b))
        (IsIso.hom_inv_id _)
    let s : MapOver f E ((ξ i).pullback (fst X (S a))) :=
      (MapOver.ofPullback (ξ i) (fst X (S a))).lift
        (s₁.compOver (.ofIso (asIso r)) (Category.comp_id _)) f hf
    obtain ⟨m, hm⟩ := exists_mapOver_of_hom (hθ i a) s n₁ hn (he i) g hg
    exact ⟨⟨ν, m⟩, BunPoint.Hom.ext ((congrArg (· ≫ ν) (hmap i)).trans (Category.id_comp ν)) hm⟩
  · have hv : v = ν := ((Category.id_comp v).symm.trans
      (congrArg (· ≫ v) (hmap i').symm)).trans (congrArg (fun x => BunPoint.Hom.map x) hm :)
    subst hv
    let s : MapOver f ((ξ i').pullback (fst X (S b))) ((ξ i').pullback (fst X (S a))) :=
      pullbackFstMap (ξ i') _
    obtain ⟨g', hg'⟩ := exists_hom_of_mapOver (hθ i' a) s n₁ hn m
      (congrArg (fun x => (BunPoint.Hom.torsor x).hom) hm :)
    obtain ⟨r'⟩ := nonempty_hom_of_twist_hom hj hπ hg hg'
    let s₁ : MapOver (𝟙 X) (E.pullback (inv (fst X (S b)))) (ξ i') :=
      (MapOver.ofPullback E (inv (fst X (S b)))).compOver ((MapOver.ofIso (asIso r')).compOver
        (MapOver.ofPullback (ξ i') (fst X (S b))) (Category.id_comp _)) (IsIso.inv_hom_id _)
    exact ⟨(s₁.toIso rfl).hom⟩

end Bundles

section Isogenies

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The map of stacks of bundles of an isogeny is a central covering**: its translations are the
twists by the torsors of the kernel.  The twist by a torsor with a section is the identity. -/
theorem exists_isCentralCovering (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) (hj : SchemeTorsor.IsCentralPoint (kernelInclusion P₁ f)) {Ξ : Type*}
    (ξ : Ξ → SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range))) X)
    (hξ : ∀ E : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range))) X,
      ∃! i, Nonempty (E.Hom (ξ i))) :
    haveI := isMonHom_centralMul hj
    ∃ θ : ∀ i, bunStackMap X (isogenyHom φ) ⟶
        (bunTwist (centralMul (kernelInclusion P₁ f)) (ξ i)).comp (bunStackMap X (isogenyHom φ)),
      IsCentralCovering (bunCentre (X := X) hj) θ ∧
        ∀ i (s : X ⟶ (ξ i).tot), s ≫ (ξ i).proj = 𝟙 X →
          ∃ σ : BasedFunctor.id (bunStack X (hopfGroup k H₁)).toBasedCategory ⟶
              bunTwist (centralMul (kernelInclusion P₁ f)) (ξ i),
            ∀ a, (bunStackMap X (isogenyHom φ)).map (σ.toNatTrans.app a) =
              (θ i).toNatTrans.app a := by
  have := isMonHom_centralMul hj
  have := h.finite_quotient
  obtain ⟨hπ, _, _, _⟩ := isPullback_centralMul h₁ h₂ h
  have := mono_of_isPullback hπ
  have := AddMonoidAlgebra.etale_of_finite k (Λ₁ ⧸ f.range)
  have := Algebra.FormallyUnramified.isReduced_of_field k (AddMonoidAlgebra k (Λ₁ ⧸ f.range))
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : Surjective X.hom := ⟨Function.surjective_to_subsingleton _⟩
  choose θ hθ using fun i => exists_twistTransformation hj hπ.w (ξ i)
  exact ⟨θ,
    { map_centre := fun z b => bunStackMap_map_centralHom hj hπ.w z b
      map_translation := fun i z b => bunTwist_map_centralHom hj (ξ i) z b
      eq_one := fun {b} hb {_} hz =>
        have : Nontrivial (BunPoint.algebra b) := hb
        eq_one_of_centralHom_eq_id hj hz
      exists_idempotents := fun h' => exists_idempotents_of_map_eq hj hπ h'
      exists_lift := fun p hp hp₀ g₀ n hn => exists_lift_isogeny h₁ h₂ h p hp hp₀ g₀ n hn
      existsUnique_translation := fun hb n => existsUnique_twist hj hπ hξ hθ hb n },
    fun i _ hs => exists_transformation_of_section hj (ξ i) hs (hθ i)⟩

end Isogenies

end SatakeTheory.MainEquivalence

end
