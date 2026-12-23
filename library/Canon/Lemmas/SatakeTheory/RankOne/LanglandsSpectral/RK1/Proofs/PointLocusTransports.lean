import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasMembers
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.PointLocus
import Canon.Lemmas.LanglandsSpectral.ICN.PartMaps
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.CotangentEtale
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.ChartAtlas.Localisation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Proofs.SmoothPointsLifts

/-!
# Transports into an open with an initial point

Let every point of a left fibration over animated algebras give a point of a scheme in `π₀` of
its algebra.  A transport along a map bijective on `H₀` has both ends over an open or neither; if
the open has an initial point over a smooth algebra, two points with one such transport there are
in one component.

## Main results

* `LanglandsSpectral.mem_pointLocus_of_transports`
* `LanglandsSpectral.π₀_mk_eq_of_mem_pointLocus_of_nullTests`
* `LanglandsSpectral.π₀_mk_eq_of_mem_pointLocus`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry InfinityCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry
open CommDGAlgCat
open SSet (leftFibrations overFibreMap edgeClass hoObj)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral _root_.DerivedGeometry.CellExtension

/-- Homotopic edges go to one arrow of a category. -/
theorem homEquiv_map_eq_of_edgeClass_eq {C : Type (u + 1)} [Category.{u} C] {B : SSet.{u + 1}}
    [SSet.Quasicategory B] (π : B ⟶ nerve C) {x y : B _⦋0⦌} {e e' : SSet.Edge x y}
    (h : edgeClass e = edgeClass e') : nerve.homEquiv (e.map π) = nerve.homEquiv (e'.map π) := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e (SSet.Edge.id y) e').2
    ((congrArg (edgeClass e ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans h))
  refine Eq.trans ?_ (nerve.homEquiv_comp (t.map π))
  rw [SSet.Edge.map_id]
  exact ((congrArg (nerve.homEquiv (e.map π) ≫ ·) (nerve.homEquiv_id _)).trans
    (Category.comp_id _)).symm

variable {k : Type u} [Field k] [CharZero k]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {W : Over (animatedAlgebras k : SSet.{u + 1})}
  {s : ∀ x, (algSpec (CommRingCat.of k)).obj
    (op (pointRing (animatedAlgebras.piZero k) W.hom x)) ⟶ X}
  (hs : ∀ x y (d : SSet.Edge x y),
    (algSpec (CommRingCat.of k)).map (pointMap (animatedAlgebras.piZero k) W.hom d).op ≫ s x =
      s y)
  {U : Set X.left} {A B : CommDGAlgCat.{u} k} (hA : ∀ j < 0, A.obj.deg j = ⊥)
  (hB : ∀ j < 0, B.obj.deg j = ⊥) {g : A ⟶ B} (hg : Function.Bijective (homologyZeroMap g))

include hA hB hg in
/-- An edge over a map bijective on `H₀` is bijective on the rings of its ends. -/
theorem bijective_pointMap_of_resolvedClass {x y : W.left _⦋0⦌} (ε : SSet.Edge x y)
    {e : SSet.Edge (resolvedPoint A) (resolvedPoint B)} (he : W.hom.app _ ε.edge = e.edge)
    (hc : edgeClass e = resolvedClass g) :
    Function.Bijective (pointMap (animatedAlgebras.piZero k) W.hom ε).hom := by
  have := animatedAlgebras.quasicategory k
  have hP : RingHom.RespectsIso (fun f => Function.Bijective f) :=
    ⟨fun _ j h => j.bijective.comp h, fun _ j h => h.comp j.bijective⟩
  have h₁ := (mapZeroHomology_iff_homologyZeroMap hP (resolutionMap g)).2
    (bijective_homologyZeroMap_resolutionMap hB hA hg)
  have h₂ := (piZeroMap_algebraEdge_iff hP (R := resolvedAlgebra A) (S := resolvedAlgebra B)
    (resolutionMap g)).2 h₁
  have h₃ := (animatedAlgebras.homEquiv_map_piZero_iff hP (resolutionEdge g)).2 h₂
  have h₄ := homEquiv_map_eq_of_edgeClass_eq (animatedAlgebras.piZero k)
    (e := e) (e' := resolutionEdge g) hc
  rw [← h₄] at h₃
  have h₅ := (animatedAlgebras.homEquiv_map_piZero_iff hP e).1 h₃
  rw [← he] at h₅
  exact nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
    (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) => Function.Bijective f.hom)
    (ε.map (W.hom ≫ animatedAlgebras.piZero k)) h₅

include hs hA hB hg in
/-- The source of a transport over a map bijective on `H₀` is over an open with the target. -/
theorem mem_pointLocus_of_transports {x : (algebraFibre W A) _⦋0⦌}
    {y : (algebraFibre W B) _⦋0⦌} (h : Transports (resolvedClass g) x y)
    (hy : (pullback.fst _ _ : _ ⟶ W.left).app _ y ∈ pointLocus s U) :
    (pullback.fst _ _ : _ ⟶ W.left).app _ x ∈ pointLocus s U := by
  obtain ⟨ε, e, he, hc⟩ := h
  rintro _ ⟨q, rfl⟩
  let φ := (pointMap (animatedAlgebras.piZero k) W.hom ε).hom.toRingHom
  let j := RingEquiv.ofBijective φ (bijective_pointMap_of_resolvedClass hA hB hg ε he hc)
  obtain ⟨q', rfl⟩ := (PrimeSpectrum.comapEquiv j.symm).surjective q
  exact hy ⟨q', (apply_left_comap hs ε q').symm⟩

omit [CharZero k] hs in
/-- A transport between points over an open is one in that open. -/
theorem transports_fullPart_pointLocus {a b : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    {c : hoObj a ⟶ hoObj b} {x : (pullback W.hom (SSet.const (X := Δ[0]) a)) _⦋0⦌}
    {y : (pullback W.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌} (h : Transports c x y)
    {x' : (pullback (fullPart W (pointLocus s U)).hom (SSet.const (X := Δ[0]) a)) _⦋0⦌}
    {y' : (pullback (fullPart W (pointLocus s U)).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌}
    (hx : (overFibreMap (fullPartι W (pointLocus s U)) a).app _ x' = x)
    (hy : (overFibreMap (fullPartι W (pointLocus s U)) b).app _ y' = y) :
    Transports c x' y' := by
  subst hx hy
  obtain ⟨ε, e, he, hc⟩ := h
  exact ⟨SSet.Edge.mk ⟨ε.edge, edge_mem_fullSubcomplex_of_mem
      (ε.ofEq (fst_app_overFibreMap (fullPartι W _) x')
        (fst_app_overFibreMap (fullPartι W _) y'))
      ((vertex_mem_fullSubcomplex_iff _).1
        ((pullback.fst _ _ : _ ⟶ (fullPart W (pointLocus s U)).left).app _ x').2)
      ((vertex_mem_fullSubcomplex_iff _).1
        ((pullback.fst _ _ : _ ⟶ (fullPart W (pointLocus s U)).left).app _ y').2)⟩
      (Subtype.ext (ε.src_eq.trans (fst_app_overFibreMap (fullPartι W _) x')))
      (Subtype.ext (ε.tgt_eq.trans (fst_app_overFibreMap (fullPartι W _) y'))), e, he, hc⟩

include hs hA hB hg in
/-- **Points with one transport into an open with an initial point are in one component**, if this
point is over an algebra for whose resolution the tests of positive degree are null. -/
theorem π₀_mk_eq_of_mem_pointLocus_of_nullTests (hW : leftFibrations W.hom) (C : Type u)
    [CommRing C] [Algebra k C]
    (hC : ∀ (GA : FreeGenerators (Factorization.extension (fromGround (ofAlgebra k C))).total)
      (j : ℕ), 1 ≤ j →
        NullTests (Factorization.extension (fromGround (ofAlgebra k C))).incl GA.classZero j)
    {i : (fullPart W (pointLocus s U)).left _⦋0⦌} (hi : IsStronglyInitial i)
    (hiC : (fullPart W (pointLocus s U)).hom.app _ i =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm (CommAlgCat.of k C)))
    {x x' : (algebraFibre W A) _⦋0⦌} {y : (algebraFibre W B) _⦋0⦌}
    (hx : Transports (resolvedClass g) x y) (hx' : Transports (resolvedClass g) x' y)
    (hy : (pullback.fst _ _ : _ ⟶ W.left).app _ y ∈ pointLocus s U) :
    SSet.π₀.mk x = SSet.π₀.mk x' := by
  have := animatedAlgebras.quasicategory k
  let P := pointLocus s U
  have hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P := fun a b e => pointLocus_edge hs e
  have lift : ∀ {v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
      (z : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌),
      (pullback.fst _ _ : _ ⟶ W.left).app _ z ∈ P →
      ∃ z' : (pullback (fullPart W P).hom (SSet.const (X := Δ[0]) v)) _⦋0⦌,
        (overFibreMap (fullPartι W P) v).app _ z' = z := fun {v} z hz => by
    obtain ⟨z', hz'⟩ := exists_fibre_point (W := fullPart W P)
      (⟨_, (vertex_mem_fullSubcomplex_iff _).2 hz⟩ : (fullPart W P).left _⦋0⦌)
      (hom_app_fst z)
    exact ⟨z', fibre_point_ext ((fst_app_overFibreMap (fullPartι W P) z').trans
      (congrArg Subtype.val hz'))⟩
  obtain ⟨x₁, rfl⟩ := lift x (mem_pointLocus_of_transports hs hA hB hg hx hy)
  obtain ⟨x₂, rfl⟩ := lift x' (mem_pointLocus_of_transports hs hA hB hg hx' hy)
  obtain ⟨y₁, rfl⟩ := lift y hy
  have h := π₀_mk_eq_of_transports_of_nullTests C hC (isEquivalence_toAnimated (k := k))
    (leftFibrations_fullPart hW hP) hi hiC hA hB hg
    (transports_fullPart_pointLocus hx rfl rfl) (transports_fullPart_pointLocus hx' rfl rfl)
  have := congrArg (SSet.mapπ₀ (overFibreMap (fullPartι W P) (resolvedPoint A))) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this

include hs hA hB hg in
/-- **Points with one transport into an open with an initial point over a smooth algebra are in
one component.** -/
theorem π₀_mk_eq_of_mem_pointLocus (hW : leftFibrations W.hom) (C : Type u) [CommRing C]
    [Algebra k C] [Algebra.Smooth k C] {i : (fullPart W (pointLocus s U)).left _⦋0⦌}
    (hi : IsStronglyInitial i)
    (hiC : (fullPart W (pointLocus s U)).hom.app _ i =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm (CommAlgCat.of k C)))
    {x x' : (algebraFibre W A) _⦋0⦌} {y : (algebraFibre W B) _⦋0⦌}
    (hx : Transports (resolvedClass g) x y) (hx' : Transports (resolvedClass g) x' y)
    (hy : (pullback.fst _ _ : _ ⟶ W.left).app _ y ∈ pointLocus s U) :
    SSet.π₀.mk x = SSet.π₀.mk x' :=
  π₀_mk_eq_of_mem_pointLocus_of_nullTests hs hA hB hg hW C (fun GA _ hj =>
    nullTests_of_isFlatMap_of_smooth GA (isSemifree_groundAlgebra k) (isFlatMap_resolution_incl C)
      (smooth_mapZeroHomology_resolution_incl C) hj) hi hiC hx hx' hy

end SatakeTheory.RankOne.LanglandsSpectral

end
