import Canon.Lemmas.ClassicalLanglands.SquareRoot.RhoPositive
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ImmersedFamilies
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitFamilies
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.IrrelevantOrbits
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ReachedSupport
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ReachedPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual

/-!
# The support of equivariant crystals on the affine Grassmannian

A crystal on the affine Grassmannian vanishes as soon as it does at the points of immersed families
of loops that have all rational points.  The orbits of the root points of a character are such
families.  An equivariant crystal with value zero at `t ^ ν` vanishes on the orbit of `t ^ ν`.

## Main results

* `SatakeTheory.MainEquivalence.zeroOver_of_families`: immersed families.
* `SatakeTheory.MainEquivalence.IsEquivariantCrystal.zeroColours_avoiding`: equivariant crystals.
* `SatakeTheory.MainEquivalence.IsEquivariantCrystal.zeroColours`: equivariant crystals on one orbit.
-/

universe u

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry LanglandsTheory HopfAlgebra
  LanglandsSatake LanglandsSpectral SatakeTheory.OneLabel LanglandsStatement InfinityCat.Operators
open DerivedGeometry.ClassicalPrestack (affineLine classicalPointAt deRhamMap fiberProductSnd
  ofFunctorMap)
open LanglandsTheory.Kashiwara (pointsLandingIn)
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

section Families

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) (P : BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M : Crystals (framedChains k H 1)}

include hH P ρ in
/-- **Crystals on the affine Grassmannian are seen on immersed families** with all rational
points. -/
theorem zeroOver_of_families {Λ : Type*} (v : LoopGroup k H k) {A : Λ → CommAlgCat.{u} k}
    (U : ∀ a, LoopGroup k H (A a))
    (hU : ∀ N, ∃ s : Finset Λ, (∀ a ∈ s, ∃ h : OneLabel.HasLevel ρ N
        (constantLoop k H (A a) v * U a), IsImmersion (windowPoint h)) ∧
      ∀ g : LoopGroup k H k, ρ.IsBounded N (v * g) → ∃ a ∈ s, ∃ f : A a →ₐ[k] k,
        (pointsMap k H (mapCoeffAlgHom f) (U a))⁻¹ * g ∈ (ArcGroup.toLoopGroup k H k).range)
    {O : Set (framedChains k H 1).obj} (hO : ∀ {a b : (framedChains k H 1).obj},
      (a ⟶ b) → a ∈ O → b ∈ O) (hM : ∀ a, ZeroOver (O ∩ reachedBy (U a)) M) : ZeroOver O M := by
  classical
  intro y hy n
  set c : FramedChain k H 1 := classicalPointAt y with hc
  have hred : _root_.IsReduced c.base := Kashiwara.isReduced_obj_classicalPointAt y
  obtain ⟨N, hN⟩ := exists_hasLevel ρ (constantLoop k H c.base v * c.loop 0)
  have hx := hN N le_rfl
  obtain ⟨s, hs, hcov⟩ := hU N
  choose hl himm using hs
  let Φ := (LoopFamily.ofLoop (c.loop 0)).point
  let q := ofFunctorMap (coyonedaEquiv.symm (loopPointOver hx) :
    coyoneda.obj (op c.base) ⟶ (Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient N k))
  let C (a : s) : Set (ρ.latticeAmbient N k).left := Set.range (windowPoint (hl a a.2))
  have hC (a : s) : IsLocallyClosed (C a) := (himm a a.2).isLocallyClosed_range
  have h0 : ZeroOver (pointsLandingIn q (⋃ a ∈ Finset.univ, C a)) ((crystalPullback Φ).obj M) := by
    refine zeroOver_biUnion q hC (fun a y' hy' n' => ?_) _
    refine (homologyVanishes_crystalPullback_iff Φ M y' n').2 (hM a _ ?_ n')
    rw [classicalPointAt_dgPointsMap]
    have hred' := Kashiwara.isReduced_obj_classicalPointAt y'
    revert hy' hred'
    generalize classicalPointAt y' = c'
    obtain ⟨R, φ⟩ := c'
    intro hy' hred'
    have e2 : pointsMap k H (mapCoeffAlgHom φ.hom) (constantLoop k H c.base v * c.loop 0) =
        constantLoop k H (c.push φ).base v * (c.push φ).loop 0 := by
      rw [map_mul, ← DiscChange.loops_ofUnit_one φ (c.loop 0)]
      exact congrArg (· * _) (map_constantLoop k H φ v)
    have hφ : OneLabel.HasLevel ρ N (constantLoop k H (c.push φ).base v * (c.push φ).loop 0) :=
      e2 ▸ hx.map φ.hom
    have := himm a a.2
    have hred'' : _root_.IsReduced R := hred'
    obtain ⟨f, hf⟩ := exists_value_of_range_subset (hl a a.2) hφ (by
      have e3 {g g' : LoopGroup k H R} (e : g = g') (h : OneLabel.HasLevel ρ N g)
          (h' : OneLabel.HasLevel ρ N g') :
          Set.range (windowPoint h) = Set.range (windowPoint h') := by subst e; rfl
      exact (e3 e2.symm hφ (hx.map φ.hom)).trans_subset
        ((pointRange_loopPointOver hx φ).symm.trans_subset hy'))
    have e : Φ.obj ⟨R, φ⟩ = c.push φ := LoopFamily.point_obj_eq_push c φ
    rw [e]
    exact ⟨hO (c.toPush φ) hy, ⟨R, CommAlgCat.ofHom f⟩,
      LoopFamily.nonempty_point_hom (U a) (c.push φ) (CommAlgCat.ofHom f) hf⟩
  refine zeroOver_reached Φ (O := Set.univ) (fun _ _ => trivial) (fun y' _ n' => h0 y' ?_ n') y
    ⟨⟨c.base, 𝟙 _⟩, trivial, ?_⟩ n
  · generalize classicalPointAt y' = c'
    obtain ⟨R, φ⟩ := c'
    have (a : s) := himm a a.2
    refine (pointRange_loopPointOver hx φ).trans_subset
      ((range_windowPoint_subset_iUnion hH P (fun a : s => hl a a.2) (fun g hg => ?_) _).trans ?_)
    · obtain ⟨a, ha, f, hf⟩ := hcov g hg
      exact ⟨⟨a, ha⟩, f, hf⟩
    · simp [C]
  · refine LoopFamily.nonempty_point_hom (c.loop 0) c (𝟙 _) ?_
    rw [← DiscChange.loops_ofUnit_one, DiscChange.ofUnit_id_one, DiscChange.loops_id,
      inv_mul_cancel]
    exact one_mem _

end Families

section Equivariant

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι : Type u} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y}
  {b : D.P.Base} {m : ι → ℤ} {e : sheafColours (affineLine k).deRham}
  {W : sheafColours (framedChains k H 1).deRham} {A : CommAlgCat.{u} k}

/-- **Equivariant crystals that vanish at a loop** vanish at its products with the root points. -/
theorem IsEquivariantCrystal.zeroColours_x_mul (hW : IsEquivariantCrystal D b m e W)
    {g : LoopGroup k H A} (hg : zeroColours (reachedBy g) W) {i : ι} {n : ℤ}
    (hin : D.IsPosAffine b i (n + m i)) (a : A) :
    zeroColours (reachedBy (D.x i (HahnSeries.single n a) * g)) W := by
  obtain ⟨t⟩ := hW i n (hin.imp id fun h => ⟨h.1.symm, h.2⟩)
  let O : Set ((affineLine k).prod (framedChains k H 1)).obj := {P | P.snd ∈ reachedBy g}
  have hO {a b : ((affineLine k).prod (framedChains k H 1)).obj} (f : a ⟶ b) (ha : a ∈ O) :
      b ∈ O := mem_reachedBy_of_hom f.snd ha
  refine zeroColours_anti ?_ (zeroColours_reached ((rootLine D i n).translate 1) hO
    (ObjectProperty.prop_of_iso _ t.symm (zeroColours_tensor_right hO
      (zeroColours_pullback (fiberProductSnd _ _) (fun _ h => h) hg) _)))
  rintro Q ⟨z, h⟩
  refine ⟨(ClassicalPrestack.prodLift (functionMap a) (LoopFamily.ofLoop g).point).obj z,
    ⟨z, ⟨𝟙 _⟩⟩, ?_⟩
  have e : ((rootLine D i n).translate 1).obj ((ClassicalPrestack.prodLift (functionMap a)
      (LoopFamily.ofLoop g).point).obj z) =
      (LoopFamily.ofLoop (D.x i (HahnSeries.single n a) * g)).point.obj z := by
    obtain ⟨R, φ⟩ := z
    refine congrArg (FramedChain.mk R) (funext fun j => ?_)
    refine Eq.trans ?_ (map_mul ((DiscChange.ofUnit φ 1).loops H) _ _).symm
    refine congrArg₂ _ ?_ ?_
    · rw [DiscChange.loops_ofUnit_one]
      refine Eq.trans ?_ (D.map_x _ i _).symm
      exact congrArg (D.x i) (CellDatum.mapCoeff_single φ.hom n a).symm
    · have e (h : LoopGroup k H R) : (DiscChange.ofUnit (𝟙 R) 1).loops H h = h := by
        rw [DiscChange.ofUnit_id_one, DiscChange.loops_id]
      exact e _
  rwa [e]

/-- **Equivariant crystals that vanish at a translation** vanish at its products with root
points. -/
theorem IsEquivariantCrystal.zeroColours_cellLoop (hW : IsEquivariantCrystal D b m e W) {ν : Y}
    (hν : IsZero (loopValue W (D.tpow (ofAdd ν)))) {n : ℕ} {r : Fin n → ι × ℤ}
    (hr : ∀ a, D.IsPosAffine b (r a).1 ((r a).2 + m (r a).1)) (c : Fin n → A) :
    zeroColours (reachedBy (D.cellLoop r ν c)) W := by
  have key (L : List (Fin n)) : zeroColours (reachedBy
      ((L.map fun a => D.x (r a).1 (HahnSeries.single (r a).2 (c a))).prod *
        constantLoop k H A (D.tpow (ofAdd ν)))) W := by
    induction L with
    | nil =>
      rw [List.map_nil, List.prod_nil, one_mul]
      refine zeroColours_anti ?_ (zeroColours_reached (LoopFamily.ofGround (D.tpow (ofAdd ν))).point
        (O := Set.univ) (fun _ _ => trivial) (zeroColours_of_isZero hν _))
      rintro Q ⟨⟨R, φ⟩, h⟩
      refine ⟨R, trivial, ?_⟩
      have e : (LoopFamily.ofGround (D.tpow (ofAdd ν))).point.obj R =
          (LoopFamily.ofLoop (constantLoop k H A (D.tpow (ofAdd ν)))).point.obj ⟨R, φ⟩ :=
        congrArg (FramedChain.mk R) (funext fun _ => (DiscChange.loops_ofUnit_one _ _).trans
          ((map_constantLoop k H φ _).symm.trans (DiscChange.loops_ofUnit_one _ _).symm))
      rwa [e]
    | cons a L ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc]
      exact hW.zeroColours_x_mul ih (hr a) _
  rw [CellDatum.cellLoop, CellDatum.monomialLoop, List.ofFn_eq_map]
  exact key _

end Equivariant

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u}
  [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {m : ι → ℤ}
  {e : sheafColours (affineLine k).deRham} {W : sheafColours (framedChains k H 1).deRham}

include hH hroot hev htor hpos in
/-- **An equivariant crystal vanishes off the orbits of the translations where its values are not
zero.** -/
theorem IsEquivariantCrystal.zeroColours_avoiding (ρ : MatrixRealisation k H)
    (hW : IsEquivariantCrystal D b m e W) {q : ℤ} (hq : 0 < q) {w : X →+ ℤ}
    (hw : ∀ i, D.P.root' i w = q * m i) {B : Set (X →+ ℤ)}
    (hB : ∀ ν ∈ B, ∀ j ∈ b.support, 0 < m j + D.P.root' j ν)
    (h0 : ∀ ν ∉ B, IsZero (loopValue W (D.tpow (ofAdd ν)))) : zeroColours (Kashiwara.avoiding _
      {Q | ∃ ν ∈ B, ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q)}) W := by
  obtain ⟨v, d, U, hU, hν⟩ := exists_orbitFamilies hH D F hroot hev htor b hpos ρ hq hw
  have : (toSheafColours (framedChains k H 1).deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor (framedChains k H 1).deRham)
  let i := (toSheafColours (framedChains k H 1).deRham).objObjPreimageIso W
  let A (l : X →+ ℤ) : CommAlgCat.{u} k := .of k (MvPolynomial (Fin (d l)) k)
  refine ⟨_, zeroOver_of_families hH P ρ v (A := A) U hU mem_avoiding_of_hom fun l => ?_, ⟨i⟩⟩
  obtain ⟨ν, ⟨n, r, c, hr, hc⟩, h⟩ := hν l
  by_cases hνB : ν ∈ B
  · obtain ⟨f, hf⟩ := h (hB ν hνB)
    have hsub : reachedBy (A := A l) (U l) ⊆
        reachedBy (A := .of k (MvPolynomial (D.OrbitIndex b m ν) k))
          (D.orbitLoop b m ν k * constantLoop k H (.of k _) (D.tpow (ofAdd ν))) := by
      refine (reachedBy_subset ?_).trans (reachedBy_map_subset (A' := A l) f _)
      have e := map_constantLoop k H (CommAlgCat.ofHom f) (D.tpow (ofAdd ν))
      rw [map_mul, show pointsMap k H (mapCoeffAlgHom f) (constantLoop k H
        (.of k (MvPolynomial (D.OrbitIndex b m ν) k)) (D.tpow (ofAdd ν))) = _ from e]
      exact hf
    exact fun y hy => zeroOver_subsingleton y (not_nontrivial_iff_subsingleton.1 fun hn =>
      hy.1 _ (𝟙 _) hn ⟨ν, hνB, hsub hy.2⟩)
  · have hsub := reachedBy_subset (A := A l) hc
    have h1 := zeroOver_of_zeroColours i (hW.zeroColours_cellLoop (A := A l) (h0 ν hνB) hr c)
    exact fun y hy => h1 y (hsub hy.2)

include hH hroot hev htor hpos in
/-- The same for the sum of the residues. -/
theorem IsEquivariantCrystal.zeroColours_height (ρ : MatrixRealisation k H)
    (hW : IsEquivariantCrystal D b b.height e W) {B : Set (X →+ ℤ)}
    (hB : ∀ ν ∈ B, b.IsDominantCoweight ν)
    (h0 : ∀ ν ∉ B, IsZero (loopValue W (D.tpow (ofAdd ν)))) : zeroColours (Kashiwara.avoiding _
      {Q | ∃ ν ∈ B, ∃ z, Nonempty ((orbitPoint D b b.height ν).obj z ⟶ Q)}) W :=
  hW.zeroColours_avoiding hH F hroot hev htor hpos ρ two_pos
    b.toLinearMap_root_sum_posCoroot (fun ν hν j hj => by
      rw [b.height_one_of_mem_support hj]
      exact Int.lt_add_one_iff.2 (hB ν hν j hj) |>.trans_eq (add_comm _ _)) h0

include hH hroot hev htor hpos in
/-- **An equivariant crystal with values zero at `t ^ ν` for all dominant `ν` but one** vanishes off
the orbit of this one. -/
theorem IsEquivariantCrystal.zeroColours (he : IsCharacterSheaf e)
    (hW : IsEquivariantCrystal D b b.height e W) {κ : X →+ ℤ}
    (hκ : ∀ ν, b.IsDominantCoweight ν → ν ≠ κ → IsZero (loopValue W (D.tpow (ofAdd ν)))) :
    OneLabel.zeroColours (Kashiwara.avoiding _
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height κ).obj z ⟶ Q)}) W := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  refine zeroColours_anti (fun Q hQ => ?_) (hW.zeroColours_height hH F hroot hev htor hpos ρ
    (B := {ν | b.IsDominantCoweight ν ∧ ν = κ}) (fun _ h => h.1) fun ν hν => ?_)
  · exact fun a f ha ⟨_, h, hz⟩ => hQ a f ha (h.2 ▸ hz)
  · by_cases h : b.IsDominantCoweight ν
    · exact hκ ν h fun h' => hν ⟨h, h'⟩
    · exact hW.isZero_loopValue he h

end SatakeTheory.MainEquivalence
