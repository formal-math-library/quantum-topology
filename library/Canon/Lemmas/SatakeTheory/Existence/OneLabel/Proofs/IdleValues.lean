import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalPointMap
import Canon.Lemmas.LanglandsStatement.AmbientLevelZero
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeFunctor
import Canon.Lemmas.SatakeTheory.Values.Proofs.StandardPoints
import Canon.Lemmas.SatakeTheory.Values.ResolvedReduction

/-!
# Values at the points whose loop is an arc

The crystal of a stable system has at a point of level `N` the homology of the crystal on the
lattice ambient.  A loop that is an arc has the base point of the ambient, so the values there come
from one complex of vector spaces, without homology in positive degrees if the crystal on the
ambient is perverse coconnective.

## Main results

* `SatakeTheory.OneLabel.LatticeCrystals.homologyVanishes_toCrystals_iff`
* `SatakeTheory.OneLabel.LatticeCrystals.homologyVanishes_toCrystals`
-/

noncomputable section

universe u v w x y

open CategoryTheory Opposite AlgebraicGeometry LanglandsStatement LanglandsTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open DerivedGeometry.Prestack (valueTuple)
open LanglandsTheory.CrystalPoint (dgPoint schemePrestack toDgPoints valueTuple_pullback_deRhamMap)

namespace SatakeTheory.OneLabel

section Levels

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}

theorem hasLevel_zero_one (R : CommAlgCat.{u} k) : HasLevel ρ 0 (1 : LoopGroup k H R) := by
  have h : HasPoleOrder ρ 0 (1 : LoopGroup k H R) := fun j a b l hl => by
    rw [matrix_one, Matrix.one_apply]
    split
    · exact HahnSeries.coeff_single_of_ne (by simp at hl; omega)
    · rfl
  exact ⟨h, inv_one (G := LoopGroup k H R) ▸ h⟩

theorem HasLevel.of_zero {R : Type u} [CommRing R] [Algebra k R] {g : LoopGroup k H R}
    (hg : HasLevel ρ 0 g) : ∀ N, HasLevel ρ N g
  | 0 => hg
  | N + 1 => (hg.of_zero N).succ

/-- Arcs over different algebras have the same point. -/
theorem map_loopPointOver_of_zero {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {g : LoopGroup k H R}
    {g' : LoopGroup k H S} (hg : HasLevel ρ 0 g) (hg' : HasLevel ρ 0 g') (N : ℕ) :
    (algSpec (.of k)).map φ.op ≫ loopPointOver (hg.of_zero N) = loopPointOver (hg'.of_zero N) := by
  induction N with
  | zero => exact (ρ.isTerminalAmbientZero k).hom_ext _ _
  | succ N ih =>
    rw [← loopPointOver_ambientInclusion (hg.of_zero N),
      ← loopPointOver_ambientInclusion (hg'.of_zero N), ← Category.assoc, ih]

end Levels

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {I : Type v}
  {T : ClassicalPrestack k} {ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I}
  {ρ : MatrixRealisation k H} {N : ℕ} {i j : I}

/-- The point of the lattice ambient under a point of level `N`. -/
def windowPointAt {z : CrystalPoint T} (hz : ofLevel ℓ ρ N i j z.pt) :
    CrystalPoint (windowPoints ρ N) :=
  ⟨z.alg, windowAt hz, (ℓ.w_obj z.pt).trans z.p_pt⟩

section Values

variable {Y Z : ClassicalPrestack k} (n : ℤ)

/-- The values of a pullback at a point are those at its image. -/
private theorem vanishes_pullback_iff (F : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory) (M : Crystals Y)
    (z : CrystalPoint Z) :
    (∀ a, ((valueTuple Z.deRham ((crystalPullback F).obj M).as.as (dgPoint z)).obj
        a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((valueTuple Y.deRham M.as.as (dgPoint ((CrystalPoint.mapPoints F).obj z))).obj
        a).toDGModule.HomologyVanishes n := by
  have e : valueTuple Z.deRham ((crystalPullback F).obj M).as.as (dgPoint z) = _ :=
    valueTuple_pullback_deRhamMap F M.as.as z
  rw [e]

/-- The values of isomorphic crystals. -/
private theorem vanishes_iff_of_iso {M M' : Crystals Y} (e : M ≅ M') (z : CrystalPoint Y) :
    (∀ a, ((valueTuple Y.deRham M.as.as (dgPoint z)).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((valueTuple Y.deRham M'.as.as (dgPoint z)).obj a).toDGModule.HomologyVanishes n :=
  forall_homologyVanishes_iff_of_hoObj_iso (F := M.as.as) (F' := M'.as.as) e (dgPoint z) n

end Values

variable {𝒞 : Type w} [Category* 𝒞]

/-- The values of a window functor at the points of its level. -/
theorem WindowFunctor.homologyVanishes_iff {m : ℕ} {hm : 2 * N ≤ m}
    {C : 𝒞 ⥤ Crystals (windowPoints ρ N)} (S : WindowFunctor ρ ℓ i j hm C) (c : 𝒞)
    {z : CrystalPoint T} (hz : ofLevel ℓ ρ N i j z.pt) (n : ℤ) :
    (∀ a, ((valueTuple T.deRham (S.functor.obj c).as.as (dgPoint z)).obj
        a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((valueTuple (windowPoints ρ N).deRham (C.obj c).as.as (dgPoint (windowPointAt hz))).obj
        a).toDGModule.HomologyVanishes n := by
  let q : CrystalPoint (levelChains ℓ ρ N i j) := ⟨z.alg, ⟨z.pt, hz⟩, z.p_pt⟩
  have e₀ := vanishes_pullback_iff n (restrictPointsι T (ofLevel ℓ ρ N i j) ofLevel_of_hom)
    (S.functor.obj c) q
  have e₁ := vanishes_pullback_iff n (levelWindow ℓ ρ i j hm) (S.descended.obj c) q
  have e₂ := vanishes_pullback_iff n (windowAtlas ρ hm) (S.descended.obj c) (windowPointAt hz)
  have e : (CrystalPoint.mapPoints (levelWindow ℓ ρ i j hm)).obj q =
    (CrystalPoint.mapPoints (windowAtlas ρ hm)).obj (windowPointAt hz) := rfl
  rw [e] at e₁
  exact e₀.symm.trans ((vanishes_iff_of_iso n (S.iso.app c) q).trans
    (e₁.trans (e₂.symm.trans (vanishes_iff_of_iso n (S.descendedIso.app c) (windowPointAt hz)))))

variable (ρ N) in
/-- The point of the trivial loop. -/
def basePoint : CrystalPoint (windowPoints ρ N) :=
  ⟨.of k k, ⟨(resolvedReduction k).obj (.of k k), loopPointOver ((hasLevel_zero_one _).of_zero N)⟩,
    rfl⟩

/-- The points of arcs lie over that of the trivial loop. -/
def fromBasePoint {z : CrystalPoint T} (hz : ofLevel ℓ ρ 0 i j z.pt) :
    basePoint ρ N ⟶ windowPointAt (ℓ := ℓ) (i := i) (j := j) (z := z) (hz.of_zero N) where
  alg := CommAlgCat.ofHom (Algebra.ofId k z.alg)
  pt := ⟨(resolvedReduction k).map (CommAlgCat.ofHom (Algebra.ofId k z.alg)) ≫
    eqToHom ((ℓ.w_obj z.pt).trans z.p_pt).symm,
    map_loopPointOver_of_zero _ (hasLevel_zero_one _) hz N⟩
  p_pt := (Category.id_comp _).symm

namespace LatticeCrystals

variable {C : ℕ → Type w} [∀ n, Category.{x} (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  {P : ∀ n, ObjectProperty (C n)} {hP : ∀ n M, P n M → P (n + 1) ((F n).obj M)}
  (L : LatticeCrystals ρ hP) {R : Type y} [CommRing R] [∀ n, Preadditive (C n)]
  [∀ n, Linear R (C n)] [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {A : (eventually R F P).FullSubcategory} (h : LevelFunctors.start A ≤ N) {z : CrystalPoint T}

/-- **The values of the crystal of a stable system** are those of its members. -/
theorem homologyVanishes_toCrystals_iff (hz : ofLevel ℓ ρ N i j z.pt) (n : ℤ) :
    (∀ a, ((valueTuple T.deRham ((L.toCrystals ℓ i j R).obj A).as.as (dgPoint z)).obj
        a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((valueTuple (windowPoints ρ N).deRham
        ((L.crystal N).obj ⟨_, LevelFunctors.mem h⟩).as.as (dgPoint (windowPointAt hz))).obj
          a).toDGModule.HomologyVanishes n :=
  (forall_homologyVanishes_iff_of_hoObj_iso ((L.levelFunctors ℓ i j).compare A N h) _ n).trans
    ((L.spread ℓ i j N).homologyVanishes_iff _ hz n)

/-- The crystals of stable systems have no homology in a degree at the points whose loop is an arc,
when those of the members have none at the point of the trivial loop. -/
theorem homologyVanishes_toCrystals_of_basePoint {n : ℤ} (hn : ∀ a, ((valueTuple
      (windowPoints ρ N).deRham ((L.crystal N).obj ⟨_, LevelFunctors.mem h⟩).as.as
        (dgPoint (basePoint ρ N))).obj a).toDGModule.HomologyVanishes n)
    (hz : ofLevel ℓ ρ 0 i j z.pt) :
    ∀ a, ((valueTuple T.deRham ((L.toCrystals ℓ i j R).obj A).as.as (dgPoint z)).obj
      a).toDGModule.HomologyVanishes n := by
  let f := fromBasePoint (N := N) hz
  exact (L.homologyVanishes_toCrystals_iff h (hz.of_zero N) n).2
    (Prestack.homologyVanishes_of_flatEdge _ ((nerve.edgeMk f).map (toDgPoints _))
      (R := resolvedObj k (.of k k)) (S := resolvedObj k z.alg)
      (φ := resolutionMap ((degreeZeroAlgebras k).map f.alg)) (isFlatMap_resolvedObj f.alg
        ((RingHom.flat_algebraMap_iff (R := k) (S := z.alg)).2 inferInstance))
      (CrystalPoint.algebra_edgeMk f) hn)

/-- **The crystals of stable systems have no homology in positive degrees at the points whose loop
is an arc**, if those of the members are coconnective. -/
theorem homologyVanishes_toCrystals [IsAlgClosed k]
    (hC : ((L.crystal N).obj ⟨_, LevelFunctors.mem h⟩).as.as ∈
      perverseCoconnective (windowPoints ρ N)) (hz : ofLevel ℓ ρ 0 i j z.pt) {n : ℤ} (hn : 0 < n) :
    ∀ a, ((valueTuple T.deRham ((L.toCrystals ℓ i j R).obj A).as.as (dgPoint z)).obj
      a).toDGModule.HomologyVanishes n := by
  refine L.homologyVanishes_toCrystals_of_basePoint h ((mem_perverseCoconnective_iff _).1 hC
    (basePoint ρ N) (inferInstanceAs (Algebra.Smooth k k)) (inferInstanceAs (IsDomain k))
      (fun b _ => ?_) 0 (ringKrullDim_eq_zero_of_field k) n (by simpa using hn)) hz
  have : Subsingleton ((resolvedReduction k).obj (.of k k) ⟶ (windowPoints ρ N).p.obj b) :=
    ⟨fun f g => (cancel_epi (resolvedReductionOfReduced (.of k k)).inv).1
      (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _))⟩
  exact @Subtype.finite _ (@Finite.of_subsingleton _ this) _

/-- **The restriction to a scheme of points whose loop is an arc** has no homology in positive
degrees at the smooth charts. -/
theorem chartsVanish_toCrystals [IsAlgClosed k]
    (hC : ((L.crystal N).obj ⟨_, LevelFunctors.mem h⟩).as.as ∈
      perverseCoconnective (windowPoints ρ N)) {X : Over (Spec (CommRingCat.of k))}
    (G : (schemePrestack X).toBasedCategory ⥤ᵇ T.toBasedCategory)
    (hG : ∀ x, ofLevel ℓ ρ 0 i j (G.obj x)) {n : ℤ} (hn : 0 < n) :
    ChartsVanish ((crystalPullback G).obj ((L.toCrystals ℓ i j R).obj A)).as.as n := fun c _ _ =>
  (vanishes_pullback_iff n G ((L.toCrystals ℓ i j R).obj A)
    ((CrystalPoint.ofReductionPoint X).obj c)).2
    (L.homologyVanishes_toCrystals (z := (CrystalPoint.mapPoints G).obj _) h hC (hG _) hn)

end LatticeCrystals

end SatakeTheory.OneLabel

end
