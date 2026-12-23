import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.InitialPoint
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitCharacter
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.LineFamilies
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ReachedPoints

/-!
# Root points on the orbits of a group of loops

Translation by the root points of the group of loops keeps its orbits on the affine Grassmannian and
their complements.  On an orbit it comes from a map of the affine space of the orbit, which adds to
the character.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_natTrans_of_loop`: families with the same universal loop.
* `SatakeTheory.MainEquivalence.exists_orbitPoint_translate`: translations of an orbit.
* `SatakeTheory.MainEquivalence.snd_mem_reachedBy_of_translate`: translations keep the complement.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsStatement
  SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine ofFunctor prodLift)
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)
open scoped Polynomial

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Maps from the spectrum of an algebra to the affine Grassmannian** are isomorphic when their
universal loops agree up to arcs. -/
theorem nonempty_natTrans_of_loop {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {S : CommAlgCat.{u} k} {F G : (ofFunctor (coyoneda.obj (op S))).toBasedCategory ⥤ᵇ
      (framedChains k H 1).toBasedCategory}
    {g g' : LoopGroup k H S} (hF : F.obj ⟨S, 𝟙 S⟩ = (⟨S, fun _ => g⟩ : FramedChain k H 1))
    (hG : G.obj ⟨S, 𝟙 S⟩ = (⟨S, fun _ => g'⟩ : FramedChain k H 1))
    (h : g'⁻¹ * g ∈ (ArcGroup.toLoopGroup k H S).range) : Nonempty (F ⟶ G) := by
  let α : FramedChain.Hom (⟨S, fun _ => g⟩ : FramedChain k H 1) ⟨S, fun _ => g'⟩ :=
    ⟨𝟙 S, fun _ => by rwa [DiscChange.ofUnit_id_one, DiscChange.loops_id]⟩
  let α' : F.obj ⟨S, 𝟙 S⟩ ⟶ G.obj ⟨S, 𝟙 S⟩ := eqToHom hF ≫ α ≫ eqToHom hG.symm
  have : (framedChains k H 1).p.IsHomLift
      (𝟙 ((ofFunctor (coyoneda.obj (op S))).p.obj ⟨S, 𝟙 S⟩)) α' := by
    have : (framedChains k H 1).p.IsHomLift (𝟙 S) α := IsHomLift.map (framedChains k H 1).p α
    have key {a a' b b' : (framedChains k H 1).obj} (e : a = a') (e' : b' = b) (φ : a' ⟶ b')
        (h : (framedChains k H 1).p.IsHomLift (𝟙 S) φ) :
        (framedChains k H 1).p.IsHomLift (𝟙 S) (eqToHom e ≫ φ ≫ eqToHom e') := by
      subst e e'
      simpa using h
    exact key hF hG.symm α this
  exact ClassicalPrestack.nonempty_natTrans_of_isInitial
    (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda (op S))) F G α'

/-- The universal loop on an orbit, mapped to another algebra. -/
theorem map_orbitLoop_mul_constantLoop {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {ι : Type u} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y}
    {b : D.P.Base} {m : ι → ℤ} {ν : Y} {S : Type u} [CommRing S] [Algebra k S]
    (f : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] S) :
    pointsMap k H (mapCoeffAlgHom f)
        (D.orbitLoop b m ν k * constantLoop k H (.of k _) (D.tpow (ofAdd ν))) =
      pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν k) *
        constantLoop k H (.of k S) (D.tpow (ofAdd ν)) := by
  rw [map_mul]
  exact congrArg _ (map_constantLoop k H (CommAlgCat.ofHom f) _)

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (ρ : MatrixRealisation k H) {m : ι → ℤ} {q : ℤ} (hq : 0 < q) {w : X →+ ℤ}
  (hw : ∀ i, D.P.root' i w = q * m i) {ν : X →+ ℤ}
  (hν : ∀ j ∈ b.support, 0 < m j + D.P.root' j ν) {i : ι} {n : ℤ}
  (hin : D.IsPosAffine b i (n + m i))

include hroot hev htor hpos ρ hq hw hν hin

/-- **Root points on an orbit**: translation of the orbit by a root point is a map of the orbit,
which adds to the character. -/
theorem exists_orbitPoint_translate :
    ∃ f : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] (MvPolynomial (D.OrbitIndex b m ν) k)[X],
      Nonempty ((prodLift
          (functionMap (A := .of k (MvPolynomial (D.OrbitIndex b m ν) k)[X]) Polynomial.X)
          ((spectrumMap Polynomial.CAlgHom).comp (orbitPoint D b m ν))).comp
            ((rootLine D i n).translate 1) ⟶ (spectrumMap f).comp (orbitPoint D b m ν)) ∧
      f (D.orbitCharacter b m ν k) = Polynomial.C (D.orbitCharacter b m ν k) +
        open Classical in if i ∈ b.support ∧ n = -m i then Polynomial.X else 0 := by
  obtain ⟨f, hf, h⟩ := exists_x_mul_orbitLoop D F hroot hev htor b hpos ρ hq hw hν
    (S := (MvPolynomial (D.OrbitIndex b m ν) k)[X]) Polynomial.CAlgHom hin Polynomial.X
  have hloop {S : Type u} [CommRing S] [Algebra k S]
      (g : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] S) :=
    (DiscChange.loops_ofUnit_one (H := H) (CommAlgCat.ofHom g) _).trans
      (map_orbitLoop_mul_constantLoop (D := D) (b := b) (m := m) (ν := ν) g)
  refine ⟨f, nonempty_natTrans_of_loop ?_ ?_ hf, h⟩
  · refine congrArg (FramedChain.mk _) (funext fun j => congrArg₂ _ rfl ?_)
    refine Eq.trans ?_ (hloop _)
    have e (h : LoopGroup k H (MvPolynomial (D.OrbitIndex b m ν) k)[X]) :
        (DiscChange.ofUnit (𝟙 (CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) k)[X])) 1).loops
          H h = h := by
      rw [DiscChange.ofUnit_id_one, DiscChange.loops_id]
    exact e _
  · exact congrArg (FramedChain.mk _) (funext fun j => hloop _)

/-- **Root points keep the complement of an orbit.** -/
theorem snd_mem_reachedBy_of_translate {Q : ((affineLine k).prod (framedChains k H 1)).obj}
    (h : ((rootLine D i n).translate 1).obj Q ∈ reachedBy (A := .of k (MvPolynomial
      (D.OrbitIndex b m ν) k)) (D.orbitLoop b m ν k * constantLoop k H (.of k _)
        (D.tpow (ofAdd ν)))) :
    Q.snd ∈ reachedBy (A := .of k (MvPolynomial (D.OrbitIndex b m ν) k))
      (D.orbitLoop b m ν k * constantLoop k H (.of k _) (D.tpow (ofAdd ν))) := by
  set g₀ : LoopGroup k H (MvPolynomial (D.OrbitIndex b m ν) k) := D.orbitLoop b m ν k *
    constantLoop k H (.of k (MvPolynomial (D.OrbitIndex b m ν) k)) (D.tpow (ofAdd ν)) with hg₀
  obtain ⟨f, hf, -⟩ := exists_x_mul_orbitLoop D F hroot hev htor b hpos ρ hq hw hν
    (S := (MvPolynomial (D.OrbitIndex b m ν) k)[X]) Polynomial.CAlgHom hin Polynomial.X
  rw [← map_orbitLoop_mul_constantLoop, ← map_orbitLoop_mul_constantLoop, ← hg₀] at hf
  have e := Q.base_eq
  clear_value g₀
  obtain ⟨⟨R, c⟩, (Q : FramedChain k H 1), i', hi⟩ := Q
  obtain ⟨R', l⟩ := Q
  obtain rfl : R' = R := e
  obtain ⟨⟨S, φ⟩, ⟨g⟩⟩ := h
  obtain ⟨c, rfl⟩ : ∃ c' : R', c' = c := ⟨c, rfl⟩
  obtain ⟨φ, rfl⟩ : ∃ φ' : CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) k) ⟶ S, φ' = φ :=
    ⟨φ, rfl⟩
  let γ : S ⟶ R' := g.base
  let ψ : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] R' := (φ ≫ γ).hom
  let θ : (MvPolynomial (D.OrbitIndex b m ν) k)[X] →ₐ[k] R' :=
    Polynomial.eval₂AlgHom ψ (-c) fun _ => Commute.all _ _
  have h1 := map_mem_range_toLoopGroup hf θ
  have h2 : (D.x i (HahnSeries.single n c) * l 0)⁻¹ * pointsMap k H (mapCoeffAlgHom ψ) g₀ ∈
      (ArcGroup.toLoopGroup k H R').range := by
    have e₁ (h : LoopGroup k H R') :
        (DiscChange.ofUnit (eqToHom (rfl : R' = R')) 1).loops H h = h := by
      rw [eqToHom_refl, DiscChange.ofUnit_id_one, DiscChange.loops_id]
    have e₂ : (DiscChange.ofUnit γ 1).loops H ((DiscChange.ofUnit φ 1).loops H g₀) =
        pointsMap k H (mapCoeffAlgHom ψ) g₀ := by
      have := DiscChange.loops_ofUnit_one (H := H) (φ ≫ γ) g₀
      rwa [DiscChange.ofUnit_comp_one] at this
    have h := g.isArc 0
    rw [← e₁ (l 0), ← e₂]
    exact h
  refine ⟨⟨R', CommAlgCat.ofHom (θ.comp f)⟩, LoopFamily.nonempty_point_hom _ (⟨R', l⟩ :
    FramedChain k H 1) (CommAlgCat.ofHom (θ.comp f)) ?_⟩
  have e₃ : pointsMap k H (mapCoeffAlgHom θ) (D.x i (HahnSeries.single n Polynomial.X)) =
      (D.x i (HahnSeries.single n c))⁻¹ := by
    have e : θ Polynomial.X = -c := Polynomial.eval₂_X _ _
    rw [D.map_x, CellDatum.mapCoeff_single, eq_inv_iff_mul_eq_one, ← D.x_add, e,
      ← HahnSeries.single_add, neg_add_cancel, HahnSeries.single_eq_zero, D.x_zero]
  have e₄ : pointsMap k H (mapCoeffAlgHom θ)
      (pointsMap k H (mapCoeffAlgHom Polynomial.CAlgHom) g₀) =
        pointsMap k H (mapCoeffAlgHom ψ) g₀ := by
    have e : θ.comp Polynomial.CAlgHom = ψ := AlgHom.ext fun a => Polynomial.eval₂_C _ _
    rw [pointsMap_pointsMap, ← e]
    rfl
  have e₅ := pointsMap_pointsMap (mapCoeffAlgHom f) (mapCoeffAlgHom θ) g₀
  rw [map_mul, map_inv, map_mul, e₃, e₄, e₅] at h1
  have h3 := mul_mem h1 (inv_mem h2)
  have e₆ {G : Type u} [Group G] (a x p l : G) :
      a⁻¹ * (x⁻¹ * p) * ((x * l)⁻¹ * p)⁻¹ = a⁻¹ * l := by group
  rw [e₆] at h3
  exact h3

end SatakeTheory.MainEquivalence
