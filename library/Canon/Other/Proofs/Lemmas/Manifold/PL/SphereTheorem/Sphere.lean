import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.LevelTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleCircleMap
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleSphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# An incompressible separating surface is a sphere

Loops of the surface lift into its compact lift, so some positive power of each lifts to a loop of
the simply connected covering and is null-homotopic below. Where the surface is injective on
fundamental groups its integral cocycles are then coboundaries, and in an orientable manifold this
makes it a sphere.
-/

open Set Filter Topology Geometry
open Canon.TriangleSurface
open scoped Manifold

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : X → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {P : E → ℝ} {S : Set E} {h : X → ℝ}

/-- A path in the surface which begins on the lift ends there. -/
theorem IsSeparatingSurface.monodromy_mem_zero (hS : IsSeparatingSurface p K ρ P S h)
    (hp : IsCoveringMap p) {ι : C(S, M)} (hι : ∀ y, ι y = ρ y) {y y' : S}
    (γ : Path.Homotopic.Quotient y y') {e : p ⁻¹' {ι y}} (he : h e = 0) :
    h (hp.monodromy (γ.map ι) e) = 0 := by
  obtain ⟨γ⟩ := γ
  set Γ := hp.liftPath (γ.map ι.continuous) e.1 ((γ.map ι.continuous).source.trans e.2.symm)
  have hΓ : ∀ t, p (Γ t) = ρ (γ t) := fun t ↦
    (congrFun (hp.liftPath_lifts _ _ _) t).trans (hι _)
  have hopen : IsOpen {t | h (Γ t) = 0} := isOpen_iff_mem_nhds.2 fun t ht ↦ by
    filter_upwards [Γ.continuous.continuousAt.eventually (hS.sign_eq _ ht)] with s hs
    obtain ⟨U, -, hU⟩ := hS.exists_isOpen
    obtain ⟨-, hK, hz⟩ := hU.subset (γ s).2
    have := hs _ hK (hΓ s).symm
    rwa [hz, sign_zero, sign_eq_zero_iff] at this
  have hclopen : IsClopen {t | h (Γ t) = 0} :=
    ⟨isClosed_eq (hS.continuous.comp Γ.continuous) continuous_const, hopen⟩
  have hall := hclopen.eq_univ ⟨0, by
    show h (Γ 0) = 0
    rw [hp.liftPath_zero]; exact he⟩
  exact hall.superset (mem_univ (1 : unitInterval))

/-- Each point below has finitely many points in the lift of the surface. -/
theorem IsSeparatingSurface.finite_fibre (hS : IsSeparatingSurface p K ρ P S h)
    (hp : IsCoveringMap p) (x : M) : {e : p ⁻¹' {x} | h e = 0}.Finite := by
  choose U hU hzU hinj using fun z : X ↦ hp.isLocalHomeomorph.isLocallyInjective z
  obtain ⟨t, ht⟩ := hS.isCompact_zero.elim_finite_subcover U hU
    fun z _ ↦ mem_iUnion.2 ⟨z, hzU z⟩
  refine Set.Finite.subset (t.finite_toSet.biUnion fun z _ ↦ Set.Subsingleton.finite
    (s := {e : p ⁻¹' {x} | (e : X) ∈ U z}) fun a ha b hb ↦
      Subtype.ext (hinj z ha hb (a.2.trans b.2.symm))) fun e he ↦ ?_
  obtain ⟨z, hz, hez⟩ := mem_iUnion₂.1 (ht he)
  exact mem_biUnion hz hez

/-- Where the surface is injective on fundamental groups, its loops have finite order. -/
theorem IsSeparatingSurface.isOfFinOrder_fundamentalGroup (hS : IsSeparatingSurface p K ρ P S h)
    (hp : IsCoveringMap p) [SimplyConnectedSpace X] {ι : C(S, M)} (hι : ∀ y, ι y = ρ y)
    (hinj : ∀ y : S, Function.Injective (FundamentalGroup.map ι y)) (y : S)
    (g : FundamentalGroup S y) : IsOfFinOrder g := by
  obtain ⟨e₀, he₀, hpe₀⟩ := hS.image_zero.superset (mem_image_of_mem ρ y.2)
  let e : p ⁻¹' {ι y} := ⟨e₀, hpe₀.trans (hι y).symm⟩
  have hmem : ∀ n : ℕ, h (hp.monodromyPerm _ (FundamentalGroup.map ι y (g ^ n)) e) = 0 :=
    fun n ↦ hS.monodromy_mem_zero hp hι (g ^ n) (e := e) he₀
  obtain ⟨i, j, hne, hij⟩ : ∃ i j : ℕ, i ≠ j ∧
      hp.monodromyPerm _ (FundamentalGroup.map ι y (g ^ i)) e =
        hp.monodromyPerm _ (FundamentalGroup.map ι y (g ^ j)) e := by
    have := (hS.finite_fibre hp (ι y)).to_subtype
    obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ ↦
      (⟨_, hmem n⟩ : {e : p ⁻¹' {ι y} | h e = 0})
    exact ⟨i, j, hne, congrArg Subtype.val h⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨k + 1, Nat.succ_pos k, hinj y ?_⟩
  rw [add_assoc, pow_add, map_mul, map_mul, Equiv.Perm.mul_apply] at hij
  rw [map_one, FundamentalGroup.one_def]
  have hfix := ((hp.monodromyPerm _ _).injective hij).symm
  rw [IsCoveringMap.coe_monodromyPerm] at hfix
  -- a class lifting to a loop is trivial
  have key : ∀ (x : M) (e e' : p ⁻¹' {x}), e' = e →
      ∀ (γ : Path.Homotopic.Quotient x x) (Γ : Path.Homotopic.Quotient e.1 e'.1),
        Γ.map ⟨p, hp.continuous⟩ = γ.cast e.2 e'.2 → γ = .refl x := by
    rintro _ ⟨z, rfl⟩ _ rfl γ Γ hΓ
    rw [Subsingleton.elim Γ (.refl z), Path.Homotopic.Quotient.cast_rfl_rfl] at hΓ
    rw [← hΓ]
    rfl
  exact key _ _ _ hfix _ _ (hp.map_liftPathQuotient _ e)

variable [FiniteDimensional ℝ E] [DecidableEq E]

/-- A separating surface in an orientable manifold which is injective on fundamental groups is a
piecewise-linear sphere. -/
theorem IsSeparatingSurface.exists_bijOn_plSphere (hS : IsSeparatingSurface p K ρ P S h)
    (hp : IsCoveringMap p) [SimplyConnectedSpace X] (hM : IsOrientableManifold 3 M)
    {ι : C(S, M)} (hι : ∀ y, ι y = ρ y)
    (hinj : ∀ y : S, Function.Injective (FundamentalGroup.map ι y)) :
    ∃ j : (Fin 3 → ℝ) → E, IsPiecewiseAffineBijOn j (plSphere 2) S := by
  classical
  have htor := hS.isOfFinOrder_fundamentalGroup hp hι hinj
  obtain ⟨L, hL, T, hLK, hQ, hTS, hTL, hTs, hT0, hconn, hunion, -⟩ := hS.exists_triangulation
  subst hunion
  obtain ⟨P₄, hP₄⟩ := exists_tetrahedralOrientation hM hL (hS.isPLMapOn.1.mono hLK)
    (hS.injOn.mono hLK)
  obtain ⟨P₃, hP₃⟩ := hP₄.exists_isCoherent hQ.card_eq hQ.degree_le hTs hTS
  have hge := hP₃.two_le_eulerChar hTs hT0 hconn.1 fun z hanti hz ↦
    exists_potential_of_isOfFinOrder hL hTL hTs.card_eq hS.isConnected htor hanti hz
  have hle : eulerChar T ≤ 2 := by simpa [hT0] using eulerChar_le hTs.card_eq hTs.degree_le hconn
  exact exists_bijOn_plSphere_of_eulerChar hTL hTs hT0 hconn (le_antisymm hle hge)

end Canon.SphereTheorem
