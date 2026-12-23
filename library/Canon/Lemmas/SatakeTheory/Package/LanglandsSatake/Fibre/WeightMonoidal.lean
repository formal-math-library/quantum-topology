import Canon.Lemmas.LanglandsSatake.Fibre.TwistedWeights
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.CentralLines
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ParityDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.WeightGrading

/-!
# Weights add in products

For fundamental classes a class from a level has degree `e` when its germ has, and its germ has
weight `l` when it has. So a monoidal structure on cohomology whose unit is `IC_0` and whose
products, after a twist of the first factor, add degrees adds weights as soon as, at all late
levels, the twisted product of classes of weights `i` and `j` restricts to zero on the closures of
the semi-infinite orbits of the other cocharacters of the degree of `i + j`.

## Main results

* `LanglandsSatake.closureWeightPart_zero_eq_top`: `IC_0` has weight zero only.
* `LanglandsSatake.mem_closureWeightPart_of_level`: the weight of a class at one level.
* `LanglandsSatake.mem_closureWeightPart_of_restrictions`: the weight of a class from its
  restrictions.
* `LanglandsSatake.isMonoidal_weightGrading`: additivity of weights from the vanishing of
  restrictions.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.StableSystemCat AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

open scoped DirectSum TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hγ

/-- **The cohomology of `IC_0` has weight zero only.** -/
theorem closureWeightPart_zero_eq_top {A : ρ.SatakeCategory P}
    (hA : ρ.IsIntersectionCohomologySystem P 0 A) : ρ.closureWeightPart P γ A 0 = ⊤ := by
  refine eq_top_iff.2 ((weightGrading ρ P γ hG hγ).iSup_eq_top A ▸ iSup_le fun l => ?_)
  rcases eq_or_ne l 0 with rfl | hl
  · exact le_rfl
  suffices h : ρ.closureWeightPart P γ A l = ⊥ from h.trans_le bot_le
  by_contra hne
  exact hl (eq_of_grassmannianPoint_mem_central hG P ρ (fun _ _ => rfl)
    (mem_closure_of_closureWeightPart_ne_bot hG P ρ γ hγ (fun _ _ => le_rfl) hA hne))

/-- **The weight of a class read at one level**: it has weight `l` when, at a level from which
the object's modules are Satake modules, a class of degree `⟨2ρ, l⟩` over it restricts to zero on
the closures of the semi-infinite orbits of the other cocharacters of that degree. -/
theorem mem_closureWeightPart_of_level (A : ρ.SatakeCategory P) (l : X →+ ℤ) {N : ℕ}
    (hN : StableSystem.start A.obj ≤ N)
    (hsat : ∀ n, N ≤ n →
      ρ.IsSatakeModule P n (StableSystem.obj A.obj n))
    (v : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj
      (StableSystem.obj A.obj N))
    (hv : ∀ m : X →+ ℤ, m ≠ l → m P.twoRho = l P.twoRho →
      ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N m)
        (l P.twoRho)).app (StableSystem.obj A.obj N)).hom v = 0) :
    cohomologyLevel γ A hN (DirectSum.lof k ℤ (fun e =>
      ((pointPushforward (ρ.latticeAmbient N k) e).obj
        (StableSystem.obj A.obj N) : Type u)) (l P.twoRho) v) ∈
      ρ.closureWeightPart P γ A l := by
  refine (map_closureWeightsTotal_cohomologyLevel hG P ρ γ hγ A hN hsat l).le
    (Submodule.mem_map_of_mem ⟨v, ?_, rfl⟩)
  refine (SetLike.ext_iff.1 (ρ.closureWeights_eq_of_surjective P N l _
    (weightFunctorToClosure_and_bijOn_closureWeights hG ρ P (hsat N le_rfl) l).1.2) v).2 ?_
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  exact hv

/-- **A class of degree `⟨2ρ, l⟩` has weight `l`** when at all late levels its restrictions to
the closures of the semi-infinite orbits of the other cocharacters of that degree vanish. -/
theorem mem_closureWeightPart_of_restrictions (A : ρ.SatakeCategory P) (l : X →+ ℤ)
    (w : (ρ.cohomology P γ).obj A)
    (hw : w ∈ (ρ.cohomologyGrading P γ).part A (l P.twoRho))
    (hres : ∃ n₀, ∀ N, n₀ ≤ N →
      ∀ (hN : StableSystem.start A.obj ≤ N)
        (v : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj
          (StableSystem.obj A.obj N)),
        cohomologyLevel γ A hN (DirectSum.lof k ℤ (fun e =>
          ((pointPushforward (ρ.latticeAmbient N k) e).obj
            (StableSystem.obj A.obj N) : Type u)) (l P.twoRho) v) = w →
        ∀ m : X →+ ℤ, m ≠ l → m P.twoRho = l P.twoRho →
          ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N m)
            (l P.twoRho)).app (StableSystem.obj A.obj N)).hom v = 0) :
    w ∈ ρ.closureWeightPart P γ A l := by
  obtain ⟨n₀, h₀⟩ := hres
  obtain ⟨n₁, h₁⟩ := A.property
  let N := n₀ + n₁ + StableSystem.start A.obj
  have hN : StableSystem.start A.obj ≤ N := by omega
  obtain ⟨z, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A hN).2 w
  have hzmem : z ∈ (totalPointPushforwardGrading (ρ.latticeAmbient N k)).part
      (StableSystem.obj A.obj N) (l P.twoRho) :=
    mem_part_of_map_mem (j := cohomologyLevel γ A hN)
      (bijective_cohomologyLevel P ρ γ hγ A hN).1
      ((totalPointPushforwardGrading (ρ.latticeAmbient N k)).iSup_eq_top _)
      ((ρ.cohomologyGrading P γ).independent _)
      (fun e u hu => cohomologyLevel_mem_cohomologyGrading ρ γ A hN e hu) hw
  obtain ⟨v, rfl⟩ := hzmem
  exact mem_closureWeightPart_of_level ρ P γ hG hγ A l hN (fun n hn => h₁ n (by omega)) v
    (h₀ N (by omega) hN v rfl)

set_option maxHeartbeats 1600000 in
-- cohomology is compared with germs by unfolding
/-- **Weights add** when, for two objects whose degrees have one parity each, some twist `θ` of
the fibre of the first makes the products of classes of weights `i` and `j` with the second, and
with the unit, the first factor twisted, of the degree of `i + j` and restrict to zero on the
closures of the semi-infinite orbits of the other cocharacters of that degree at all late
levels. -/
theorem isMonoidal_weightGrading [MonoidalCategory (ρ.SatakeCategory P)]
    [(ρ.cohomology P γ).Monoidal]
    (hunit : ρ.IsIntersectionCohomologySystem P 0 (𝟙_ (ρ.SatakeCategory P)))
    (h : ∀ A B : ρ.SatakeCategory P,
      (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - r)) →
      (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part B e ≠ ⊥ → Even (e - r)) →
      ∃ θ : (ρ.cohomology P γ).obj A ≃ₗ[k] (ρ.cohomology P γ).obj A,
        ∀ D, (D = B ∨ D = 𝟙_ (ρ.SatakeCategory P)) → ∀ (i j : X →+ ℤ),
        ∀ x ∈ ρ.closureWeightPart P γ A i, ∀ y ∈ ρ.closureWeightPart P γ D j,
          (Functor.LaxMonoidal.μ (ρ.cohomology P γ) A D).hom (θ x ⊗ₜ[k] y) ∈
            (ρ.cohomologyGrading P γ).part (A ⊗ D) ((i + j) P.twoRho) ∧
          ∃ n₀, ∀ N, n₀ ≤ N →
            ∀ (hN : StableSystem.start (A ⊗ D).obj ≤ N)
              (v : (pointPushforward (ρ.latticeAmbient N k) ((i + j) P.twoRho)).obj
                (StableSystem.obj (A ⊗ D).obj N)),
              cohomologyLevel γ (A ⊗ D) hN (DirectSum.lof k ℤ (fun e =>
                ((pointPushforward (ρ.latticeAmbient N k) e).obj
                  (StableSystem.obj (A ⊗ D).obj N) : Type u))
                  ((i + j) P.twoRho) v) =
                (Functor.LaxMonoidal.μ (ρ.cohomology P γ) A D).hom (θ x ⊗ₜ[k] y) →
              ∀ m : X →+ ℤ, m ≠ i + j → m P.twoRho = (i + j) P.twoRho →
                ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N m)
                  ((i + j) P.twoRho)).app
                    (StableSystem.obj (A ⊗ D).obj N)).hom v = 0) :
    (weightGrading ρ P γ hG hγ).IsMonoidal :=
  by
  have hpart : ∀ (A : ρ.SatakeCategory P) l,
      (weightGrading ρ P γ hG hγ).part A l = ρ.closureWeightPart P γ A l := fun _ _ => rfl
  refine isMonoidal_of_twisted (ρ.cohomology P γ) (weightGrading ρ P γ hG hγ) ?_
    (fun A => ∃ r, ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - r)) ?_ ?_
  · rw [hpart, closureWeightPart_zero_eq_top ρ P γ hG hγ hunit]
    exact Submodule.mem_top
  · intro A B hA hB
    obtain ⟨θ, hθ⟩ := h A B hA hB
    refine ⟨θ, fun D hD i j x hx y hy => ?_⟩
    rw [hpart] at hx hy ⊢
    obtain ⟨hdeg, hres⟩ := hθ D hD i j x hx y hy
    exact mem_closureWeightPart_of_restrictions ρ P γ hG hγ (A ⊗ D) (i + j) _ hdeg hres
  · intro A
    obtain ⟨n, A', r, u, v, hsum, hA'⟩ := exists_sum_even_degrees hG P ρ γ A
    refine ⟨n, A', u, v, fun p => ⟨r p, hA' p⟩, fun x => ?_⟩
    have := additive_cohomology ρ P γ
    have h := congrArg (fun f => ((ρ.cohomology P γ).map f).hom x) hsum
    simp only [Functor.map_sum, Functor.map_comp, ModuleCat.hom_sum, LinearMap.sum_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((ρ.cohomology P γ).map_id A)) x)

end SatakePackage.LanglandsSatake

end
