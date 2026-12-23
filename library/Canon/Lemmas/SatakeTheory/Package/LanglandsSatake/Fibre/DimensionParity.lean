import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.Lemmas.ClassicalLanglands.DeRham.ComponentIdempotent
import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.LanglandsSatake.Fibre.PointCorepresentability
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ClopenExtension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ClopenProjection

/-!
# The classes of a part of one dimension have one parity

When the cohomology of a module `M` on a smooth scheme has the degrees of one parity `e`, the
classes out of `O_X` of the summand of `M` on the components of dimension `n` live in the degrees
of parity `e + n`, and every module is the sum of these summands.

## Main results

* `LanglandsSatake.ext_extendFromOpen_dimensionLocus_eq_zero`
* `LanglandsSatake.exists_sum_extendFromClopenSection`
-/

noncomputable section

universe w v₁ u₁ u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Projection

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]

/-- A natural projection which is `ρ ≫ ι` at `M` and factors through `D` at `O` leaves no
classes from `O` into the part `A` of `M` where those from `D` into `M` vanish. -/
theorem ext_eq_zero_of_projection (π : 𝟭 C ⟶ 𝟭 C) {O O₁ D A M : C} (ρO : O ⟶ O₁) (ιO : O₁ ⟶ O)
    (hO : π.app O = ρO ≫ ιO) (θ : O₁ ≅ D) (ι : A ⟶ M) (ρ : M ⟶ A) (hρι : ι ≫ ρ = 𝟙 A)
    (hM : π.app M = ρ ≫ ι) {p : ℕ} (hD : ∀ y : Ext D M p, y = 0) (x : Ext O A p) : x = 0 := by
  have : IsSplitMono ι := IsSplitMono.mk' ⟨ρ, hρι⟩
  have hA : π.app A = 𝟙 A := by
    rw [← cancel_mono ι]
    refine (π.naturality ι).symm.trans ?_
    rw [hM, Functor.id_map, reassoc_of% hρι]
    exact (Category.id_comp ι).symm
  -- the class only depends on its restriction to the part
  have hx : (Ext.mk₀ (π.app O)).comp x (zero_add p) = x := by
    have h := ExtExternal.mapExactFunctor_naturality π x
    rw [mapExactFunctor_id_of_enoughInjectives, hA] at h
    exact h.symm.trans (Ext.comp_mk₀_id x)
  have hzero : (Ext.mk₀ ιO).comp x (zero_add p) = 0 := by
    have h := congrArg (fun t => ((Ext.mk₀ θ.hom).comp t (zero_add p)).comp (Ext.mk₀ ρ)
      (add_zero p)) (hD ((Ext.mk₀ θ.inv).comp ((Ext.mk₀ ιO).comp
        (x.comp (Ext.mk₀ ι) (add_zero p)) (zero_add p)) (zero_add p)))
    simpa [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀_assoc, hρι] using h
  rw [← hx, hO, ← Ext.mk₀_comp_mk₀_assoc, hzero, Ext.comp_zero]

end Projection

/-- A module is the sum of its parts on finitely many disjoint pieces that are open and closed. -/
private theorem sum_extendFromClopenSection {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {V : ℕ → Opens T}
    (hV : ∀ n, IsClosed (V n : Set T)) (hd : Pairwise fun i j => V i ⊓ V j = ⊥) {s : Finset ℕ}
    (htop : s.sup V = ⊤) (M : SheafOfModules.{u} R) :
    ∑ n ∈ s, (extendFromOpenUnit (V n) R).app M ≫ extendFromClopenSection R (hV n) M = 𝟙 M := by
  have hT : IsClosed ((⊤ : Opens T) : Set T) := by
    rw [Opens.coe_top]
    exact isClosed_univ
  have h := congrArg (fun q => NatTrans.app q M)
    (sum_clopenProjection (R := R) s hV hd (by rwa [htop]))
  rw [clopenProjection_congr htop _ hT, clopenProjection_top, NatTrans.app_sum] at h
  exact h

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The extension from the part of dimension `n` of a module with degrees of parity `e` has
classes in degrees of parity `e + n` only. -/
theorem ext_extendFromOpen_dimensionLocus_eq_zero {e : ZMod 2}
    (he : ∀ i : ℤ, (i : ZMod 2) ≠ e → Subsingleton ((pointPushforward X i).obj M)) {n p : ℕ}
    (hp : (p : ZMod 2) ≠ e + n)
    (x : Ext (structureModule X)
      ((extendFromOpen (dimensionLocus X n) (differentialOperatorSheaf X)).obj M) p) : x = 0 := by
  have := SheafOfModules.isGrothendieckAbelian.{u} (differentialOperatorSheaf X)
  have hW := isClosed_dimensionLocus' X n
  refine ext_eq_zero_of_projection (clopenProjection (differentialOperatorSheaf X) hW) _
    (extendFromClopenSection (differentialOperatorSheaf X) hW (structureModule X)) rfl
    (extendFromOpenSupportedIso hW (structureModule X)) (extendFromClopenSection _ hW M)
    ((extendFromOpenUnit _ _).app M) (extendFromClopenSection_unit _ hW M) rfl
    (D := structureModuleOfDim X n) (fun y => ?_) x
  have hi : (p : ℤ) = (n : ℤ) + ((p : ℤ) - n) := by omega
  have hne : (((p : ℤ) - n : ℤ) : ZMod 2) ≠ e := fun h => hp (by
    rw [← h]
    push_cast
    ring)
  have hss := he _ hne
  classical
  let yn : IntExt (structureModuleOfDim X n) M ((n : ℤ) + ((p : ℤ) - n)) := fun q =>
    (show p = q.1 by have := q.2; omega) ▸ y
  let z : (pointPushforward X ((p : ℤ) - n)).obj M := (Pi.single n yn :
    ∀ m : ℕ, IntExt (structureModuleOfDim X m) M ((m : ℤ) + ((p : ℤ) - n)))
  have h : (z : ∀ m : ℕ, IntExt (structureModuleOfDim X m) M ((m : ℤ) + ((p : ℤ) - n))) n
      ⟨p, hi⟩ = 0 :=
    congrArg (fun t : ∀ m : ℕ, IntExt (structureModuleOfDim X m) M
      ((m : ℤ) + ((p : ℤ) - n)) => t n ⟨p, hi⟩) (hss.elim z 0)
  simpa [z, yn] using h

omit [CharZero k] in
/-- On a quasi-compact scheme a module is the sum of its parts by dimension. -/
theorem exists_sum_extendFromClopenSection [QuasiCompact X.hom] :
    ∃ s : Finset ℕ, ∑ n ∈ s, (extendFromOpenUnit (dimensionLocus X n)
        (differentialOperatorSheaf X)).app M ≫
      extendFromClopenSection (differentialOperatorSheaf X) (isClosed_dimensionLocus' X n) M =
        𝟙 M := by
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  refine ⟨s, ?_⟩
  have hd : Pairwise fun i j => dimensionLocus X i ⊓ dimensionLocus X j = ⊥ := fun i j hij =>
    eq_bot_iff.2 fun x hx => (hij (dimensionLocus_unique hx.1 hx.2)).elim
  have htop : s.sup (dimensionLocus X) = ⊤ := top_unique fun x _ => by
    obtain ⟨m, V, hV, hxV, -⟩ := exists_coordinateChart (X := X) (x := x) (U := ⊤) trivial
    by_cases hm : m ∈ s
    · exact Finset.le_sup (f := dimensionLocus X) hm (hV hxV).2
    · exact ((hs m hm).le (hV hxV).2).elim
  exact sum_extendFromClopenSection (R := differentialOperatorSheaf X)
    (isClosed_dimensionLocus' X) hd htop M

end SatakePackage.LanglandsSatake

end
