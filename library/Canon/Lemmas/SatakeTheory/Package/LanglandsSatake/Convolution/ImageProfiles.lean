import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.ProfileTransport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SupportPush

/-!
# The direct image of a module with twisted charts

Let `π : S ⟶ T` and a module `E` on `S` be such that near every rational point of `T` either `E`
vanishes above a neighbourhood `W` or is there `γ_* h^* j^* N` on a chart, `h` the product with a
variety `J` of dimension `d`.  Then `π_* E` is in degrees at least `-d`, and costalk profiles of the
cohomology along `J` of `N` and of its dual give those of every cohomology module of `π_* E` and
of its dual.

## Main results

* `LanglandsSatake.HasTwistedCharts`: the hypothesis.
* `LanglandsSatake.HasTwistedCharts.isGE_push`
* `LanglandsSatake.HasTwistedCharts.costalkProfile`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {S T X : SmoothVariety k}

/-- Near every rational point `x` of `T` the module `E` vanishes above an open set or is there
`γ_* h^* j^* N` on a chart over which `h` is the product with `J` and the points over `x` of the
chart go to points related to `x` by `R`. -/
def HasTwistedCharts (π : S ⟶ T) (J : SmoothVariety k) (d : ℕ)
    (E : SheafOfModules.{u} (differentialOperatorSheaf S.obj))
    (N : SheafOfModules.{u} (differentialOperatorSheaf X.obj))
    (R : (point ⟶ T) → (point ⟶ X) → Prop) : Prop :=
  ∀ x : point ⟶ T, ∃ (W : T.obj.left.Opens) (x' : point ⟶ restrictOpen T W),
    x' ≫ openInclusion T W = x ∧ (IsZeroOn E (toSchemeHom π ⁻¹ᵁ W) ∨
      ∃ (S₀ T₀ : SmoothVariety k) (γ : S₀ ⟶ restrictOpen S (toSchemeHom π ⁻¹ᵁ W))
        (ι : T₀ ⟶ restrictOpen T W) (h : S₀ ⟶ T₀) (q : S₀ ⟶ J) (j : T₀ ⟶ X),
        IsClosedImmersion (toSchemeHom ι) ∧ IsOpenImmersion (toSchemeHom j) ∧
        SmoothOfRelativeDimension d (toSchemeHom h) ∧
        γ ≫ restrictHom π W _ le_rfl = h ≫ ι ∧
        IsPullback (toSchemeHom q) (toSchemeHom h) J.obj.hom T₀.obj.hom ∧
        Nonempty ((shriekPullback (openInclusion S (toSchemeHom π ⁻¹ᵁ W)).hom).obj
            ((singleFunctor _ 0).obj E) ≅
          (directImage γ.hom).obj ((singleFunctor _ 0).obj
            ((transferBimodule h.hom).sheafTensorOnSheaves.obj
              ((transferBimodule j.hom).sheafTensorOnSheaves.obj N)))) ∧
        ∀ z : point ⟶ T₀, z ≫ ι = x' → R x (z ≫ j))

variable {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {π : S ⟶ T}
  {J : SmoothVariety k} {d : ℕ} {E : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
  {R : (point ⟶ T) → (point ⟶ X) → Prop}

include I in
/-- The cohomology of the direct image vanishes below an open above which the module does. -/
theorem vanishesOn_pushHomology (π : S ⟶ T) {W : T.obj.left.Opens} (hE : IsHolonomicDModule E)
    (hW : IsZeroOn E (toSchemeHom π ⁻¹ᵁ W)) (n : ℤ) :
    I.operations.vanishesOn T W (pushHomology (P := P) π
      ⟨_, haveI := S.property.1; holonomicComplexes_single S.obj hE⟩ n) := zeta% clean% by
  have := S.property.1
  let M : Hol.{w} S := ⟨_, holonomicComplexes_single S.obj hE⟩
  have hA : I.operations.vanishesOn T W ((P.holPush π).obj M) :=
    I.operations.vanishesOn_push π
        ((vanishesOn_single_iff I _ M hE.isQuasicoherent (Iso.refl _)).2 hW)
  obtain ⟨s⟩ := nonempty_shriekPullback_homology_iso (openInclusion T W) ((P.holPush π).obj M) n
  exact isZero_hol_of_isZero_obj (((singleFunctor _ 0).map_isZero ((homologyFunctor _ n).map_isZero
    ((holonomicComplexes _).ι.map_isZero hA))).of_iso s.symm)

include I in
/-- **The lowest degree.** The direct image of a module with twisted charts is in degrees at least
`-d`. -/
theorem HasTwistedCharts.isGE_push [SmoothOfRelativeDimension d J.obj.hom]
    (hc : HasTwistedCharts π J d E N R) (hE : IsHolonomicDModule E) (hN : IsHolonomicDModule N) :
    ((P.holPush π).obj ⟨_, haveI := S.property.1; holonomicComplexes_single S.obj hE⟩).obj.IsGE
      (-(d : ℤ)) := by
  have := S.property.1
  refine isGE_push_of_localForms I π _ _ fun n hn p => ?_
  by_contra hp
  push Not at hp
  have := T.property.1
  have : JacobsonSpace T.obj.left := LocallyOfFiniteType.jacobsonSpace T.obj.hom
  -- a closed point in the closure of `p`
  obtain ⟨s, hs, hsc⟩ := (nonempty_inter_closedPoints (Z := closure {p})
    ⟨p, subset_closure rfl⟩ isClosed_closure.isLocallyClosed)
  obtain ⟨x, hx⟩ := exists_pointImage_eq s hsc
  obtain ⟨W, x', hx', h⟩ := hc x
  have hsW : s ∈ W := by
    rw [← hx, ← hx']
    exact (pointImage_comp_openInclusion x')
  have hpW : p ∈ W := by
    obtain ⟨q, hq, rfl⟩ := mem_closure_iff.1 hs W W.isOpen hsW
    exact hq
  refine hp W hpW ?_
  rcases h with h | ⟨S₀, T₀, γ, ι, h, q, j, _, _, _, hcomm, hq, ⟨f⟩, -⟩
  · exact vanishesOn_pushHomology I π hE h n
  · exact isZero_homology_of_localForm I π W γ ι h hcomm d q hq j hE hN f n hn

include I in
/-- **Costalk profiles of the cohomology.** Profiles of the cohomology along `J` of `N` and of its
dual give, through `R`, those of each cohomology module of the direct image and of its dual. -/
theorem HasTwistedCharts.costalkProfile (hc : HasTwistedCharts π J d E N R)
    (hE : IsHolonomicDModule E) (hN : IsHolonomicDModule N) {κ κ' : Type*}
    (S₀ : κ → Set X.obj.left) (c₀ : κ → ℤ) (St : κ' → Set T.obj.left) (c : κ' → ℤ) (g : κ → κ')
    (hg : ∀ i, c (g i) ≤ c₀ i)
    (hR : ∀ x z, R x z → ∀ i, pointImage z ∈ S₀ i → pointImage x ∈ St (g i))
    (hK₀ : ∀ (m : ℤ) (z : point ⟶ X),
      let K₀ := productHomology (P := P) J
        ⟨_, haveI := X.property.1; holonomicComplexes_single X.obj hN⟩ m
      (IsZero ((P.holPull z).obj K₀) ∨
        ∃ i, pointImage z ∈ S₀ i ∧ ((P.holPull z).obj K₀).obj.IsGE (c₀ i)) ∧
      (IsZero ((P.holPull z).obj ((P.holDual X).obj (.op K₀))) ∨
        ∃ i, pointImage z ∈ S₀ i ∧
          ((P.holPull z).obj ((P.holDual X).obj (.op K₀))).obj.IsGE (c₀ i)))
    (n : ℤ) (x : point ⟶ T) :
    let K := pushHomology (P := P) π
      ⟨_, haveI := S.property.1; holonomicComplexes_single S.obj hE⟩ n
    (IsZero ((P.holPull x).obj K) ∨
      ∃ i, pointImage x ∈ St i ∧ ((P.holPull x).obj K).obj.IsGE (c i)) ∧
    (IsZero ((P.holPull x).obj ((P.holDual T).obj (.op K))) ∨
      ∃ i, pointImage x ∈ St i ∧
        ((P.holPull x).obj ((P.holDual T).obj (.op K))).obj.IsGE (c i)) := by
  refine costalkProfile_of_localForms I _ (productHomology (P := P) J
      ⟨_, haveI := X.property.1; holonomicComplexes_single X.obj hN⟩ (n - d))
    S₀ c₀ St c g hg (fun x => ?_) (fun z => (hK₀ _ z).1) (fun z => (hK₀ _ z).2) x
  obtain ⟨W, x', hx', h⟩ := hc x
  refine ⟨W, x', hx', ?_⟩
  rcases h with h | ⟨S', T₀, γ, ι, h, q, j, hι, hj, _, hcomm, hq, ⟨f⟩, hz⟩
  · exact Or.inl (vanishesOn_pushHomology I π hE h n)
  · exact Or.inr ⟨T₀, ι, j, hι, hj,
      nonempty_localForm_homology I π W γ ι h hcomm d q hq j hE hN f n,
      fun z hzx i hi => hR x (z ≫ j) (hz z hzx) i hi⟩

end SatakePackage.LanglandsSatake

end
