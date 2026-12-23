/-
Tori and essential annuli of a bordered Seifert piece.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.OfAction
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.Abelian
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.AnnulusTree
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.FibreClass
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.FreeBase

/-!
# Tori and annuli in a Seifert piece

By the two trees of a piece every torus that is injective on fundamental groups has a loop that
is a fibre up to powers.  So if a piece lies injectively in a Seifert piece, each of its boundary
tori has an element without fixed vertex in one of the trees, where a power of the fibre fixes a
vertex: this gives an essential annulus at that torus whose core is a fibre up to powers.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_isFibreLike_torus`
* `NormalSurfaces.TorusUniqueness.exists_essentialAnnulus_of_injective`
* `NormalSurfaces.TorusUniqueness.isFibreLike_or_isVirtuallyBoundary_of_injective`

This file contains auxiliary lemmas only.
-/

open Set Function Topology Canon FundamentalGroup
open scoped unitInterval

noncomputable section

namespace NormalSurfaces.TorusUniqueness

/-- A constant path reads the class of a closed curve at another name of its base point. -/
theorem mulEquivOfPath_refl_cast_curveClass {Y : Type*} [TopologicalSpace Y] (k : C(Circle, Y))
    {y : Y} (e : k 1 = y) :
    fundamentalGroupMulEquivOfPath ((Path.refl y).cast e rfl) (curveClass k) =
      mapOfEq k e (Circle.positiveGenerator 1) := by
  subst e
  rw [← curveClass_eq_mapOfEq]
  exact fundamentalGroupMulEquivOfPath_refl _

/-- Every class of the torus at the unit is that of a linear closed curve. -/
theorem exists_linearCurve (b : FundamentalGroup (Circle × Circle) ((1, 1) : Circle × Circle)) :
    ∃ (c : C(Circle, Circle × Circle)) (hc : c 1 = (1, 1)),
      mapOfEq c hc (Circle.positiveGenerator 1) = b := by
  let π₁ : C(Circle × Circle, Circle) := ⟨Prod.fst, continuous_fst⟩
  let π₂ : C(Circle × Circle, Circle) := ⟨Prod.snd, continuous_snd⟩
  set i := (Circle.fundamentalGroupEquiv (1 : Circle)
    (FundamentalGroup.map π₁ (1, 1) b)).toAdd with hi
  set j := (Circle.fundamentalGroupEquiv (1 : Circle)
    (FundamentalGroup.map π₂ (1, 1) b)).toAdd with hj
  let c : C(Circle, Circle × Circle) :=
    (⟨fun z => z ^ i, continuous_zpow i⟩ : C(Circle, Circle)).prodMk
      ⟨fun z => z ^ j, continuous_zpow j⟩
  have hc : c 1 = (1, 1) := Prod.ext (one_zpow i) (one_zpow j)
  refine ⟨c, hc, (FundamentalGroup.prodMulEquiv _ _).injective
    (Prod.ext ((Circle.fundamentalGroupEquiv _).injective ?_)
      ((Circle.fundamentalGroupEquiv _).injective ?_))⟩
  · show Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map π₁ (1, 1) _) =
      Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map π₁ (1, 1) b)
    rw [← SeifertClass.mapOfEq_rfl, SeifertClass.mapOfEq_mapOfEq π₁ c hc rfl,
      fundamentalGroupEquiv_mapOfEq, show π₁.comp c = ⟨fun z => z ^ i, continuous_zpow i⟩ from rfl,
      Circle.degree_zpow, hi]
    exact ofAdd_toAdd _
  · show Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map π₂ (1, 1) _) =
      Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map π₂ (1, 1) b)
    rw [← SeifertClass.mapOfEq_rfl, SeifertClass.mapOfEq_mapOfEq π₂ c hc rfl,
      fundamentalGroupEquiv_mapOfEq, show π₂.comp c = ⟨fun z => z ^ j, continuous_zpow j⟩ from rfl,
      Circle.degree_zpow, hj]
    exact ofAdd_toAdd _

variable {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
include hX

/-- An injective free abelian subgroup of rank two contains a power of every orbit class other
than the zeroth, and one of its elements moves every vertex of one of the trees, while the orbit
class keeps one. -/
theorem exists_zpow_and_tree (S : Manifold3.SeifertFibration X) {x : X} {h : FundamentalGroup X x}
    (hh : TorusFamily.IsOrbitClass S h) {A : Type*} [Group A]
    (e : A ≃* Multiplicative (ℤ × ℤ)) {φ : A →* FundamentalGroup X x} (hφ : Injective φ) :
    (∃ j : ℤ, j ≠ 0 ∧ h ^ j ∈ φ.range) ∧
      ∃ (V : Type) (_ : MulAction (FundamentalGroup X x) V) (T : SimpleGraph V),
        T.IsTree ∧ Canon.TreeSplitting.PreservesAdj (FundamentalGroup X x) T ∧
          Canon.TreeSplitting.NoInversion (FundamentalGroup X x) T ∧
          (∃ v : V, h • v = v) ∧ ∃ g ∈ φ.range, ∀ v : V, g • v ≠ v := by
  obtain ⟨V₁, _, T₁, hT₁, hadj₁, hinv₁, hker, horb⟩ := exists_baseTree hX S x
  obtain ⟨V₂, _, T₂, hT₂, hadj₂, hinv₂, hfix₂, hedge, hvert⟩ := exists_annulusTree hX S hh
  refine ⟨exists_zpow_mem_range_of_trees e hφ hT₁ hadj₁ hinv₁ hker hT₂ hadj₂ hinv₂ hedge hvert,
    ?_⟩
  rcases exists_free_of_trees e hφ hker hvert with hf | hf
  · have := hT₁.connected.nonempty
    exact ⟨V₁, inferInstance, T₁, hT₁, hadj₁, hinv₁,
      ⟨Classical.arbitrary V₁, horb h hh _⟩, hf⟩
  · exact ⟨V₂, inferInstance, T₂, hT₂, hadj₂, hinv₂, hfix₂, hf⟩

/-- A torus that is injective on fundamental groups has a loop that is a fibre up to powers. -/
theorem exists_isFibreLike_torus (S : Manifold3.SeifertFibration X)
    (f : C(Circle × Circle, X)) (hf : ∀ p, Injective (FundamentalGroup.map f p)) :
    ∃ l : C(Circle, Circle × Circle), IsFibreLike S (f.comp l) := by
  obtain ⟨h, hh⟩ := exists_isOrbitClass S (f (1, 1))
  obtain ⟨e⟩ := nonempty_mulEquiv_torus ((1 : Circle), (1 : Circle))
  obtain ⟨n, hn, b, hb⟩ := (exists_zpow_and_tree hX S hh e (hf (1, 1))).1
  obtain ⟨c, hc, rfl⟩ := exists_linearCurve b
  refine ⟨c, isFibreLike_of_zpow_eq_orbitClass hX hh
    ((Path.refl (f (1, 1))).cast (congrArg f hc) rfl) one_ne_zero hn ?_⟩
  rw [zpow_one]
  refine (mulEquivOfPath_refl_cast_curveClass _ _).trans ?_
  rw [← hb, ← SeifertClass.mapOfEq_rfl, SeifertClass.mapOfEq_mapOfEq]

/-- A piece that lies injectively in a Seifert piece has at each boundary torus an essential
annulus whose core is a fibre up to powers there. -/
theorem exists_essentialAnnulus_of_injective (S : Manifold3.SeifertFibration X)
    {Q : Type} [TopologicalSpace Q] (hQ : IsToralPiece Q) (j : C(Q, X))
    (hj : ∀ q, Injective (FundamentalGroup.map j q)) {y : Q}
    (hy : y ∈ Canon.manifoldBoundary 3 Q) :
    ∃ a : C(Circle × I, Q), IsEssentialAnnulus a ∧
      a (1, 0) ∈ connectedComponentIn (Canon.manifoldBoundary 3 Q) y ∧
      IsFibreLike S (j.comp (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0)))) := by
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  let x : Canon.manifoldBoundary 3 Q := ⟨y, hy⟩
  let φQ := FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 Q, Q)) x
  let J := FundamentalGroup.map j y
  obtain ⟨h, hh⟩ := exists_isOrbitClass S (j y)
  obtain ⟨e⟩ := hQ.nonempty_mulEquiv x
  obtain ⟨⟨n, hn, b, hb⟩, V, _, T, hT, hadj, hinv, ⟨v, hv⟩, g, ⟨c, rfl⟩, hfree⟩ :=
    exists_zpow_and_tree hX S hh e (φ := J.comp φQ) ((hj y).comp (hQ.isPi1Injective x))
  let hq := φQ b
  have hJ : J hq = h ^ n := hb
  have hinf : ¬ IsOfFinOrder hq := fun hf => by
    obtain ⟨k, hk, hqk⟩ := isOfFinOrder_iff_zpow_eq_one.1 hf
    exact not_isOfFinOrder_of_isOrbitClass hX hh (isOfFinOrder_iff_zpow_eq_one.2
      ⟨n * k, mul_ne_zero hn hk, by rw [zpow_mul, ← hJ, ← map_zpow, hqk, map_one]⟩)
  have hnormal : (Subgroup.zpowers hq).Normal := by
    refine ⟨fun u hu w => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath (J w))
    have hc := hh.mulEquivOfPath l
    rw [fundamentalGroupMulEquivOfPath_loop, hl, MulAut.conj_apply] at hc
    rcases eq_or_inv_of_isOrbitClass hh hc with e' | e'
    · refine Subgroup.mem_zpowers_iff.2 ⟨k, hj y ?_⟩
      show J (hq ^ k) = J (w * hq ^ k * w⁻¹)
      rw [map_mul, map_mul, map_inv, map_zpow, hJ, ← zpow_mul, ← conj_zpow]
      exact congrArg (· ^ (n * k)) e'.symm
    · refine Subgroup.mem_zpowers_iff.2 ⟨-k, hj y ?_⟩
      show J (hq ^ (-k)) = J (w * hq ^ k * w⁻¹)
      rw [map_mul, map_mul, map_inv, map_zpow, map_zpow, hJ, ← zpow_mul, ← zpow_mul, ← conj_zpow,
        mul_neg, zpow_neg, ← inv_zpow]
      exact congrArg (· ^ (n * k)) e'.symm
  let _ : MulAction (FundamentalGroup Q (x : Q)) V := MulAction.compHom V J
  obtain ⟨a, p, m, k, ha, hp, hm, hk, hcl⟩ := exists_essentialAnnulus_of_action hQ x hq hinf
    hnormal one_ne_zero ⟨b, (zpow_one hq).symm⟩ hT (fun u => hadj (J u))
    (fun u => hinv (J u)) ⟨v, show J (hq ^ (1 : ℤ)) • v = v by
      rw [zpow_one, hJ]
      exact MulAction.mem_stabilizer_iff.1
        (zpow_mem (MulAction.mem_stabilizer_iff.2 hv : h ∈ MulAction.stabilizer _ v) n)⟩
    ⟨φQ c, ⟨c, rfl⟩, hfree⟩
  refine ⟨a, ha, ?_, isFibreLike_of_zpow_eq_orbitClass hX hh (p.map j.continuous).symm hm
    (mul_ne_zero hn hk) ?_⟩
  · refine (isPreconnected_range p.continuous).subset_connectedComponentIn (x := y) ?_
      (range_subset_iff.2 hp) ⟨1, p.target⟩
    exact ⟨0, p.source⟩
  · rw [curveClass_comp j (a.comp _), ← map_zpow, hcl]
    refine (congrArg _ (map_fundamentalGroupMulEquivOfPath j p _)).trans
      ((fundamentalGroupMulEquivOfPath_symm_apply _ _).trans ?_)
    rw [map_zpow, zpow_mul]
    exact congrArg (· ^ k) hJ

/-- In a piece that lies injectively in a Seifert piece the core of an essential annulus is a
fibre up to powers, unless the piece is virtually boundary. -/
theorem isFibreLike_or_isVirtuallyBoundary_of_injective (S : Manifold3.SeifertFibration X)
    {Q : Type} [TopologicalSpace Q] (hQ : IsToralPiece Q) (j : C(Q, X))
    (hj : ∀ q, Injective (FundamentalGroup.map j q))
    (a : C(Circle × I, Q)) (ha : IsEssentialAnnulus a) :
    IsFibreLike S (j.comp (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0)))) ∨
      IsVirtuallyBoundary Q := by
  refine isFibreLike_or_isVirtuallyBoundary hX S hQ j hj a ha fun s hs => ?_
  have hb := (ha.mem_boundary_iff (1, s)).2 hs
  obtain ⟨t⟩ := hQ.nonempty_torus _ hb
  let i : C(connectedComponentIn (Canon.manifoldBoundary 3 Q) (a (1, s)), Q) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let t' : C(Circle × Circle, connectedComponentIn (Canon.manifoldBoundary 3 Q) (a (1, s))) :=
    t.symm
  obtain ⟨l, hl⟩ := exists_isFibreLike_torus hX S ((j.comp i).comp t') fun p => by
    intro u v huv
    rw [map_comp_apply, map_comp_apply, map_comp_apply, map_comp_apply] at huv
    exact (bijective_fundamentalGroup_map_homeomorph t.symm p).1
      (hQ.isPi1Injective.connectedComponentIn (a (1, s)) _ (hj _ huv))
  exact ⟨(i.comp t').comp l, fun z => (t' (l z)).2, hl⟩

end NormalSurfaces.TorusUniqueness

end
