import Canon.Lemmas.ClassicalLanglands.Connection.FrameConnection
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.ProductSlices
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.FormsCurve

/-!
# Families of one-forms on a curve

For a curve `X` mapping to a group `J` as before and any `T`, a form on `X × T` along `X`, that is
a family of linear forms on the vector fields of `X` with values in the functions of `X × T`,
compatible with restriction, is a unique combination of the coefficients of the differential of
`f` with functions of `T` as coefficients.

## Main definitions

* `ClassicalLanglands.IsFormAlong`: forms along `X`.
* `ClassicalLanglands.IsFrameCombination`: combinations with coefficients from `T`.

## Main results

* `ClassicalLanglands.existsUnique_isFrameCombination`: all forms are combinations.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open MonoidalCategory CartesianMonoidalCategory MonObj CurveField
open AlgebraicSet (functionFieldAlgebra)

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X T : Over (Spec (CommRingCat.of k))}

/-- Vectors almost all of whose values under each member of a separating family of functionals
vanish are almost all zero. -/
private theorem exists_finset_eq_zero_of_separating {n : ℕ} {J A : Type*}
    (ev : J → Module.Dual k (Fin n → k)) (hev : ∀ c, (∀ j, ev j c = 0) → c = 0)
    (x : A → Fin n → k) (hx : ∀ j, ∃ s : Finset A, ∀ α ∉ s, ev j (x α) = 0) :
    ∃ s : Finset A, ∀ α ∉ s, x α = 0 := by
  classical
  have hspan : Submodule.span k (Set.range ev) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span k (Set.range ev)),
      show (Submodule.span k (Set.range ev)).dualCoannihilator = ⊥ from ?_,
      Submodule.dualAnnihilator_bot]
    exact (Submodule.eq_bot_iff _).2 fun c hc => hev c fun j =>
      (Submodule.mem_dualCoannihilator _).1 hc _ (Submodule.subset_span ⟨j, rfl⟩)
  choose a ha using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1
    (hspan.ge (Submodule.mem_top (x := (LinearMap.proj i : Module.Dual k (Fin n → k)))))
  choose s hs using hx
  refine ⟨Finset.univ.biUnion fun i => (a i).support.biUnion s, fun α hα => funext fun i => ?_⟩
  have h := LinearMap.congr_fun (ha i) (x α)
  rw [LinearMap.proj_apply, Finsupp.sum, LinearMap.sum_apply] at h
  refine h.symm.trans (Finset.sum_eq_zero fun j hj => ?_)
  rw [LinearMap.smul_apply, hs j α fun h' => hα (Finset.mem_biUnion.2
    ⟨i, Finset.mem_univ i, Finset.mem_biUnion.2 ⟨j, hj, h'⟩⟩), smul_zero]

/-- A form along `X` on `X × T`. -/
structure IsFormAlong (ω : ∀ {U : X.left.Opens} {W : (X ⊗ T).left.Opens},
    W ≤ (fst X T).left ⁻¹ᵁ U → vectorFields X U →+ Γ((X ⊗ T).left, W)) : Prop where
  /-- It commutes with restriction. -/
  res : ∀ {U : X.left.Opens} {W W' : (X ⊗ T).left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U)
    (l : W' ≤ W) (P : vectorFields X U),
    restrictSections (X ⊗ T) l (ω h P) = ω (l.trans h) P
  /-- It commutes with restriction of vector fields. -/
  restrict : ∀ {U U' : X.left.Opens} {W : (X ⊗ T).left.Opens} (hU : U' ≤ U)
    (h : W ≤ (fst X T).left ⁻¹ᵁ U') (P : vectorFields X U),
    ω h (restrictVectorField hU P) = ω (h.trans fun _ hz => hU hz) P
  /-- It is linear over the functions of `X`. -/
  smul : ∀ {U : X.left.Opens} {W : (X ⊗ T).left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U)
    (a : Γ(X.left, U)) (P : vectorFields X U), ω h (a • P) = pullSection (fst X T) h a * ω h P

variable {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) (f : X ⟶ G)

/-- The form is the combination of the coefficients of the differential with the functions `t`
on the part over `R`. -/
def IsFrameCombination (ω : ∀ {U : X.left.Opens} {W : (X ⊗ T).left.Opens},
    W ≤ (fst X T).left ⁻¹ᵁ U → vectorFields X U →+ Γ((X ⊗ T).left, W)) {R : T.left.Opens}
    (t : Fin n → Γ(T.left, R)) : Prop :=
  ∀ (U : X.left.Opens) (W : (X ⊗ T).left.Opens) (h : W ≤ (fst X T).left ⁻¹ᵁ U)
    (hR : W ≤ (snd X T).left ⁻¹ᵁ R) (P : vectorFields X U),
    ω h P = ∑ i, pullSection (snd X T) hR (t i) *
      pullSection (fst X T) h (frameCoeff b j₀ h₀ f P i)

variable {b j₀ h₀ f}

variable {ω : ∀ {U : X.left.Opens} {W : (X ⊗ T).left.Opens},
    W ≤ (fst X T).left ⁻¹ᵁ U → vectorFields X U →+ Γ((X ⊗ T).left, W)}

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- A combination restricts. -/
theorem IsFrameCombination.restrict {R R' : T.left.Opens} (hR : R' ≤ R)
    {t : Fin n → Γ(T.left, R)} (ht : IsFrameCombination b j₀ h₀ f ω t) :
    IsFrameCombination b j₀ h₀ f ω fun i => restrictSections T hR (t i) := by
  intro U W h hW P
  simp only [InvariantFrame.pullSection_restrictSections]
  exact ht U W h _ P

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- A form agreeing with a combination on the products of affine opens is that combination. -/
theorem IsFormAlong.isFrameCombination (hω : IsFormAlong ω) {R : T.left.Opens}
    {t : Fin n → Γ(T.left, R)}
    (h : ∀ (V : X.left.Opens), IsAffineOpen V → ∀ (R' : T.left.Opens), IsAffineOpen R' →
      ∀ (hR' : R' ≤ R) (P : vectorFields X V), ω (W := productBox V R') inf_le_left P =
        ∑ i, boxSnd V R' (restrictSections T hR' (t i)) *
          boxFst V R' (frameCoeff b j₀ h₀ f P i)) :
    IsFrameCombination b j₀ h₀ f ω t := by
  intro U W hW hWR P
  refine sections_ext_nhds (X ⊗ T) fun z hz => ?_
  obtain ⟨V, hV, hzV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := U)
    (x := (fst X T).left z) (hW hz)
  obtain ⟨R', hR', hzR', hR'R⟩ := exists_isAffineOpen_mem_and_subset (U := R)
    (x := (snd X T).left z) (hWR hz)
  refine ⟨W ⊓ productBox V R', inf_le_left, ⟨hz, hzV, hzR'⟩, ?_⟩
  have e := congrArg (restrictSections (X ⊗ T) (inf_le_right : W ⊓ productBox V R' ≤ _))
    (h V hV R' hR' hR'R (restrictVectorField hVU P))
  rw [hω.res, hω.restrict, map_sum] at e
  rw [hω.res, map_sum]
  refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [_root_.map_mul, _root_.map_mul, frameCoeff_restrict]
  simp only [boxFst, boxSnd, InvariantFrame.pullSection_restrictSections]
  exact congrArg₂ (· * ·)
    ((InvariantFrame.map_pullSection _ _ _ _).trans (InvariantFrame.map_pullSection _ _ _ _).symm)
    ((InvariantFrame.map_pullSection _ _ _ _).trans (InvariantFrame.map_pullSection _ _ _ _).symm)

variable [CharZero k] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    [AlgebraicGeometry.IsIntegral X.left]
  [IsCommMonObj G] [AlgebraicGeometry.IsIntegral G.left] [Smooth G.hom] {m : ℕ}
  (hgen : ∀ a : 𝟙_ _ ⟶ G, ∃ y : Fin m → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ y i ≫ f).prod = a)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hgen in
/-- The functions are unique on an affine open. -/
theorem IsFrameCombination.unique_affine {R : T.left.Opens} (hR : IsAffineOpen R)
    {t t' : Fin n → Γ(T.left, R)} (ht : IsFrameCombination b j₀ h₀ f ω t)
    (ht' : IsFrameCombination b j₀ h₀ f ω t') : t = t' := by
  funext i
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun l => ?_)
  refine congrFun (eq_zero_of_sum_frameCoeff b j₀ h₀ f hgen (fun i => l (t i - t' i))
    fun V hV P => ?_) i
  have e :=
    congrArg (sliceSections hV hR l) ((ht V (productBox V R) inf_le_left inf_le_right P).symm.trans
    (ht' V (productBox V R) inf_le_left inf_le_right P))
  simp only [map_sum, mul_comm (pullSection (snd X T) _ _), sliceSections_boxFst_mul,
    sliceSections_boxSnd] at e
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, mul_comm (algebraMap k Γ(X.left, V) _)]
  exact sub_eq_zero.2 e

-- morphisms into a product are slow to unify

set_option maxHeartbeats 800000 in
-- morphisms into a product are slow to unify
include hgen in
/-- On an affine open of `T` the functions exist. -/
theorem IsFormAlong.exists_affine (hω : IsFormAlong ω)
    (hdim : letI := functionFieldAlgebra X.hom
      topologicalKrullDim G.left = (genus k X.left.functionField : ℕ))
    {R : T.left.Opens} (hR : IsAffineOpen R) :
    ∃ t : Fin n → Γ(T.left, R), ∀ (V : X.left.Opens), IsAffineOpen V → ∀ P : vectorFields X V,
      ω (W := productBox V R) inf_le_left P =
        ∑ i, boxSnd V R (t i) * boxFst V R (frameCoeff b j₀ h₀ f P i) := by
  classical
  let e := Module.Free.chooseBasis k Γ(T.left, R)
  let z : ∀ (V : X.left.Opens), vectorFields X V → Γ((X ⊗ T).left, productBox V R) :=
    fun V P => ω inf_le_left P
  -- the forms on `X` given by the slices
  have hsl : ∀ l : Γ(T.left, R) →ₗ[k] k, ∃ c : Fin n → k, ∀ (V : X.left.Opens)
      (hV : IsAffineOpen V) (P : vectorFields X V),
      sliceSections hV hR l (z V P) =
        ∑ i, algebraMap k Γ(X.left, V) (c i) * frameCoeff b j₀ h₀ f P i := fun l => by
    refine (existsUnique_sum_frameCoeff (X := X) (fun V hV =>
      show vectorFields X V →ₗ[Γ(X.left, V)] Γ(X.left, V) from
      { toFun := fun P => sliceSections hV hR l (z V P)
        map_add' := fun P Q => by simp only [z, map_add]
        map_smul' := fun a P => by
          simp only [z, hω.smul, sliceSections_boxFst_mul, RingHom.id_apply, smul_eq_mul] })
      (fun V V' hV hV' h P => ?_) b j₀ h₀ f hgen hdim).exists
    change restrictSections X h (sliceSections hV hR l (z V P)) =
      sliceSections hV' hR l (z V' (restrictVectorField h P))
    rw [restrictSections_sliceSections hV hR hV' h]
    refine congrArg (sliceSections hV' hR l) ?_
    exact (hω.res _ _ P).trans (hω.restrict h _ P).symm
  choose c hc using hsl
  -- the coordinates of the constants are finitely many evaluations
  let ev : (Σ V : X.left.affineOpens, vectorFields X V.1 × Module.Dual k Γ(X.left, V.1)) →
      Module.Dual k (Fin n → k) := fun j =>
    j.2.2 ∘ₗ ∑ i, (LinearMap.proj i).smulRight (frameCoeff b j₀ h₀ f j.2.1 i)
  have hev : ∀ j c, ev j c =
      j.2.2 (∑ i, algebraMap k Γ(X.left, j.1.1) (c i) * frameCoeff b j₀ h₀ f j.2.1 i) :=
    fun j c => by simp [ev, Algebra.smul_def]
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ α ∉ S, c (e.coord α) = 0 :=
    exists_finset_eq_zero_of_separating ev
      (fun d hd => eq_zero_of_sum_frameCoeff b j₀ h₀ f hgen d fun V hV P =>
        (Module.forall_dual_apply_eq_zero_iff k _).1 fun lf =>
          (hev ⟨⟨V, hV⟩, P, lf⟩ d).symm.trans (hd _))
      (fun α => c (e.coord α)) fun j => by
        obtain ⟨s, hs⟩ := exists_finset_sliceSections_eq_zero j.1.2 hR e (z j.1.1 j.2.1)
        exact ⟨s, fun α hα => (hev j _).trans
          ((congrArg j.2.2 ((hc (e.coord α) j.1.1 j.1.2 j.2.1).symm.trans (hs α hα))).trans
            (map_zero _))⟩
  refine ⟨fun i => ∑ α ∈ S, c (e.coord α) i • e α, fun V hV P => ?_⟩
  refine eq_of_forall_sliceSections_eq hV hR e fun α => (hc (e.coord α) V hV P).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (boxSnd V R _), sliceSections_boxFst_mul, sliceSections_boxSnd, mul_comm]
  refine congrArg (_ * algebraMap k _ ·) ?_
  simp only [map_sum, map_smul, e.coord_apply, e.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · exact (_root_.mul_one _).symm
  · exact congrFun (hS α h) i

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hgen in
/-- **Every form along `X` is a unique combination with functions of `T` as coefficients.** -/
theorem existsUnique_isFrameCombination (hω : IsFormAlong ω)
    (hdim : letI := functionFieldAlgebra X.hom
      topologicalKrullDim G.left = (genus k X.left.functionField : ℕ)) :
    ∃! t : Fin n → Γ(T.left, ⊤), IsFrameCombination b j₀ h₀ f ω t := by
  let I := {R : T.left.Opens // IsAffineOpen R}
  choose t ht using fun R : I =>
    hω.exists_affine (b := b) (j₀ := j₀) (h₀ := h₀) (f := f) hgen hdim R.2
  have htR : ∀ R : I, IsFrameCombination b j₀ h₀ f ω (t R) := fun R =>
    hω.isFrameCombination fun V hV R' hR' hR'R P => by
      have hb : productBox V R' ≤ productBox V R.1 := fun _ hz => ⟨hz.1, hR'R hz.2⟩
      have e := congrArg (restrictSections (X ⊗ T) hb) (ht R V hV P)
      rw [hω.res, map_sum] at e
      refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [_root_.map_mul]
      simp only [boxFst, boxSnd, InvariantFrame.pullSection_restrictSections]
      exact congrArg₂ (· * ·) (InvariantFrame.map_pullSection _ _ _ _)
        (InvariantFrame.map_pullSection _ _ _ _)
  have hcov : (⊤ : T.left.Opens) ≤ ⨆ R : I, R.1 := fun z _ => by
    obtain ⟨R, hR, hzR, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) trivial
    exact Opens.mem_iSup.2 ⟨⟨R, hR⟩, hzR⟩
  have hglue : ∀ i, ∃ τ : Γ(T.left, ⊤), ∀ R : I, restrictSections T le_top τ = t R i := fun i => by
    refine (T.left.sheaf.existsUnique_gluing' (fun R : I => R.1) ⊤ (fun R => homOfLE le_top)
      hcov (fun R => t R i) fun R R' => ?_).exists
    change restrictSections T (inf_le_left : R.1 ⊓ R'.1 ≤ R.1) _ =
      restrictSections T (inf_le_right : R.1 ⊓ R'.1 ≤ R'.1) _
    refine eq_of_forall_affine fun R'' h hR'' => ?_
    rw [restrictSections_restrictSections, restrictSections_restrictSections]
    exact congrFun (((htR R).restrict (h.trans inf_le_left)).unique_affine hgen hR''
      ((htR R').restrict (h.trans inf_le_right))) i
  choose τ hτ using hglue
  refine ⟨τ, hω.isFrameCombination fun V hV R' hR' hR'R P => ?_, fun τ' hτ' => funext fun i => ?_⟩
  · simp only [hτ _ ⟨R', hR'⟩]
    exact htR ⟨R', hR'⟩ V (productBox V R') inf_le_left inf_le_right P
  · refine TopCat.Sheaf.eq_of_locally_eq' T.left.sheaf (fun R : I => R.1) ⊤
      (fun R => homOfLE le_top) hcov _ _ fun R => ?_
    exact (congrFun ((hτ'.restrict le_top).unique_affine hgen R.2 (htR R)) i).trans (hτ i R).symm

end SatakeTheory.RankOne.ClassicalLanglands

end
