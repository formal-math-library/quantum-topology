import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Kernel.CloseInclusion
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianTransport.SectionDefect

/-!
# The defect of a local lift is a coboundary

Let a lift of the points of a group scheme close to `1` over an open of parameters be given in
characteristic zero.  At two points that are `1` modulo a nilpotent ideal its defect is the value
of one tensor, found at a universal pair of points, so it is a combination of products of their
coordinates; being a symmetric cocycle, it is then the coboundary of its splitting function.

Points of the two submonoids are compared only through `coe_inclusionClose`, so that checking the
proofs stays cheap.

## Main definitions

* `LanglandsSpectral.defectSplitting`: the splitting function.

## Main results

* `LanglandsSpectral.isBilinearCombination_defect`
* `LanglandsSpectral.defect_eq_defectSplitting`: the defect is its coboundary.
* `LanglandsSpectral.map_defectSplitting`: it is natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace DeRhamCrystal
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj TensorProduct

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- Sums of combinations of products of coordinates are such combinations. -/
theorem isBilinearCombination_add {G : Type*} [CommMonoid G] {B : Type*} [CommRing B]
    {m : Ideal B} {T : Type*} [CommRing T] {I : Ideal T} (κ : InfinitesimalCoordinates G m I)
    {lam lam' : G → G → T} (h : κ.IsBilinearCombination lam)
    (h' : κ.IsBilinearCombination lam') :
    κ.IsBilinearCombination fun x y => lam x y + lam' x y := by
  obtain ⟨s, r, b, c, hbc, hlam⟩ := h
  obtain ⟨s', r', b', c', hbc', hlam'⟩ := h'
  let even : ℕ ↪ ℕ := ⟨fun i => 2 * i, fun i j e => by simpa using e⟩
  let odd : ℕ ↪ ℕ := ⟨fun i => 2 * i + 1, fun i j e => by simpa using e⟩
  have hd : Disjoint (s.map even) (s'.map odd) :=
    Finset.disjoint_left.2 fun l hl hl' => by
      simp only [Finset.mem_map, even, odd, Function.Embedding.coeFn_mk] at hl hl'
      omega
  refine ⟨(s.map even).disjUnion (s'.map odd) hd,
    fun l => if l % 2 = 0 then r (l / 2) else r' (l / 2),
    fun l => if l % 2 = 0 then b (l / 2) else b' (l / 2),
    fun l => if l % 2 = 0 then c (l / 2) else c' (l / 2),
    fun l => by dsimp only; split_ifs; exacts [hbc _, hbc' _], fun x y => ?_⟩
  simp only [Finset.sum_disjUnion, Finset.sum_map, even, odd, Function.Embedding.coeFn_mk]
  simp [hlam, hlam', Nat.mul_add_div]

section Coordinates

variable {k : Type u} [CommRing k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {B : Type u} [CommRing B] [Algebra k B] (χ : UnitChart A B) {T : Type u} [CommRing T]
  [Algebra k T] {I : Ideal T} (hI : IsNilpotent I) {M : ℕ}

/-- The coordinates of a point that is `1` modulo an ideal of vanishing `M`-th power, on the
neighbourhood of order `M` of the unit. -/
def neighbourhoodCoord (hM : I ^ M = ⊥) (x : congruenceUnit A I) :
    B ⧸ RingHom.ker χ.unit ^ M →ₐ[k] T :=
  Ideal.Quotient.liftₐ _ (χ.coord (inclusionClose hI x).1 (isClose_closeUnit _)) fun _ hz =>
    χ.coord_eq_zero_of_mem_pow hM _ (coe_inclusionClose_mem hI x) hz

/-- On the chart they are the coordinates. -/
theorem neighbourhoodCoord_comp (hM : I ^ M = ⊥) (x : congruenceUnit A I) :
    (neighbourhoodCoord χ hI hM x).comp (Ideal.Quotient.mkₐ k _) =
      χ.coord (inclusionClose hI x).1 (isClose_closeUnit _) :=
  AlgHom.ext fun _ => rfl

/-- The unit on the neighbourhood. -/
def neighbourhoodUnit (hM : M ≠ 0) : B ⧸ RingHom.ker χ.unit ^ M →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ χ.unit fun _ hz => Ideal.pow_le_self hM hz

/-- The coordinates of `1` are the unit. -/
theorem neighbourhoodCoord_one (hM : I ^ M = ⊥) (hM₀ : M ≠ 0) :
    neighbourhoodCoord χ hI hM 1 = (Algebra.ofId k T).comp (neighbourhoodUnit χ hM₀) :=
  Ideal.Quotient.algHom_ext _ <| (neighbourhoodCoord_comp χ hI hM 1).trans <|
    (χ.coord_of_eq_one ((coe_inclusionClose hI 1).trans (OneMemClass.coe_one _)) _).trans <|
      AlgHom.ext fun _ => rfl

/-- At a pair of points, the value of a tensor over the neighbourhood in both. -/
def pairValue (hM : I ^ M = ⊥) (x y : congruenceUnit A I) :
    T ⊗[k] ((B ⧸ RingHom.ker χ.unit ^ M) ⊗[k] (B ⧸ RingHom.ker χ.unit ^ M)) →ₐ[k] T :=
  Algebra.TensorProduct.lift (AlgHom.id k T)
    (Algebra.TensorProduct.lift (neighbourhoodCoord χ hI hM x) (neighbourhoodCoord χ hI hM y)
      fun _ _ => Commute.all _ _) fun _ _ => Commute.all _ _

/-- A point given in the chart goes to the point whose coordinates are the composite. -/
theorem pullClose_eq_of_coord {T₀ : Type u} [CommRing T₀] [Algebra k T₀] (φ : T₀ →ₐ[k] T)
    (g : B →ₐ[k] T₀) (hg : algHomEquivSpec g ≫ χ.map ∈ closeUnit A T₀) {t : closeUnit A T}
    (h : φ.comp g = χ.coord t.1 (isClose_closeUnit t)) :
    pullClose φ ⟨algHomEquivSpec g ≫ χ.map, hg⟩ = t :=
  Subtype.ext ((coe_pullClose φ _).trans ((algHomEquivSpec_comp_assoc φ g χ.map).symm.trans
    (by rw [h, χ.coord_map])))

variable [IsCommMonObj A]

/-- The coordinates of an included point. -/
theorem coord_inclusionClose (x : congruenceUnit A I) (a : B) :
    χ.coord (inclusionClose hI x).1 (isClose_closeUnit _) a = (χ.coordinates hI).coord x a := by
  rw [χ.coordinates_coord]
  exact DFunLike.congr_fun
    (χ.coord_eq _ ((χ.coord_map x.1 _).trans (coe_inclusionClose hI x).symm)) a

/-- **The mixed part of the values of a tensor is a combination of products of coordinates.** -/
theorem isBilinearCombination_pairValue (hM : I ^ M = ⊥) (hM₀ : M ≠ 0)
    (z : T ⊗[k] ((B ⧸ RingHom.ker χ.unit ^ M) ⊗[k] (B ⧸ RingHom.ker χ.unit ^ M))) :
    (χ.coordinates hI).IsBilinearCombination fun x y =>
      pairValue χ hI hM x y z - pairValue χ hI hM x 1 z - pairValue χ hI hM 1 y z +
        pairValue χ hI hM 1 1 z := by
  induction z with
  | zero => exact ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => ⟨Ideal.zero_mem _, Ideal.zero_mem _⟩, fun x y => by simp⟩
  | tmul r w =>
    obtain ⟨s, b, c, hbc, hexp⟩ := Algebra.TensorProduct.exists_lift_expansion
      (Ideal.Quotient.mkₐ k (RingHom.ker χ.unit ^ M)) Ideal.Quotient.mk_surjective
      (neighbourhoodUnit χ hM₀) w
    refine ⟨s, fun _ => r, b, c, fun l => ⟨?_, ?_⟩, fun x y => ?_⟩
    · exact RingHom.mem_ker.2 (hbc l).1
    · exact RingHom.mem_ker.2 (hbc l).2
    · simp only [pairValue, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
        neighbourhoodCoord_one χ hI hM hM₀]
      rw [hexp T (neighbourhoodCoord χ hI hM x) (neighbourhoodCoord χ hI hM y), mul_add, mul_sub,
        mul_add, Finset.mul_sum]
      simp only [← coord_inclusionClose χ hI, ← neighbourhoodCoord_comp χ hI hM, mul_assoc,
        AlgHom.comp_apply]
      abel
  | add z z' h h' =>
    convert isBilinearCombination_add _ h h' using 3 with x y
    simp only [map_add]
    abel

end Coordinates

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {A V : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {O : V.left.Opens}
  (N : E.NearSection e₀ O) (Φ : E.Addition e₀) {T T' : Type u} [CommRing T] [Algebra k T]
  [Algebra ℚ T] [CommRing T'] [Algebra k T'] [Algebra ℚ T']
  {B : Type u} [CommRing B] [Algebra k B] [IsNoetherianRing B] (χ : UnitChart A B)
  (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))

omit [CharZero k] [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] [IsNoetherianRing B] in
/-- The defect at two points is the image of that at points of the chart mapping to them. -/
theorem map_defect_chart (φ : T →ₐ[k] T') {g₁ g₂ : B →ₐ[k] T}
    (h₁ : algHomEquivSpec g₁ ≫ χ.map ∈ closeUnit A T)
    (h₂ : algHomEquivSpec g₂ ≫ χ.map ∈ closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) {x y : closeUnit A T'}
    (hx : φ.comp g₁ = χ.coord x.1 (isClose_closeUnit x))
    (hy : φ.comp g₂ = χ.coord y.1 (isClose_closeUnit y))
    {w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ V} (hw : algHomEquivSpec φ ≫ v = w)
    (hwO : ∀ z, w.left z ∈ O) :
    φ (N.defect Φ ⟨_, h₁⟩ ⟨_, h₂⟩ v hv) = N.defect Φ x y w hwO := by
  subst hw
  rw [N.map_defect Φ φ _ _ v hv hwO, pullClose_eq_of_coord χ φ g₁ h₁ hx,
    pullClose_eq_of_coord χ φ g₂ h₂ hy]

omit [CharZero k] [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] [IsNoetherianRing B] in
/-- The defect at two points is the image of one element of an algebra under parameters and two
copies of the neighbourhood, along the maps of that algebra extending them. -/
theorem exists_defect_eq_map {I : Ideal T} (hI : IsNilpotent I) {M : ℕ} (hM : I ^ M = ⊥)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) (inl : T →ₐ[k] T')
    (j₁ j₂ : B ⧸ RingHom.ker χ.unit ^ M →ₐ[k] T') :
    ∃ z : T', ∀ (x y : congruenceUnit A I) (ψ : T' →ₐ[k] T), ψ.comp inl = AlgHom.id k T →
      ψ.comp j₁ = neighbourhoodCoord χ hI hM x → ψ.comp j₂ = neighbourhoodCoord χ hI hM y →
        N.defect Φ (inclusionClose hI x) (inclusionClose hI y) v hv = ψ z := by
  have hg (j : B ⧸ RingHom.ker χ.unit ^ M →ₐ[k] T') :
      algHomEquivSpec (j.comp (Ideal.Quotient.mkₐ k _)) ≫ χ.map ∈ closeUnit A T' :=
    χ.mem_congruenceUnit_of_coord fun b hb => mem_nilradical.2 <| IsNilpotent.map
      ⟨M, (map_pow (Ideal.Quotient.mkₐ k _) b M).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hb M))⟩ j.toRingHom
  refine ⟨N.defect Φ ⟨_, hg j₁⟩ ⟨_, hg j₂⟩ (algHomEquivSpec inl ≫ v) fun z => hv _,
    fun x y ψ hl h₁ h₂ => ?_⟩
  refine (map_defect_chart N Φ χ ψ (hg j₁) (hg j₂) _ (fun z => hv _) ?_ ?_ ?_ hv).symm
  · rw [← AlgHom.comp_assoc, h₁, neighbourhoodCoord_comp]
  · rw [← AlgHom.comp_assoc, h₂, neighbourhoodCoord_comp]
  · rw [← algHomEquivSpec_comp_assoc, hl, algHomEquivSpec_id, Category.id_comp]

omit [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] [IsNoetherianRing B] in
/-- **The defect is the value of one tensor**, its value at a universal pair of points. -/
theorem exists_pairValue_eq_defect {I : Ideal T} (hI : IsNilpotent I) {M : ℕ} (hM : I ^ M = ⊥)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    ∃ z, ∀ x y : congruenceUnit A I,
      N.defect Φ (inclusionClose hI x) (inclusionClose hI y) v hv =
        pairValue χ hI hM x y z := by
  let C := B ⧸ RingHom.ker χ.unit ^ M
  let T₀ := T ⊗[k] (C ⊗[k] C)
  let _ : Algebra ℚ T₀ := ((algebraMap k T₀).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨z, hz⟩ := exists_defect_eq_map (T' := T₀) N Φ χ hI hM v hv
    Algebra.TensorProduct.includeLeft
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)
  refine ⟨z, fun x y => hz x y (pairValue χ hI hM x y)
    (Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => Commute.all _ _) ?_ ?_⟩
  · refine AlgHom.ext fun c => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, pairValue,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, map_one, one_mul,
      mul_one]
  · refine AlgHom.ext fun c => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, pairValue,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, map_one, one_mul,
      one_mul]

omit [IsNoetherianRing B] in
include he₀ in
/-- **The defect is a combination of products of coordinates of the two points.** -/
theorem isBilinearCombination_defect {I : Ideal T} (hI : IsNilpotent I)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    (χ.coordinates hI).IsBilinearCombination
      fun x y => N.defect Φ (inclusionClose hI x) (inclusionClose hI y) v hv := by
  obtain ⟨M, hM⟩ := id hI
  have hM' : I ^ (M + 1) = ⊥ := by rw [pow_succ, hM, Ideal.zero_eq_bot, Ideal.bot_mul]
  obtain ⟨z, hz⟩ := exists_pairValue_eq_defect N Φ χ hI hM' v hv
  convert isBilinearCombination_pairValue χ hI hM' M.succ_ne_zero z using 3 with x y
  simp only [← hz, map_one, N.defect_one_left Φ he₀, N.defect_one_right Φ he₀, sub_zero, add_zero]

/-- The function whose coboundary is the defect. -/
abbrev defectSplitting (t : closeUnit A T) (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V)
    (hv : ∀ z, v.left z ∈ O) : T :=
  InfinitesimalCoordinates.splitting (fun a b => N.defect Φ a b v hv) t

include he₀ χ in
/-- The sums of the defect along the powers are polynomial in the exponent. -/
theorem isPolynomialSequence_defect (t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    IsPolynomialSequence fun n => ∑ j ∈ Finset.range n, N.defect Φ (t ^ j) t v hv := by
  obtain ⟨I, hI, ht, -⟩ := χ.exists_congruenceUnit (isClose_closeUnit t) (isClose_closeUnit t)
  obtain ⟨P, hP⟩ := ((isBilinearCombination_defect N Φ χ he₀ hI v hv).isPolynomialSequence _ hI
    ⟨t.1, ht⟩ ⟨t.1, ht⟩).1.sum_range
  refine ⟨P, fun n => (hP n).trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  rw [map_pow, show inclusionClose hI ⟨t.1, ht⟩ = t from Subtype.ext (coe_inclusionClose hI _)]

include he₀ χ in
/-- **The defect is the coboundary of the splitting function.** -/
theorem defect_eq_defectSplitting (s t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    N.defect Φ s t v hv = defectSplitting N Φ s v hv + defectSplitting N Φ t v hv -
      defectSplitting N Φ (s * t) v hv := by
  obtain ⟨I, hI, hs, ht⟩ := χ.exists_congruenceUnit (isClose_closeUnit s) (isClose_closeUnit t)
  have e := (χ.coordinates hI).splitting_mul hI (isBilinearCombination_defect N Φ χ he₀ hI v hv)
    (fun x y => N.defect_comm Φ he₀ _ _ v hv)
    (fun x y z => by
      rw [map_mul, map_mul]
      exact N.defect_cocycle Φ he₀ _ _ _ v hv) ⟨s.1, hs⟩ ⟨t.1, ht⟩
  simpa only [defectSplitting, InfinitesimalCoordinates.splitting, map_pow, map_mul,
    show inclusionClose hI ⟨s.1, hs⟩ = s from Subtype.ext (coe_inclusionClose hI _),
    show inclusionClose hI ⟨t.1, ht⟩ = t from Subtype.ext (coe_inclusionClose hI _)] using e

include he₀ χ in
/-- The splitting function is nilpotent. -/
theorem isNilpotent_defectSplitting (t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    IsNilpotent (defectSplitting N Φ t v hv) :=
  mem_nilradical.1 (linearCoefficient_mem (isPolynomialSequence_defect N Φ χ he₀ t v hv)
    fun _ => Ideal.sum_mem _ fun _ _ => mem_nilradical.2 (N.isNilpotent_defect Φ _ _ v hv))

include he₀ χ in
/-- **The splitting function is natural.** -/
theorem map_defectSplitting (φ : T →ₐ[k] T') (t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) (hv') :
    φ (defectSplitting N Φ t v hv) =
      defectSplitting N Φ (pullClose φ t) (algHomEquivSpec φ ≫ v) hv' := by
  refine (map_linearCoefficient φ.toRingHom
    (isPolynomialSequence_defect N Φ χ he₀ t v hv)).trans (congrArg linearCoefficient ?_)
  funext n
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, N.map_defect Φ φ _ _ v hv hv',
    map_pow]

include he₀ χ in
/-- The splitting function vanishes at `1`. -/
theorem defectSplitting_one (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V)
    (hv : ∀ z, v.left z ∈ O) : defectSplitting N Φ 1 v hv = 0 := by
  have e := defect_eq_defectSplitting N Φ χ he₀ 1 1 v hv
  rw [N.defect_one_left Φ he₀, one_mul, add_sub_cancel_right] at e
  exact e.symm

end SatakeTheory.RankOne.LanglandsSpectral

end
