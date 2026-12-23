import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.FormalSection.AdditiveFunctions
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Kernel.SectionSplitting

/-!
# Additive sections with given values at the tangent vectors

Let `E` be a torsor of the multiplicative group on `A × V` with an addition.  A first order section
gives points of `E` over the tangent vectors of a frame at the unit of `A`.  Over an open of
parameters with a lift of the points close to the unit there is exactly one natural additive lift
with these values: the given one moved by a linear form minus the function splitting its defect.

## Main definitions

* `LanglandsSpectral.FirstOrderSection`: points over the tangent vectors.
* `LanglandsSpectral.AdditiveSection`: additive lifts with these values.

## Main results

* `LanglandsSpectral.exists_additiveSection`: existence.
* `LanglandsSpectral.AdditiveSection.map_eq`: uniqueness.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace DeRhamCrystal
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj DualNumber

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- The rational algebra structure of an algebra over a field of characteristic zero. -/
abbrev ratAlgebraOfField (k : Type u) [Field k] [CharZero k] (T : Type u) [CommRing T]
    [Algebra k T] : Algebra ℚ T :=
  ((algebraMap k T).comp (algebraMap ℚ k)).toAlgebra

variable {k : Type u} [Field k] {A V : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {B : Type u} [CommRing B] [Algebra k B] {χ : UnitChart A B} {n : ℕ}
  (E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)) (e₀ : V ⟶ E.tot) (F : TangentFrame χ n)

/-- The point of the dual numbers of a point. -/
abbrev constPoint {T : Type u} [CommRing T] [Algebra k T]
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) :
    (Spec (.of T[ε])).asOver (Spec (.of k)) ⟶ V :=
  algHomEquivSpec (TrivSqZeroExt.inlAlgHom k T T) ≫ v

/-- A **first order section**: natural points of `E` over the tangent vectors of the frame and
the parameters, extending the zero section. -/
structure FirstOrderSection where
  /-- The point over a tangent vector and a parameter. -/
  map : Fin n → ∀ {T : Type u} [CommRing T] [Algebra k T],
    ((Spec (.of T)).asOver (Spec (.of k)) ⟶ V) →
      ((Spec (.of T[ε])).asOver (Spec (.of k)) ⟶ E.tot)
  /-- It lies over them. -/
  map_proj : ∀ (i : Fin n) {T : Type u} [CommRing T] [Algebra k T] (v),
    map i v ≫ E.proj = lift (F.point T i).1 (constPoint v)
  /-- It is natural. -/
  comp_map : ∀ (i : Fin n) {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') (v),
    algHomEquivSpec (dualNumberMap φ) ≫ map i v = map i (algHomEquivSpec φ ≫ v)
  /-- At `ε = 0` it is the zero section. -/
  fst_map : ∀ (i : Fin n) {T : Type u} [CommRing T] [Algebra k T] (v),
    algHomEquivSpec (TrivSqZeroExt.fstHom k T T) ≫ map i v = v ≫ e₀

variable {E e₀ F} (q : FirstOrderSection E e₀ F)

/-- An **additive section** over an open of parameters: an additive lift of the points close to
`1` with the values of `q` at the tangent vectors. -/
structure AdditiveSection (Φ : E.Addition e₀) (O : V.left.Opens) extends E.NearSection e₀ O where
  /-- It takes products to sums. -/
  map_mul : ∀ {T : Type u} [CommRing T] [Algebra k T] (s t : closeUnit A T) (v)
    (hv : ∀ z, v.left z ∈ O) (h : map s v hv ≫ E.proj ≫ snd A V = map t v hv ≫ E.proj ≫ snd A V),
    map (s * t) v hv = Φ.add (map s v hv) (map t v hv) h
  /-- It has the values of the first order section. -/
  map_point : ∀ (i : Fin n) {T : Type u} [CommRing T] [Algebra k T] (v) (hv),
    map (F.point T i) (constPoint v) hv = q.map i v

variable {O : V.left.Opens} (N : E.NearSection e₀ O) {T : Type u} [CommRing T] [Algebra k T]
  (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O)

/-- The parameter with values in the dual numbers stays in the open. -/
theorem constPoint_mem (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V)
    (hv : ∀ z, v.left z ∈ O) : ∀ z, (constPoint v).left z ∈ O :=
  fun _ => hv _

/-- The constant parameter is natural. -/
theorem comp_constPoint {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T') :
    algHomEquivSpec (dualNumberMap φ) ≫ constPoint v =
      constPoint (algHomEquivSpec φ ≫ v) := by
  rw [constPoint, constPoint, ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
  exact congrArg (algHomEquivSpec · ≫ v) (AlgHom.ext fun x =>
    TrivSqZeroExt.ext (by simp) (by simp))

/-- At `ε = 0` the constant parameter is the parameter. -/
theorem fst_constPoint :
    algHomEquivSpec (TrivSqZeroExt.fstHom k T T) ≫ constPoint v = v := by
  rw [constPoint, ← algHomEquivSpec_comp_assoc]
  rw [show (TrivSqZeroExt.fstHom k T T).comp (TrivSqZeroExt.inlAlgHom k T T) = AlgHom.id k T from
    AlgHom.ext fun x => by simp, algHomEquivSpec_id, Category.id_comp]

/-- The element carrying the lift of a tangent vector to its prescribed value. -/
def tangentQuotient (i : Fin n) :
    (Spec (.of T[ε])).asOver (Spec (.of k)) ⟶ multiplicativeGroup k :=
  E.fibreQuotient (N.map (F.point T i) (constPoint v) (constPoint_mem v hv)) (q.map i v)
    ((N.map_proj _ _ _).trans (q.map_proj i v).symm)

/-- Its coefficient at `ε`. -/
def tangentCoefficient (i : Fin n) : T :=
  TrivSqZeroExt.snd (MultiplicativePoint.value (tangentQuotient q N v hv i))

/-- The element is natural. -/
theorem comp_tangentQuotient {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (hv') (i : Fin n) :
    algHomEquivSpec (dualNumberMap φ) ≫ tangentQuotient q N v hv i =
      tangentQuotient q N (algHomEquivSpec φ ≫ v) hv' i := by
  rw [tangentQuotient, E.comp_fibreQuotient]
  unfold tangentQuotient
  congr 1
  · rw [N.comp_map _ _ (constPoint v) (constPoint_mem v hv) fun z => hv _]
    exact N.map_congr (F.pullClose_point φ i) (comp_constPoint v φ) _ _
  · exact q.comp_map i φ v

/-- **The coefficient is natural.** -/
theorem map_tangentCoefficient {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (hv') (i : Fin n) :
    φ (tangentCoefficient q N v hv i) =
      tangentCoefficient q N (algHomEquivSpec φ ≫ v) hv' i := by
  rw [tangentCoefficient, tangentCoefficient, ← comp_tangentQuotient q N v hv φ hv' i,
    MultiplicativePoint.value_comp, snd_dualNumberMap]

/-- **The element is the exponential of the coefficient times `ε`.** -/
theorem tangentQuotient_eq [Algebra ℚ T] (i : Fin n) :
    tangentQuotient q N v hv i =
      MultiplicativePoint.expPoint (TrivSqZeroExt.inr (tangentCoefficient q N v hv i)) := by
  have h0 : algHomEquivSpec (TrivSqZeroExt.fstHom k T T) ≫ tangentQuotient q N v hv i = 1 := by
    rw [tangentQuotient, E.comp_fibreQuotient]
    refine (E.eq_fibreQuotient _ (g := 1) ?_).symm
    rw [E.action.act_one_point, q.fst_map,
      N.comp_map _ _ (constPoint v) (constPoint_mem v hv) (fun z => hv _),
          N.map_congr (F.pullClose_fst_point T i)
        (fst_constPoint v) _ hv, N.map_one]
  have h1 := congrArg MultiplicativePoint.value h0
  rw [MultiplicativePoint.value_comp, MultiplicativePoint.value_one] at h1
  have hsq : (TrivSqZeroExt.inr (tangentCoefficient q N v hv i) : T[ε]) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  refine MultiplicativePoint.value_injective ?_
  rw [MultiplicativePoint.value_expPoint ⟨2, hsq⟩, IsNilpotent.exp_eq_sum hsq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_inr, add_zero]
    exact h1
  · simp [tangentCoefficient]

variable [CharZero k] [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] [IsNoetherianRing B]
  (Φ : E.Addition e₀) (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))

variable (χ) in
include χ he₀ in
omit [IsNoetherianRing B] in
/-- The defect vanishes at points that are `1` modulo an ideal of square zero. -/
theorem defect_eq_zero_of_sq [Algebra ℚ T] {J : Ideal T} (hJ : J * J = ⊥) (s t : closeUnit A T)
    (hs : s.1 ∈ congruenceUnit A J) (ht : t.1 ∈ congruenceUnit A J) :
    N.defect Φ s t v hv = 0 := by
  have hJ' : IsNilpotent J := ⟨2, (sq J).trans (hJ.trans Ideal.zero_eq_bot.symm)⟩
  obtain ⟨S, r, b, c, hbc, h⟩ := isBilinearCombination_defect N Φ χ he₀ hJ' v hv
  refine (h ⟨s.1, hs⟩ ⟨t.1, ht⟩).trans (Finset.sum_eq_zero fun l _ => ?_)
  rw [mul_assoc, show (χ.coordinates hJ').coord ⟨s.1, hs⟩ (b l) *
      (χ.coordinates hJ').coord ⟨t.1, ht⟩ (c l) = 0 from Ideal.mem_bot.1 (hJ ▸
        Ideal.mul_mem_mul ((χ.coordinates hJ').coord_mem _ _ (hbc l).1)
          ((χ.coordinates hJ').coord_mem _ _ (hbc l).2)), mul_zero]

include he₀ in
omit [IsNoetherianRing B] in
/-- The splitting function vanishes at the tangent vectors. -/
theorem split_point [Algebra ℚ T] (i : Fin n) (w : (Spec (.of T[ε])).asOver (Spec (.of k)) ⟶ V)
    (hw : ∀ z, w.left z ∈ O) : defectSplitting N Φ (F.point T i) w hw = 0 := by
  have h : ∀ m : ℕ, N.defect Φ (F.point T i ^ m) (F.point T i) w hw = 0 := fun m =>
    defect_eq_zero_of_sq χ N w hw Φ he₀ (dualIdeal_mul_self (k := k) (T := T)) _ _
      (by rw [SubmonoidClass.coe_pow]; exact pow_mem (F.point_mem T i) m) (F.point_mem T i)
  simp only [defectSplitting, InfinitesimalCoordinates.splitting, h,
      Finset.sum_const_zero,
    linearCoefficient_const]

/-- The exponent of the additive lift. -/
def additiveExponent (t : closeUnit A T) : T :=
  letI := ratAlgebraOfField k T
  F.linearForm (tangentCoefficient q N v hv) t - defectSplitting N Φ t v hv

omit [IsAlgClosed k] [IsAbelianVariety A] [IsNoetherianRing B] in
/-- The exponent does not depend on the rational structure. -/
theorem additiveExponent_eq [inst : Algebra ℚ T] (t : closeUnit A T) :
    additiveExponent q N v hv Φ t =
      F.linearForm (tangentCoefficient q N v hv) t - defectSplitting N Φ t v hv := by
  obtain rfl : inst = ratAlgebraOfField k T := Subsingleton.elim _ _
  rfl

variable (k) in
/-- The exponential point with the rational structure of an algebra over a field. -/
def expPoint' (a : T) : (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k :=
  letI := ratAlgebraOfField k T
  MultiplicativePoint.expPoint a

omit [IsAlgClosed k] in
/-- It is the exponential for any rational structure. -/
theorem expPoint'_eq [inst : Algebra ℚ T] (a : T) :
    expPoint' k a = MultiplicativePoint.expPoint a := by
  obtain rfl : inst = ratAlgebraOfField k T := Subsingleton.elim _ _
  rfl

include he₀ in
/-- The exponent is nilpotent. -/
theorem isNilpotent_additiveExponent (t : closeUnit A T) :
    IsNilpotent (additiveExponent q N v hv Φ t) :=
  letI := ratAlgebraOfField k T
  (Commute.all _ _).isNilpotent_sub (F.isNilpotent_linearForm _ t)
    (isNilpotent_defectSplitting N Φ χ he₀ t v hv)

include N he₀ in
/-- **An additive section exists over an open with lifts.** -/
theorem exists_additiveSection : Nonempty (AdditiveSection q Φ O) := by
  let s : ∀ {T : Type u} [CommRing T] [Algebra k T] (_ : closeUnit A T)
      (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V), (∀ z, v.left z ∈ O) →
        ((Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot) := fun t v hv =>
    lift (N.map t v hv) (expPoint' k (additiveExponent q N v hv Φ t)) ≫ E.act
  refine ⟨{
    map := s
    map_proj := fun t v hv => ?_
    comp_map := fun {T T'} _ _ _ _ φ t v hv hv' => ?_
    map_one := fun {T} _ _ v hv => ?_
    map_mul := fun {T} _ _ a b v hv h => ?_
    map_point := fun i {T} _ _ v hv => ?_ }⟩
  · rw [Category.assoc, E.act_proj, lift_fst_assoc, N.map_proj]
  · let := ratAlgebraOfField k T
    let := ratAlgebraOfField k T'
    simp only [s, comp_lift_assoc, N.comp_map φ t v hv hv', expPoint'_eq, additiveExponent_eq]
    rw [MultiplicativePoint.comp_expPoint φ (by
      simpa only [additiveExponent_eq] using isNilpotent_additiveExponent q N v hv Φ he₀ t),
      map_sub, F.map_linearForm, map_defectSplitting N Φ χ he₀ φ t v hv hv']
    simp only [map_tangentCoefficient q N v hv φ hv']
  · let := ratAlgebraOfField k T
    simp only [s, expPoint'_eq, additiveExponent_eq]
    rw [F.linearForm_one, defectSplitting_one N Φ χ he₀, sub_zero,
      MultiplicativePoint.expPoint_zero, E.action.act_one_point, N.map_one]
  · let := ratAlgebraOfField k T
    have hn := fun t => isNilpotent_additiveExponent q N v hv Φ he₀ (T := T) t
    simp only [additiveExponent_eq] at hn
    simp only [s, expPoint'_eq, additiveExponent_eq]
    rw [Φ.add_act_left _ _ _ (by rw [SchemeTorsor.act_proj_snd]; exact N.addable a b v hv),
      Φ.add_act_right _ _ _ (N.addable a b v hv), ← N.act_expPoint_defect Φ a b v hv,
      ← E.action.act_mul, ← E.action.act_mul,
      ← MultiplicativePoint.expPoint_add (hn b) (hn a),
      ← MultiplicativePoint.expPoint_add (N.isNilpotent_defect Φ a b v hv)
        ((Commute.all _ _).isNilpotent_add (hn b) (hn a))]
    congr 3
    rw [F.linearForm_mul, defect_eq_defectSplitting N Φ χ he₀ a b v hv]
    ring
  · let := ratAlgebraOfField k T
    have hc : tangentCoefficient q N (constPoint v) hv = fun j =>
        TrivSqZeroExt.inl (tangentCoefficient q N v (fun z => by
          have h := hv ((algHomEquivSpec (TrivSqZeroExt.fstHom k T T)).left z)
          rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, fst_constPoint] at h) j) :=
      funext fun j => (map_tangentCoefficient q N v _ (TrivSqZeroExt.inlAlgHom k T T) hv j).symm
    simp only [s, expPoint'_eq, additiveExponent_eq]
    rw [split_point N Φ he₀ i _ hv, sub_zero, hc, F.linearForm_point, ← tangentQuotient_eq]
    exact E.act_fibreQuotient _ _ _

variable {q} {Φ} {O' : V.left.Opens} (S : AdditiveSection q Φ O)
  (S' : AdditiveSection q Φ O')

/-- The element between two additive sections. -/
def sectionsQuotient {T : Type u} [CommRing T] [Algebra k T] (t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O)
    (hv' : ∀ z, v.left z ∈ O') :
    (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k :=
  E.fibreQuotient (S.map t v hv) (S'.map t v hv')
    ((S.map_proj _ _ _).trans (S'.map_proj _ _ _).symm)

omit [IsAlgClosed k] [IsAbelianVariety A] in
/-- **Additive sections with the same values at the tangent vectors agree.** -/
theorem AdditiveSection.map_eq (t : closeUnit A T) (hv' : ∀ z, v.left z ∈ O') :
    S.map t v hv = S'.map t v hv' := by
  let rat : ∀ (T' : Type u) [CommRing T'] [Algebra k T'], Algebra ℚ T' := fun T' _ _ =>
    ratAlgebraOfField k T'
  let g : ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T'), closeUnit A T' →
      ((Spec (.of T')).asOver (Spec (.of k)) ⟶ multiplicativeGroup k) := fun T' _ _ φ t =>
    sectionsQuotient S S' t (algHomEquivSpec φ ≫ v) (fun z => hv _) (fun z => hv' _)
  have hunip : ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T') t,
      IsNilpotent (MultiplicativePoint.value (g T' φ t) - 1) := fun T' _ _ φ t => by
    refine mem_nilradical.1 (MultiplicativePoint.value_sub_one_mem ?_)
    simp only [g, sectionsQuotient, E.comp_fibreQuotient]
    refine (E.eq_fibreQuotient _ (g := 1) ?_).symm
    rw [E.action.act_one_point, S.reduced_map, S'.reduced_map]
  have hgnat : ∀ {T' T'' : Type u} [CommRing T'] [Algebra k T'] [CommRing T''] [Algebra k T'']
      (ψ : T' →ₐ[k] T'') (φ : T →ₐ[k] T') (t : closeUnit A T'),
      algHomEquivSpec ψ ≫ g T' φ t = g T'' (ψ.comp φ) (pullClose ψ t) := by
    intro T' T'' _ _ _ _ ψ φ t
    simp only [g, sectionsQuotient, E.comp_fibreQuotient]
    congr 1
    · rw [S.comp_map ψ t _ _ fun z => hv _]
      exact S.map_congr rfl (algHomEquivSpec_comp_assoc _ _ _).symm _ _
    · rw [S'.comp_map ψ t _ _ fun z => hv' _]
      exact S'.map_congr rfl (algHomEquivSpec_comp_assoc _ _ _).symm _ _
  have hgmul : ∀ {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
      (a b : closeUnit A T'), g T' φ (a * b) = g T' φ a * g T' φ b := by
    intro T' _ _ φ a b
    refine (E.eq_fibreQuotient _ ?_).symm
    rw [S.map_mul a b _ _ (S.addable a b _ _), S'.map_mul a b _ _ (S'.addable a b _ _)]
    have ha := E.act_fibreQuotient (S.map a (algHomEquivSpec φ ≫ v) fun z => hv _)
      (S'.map a (algHomEquivSpec φ ≫ v) fun z => hv' _)
      ((S.map_proj _ _ _).trans (S'.map_proj _ _ _).symm)
    have hb := E.act_fibreQuotient (S.map b (algHomEquivSpec φ ≫ v) fun z => hv _)
      (S'.map b (algHomEquivSpec φ ≫ v) fun z => hv' _)
      ((S.map_proj _ _ _).trans (S'.map_proj _ _ _).symm)
    rw [E.action.act_mul, SchemeTorsor.act_act_comm, ← Φ.add_act_right _ _ (g T' φ b),
      ← Φ.add_act_left _ _ (g T' φ a)]
    · exact Φ.add_congr ha hb _ _
    · rw [SchemeTorsor.act_proj_snd, SchemeTorsor.act_proj_snd]
      exact S.addable a b _ _
    · rw [SchemeTorsor.act_proj_snd]
      exact S.addable a b _ _
  let d : ∀ (T' : Type u) [CommRing T'] [Algebra k T'], (T →ₐ[k] T') → closeUnit A T' → T' :=
    fun T' _ _ φ t =>
      letI := ratAlgebraOfField k T'
      IsNilpotent.logUnipotent (MultiplicativePoint.value (g T' φ t))
  have hd := F.eq_zero_of_tangent (T := T) d ?_ ?_ ?_ t
  · let := ratAlgebraOfField k T
    have h : g T (AlgHom.id k T) t = 1 := by
      rw [← MultiplicativePoint.expPoint_log (hunip T _ t)]
      change MultiplicativePoint.expPoint (d T (AlgHom.id k T) t) = 1
      rw [hd, MultiplicativePoint.expPoint_zero]
    have e : algHomEquivSpec (AlgHom.id k T) ≫ v = v := by
      rw [algHomEquivSpec_id, Category.id_comp]
    refine (S.map_congr rfl e (fun z => hv _) hv).symm.trans (Eq.trans ?_ (S'.map_congr rfl e
      (fun z => hv' _) hv'))
    refine Eq.trans ?_ (E.act_fibreQuotient (S.map t (algHomEquivSpec (AlgHom.id k T) ≫ v)
      fun z => hv _) _ ((S.map_proj _ _ _).trans (S'.map_proj _ _ _).symm))
    rw [show E.fibreQuotient _ _ _ = g T (AlgHom.id k T) t from rfl, h, E.action.act_one_point]
  · intro T' T'' _ _ _ _ ψ φ t
    let := ratAlgebraOfField k T'
    let := ratAlgebraOfField k T''
    change ψ (IsNilpotent.logUnipotent _) = IsNilpotent.logUnipotent _
    rw [← hgnat ψ φ t, MultiplicativePoint.value_comp]
    exact IsNilpotent.map_logUnipotent ψ (hunip T' φ t)
  · intro T' _ _ φ a b
    let := ratAlgebraOfField k T'
    change IsNilpotent.logUnipotent _ = _ + _
    rw [hgmul, MultiplicativePoint.value_mul]
    exact IsNilpotent.logUnipotent_mul (hunip T' φ a) (hunip T' φ b)
  · intro i
    let := ratAlgebraOfField k T[ε]
    change IsNilpotent.logUnipotent (MultiplicativePoint.value (sectionsQuotient S S' _ _ _ _)) = 0
    rw [show sectionsQuotient S S' (F.point T i) (constPoint v) (fun z => hv _)
        (fun z => hv' _) = 1 from (E.eq_fibreQuotient _ (by
          rw [E.action.act_one_point, S.map_point, S'.map_point])).symm,
      MultiplicativePoint.value_one]
    exact IsNilpotent.logUnipotent_one

end SatakeTheory.RankOne.LanglandsSpectral

end
