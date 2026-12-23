/-
A functional on the interval whose Laplacian cancels the perturbation of the boundary operator.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces
import Canon.Lemmas.FieldTheory.BVBFV.IntervalGaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualImage

/-!
# A functional on the interval

On the interval with both ends in the `B`-representation take the source `A` as interaction.  Of its
vertices only a single one can reach an end without leaving more than one field there, and it puts
the constant one in the place of a field `𝔹`.  So the Laplacian and the perturbation of the boundary
operator take the functional `𝔹(0) - i s λ ħ⁻¹ z⁺ z` to multiples of `λ`, where `λ` counts vertices
and `z`, `z⁺` are the residual coordinates.

This file contains examples and lemmas only.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff
open QuantisationTheory.BVBFV

namespace BVBFV.SourceFunctional

open IntervalModel

/-- The coordinates on the residual fields of the interval. -/
def intervalBases : ResidualBases gauge :=
  ⟨rankA, basisA, basisB, duality_basis⟩

/-- The interaction `A` on the interval. -/
@[reducible] def source : Interaction 0 free.M Unit where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 1
  field _ _ := Sum.inl ()
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq _ := by simp [fieldDegree]
  isSmooth _ := isSmoothForm_constantForm 1
  closed _ := extDeriv_constantForm 1

/-- The end `0` of the interval. -/
abbrev left : free.N := Sum.inl 0

/-- The value at the end `0` of a field `𝔹` that is a function. -/
def endValue : (intervalBases.gaugeData.variables Unit).Point → ℝ
  | ⟨Sum.inr (false, ⟨[_], _⟩, 0), β⟩ => β.1 left ![]
  | _ => 0

/-- The coordinate `z` (`true`) or `z⁺` (`false`) of the interval. -/
def residualValue (inA : Bool) : (intervalBases.gaugeData.variables Unit).Point → ℝ
  | ⟨Sum.inl (b, _, _), a⟩ => if b = inA then a else 0
  | _ => 0

/-- The functional `𝔹(0) - i s λ ħ⁻¹ z⁺ z`, where `λ` counts vertices. -/
def sourceFunctional (s : ℝ) : List (intervalBases.gaugeData.variables Unit).Point → StateRing
  | [x] => constantCoefficient (endValue x : ℝ) 0
  | [x, y] => PowerSeries.X * constantCoefficient
      (-Complex.I * (s * residualValue false x * residualValue true y : ℝ)) (-1)
  | _ => 0

/-- The constant functional `c λ ħᵉ`. -/
def vertexConstant (c : ℂ) (e : ℤ) : List (intervalBases.gaugeData.variables Unit).Point → StateRing
  | [] => PowerSeries.X * constantCoefficient c e
  | _ => 0

/-- Multiples of a constant functional. -/
theorem constantCoefficient_mul_vertexConstant (a c : ℂ) (d e : ℤ)
    (l : List (intervalBases.gaugeData.variables Unit).Point) :
    constantCoefficient a d * vertexConstant c e l = vertexConstant (a * c) (d + e) l := by
  rcases l with _ | ⟨x, l⟩
  · exact (mul_left_comm _ _ _).trans (congrArg (_ * ·) (constantCoefficient_mul _ _ _ _))
  · exact mul_zero _

/-- Sums of constant functionals. -/
theorem vertexConstant_add (c c' : ℂ) (e : ℤ)
    (l : List (intervalBases.gaugeData.variables Unit).Point) :
    vertexConstant c e l + vertexConstant c' e l = vertexConstant (c + c') e l := by
  rcases l with _ | ⟨x, l⟩
  · simp [vertexConstant, constantCoefficient, hbarMonomial, mul_add, add_mul]
  · exact add_zero _

/-- A constant functional is zero exactly if its constant is. -/
theorem vertexConstant_eq_zero_iff (c : ℂ) (e : ℤ) :
    (∀ l, vertexConstant c e l = 0) ↔ c = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := congrArg (fun a => (PowerSeries.coeff (0 + 1) a).coeff e) (h [])
    rwa [vertexConstant, PowerSeries.coeff_succ_X_mul, coeff_coeff_constantCoefficient,
      if_pos ⟨rfl, rfl⟩, map_zero] at h1
  · rintro rfl (_ | ⟨x, l⟩)
    · simp [vertexConstant, constantCoefficient, hbarMonomial]
    · rfl

/-- All insertions at vertices of `A` and at fields `𝔹` are fields `A`. -/
theorem field_eq {k : ℕ} (τ : Fin k → source.Monomial)
    {S : List (intervalBases.gaugeData.variables Unit).Point}
    (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (false, J))
    (h : HalfEdge source intervalBases.gaugeData τ S) : h.field = Sum.inl () := by
  rcases h with h | ⟨b, p⟩
  · rfl
  · obtain ⟨J, hJ⟩ := hS _ (List.get_mem S ((boundaryPositions intervalBases.gaugeData S).get b))
    have hb : blockAt intervalBases.gaugeData S b = (false, J) := by rw [blockAt, hJ]; rfl
    exact if_neg (by simp [hb])

/-- Nothing is joined in a collapse onto the `B`-part. -/
theorem join_eq_none {k : ℕ} {τ : Fin k → source.Monomial}
    {S : List (intervalBases.gaugeData.variables Unit).Point}
    (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (false, J))
    {Q : HalfEdge source intervalBases.gaugeData τ S →
      Option (HalfEdge source intervalBases.gaugeData τ S)}
    (hQ : IsCollapsedGraph source intervalBases.gaugeData τ S false Q) : Q = fun _ => none := by
  funext h
  cases e : Q h with
  | none => rfl
  | some h' =>
    rcases (hQ.1 h h' e).2.1 with ⟨i, -, h2⟩ | ⟨i, h1, -⟩
    · exact absurd ((field_eq τ hS h').symm.trans h2) Sum.inl_ne_inr
    · exact absurd ((field_eq τ hS h).symm.trans h1) Sum.inl_ne_inr

/-- All insertions make up the word of the new field. -/
theorem length_externalWord {k : ℕ} {τ : Fin k → source.Monomial}
    {S : List (intervalBases.gaugeData.variables Unit).Point}
    (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (false, J))
    {Q : HalfEdge source intervalBases.gaugeData τ S →
      Option (HalfEdge source intervalBases.gaugeData τ S)}
    (hQ : IsCollapsedGraph source intervalBases.gaugeData τ S false Q) :
    (externalWord source intervalBases.gaugeData τ S Q).length =
      (insertionList source intervalBases.gaugeData τ S).length := by
  rw [externalWord, List.length_map, externalInsertions, List.filter_eq_self.2 fun h _ => by
    rw [join_eq_none hS hQ]; rfl]

/-- A single vertex collapses only onto the `B`-part, unjoined. -/
theorem isCollapsedGraph_iff (inA : Bool)
    (Q : HalfEdge source intervalBases.gaugeData (fun _ : Fin (0 + 1) => ()) [] →
      Option (HalfEdge source intervalBases.gaugeData (fun _ : Fin (0 + 1) => ()) [])) :
    IsCollapsedGraph source intervalBases.gaugeData (fun _ : Fin (0 + 1) => ()) [] inA Q ↔
      inA = false ∧ Q = fun _ => none := by
  have hS : ∀ x ∈ ([] : List (intervalBases.gaugeData.variables Unit).Point),
      ∃ J, CompositeIndex.block? x.1 = some (false, J) := fun x hx => absurd hx List.not_mem_nil
  have hf := field_eq (fun _ : Fin (0 + 1) => ()) hS
  constructor
  · rintro ⟨hj, he⟩
    have hnone : Q = fun _ => none := funext fun h => by
      cases e : Q h with
      | none => rfl
      | some h' =>
        rcases (hj h h' e).2.1 with ⟨i, -, h2⟩ | ⟨i, h1, -⟩
        · exact absurd ((hf h').symm.trans h2) Sum.inl_ne_inr
        · exact absurd ((hf h).symm.trans h1) Sum.inl_ne_inr
    refine ⟨?_, hnone⟩
    cases inA with
    | false => rfl
    | true =>
      obtain ⟨i, hi⟩ := he (Sum.inl ⟨0, 0⟩) (congrFun hnone _)
      exact absurd ((hf _).symm.trans hi) Sum.inl_ne_inr
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun h h' e => by simp at e, fun h _ => ⟨(), hf h⟩⟩

/-- In dimension one the relative positions of one vertex make up a point. -/
theorem volume_relativeDomain :
    (volume : Measure (ConfigurationVector 0 0 0)).real (relativeDomain 0) = 1 := by
  have hu : relativeDomain (n := 0) (k' := 0) 0 = Set.univ := Set.eq_univ_of_forall fun u =>
    ⟨fun v => v.elim0, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _,
      Function.injective_of_subsingleton _⟩
  rw [hu, Measure.real, Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
  simp [volume_pi]

/-- The form of this collapse is the constant one. -/
theorem boundaryFaceForm_source (y : free.N) (v) :
    boundaryFaceForm source intervalBases.gaugeData [] (fun _ : Fin (0 + 1) => ()) (fun _ => none)
      free.boundaryOrientation false y v = 1 := by
  have hI : ∀ v u t, boundaryFaceIntegrand source intervalBases.gaugeData []
      (fun _ : Fin (0 + 1) => ()) (fun _ => none) y
        (v : Fin 0 → EuclideanSpace ℝ (Fin 0)) t u = 1 := fun v u t =>
    (wedgeValue_constant_cons 1 [] _).trans ((one_mul _).trans (wedgeValue_nil _))
  unfold boundaryFaceForm
  erw [if_pos ⟨Set.notMem_empty y, Nat.zero_le _⟩]
  erw [formOfValues_eq (ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)
    (1 : ℝ)) fun w => ?_]
  · rfl
  · erw [show (∫ u in relativeDomain _, Filter.limUnder _ fun t => boundaryFaceIntegrand
      source intervalBases.gaugeData [] (fun _ : Fin (0 + 1) => ()) (fun _ => none) y
        (w : Fin 0 → EuclideanSpace ℝ (Fin 0)) t u) = 1 from by
      simp only [hI, tendsto_const_nhds.limUnder_eq, setIntegral_const]
      erw [volume_relativeDomain]
      exact one_smul _ _]
    rw [show sortingSign (actionOrder source intervalBases.gaugeData (fun _ : Fin (0 + 1) => ())
      [] (collapsedRank source intervalBases.gaugeData (fun _ : Fin (0 + 1) => ()) []
        (fun _ => none) HalfEdge.position)) = 1 from rfl]
    rw [show internalParity source intervalBases.gaugeData [] (fun _ : Fin (0 + 1) => ())
      (fun _ => none) y = 1 from rfl]
    simp only [relativeSign, mul_one, Units.val_one, Int.cast_one, one_mul]
    exact (pow_zero _).symm

open Classical in
/-- A collapse onto the empty `A`-part has the form zero and gives nothing. -/
theorem collapsedValue_zero (s : ℝ) (J : List Unit) (q : ℕ)
    (rest : List (intervalBases.gaugeData.variables Unit).Point) :
    collapsedValue intervalBases.gaugeData free.boundaryOrientation true J q 0 (sourceFunctional s)
      rest = 0 := by
  rw [collapsedValue]
  split_ifs with h1 h2 h3
  · rcases rest with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;>
      simp [sourceFunctional, endValue, residualValue, constantCoefficient, hbarMonomial]
  · rfl
  · refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    have h0 : Manifold.integral (𝓡 0) free.boundaryOrientation (fun z : free.N => if z = y then
        (0 : (y : free.N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) z else 0) = 0 := by
      rw [show (fun z : free.N => if z = y then
        (0 : (y : free.N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) z else 0) = fun _ => 0 from
          funext fun z => ite_self 0, Manifold.integral]
      split_ifs
      · exact finsum_eq_zero_of_forall_eq_zero fun c =>
          MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => smul_zero _)
      · rfl
    rw [h0]
    simp [constantCoefficient, hbarMonomial]
  · exact absurd rfl h3

/-- A collapse of several vertices, or beside another field, gives nothing. -/
theorem collapsedValue_eq_zero (s : ℝ) {k' : ℕ} {τ : Fin (k' + 1) → source.Monomial}
    {S rest : List (intervalBases.gaugeData.variables Unit).Point}
    (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (false, J))
    {Q : HalfEdge source intervalBases.gaugeData τ S →
      Option (HalfEdge source intervalBases.gaugeData τ S)}
    (hQ : IsCollapsedGraph source intervalBases.gaugeData τ S false Q)
    (h : S ≠ [] ∨ rest ≠ [] ∨ k' ≠ 0) (q : ℕ)
    (σ : (y : free.N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) :
    collapsedValue intervalBases.gaugeData free.boundaryOrientation false
      (externalWord source intervalBases.gaugeData τ S Q) q σ (sourceFunctional s) rest = 0 := by
  have hlen := length_externalWord hS hQ
  have hmem : ∀ g, g ∈ insertionList source intervalBases.gaugeData τ S := fun g =>
    mem_insertionList g
  let g₀ : HalfEdge source intervalBases.gaugeData τ S := Sum.inl ⟨0, (0 : Fin 1)⟩
  generalize externalWord source intervalBases.gaugeData τ S Q = J at hlen ⊢
  have hne : J ≠ [] := fun e => by
    rw [e, List.length_nil] at hlen
    exact List.not_mem_nil (List.length_eq_zero_iff.1 hlen.symm ▸ hmem g₀)
  rw [collapsedValue, dif_pos hne]
  split_ifs with h2
  swap
  · rfl
  rcases rest with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rcases J with _ | ⟨j, _ | ⟨j', J⟩⟩
    · exact absurd rfl hne
    · obtain ⟨g₁, hg₁⟩ := List.length_eq_one_iff.1 hlen.symm
      have hg : ∀ g, g = g₁ := fun g => List.mem_singleton.1 (hg₁ ▸ hmem g)
      rcases h with h | h | h
      · obtain ⟨x, S', rfl⟩ := List.exists_cons_of_ne_nil h
        obtain ⟨J, hJ⟩ := hS x List.mem_cons_self
        have hpos : (⟨0, Nat.succ_pos _⟩ : Fin (x :: S').length) ∈
            boundaryPositions intervalBases.gaugeData (x :: S') :=
          List.mem_filter.2 ⟨List.mem_finRange _, by
            show (CompositeIndex.block? x.1).isSome
            rw [hJ]
            rfl⟩
        obtain ⟨b, hb⟩ := List.mem_iff_get.1 hpos
        have hJ' : J ≠ [] := by
          rcases x with ⟨i | ⟨inA, I, q⟩, α⟩
          · cases hJ
          · cases hJ
            exact I.2
        have hb' : (blockAt intervalBases.gaugeData (x :: S') b).2 = J := by
          unfold blockAt
          rw [hb]
          exact congrArg (fun o => (o.getD (true, [])).2) hJ
        exact absurd ((hg (Sum.inr ⟨b, ⟨0, by
          rw [hb']; exact List.length_pos_of_ne_nil hJ'⟩⟩)).trans (hg g₀).symm) Sum.inr_ne_inl
      · exact absurd rfl h
      · have h3 := (hg (Sum.inl ⟨Fin.last k', (0 : Fin 1)⟩)).trans (hg g₀).symm
        exact absurd (congrArg (fun v : Fin (k' + 1) => v.1)
          (congrArg Sigma.fst (Sum.inl.inj h3))) h
    · simp [sourceFunctional, endValue, constantCoefficient, hbarMonomial]
  · simp [sourceFunctional, residualValue, constantCoefficient, hbarMonomial]
  · rfl

/-- Only the list without fields has a collapse that the functional sees, and this of one vertex. -/
theorem collapseTerm_eq_zero (s : ℝ) {k' : ℕ}
    {l : List (intervalBases.gaugeData.variables Unit).Point} (h : l ≠ [] ∨ k' ≠ 0) :
    collapseTerm source intervalBases.gaugeData free.boundaryOrientation k' (sourceFunctional s) l =
      0 := by
  classical
  refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A hA => Finset.sum_eq_zero
    fun τ _ => Finset.sum_eq_zero fun Q hQ => mul_eq_zero_of_right _ ?_
  have hA := (Finset.mem_filter.1 hA).2
  have hQ := (Finset.mem_filter.1 hQ).2
  cases inA with
  | true =>
    refine Eq.trans (congrArg (collapsedValue _ _ true _ _ · _ _) (funext fun y => ?_))
      (collapsedValue_zero s _ _ _)
    exact if_neg fun hy => hy.1
  | false =>
    refine collapsedValue_eq_zero s (fun x hx => ?_) hQ ?_ _ _
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact hA a (by simpa using (List.mem_filter.1 ha).2)
    · refine h.elim (fun hl => ?_) fun hk => Or.inr (Or.inr hk)
      let a : Fin l.length := ⟨0, List.length_pos_of_ne_nil hl⟩
      by_cases ha : a ∈ A
      · exact Or.inl (List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2
          ⟨List.mem_finRange a, decide_eq_true ha⟩)))
      · exact Or.inr (Or.inl (List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2
          ⟨List.mem_finRange a, decide_eq_true ha⟩))))

/-- On a field `𝔹` with the form one the functional is one. -/
theorem collapsedValue_one (s : ℝ) {J : List Unit} (hJ : J = [()]) {q : ℕ} (hq : q = 0)
    (σ : (y : free.N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) (h1 : ∀ v, σ left v = 1)
    (hσ : σ ∈ sideForms 0 free.N free.aPartᶜ q) :
    collapsedValue intervalBases.gaugeData free.boundaryOrientation false J q σ (sourceFunctional s)
      [] = 1 := by
  subst hJ hq
  rw [collapsedValue, dif_pos (List.cons_ne_nil _ _)]
  erw [dif_pos hσ]
  show constantCoefficient ((σ left ![] : ℝ) : ℂ) 0 = 1
  rw [h1]
  simp [constantCoefficient, hbarMonomial]

set_option maxHeartbeats 1000000 in
-- the sums over the subgraphs are evaluated
/-- The collapse of one vertex gives `-i ħ`. -/
theorem collapseTerm_nil (s : ℝ) :
    collapseTerm source intervalBases.gaugeData free.boundaryOrientation 0 (sourceFunctional s) [] =
      constantCoefficient (-Complex.I) 1 := by
  classical
  have hσ := (boundaryFacesAreSmooth_gaugeData _ source _ intervalBases false 0 (fun _ => ()) []
    (fun _ => none) (by simp) ((isCollapsedGraph_iff false _).2 ⟨rfl, rfl⟩)).2
  rw [collapseTerm, Fintype.sum_bool]
  have hA : ∀ (inA : Bool)
      (g : Finset (Fin ([] : List (intervalBases.gaugeData.variables Unit).Point).length) →
        StateRing), (∑ A ∈ (Finset.univ : Finset (Fin
        ([] : List (intervalBases.gaugeData.variables Unit).Point).length)).powerset.filter
          (fun A => ∀ a ∈ A, ∃ J, CompositeIndex.block?
            (([] : List (intervalBases.gaugeData.variables Unit).Point).get a).1 = some (inA, J)),
          g A) = g ∅ := by
    intro inA g
    refine (Finset.sum_eq_single ∅ (fun A _ hA => absurd
      (Finset.eq_empty_of_forall_notMem fun a _ => a.elim0) hA) fun h => absurd ?_ h)
    simp
  rw [hA true, hA false]
  dsimp only
  refine (congrArg₂ (· + ·)
    (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ => absurd
      (((isCollapsedGraph_iff true Q).1 (Finset.mem_filter.1 hQ).2).1) Bool.noConfusion)
    ((Fintype.sum_unique _).trans (Finset.sum_eq_single_of_mem (fun _ => none) (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (isCollapsedGraph_iff false _).2 ⟨rfl, rfl⟩⟩) fun Q hQ hne => absurd
        ((isCollapsedGraph_iff false Q).1 (Finset.mem_filter.1 hQ).2).2 hne))).trans ?_
  rw [zero_add]
  refine Eq.trans (congrArg₂ (· * ·) (congrArg₂ constantCoefficient ?_ ?_)
    (collapsedValue_one s ?_ ?_ _ (boundaryFaceForm_source left) hσ)) (mul_one _)
  rotate_left 2
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  rotate_left
  · with_unfolding_all rfl
  refine Eq.trans (b := (((0 + 1).factorial : ℂ))⁻¹ * ((-1 : ℤ) : ℂ) * Complex.I *
    Complex.I ^ (0 + 1) * 1 * ((-1) ^ (0 + 1) * Complex.I) ^ (0 : ℕ) *
    (blockConstant 0 false 1)⁻¹) ?_ ?_
  · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (· * _ * _)
      (congrArg (fun z : ℤ => _ * (z : ℂ)) ?_)) ?_) (congrArg (_ ^ ·) ?_)) (congrArg
        (fun m => (blockConstant 0 false m)⁻¹) ?_)
    · with_unfolding_all rfl
    · exact Finset.prod_eq_one fun b _ => Fin.elim0 (show Fin 0 from b)
    · with_unfolding_all rfl
    · with_unfolding_all rfl
  · simp [blockConstant]

/-- The perturbation of the boundary operator takes the functional to `-i ħ λ`. -/
theorem perturbativeBoundaryOperator_sourceFunctional (s : ℝ) :
    perturbativeBoundaryOperator source intervalBases.gaugeData free.boundaryOrientation
      (sourceFunctional s) = vertexConstant (-Complex.I) 1 := by
  funext l
  refine PowerSeries.ext fun K => ?_
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk]
  rcases l with _ | ⟨x, l⟩
  · rcases K with _ | K
    · simp [vertexConstant]
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 K.succ_pos) fun k' _ hk => by
        rw [collapseTerm_eq_zero s (Or.inr hk), map_zero], collapseTerm_nil, vertexConstant,
        PowerSeries.coeff_succ_X_mul]
      rfl
  · exact (Finset.sum_eq_zero fun k' _ => by
      rw [collapseTerm_eq_zero s (Or.inl (List.cons_ne_nil x l)), map_zero]).trans (map_zero _).symm

/-- The de Rham part of the boundary operator takes it to zero. -/
theorem boundaryDeRhamOperator_sourceFunctional (s : ℝ) :
    boundaryDeRhamOperator intervalBases.gaugeData (sourceFunctional s) = 0 := by
  funext l
  refine mul_eq_zero_of_right _ ?_
  generalize ([] : List (intervalBases.gaugeData.variables Unit).Point) = pre
  induction l generalizing pre with
  | nil => rfl
  | cons x l ih =>
    rw [boundaryDeRhamAux, ih, add_zero]
    refine mul_eq_zero_of_right _ (List.sum_eq_zero fun t ht => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
    have hy1 : endValue y = 0 ∧ ∀ b, residualValue b y = 0 := by
      rcases x with ⟨i | ⟨inA, I, q⟩, α⟩
      · exact absurd hy List.not_mem_nil
      · obtain rfl := List.mem_singleton.1 hy
        exact ⟨by simp [endValue], fun _ => rfl⟩
    rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases l with _ | ⟨a', _ | ⟨b', l⟩⟩ <;>
      simp [sourceFunctional, hy1, constantCoefficient, hbarMonomial]

/-- The Laplacian takes it to `i s λ ħ⁻¹`. -/
theorem residualLaplacian_sourceFunctional (s : ℝ) :
    residualLaplacian intervalBases.gaugeData (sourceFunctional s) =
      vertexConstant (Complex.I * s) (-1) := by
  funext l
  have : Subsingleton intervalBases.gaugeData.Res :=
    Fintype.card_le_one_iff_subsingleton.1 (Fintype.card_sigma.trans (by
      simp only [Fintype.card_fin]
      rfl)).le
  let r : intervalBases.gaugeData.Res := ⟨(0 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩
  rw [residualLaplacian, Fintype.sum_unique]
  refine (Finset.sum_eq_single r (fun r _ hr => absurd (Subsingleton.elim _ _) hr)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  have h1 : koszulSign StateRing 1 (1 + ((0 : ℕ) : ℤ) * (1 -
      (intervalBases.gaugeData.deg r : ℤ))) = -1 := by
    simp [koszulSign]
  rw [h1]
  rcases l with _ | ⟨x, l⟩
  · simp [sourceFunctional, vertexConstant, residualValue, residualPoint, constantCoefficient,
      hbarMonomial]
  · exact mul_zero _

end BVBFV.SourceFunctional
