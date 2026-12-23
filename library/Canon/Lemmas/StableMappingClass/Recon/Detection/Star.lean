/-
Multiplication by the Euler classes of the star strata.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Independence
import Canon.Lemmas.StableMappingClass.Recon.Detection.Multiply
import Canon.Lemmas.StableMappingClass.Recon.Detection.MultiplyCochain
import Canon.Lemmas.StableMappingClass.Recon.Detection.Strata
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Smooth
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The Euler classes of the star strata are no zero divisors

The domain of a star stratum is the product of the smooth curves at the centre and of the spaces
at the other vertices.  An Euler class of the stratum has as top part the product over the edges of
the linear forms `-∑ ψ` in the marks at the centre which are ends of the edge.  Every edge has such
a mark, so the product is non-zero.  Where the classes `κ` and `ψ` generate the cohomology of the
smooth curves freely, multiplication by the Euler class is then injective, and no class of another
vertex is a multiple of it.

## Main definitions

* `StableMappingClass.Recon.starHomeomorph`: the splitting of the domain.
* `StableMappingClass.Recon.HasStarTopPart M Γ q E`: the top part of an Euler class.

## Main results

* `StableMappingClass.Recon.HasStarTopPart.isInjectiveMulAt`.
* `StableMappingClass.Recon.HasStarTopPart.eq_zero_of_pullback_eq_mul`.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli MvPolynomial Set

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1}) {g n : ℕ} (Γ : StableGraph g n) (q : Fin n)

/-- The smooth curves at the centre. -/
abbrev starCentre : Set (M.space (Γ.genus (Γ.legVertex q)) (Γ.valence (Γ.legVertex q))) :=
  (M.toModularGluingData.boundary _ _)ᶜ

/-- The curves at the other vertices. -/
abbrev StarRest : Type 1 :=
  ∀ v : {v // v ≠ Γ.legVertex q}, M.space (Γ.genus v.1) (Γ.valence v.1)

/-- **The domain splits** into the centre and the other vertices. -/
def starHomeomorph : starDomain M Γ q ≃ₜ starCentre M Γ q × StarRest M Γ q where
  toFun x := (⟨x.1 (Γ.legVertex q), x.2⟩, fun v => x.1 v.1)
  invFun p := ⟨(Homeomorph.piSplitAt (Γ.legVertex q)
      fun v => M.space (Γ.genus v) (Γ.valence v)).symm
    (p.1.1, p.2), (congrArg (fun a => a ∈ starCentre M Γ q) (congrArg Prod.fst
      ((Homeomorph.piSplitAt (Γ.legVertex q) fun v => M.space (Γ.genus v) (Γ.valence v))
        |>.apply_symm_apply (p.1.1, p.2)))).mpr p.1.2⟩
  left_inv x := Subtype.ext ((Homeomorph.piSplitAt (Γ.legVertex q)
    fun v => M.space (Γ.genus v) (Γ.valence v)).symm_apply_apply x.1)
  right_inv p := by
    have h := (Homeomorph.piSplitAt (Γ.legVertex q)
      fun v => M.space (Γ.genus v) (Γ.valence v)).apply_symm_apply (p.1.1, p.2)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun r => r.2) h)
  continuous_toFun := (((continuous_apply _).comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_pi fun v => (continuous_apply v.1).comp continuous_subtype_val)
  continuous_invFun := ((Homeomorph.piSplitAt (Γ.legVertex q)
    fun v => M.space (Γ.genus v) (Γ.valence v)).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

/-- The marks at a vertex which are ends of an edge. -/
def edgeMarks (k : Fin Γ.numEdges) (v : Fin Γ.numVertices) : Finset (Fin (Γ.valence v)) :=
  Finset.univ.filter fun i => Γ.slot v i = Sum.inr (k, false) ∨ Γ.slot v i = Sum.inr (k, true)

/-- The linear form of an edge in the classes of the centre. -/
def centreForm (k : Fin Γ.numEdges) : MvPolynomial (ℕ ⊕ Fin (Γ.valence (Γ.legVertex q))) ℂ :=
  -∑ i ∈ edgeMarks Γ k (Γ.legVertex q), X (Sum.inr i)

/-- The product of the classes of the edges on the centre. -/
def centreEuler : ComplexCohomology (starCentre M Γ q) :=
  evenEval ℂ (sumWeight (Fin (Γ.valence (Γ.legVertex q))) kappaWeight)
    (even_sumWeight (hwt := even_kappaWeight) _)
    (sumClasses (smoothKappa M (Γ.genus (Γ.legVertex q)) (Γ.valence (Γ.legVertex q)))
      (smoothPsi M (Γ.genus (Γ.legVertex q)) (Γ.valence (Γ.legVertex q))))
    (∏ k, centreForm Γ q k)

/-- The splitting of the domain, backwards. -/
def starSplit : C(starCentre M Γ q × StarRest M Γ q, starDomain M Γ q) :=
  ((starHomeomorph M Γ q).symm : C(starCentre M Γ q × StarRest M Γ q, starDomain M Γ q))

/-- **The top part of an Euler class** is the product over the edges of their classes on the
centre. -/
def HasStarTopPart (E : ComplexCohomology (starDomain M Γ q)) : Prop :=
  IsPureDegree (2 * Γ.numEdges) E ∧
    HasTopPart (ComplexCohomology.pullback (starSplit M Γ q) E) (centreEuler M Γ q)
      (2 * Γ.numEdges)

variable {Γ q}

/-- Every edge has a mark at the centre. -/
theorem edgeMarks_nonempty {G : ℕ} (hs : IsStarGraph Γ G q) (k : Fin Γ.numEdges) :
    (edgeMarks Γ k (Γ.legVertex q)).Nonempty := by
  have key : ∀ s : Bool, Γ.endVertex k s = Γ.legVertex q →
      (edgeMarks Γ k (Γ.legVertex q)).Nonempty := fun s hs => by
    have hmem : (Sum.inr (k, s) : Γ.Slot) ∈ Γ.slots (Γ.legVertex q) := by
      simp only [StableGraph.slots, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inr ⟨(k, s), ⟨⟨k, by cases s <;> simp⟩, by simpa using hs⟩, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩⟩
    cases s
    exacts [Or.inl hi, Or.inr hi]
  exact (hs.endVertex_eq k).elim (key false) (key true)

/-- The centre has a marked point. -/
theorem one_le_valence_centre : 1 ≤ Γ.valence (Γ.legVertex q) :=
  List.length_pos_of_mem (a := (Sum.inl q : Γ.Slot)) (by simp [StableGraph.slots])

/-- The linear forms are non-zero and of weight two. -/
theorem centreForm_ne_zero {G : ℕ} (hs : IsStarGraph Γ G q) (k : Fin Γ.numEdges) :
    IsWeightedHomogeneous (sumWeight (Fin (Γ.valence (Γ.legVertex q))) kappaWeight)
        (centreForm Γ q k) 2 ∧ centreForm Γ q k ≠ 0 := by
  classical
  refine ⟨IsWeightedHomogeneous.neg (IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    isWeightedHomogeneous_X ℂ _ _), fun h => ?_⟩
  obtain ⟨i, hi⟩ := edgeMarks_nonempty hs k
  have h1 := congrArg (coeff (Finsupp.single (Sum.inr i) 1)) h
  rw [centreForm, coeff_neg, coeff_sum, coeff_zero, Finset.sum_eq_single i
    (fun j _ hj => by rw [coeff_X, if_neg fun e =>
      hj (Sum.inr_injective ((Finsupp.single_eq_single_iff _ _ _ _).1 e |>.elim And.left
        fun h => absurd h.1 one_ne_zero))])
    (fun h => absurd hi h), coeff_X, if_pos rfl] at h1
  exact one_ne_zero (neg_eq_zero.1 h1)

/-- The product of the linear forms is non-zero of weight twice the number of edges. -/
theorem prod_centreForm_ne_zero {G : ℕ} (hs : IsStarGraph Γ G q) :
    IsWeightedHomogeneous (sumWeight (Fin (Γ.valence (Γ.legVertex q))) kappaWeight)
        (∏ k, centreForm Γ q k) (2 * Γ.numEdges) ∧ ∏ k, centreForm Γ q k ≠ 0 := by
  refine ⟨?_, Finset.prod_ne_zero_iff.2 fun k _ => (centreForm_ne_zero hs k).2⟩
  have h := IsWeightedHomogeneous.prod Finset.univ (centreForm Γ q) (fun _ => 2)
    fun k _ => (centreForm_ne_zero hs k).1
  simpa [mul_comm] using h

variable (Γ q) {q₀ G₁ : ℕ}

/-- No variable has weight zero, and finitely many have each weight. -/
theorem sumWeight_kappaWeight_finite (m : ℕ) :
    (∀ i, sumWeight (Fin m) kappaWeight i ≠ 0) ∧
      ∀ p, {i | sumWeight (Fin m) kappaWeight i ≤ p}.Finite := by
  refine ⟨fun i => by rcases i with i | i <;> simp [kappaWeight], fun p => ?_⟩
  refine ((Set.finite_le_nat p).image Sum.inl |>.union (Set.finite_range Sum.inr)).subset ?_
  rintro (i | i) h
  · simp only [Set.mem_ofPred_eq, Sum.elim_inl, kappaWeight] at h
    exact Or.inl ⟨i, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

variable {M Γ q} (hfree : ∀ G, G₁ ≤ G → ∀ m, 1 ≤ m → ∀ n ≤ q₀,
  IsFreelyGeneratedAt ℂ (sumWeight (Fin m) kappaWeight)
    (even_sumWeight (hwt := even_kappaWeight) (Fin m))
    (sumClasses (smoothKappa M G m) (smoothPsi M G m)) n) {G : ℕ} (hG : G₁ ≤ G)
  (hs : IsStarGraph Γ G q) {E : ComplexCohomology (starDomain M Γ q)}
  (hE : HasStarTopPart M Γ q E)
include hfree hG hs hE

/-- **The Euler class is no zero divisor** in the degrees `j` with `j + 2e ≤ q₀`. -/
theorem HasStarTopPart.isInjectiveMulAt {j : ℕ} (hj : j + 2 * Γ.numEdges ≤ q₀) :
    IsInjectiveMulAt E j := by
  rintro z ⟨x, rfl⟩ hz
  have hEe : ComplexCohomology.pullback
      ((starHomeomorph M Γ q) : C(starDomain M Γ q, starCentre M Γ q × StarRest M Γ q))
        (ComplexCohomology.pullback (starSplit M Γ q) E) = E := by
    rw [singularCohomologyRingMap_map, starSplit,
      show ((starHomeomorph M Γ q).symm :
          C(starCentre M Γ q × StarRest M Γ q, starDomain M Γ q)).comp
        ((starHomeomorph M Γ q) : C(starDomain M Γ q, starCentre M Γ q × StarRest M Γ q)) =
        ContinuousMap.id _ from ContinuousMap.ext (starHomeomorph M Γ q).symm_apply_apply,
      singularCohomologyRingMap_id, AlgHom.id_apply]
  rw [← hEe] at hz
  rw [mul_injective_of_homeomorph (starHomeomorph M Γ q) (fun y hy =>
    eq_zero_of_hasTopPart_of_isFreelyGeneratedAt (sumWeight_kappaWeight_finite _).1
      (sumWeight_kappaWeight_finite _).2 (prod_centreForm_ne_zero hs).1
      (prod_centreForm_ne_zero hs).2 hE.2
      (fun i hi => hfree _ (hG.trans hs.genus_le) _ one_le_valence_centre i (hi.trans hj))
      fun _ _ _ => by rw [hy, map_zero]) x hz, map_zero]

/-- **One other vertex**: a class of it is no multiple of the Euler class. -/
theorem HasStarTopPart.eq_zero_of_pullback_eq_mul (hV : Γ.numVertices = 2) (he : Γ.numEdges = 1)
    {v : Fin Γ.numVertices} (hv : v ≠ Γ.legVertex q)
    {x : ComplexCohomology (M.space (Γ.genus v) (Γ.valence v))} (hx : IsPureDegree q₀ x)
    {z : ComplexCohomology (starDomain M Γ q)} {j : ℕ} (hzj : IsPureDegree j z)
    (h : ComplexCohomology.pullback (starProjection M Γ q v) x = E * z) :
    x = 0 := by
  classical
  obtain ⟨i₀⟩ : Nonempty (starCentre M Γ q) := by
    by_contra hne
    have := not_nonempty_iff.1 hne
    have h0 : (1 : MvPolynomial (ℕ ⊕ Fin (Γ.valence (Γ.legVertex q))) ℂ) = 0 := by
      refine (Eq.trans ?_ ((hfree _ (hG.trans hs.genus_le) _ one_le_valence_centre 0
        (Nat.zero_le _)).component_eq_zero (P := 1) ?_))
      · rw [weightedHomogeneousComponent_of_mem (n := 0) (isWeightedHomogeneous_one ℂ _),
          if_pos rfl]
      · obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq (evenEval ℂ _
          (even_sumWeight (hwt := even_kappaWeight) _)
          (sumClasses (smoothKappa M (Γ.genus (Γ.legVertex q)) (Γ.valence (Γ.legVertex q)))
            (smoothPsi M (Γ.genus (Γ.legVertex q)) (Γ.valence (Γ.legVertex q))))
          (1 : MvPolynomial (ℕ ⊕ Fin (Γ.valence (Γ.legVertex q))) ℂ) 0)
        rw [← hφ]
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        have e : φ.1 = 0 :=
          funext fun σ => this.elim (SingularSimplex.toMap σ (Classical.arbitrary _))
        change φ.1 ∈ singularCoboundariesB ℂ (starCentre M Γ q) ℂ 0
        rw [e]
        exact Submodule.zero_mem _
    exact one_ne_zero h0
  -- the other vertices are the one vertex
  let v' : {u // u ≠ Γ.legVertex q} := ⟨v, hv⟩
  have huniq : ∀ u : {u // u ≠ Γ.legVertex q}, u = v' := fun u => by
    refine Subtype.ext (Fin.ext ?_)
    have h1 := u.2
    have h2 := hv
    simp only [ne_eq, Fin.ext_iff] at h1 h2
    have := u.1.isLt; have := v.isLt; have := (Γ.legVertex q).isLt
    change (u.1 : ℕ) = (v : ℕ)
    omega
  let ev : C(StarRest M Γ q, M.space (Γ.genus v) (Γ.valence v)) :=
    ⟨fun y => y v', continuous_apply v'⟩
  let sec : C(M.space (Γ.genus v) (Γ.valence v), starCentre M Γ q × StarRest M Γ q) :=
    ⟨fun a => (i₀, fun u => (huniq u).symm ▸ a), by
      refine continuous_const.prodMk (continuous_pi fun u => ?_)
      obtain rfl := huniq u
      exact continuous_id⟩
  set e' := starSplit M Γ q
  set P := ComplexCohomology.pullback e' E
  have hproj : (starProjection M Γ q v).comp e' =
      ev.comp (ContinuousMap.snd : C(starCentre M Γ q × StarRest M Γ q, StarRest M Γ q)) :=
    ContinuousMap.ext fun p => congrFun
      (congrArg Prod.snd ((starHomeomorph M Γ q).apply_symm_apply p)) v'
  have heq : pullSnd (X := starCentre M Γ q) (ComplexCohomology.pullback ev x) =
      P * ComplexCohomology.pullback e' z := by
    have h' := congrArg (ComplexCohomology.pullback e') h
    rw [map_mul, singularCohomologyRingMap_map, hproj, ← singularCohomologyRingMap_map] at h'
    exact h'
  -- it vanishes on cross products of cycles of positive degree in the centre
  obtain ⟨w, hw⟩ := hzj.pullback e'
  have hzero : pullSnd (X := starCentre M Γ q) (ComplexCohomology.pullback ev x) = 0 := by
    obtain ⟨y, hy⟩ := (hx.pullback ev).pullback
      (ContinuousMap.snd : C(starCentre M Γ q × StarRest M Γ q, StarRest M Γ q))
    obtain ⟨c, hc⟩ : IsPureDegree (2 * Γ.numEdges + j) (P * ComplexCohomology.pullback e' z) :=
      IsPureDegree.mul (hE.1.pullback e') ⟨w, hw⟩
    rw [hc] at heq
    by_cases hd : 2 * Γ.numEdges + j = q₀
    · have hw0 : w = 0 := eq_zero_of_hasTopPart_of_isFreelyGeneratedAt
        (sumWeight_kappaWeight_finite _).1 (sumWeight_kappaWeight_finite _).2
        (prod_centreForm_ne_zero hs).1 (prod_centreForm_ne_zero hs).2 hE.2
        (fun i hi => hfree _ (hG.trans hs.genus_le) _ one_le_valence_centre i (by omega))
        fun {m l z w'} hz' hw' hm => by
          rw [← hw, hc, ← heq, ← one_mul (pullSnd (ComplexCohomology.pullback ev x)),
            ← map_one (pullFst (X := starCentre M Γ q) (Y := StarRest M Γ q)),
            evalCycle_crossChain rfl hz' hw']
          obtain ⟨o, ho⟩ := isPureDegree_one (X := starCentre M Γ q)
          rw [ho, evalCycle_of_ne z hz' (by omega), zero_mul]
      rw [heq, ← hc, hw, hw0, map_zero, mul_zero]
    · have h1 : degreePart _ q₀ (pullSnd (X := starCentre M Γ q)
          (ComplexCohomology.pullback ev x)) = pullSnd (X := starCentre M Γ q)
          (ComplexCohomology.pullback ev x) :=
        (IsPureDegree.degreePart_eq ⟨y, hy⟩ q₀).trans (if_pos rfl)
      rw [← h1, heq, IsPureDegree.degreePart_eq ⟨c, rfl⟩ q₀, if_neg (Ne.symm hd)]
  have hsec : (ev.comp (ContinuousMap.snd :
      C(starCentre M Γ q × StarRest M Γ q, StarRest M Γ q))).comp sec = ContinuousMap.id _ :=
    ContinuousMap.ext fun _ => rfl
  have hfin := congrArg (ComplexCohomology.pullback sec) hzero
  rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map, ← ContinuousMap.comp_assoc,
    map_zero] at hfin
  rw [← AlgHom.id_apply (R := ℂ) x, ← singularCohomologyRingMap_id, ← hsec]
  exact hfin

end StableMappingClass.Recon
