/-
The boundary faces with a mark are a collapse of degree zero of the state.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.BoundaryFaceSum
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundaryKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundarySplit

/-!
# The boundary faces with a mark on the state

Summed over the clusters of boundary type the faces with `λ` on an edge inside are the coefficients
of a collapsing field of degree zero applied to the state.

## Main definitions

* `QuantisationTheory.BVBFV.markedBoundarySum`: the faces at the boundary with the mark.
* `QuantisationTheory.BVBFV.markedCollapseSum`: the constants of the subgraphs with a mark times
  their outer graphs.

## Main results

* `QuantisationTheory.BVBFV.markedBoundarySum_eq`: **the faces with a mark are the collapse.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {lam : P.PairForm q}

/-- The integral of a cluster with the boundary vertices of a part of a split list is that of that
part. -/
theorem configurationIntegral_clusterFace_side {K : ℕ} {S R l : List (G.variables ι).Point}
    (L : ListSplit S R l) {B : Finset (Fin (boundaryCount G l))}
    (hin : ∀ b, L.inner.vertex b ∈ B) (hout : ∀ c, L.outer.vertex c ∉ B) {k' o : ℕ}
    (σ : Fin (k' + 1) ⊕ Fin o ≃ Fin K)
    (Lf : (Fin K → P.M) → (Fin (boundaryCount G l) → P.N) →
      List (HomForm (ConfigurationVector n K (boundaryCount G l)))) :
    configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        (boundaryClusterFace G σ (finSumEquivOfFinset (s := B) rfl rfl) P.boundaryOrientation Lf
          x y w : ℂ)) =
      configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        (boundaryClusterFace G σ L.vertexEquiv P.boundaryOrientation Lf x y w : ℂ)) := by
  classical
  have key : ∀ {a b a' b' : ℕ} (π : Fin a ⊕ Fin b ≃ Fin (boundaryCount G l))
      (π' : Fin a' ⊕ Fin b' ≃ Fin (boundaryCount G l)) (ha : a = a') (hb : b = b'),
      (∀ z, π z = π' (z.map (Fin.cast ha) (Fin.cast hb))) →
      configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
          (boundaryClusterFace G σ π P.boundaryOrientation Lf x y w : ℂ)) =
        configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
          (boundaryClusterFace G σ π' P.boundaryOrientation Lf x y w : ℂ)) := by
    intro a b a' b' π π' ha hb h
    subst ha hb
    obtain rfl : π = π' := Equiv.ext fun z => (h z).trans (by simp)
    rfl
  have hcard : ∀ {m : ℕ} (f : Fin m → Fin (boundaryCount G l)) (s : Finset _), Injective f →
      (∀ i, f i ∈ s) → (∀ z ∈ s, ∃ i, f i = z) → s.card = m := by
    intro m f s hf hmem hsurj
    rw [← Finset.card_fin m]
    exact (Finset.card_bij (fun i _ => f i) (fun i _ => hmem i) (fun i _ j _ h => hf h)
      fun z hz => (hsurj z hz).imp fun i hi => ⟨Finset.mem_univ i, hi⟩).symm
  have hout' : ∀ c, L.outer.vertex c ∈ Bᶜ := fun c => Finset.mem_compl.2 (hout c)
  have h1 := hcard _ B L.inner.strictMono_vertex.injective hin fun z hz => by
    obtain ⟨i | i, rfl⟩ := L.bijective_vertex.2 z
    · exact ⟨i, rfl⟩
    · exact absurd hz (hout i)
  have h2 := hcard _ Bᶜ L.outer.strictMono_vertex.injective hout' fun z hz => by
    obtain ⟨i | i, rfl⟩ := L.bijective_vertex.2 z
    · exact absurd (hin i) (Finset.mem_compl.1 hz)
    · exact ⟨i, rfl⟩
  refine key _ _ h1 h2 ?_
  rintro (i | i)
  · rw [finSumEquivOfFinset_inl]
    exact (congrFun (Finset.orderEmbOfFin_unique (f := L.inner.vertex ∘ Fin.cast h1) rfl
      (fun _ => hin _) fun a b h => L.inner.strictMono_vertex h) i).symm
  · rw [finSumEquivOfFinset_inr]
    exact (congrFun (Finset.orderEmbOfFin_unique (f := L.outer.vertex ∘ Fin.cast h2) rfl
      (fun _ => hout' _) fun a b h => L.outer.strictMono_vertex h) i).symm

open Classical in
/-- The faces at the boundary with the mark, with the constants of the graphs. -/
def markedBoundarySum (V : Interaction n P.M ι) (G : GaugeData n P.M P.N) (lam : P.PairForm q)
    (K : ℕ) (l : List (G.variables ι).Point) : LaurentPolynomial ℂ :=
  (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial (graphConstant Γ * ∑ i ∈ edgeSlotSet Γ,
        ∑ T ∈ (Finset.univ : Finset (BoundaryStratum K (boundaryCount G l))).filter
          (fun T => (Sum.inl T : Stratum K (boundaryCount G l)) ∈ markStrata Γ i),
          markedFaceValue lam Γ i (Sum.inl T)) (graphExponent Γ)

variable (V lam) in
open Classical in
/-- The constants of the subgraphs with a mark that may collapse on the part `inA`, with `k' + 1`
bulk vertices and the composite variables at `A`, times their outer graphs with `o` bulk
vertices. -/
def markedCollapseSum (k' o : ℕ) (inA : Bool) (l : List (G.variables ι).Point)
    (A : Finset (Fin l.length)) : LaurentPolynomial ℂ :=
  ∑ τi : Fin (k' + 1) → V.Monomial, ∑ τo : Fin o → V.Monomial,
    ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G τi (insideList G A) inA),
      ∑ h ∈ Finset.univ.filter (fun h => isInternalHead Q h = true),
        markedCollapseFactor (ListSplit.ofFinset l A) Q inA *
          outerGraphSum P.orientation P.boundaryOrientation τo (externalFields Q) inA
            (markedFaceForm lam Q h P.boundaryOrientation inA) (outsideList G A)

open Classical in
/-- **A term of the collapse with a mark on the state.** -/
theorem coeff_markedCollapse_feynmanState (hlam : IsSmoothOnTwoPoints P lam)
    (hG : IsStokesGaugeData P G) (k' o : ℕ) (l : List (G.variables ι).Point) :
    PowerSeries.coeff o
        (∑ inA : Bool, ∑ A ∈ (Finset.univ : Finset (Fin l.length)).powerset.filter (fun A =>
            ∀ a ∈ A, ∃ J, CompositeIndex.block? (l.get a).1 = some (inA, J)),
          (((sortingSign ((((List.finRange l.length).filter fun a => a ∈ A) ++
              (List.finRange l.length).filter fun a => a ∉ A).map (positionItem l)) : ℤˣ) : ℤ) :
                StateRing) *
            ∑ τ : Fin (k' + 1) → V.Monomial, ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G τ
                (((List.finRange l.length).filter fun a => a ∈ A).map l.get) inA),
              ∑ h ∈ Finset.univ.filter (fun h => isInternalHead Q h = true),
                markedScalar V G inA τ _ Q *
                  collapsedValue G P.boundaryOrientation inA (externalWord V G τ _ Q) _
                    (markedFaceForm lam Q h P.boundaryOrientation inA)
                    (feynmanState V G P.orientation P.boundaryOrientation)
                    (((List.finRange l.length).filter fun a => a ∉ A).map l.get)) =
      (((k' + 1).factorial : ℂ)⁻¹ * (o.factorial : ℂ)⁻¹) •
        ∑ inA : Bool,
          ∑ A ∈ (Finset.univ : Finset (Fin l.length)).powerset.filter (fun A =>
              ∀ a ∈ A, ∃ J, CompositeIndex.block? (l.get a).1 = some (inA, J)),
            markedCollapseSum V lam k' o inA l A := by
  simp only [markedCollapseSum, map_sum, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun A hA => ?_
  refine Finset.sum_congr rfl fun τi _ => ?_
  rw [Finset.sum_comm (γ := Fin o → V.Monomial)]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [Finset.sum_comm (γ := Fin o → V.Monomial)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hA' := (Finset.mem_filter.1 hA).2
  have hQ' := (Finset.mem_filter.1 hQ).2
  have hS : ∀ x ∈ insideList G A, ∃ J, CompositeIndex.block? x.1 = some (inA, J) := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact hA' a (by simpa using (List.mem_filter.1 ha).2)
  have hw : List.ofFn (externalFields Q) = (externalWord V G τi (insideList G A) Q).map
      fun i => if inA then Sum.inr i else Sum.inl i := by
    rw [externalWord, List.map_map]
    refine Eq.trans (List.ofFn_getElem_eq_map _ HalfEdge.field) (List.map_congr_left fun g hg => ?_)
    obtain ⟨i, hi⟩ := hQ'.2 g ((mem_externalInsertions g).1 hg)
    cases inA <;> simp [hi]
  have hlen : (externalWord V G τi (insideList G A) Q).length = externalCount Q := by
    simp [externalWord, externalCount]
  have hσ := markedFaceForm_mem_sideForms hG.incl_eq hG.smooth_eta hG.isClopen_aPart hlam hS hQ'.1
    h P.boundaryOrientation
  rw [← mul_assoc, markedScalar, unit_mul_constantCoefficient, coeff_constantCoefficient_mul,
    coeff_collapsedValue_of_isStokesGaugeData hG hσ hw o, mul_smul_comm, Finset.mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun τo _ => ?_
  rw [← smul_mul_assoc, ← smul_mul_assoc]
  refine congrArg (· * _) ?_
  rw [smul_hbarMonomial, markedCollapseFactor, smul_hbarMonomial, hlen]
  congr 1
  have hord : ListSplit.orderSign (ListSplit.ofFinset l A) = sortingSign
      (((List.finRange l.length).filter (fun a => a ∈ A) ++
        (List.finRange l.length).filter fun a => a ∉ A).map (positionItem l)) := by
    have hmap : ∀ (Ps : List (Fin l.length)) (hP : Ps.Pairwise (· < ·)),
        (List.finRange (Ps.map l.get).length).map (fun c => variableItem l
          ((VariableEmbedding.ofPositions l Ps hP).position c)) = Ps.map (positionItem l) :=
      fun Ps hP => by
      refine List.ext_getElem (by simp) fun i _ _ => ?_
      simp [VariableEmbedding.ofPositions, variableItem, parameterDegree]
    rw [ListSplit.orderSign, List.map_append]
    exact congrArg sortingSign (congrArg₂ (· ++ ·) (hmap _ ((List.pairwise_lt_finRange _).filter _))
      (hmap _ ((List.pairwise_lt_finRange _).filter _)))
  rw [hord]
  push_cast
  ring

open Classical in
/-- **The boundary faces with a mark are a collapse of degree zero of the state.** -/
theorem markedBoundarySum_eq (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    (hG : IsStokesGaugeData P G) (hB : IsBoundaryAdapted P G) {K N : ℕ} (hKN : K ≤ N)
    (l : List (G.variables ι).Point) :
    markedBoundarySum V G lam K l = PowerSeries.coeff K
      (collapseField (markedKernel V G lam P.boundaryOrientation N)
        (feynmanState V G P.orientation P.boundaryOrientation) l) := by
  have hget : Injective (boundaryPositions G l).get :=
    List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
  have hsplit : ∀ (Sv : Finset (Fin K)) (hSv : Sv.Nonempty) (Sy : Finset (Fin (boundaryCount G l))),
      ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
        hbarMonomial (graphConstant Γ * ∑ i ∈ (edgeSlotSet Γ).filter
          (fun i => (Sum.inl ⟨(Sv, Sy), hSv⟩ : Stratum K (boundaryCount G l)) ∈ markStrata Γ i),
          markedFaceValue lam Γ i (Sum.inl ⟨(Sv, Sy), hSv⟩)) (graphExponent Γ) =
      ∑ inA : Bool,
        if (∀ a ∈ Sy.image (boundaryPositions G l).get, ∃ J,
            CompositeIndex.block? (l.get a).1 = some (inA, J)) then
          markedCollapseSum V lam (Sv.card - 1) (Svᶜ).card inA l
            (Sy.image (boundaryPositions G l).get)
        else 0 := by
    intro Sv hSv Sy
    set T : BoundaryStratum K (boundaryCount G l) := ⟨(Sv, Sy), hSv⟩
    set A := Sy.image (boundaryPositions G l).get
    set L := ListSplit.ofFinset l A
    have hmem : ∀ b, b ∈ Sy ↔ (boundaryPositions G l).get b ∈ A := fun b =>
      ⟨fun h => Finset.mem_image.2 ⟨b, h, rfl⟩, fun h => by
        obtain ⟨c, hc, e⟩ := Finset.mem_image.1 h
        exact hget e ▸ hc⟩
    have hin : ∀ b, L.inner.vertex b ∈ Sy := fun b => by
      rw [hmem, L.inner.get_vertex]
      exact of_decide_eq_true (List.mem_filter.1 (List.get_mem
        ((List.finRange l.length).filter fun a => a ∈ A) (Fin.cast (List.length_map _)
          ((boundaryPositions G (insideList G A)).get b)))).2
    have hout : ∀ c, L.outer.vertex c ∉ Sy := fun c => by
      rw [hmem, L.outer.get_vertex]
      exact of_decide_eq_true (List.mem_filter.1 (List.get_mem
        ((List.finRange l.length).filter fun a => a ∉ A) (Fin.cast (List.length_map _)
          ((boundaryPositions G (outsideList G A)).get c)))).2
    have hall : ∀ inA : Bool,
        (∀ a ∈ A, ∃ J, CompositeIndex.block? (l.get a).1 = some (inA, J)) ↔
          ∀ x ∈ insideList G A, ∃ J, CompositeIndex.block? x.1 = some (inA, J) := fun inA => by
      simp [insideList]
    have hS : ∀ c, (CompositeIndex.block? ((insideList G A).get c).1).isSome := fun c => by
      obtain ⟨a, ha, he⟩ := List.mem_map.1 (List.get_mem (insideList G A) c)
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (show a ∈ A by simpa using (List.mem_filter.1 ha).2)
      rw [← he]
      exact isSome_block_boundaryPositions b
    have hTv : ∀ v, v ∈ T.1.1 ↔ ∃ j, T.bulk (Sum.inl j) = v := fun v =>
      ⟨fun hv => by
        obtain ⟨j | j, rfl⟩ := T.bulk.surjective v
        · exact ⟨j, rfl⟩
        · exact absurd hv (T.bulk_inr_notMem j), fun ⟨j, hj⟩ => hj ▸ T.bulk_inl_mem j⟩
    have hTb : ∀ b, b ∈ T.1.2 ↔ ∃ j, L.inner.vertex j = b := fun b =>
      ⟨fun hb => by
        obtain ⟨j | j, rfl⟩ := L.bijective_vertex.2 b
        · exact ⟨j, rfl⟩
        · exact absurd hb (hout j), fun ⟨j, hj⟩ => hj ▸ hin j⟩
    have e : ∀ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
        hbarMonomial (graphConstant Γ * ∑ i ∈ (edgeSlotSet Γ).filter
          (fun i => (Sum.inl T : Stratum K (boundaryCount G l)) ∈ markStrata Γ i),
          markedFaceValue lam Γ i (Sum.inl T)) (graphExponent Γ) = _ := fun τ =>
      (Finset.sum_congr rfl fun Γ _ => by
        refine congrArg (fun z => hbarMonomial (graphConstant Γ * z) _)
          (Finset.sum_congr rfl fun i _ => ?_)
        simp only [markedFaceValue, stratumFace, Complex.ofReal_one, one_mul]
        exact congrArg _ (configurationIntegral_clusterFace_side L hin hout T.bulk _)).trans
        (sum_markedFace_split L T.bulk (τ := τ) hlam hq hG hB hS hTv hTb)
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun inA _ => ?_
    simp only [← hall]
    split_ifs with h
    swap
    · exact Finset.sum_const_zero
    simp only [markedCollapseSum]
    rw [← Fintype.sum_prod_type (f := fun z : (Fin (Sv.card - 1 + 1) → V.Monomial) ×
      (Fin (Svᶜ).card → V.Monomial) => ∑ Q ∈ Finset.univ.filter
        (IsCollapsedGraph V G z.1 (insideList G A) inA),
        ∑ h ∈ Finset.univ.filter (fun h => isInternalHead Q h = true),
          markedCollapseFactor L Q inA * outerGraphSum P.orientation P.boundaryOrientation z.2
            (externalFields Q) inA
            (markedFaceForm lam Q h P.boundaryOrientation inA) (outsideList G A))]
    exact Fintype.sum_equiv ((Equiv.arrowCongr T.bulk.symm (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun τ => rfl
  set Ψ : ℕ → LaurentPolynomial ℂ := fun c => ∑ inA : Bool,
    ∑ A ∈ (Finset.univ : Finset (Fin l.length)).powerset.filter (fun A =>
        ∀ a ∈ A, ∃ J, CompositeIndex.block? (l.get a).1 = some (inA, J)),
      markedCollapseSum V lam (c - 1) (K - c) inA l A
  have hSy : ∀ (Sv : Finset (Fin K)), ∑ Sy : Finset (Fin (boundaryCount G l)), ∑ inA : Bool,
      (if (∀ a ∈ Sy.image (boundaryPositions G l).get, ∃ J,
          CompositeIndex.block? (l.get a).1 = some (inA, J)) then
        markedCollapseSum V lam (Sv.card - 1) (Svᶜ).card inA l
          (Sy.image (boundaryPositions G l).get)
      else 0) = Ψ Sv.card := by
    intro Sv
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun inA _ => ?_
    rw [← Finset.sum_filter, Finset.card_compl, Fintype.card_fin]
    refine Finset.sum_bij (fun Sy _ => Sy.image (boundaryPositions G l).get)
      (fun Sy h => by simpa using (Finset.mem_filter.1 h).2)
      (fun Sy _ Sy' _ h => Finset.image_injective hget h) (fun A hA => ?_) fun _ _ => rfl
    have hA' := (Finset.mem_filter.1 hA).2
    refine ⟨A.preimage (boundaryPositions G l).get hget.injOn, ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact hA' _ (Finset.mem_preimage.1 hb)
    · ext a
      refine Finset.mem_image.trans ⟨fun ⟨b, hb, e⟩ => e ▸ Finset.mem_preimage.1 hb, fun ha => ?_⟩
      obtain ⟨J, hJ⟩ := hA' a ha
      obtain ⟨b, rfl⟩ := List.get_of_mem (show a ∈ boundaryPositions G l from
        List.mem_filter.2 ⟨List.mem_finRange a, by rw [hJ]; rfl⟩)
      exact ⟨b, Finset.mem_preimage.2 ha, rfl⟩
  calc markedBoundarySum V G lam K l
      = (K.factorial : ℂ)⁻¹ • ∑ T : BoundaryStratum K (boundaryCount G l),
          ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
            hbarMonomial (graphConstant Γ * ∑ i ∈ (edgeSlotSet Γ).filter
              (fun i => (Sum.inl T : Stratum K (boundaryCount G l)) ∈ markStrata Γ i),
              markedFaceValue lam Γ i (Sum.inl T)) (graphExponent Γ) := by
        simp only [markedBoundarySum, Finset.mul_sum, hbarMonomial_sum, Finset.sum_filter
          (s := (Finset.univ : Finset (BoundaryStratum K (boundaryCount G l))))]
        rw [Finset.sum_comm (γ := BoundaryStratum K (boundaryCount G l))]
        refine congrArg (_ • ·) (Finset.sum_congr rfl fun τ _ => ?_)
        rw [Finset.sum_comm (γ := BoundaryStratum K (boundaryCount G l))]
        refine Finset.sum_congr rfl fun Γ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · rfl
        · simp [hbarMonomial_zero]
    _ = (K.factorial : ℂ)⁻¹ • ∑ Sv ∈ Finset.univ.filter (fun Sv : Finset (Fin K) => Sv.Nonempty),
          Ψ Sv.card := by
        congr 1
        rw [← Finset.sum_subtype (Finset.univ.filter fun T : Finset (Fin K) ×
          Finset (Fin (boundaryCount G l)) => T.1.Nonempty) (fun x => by simp)
          (fun T => if hT : T.1.Nonempty then
            ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
              hbarMonomial (graphConstant Γ * ∑ i ∈ (edgeSlotSet Γ).filter
                (fun i => (Sum.inl ⟨T, hT⟩ : Stratum K (boundaryCount G l)) ∈ markStrata Γ i),
                markedFaceValue lam Γ i (Sum.inl ⟨T, hT⟩)) (graphExponent Γ) else 0) |>.trans
          (Finset.sum_congr rfl fun T _ => dif_pos T.2),
          show (Finset.univ.filter fun T : Finset (Fin K) × Finset (Fin (boundaryCount G l)) =>
            T.1.Nonempty) = (Finset.univ.filter fun Sv : Finset (Fin K) => Sv.Nonempty) ×ˢ
              Finset.univ by ext; simp, Finset.sum_product]
        refine Finset.sum_congr rfl fun Sv hSv => ?_
        rw [← hSy Sv]
        refine Finset.sum_congr rfl fun Sy _ => ?_
        rw [dif_pos (Finset.mem_filter.1 hSv).2, hsplit]
    _ = _ := by
        rw [coeff_collapseField_markedKernel lam (by omega) P.boundaryOrientation hKN,
          Finset.sum_filter, show (Finset.univ : Finset (Finset (Fin K))) =
          (Finset.univ : Finset (Fin K)).powerset by simp,
          Finset.sum_powerset, Finset.card_univ, Fintype.card_fin, Finset.sum_range_succ']
        simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.not_nonempty_empty,
          if_false, add_zero]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k' hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [Finset.sum_congr rfl fun Sv hSv => by
            rw [if_pos (Finset.card_pos.1 ((Finset.mem_powersetCard.1 hSv).2 ▸ Nat.succ_pos k')),
              (Finset.mem_powersetCard.1 hSv).2],
          Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          coeff_markedCollapse_feynmanState hlam hG, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        refine congrArg₂ (· • ·) ?_ (by simp only [Ψ, Nat.add_sub_cancel])
        have h := Nat.choose_mul_factorial_mul_factorial (show k' + 1 ≤ K by omega)
        rw [← h]
        have : (K.choose (k' + 1) : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (show k' + 1 ≤ K by omega)).ne'
        push_cast
        field_simp

end QuantisationTheory.BVBFV
