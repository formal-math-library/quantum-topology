/-
The localised graph sum in a class as the glued framed vertices.
-/
import Canon.Lemmas.TopologicalVertex.Gluing.Diagrams
import Canon.Lemmas.TopologicalVertex.Gluing.EdgeRatio
import Canon.Lemmas.TopologicalVertex.Gluing.Windings
import Canon.Lemmas.TopologicalVertex.HodgeSide.Equality

/-!
# The localised graph sum as glued vertices

A flag lies at a fixed point and carries an axis there and a degree.  A vertex weighs the
connected series of localisation if its flags lie at one fixed point and `0` otherwise, an edge
minus its contribution.  All graphs in a class then sum to one cycle type on each curve with the
Hodge amplitudes at the fixed points, as the factors of the legs pass from the edges to the
vertices; these amplitudes are those of the framed vertex, so this is the glued vertices.

## Main definitions

* `GromovWitten.ToricTriangulation.triangleVertex`: the weight of a vertex.
* `GromovWitten.ToricTriangulation.lineFlag`, `GromovWitten.ToricTriangulation.lineWeight`: the
  flags and the weight of a cover of a chosen side.

## Main results

* `GromovWitten.ToricTriangulation.sum_coeff_allEdges_eq_couplingExpansion`: the join.
-/

noncomputable section

open Finset GraphSum SymmetricFunction TopologicalVertex TopologicalVertex.HodgeSide
  TopologicalVertex.Continuation

namespace TopologicalVertex

/-- The parts of a cycle type, listed by size and number. -/
theorem cycleParts_eq_map (μ : ℕ →₀ ℕ) :
    cycleParts μ =
      univ.val.map fun k : Σ j : ↥μ.support, Fin (μ j) => (k.1 : ℕ) + 1 := by
  refine Eq.trans ?_ (congrArg (Multiset.map _) (Finset.sum_multiset_singleton univ))
  rw [cycleParts, Finsupp.toMultiset_apply, Finsupp.sum, ← Multiset.coe_mapAddMonoidHom, map_sum,
    ← Multiset.coe_mapAddMonoidHom, map_sum]
  simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, map_nsmul,
    Multiset.coe_mapAddMonoidHom, Multiset.map_singleton]
  exact (Finset.sum_coe_sort μ.support fun j => μ j • ({j + 1} : Multiset ℕ)).symm

end TopologicalVertex

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

open Classical in
/-- The weight of a vertex: the connected series of its fixed point, `0` on mixed flags. -/
def triangleVertex (M : Multiset (Fin X.numTriangles × (Fin 3 × ℕ))) :
    LaurentSeries EquivariantField :=
  if h : ∃ σ, ∀ a ∈ M, a.1 = σ then vertexSeries (X.tangentWeight h.choose) (M.map Prod.snd) else 0

/-- Flags at one fixed point. -/
theorem triangleVertex_eq {M : Multiset (Fin X.numTriangles × (Fin 3 × ℕ))}
    {σ : Fin X.numTriangles} (h : ∀ a ∈ M, a.1 = σ) :
    triangleVertex M = vertexSeries (X.tangentWeight σ) (M.map Prod.snd) := by
  have hex : ∃ σ, ∀ a ∈ M, a.1 = σ := ⟨σ, h⟩
  rw [triangleVertex, dif_pos hex]
  rcases eq_or_ne M 0 with rfl | hM
  · simp [vertexSeries_zero]
  · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hM
    rw [← hex.choose_spec a ha, h a ha]

/-- No flags, no weight. -/
theorem triangleVertex_zero : triangleVertex (X := X) 0 = 0 := by
  rw [triangleVertex_eq (σ := ⟨0, X.numTriangles_pos⟩) (by simp), Multiset.map_zero,
    vertexSeries_zero]

/-- Flags at different fixed points have no weight. -/
theorem triangleVertex_of_mixed (M : Multiset (Fin X.numTriangles × (Fin 3 × ℕ)))
    (a : Fin X.numTriangles × (Fin 3 × ℕ)) (ha : a ∈ M) (b : Fin X.numTriangles × (Fin 3 × ℕ))
    (hb : b ∈ M) (hab : a.1 ≠ b.1) : triangleVertex M = 0 :=
  dif_neg fun ⟨_, hσ⟩ => hab ((hσ a ha).trans (hσ b hb).symm)

/-- The gatherings of flags at one fixed point. -/
theorem setPartitionSum_triangleVertex {σ : Fin X.numTriangles} {H : Type*} [Fintype H]
    (w : H → Fin X.numTriangles × (Fin 3 × ℕ)) (hw : ∀ h, (w h).1 = σ) :
    setPartitionSum triangleVertex w =
      setPartitionSum (vertexSeries (X.tangentWeight σ)) fun h => (w h).2 := by
  classical
  simp only [setPartitionSum, labelledSum, weight]
  refine sum_congr rfl fun a _ => congrArg _ (sum_congr rfl fun f _ => prod_congr rfl fun v _ => ?_)
  rw [triangleVertex_eq (σ := σ) (fun p hp => by
    obtain ⟨h, -, rfl⟩ := Multiset.mem_map.1 hp
    exact hw h)]
  simp only [valuesAt, Multiset.map_map]
  rfl

variable (S : X.SourceChoice)

/-- The flag at an end of a degree `d` cover of a chosen side. -/
def lineFlag (e : S.sides) (d : ℕ) (b : Bool) : Fin X.numTriangles × (Fin 3 × ℕ) :=
  ((sideEnd (e : X.InteriorSide) b).1, ((sideEnd (e : X.InteriorSide) b).2, d))

/-- The factor of the leg at an end of a cover. -/
def endLegWeight (e : S.sides) (d : ℕ) (b : Bool) : EquivariantField :=
  legWeight (X.tangentWeight (lineFlag S e d b).1) (lineFlag S e d b).2.1 d

/-- The weight of a degree `d` cover of a chosen side: minus the contribution of an edge. -/
def lineWeight (e : S.sides) (d : ℕ) : LaurentSeries EquivariantField :=
  HahnSeries.C (-edgeContribution
    (X.tangentWeight (e : X.InteriorSide).source.1 (e : X.InteriorSide).source.2)
    (X.tangentWeight (e : X.InteriorSide).source.1 ((e : X.InteriorSide).source.2 + 1))
    (X.tangentWeight (e : X.InteriorSide).source.1 ((e : X.InteriorSide).source.2 + 2))
    (e : X.InteriorSide).normalDegree.1 (e : X.InteriorSide).normalDegree.2 d)

/-- The weights of the covers with given winding numbers: the weights of the sides and the
factors of the legs at all ends. -/
theorem prod_lineWeight [Fintype S.sides] (μ : S.sides → ℕ →₀ ℕ) :
    (∏ e, (μ e).prod fun j k =>
        (invFactorial k : LaurentSeries EquivariantField) * lineWeight S e (j + 1) ^ k) =
      algebraMap ℚ _ (∏ e : S.sides, sideWeight (e : X.InteriorSide) (μ e)) *
        HahnSeries.C (∏ h : Windings μ × Bool,
          endLegWeight S h.1.1 ((h.1.2.1 : ℕ) + 1) h.2) := by
  classical
  have hbool : (∏ h : Windings μ × Bool, endLegWeight S h.1.1 ((h.1.2.1 : ℕ) + 1) h.2) =
      ∏ e, (μ e).prod fun j k =>
        (endLegWeight S e (j + 1) false * endLegWeight S e (j + 1) true) ^ k := by
    rw [Fintype.prod_prod_type]
    refine (Fintype.prod_sigma (fun a : (Σ i, Σ j : ↥(μ i).support, Fin (μ i j)) =>
      ∏ b, endLegWeight S a.1 ((a.2.1 : ℕ) + 1) b)).trans (prod_congr rfl fun e _ => ?_)
    refine (Fintype.prod_sigma (fun a : (Σ j : ↥(μ e).support, Fin (μ e j)) =>
      ∏ b, endLegWeight S e ((a.1 : ℕ) + 1) b)).trans ?_
    refine Eq.trans (prod_congr rfl fun j _ => ?_) (Finset.prod_coe_sort (μ e).support fun j =>
      (endLegWeight S e (j + 1) false * endLegWeight S e (j + 1) true) ^ μ e j)
    simp [mul_comm]
  rw [hbool, map_prod, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  have hq : ∀ q : ℚ, algebraMap ℚ (LaurentSeries EquivariantField) q =
      HahnSeries.C (algebraMap ℚ EquivariantField q) := fun q =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries EquivariantField))
      (HahnSeries.C.comp (algebraMap ℚ EquivariantField))) q
  have hsw : sideWeight (e : X.InteriorSide) (μ e) = (μ e).prod fun j k =>
      (k.factorial : ℚ)⁻¹ *
        ((-1) ^ (((j + 1 : ℕ) : ℤ) * (e : X.InteriorSide).framing) * (-1) / ((j + 1 : ℕ) : ℚ)) ^
          k := by
    rw [sideWeight, zpow_mul, zpow_natCast, Finsupp.weight_apply, partCount, cycleTypeCentralizer]
    simp only [Finsupp.sum, Finsupp.prod, Nat.cast_prod, ← prod_pow_eq_pow_sum]
    rw [← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [mul_comm ((j + 1 : ℕ) : ℤ), zpow_mul, zpow_natCast, div_pow, mul_pow, partWeight,
      smul_eq_mul, mul_comm (μ e j), ← pow_mul ((-1 : ℚ) ^ (e : X.InteriorSide).framing)]
    push_cast
    field_simp
  rw [hsw, hq, map_finsuppProd, map_finsuppProd, map_finsuppProd, ← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun j _ => ?_
  rw [invFactorial, hq, lineWeight, neg_edgeContribution_side (e : X.InteriorSide) (Nat.succ_pos j),
    ← map_pow, ← map_mul, ← map_mul]
  refine congrArg HahnSeries.C ?_
  rw [mul_pow, mul_pow, mul_pow, map_mul, map_pow, map_div₀, map_mul, map_zpow₀, map_neg, map_one,
    map_natCast, show endLegWeight S e (j + 1) false =
      legWeight (X.tangentWeight (e : X.InteriorSide).source.1) (e : X.InteriorSide).source.2
        (j + 1) from rfl,
    show endLegWeight S e (j + 1) true =
      legWeight (X.tangentWeight (e : X.InteriorSide).target.1) (e : X.InteriorSide).target.2
        (j + 1) from rfl]
  ring

/-- The markings at a fixed point, leg by leg. -/
theorem legParts_windingFlags [Fintype S.sides] (μ : S.sides → ℕ →₀ ℕ)
    (σ : Fin X.numTriangles) (i : Fin 3) :
    legParts (univ.val.map fun h : {h : Windings μ × Bool //
        (windingFlags (lineFlag S) μ h).1 = σ} => (windingFlags (lineFlag S) μ h.1).2) i =
      cycleParts (flagValue S (fun x => μ x.1) 0 (σ, i)) := by
  classical
  set p : Windings μ × Bool → Prop := fun h => sideEnd (h.1.1 : X.InteriorSide) h.2 = (σ, i)
  have hfilter : legParts (univ.val.map fun h : {h : Windings μ × Bool //
        (windingFlags (lineFlag S) μ h).1 = σ} => (windingFlags (lineFlag S) μ h.1).2) i =
      (univ.filter p).val.map fun h => (h.1.2.1 : ℕ) + 1 := by
    rw [legParts, Multiset.filter_map, Multiset.map_map, ← Finset.filter_val,
      show (univ.filter p) = (univ.filter fun h : {h : Windings μ × Bool //
        (windingFlags (lineFlag S) μ h).1 = σ} =>
          (windingFlags (lineFlag S) μ h.1).2.1 = i).map (Function.Embedding.subtype _) from
        Finset.ext fun h =>
          ⟨fun h' => Finset.mem_map.2 ⟨⟨h, congrArg Prod.fst (mem_filter.1 h').2⟩,
            mem_filter.2 ⟨mem_univ _, congrArg Prod.snd (mem_filter.1 h').2⟩, rfl⟩,
          fun h' => by
            obtain ⟨⟨h, h1⟩, h2, rfl⟩ := Finset.mem_map.1 h'
            exact mem_filter.2 ⟨mem_univ _, Prod.ext h1 (mem_filter.1 h2).2⟩⟩,
      Finset.map_val, Multiset.map_map]
    rfl
  rw [hfilter]
  by_cases hx : ∃ x : S.sides × Bool, sideEnd (x.1 : X.InteriorSide) x.2 = (σ, i)
  · obtain ⟨⟨e, b⟩, hx⟩ := hx
    let j : (Σ k : ↥(μ e).support, Fin (μ e k)) ↪ Windings μ × Bool :=
      ⟨fun k => (⟨e, k⟩, b), fun k k' h => eq_of_heq (Sigma.mk.inj_iff.1 (Prod.mk.inj h).1).2⟩
    have hmap : univ.filter p = univ.map j := by
      refine Finset.ext fun h => ?_
      obtain ⟨⟨e', k⟩, b'⟩ := h
      simp only [mem_filter, mem_univ, true_and, Finset.mem_map, p]
      constructor
      · intro h'
        obtain ⟨rfl, rfl⟩ :=
          Prod.mk.inj (sideEnd_injective S (a₁ := (e', b')) (a₂ := (e, b)) (h'.trans hx.symm))
        exact ⟨k, rfl⟩
      · rintro ⟨k', hk⟩
        obtain ⟨h1, rfl⟩ := Prod.mk.inj hk
        obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 h1
        exact hx
    rw [hmap, Finset.map_val, Multiset.map_map, show flagValue S (fun x => μ x.1) 0 (σ, i) = μ e by
      rw [← hx, flagValue_sideEnd], cycleParts_eq_map]
    rfl
  · push Not at hx
    rw [flagValue_of_forall S _ _ hx, Finset.filter_false_of_mem fun h _ => hx (h.1.1, h.2)]
    simp [cycleParts]

/-- **The localised sum over all graphs in a class is the glued vertices**; `N` bounds the windings
of the sides in the class and `E` their sums. -/
theorem sum_coeff_allEdges_eq_couplingExpansion [Fintype S.sides] [DecidableEq S.sides]
    (β : ℤ × ℤ →₀ ℤ) {N E : ℕ} (hN : ∀ n ∈ classTypes S β, ∀ e, n e ≤ N)
    (hE : ∀ n ∈ classTypes S β, ∑ e, n e ≤ E) :
    ∑ k ∈ range (E + 1),
        (allEdges (fun M => AddMonoidAlgebra.single (0 : ℤ × ℤ →₀ ℤ) (triangleVertex (X := X) M))
          (fun x : S.sides × Fin N => lineFlag S x.1 ((x.2 : ℕ) + 1))
          (fun x => AddMonoidAlgebra.single (((x.2 : ℕ) + 1) • curveClass (x.1 : X.InteriorSide))
            (lineWeight S x.1 ((x.2 : ℕ) + 1))) k).coeff β =
      couplingExpansion (invertVariable (X.gluingCoeff S β)) := by
  classical
  rw [TopologicalVertex.sum_coeff_allEdges triangleVertex_zero Prod.fst triangleVertex_of_mixed
    (lineFlag S) (lineWeight S) (fun e : S.sides => curveClass (e : X.InteriorSide)) β
    (T := classTypes S β) (fun n => mem_classTypes S) hN hE,
    ← sum_amplitude_eq_couplingExpansion S β]
  refine sum_congr rfl fun n _ => sum_congr rfl fun μ _ => ?_
  rw [prod_lineWeight, mul_assoc]
  refine congrArg (algebraMap ℚ _ _ * ·) ?_
  rw [← Fintype.prod_fiberwise (fun h : Windings μ × Bool => (windingFlags (lineFlag S) μ h).1),
    map_prod, ← prod_mul_distrib]
  have hone : ∏ σ : Fin X.numTriangles, (-1 : LaurentSeries EquivariantField) ^
      Fintype.card {h : Windings μ × Bool // (windingFlags (lineFlag S) μ h).1 = σ} = 1 := by
    rw [prod_pow_eq_pow_sum, ← Fintype.card_sigma,
      Fintype.card_congr (Equiv.sigmaFiberEquiv _), Fintype.card_prod, Fintype.card_bool,
      mul_comm, pow_mul]
    rw [show (-1 : LaurentSeries EquivariantField) ^ 2 = 1 by ring, one_pow]
  refine Eq.trans (prod_congr rfl fun σ _ => ?_) ((prod_mul_distrib (f := fun σ => _)
    (g := fun σ => amplitude (X.legFraming σ)
      (cycleParts (flagValue S (fun x => μ x.1) 0 (σ, 0)))
      (cycleParts (flagValue S (fun x => μ x.1) 0 (σ, 1)))
      (cycleParts (flagValue S (fun x => μ x.1) 0 (σ, 2))))).trans (by rw [hone, one_mul]))
  set v := fun h : {h : Windings μ × Bool // (windingFlags (lineFlag S) μ h).1 = σ} =>
    (windingFlags (lineFlag S) μ h.1).2 with hv
  rw [setPartitionSum_triangleVertex (σ := σ) _ fun h => h.2,
    show (∏ h : {h : Windings μ × Bool // (windingFlags (lineFlag S) μ h).1 = σ},
        endLegWeight S h.1.1.1 ((h.1.1.2.1 : ℕ) + 1) h.1.2) =
      ∏ h, legWeight (X.tangentWeight σ) (v h).1 (v h).2 from
      prod_congr rfl fun h _ => by
        rw [endLegWeight, hv]
        exact congrArg (fun s => legWeight (X.tangentWeight s) _ _) h.2,
    mul_comm, setPartitionSum_mul_prod_legWeight,
    hodgeAmplitude_eq_markingAmplitude (X.tangentWeight_ne_zero σ) (X.sum_tangentWeight σ)
      (fun i => X.tangentWeight_div_ne_ratCast σ (by revert i; decide)) fun p hp => by
      obtain ⟨h, -, rfl⟩ := Multiset.mem_map.1 hp
      exact Nat.succ_pos _,
    markingAmplitude, legParts_windingFlags, legParts_windingFlags, legParts_windingFlags]
  rfl

end GromovWitten.ToricTriangulation
