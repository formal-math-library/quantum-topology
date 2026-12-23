/-
The localisation sum over decorated graphs as connected graphs over the chosen sides.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.GraphNumber
import Canon.Lemmas.Combinatorics.GraphSum.Connected
import Canon.Lemmas.TopologicalVertex.Gluing.Localised
import Canon.Lemmas.TopologicalVertex.Gluing.Logarithm

/-!
# Decorated graphs and connected graphs over the chosen sides

An edge of a decorated graph covers an interior side from its first end.  Turned to the chosen
source it is a datum of the exponential formula, and both directions have the same factor, which
absorbs the division by `2 ^ E`.  The genera of the vertices give the powers of `x`, so the
connected series of a class is the sum of the connected graphs in the class.

## Main results

* `GromovWitten.ToricTriangulation.coeff_prod_vertexSeries`: the powers of `x` by genera.
* `GromovWitten.ToricTriangulation.coeff_connectedEdges_eq_zero`: the classes of connected graphs.
* `GromovWitten.ToricTriangulation.sum_coeff_connectedEdges_eq_connectedSeries`: the translation.
-/

noncomputable section

open Finset GraphSum TopologicalVertex TopologicalVertex.HodgeSide AddMonoidAlgebra

namespace TopologicalVertex.HodgeSide

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The series of a vertex with markings, at the lowest power and above. -/
theorem vertexSeries_of_ne_zero (w : Fin 3 → K) {M : Multiset (Fin 3 × ℕ)} (hM : M ≠ 0) :
    vertexSeries w M = HahnSeries.single ((M.card : ℤ) - 2) 1 *
      HahnSeries.ofPowerSeries ℤ K
        (PowerSeries.mk fun j => if Even j then (-1) ^ (j / 2 + 1) * vertexNumber (j / 2) w M
          else 0) :=
  if_neg hM

omit [Algebra ℚ K] in
/-- The factor of a contracted component is the same for all rational algebra structures. -/
theorem vertex_congr_algebra (a b : Algebra ℚ K) (g : ℕ) (w : Fin 3 → K) {m : ℕ}
    (z : Fin m → K) :
    @GromovWitten.flagNumber K _ a g w m z = @GromovWitten.flagNumber K _ b g w m z := by
  rw [Subsingleton.elim a b]

variable {ι : Type*} [Fintype ι]

omit [Algebra ℚ K] in
/-- A product of powers of `x`. -/
theorem prod_single_one (f : ι → ℤ) :
    (∏ v, HahnSeries.single (f v) (1 : K)) = HahnSeries.single (∑ v, f v) 1 := by
  classical
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert v s hv ih => rw [prod_insert hv, sum_insert hv, ih, HahnSeries.single_mul_single, one_mul]

omit [Algebra ℚ K] in
/-- A product of series in `x ^ 2` has only even powers, and their coefficients are the sums over
the ways to split the exponent. -/
theorem coeff_prod_even [DecidableEq ι] (f : ι → ℕ → K) (n : ℕ) :
    PowerSeries.coeff n (∏ v, PowerSeries.mk fun j => if Even j then f v (j / 2) else 0) =
      if Even n then ∑ γ ∈ piAntidiag univ (n / 2), ∏ v, f v (γ v) else 0 := by
  rw [PowerSeries.coeff_prod]
  simp only [PowerSeries.coeff_mk]
  have hzero : ∀ l : ι →₀ ℕ, (∃ v, ¬Even (l v)) →
      ∏ v, (if Even (l v) then f v (l v / 2) else 0) = 0 := fun l ⟨v, hv⟩ =>
    prod_eq_zero (mem_univ v) (if_neg hv)
  have hsum : ∀ l ∈ finsuppAntidiag (univ : Finset ι) n, ∑ v, l v = n := fun l hl =>
    (mem_finsuppAntidiag.1 hl).1
  split_ifs with hn
  swap
  · refine sum_eq_zero fun l hl => hzero l ?_
    by_contra h
    push Not at h
    exact hn (hsum l hl ▸ Finset.even_sum _ fun v _ => h v)
  rw [← sum_filter_of_ne (p := fun l : ι →₀ ℕ => ∀ v, Even (l v)) fun l _ h => by
    by_contra h'
    push Not at h'
    exact h (hzero l h')]
  refine sum_bij' (fun l _ v => l v / 2) (fun γ _ => Finsupp.equivFunOnFinite.symm fun v => 2 * γ v)
    (fun l hl => ?_) (fun γ hγ => ?_) (fun l hl => ?_) (fun γ _ => funext fun v => by simp)
    fun l hl => prod_congr rfl fun v _ => if_pos ((mem_filter.1 hl).2 v)
  · obtain ⟨hl, he⟩ := mem_filter.1 hl
    refine mem_piAntidiag.2 ⟨?_, fun _ _ => mem_univ _⟩
    have h2 : 2 * ∑ v, l v / 2 = n := by
      rw [mul_sum, ← hsum l hl]
      exact sum_congr rfl fun v _ => Nat.two_mul_div_two_of_even (he v)
    omega
  · have h2 : ∑ v, 2 * γ v = n := by
      rw [← mul_sum, (mem_piAntidiag.1 hγ).1, Nat.two_mul_div_two_of_even hn]
    exact mem_filter.2 ⟨mem_finsuppAntidiag.2 ⟨by simpa using h2, fun _ _ => mem_univ _⟩,
      fun v => by simp⟩
  · exact Finsupp.ext fun v => by simp [Nat.two_mul_div_two_of_even ((mem_filter.1 hl).2 v)]

variable (w : ι → Fin 3 → K) {M : ι → Multiset (Fin 3 × ℕ)}

/-- **The powers of `x` in a product of vertices**: with `e` edges between at most `e + 1`
vertices the power `2 g - 2` collects the genera with the loops of the graph. -/
theorem coeff_prod_vertexSeries [DecidableEq ι] (hM : ∀ v, M v ≠ 0) {e : ℕ}
    (he : ∑ v, (M v).card = 2 * e) (hι : Fintype.card ι ≤ e + 1) (g : ℕ) :
    (∏ v, vertexSeries (w v) (M v)).coeff (2 * (g : ℤ) - 2) =
      ∑ γ : ι → Fin (g + 1) with ∑ v, (γ v : ℕ) + e + 1 = g + Fintype.card ι,
        ∏ v, (-1) ^ ((γ v : ℕ) + 1) * vertexNumber (γ v) (w v) (M v) := by
  have hshift : ∑ v, (((M v).card : ℤ) - 2) = 2 * (e : ℤ) - 2 * Fintype.card ι := by
    rw [sum_sub_distrib, ← Nat.cast_sum, he, sum_const, card_univ, nsmul_eq_mul]
    push_cast
    ring
  simp only [vertexSeries_of_ne_zero _ (hM _), prod_mul_distrib, ← map_prod]
  rw [show (∏ v, HahnSeries.single (((M v).card : ℤ) - 2) (1 : K)) =
      HahnSeries.single (2 * (e : ℤ) - 2 * Fintype.card ι) 1 by
    rw [prod_single_one, hshift]]
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with hneg
  · rw [sum_eq_zero fun γ hγ => ?_]
    have := (mem_filter.1 hγ).2
    omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, g + Fintype.card ι = r + e + 1 :=
    ⟨g + Fintype.card ι - (e + 1), by omega⟩
  rw [show (2 * (g : ℤ) - 2 - (2 * (e : ℤ) - 2 * Fintype.card ι)).natAbs = 2 * r by omega,
    coeff_prod_even fun v γ => (-1) ^ (γ + 1) * vertexNumber γ (w v) (M v), if_pos (even_two_mul r), Nat.mul_div_cancel_left r two_pos]
  refine (sum_bij' (fun γ _ v => (γ v : ℕ)) (fun γ hγ v => (⟨γ v, ?_⟩ : Fin (g + 1)))
    (fun γ hγ => ?_) (fun γ hγ => ?_) (fun γ _ => by ext; rfl) (fun γ _ => by ext; rfl)
    fun γ _ => prod_mul_distrib.symm).symm
  · have h : ∑ v, γ v = r := (mem_piAntidiag.1 hγ).1
    have := single_le_sum (fun v _ => Nat.zero_le (γ v)) (mem_univ v)
    omega
  · have := (mem_filter.1 hγ).2
    exact mem_piAntidiag.2 ⟨by omega, fun _ _ => mem_univ _⟩
  · have : ∑ v, γ v = r := (mem_piAntidiag.1 hγ).1
    exact mem_filter.2 ⟨mem_univ _, by dsimp only; omega⟩

/-- A product of vertices has no other powers. -/
theorem coeff_prod_vertexSeries_of_ne (hM : ∀ v, M v ≠ 0) {e : ℕ}
    (he : ∑ v, (M v).card = 2 * e) (hι : Fintype.card ι ≤ e + 1) {m : ℤ}
    (hm : ∀ g : ℕ, m ≠ 2 * (g : ℤ) - 2) :
    (∏ v, vertexSeries (w v) (M v)).coeff m = 0 := by
  classical
  have hshift : ∑ v, (((M v).card : ℤ) - 2) = 2 * (e : ℤ) - 2 * Fintype.card ι := by
    rw [sum_sub_distrib, ← Nat.cast_sum, he, sum_const, card_univ, nsmul_eq_mul]
    push_cast
    ring
  simp only [vertexSeries_of_ne_zero _ (hM _), prod_mul_distrib, ← map_prod]
  rw [prod_single_one, hshift, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe]
  split_ifs with hneg
  · rfl
  rw [coeff_prod_even fun v γ => (-1) ^ (γ + 1) * vertexNumber γ (w v) (M v), if_neg]
  rintro ⟨k, hk⟩
  exact hm (k + e + 1 - Fintype.card ι) (by omega)

end TopologicalVertex.HodgeSide

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- The factor of a cover does not depend on the end it starts from. -/
theorem edgeContribution_swap (e : X.InteriorSide) {d : ℕ} (hd : 0 < d) :
    edgeContribution (X.tangentWeight e.swap.source.1 e.swap.source.2)
        (X.tangentWeight e.swap.source.1 (e.swap.source.2 + 1))
        (X.tangentWeight e.swap.source.1 (e.swap.source.2 + 2))
        e.swap.normalDegree.1 e.swap.normalDegree.2 d =
      edgeContribution (X.tangentWeight e.source.1 e.source.2)
        (X.tangentWeight e.source.1 (e.source.2 + 1)) (X.tangentWeight e.source.1 (e.source.2 + 2))
        e.normalDegree.1 e.normalDegree.2 d := by
  refine neg_inj.1 ?_
  rw [neg_edgeContribution_side e hd, neg_edgeContribution_side e.swap hd,
    X.framing_swap e,
    show ((-1 : EquivariantField) ^ ((d : ℤ) * -e.framing)) = (-1) ^ ((d : ℤ) * e.framing) by
      rw [mul_neg, zpow_neg, ← inv_zpow, inv_neg, inv_one],
    show e.swap.source = e.target from rfl, show e.swap.target = e.source from rfl]
  ring

variable (S : X.SourceChoice)

/-- The data of a numbered connected graph: the covers on the edges, the vertices at their ends,
and the fixed points and the genera of the vertices. -/
abbrev GraphDatum (N g k a : ℕ) : Type :=
  (Fin (k + 1) → S.sides × Fin N) × (Fin (k + 1) → Bool → Fin a) ×
    (Fin a → Fin X.numTriangles) × (Fin a → Fin (g + 1))

variable {S} {N g k a : ℕ}

/-- The conditions on the data: connected, the fixed points of the flags, the class and the
genus. -/
def IsGraphDatum (β : ℤ × ℤ →₀ ℤ) (q : GraphDatum S N g k a) : Prop :=
  IsConnectedFrom q.2.1 0 ∧
    (∀ e b, q.2.2.1 (q.2.1 e b) = (sideEnd ((q.1 e).1 : X.InteriorSide) b).1) ∧
    ∑ e, (((q.1 e).2 : ℕ) + 1) • curveClass ((q.1 e).1 : X.InteriorSide) = β ∧
    ∑ v, (q.2.2.2 v : ℕ) + (k + 1) + 1 = g + a

/-- The decorated graph of data and of directions of the edges. -/
def datumGraph {β : ℤ × ℤ →₀ ℤ} (q : GraphDatum S N g k a) (hq : IsGraphDatum β q)
    (o : Fin (k + 1) → Bool) : X.LocalizationGraph where
  numVertices := a
  numEdges := k + 1
  place := q.2.2.1
  genus v := q.2.2.2 v
  endVertex e b := q.2.1 e (b ^^ o e)
  endAxis e b := (sideEnd ((q.1 e).1 : X.InteriorSide) (b ^^ o e)).2
  degree e := (q.1 e).2 + 1
  degree_pos e := Nat.succ_pos _
  adjacent e := by
    simp only [hq.2.1]
    cases o e
    · exact ((q.1 e).1 : X.InteriorSide).2
    · exact ((q.1 e).1 : X.InteriorSide).swap.2
  connected := ((isConnectedFrom_iff _ 0).1 ((isConnectedFrom_xor q.2.1 o 0).2 hq.1)).1
  exists_edge := ((isConnectedFrom_iff _ 0).1 ((isConnectedFrom_xor q.2.1 o 0).2 hq.1)).2
  numEdges_pos := Nat.succ_pos _

variable {β : ℤ × ℤ →₀ ℤ} {q : GraphDatum S N g k a} (hq : IsGraphDatum β q)
  (o : Fin (k + 1) → Bool)

/-- The side of an edge. -/
theorem side_datumGraph (e : Fin (k + 1)) :
    (datumGraph q hq o).side e =
      cond (o e) ((q.1 e).1 : X.InteriorSide).swap ((q.1 e).1 : X.InteriorSide) := by
  refine InteriorSide.ext_source ?_
  change (q.2.2.1 (q.2.1 e (false ^^ o e)),
    (sideEnd ((q.1 e).1 : X.InteriorSide) (false ^^ o e)).2) = _
  rw [hq.2.1]
  cases o e <;> rfl

/-- The genus and the class of the graph. -/
theorem totalGenus_and_curveClass_datumGraph :
    (datumGraph q hq o).totalGenus = g ∧ (datumGraph q hq o).curveClass = β := by
  refine ⟨?_, (sum_congr rfl fun (e : Fin (k + 1)) _ => congrArg (((q.1 e).2 + 1 : ℕ) • ·) ?_).trans
    hq.2.2.1⟩
  · have := hq.2.2.2
    change (∑ v, (q.2.2.2 v : ℕ)) + (k + 1) + 1 - a = g
    omega
  · rw [side_datumGraph]
    cases o e
    · rfl
    · exact X.curveClass_swap _

/-- The factor of a vertex from the multiset of its markings. -/
theorem vertexNumber_eq_markings (Γ : X.LocalizationGraph) (v : Fin Γ.numVertices) :
    Γ.vertexNumber v = vertexNumber (Γ.genus v) (X.tangentWeight (Γ.place v))
      ((univ.filter fun h : Fin Γ.numEdges × Bool => Γ.endVertex h.1 h.2 = v).val.map
        fun h => (Γ.endAxis h.1 h.2, Γ.degree h.1)) := by
  classical
  have hnd : (Γ.flags v).Nodup := by
    refine List.Nodup.filter _ (List.nodup_flatMap.2 ⟨fun e _ => by simp, ?_⟩)
    refine (List.nodup_finRange _).imp ?_
    intro e e' hne
    simp [List.disjoint_left, hne]
  have hset : (↑(Γ.flags v) : Multiset (Fin Γ.numEdges × Bool)) =
      (univ.filter fun h : Fin Γ.numEdges × Bool => Γ.endVertex h.1 h.2 = v).val :=
    (Multiset.Nodup.ext (Multiset.coe_nodup.2 hnd) (Finset.nodup _)).2 fun h => by
      rcases h with ⟨e, b⟩
      cases b <;> simp [LocalizationGraph.flags]
  have h := vertexNumber_eq (Γ.genus v) (X.tangentWeight (Γ.place v)) fun j : Fin (Γ.flags v).length =>
    (Γ.endAxis ((Γ.flags v).get j).1 ((Γ.flags v).get j).2, Γ.degree ((Γ.flags v).get j).1)
  rw [Fin.univ_val_map, show (List.ofFn fun j : Fin (Γ.flags v).length =>
      (Γ.endAxis ((Γ.flags v).get j).1 ((Γ.flags v).get j).2, Γ.degree ((Γ.flags v).get j).1)) =
      (Γ.flags v).map fun h => (Γ.endAxis h.1 h.2, Γ.degree h.1) from
    List.map_ofFn.symm.trans (congrArg (List.map fun h : Fin Γ.numEdges × Bool => (Γ.endAxis h.1 h.2, Γ.degree h.1))
      (List.ofFn_get _))] at h
  simp only [flagParameter] at h
  rw [← hset, Multiset.map_coe]
  refine Eq.trans ?_ h.symm
  exact vertex_congr_algebra _ _ _ _ _

/-- The factor of an edge from its side in either direction. -/
theorem edgeFactor_eq (Γ : X.LocalizationGraph) (e : Fin Γ.numEdges) {s : X.InteriorSide}
    {o : Bool} {d : ℕ} (h : Γ.side e = cond o s.swap s) (hd : Γ.degree e = d) :
    Γ.edgeFactor e = edgeContribution (X.tangentWeight s.source.1 s.source.2)
      (X.tangentWeight s.source.1 (s.source.2 + 1)) (X.tangentWeight s.source.1 (s.source.2 + 2))
      s.normalDegree.1 s.normalDegree.2 d := by
  subst hd
  rw [LocalizationGraph.edgeFactor, h]
  cases o
  · rfl
  · exact edgeContribution_swap _ (Γ.degree_pos e)

/-- The markings at a vertex. -/
def datumMarkings (d : Fin (k + 1) → S.sides × Fin N) (f : Fin (k + 1) → Bool → Fin a) (v : Fin a) :
    Multiset (Fin 3 × ℕ) :=
  (valuesAt (fun h : Fin (k + 1) × Bool => lineFlag S (d h.1).1 (((d h.1).2 : ℕ) + 1) h.2)
    (fun h => f h.1 h.2) v).map Prod.snd

/-- The factor of a vertex. -/
theorem vertexNumber_datumGraph (v : Fin a) :
    (datumGraph q hq o).vertexNumber v =
      vertexNumber (q.2.2.2 v) (X.tangentWeight (q.2.2.1 v)) (datumMarkings q.1 q.2.1 v) := by
  classical
  refine (vertexNumber_eq_markings (datumGraph q hq o) v).trans (congrArg (vertexNumber _ _) ?_)
  let flip : Fin (k + 1) × Bool ≃ Fin (k + 1) × Bool :=
    { toFun := fun h => (h.1, h.2 ^^ o h.1)
      invFun := fun h => (h.1, h.2 ^^ o h.1)
      left_inv := fun h => by simp
      right_inv := fun h => by simp }
  change (univ.filter fun h : Fin (k + 1) × Bool => q.2.1 h.1 (h.2 ^^ o h.1) = v).val.map
      (fun h : Fin (k + 1) × Bool =>
        ((sideEnd ((q.1 h.1).1 : X.InteriorSide) (h.2 ^^ o h.1)).2, ((q.1 h.1).2 : ℕ) + 1)) =
    datumMarkings q.1 q.2.1 v
  rw [datumMarkings, valuesAt, Multiset.map_map]
  symm
  refine (congrArg (fun F : Finset (Fin (k + 1) × Bool) => F.val.map _)
    (show _ = (univ.filter fun h : Fin (k + 1) × Bool => q.2.1 h.1 (h.2 ^^ o h.1) = v).map
      flip.toEmbedding from Finset.ext fun h => by simp [Finset.mem_map_equiv, flip])).trans ?_
  rw [Finset.map_val, Multiset.map_map]
  rfl

variable (q) in
/-- The weight of data: the weights of the covers and the genus parts of the vertices. -/
def datumValue : EquivariantField :=
  (∏ e : Fin (k + 1), -edgeContribution
      (X.tangentWeight ((q.1 e).1 : X.InteriorSide).source.1 ((q.1 e).1 : X.InteriorSide).source.2)
      (X.tangentWeight ((q.1 e).1 : X.InteriorSide).source.1
        (((q.1 e).1 : X.InteriorSide).source.2 + 1))
      (X.tangentWeight ((q.1 e).1 : X.InteriorSide).source.1
        (((q.1 e).1 : X.InteriorSide).source.2 + 2))
      ((q.1 e).1 : X.InteriorSide).normalDegree.1 ((q.1 e).1 : X.InteriorSide).normalDegree.2
      (((q.1 e).2 : ℕ) + 1)) *
    (∏ v, (-1) ^ ((q.2.2.2 v : ℕ) + 1) *
      vertexNumber (q.2.2.2 v) (X.tangentWeight (q.2.2.1 v)) (datumMarkings q.1 q.2.1 v)) /
    (((k + 1).factorial * a.factorial : ℕ) : EquivariantField)

include hq in
/-- **The numbers of the graphs of all directions** are the weight of the data, up to sign. -/
theorem sum_number_datumGraph :
    datumValue q = (-1) ^ (g + 1) * ∑ o : Fin (k + 1) → Bool, (datumGraph q hq o).number := by
  have hterm : ∀ o, (datumGraph q hq o).number = (-1) ^ (g + 1) * datumValue q / 2 ^ (k + 1) := by
    intro o
    have hedge : ∀ e : Fin (k + 1), (datumGraph q hq o).edgeFactor e = -(-edgeContribution
      (X.tangentWeight ((q.1 e).1 : X.InteriorSide).source.1 ((q.1 e).1 : X.InteriorSide).source.2)
      (X.tangentWeight ((q.1 e).1 : X.InteriorSide).source.1
        (((q.1 e).1 : X.InteriorSide).source.2 + 1))
      (X.tangentWeight ((q.1 e).1 : X.InteriorSide).source.1
        (((q.1 e).1 : X.InteriorSide).source.2 + 2))
      ((q.1 e).1 : X.InteriorSide).normalDegree.1 ((q.1 e).1 : X.InteriorSide).normalDegree.2
      (((q.1 e).2 : ℕ) + 1)) := fun e => by
      rw [neg_neg]
      have h := edgeFactor_eq (datumGraph q hq o) e (d := ((q.1 e).2 : ℕ) + 1)
        (side_datumGraph hq o e) rfl
      exact h
    have hs : (-1 : EquivariantField) ^ (∑ v, ((q.2.2.2 v : ℕ) + 1) + (k + 1)) = (-1) ^ (g + 1) := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := g + 1)]
      congr 1
      have := hq.2.2.2
      omega
    have hv : ∏ v : Fin a, (datumGraph q hq o).vertexNumber v =
        (-1) ^ (∑ v, ((q.2.2.2 v : ℕ) + 1)) * ∏ v, (-1) ^ ((q.2.2.2 v : ℕ) + 1) *
          vertexNumber (q.2.2.2 v) (X.tangentWeight (q.2.2.1 v)) (datumMarkings q.1 q.2.1 v) := by
      rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun (v : Fin a) _ => (vertexNumber_datumGraph hq o v).trans ?_
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    change (∏ e : Fin (k + 1), (datumGraph q hq o).edgeFactor e) *
        (∏ v : Fin a, (datumGraph q hq o).vertexNumber v) /
      ((a.factorial * (k + 1).factorial * 2 ^ (k + 1) : ℕ) : EquivariantField) = _
    rw [prod_congr rfl fun (e : Fin (k + 1)) _ => hedge e, hv, prod_neg, card_univ,
      Fintype.card_fin, ← hs, pow_add, datumValue]
    push_cast
    ring
  simp only [hterm, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rw [mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

/-- The markings at the vertices of a connected graph: none is bare, and there are two for each
edge. -/
theorem datumMarkings_spec {d : Fin (k + 1) → S.sides × Fin N} {f : Fin (k + 1) → Bool → Fin a}
    (hf : IsConnectedFrom f 0) :
    (∀ v, datumMarkings d f v ≠ 0) ∧ ∑ v, (datumMarkings d f v).card = 2 * (k + 1) := by
  classical
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨e, b, h⟩ := ((isConnectedFrom_iff f 0).1 hf).2 v
    simp only [datumMarkings, valuesAt, ne_eq, Multiset.map_eq_zero, val_eq_zero,
      filter_eq_empty_iff, not_forall, not_not]
    exact ⟨(e, b), mem_univ _, h⟩
  · simp only [datumMarkings, valuesAt, Multiset.card_map, ← Finset.card_def]
    rw [← card_eq_sum_card_fiberwise fun h _ => mem_univ (f h.1 h.2)]
    simp [mul_comm]

/-- **The connected graphs with `k + 1` edges in a class**: covers, connected graphs on them, and
fixed points of the vertices. -/
theorem coeff_connectedEdges_succ [Fintype S.sides] (β : ℤ × ℤ →₀ ℤ) (N k : ℕ) :
    (connectedEdges (fun M => single (0 : ℤ × ℤ →₀ ℤ) (triangleVertex (X := X) M))
        (fun x : S.sides × Fin N => lineFlag S x.1 ((x.2 : ℕ) + 1))
        (fun x => single (((x.2 : ℕ) + 1) • curveClass (x.1 : X.InteriorSide))
          (lineWeight S x.1 ((x.2 : ℕ) + 1))) (k + 1)).coeff β =
      ∑ a ∈ range (2 * (k + 1) + 1), ∑ d : Fin (k + 1) → S.sides × Fin N,
        open Classical in
        if ∑ e, (((d e).2 : ℕ) + 1) • curveClass ((d e).1 : X.InteriorSide) = β then
          ∑ f : Fin (k + 1) → Bool → Fin a with IsConnectedFrom f 0,
            ∑ p : Fin a → Fin X.numTriangles with
                ∀ e b, p (f e b) = (sideEnd ((d e).1 : X.InteriorSide) b).1,
              invFactorial (k + 1) * invFactorial a *
                ((∏ e, lineWeight S (d e).1 (((d e).2 : ℕ) + 1)) *
                  ∏ v, vertexSeries (X.tangentWeight (p v)) (datumMarkings d f v))
        else 0 := by
  classical
  have hinv : ∀ n : ℕ, (invFactorial n : AddMonoidAlgebra (LaurentSeries EquivariantField)
      (ℤ × ℤ →₀ ℤ)) = single (0 : ℤ × ℤ →₀ ℤ) (invFactorial n) := fun n => by
    simp [invFactorial, AddMonoidAlgebra.coe_algebraMap]
  simp only [connectedEdges, connectedDataSum, hinv, prod_single,
    show (fun M => single (0 : ℤ × ℤ →₀ ℤ) (triangleVertex (X := X) M)) =
      fun M => singleZeroRingHom (triangleVertex (X := X) M) from rfl, ← map_connectedSum]
  simp only [show ∀ r : LaurentSeries EquivariantField,
      (singleZeroRingHom r : AddMonoidAlgebra _ (ℤ × ℤ →₀ ℤ)) = single 0 r from fun _ => rfl,
    mul_sum, single_mul_single, zero_add, add_zero, coeff_sum, Finsupp.finsetSum_apply,
    coeff_single, Finsupp.single_apply]
  rw [sum_comm (s := range (2 * (k + 1) + 1))]
  refine sum_congr rfl fun d _ => ?_
  split_ifs with hd
  swap
  · rw [sum_const_zero]
  simp only [connectedSum, labelledConnectedSum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_sum]
  rw [show (k + 1) * 2 = 2 * (k + 1) from mul_comm _ _]
  refine sum_congr rfl fun a _ => sum_congr (by ext; simp) fun f hf => ?_
  have hvert := ((isConnectedFrom_iff f 0).1 (mem_filter.1 hf).2).2
  set W : Fin (k + 1) × Bool → Fin X.numTriangles × (Fin 3 × ℕ) :=
    fun h => lineFlag S (d h.1).1 (((d h.1).2 : ℕ) + 1) h.2 with hW
  have hM : ∀ v, triangleVertex (valuesAt W (fun h => f h.1 h.2) v) =
      ∑ σ ∈ univ.filter (fun σ => ∀ h : Fin (k + 1) × Bool, f h.1 h.2 = v → (W h).1 = σ),
        vertexSeries (X.tangentWeight σ) (datumMarkings d f v) := by
    intro v
    have hmem : ∀ σ, (∀ a ∈ valuesAt W (fun h => f h.1 h.2) v, a.1 = σ) ↔
        ∀ h : Fin (k + 1) × Bool, f h.1 h.2 = v → (W h).1 = σ := fun σ => by
      simp only [valuesAt, Multiset.mem_map, mem_val, mem_filter, mem_univ, true_and,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    by_cases hσ : ∃ σ, ∀ h : Fin (k + 1) × Bool, f h.1 h.2 = v → (W h).1 = σ
    · obtain ⟨σ, hσ⟩ := hσ
      rw [triangleVertex_eq ((hmem σ).2 hσ), sum_eq_single_of_mem σ (mem_filter.2 ⟨mem_univ _, hσ⟩)]
      · rfl
      intro τ hτ hne
      obtain ⟨e, b, h⟩ := hvert v
      exact absurd (((mem_filter.1 hτ).2 (e, b) h).symm.trans (hσ (e, b) h)) hne
    · rw [filter_false_of_mem fun σ _ h => hσ ⟨σ, h⟩, sum_empty, triangleVertex,
        dif_neg fun ⟨σ, h⟩ => hσ ⟨σ, (hmem σ).1 h⟩]
  rw [weight, prod_congr rfl fun v _ => hM v, prod_univ_sum]
  simp only [mul_sum]
  refine sum_congr (Finset.ext fun p => ?_) fun p _ => by ring
  simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
  exact ⟨fun h e b => ((h (f e b) (e, b) rfl).symm),
    fun h v x hx => by rw [← hx, h]; rfl⟩

/-- **Connected graphs have effective classes**, of degree at least their number of edges. -/
theorem coeff_connectedEdges_eq_zero [Fintype S.sides] {β : ℤ × ℤ →₀ ℤ} {N k : ℕ}
    (h : β ∉ X.invariantCurveMonoid ∨ X.curveDegree β < k) :
    (connectedEdges (fun M => single (0 : ℤ × ℤ →₀ ℤ) (triangleVertex (X := X) M))
        (fun x : S.sides × Fin N => lineFlag S x.1 ((x.2 : ℕ) + 1))
        (fun x => single (((x.2 : ℕ) + 1) • curveClass (x.1 : X.InteriorSide))
          (lineWeight S x.1 ((x.2 : ℕ) + 1))) k).coeff β = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [coeff_connectedEdges_succ]
    refine sum_eq_zero fun a _ => sum_eq_zero fun d _ => if_neg fun hd => ?_
    rcases h with h | h
    · exact h (hd ▸ sum_mem fun e _ =>
        nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self _)) _)
    · refine h.not_ge ?_
      rw [← hd, map_sum]
      refine le_trans (by simp) (sum_le_sum fun (e : Fin (k + 1)) _ => (?_ : (1 : ℤ) ≤ _))
      rw [map_nsmul]
      exact nsmul_pos (X.curveDegree_pos _) (Nat.succ_ne_zero _)

/-- A power `2 g - 2` of the connected graphs with `k + 1` edges in a class. -/
theorem coeff_coeff_connectedEdges_succ [Fintype S.sides] (β : ℤ × ℤ →₀ ℤ) (N k g : ℕ) :
    ((connectedEdges (fun M => single (0 : ℤ × ℤ →₀ ℤ) (triangleVertex (X := X) M))
        (fun x : S.sides × Fin N => lineFlag S x.1 ((x.2 : ℕ) + 1))
        (fun x => single (((x.2 : ℕ) + 1) • curveClass (x.1 : X.InteriorSide))
          (lineWeight S x.1 ((x.2 : ℕ) + 1))) (k + 1)).coeff β).coeff (2 * (g : ℤ) - 2) =
      open Classical in
      ∑ a ∈ range (2 * (k + 1) + 1),
        ∑ q : GraphDatum S N g k a with IsGraphDatum β q, datumValue q := by
  classical
  rw [coeff_connectedEdges_succ, HahnSeries.coeff_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_filter, Fintype.sum_prod_type, HahnSeries.coeff_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [Fintype.sum_prod_type, IsGraphDatum]
  split_ifs with hd
  swap
  · rw [HahnSeries.coeff_zero]
    exact (sum_eq_zero fun f _ => sum_eq_zero fun p _ => sum_eq_zero fun γ _ =>
      if_neg fun h => hd h.2.2.1).symm
  rw [HahnSeries.coeff_sum, sum_filter]
  refine sum_congr rfl fun f _ => ?_
  by_cases hf : IsConnectedFrom f 0
  swap
  · rw [if_neg hf]
    exact (sum_eq_zero fun p _ => sum_eq_zero fun γ _ => if_neg fun h => hf h.1).symm
  rw [if_pos hf, HahnSeries.coeff_sum, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : ∀ e b, p (f e b) = (sideEnd ((d e).1 : X.InteriorSide) b).1
  swap
  · rw [if_neg hp]
    exact (sum_eq_zero fun γ _ => if_neg fun h => hp h.2.1).symm
  rw [if_pos hp]
  obtain ⟨hM, hcard⟩ := datumMarkings_spec (d := d) hf
  have hle : Fintype.card (Fin a) ≤ (k + 1) + 1 := by
    simpa using hf.card_le_succ
  have hq : ∀ n : ℕ, (invFactorial n : LaurentSeries EquivariantField) =
      HahnSeries.C ((n.factorial : EquivariantField)⁻¹) := fun n => by
    rw [invFactorial, show algebraMap ℚ (LaurentSeries EquivariantField) =
      HahnSeries.C.comp (algebraMap ℚ EquivariantField) from RingHom.ext_rat _ _,
      RingHom.comp_apply, map_inv₀, map_natCast]
  simp only [lineWeight, hq, ← map_prod, ← mul_assoc, ← map_mul]
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    coeff_prod_vertexSeries _ hM hcard hle, mul_sum, sum_filter, Fintype.card_fin]
  refine sum_congr rfl fun γ _ => ?_
  simp only [hd, hp, hf, true_and, implies_true, datumValue]
  split_ifs
  · push_cast
    rw [div_eq_mul_inv, mul_inv]
    ring
  · rfl

/-- The connected graphs with `k + 1` edges have only the powers `2 g - 2`. -/
theorem coeff_coeff_connectedEdges_succ_of_ne [Fintype S.sides] (β : ℤ × ℤ →₀ ℤ) (N k : ℕ) {m : ℤ}
    (hm : ∀ g : ℕ, m ≠ 2 * (g : ℤ) - 2) :
    ((connectedEdges (fun M => single (0 : ℤ × ℤ →₀ ℤ) (triangleVertex (X := X) M))
        (fun x : S.sides × Fin N => lineFlag S x.1 ((x.2 : ℕ) + 1))
        (fun x => single (((x.2 : ℕ) + 1) • curveClass (x.1 : X.InteriorSide))
          (lineWeight S x.1 ((x.2 : ℕ) + 1))) (k + 1)).coeff β).coeff m = 0 := by
  classical
  rw [coeff_connectedEdges_succ, HahnSeries.coeff_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [HahnSeries.coeff_sum]
  refine sum_eq_zero fun d _ => ?_
  split_ifs
  swap
  · rw [HahnSeries.coeff_zero]
  simp only [HahnSeries.coeff_sum, invFactorial, lineWeight, ← map_prod]
  refine sum_eq_zero fun f hf => sum_eq_zero fun p _ => ?_
  obtain ⟨hM, hcard⟩ := datumMarkings_spec (d := d) (mem_filter.1 hf).2
  rw [show algebraMap ℚ (LaurentSeries EquivariantField) =
      HahnSeries.C.comp (algebraMap ℚ EquivariantField) from RingHom.ext_rat _ _]
  simp only [RingHom.comp_apply, ← mul_assoc, ← map_mul]
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, coeff_prod_vertexSeries_of_ne _ hM hcard
    (by simpa using (mem_filter.1 hf).2.card_le_succ) hm, smul_zero]

/-- **The sum over the graphs of a class as the sum over the data and the directions.** -/
theorem graphNumber_eq_sum [Fintype S.sides] (g : ℕ) (β : ℤ × ℤ →₀ ℤ) {N E : ℕ}
    (hN : (X.curveDegree β).toNat ≤ N) (hE : (X.curveDegree β).toNat ≤ E) :
    X.graphNumber g β =
      open Classical in
      ∑ k : Fin E, ∑ a : Fin (2 * ((k : ℕ) + 1) + 1),
        ∑ q : {q : GraphDatum S N g k a // IsGraphDatum β q},
          ∑ o : Fin ((k : ℕ) + 1) → Bool, (datumGraph q.1 q.2 o).number := by
  classical
  let J := Σ k : Fin E, Σ a : Fin (2 * ((k : ℕ) + 1) + 1),
    {q : GraphDatum S N g k a // IsGraphDatum β q} × (Fin ((k : ℕ) + 1) → Bool)
  let Φ : J → {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β} := fun x =>
    ⟨datumGraph x.2.2.1.1 x.2.2.1.2 x.2.2.2, totalGenus_and_curveClass_datumGraph _ _⟩
  have hbij : Function.Bijective Φ := by
    constructor
    · rintro ⟨⟨k, hk⟩, ⟨a, ha⟩, ⟨⟨d, f, p, γ⟩, hq⟩, o⟩ ⟨⟨k', hk'⟩, ⟨a', ha'⟩, ⟨⟨d', f', p', γ'⟩, hq'⟩, o'⟩ h
      have h := congrArg Subtype.val h
      simp only [Φ, datumGraph, LocalizationGraph.mk.injEq, Nat.add_right_cancel_iff] at h
      obtain ⟨rfl, rfl, rfl, hγ, hv, hax, hdeg⟩ := h
      simp only [heq_eq_eq, funext_iff] at hγ hv hax hdeg
      have hγ : γ = γ' := funext fun v => Fin.ext (hγ v)
      have hdo : ∀ e, d e = d' e ∧ o e = o' e := fun e => by
        have h1 : sideEnd ((d e).1 : X.InteriorSide) (false ^^ o e) =
            sideEnd ((d' e).1 : X.InteriorSide) (false ^^ o' e) :=
          Prod.ext (by rw [← hq.2.1, ← hq'.2.1]; exact congrArg p (hv e false)) (hax e false)
        have h2 := sideEnd_injective S (a₁ := ((d e).1, false ^^ o e))
          (a₂ := ((d' e).1, false ^^ o' e)) h1
        refine ⟨Prod.ext (congrArg Prod.fst h2 :) (Fin.ext ?_), by simpa using congrArg Prod.snd h2⟩
        have := hdeg e
        omega
      obtain rfl : d = d' := funext fun e => (hdo e).1
      obtain rfl : o = o' := funext fun e => (hdo e).2
      obtain rfl : f = f' := funext₂ fun e b => by simpa using hv e (b ^^ o e)
      subst hγ
      rfl
    · rintro ⟨⟨V, n, pl, ge, ev, ea, deg, hpos, hadj, hconn, hex, hn⟩, hg, hβ⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      set side : Fin (k + 1) → X.InteriorSide := fun e =>
        ⟨((pl (ev e false), ea e false), (pl (ev e true), ea e true)), hadj e⟩ with hside
      let o : Fin (k + 1) → Bool := fun e => decide (side e ∉ S.sides)
      let ch : Fin (k + 1) → S.sides := fun e =>
        if he : side e ∈ S.sides then ⟨side e, he⟩
        else ⟨(side e).swap, by
          by_contra hs
          exact he ((S.mem_iff_swap_notMem _).2 hs)⟩
      have hch : ∀ e b, sideEnd (ch e : X.InteriorSide) b =
          (pl (ev e (b ^^ o e)), ea e (b ^^ o e)) := by
        intro e b
        by_cases he : side e ∈ S.sides
        · rw [show o e = false by simp [o, he], show ch e = ⟨side e, he⟩ from dif_pos he]
          cases b <;> rfl
        · rw [show o e = true by simp [o, he], show ch e = ⟨(side e).swap, _⟩ from dif_neg he]
          cases b <;> rfl
      have hclass : ∑ e, deg e • curveClass (ch e : X.InteriorSide) = β := by
        rw [← hβ]
        refine sum_congr rfl fun e _ => congrArg (deg e • ·) ?_
        by_cases he : side e ∈ S.sides
        · simp [ch, he]; rfl
        · simp only [ch, dif_neg he, X.curveClass_swap (side e)]
          rfl
      have hdeg : ∑ e, deg e ≤ (X.curveDegree β).toNat := by
        have : ∑ e, (deg e : ℤ) ≤ X.curveDegree β := by
          rw [← hclass, map_sum]
          refine sum_le_sum fun e _ => ?_
          rw [map_nsmul, nsmul_eq_mul]
          exact le_mul_of_one_le_right (by positivity) (X.curveDegree_pos _)
        rw [← Nat.cast_sum] at this
        omega
      have hk : k + 1 ≤ ∑ e, deg e := by
        simpa using card_nsmul_le_sum univ deg 1 fun e _ => hpos e
      have hd : ∀ e, deg e - 1 < N := fun e => by
        have := single_le_sum (fun e _ => Nat.zero_le (deg e)) (mem_univ e)
        have := hpos e
        omega
      let f : Fin (k + 1) → Bool → Fin V := fun e b => ev e (b ^^ o e)
      have hf : IsConnectedFrom f 0 :=
        (isConnectedFrom_xor ev o 0).2 ((isConnectedFrom_iff ev 0).2 ⟨hconn, hex⟩)
      have hV : V ≤ k + 2 := by simpa using hf.card_le_succ
      change (∑ v, ge v) + (k + 1) + 1 - V = g at hg
      have hge : ∀ v, ge v < g + 1 := fun v => by
        have := single_le_sum (fun v _ => Nat.zero_le (ge v)) (mem_univ v)
        omega
      refine ⟨⟨⟨k, by omega⟩, ⟨V, by dsimp only; omega⟩,
        ⟨(fun e => (ch e, ⟨deg e - 1, hd e⟩), f, pl, fun v => ⟨ge v, hge v⟩),
          hf, fun e b => by simp [f, hch], ?_, ?_⟩, o⟩, ?_⟩
      · exact (sum_congr rfl fun e _ => by simp [Nat.sub_add_cancel (hpos e)]).trans hclass
      · dsimp only
        omega
      · refine Subtype.ext ?_
        simp only [Φ, datumGraph, LocalizationGraph.mk.injEq, heq_eq_eq, true_and]
        refine ⟨?_, funext₂ fun e b => ?_, funext fun e => ?_⟩
        · exact funext₂ fun e b => by simp [f]
        · simp [hch]
        · exact Nat.sub_add_cancel (hpos e)
  rw [graphNumber, ← finsum_eq_of_bijective Φ hbij (fun _ => rfl), finsum_eq_sum_of_fintype,
    Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun k => ?_
  rw [Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun a => ?_
  exact Fintype.sum_prod_type _

/-- **The translation**: the connected series of a class is the sum of the connected graphs over
the chosen sides in the class, with any bounds `N` on the degrees and `E` on the edges from the
degree of the class on. -/
theorem sum_coeff_connectedEdges_eq_connectedSeries (S : X.SourceChoice) [Fintype S.sides]
    {β : ℤ × ℤ →₀ ℤ} (hβ : β ≠ 0) {N E : ℕ} (hN : (X.curveDegree β).toNat ≤ N)
    (hE : (X.curveDegree β).toNat ≤ E) :
    ∑ k ∈ range (E + 1),
        (connectedEdges (fun M => single (0 : ℤ × ℤ →₀ ℤ) (triangleVertex (X := X) M))
          (fun x : S.sides × Fin N => lineFlag S x.1 ((x.2 : ℕ) + 1))
          (fun x => single (((x.2 : ℕ) + 1) • curveClass (x.1 : X.InteriorSide))
            (lineWeight S x.1 ((x.2 : ℕ) + 1))) k).coeff β =
      X.connectedSeries β := by
  classical
  rw [sum_range_succ', show ∀ φ val (ε : S.sides × Fin N →
      AddMonoidAlgebra (LaurentSeries EquivariantField) (ℤ × ℤ →₀ ℤ)),
      (connectedEdges (B := Bool) (A := Fin X.numTriangles × (Fin 3 × ℕ)) φ val ε 0).coeff β = 0
    from fun _ _ _ => rfl, add_zero]
  ext m
  rw [HahnSeries.coeff_sum]
  by_cases hm : ∃ g : ℕ, m = 2 * (g : ℤ) - 2
  · obtain ⟨g, rfl⟩ := hm
    rw [coeff_connectedSeries _ hβ, graphNumber_eq_sum (S := S) g β hN hE, mul_sum,
      ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_congr _ _ fun k => ?_
    rw [coeff_coeff_connectedEdges_succ, mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [mul_sum, Finset.sum_subtype (univ.filter _) (p := IsGraphDatum β) fun q => by simp]
    exact Fintype.sum_congr _ _ fun q => sum_number_datumGraph q.2
  · push Not at hm
    rw [connectedSeries, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe,
      sum_eq_zero fun k _ => coeff_coeff_connectedEdges_succ_of_ne (S := S) β N k hm]
    split_ifs with hneg
    · rfl
    · rw [PowerSeries.coeff_mk, if_neg]
      rintro ⟨⟨j, hj⟩, -⟩
      exact hm j (by omega)

end GromovWitten.ToricTriangulation
