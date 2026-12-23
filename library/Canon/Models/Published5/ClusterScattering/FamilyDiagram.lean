import Canon.Models.Published5.ClusterScattering.DiagramFamily
import Canon.Models.Published5.ClusterScattering.OrderFactor

/-!
# The scattering diagram of a family of wall functions

Every family of wall functions is the family of a scattering diagram.  The diagram has one wall for
each order `N` and each of the cones into which the covectors of this order divide a hyperplane,
with the factor of order `N` of the wall function.
-/

open Filter Topology Cluster

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k]

open Classical in
/-- The covectors of `S` with the signs for which they are not negative at `x`. -/
noncomputable def covectorsAt (S : Finset (ι → ℤ)) (x : ι → ℝ) : Finset (ι → ℤ) :=
  S.image fun a => if 0 ≤ intPairing a x then a else -a

/-- The pairing is odd in the covector. -/
theorem intPairing_neg_left (a : ι → ℤ) (x : ι → ℝ) : intPairing (-a) x = -intPairing a x := by
  simp [intPairing, dotProduct, Finset.sum_neg_distrib]

/-- They are not negative at `x`. -/
theorem nonneg_of_mem_covectorsAt {S : Finset (ι → ℤ)} {x : ι → ℝ} :
    ∀ a ∈ covectorsAt S x, 0 ≤ intPairing a x := by
  intro a ha
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
  split_ifs with h
  · exact h
  · rw [intPairing_neg_left]
    linarith

namespace WallFamily

variable (F : WallFamily B k)

/-- The covectors that divide the hyperplane `n ^⊥` to the order `N`. -/
noncomputable def covectors {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) (N : ℕ) : Finset (ι → ℤ) :=
  (F.finite_cones n hn N).choose

/-- The wall of order `N` of a family at a general point `x` of the hyperplane `n ^⊥`. -/
noncomputable def wallAt {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {N : ℕ} (hN : 0 < N) {x : ι → ℝ}
    (hx : x ∈ wallHyperplane n) (hg : IsGeneral x) : Wall B k where
  support := wallHyperplane n ∩ ⋂ a ∈ covectorsAt (F.covectors hn N) x, intPairing a ⁻¹' Set.Ici 0
  normal := n
  series := orderFactor (F.series n x) N
  skew := F.skew
  injective := F.injective
  normal_primitive := hn
  series_constantCoeff := constantCoeff_orderFactor (F.series_constantCoeff n x) hN
  support_polyhedral := ⟨_, rfl⟩
  support_dim := by
    have hn0 : n ≠ 0 := fun h => one_ne_zero (hn.symm.trans
      (Finset.gcd_eq_zero_iff.2 fun j _ => DFunLike.congr_fun h j))
    have hspan : Submodule.span ℝ (wallHyperplane n ∩
        ⋂ a ∈ covectorsAt (F.covectors hn N) x, intPairing a ⁻¹' Set.Ici 0) = wallSubspace n := by
      refine le_antisymm (Submodule.span_le.2 Set.inter_subset_left) (wallSubspace_le_span
        ⟨hx, Set.mem_iInter₂.2 nonneg_of_mem_covectorsAt⟩ hx ?_)
      filter_upwards [hg.eventually_nonneg hn0 hx nonneg_of_mem_covectorsAt] with y hy hyn
      exact ⟨hyn, Set.mem_iInter₂.2 (hy hyn)⟩
    rw [hspan]
    exact finrank_wallSubspace hn0

variable {F} {n : ex →₀ ℕ} {hn : Finset.univ.gcd n = 1} {N : ℕ} {hN : 0 < N}

/-- The wall depends only on the signs of the covectors at the point. -/
theorem wallAt_congr {x y : ι → ℝ} {hx : x ∈ wallHyperplane n} {hgx : IsGeneral x}
    {hy : y ∈ wallHyperplane n} {hgy : IsGeneral y}
    (h : ∀ a ∈ F.covectors hn N, 0 ≤ intPairing a x ↔ 0 ≤ intPairing a y) :
    F.wallAt hn hN hx hgx = F.wallAt hn hN hy hgy := by
  have h1 : covectorsAt (F.covectors hn N) x = covectorsAt (F.covectors hn N) y :=
    Finset.image_congr fun a ha => if_congr (h a ha) rfl rfl
  have h2 : orderFactor (F.series n x) N = orderFactor (F.series n y) N :=
    orderFactor_congr ((F.finite_cones n hn N).choose_spec x hx y hy hgx hgy h)
  unfold wallAt
  congr 1
  rw [h1]

/-- Two general points of the same cone have the same wall. -/
theorem wallAt_eq_of_mem {x y : ι → ℝ} {hx : x ∈ wallHyperplane n} {hgx : IsGeneral x}
    {hy : y ∈ wallHyperplane n} {hgy : IsGeneral y} (h : y ∈ (F.wallAt hn hN hx hgx).support) :
    F.wallAt hn hN hx hgx = F.wallAt hn hN hy hgy := by
  have hn0 : n ≠ 0 := fun h => one_ne_zero (hn.symm.trans
    (Finset.gcd_eq_zero_iff.2 fun j _ => DFunLike.congr_fun h j))
  refine wallAt_congr fun a ha => ?_
  have h1 : 0 ≤ intPairing (if 0 ≤ intPairing a x then a else -a) y :=
    Set.mem_iInter₂.1 h.2 _ (Finset.mem_image_of_mem _ ha)
  split_ifs at h1 with h2
  · exact iff_of_true h2 h1
  · rw [intPairing_neg_left] at h1
    refine iff_of_false h2 fun h3 => h2 ?_
    have h4 : intPairing a y = 0 := by linarith
    rcases eq_or_ne a 0 with rfl | h0
    · exact (intPairing_zero_left x).ge
    · exact ((Set.ext_iff.1 (isGeneral_iff.1 hgy _ a (wallNormal_ne_zero hn0) h0 hy h4) x).1 hx).ge

/-- There are finitely many walls of each order in each hyperplane. -/
theorem finite_setOf_wallAt (F : WallFamily B k) (hn : Finset.univ.gcd n = 1) (hN : 0 < N) :
    {W : Wall B k | ∃ x hx hg, W = F.wallAt hn hN (x := x) hx hg}.Finite := by
  classical
  let f : {x : ι → ℝ // x ∈ wallHyperplane n ∧ IsGeneral x} → Wall B k :=
    fun x => F.wallAt hn hN x.2.1 x.2.2
  let g : {x : ι → ℝ // x ∈ wallHyperplane n ∧ IsGeneral x} → Finset (ι → ℤ) :=
    fun x => (F.covectors hn N).filter fun a => 0 ≤ intPairing a x
  rcases isEmpty_or_nonempty (Wall B k) with h | h
  · exact Set.toFinite _
  obtain ⟨e, he⟩ := (Function.factorsThrough_iff f (f := g)).1 fun x y hxy =>
    wallAt_congr fun a ha => by simpa [g, ha] using Finset.ext_iff.1 hxy a
  refine (((F.covectors hn N).powerset.finite_toSet).image e).subset ?_
  rintro _ ⟨x, hx, hg, rfl⟩
  exact ⟨g ⟨x, hx, hg⟩, Finset.mem_powerset.2 (Finset.filter_subset _ _),
    (congrFun he ⟨x, hx, hg⟩).symm⟩

/-- The scattering diagram of a family of wall functions. -/
noncomputable def diagram (F : WallFamily B k) : ScatteringDiagram B k where
  walls := {W | ∃ (n : ex →₀ ℕ) (hn : Finset.univ.gcd n = 1) (N : ℕ) (hN : 0 < N),
    W ∈ {W : Wall B k | ∃ x hx hg, W = F.wallAt hn hN (x := x) hx hg}}
  finite_nontrivialAt M := by
    have hfin : (⋃ n ∈ {n : ex →₀ ℕ | n.degree ≤ M}, ⋃ N ∈ Set.Iic M,
        ⋃ (hn : Finset.univ.gcd n = 1) (hN : 0 < N),
          {W : Wall B k | ∃ x hx hg, W = F.wallAt hn hN (x := x) hx hg}).Finite :=
      (Finsupp.finite_of_degree_le M).biUnion fun n _ => (Set.finite_Iic M).biUnion fun N _ =>
        Set.finite_iUnion fun hn => Set.finite_iUnion fun hN => F.finite_setOf_wallAt hn hN
    refine hfin.subset ?_
    rintro W ⟨⟨n, hn, N, hN, x, hx, hg, rfl⟩, j, hj, hjM, hne⟩
    have hn1 : 0 < n.degree := Nat.pos_of_ne_zero fun h => one_ne_zero (hn.symm.trans
      (Finset.gcd_eq_zero_iff.2 fun i _ =>
        DFunLike.congr_fun ((Finsupp.degree_eq_zero_iff n).1 h) i))
    have hNj : N ≤ j := le_of_not_gt fun h =>
      hne (coeff_orderFactor_of_lt (F.series_constantCoeff n x) hj h)
    simp only [Set.mem_iUnion]
    exact ⟨n, (Nat.le_mul_of_pos_left _ hj).trans hjM, N,
      hNj.trans ((Nat.le_mul_of_pos_right _ hn1).trans hjM), hn, hN, x, hx, hg, rfl⟩

/-- At the general points the functions of this diagram are those of the family. -/
theorem diagramSeries_diagram (F : WallFamily B k) (hn : Finset.univ.gcd n = 1) {x : ι → ℝ}
    (hx : x ∈ wallHyperplane n) (hg : IsGeneral x) :
    diagramSeries F.diagram n x = F.series n x := by
  have hf := F.series_constantCoeff n x
  let W : ℕ → Wall B k := fun i => F.wallAt hn i.succ_pos hx hg
  have hW : ∀ i, (W i).series = orderFactor (F.series n x) (i + 1) := fun _ => rfl
  ext j
  rw [coeff_diagramSeries_of_subset F.diagram n x (S := W '' Finset.range j)
    ((Finset.range j).finite_toSet.image W), finprod_mem_image', finprod_mem_coe_finset]
  · rw [Finset.prod_congr rfl fun i _ => hW i, prod_orderFactor hf, Polynomial.coeff_coe,
      PowerSeries.coeff_trunc, if_pos j.lt_succ_self]
  · have key : ∀ i i' : ℕ, i < i' → orderFactor (F.series n x) (i + 1) ≠ 1 → W i ≠ W i' := by
      intro i i' hi h1 hWi
      refine h1 (orderFactor_eq_one hf i.succ_pos ?_)
      rw [← coeff_orderFactor_self hf i.succ_pos, ← hW, hWi, hW,
        coeff_orderFactor_of_lt hf i.succ_pos (Nat.succ_lt_succ hi)]
    intro i hi i' hi' hii
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd hii (key i i' h hi.2)
    · exact h
    · exact absurd hii.symm (key i' i h hi'.2)
  · rintro _ ⟨⟨n', hn', N, hN, y, hy, hgy, rfl⟩, ⟨i, hi, hij, hne⟩, rfl, hmem⟩
    have hNi : N ≤ i := le_of_not_gt fun h =>
      hne (coeff_orderFactor_of_lt (F.series_constantCoeff n' y) hi h)
    have hij' : i ≤ j := Nat.le_of_mul_le_mul_right hij (Nat.pos_of_ne_zero fun h => one_ne_zero
      (hn'.symm.trans (Finset.gcd_eq_zero_iff.2 fun l _ =>
        DFunLike.congr_fun ((Finsupp.degree_eq_zero_iff n').1 h) l)))
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact ⟨N, Finset.mem_coe.2 (Finset.mem_range.2 (hNi.trans hij')), (wallAt_eq_of_mem hmem).symm⟩
  · rintro _ ⟨i, -, rfl⟩
    exact ⟨⟨n, hn, i + 1, i.succ_pos, x, hx, hg, rfl⟩, rfl, hx,
      Set.mem_iInter₂.2 nonneg_of_mem_covectorsAt⟩

end WallFamily

end Published5.Scattering
