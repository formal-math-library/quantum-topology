import Canon.Models.Published5.ClusterScattering.ParallelWalls
import Mathlib.Algebra.BigOperators.Finprod

open Filter Topology Cluster

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k]

/-- The walls of a scattering diagram that are non-trivial to the order `N`, have the normal `n` and
contain the point `x`. -/
def wallsAt (𝔇 : ScatteringDiagram B k) (N : ℕ) (n : ex →₀ ℕ) (x : ι → ℝ) : Set (Wall B k) :=
  {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N ∧ W.normal = n ∧ x ∈ W.support}

/-- There are finitely many of them. -/
theorem finite_wallsAt (𝔇 : ScatteringDiagram B k) (N : ℕ) (n : ex →₀ ℕ) (x : ι → ℝ) :
    (wallsAt 𝔇 N n x).Finite :=
  (𝔇.finite_nontrivialAt N).subset fun _ hW => ⟨hW.1, hW.2.1⟩

/-- The product of the functions of all walls of a scattering diagram that have the normal `n` and
contain the point `x`. -/
noncomputable def diagramSeries (𝔇 : ScatteringDiagram B k) (n : ex →₀ ℕ) (x : ι → ℝ) :
    PowerSeries k :=
  PowerSeries.mk fun j => PowerSeries.coeff j (∏ᶠ W ∈ wallsAt 𝔇 (j * n.degree) n x, W.series)

/-- The coefficient of `X ^ j` may be computed from any finite set of walls with the normal `n`
through `x` that contains those that are non-trivial to the order of `j • n`. -/
theorem coeff_diagramSeries_of_subset (𝔇 : ScatteringDiagram B k) (n : ex →₀ ℕ) (x : ι → ℝ) {j : ℕ}
    {S : Set (Wall B k)} (hS : S.Finite) (h : wallsAt 𝔇 (j * n.degree) n x ⊆ S)
    (h' : ∀ W ∈ S, W ∈ 𝔇.walls ∧ W.normal = n ∧ x ∈ W.support) :
    PowerSeries.coeff j (diagramSeries 𝔇 n x) = PowerSeries.coeff j (∏ᶠ W ∈ S, W.series) := by
  rw [diagramSeries, PowerSeries.coeff_mk]
  have hrest : PowerSeries.X ^ (j + 1) ∣
      (∏ᶠ W ∈ S \ wallsAt 𝔇 (j * n.degree) n x, W.series) - 1 := by
    refine finprod_mem_induction (fun f : PowerSeries k => PowerSeries.X ^ (j + 1) ∣ f - 1)
      (by simp) (fun f g => X_pow_dvd_mul_sub_one) fun W hW => ?_
    obtain ⟨hW𝔇, hn, hx⟩ := h' W hW.1
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, W.series_constantCoeff, if_pos rfl,
        sub_self]
    · rw [if_neg hi0.ne', sub_zero]
      by_contra hne
      refine hW.2 ⟨hW𝔇, ⟨i, hi0, ?_, hne⟩, hn, hx⟩
      rw [hn]
      exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 hi)
  rw [← finprod_mem_mul_sdiff h hS]
  set f := ∏ᶠ W ∈ wallsAt 𝔇 (j * n.degree) n x, W.series
  set g := ∏ᶠ W ∈ S \ wallsAt 𝔇 (j * n.degree) n x, W.series
  have h1 := PowerSeries.X_pow_dvd_iff.1 (Dvd.dvd.mul_left hrest f) j j.lt_succ_self
  rw [mul_sub, mul_one, map_sub, sub_eq_zero] at h1
  exact h1.symm

/-- The coefficients up to the order `N` may be computed from the walls that are non-trivial to this
order. -/
theorem coeff_diagramSeries (𝔇 : ScatteringDiagram B k) (n : ex →₀ ℕ) (x : ι → ℝ) {N j : ℕ}
    (hj : j * n.degree ≤ N) : PowerSeries.coeff j (diagramSeries 𝔇 n x) =
      PowerSeries.coeff j (∏ᶠ W ∈ wallsAt 𝔇 N n x, W.series) := by
  refine coeff_diagramSeries_of_subset 𝔇 n x (finite_wallsAt 𝔇 N n x) ?_ fun W hW =>
    ⟨hW.1, hW.2.2⟩
  rintro W ⟨hW, ⟨i, hi, hiN, hne⟩, hn, hx⟩
  exact ⟨hW, ⟨i, hi, hiN.trans hj, hne⟩, hn, hx⟩

/-- When finitely many walls have the normal `n` and contain `x`, the function of the diagram at `x`
is the product of their functions. -/
theorem diagramSeries_eq_prod (𝔇 : ScatteringDiagram B k) (n : ex →₀ ℕ) (x : ι → ℝ)
    (S : Finset (Wall B k)) (hS : ∀ W, W ∈ S ↔ W ∈ 𝔇.walls ∧ W.normal = n ∧ x ∈ W.support) :
    diagramSeries 𝔇 n x = ∏ W ∈ S, W.series := by
  ext j
  rw [coeff_diagramSeries_of_subset 𝔇 n x S.finite_toSet
    (fun W hW => (hS W).2 ⟨hW.1, hW.2.2⟩) fun W hW => (hS W).1 hW, finprod_mem_coe_finset]

/-- To each order the function of a scattering diagram is constant on the cones of finitely many
integral covectors. -/
theorem exists_coeff_diagramSeries_eq (𝔇 : ScatteringDiagram B k) (n : ex →₀ ℕ) (N : ℕ) :
    ∃ S : Finset (ι → ℤ), ∀ x ∈ wallHyperplane n, ∀ y ∈ wallHyperplane n,
      (∀ a ∈ S, 0 ≤ intPairing a x ↔ 0 ≤ intPairing a y) → ∀ j ≤ N,
        PowerSeries.coeff j (diagramSeries 𝔇 n x) = PowerSeries.coeff j (diagramSeries 𝔇 n y) := by
  classical
  choose S hS using fun W : Wall B k => W.support_polyhedral
  refine ⟨(𝔇.finite_nontrivialAt (N * n.degree)).toFinset.biUnion S, fun x hx y hy h j hj => ?_⟩
  have hW : wallsAt 𝔇 (N * n.degree) n x = wallsAt 𝔇 (N * n.degree) n y := by
    ext W
    refine and_congr_right fun hW => and_congr_right fun hN => and_congr_right fun hn => ?_
    rw [hS W, hn]
    simp only [Set.mem_inter_iff, Set.mem_iInter, hx, hy, true_and]
    refine forall₂_congr fun a ha => h a (Finset.mem_biUnion.2 ⟨W, ?_, ha⟩)
    exact (𝔇.finite_nontrivialAt _).mem_toFinset.2 ⟨hW, hN⟩
  rw [coeff_diagramSeries 𝔇 n x (Nat.mul_le_mul_right _ hj),
    coeff_diagramSeries 𝔇 n y (Nat.mul_le_mul_right _ hj), hW]

/-- The family of wall functions of a scattering diagram. -/
noncomputable def diagramFamily (hB : ∀ i j : ex, B i j = -B j i)
    (hI : Function.Injective B.mulVec) (𝔇 : ScatteringDiagram B k) : WallFamily B k where
  series := diagramSeries 𝔇
  skew := hB
  injective := hI
  series_constantCoeff n x := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_diagramSeries 𝔇 n x (N := 0) (by simp), PowerSeries.coeff_zero_eq_constantCoeff_apply]
    refine finprod_mem_induction (fun f : PowerSeries k => PowerSeries.constantCoeff f = 1)
      (map_one _) (fun f g hf hg => by rw [map_mul, hf, hg, one_mul]) fun W _ =>
        W.series_constantCoeff
  finite_cones n _ N :=
    (exists_coeff_diagramSeries_eq 𝔇 n N).imp fun _ h x hx y hy _ _ => h x hx y hy

/-- A list that is ordered by time begins with its elements of the smallest time. -/
theorem filter_append_filter {α : Type*} {l : List (ℝ × α)}
    (hl : l.Pairwise fun a b => a.1 ≤ b.1) {t : ℝ} (ht : ∀ a ∈ l, t ≤ a.1) :
    l.filter (fun a => a.1 = t) ++ l.filter (fun a => a.1 ≠ t) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    rcases (ht a List.mem_cons_self).eq_or_lt with h | h
    · rw [List.filter_cons_of_pos (by simpa using h.symm),
        List.filter_cons_of_neg (by simpa using h.symm),
        List.cons_append, ih h2 fun b hb => ht b (List.mem_cons_of_mem a hb)]
    · have h3 : l.filter (fun a => a.1 = t) = [] :=
        List.filter_eq_nil_iff.2 fun b hb => by simpa using (h.trans_le (h1 b hb)).ne'
      have h4 : l.filter (fun a => a.1 ≠ t) = l :=
        List.filter_eq_self.2 fun b hb => by simpa using (h.trans_le (h1 b hb)).ne'
      rw [List.filter_cons_of_neg (by simpa using h.ne'),
        List.filter_cons_of_pos (by simpa using h.ne'),
        h3, h4, List.nil_append]

variable [DecidableEq ι]

/-- The path-ordered product of two lists, one after the other. -/
theorem pathOrderedProduct_append (q : kˣ) (γ : ℝ → ι → ℝ) (l l' : List (ℝ × Wall B k)) :
    pathOrderedProduct q γ (l ++ l') =
      crossingComp B (pathOrderedProduct q γ l') (pathOrderedProduct q γ l) := by
  induction l with
  | nil => rw [List.nil_append, pathOrderedProduct_nil, crossingComp_one_right]
  | cons a l ih => rw [List.cons_append, pathOrderedProduct_cons, pathOrderedProduct_cons, ih,
      crossingComp_assoc]

/-- The path-ordered product of a scattering diagram and that of its family of wall functions agree
to each order: the induction over the times of the crossings. -/
theorem agreeTo_pathOrderedProduct_aux (hB : ∀ i j : ex, B i j = -B j i)
    (hI : Function.Injective B.mulVec) (𝔇 : ScatteringDiagram B k) (q : kˣ) (N : ℕ)
    {γ : ℝ → ι → ℝ} (L : List (ℝ × Wall B k)) : ∀ l : List (ℝ × Wall B k),
    L.Pairwise (fun a b => a.1 < b.1) →
    (∀ b ∈ L, IsGeneral (γ b.1) ∧ ∃ n hn, γ b.1 ∈ wallHyperplane n ∧
      b.2 = (diagramFamily hB hI 𝔇).wall n hn (γ b.1)) →
    l.Nodup → l.Pairwise (fun a b => a.1 ≤ b.1) →
    (∀ a : ℝ × Wall B k, a ∈ l ↔ (∃ b ∈ L, b.1 = a.1) ∧ a.2 ∈ 𝔇.walls ∧ a.2.NontrivialAt N ∧
      γ a.1 ∈ a.2.support) →
    AgreeTo N (pathOrderedProduct q γ l) (pathOrderedProduct q γ L) := by
  classical
  induction L with
  | nil =>
    intro l _ _ _ _ hmem
    have hl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
      obtain ⟨⟨b, hb, -⟩, -⟩ := (hmem a).1 ha
      exact List.not_mem_nil hb
    rw [hl]
    exact AgreeTo.refl N _
  | cons b L ih =>
    intro l hL hF hnd hl hmem
    obtain ⟨hlt, hL'⟩ := List.pairwise_cons.1 hL
    have hle : ∀ a ∈ l, b.1 ≤ a.1 := fun a ha => by
      obtain ⟨⟨c, hc, hca⟩, -⟩ := (hmem a).1 ha
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hca.le
      · exact (hca ▸ hlt c hc).le
    rw [← filter_append_filter hl hle, pathOrderedProduct_append, pathOrderedProduct_cons]
    refine AgreeTo.crossingComp (ih _ hL' (fun c hc => hF c (List.mem_cons_of_mem b hc))
      (hnd.filter _) (hl.filter _) fun a => ?_) ?_
    · rw [List.mem_filter, hmem]
      constructor
      · rintro ⟨⟨⟨c, hc, hca⟩, h⟩, hne⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd hca.symm (by simpa using hne)
        · exact ⟨⟨c, hc, hca⟩, h⟩
      · rintro ⟨⟨c, hc, hca⟩, h⟩
        exact ⟨⟨⟨c, List.mem_cons_of_mem b hc, hca⟩, h⟩, by simpa using (hca ▸ hlt c hc).ne'⟩
    · obtain ⟨hgen, n, hn, hx, hb⟩ := hF b List.mem_cons_self
      set l₁ := l.filter (fun a => a.1 = b.1) with hl₁
      have hmem₁ : ∀ a, a ∈ l₁ ↔ a.1 = b.1 ∧ a.2 ∈ wallsAt 𝔇 N n (γ b.1) := by
        intro a
        rw [hl₁, List.mem_filter, hmem]
        constructor
        · rintro ⟨⟨-, hW, hN, hs⟩, hab⟩
          replace hab : a.1 = b.1 := by simpa using hab
          rw [hab] at hs
          exact ⟨hab, hW, hN, hgen.eq_of_mem a.2.normal_primitive hn
            (support_subset_wallHyperplane _ hs) hx, hs⟩
        · rintro ⟨hab, hW, hN, -, hs⟩
          exact ⟨⟨⟨b, List.mem_cons_self, hab.symm⟩, hW, hN, hab ▸ hs⟩, by simpa using hab⟩
      have hprod : (l₁.map fun a => a.2.series).prod =
          ∏ᶠ W ∈ wallsAt 𝔇 N n (γ b.1), W.series := by
        have hnd₁ : (l₁.map Prod.snd).Nodup := (hnd.filter _).map_on fun a ha a' ha' h =>
          Prod.ext (((hmem₁ a).1 ha).1.trans ((hmem₁ a').1 ha').1.symm) h
        have hset : wallsAt 𝔇 N n (γ b.1) = ((l₁.map Prod.snd).toFinset : Set (Wall B k)) := by
          ext W
          simp only [List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq]
          constructor
          · exact fun hW => ⟨(b.1, W), (hmem₁ _).2 ⟨rfl, hW⟩, rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ((hmem₁ a).1 ha).2
        rw [hset, finprod_mem_coe_finset,
          List.prod_toFinset (fun W : Wall B k => W.series) hnd₁, List.map_map]
        rfl
      have hc : PowerSeries.constantCoeff (l₁.map fun a => a.2.series).prod = 1 := by
        rw [map_list_prod]
        refine List.prod_eq_one fun c hc => ?_
        simp only [List.map_map, List.mem_map, Function.comp_apply] at hc
        obtain ⟨a, -, rfl⟩ := hc
        exact a.2.series_constantCoeff
      rw [pathOrderedProduct_of_parallel q γ b.1 (W := hyperplaneWall hB hI n hn _ hc) l₁
        (fun a ha => ⟨((hmem₁ a).1 ha).1, ((hmem₁ a).1 ha).2.2.2.1⟩) rfl, hb]
      refine agreeTo_crossing (ι := ι) (W := hyperplaneWall hB hI n hn _ hc)
        (W' := (diagramFamily hB hI 𝔇).wall n hn (γ b.1)) rfl (fun j hj => ?_) q _
      change PowerSeries.coeff j (l₁.map fun a => a.2.series).prod =
        PowerSeries.coeff j (diagramSeries 𝔇 n (γ b.1))
      rw [hprod, coeff_diagramSeries 𝔇 n _ hj]

/-- Along a generic path, the path-ordered product of a scattering diagram and that of its family of
wall functions agree to each order. -/
theorem agreeTo_pathOrderedProduct (hB : ∀ i j : ex, B i j = -B j i)
    (hI : Function.Injective B.mulVec) (𝔇 : ScatteringDiagram B k) (q : kˣ) {N : ℕ}
    {γ : ℝ → ι → ℝ} (hγ : IsGenericPath (rationalHyperplanes ι) γ) {l L : List (ℝ × Wall B k)}
    (hl : 𝔇.IsCrossingList γ N l) (hL : (diagramFamily hB hI 𝔇).IsCrossingList γ N L) :
    AgreeTo N (pathOrderedProduct q γ l) (pathOrderedProduct q γ L) := by
  refine agreeTo_pathOrderedProduct_aux hB hI 𝔇 q N L l hL.1 (fun b hb => ?_) hl.1 hl.2.1
    fun a => (hl.2.2 a).trans ?_
  · obtain ⟨h0, h1, n, hn, -, hx, hb⟩ := (hL.2 b).1 hb
    exact ⟨hγ.isGeneral _ ⟨h0.le, h1.le⟩, n, hn, hx, hb⟩
  · constructor
    · rintro ⟨h0, h1, hW, hN, hs⟩
      refine ⟨⟨(a.1, (diagramFamily hB hI 𝔇).wall a.2.normal a.2.normal_primitive (γ a.1)),
        (hL.2 _).2 ⟨h0, h1, a.2.normal, a.2.normal_primitive, ?_,
          support_subset_wallHyperplane _ hs, rfl⟩, rfl⟩, hW, hN, hs⟩
      obtain ⟨j, hj, hjN, -⟩ := hN
      exact (Nat.le_mul_of_pos_left _ hj).trans hjN
    · rintro ⟨⟨b, hb, hba⟩, hW, hN, hs⟩
      obtain ⟨h0, h1, -⟩ := (hL.2 b).1 hb
      exact ⟨hba ▸ h0, hba ▸ h1, hW, hN, hs⟩

omit [DecidableEq ι] in
/-- Along a generic path, a scattering diagram is crossed finitely often to each order. -/
theorem exists_isCrossingList_diagram (𝔇 : ScatteringDiagram B k) (N : ℕ) {γ : ℝ → ι → ℝ}
    (hγ : IsGenericPath (rationalHyperplanes ι) γ) : ∃ l, 𝔇.IsCrossingList γ N l := by
  refine exists_list_pairwise_le (Set.Finite.subset (((𝔇.finite_nontrivialAt N).biUnion fun W _ =>
    (hγ.finite_setOf (wallNormal_ne_zero (wall_normal_ne_zero W)))).prod (𝔇.finite_nontrivialAt N))
    fun a ha => ?_) Prod.fst
  obtain ⟨h0, h1, hW, hN, hs⟩ := ha
  exact ⟨Set.mem_biUnion (x := a.2) ⟨hW, hN⟩ ⟨⟨h0.le, h1.le⟩, support_subset_wallHyperplane _ hs⟩,
    hW, hN⟩

/-- The family of wall functions of a consistent scattering diagram is consistent. -/
theorem isQuantumConsistent_diagramFamily (hB : ∀ i j : ex, B i j = -B j i)
    (hI : Function.Injective B.mulVec) {𝔇 : ScatteringDiagram B k} {q : kˣ}
    (h : 𝔇.IsQuantumConsistent q) : (diagramFamily hB hI 𝔇).IsQuantumConsistent q := by
  intro γ γ' hγ hγ' h0 h1 ν L L' hL hL' m
  obtain ⟨l, hl⟩ := exists_isCrossingList_diagram 𝔇 ν.degree hγ
  obtain ⟨l', hl'⟩ := exists_isCrossingList_diagram 𝔇 ν.degree hγ'
  rw [← agreeTo_pathOrderedProduct hB hI 𝔇 q hγ hl hL m ν le_rfl,
    ← agreeTo_pathOrderedProduct hB hI 𝔇 q hγ' hl' hL' m ν le_rfl]
  exact h γ γ' (hγ.isAdmissiblePath 𝔇) (hγ'.isAdmissiblePath 𝔇) h0 h1 ν l l' hl hl' m

end Published5.Scattering
