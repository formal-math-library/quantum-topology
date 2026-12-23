import Canon.Lemmas.Cluster.Scattering.SignConstant
import Canon.Lemmas.Links5.Proofs.ClusterScattering
import Canon.Published5.ClusterScattering.ConsistentFamily

/-!
# Consistent families

The consistent families of wall functions of `Published5.Scattering` are those of
`Canon.Lemmas.Cluster`.

## Main statements

* `Published5.Scattering.isQuantumConsistent_iff`: a family of wall functions is consistent in one
  sense if and only if it is in the other.
* `Published5.Scattering.isConsistentFamily_iff`: the same consistent families. The condition on
  finitely many cones, which is part of `Published5.Scattering.WallFamily` only, holds for every
  consistent family.
-/

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

open Cluster (intPairing)

variable {k : Type*} [CommRing k] [DecidableEq ι]

open Cluster (wallNormal eventProduct crossingEvent IsCrossingTimes pathOrderedProduct)

/-- The path-ordered product of a list of walls is the product of the automorphisms of their
normals and functions. -/
theorem pathOrderedProduct_eq (q : kˣ) (γ : ℝ → ι → ℝ) (l : List (ℝ × Cluster.Wall B k)) :
    pathOrderedProduct q γ l = eventProduct B q (l.map fun x => (x.2.normal, x.2.series,
      SignType.sign (intPairing (wallNormal x.2.normal) (deriv γ x.1)))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [pathOrderedProduct, ih]
    rfl

variable (F : WallFamily B k)

/-- The crossing times of a path give its list of crossings. -/
theorem WallFamily.exists_isCrossingList {γ : ℝ → ι → ℝ} {N : ℕ} {ts : List ℝ}
    {n : ℝ → ex →₀ ℕ} (h : IsCrossingTimes γ N ts n) (q : kˣ) :
    ∃ l, F.IsCrossingList γ N l ∧
      pathOrderedProduct q γ l = eventProduct B q (ts.map (crossingEvent F.series γ n)) := by
  have hprim : ∀ t ∈ ts, Finset.univ.gcd (n t) = 1 := fun t ht => (h.2.1 t ht).2.1
  refine ⟨ts.pmap (fun t ht => (t, F.wall (n t) ht (γ t))) hprim,
    ⟨(List.pairwise_pmap _).2 (h.1.imp fun hab _ _ => hab), fun a => ?_⟩, ?_⟩
  · rw [List.mem_pmap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨⟨h0, h1⟩, hp, hd, hz⟩ := h.2.1 t ht
      exact ⟨h0, h1, n t, hp, hd, hz, rfl⟩
    · rintro ⟨h0, h1, n', hn', hd, hz, ha⟩
      obtain ⟨hts, c, hc⟩ := h.2.2 a.1 ⟨h0.le, h1.le⟩ n' (Cluster.ne_zero_of_gcd_eq_one hn') hd hz
      obtain rfl : n' = n a.1 := Cluster.eq_of_zsmul_wallNormal (hprim _ hts) hn' one_ne_zero
        (b := (c : ℤ)) (by rw [one_smul, ← Cluster.wallNormal_nsmul, ← hc])
      exact ⟨a.1, hts, Prod.ext rfl ha.symm⟩
  · rw [pathOrderedProduct_eq, List.map_pmap]
    exact congrArg (eventProduct B q)
      (List.pmap_eq_map (f := crossingEvent F.series γ n) hprim)

omit [DecidableEq ι] in
/-- A path has at most one list of crossings up to a degree. -/
theorem WallFamily.IsCrossingList.eq {γ : ℝ → ι → ℝ} {N : ℕ} {l l' : List (ℝ × Cluster.Wall B k)}
    (h : F.IsCrossingList γ N l) (h' : F.IsCrossingList γ N l') : l = l' :=
  ((List.perm_ext_iff_of_nodup (h.1.imp fun hab e => hab.ne (congrArg Prod.fst e))
    (h'.1.imp fun hab e => hab.ne (congrArg Prod.fst e))).2 fun a =>
      (h.2 a).trans (h'.2 a).symm).eq_of_pairwise
    (fun _ _ _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _)) h.1 h'.1

/-- The two notions of consistency agree for a family of wall functions. -/
theorem isQuantumConsistent_iff (q : kˣ) :
    F.IsQuantumConsistent q ↔ Cluster.IsConsistentFamily B q F.series := by
  constructor
  · intro h
    refine ⟨F.series_constantCoeff, fun γ γ' hγ hγ' h0 h1 ν ts ts' n n' hts hts' m => ?_⟩
    obtain ⟨l, hl, e⟩ := F.exists_isCrossingList hts q
    obtain ⟨l', hl', e'⟩ := F.exists_isCrossingList hts' q
    rw [← e, ← e']
    exact h γ γ' (isGenericPath_iff.2 hγ) (isGenericPath_iff.2 hγ') h0 h1 ν l l' hl hl' m
  · intro h γ γ' hγ hγ' h0 h1 ν l l' hl hl' m
    obtain ⟨ts, n, hts⟩ := (isGenericPath_iff.1 hγ).exists_isCrossingTimes (ex := ex) ν.degree
    obtain ⟨ts', n', hts'⟩ := (isGenericPath_iff.1 hγ').exists_isCrossingTimes (ex := ex) ν.degree
    obtain ⟨r, hr, e⟩ := F.exists_isCrossingList hts q
    obtain ⟨r', hr', e'⟩ := F.exists_isCrossingList hts' q
    rw [hl.eq F hr, hl'.eq F hr', e, e']
    exact h.2 γ γ' (isGenericPath_iff.1 hγ) (isGenericPath_iff.1 hγ') h0 h1 ν ts ts' n n' hts hts' m

/-! ### Finitely many cones -/

open Cluster (IsGenericOn)

omit [DecidableEq ι] in
/-- A general point is generic on every rational hyperplane through it. -/
theorem IsGeneral.isGenericOn {x : ι → ℝ} (h : IsGeneral x) {c : ι → ℤ} (hc : c ≠ 0)
    (hx : intPairing c x = 0) : IsGenericOn c x := by
  refine ⟨hx, fun c' hx' => ?_⟩
  by_contra hcc
  have hc' : c' ≠ 0 := fun h0 => hcc ⟨1, 0, one_ne_zero, by rw [h0, smul_zero, zero_smul]⟩
  have e : {x : ι → ℝ | intPairing c x = 0} = {x | intPairing c' x = 0} :=
    h ⟨⟨c, hc, rfl⟩, hx⟩ ⟨⟨c', hc', rfl⟩, hx'⟩
  have h1 := finrank_span_inter_hyperplane hc hcc
  rw [← e, Set.inter_self] at h1
  have h2 := finrank_span_hyperplane hc
  omega

/-- To each order a consistent family of series is constant, at the general points, on the cones
into which finitely many covectors divide a hyperplane. -/
theorem exists_cones_of_isConsistentFamily {q : kˣ} {f : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k}
    (hf : Cluster.IsConsistentFamily B q f) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) (N : ℕ) :
    ∃ S : Finset (ι → ℤ), ∀ x ∈ Cluster.wallHyperplane n, ∀ y ∈ Cluster.wallHyperplane n,
      IsGeneral x → IsGeneral y → (∀ a ∈ S, 0 ≤ intPairing a x ↔ 0 ≤ intPairing a y) → ∀ j ≤ N,
        PowerSeries.coeff j (f n x) = PowerSeries.coeff j (f n y) := by
  have hfin : {ν : ex →₀ ℕ | ν.degree ≤ N * n.degree}.Finite :=
    (Finset.finite_toSet (Finset.Iic (Finsupp.equivFunOnFinite.symm
      fun _ : ex => N * n.degree))).subset
      fun ν hν => Finset.mem_Iic.2 fun i => (Finsupp.le_degree i ν).trans hν
  refine ⟨((hfin.toFinset ×ˢ {1, -1}).image fun p => p.2 • wallNormal p.1),
    fun x hx y hy hgx hgy hS j hj => ?_⟩
  have hn0 := Cluster.wallNormal_ne_zero (Cluster.ne_zero_of_gcd_eq_one hn)
  refine hf.coeff_eq_of_sign_eq hn (hgx.isGenericOn hn0 hx) (hgy.isGenericOn hn0 hy)
    (fun ν hν => ?_) (Nat.mul_le_mul_right n.degree hj)
  have h : ∀ ε ∈ ({1, -1} : Finset ℤ), 0 ≤ ε * intPairing (wallNormal ν) x ↔
      0 ≤ ε * intPairing (wallNormal ν) y := fun ε hε => by
    simpa only [Cluster.intPairing_zsmul_left] using hS (ε • wallNormal ν) (Finset.mem_image.2
      ⟨(ν, ε), Finset.mem_product.2 ⟨hfin.mem_toFinset.2 hν, hε⟩, rfl⟩)
  have h1 := h 1 (by simp)
  have h2 := h (-1) (by simp)
  push_cast at h1 h2
  rw [one_mul, one_mul] at h1
  rw [neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg] at h2
  rcases lt_trichotomy (intPairing (wallNormal ν) x) 0 with h3 | h3 | h3
  · rw [sign_neg h3, sign_neg (not_le.1 fun h4 => h3.not_ge (h1.2 h4))]
  · rw [h3, le_antisymm (h2.1 h3.le) (h1.1 h3.ge)]
  · rw [sign_pos h3, sign_pos (not_le.1 fun h4 => h3.not_ge (h2.2 h4))]

/-- **The two notions of consistent family agree**: every family of series that is consistent in the
sense of `Cluster` is a family of wall functions. -/
theorem isConsistentFamily_iff (hB : ∀ i j : ex, B i j = -B j i)
    (hI : Function.Injective B.mulVec) (q : kˣ) {f : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k} :
    Cluster.IsConsistentFamily B q f ↔
      ∃ F : WallFamily B k, F.series = f ∧ F.IsQuantumConsistent q := by
  constructor
  · intro hf
    exact ⟨⟨f, hB, hI, hf.1, fun n hn N => exists_cones_of_isConsistentFamily hf hn N⟩, rfl,
      (isQuantumConsistent_iff _ q).2 hf⟩
  · rintro ⟨F, rfl, hF⟩
    exact (isQuantumConsistent_iff F q).1 hF

end Published5.Scattering
