/-
The Fuss–Catalan algebras: the colouring, products of basis diagrams, and the comparison with
the Temperley–Lieb algebras.
-/
import Canon.TemperleyLieb.FussCatalan
import Canon.Lemmas.TemperleyLieb.TLBasic
import Canon.Lemmas.TemperleyLieb.ColouredGenerator

/-!
# The Fuss–Catalan algebras

* `FussCatalan.colour_of_even`, `FussCatalan.colour_of_odd`, `FussCatalan.colour_even_block`,
  `FussCatalan.colour_odd_block`, `FussCatalan.colour_injOn_block`, `FussCatalan.colour_boundary`,
  `FussCatalan.card_filter_colour`: the colouring, block by block;
* `FussCatalan.basis_mul_basis`: the product of two basis diagrams;
* `FussCatalan.basis_cupCap_mul_self`, `FussCatalan.boundaryGen`,
  `FussCatalan.boundaryGen_mul_self`: an admissible generator diagram, such as the one at the
  boundary of two blocks, squares to itself times the loop value of the colour of its places;
* `FussCatalan.toTL`: with one loop value for all the colours, the algebra is a subalgebra of the
  Temperley–Lieb algebra on `n * k` strands, each admissible diagram going to itself;
  `FussCatalan.toTL_one_bijective`: with one colour it is that algebra;
* `FussCatalan.eq_id_of_one`, `FussCatalan.bijective_algebraMap_one`: for `n = 1` the identity
  is the only admissible diagram.
-/

namespace TemperleyLiebB

universe u

section Colour

variable (k : ℕ) [NeZero k]

/-- In a block of even index the colours run upwards. -/
theorem FussCatalan.colour_of_even {t : ℕ} (h : Even (t / k)) :
    (FussCatalan.colour k t : ℕ) = t % k := by
  simp [FussCatalan.colour, h]

/-- In a block of odd index the colours run downwards. -/
theorem FussCatalan.colour_of_odd {t : ℕ} (h : ¬ Even (t / k)) :
    (FussCatalan.colour k t : ℕ) = k - 1 - t % k := by
  simp only [FussCatalan.colour, h, if_false, Fin.val_rev, Fin.val_ofNat]
  omega

/-- The colouring in the words of the source, for even `j`: with places and colours counted from
`1`, the place `j k + p` has the colour `p`. -/
theorem FussCatalan.colour_even_block {j p : ℕ} (hj : Even j) (hp : 1 ≤ p) (hpk : p ≤ k) :
    (FussCatalan.colour k (j * k + p - 1) : ℕ) + 1 = p := by
  have ht : j * k + p - 1 = (p - 1) + k * j := by
    rw [Nat.add_sub_assoc hp, Nat.add_comm, Nat.mul_comm]
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hdiv : (j * k + p - 1) / k = j := by
    rw [ht, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (j * k + p - 1) % k = p - 1 := by
    rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [FussCatalan.colour_of_even k (by rw [hdiv]; exact hj), hmod]
  omega

/-- The colouring in the words of the source, for odd `j`: with places and colours counted from
`1`, the place `(j + 1) k + 1 - p` has the colour `p`. -/
theorem FussCatalan.colour_odd_block {j p : ℕ} (hj : Odd j) (hp : 1 ≤ p) (hpk : p ≤ k) :
    (FussCatalan.colour k ((j + 1) * k + 1 - p - 1) : ℕ) + 1 = p := by
  have ht : (j + 1) * k + 1 - p - 1 = (k - p) + k * j := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hdiv : ((j + 1) * k + 1 - p - 1) / k = j := by
    rw [ht, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : ((j + 1) * k + 1 - p - 1) % k = k - p := by
    rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [FussCatalan.colour_of_odd k (by rw [hdiv]; exact Nat.not_even_iff_odd.mpr hj), hmod]
  omega

/-- The places of one block have different colours. -/
theorem FussCatalan.colour_injOn_block {t t' : ℕ} (hb : t / k = t' / k)
    (hc : FussCatalan.colour k t = FussCatalan.colour k t') : t = t' := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 := Nat.mod_lt t hk
  have h2 := Nat.mod_lt t' hk
  have hc' := congrArg Fin.val hc
  have hmod : t % k = t' % k := by
    by_cases he : Even (t / k)
    · rw [FussCatalan.colour_of_even k he, FussCatalan.colour_of_even k (hb ▸ he)] at hc'
      exact hc'
    · rw [FussCatalan.colour_of_odd k he, FussCatalan.colour_of_odd k (hb ▸ he)] at hc'
      omega
  rw [← Nat.div_add_mod t k, ← Nat.div_add_mod t' k, hb, hmod]

/-- The first place of a block of even index has the first colour. -/
theorem FussCatalan.colour_mul_of_even {j : ℕ} (hj : Even j) :
    (FussCatalan.colour k (j * k) : ℕ) = 0 := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [FussCatalan.colour_of_even k (by rw [Nat.mul_div_cancel _ hk]; exact hj),
    Nat.mul_mod_left]

/-- The first place of a block of odd index has the last colour. -/
theorem FussCatalan.colour_mul_of_odd {j : ℕ} (hj : Odd j) :
    (FussCatalan.colour k (j * k) : ℕ) = k - 1 := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [FussCatalan.colour_of_odd k
    (by rw [Nat.mul_div_cancel _ hk]; exact Nat.not_even_iff_odd.mpr hj), Nat.mul_mod_left]
  omega

/-- The last place of a block and the first place of the next block have one colour. -/
theorem FussCatalan.colour_boundary {j : ℕ} (hj : 1 ≤ j) :
    FussCatalan.colour k (j * k - 1) = FussCatalan.colour k (j * k - 1 + 1) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hjk : 1 ≤ j * k := Nat.mul_pos hj hk
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have ht : (i + 1) * k - 1 = (k - 1) + k * i := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hdiv : ((i + 1) * k - 1) / k = i := by
    rw [ht, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : ((i + 1) * k - 1) % k = k - 1 := by
    rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  apply Fin.ext
  rw [Nat.sub_add_cancel hjk]
  by_cases hi : Even i
  · rw [FussCatalan.colour_of_even k (by rw [hdiv]; exact hi), hmod,
      FussCatalan.colour_mul_of_odd k (Nat.even_add_one.mp.mt (not_not.mpr hi) |> fun h => by
        rcases Nat.even_or_odd (i + 1) with h' | h'
        · exact absurd hi (Nat.even_add_one.mp h')
        · exact h')]
  · rw [FussCatalan.colour_of_odd k (by rw [hdiv]; exact hi), hmod,
      FussCatalan.colour_mul_of_even k (Nat.even_add_one.mpr hi)]
    omega

/-- A block of `k` places has exactly one place of each colour. -/
theorem FussCatalan.card_filter_colour_block (k : ℕ) [NeZero k] (n : ℕ) (p : Fin k) :
    ((Finset.Ico (n * k) ((n + 1) * k)).filter fun t => FussCatalan.colour k t = p).card = 1 := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hdiv : ∀ t, n * k ≤ t → t < (n + 1) * k → t / k = n := fun t h1 h2 =>
    Nat.div_eq_of_lt_le h1 h2
  have hp := p.2
  -- the place of colour `p` in the block
  obtain ⟨r, hr, hcol⟩ : ∃ r, r < k ∧ FussCatalan.colour k (n * k + r) = p := by
    by_cases hn : Even n
    · refine ⟨p, hp, Fin.ext ?_⟩
      have h := FussCatalan.colour_even_block k hn (p := p + 1) (by omega) (by omega)
      rw [Nat.add_succ_sub_one] at h
      omega
    · refine ⟨k - 1 - p, by omega, Fin.ext ?_⟩
      have h := FussCatalan.colour_odd_block k (Nat.not_even_iff_odd.mp hn) (p := p + 1) (by omega)
        (by omega)
      have e : (n + 1) * k + 1 - (p + 1) - 1 = n * k + (k - 1 - p) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [e] at h
      omega
  rw [Finset.card_eq_one]
  refine ⟨n * k + r, ?_⟩
  ext t
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
  have hlt : n * k + r < (n + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact FussCatalan.colour_injOn_block k
      (by rw [hdiv t h1 h2, hdiv _ (Nat.le_add_right _ _) hlt]) (h3.trans hcol.symm)
  · rintro rfl
    exact ⟨⟨Nat.le_add_right _ _, hlt⟩, hcol⟩

/-- Among the first `n k` places, each colour has exactly `n` places. -/
theorem FussCatalan.card_filter_colour (k : ℕ) [NeZero k] (n : ℕ) (p : Fin k) :
    ((Finset.range (n * k)).filter fun t => FussCatalan.colour k t = p).card = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.range ((n + 1) * k) =
        Finset.range (n * k) ∪ Finset.Ico (n * k) ((n + 1) * k) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have : n * k ≤ (n + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ n)
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint, ih,
      FussCatalan.card_filter_colour_block]
    refine Finset.disjoint_filter_filter ?_
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega

end Colour

namespace FussCatalan

variable {K : Type u} [CommRing K] {k : ℕ} [NeZero k] {a : Fin k → K} {n : ℕ}

/-- The unit is the identity diagram. -/
theorem one_def :
    (1 : FussCatalan K a n) =
      Finsupp.single (ColouredDiagram.id (FussCatalan.colour k) (n * k)) 1 :=
  rfl

/-- A basis vector is the combination with coefficient one on its diagram. -/
theorem basis_apply (D : ColouredDiagram (FussCatalan.colour k) (n * k) (n * k)) :
    basis K a n D = Finsupp.single D 1 :=
  congrFun Finsupp.coe_basisSingleOne D

/-- The basis vector of the identity diagram is the unit. -/
theorem basis_id : basis K a n (ColouredDiagram.id (FussCatalan.colour k) (n * k)) = 1 :=
  basis_apply _

/-- The product of two basis diagrams: the left one is stacked on the right one, and each closed
loop of colour `i` gives a factor `a i`. -/
theorem basis_mul_basis (x y : ColouredDiagram (FussCatalan.colour k) (n * k) (n * k)) :
    basis K a n x * basis K a n y =
      (∏ i, a i ^ y.1.colouredLoops (FussCatalan.colour k) i x.1) • basis K a n (y.comp x) := by
  rw [basis_apply, basis_apply, basis_apply]
  show colouredCompose (FussCatalan.colour k) a (Finsupp.single y (1 : K)) (Finsupp.single x 1) =
    (∏ i, a i ^ y.1.colouredLoops (FussCatalan.colour k) i x.1) •
      (Finsupp.single (y.comp x) (1 : K) :
        ColouredDiagram (FussCatalan.colour k) (n * k) (n * k) →₀ K)
  rw [colouredCompose_single_single]
  simp

/-- The place after the boundary of the blocks `j - 1` and `j` is inside a row of `n` blocks
when `1 ≤ j < n`. -/
theorem boundary_lt {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) : j * k - 1 + 1 < n * k := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [Nat.sub_add_cancel (Nat.mul_pos hj hk)]
  exact Nat.mul_lt_mul_of_pos_right hjn hk

variable (K a) in
/-- The generator of the Fuss–Catalan algebra at the boundary of the blocks `j - 1` and `j`, for
`1 ≤ j < n`: the basis vector of the diagram that joins the last place of the block `j - 1` and
the first place of the block `j`, on the bottom and on the top, and has vertical strands
elsewhere. These two places have one colour. -/
noncomputable def boundaryGen {n : ℕ} (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) : FussCatalan K a n :=
  basis K a n ⟨Diagram.cupCap (j * k - 1) (boundary_lt hj hjn),
    Diagram.isColoured_cupCap _ _ (FussCatalan.colour_boundary k hj)⟩

/-- The square of the basis vector of an admissible generator diagram is the vector times the
loop value of the colour of the two places that the diagram joins. -/
theorem basis_cupCap_mul_self (t : ℕ) (ht : t + 1 < n * k)
    (h : (Diagram.cupCap t ht).IsColoured (FussCatalan.colour k)) :
    basis K a n ⟨Diagram.cupCap t ht, h⟩ * basis K a n ⟨Diagram.cupCap t ht, h⟩ =
      a (FussCatalan.colour k (t + 1)) • basis K a n ⟨Diagram.cupCap t ht, h⟩ := by
  have hloops : ∀ c : Fin k, (Diagram.cupCap t ht).colouredLoops (FussCatalan.colour k) c
      (Diagram.cupCap t ht) = if FussCatalan.colour k (t + 1) = c then 1 else 0 :=
    fun c => Diagram.colouredLoops_cupCap_of_top_arc _ _ (Diagram.cupCap t ht) h
      (cupCapPartner_inr_left _ _) c
  have hcomp : ColouredDiagram.comp (col := FussCatalan.colour k) (l := n * k) (m := n * k)
      (p := n * k) ⟨Diagram.cupCap t ht, h⟩ ⟨Diagram.cupCap t ht, h⟩ =
      ⟨Diagram.cupCap t ht, h⟩ :=
    Subtype.ext (Diagram.comp_cupCap_of_top_arc _ _ (Diagram.cupCap t ht)
      (cupCapPartner_inr_left _ _))
  rw [basis_mul_basis, hcomp]
  congr 1
  have : ∀ c : Fin k, a c ^ (if FussCatalan.colour k (t + 1) = c then 1 else 0) =
      if FussCatalan.colour k (t + 1) = c then a c else 1 := by
    intro c
    split_ifs <;> simp
  simp only [hloops, this, Finset.prod_ite_eq, Finset.mem_univ, if_true]

/-- The square of the generator at the boundary of the blocks `j - 1` and `j` is the generator
times the loop value of the colour of the first place of the block `j`. -/
theorem boundaryGen_mul_self (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
    boundaryGen K a j hj hjn * boundaryGen K a j hj hjn =
      a (FussCatalan.colour k (j * k)) • boundaryGen K a j hj hjn := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [boundaryGen, basis_cupCap_mul_self, Nat.sub_add_cancel (Nat.mul_pos hj hk)]

variable (K k) in
/-- With one loop value `δ` for all the colours, the Fuss–Catalan algebra maps to the
Temperley–Lieb algebra on `n * k` strands with loop value `δ`: every admissible diagram goes to
itself. -/
noncomputable def toTL (δ : K) (n : ℕ) :
    FussCatalan K (fun _ : Fin k => δ) n →ₐ[K] TL K δ (n * k) :=
  AlgHom.ofLinearMap
    (Finsupp.lmapDomain K K
      (Subtype.val : ColouredDiagram (FussCatalan.colour k) (n * k) (n * k) → Diagram _ _))
    (Finsupp.mapDomain_single)
    fun x y => mapDomain_colouredCompose_const (FussCatalan.colour k) δ y x

/-- The map to the Temperley–Lieb algebra sends the basis vector of an admissible diagram to the
basis vector of that diagram. -/
theorem toTL_basis (δ : K) (D : ColouredDiagram (FussCatalan.colour k) (n * k) (n * k)) :
    toTL K k δ n (basis K _ n D) = TL.basis K δ (n * k) D.1 := by
  rw [basis_apply, TL.basis_apply]
  exact Finsupp.mapDomain_single

/-- The map to the Temperley–Lieb algebra is injective. -/
theorem toTL_injective (δ : K) : Function.Injective (toTL K k δ n) :=
  Finsupp.mapDomain_injective fun _ _ h => Subtype.ext h

/-- With one colour every diagram is admissible. -/
theorem isColoured_one {l m : ℕ} (D : Diagram l m) : D.IsColoured (FussCatalan.colour 1) :=
  fun _ => Subsingleton.elim _ _

/-- With one colour the Fuss–Catalan algebra is the Temperley–Lieb algebra. -/
theorem toTL_one_bijective (δ : K) : Function.Bijective (toTL K 1 δ n) := by
  refine ⟨toTL_injective δ, fun y => ?_⟩
  refine TL.induction_on (P := fun y => ∃ x, toTL K 1 δ n x = y) y ⟨0, map_zero _⟩
    (fun D => ⟨basis K _ n ⟨D, isColoured_one D⟩, ?_⟩) (fun x y hx hy => ?_) (fun r x hx => ?_)
  · exact toTL_basis δ _
  · obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  · obtain ⟨x', rfl⟩ := hx
    exact ⟨r • x', map_smul _ _ _⟩

/-- For `n = 1` the identity is the only admissible diagram: the `k` points of an edge have `k`
different colours. -/
theorem eq_id_of_one (D : ColouredDiagram (FussCatalan.colour k) (1 * k) (1 * k)) :
    D = ColouredDiagram.id (FussCatalan.colour k) (1 * k) := by
  have hinj : ∀ i j : Fin (1 * k), FussCatalan.colour k i = FussCatalan.colour k j → i = j := by
    intro i j h
    have hi : (i : ℕ) < k := by have := i.2; omega
    have hj : (j : ℕ) < k := by have := j.2; omega
    exact Fin.ext (FussCatalan.colour_injOn_block k
      (by rw [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj]) h)
  apply Subtype.ext
  apply Diagram.ext
  funext x
  have hc := D.2 x
  have hne := D.1.2.2.1 x
  show D.1.1 x = Sum.swap x
  rcases x with i | i
  · rcases h : D.1.1 (Sum.inl i) with j | j
    · rw [h] at hc hne
      exact absurd (congrArg Sum.inl (hinj j i hc)) hne
    · rw [h] at hc
      rw [hinj j i hc]
      rfl
  · rcases h : D.1.1 (Sum.inr i) with j | j
    · rw [h] at hc
      rw [hinj j i hc]
      rfl
    · rw [h] at hc hne
      exact absurd (congrArg Sum.inr (hinj j i hc)) hne

/-- For `n = 1` the Fuss–Catalan algebra is the ground ring. -/
theorem bijective_algebraMap_one : Function.Bijective (algebraMap K (FussCatalan K a 1)) := by
  have halg : ∀ r : K, algebraMap K (FussCatalan K a 1) r =
      Finsupp.single (ColouredDiagram.id (FussCatalan.colour k) (1 * k)) r := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one, one_def]
    exact (Finsupp.smul_single r _ 1).trans (by rw [smul_eq_mul, mul_one])
  constructor
  · intro r s h
    rw [halg, halg] at h
    exact Finsupp.single_injective _ h
  · intro x
    let x' : ColouredDiagram (FussCatalan.colour k) (1 * k) (1 * k) →₀ K := x
    refine ⟨x' (ColouredDiagram.id (FussCatalan.colour k) (1 * k)), ?_⟩
    rw [halg]
    show Finsupp.single _ _ = x'
    ext D
    rw [eq_id_of_one D, Finsupp.single_eq_same]

end FussCatalan

end TemperleyLiebB
