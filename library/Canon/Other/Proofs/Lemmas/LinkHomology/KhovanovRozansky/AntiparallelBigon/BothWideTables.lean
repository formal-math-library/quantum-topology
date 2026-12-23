import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.BothWide

/-!
# The tables in the model of two wide edges

In the model of two wide edges the generators and the arcs of the strands pulled apart are given by
tables over the root: homogeneous, and commuting with the differentials.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

open MatrixFactorization

variable (ρ : Bool) (l : ℕ)

/-- The map given by a table over the root, on vectors over the ends. -/
def tableMap (t : Finset (Fin 2) → Finset (Fin 2) → BothRoot ρ l) :
    (Finset (Fin 2) → EndRing) →ₗ[MvPolynomial (Fin 4) ℚ] (Finset (Fin 2) → BothRoot ρ l) :=
  LinearMap.pi fun T => ∑ S, LinearMap.mulLeft (MvPolynomial (Fin 4) ℚ) (t T S) ∘ₗ
    Algebra.linearMap (MvPolynomial (Fin 4) ℚ) (BothRoot ρ l) ∘ₗ endValue.toLinearMap ∘ₗ
      LinearMap.proj S

variable {ρ l}

lemma tableMap_apply (t : Finset (Fin 2) → Finset (Fin 2) → BothRoot ρ l)
    (h : Finset (Fin 2) → EndRing) (T : Finset (Fin 2)) :
    tableMap ρ l t h T = ∑ S, t T S * algebraMap _ _ (endValue (h S)) := by
  simp [tableMap, LinearMap.sum_apply]

lemma tableMap_single (t : Finset (Fin 2) → Finset (Fin 2) → BothRoot ρ l) (S : Finset (Fin 2)) :
    tableMap ρ l t (Pi.single S 1) = fun T => t T S := by
  funext T
  rw [tableMap_apply, Finset.sum_eq_single S]
  · simp
  · intro S' _ hS
    simp [Pi.single_eq_of_ne hS]
  · simp

lemma sum_finset_two {M : Type*} [AddCommMonoid M] (f : Finset (Fin 2) → M) :
    ∑ S, f S = f ∅ + f {0} + f {1} + f Finset.univ := by
  rw [sum_finset_fin_two, show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide]
  abel

variable (ρ l)

/-- The table of the loop. -/
def loopTable (T S : Finset (Fin 2)) : BothRoot ρ l :=
  let c := algebraMap _ _ (endCoeff ρ 0) - AdjoinRoot.root (bothModulus ρ l)
  (elimBoth (ρ := ρ) (l + 1)).evaluation (stepSign ρ) *
    if T = ∅ then (if S = ∅ then c else 0)
    else if T = {0} then (if S = {0} then 1 else if S = {1} then -1 else 0)
    else if T = {1} then (if S = {1} then -c else 0)
    else if S = ∅ then crossValue ρ (l + 1) else if S = Finset.univ then -1 else 0

/-- The table of the strands pulled apart. -/
def apartTable (y₁ y₂ e : BothRoot ρ l) (T S : Finset (Fin 2)) : BothRoot ρ l :=
  if T = ∅ then (if S = {0} then 1 else if S = {1} then -1 else 0)
  else if T = {0} then (if S = ∅ then y₁ + y₂ else 0)
  else if T = {1} then (if S = ∅ then e else if S = Finset.univ then 1 else 0)
  else if S = {0} then y₁ else if S = {1} then y₂ else 0

/-- The values of the generators with both crossings wide. -/
def loopValues (d : ℕ) : (Fin d → Finset (Fin 2) → EndRing) →ₗ[MvPolynomial (Fin 4) ℚ]
    (Finset (Fin 2) → BothRoot ρ l) :=
  ∑ j : Fin d, tableMap ρ l
    (fun T S => AdjoinRoot.root (bothModulus ρ l) ^ (j : ℕ) * loopTable ρ l T S) ∘ₗ
      LinearMap.proj j

lemma loopValues_apply {d : ℕ} (u : Fin d → Finset (Fin 2) → EndRing) :
    loopValues ρ l d u = ∑ j : Fin d, tableMap ρ l
      (fun T S => AdjoinRoot.root (bothModulus ρ l) ^ (j : ℕ) * loopTable ρ l T S) (u j) := by
  simp [loopValues, LinearMap.sum_apply]

/-- The generators have these values. -/
lemma hom_generators_both {d : ℕ} (u : Fin d → Finset (Fin 2) → EndRing) :
    ((elimBoth (ρ := ρ) (l + 1)).hom.1 (bothMap ρ (l + 1) (powerLoop ρ d u)) :
      Finset (Fin 2) → BothRoot ρ l) = loopValues ρ l d u := by
  funext T
  rw [loopValues_apply, Finset.sum_apply]
  refine Eq.trans ((elimBoth (ρ := ρ) (l + 1)).hom_powerLoop (bothMap ρ (l + 1)) u T)
    (Finset.sum_congr rfl fun j _ => ?_)
  let E := elimBoth (ρ := ρ) (l + 1)
  have hF : bothMap ρ (l + 1) (withLoop ρ (u j)) = stepSign ρ •
      edge ρ (l + 1 + 1) Finset.univ 1 (edge ρ (l + 1 + 1) {0} 0 (withLoop ρ (u j))) := by
    rw [bothMap, leftMap, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
  refine (congrArg (fun x => _ * x) ((congrFun (congrArg E.hom.1 hF) T).trans
    (E.hom_smul _ _ T))).trans ?_
  obtain ⟨h0, h1, h2, h3⟩ := loop_both (ρ := ρ) (k := l + 1) (u j)
  rw [tableMap_apply, sum_finset_two]
  let W := fun x : BothRoot ρ l =>
    AdjoinRoot.root (bothModulus ρ l) ^ (j : ℕ) * (E.evaluation (stepSign ρ) * x)
  rcases finset_two T with rfl | rfl | rfl | rfl
  · refine (congrArg W h0).trans ?_
    simp (decide := true) only [W, loopTable, if_true, if_false]
    ring
  · refine (congrArg W h1).trans ?_
    simp (decide := true) only [W, loopTable, if_true, if_false]
    ring
  · refine (congrArg W h2).trans ?_
    simp (decide := true) only [W, loopTable, if_true, if_false]
    ring
  · refine (congrArg W h3).trans ?_
    simp (decide := true) only [W, loopTable, if_true, if_false]
    ring

/-- The differential of the model in its entries. -/
lemma bothModel_differential (v : Finset (Fin 2) → BothRoot ρ l) :
    (elimBoth (ρ := ρ) (l + 1)).model.differential v =
      koszulDifferential (topEntry ρ l) (bottomEntry ρ l) v := by
  set E := elimBoth (ρ := ρ) (l + 1)
  have e : ∀ i : Fin 2, E.firstRow.succAbove (E.lastRow.succAbove i) =
      (if i = 0 then PairMap.row (K := 0) (0 : Fin 2) 1
        else PairMap.row (K := 0) (1 : Fin 2) 0 :) := bothRows
  show koszulDifferential (rootRest PUnit E.modulus E.lastRow _)
    (rootRest PUnit E.modulus E.lastRow _) v = _
  refine congrArg₂ (fun a b => koszulDifferential a b v) (funext fun i => ?_) (funext fun i => ?_)
  · exact congrArg (fun r => E.evaluation (first ρ (l + 1 + 1) Finset.univ r)) (e i)
  · exact congrArg (fun r => E.evaluation (second ρ Finset.univ r)) (e i)

/-- The degrees of the sets of rows of the model. -/
def modelDegree (T : Finset (Fin 2)) : ℤ :=
  -((l : ℤ) + 1) + ∑ i ∈ T, if i = 0 then 1 - (l : ℤ) else -((l : ℤ) + 1)

variable {ρ l}

/-- A table with entries of the right degrees gives a homogeneous map. -/
lemma tableMap_isHomogeneousMap (apart : Bool) {p : ZMod 2} {κ : ℤ}
    (t : Finset (Fin 2) → Finset (Fin 2) → BothRoot ρ l)
    (ht : ∀ T S, t T S = 0 ∨ ((T.card : ZMod 2) + 1 = S.card + p ∧
      HasRootDegree (elimBoth (ρ := ρ) (l + 1)).monic (t T S)
        (-((l : ℤ) + 1) * S.card + κ - modelDegree l T))) :
    GradedFreeModule.IsHomogeneousMap
      (M := ((arcs ρ (l + 1 + 1) apart).shift p κ).toGradedFreeModule)
      (N := (elimBoth (ρ := ρ) (l + 1)).model.toGradedFreeModule) (tableMap ρ l t) 0 0 := by
  refine (elimBoth (ρ := ρ) (l + 1)).isHomogeneousMap_of_single apart _ fun S T => ?_
  rw [tableMap_single]
  refine (ht T S).imp_right fun ⟨hp, hd⟩ => ⟨hp, hd.congr ?_⟩
  have hdeg : (elimBoth (ρ := ρ) (l + 1)).modelDegree T = modelDegree l T := by
    show offset (l + 1 + 1) Finset.univ + rowDegree (l + 1 + 1) Finset.univ
          (((PairMap.row (K := 0) (0 : Fin 2) 0 :) : Fin (3 + 1)).succAbove 2) +
        ∑ i ∈ T, rowDegree (l + 1 + 1) Finset.univ
          (((PairMap.row (K := 0) (0 : Fin 2) 0 :) : Fin (3 + 1)).succAbove
            ((2 : Fin 3).succAbove i)) = modelDegree l T
    rw [(succAbove_rows ρ).2.2.2, rowDegree_row, modelDegree]
    simp only [bothRows]
    refine congrArg₂ (· + ·) (by simp [offset]; ring) (Finset.sum_congr rfl fun i _ => ?_)
    fin_cases i <;> simp [rowDegree_row]
    ring
  rw [hdeg]
  push_cast
  ring

variable {y₁ y₂ e : BothRoot ρ l} (hy : IsApartTriple ρ l y₁ y₂ e)

include hy in
lemma apartTable_isHomogeneousMap :
    GradedFreeModule.IsHomogeneousMap (M := (arcs ρ (l + 1 + 1) true).toGradedFreeModule)
      (N := (elimBoth (ρ := ρ) (l + 1)).model.toGradedFreeModule)
      (tableMap ρ l (apartTable ρ l y₁ y₂ e)) 0 0 := by
  have H := tableMap_isHomogeneousMap true (p := 0) (κ := 0) (apartTable ρ l y₁ y₂ e) ?_
  · intro i j m h
    obtain ⟨h₁, h₂⟩ := H i j m h
    refine ⟨h₁.trans ?_, h₂.trans ?_⟩
    · show (arcs ρ (l + 1 + 1) true).parity i + 0 + 0 = _
      rw [add_zero]
    · show (arcs ρ (l + 1 + 1) true).degree i + 0 + 0 = _
      rw [add_zero]
  intro T S
  have h1 := HasRootDegree.one (hM := (elimBoth (ρ := ρ) (l + 1)).monic)
  rcases finset_two T with rfl | rfl | rfl | rfl <;>
    rcases finset_two S with rfl | rfl | rfl | rfl <;>
    simp (decide := true) [apartTable, modelDegree] <;>
    right
  all_goals first
    | exact h1.congr (by ring)
    | exact h1.neg.congr (by ring)
    | exact (hy.y₁_degree.add hy.y₂_degree).congr (by ring)
    | exact hy.quot_degree.congr (by ring)
    | exact hy.y₁_degree.congr (by ring)
    | exact hy.y₂_degree.congr (by ring)

lemma loopTable_isHomogeneousMap (d : ℕ) :
    GradedFreeModule.IsHomogeneousMap
      (M := (copies ρ (l + 1 + 1) (2 - ((l + 1 : ℕ) : ℤ)) d).toGradedFreeModule)
      (N := (elimBoth (ρ := ρ) (l + 1)).model.toGradedFreeModule) (loopValues ρ l d) 0 0 := by
  classical
  set E := elimBoth (ρ := ρ) (l + 1)
  refine isHomogeneousMap_of_pi _ fun j => ?_
  have hcomp : loopValues ρ l d ∘ₗ LinearMap.single _ (fun _ : Fin d =>
      Finset (Fin 2) → EndRing) j = tableMap ρ l
        (fun T S => AdjoinRoot.root (bothModulus ρ l) ^ (j : ℕ) * loopTable ρ l T S) :=
    LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, loopValues_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp
  erw [hcomp]
  refine tableMap_isHomogeneousMap false _ fun T S => ?_
  have hr := HasRootDegree.root_pow (hM := E.monic) E.modulus_degree (j : ℕ)
  have hs : HasRootDegree E.monic (E.evaluation (stepSign ρ)) 0 := by
    have h1 := HasRootDegree.one (hM := E.monic)
    cases ρ
    · simpa [stepSign] using h1
    · simpa [stepSign] using h1.neg
  have hc : HasRootDegree E.monic
      (algebraMap _ _ (endCoeff ρ 0) - AdjoinRoot.root (bothModulus ρ l)) 2 := by
    rw [sub_eq_add_neg]
    exact (HasRootDegree.algebraMap (HasDegree.var _)).add
      ((HasRootDegree.root_pow (hM := E.monic) E.modulus_degree 1).congr (by norm_num) |> fun h =>
        (pow_one (AdjoinRoot.root (bothModulus ρ l)) ▸ h).neg)
  have hC : HasRootDegree E.monic (crossValue ρ (l + 1)) (2 * ((l : ℤ) + 1)) := by
    have hx : HasTotalDegree ((if ρ then -1 else 1) * crossCoeff (corners ρ 1 0) (corners ρ 1 1)
        (corners ρ 1 2) (corners ρ 1 3) (l + 1 + 2)) (2 * ((l : ℤ) + 1)) := by
      have h := (hasTotalDegree_crossCoeff (n := l + 1 + 1)
        (x := corners ρ 1) (hasTotalDegree_corners ρ 1)).congr
        (e := 2 * ((l : ℤ) + 1)) (by push_cast; ring)
      cases ρ <;> simp only [Bool.false_eq_true, if_true, if_false, one_mul]
      · exact h
      · exact ((hasTotalDegree_one (ι := Fin 2) (σ := Fin 4)).neg.mul h).congr (zero_add _)
    exact hasRootDegree_rootMap E.modulus_degree (hasTotalDegree_substitution E.value_degree hx)
  have hmul : ∀ {x : BothRoot ρ l} {D D' : ℤ}, HasRootDegree E.monic x D →
      2 * ((j : ℕ) : ℤ) + (0 + D) = D' → HasRootDegree E.monic
        (AdjoinRoot.root (bothModulus ρ l) ^ (j : ℕ) * (E.evaluation (stepSign ρ) * x)) D' :=
    fun h e => (hr.mul E.modulus_degree (hs.mul E.modulus_degree h)).congr e
  have h1 := HasRootDegree.one (hM := E.monic)
  rcases finset_two T with rfl | rfl | rfl | rfl <;>
    rcases finset_two S with rfl | rfl | rfl | rfl <;>
    simp (decide := true) only [loopTable, modelDegree, if_true, if_false] <;>
    first
    | (left; simp; done)
    | (refine Or.inr ⟨by simp (decide := true), ?_⟩
       first
       | exact hmul h1 (by simp [copiesDegree]; ring)
       | exact hmul h1.neg (by simp [copiesDegree]; ring)
       | exact hmul hc (by simp [copiesDegree]; ring)
       | exact hmul hc.neg (by simp [copiesDegree]; ring)
       | exact hmul hC (by simp [copiesDegree]; ring))

include hy in
/-- The table of the strands pulled apart commutes with the differentials. -/
lemma apartTable_comm :
    (elimBoth (ρ := ρ) (l + 1)).model.differential ∘ₗ tableMap ρ l (apartTable ρ l y₁ y₂ e) =
      tableMap ρ l (apartTable ρ l y₁ y₂ e) ∘ₗ (arcs ρ (l + 1 + 1) true).differential := by
  refine LinearMap.ext fun (h : Finset (Fin 2) → EndRing) => ?_
  refine (bothModel_differential ρ l _).trans ?_
  set f : Fin 2 → EndRing := fun r =>
    arcPolynomial (l + 1 + 1) (endPoint ρ (heads r)) (endPoint ρ (tails true r))
  set g : Fin 2 → EndRing := fun r => endPoint ρ (heads r) - endPoint ρ (tails true r)
  obtain ⟨d1, d2, d3, d4⟩ := koszulDifferential_two f g h
  have hd : (arcs ρ (l + 1 + 1) true).differential h = koszulDifferential f g h := rfl
  have hf : ∀ r, algebraMap _ (BothRoot ρ l) (endValue (f r)) = apartEntry ρ l r := fun _ => rfl
  have hv : ∀ i, endValue (endPoint ρ i) = endCoeff ρ i := fun i => endValue.commutes _
  have hg : algebraMap _ (BothRoot ρ l) (endValue (g 0)) = algebraMap _ _ (outerFirst ρ) ∧
      algebraMap _ (BothRoot ρ l) (endValue (g 1)) = algebraMap _ _ (outerSecond ρ) := by
    constructor <;> simp [g, map_sub, hv, heads, tails, outerFirst, outerSecond]
  funext T
  show _ = tableMap ρ l (apartTable ρ l y₁ y₂ e) ((arcs ρ (l + 1 + 1) true).differential h) T
  rw [hd, tableMap_apply, sum_finset_two, d1, d2, d3, d4]
  obtain ⟨m1, m2, m3, m4⟩ := koszulDifferential_two (topEntry ρ l) (bottomEntry ρ l)
    (tableMap ρ l (apartTable ρ l y₁ y₂ e) h)
  simp only [map_add, map_sub, map_neg, map_mul, hf, hg.1, hg.2]
  have ht := hy.top_zero
  have hq₁ := hy.first_quot
  have hq₂ := hy.second_quot
  have hB := (bottomEntry_eq ρ l).2
  generalize algebraMap (MvPolynomial (Fin 4) ℚ) (BothRoot ρ l) (outerFirst ρ) = P at *
  generalize algebraMap (MvPolynomial (Fin 4) ℚ) (BothRoot ρ l) (outerSecond ρ) = Q at *
  rcases finset_two T with rfl | rfl | rfl | rfl
  · refine m1.trans ?_
    rw [tableMap_apply, tableMap_apply, sum_finset_two, sum_finset_two]
    simp (decide := true) only [apartTable, if_true, if_false]
    rw [hB]
    linear_combination (algebraMap _ (BothRoot ρ l) (endValue (h ∅))) * (hq₁ + hq₂)
  · refine m3.trans ?_
    rw [tableMap_apply, tableMap_apply, sum_finset_two, sum_finset_two]
    simp (decide := true) only [apartTable, if_true, if_false]
    rw [hB, ht]
    ring
  · refine m4.trans ?_
    rw [tableMap_apply, tableMap_apply, sum_finset_two, sum_finset_two]
    simp (decide := true) only [apartTable, if_true, if_false]
    linear_combination (-algebraMap _ (BothRoot ρ l) (endValue (h {0}))) * hq₁ +
      (-algebraMap _ (BothRoot ρ l) (endValue (h {1}))) * hq₂
  · refine m2.trans ?_
    rw [tableMap_apply, tableMap_apply, sum_finset_two, sum_finset_two]
    simp (decide := true) only [apartTable, if_true, if_false]
    rw [ht]
    linear_combination (algebraMap _ (BothRoot ρ l) (endValue (h ∅))) *
      (y₁ * hq₂ - y₂ * hq₁)

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
