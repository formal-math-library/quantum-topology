/-
Chains of interlacing diagrams and the exchange of their steps.
-/
import Canon.Lemmas.TopologicalVertex.SkewBranching
import Canon.Lemmas.TopologicalVertex.WeightedSeries

/-!
# Interlacing chains

A step `grow e` goes from a diagram `a` to one that `a` interlaces and has the weight
`e (|ξ| - |a|)`; a step `shrink e` goes to one interlacing `a` and has the weight `e (|a| - |ξ|)`.
A word of steps gives the chains between two diagrams.  By the toggle a pair of steps
`grow α, shrink β` may be exchanged at the cost of a factor counted with the weight `α + β`, so
that the series of a word is a product of a factor not depending on the ends and the series of
the sorted word, a sum of products of two skew Jacobi–Trudi determinants.

## Main results

* `TopologicalVertex.Path.exists_sorting`: sorting a word.
* `TopologicalVertex.series_word`: the series of a word.
-/

noncomputable section

open HahnSeries

namespace TopologicalVertex

attribute [local instance] fintypeInterlaces

/-- A step of a chain, with its weight. -/
inductive Step
  | grow (e : ℤ)
  | shrink (e : ℤ)

/-- The relation of the two ends of a step. -/
def Step.Rel : Step → YoungDiagram → YoungDiagram → Prop
  | .grow _, a, ξ => Interlaces a ξ
  | .shrink _, a, ξ => Interlaces ξ a

/-- The weight of a step. -/
def Step.weight : Step → YoungDiagram → YoungDiagram → ℤ
  | .grow e, a, ξ => e * (ξ.cells.card - a.cells.card)
  | .shrink e, a, ξ => e * (a.cells.card - ξ.cells.card)

/-- The chains along a word between two diagrams. -/
def Path : List Step → YoungDiagram → YoungDiagram → Type
  | [], a, b => PLift (a = b)
  | s :: w, a, b => Σ ξ : {ξ // s.Rel a ξ}, Path w ξ.1 b

/-- The weight of a chain. -/
def Path.weight : ∀ (w : List Step) (a b : YoungDiagram), Path w a b → ℤ
  | [], _, _, _ => 0
  | s :: w, a, b, p => s.weight a p.1.1 + Path.weight w p.1.1 b p.2

/-- A word may be replaced by another at the cost of a factor `K` independent of the ends. -/
def Reduces (w w' : List Step) : Prop :=
  ∃ (K : Type) (k : K → ℤ), Admissible k ∧ ∀ a b, ∃ e : Path w a b ≃ K × Path w' a b,
    ∀ p, Path.weight w a b p = k (e p).1 + Path.weight w' a b (e p).2

/-- Every word reduces to itself. -/
theorem Reduces.refl (w : List Step) : Reduces w w :=
  ⟨Unit, fun _ => 0, admissible_of_finite _, fun _ _ =>
    ⟨(Equiv.punitProd _).symm, fun _ => (zero_add _).symm⟩⟩

/-- Reductions compose. -/
theorem Reduces.trans {u v w : List Step} (h : Reduces u v) (h' : Reduces v w) : Reduces u w := by
  obtain ⟨K, k, hk, h⟩ := h
  obtain ⟨K', k', hk', h'⟩ := h'
  refine ⟨K × K', fun x => k x.1 + k' x.2, hk.prod hk', fun a b => ?_⟩
  obtain ⟨e, he⟩ := h a b
  obtain ⟨e', he'⟩ := h' a b
  refine ⟨(e.trans ((Equiv.refl K).prodCongr e')).trans (Equiv.prodAssoc _ _ _).symm, fun p => ?_⟩
  rw [he p, he' (e p).2, ← add_assoc]
  rfl

/-- A reduction may be made behind a step. -/
theorem Reduces.cons {w w' : List Step} (h : Reduces w w') (s : Step) :
    Reduces (s :: w) (s :: w') := by
  obtain ⟨K, k, hk, h⟩ := h
  choose e he using h
  refine ⟨K, k, hk, fun a b => ⟨?_, fun p => ?_⟩⟩
  · exact
      { toFun := fun p => ((e p.1.1 b p.2).1, ⟨p.1, (e p.1.1 b p.2).2⟩)
        invFun := fun q => ⟨q.2.1, (e q.2.1.1 b).symm (q.1, q.2.2)⟩
        left_inv := fun p => by
          obtain ⟨ξ, p⟩ := p
          exact congrArg (Sigma.mk ξ) ((e ξ.1 b).symm_apply_apply p)
        right_inv := fun q => by
          obtain ⟨x, ξ, p⟩ := q
          simp }
  · change s.weight a p.1.1 + Path.weight w p.1.1 b p.2 =
      k (e p.1.1 b p.2).1 + (s.weight a p.1.1 + Path.weight w' p.1.1 b (e p.1.1 b p.2).2)
    rw [he]
    ring

/-- The exchange of a growing and a shrinking step at the head of a word. -/
def swapEquiv (α β : ℤ) (w : List Step) (a b : YoungDiagram) :
    Path (.grow α :: .shrink β :: w) a b ≃ ℕ × Path (.shrink β :: .grow α :: w) a b where
  toFun p :=
    let q := toggle a p.2.1.1 ⟨p.1.1, p.1.2, p.2.1.2⟩
    (q.1, ⟨⟨q.2.1, q.2.2.1⟩, ⟨⟨p.2.1.1, q.2.2.2⟩, p.2.2⟩⟩)
  invFun x :=
    let ξ := (toggle a x.2.2.1.1).symm (x.1, ⟨x.2.1.1, x.2.1.2, x.2.2.1.2⟩)
    ⟨⟨ξ.1, ξ.2.1⟩, ⟨⟨x.2.2.1.1, ξ.2.2⟩, x.2.2.2⟩⟩
  left_inv p := by
    obtain ⟨⟨ξ, hξ⟩, ⟨⟨η, hη⟩, p⟩⟩ := p
    dsimp only
    have h := (toggle a η).symm_apply_apply ⟨ξ, hξ, hη⟩
    generalize hz : toggle a η ⟨ξ, hξ, hη⟩ = z at h
    refine Sigma.ext (Subtype.ext (congrArg Subtype.val h :)) ?_
    have hv : ((toggle a η).symm (z.1, ⟨z.2.1, z.2.2.1, z.2.2.2⟩)).1 = ξ := congrArg Subtype.val h
    subst hv
    rfl
  right_inv x := by
    obtain ⟨k, ⟨η, hη⟩, ⟨η', hη'⟩, p⟩ := x
    dsimp only
    have h := (toggle a η').apply_symm_apply (k, ⟨η, hη, hη'⟩)
    generalize hz : (toggle a η').symm (k, ⟨η, hη, hη'⟩) = z at h
    have hk : (toggle a η' ⟨z.1, z.2.1, z.2.2⟩).1 = k := congrArg Prod.fst h
    have hv : (toggle a η' ⟨z.1, z.2.1, z.2.2⟩).2.1 = η := congrArg (fun q => q.2.1) h
    subst hk hv
    rfl

/-- A growing step passes a shrinking one. -/
theorem Reduces.swap {α β : ℤ} (h : 0 < α + β) (w : List Step) :
    Reduces (.grow α :: .shrink β :: w) (.shrink β :: .grow α :: w) := by
  refine ⟨ℕ, fun k => (k : ℤ) * (α + β), fun n => ?_, fun a b => ⟨swapEquiv α β w a b, fun p => ?_⟩⟩
  · refine (Finset.range (n.toNat + 1)).finite_toSet.subset fun k hk => ?_
    simp only [Set.mem_ofPred_eq] at hk
    have : (k : ℤ) ≤ k * (α + β) := le_mul_of_one_le_right k.cast_nonneg h
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · obtain ⟨⟨ξ, hξ⟩, ⟨⟨η, hη⟩, p⟩⟩ := p
    have hc := card_toggle (μ := a) (μ' := η) ⟨ξ, hξ, hη⟩
    simp only [Path.weight, Step.weight, swapEquiv]
    have hc' : (ξ.cells.card : ℤ) + ((toggle a η ⟨ξ, hξ, hη⟩).2.1.cells.card : ℤ) =
        ((toggle a η ⟨ξ, hξ, hη⟩).1 : ℤ) + a.cells.card + η.cells.card := by exact_mod_cast hc
    linear_combination (α + β) * hc'

/-- The exponents of the shrinking steps. -/
def shrinks : List Step → List ℤ
  | [] => []
  | .grow _ :: w => shrinks w
  | .shrink e :: w => e :: shrinks w

/-- The exponents of the growing steps. -/
def grows : List Step → List ℤ
  | [] => []
  | .grow e :: w => e :: grows w
  | .shrink _ :: w => grows w

/-- The word with the shrinking steps first. -/
def sorted (w : List Step) : List Step :=
  (shrinks w).map .shrink ++ (grows w).map .grow

/-- Each growing step and each later shrinking step have exponents of positive sum. -/
def Good : List Step → Prop
  | [] => True
  | .grow α :: w => (∀ β ∈ shrinks w, 0 < α + β) ∧ Good w
  | .shrink _ :: w => Good w

/-- A growing step passes a block of shrinking ones. -/
theorem Reduces.pass {α : ℤ} : ∀ (S : List ℤ) (T : List Step), (∀ β ∈ S, 0 < α + β) →
    Reduces (.grow α :: (S.map .shrink ++ T)) (S.map .shrink ++ .grow α :: T)
  | [], _, _ => Reduces.refl _
  | β :: S, T, h =>
    (Reduces.swap (h β List.mem_cons_self) _).trans
      ((Reduces.pass S T fun b hb => h b (List.mem_cons_of_mem β hb)).cons _)

/-- **Sorting a word.** -/
theorem Path.exists_sorting : ∀ {w : List Step}, Good w → Reduces w (sorted w)
  | [], _ => Reduces.refl _
  | .shrink b :: w, h => (Path.exists_sorting (w := w) h).cons (.shrink b)
  | .grow a :: w, h => ((Path.exists_sorting (w := w) h.2).cons (.grow a)).trans
      (Reduces.pass (shrinks w) ((grows w).map .grow) h.1)

/-! ### The series of the sorted word -/

/-- The complete functions of the monomials `t ^ e`, for `e` in a list. -/
def hList (l : List ℤ) (k : ℕ) : LaurentSeries ℚ :=
  PowerSeries.coeff k (l.map fun e => JacobiTrudi.geomSeries (single e (1 : ℚ))).prod

/-- The complete function of degree zero. -/
theorem hList_zero (l : List ℤ) : hList l 0 = 1 := by
  rw [hList, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_list_prod, List.map_map]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  simp [JacobiTrudi.geomSeries]

/-- The complete functions of positive degree of the empty list vanish. -/
theorem hList_nil_succ (k : ℕ) : hList [] (k + 1) = 0 := by
  simp [hList, PowerSeries.coeff_one]

/-- One more monomial. -/
theorem hList_cons_succ (e : ℤ) (l : List ℤ) (k : ℕ) :
    hList (e :: l) (k + 1) = hList l (k + 1) + single e (1 : ℚ) * hList (e :: l) k := by
  set P := (l.map fun e => JacobiTrudi.geomSeries (single e (1 : ℚ))).prod
  set G := JacobiTrudi.geomSeries (single e (1 : ℚ))
  have h : (G * P) * (1 - PowerSeries.C (single e (1 : ℚ)) * PowerSeries.X) = P := by
    rw [mul_comm G, mul_assoc, JacobiTrudi.geomSeries_mul, mul_one]
  have h1 := congrArg (PowerSeries.coeff (k + 1)) h
  rw [mul_sub, mul_one, map_sub, mul_left_comm, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_mul_X] at h1
  simp only [hList, List.map_cons, List.prod_cons]
  linear_combination h1

/-- The complete functions do not depend on the order. -/
theorem hList_perm {l l' : List ℤ} (h : l.Perm l') (k : ℕ) : hList l k = hList l' k := by
  rw [hList, hList, (h.map _).prod_eq]

/-- The skew Schur function of the monomials of a list. -/
def listSkew (l : List ℤ) (μ η : YoungDiagram) : LaurentSeries ℚ :=
  skewDet (hList l) (max (μ.colLen 0) (η.colLen 0)) μ η

/-- The skew function at any size covering the rows. -/
theorem listSkew_eq (l : List ℤ) {μ η : YoungDiagram} {L : ℕ} (hμ : μ.colLen 0 ≤ L)
    (hη : η.colLen 0 ≤ L) : listSkew l μ η = skewDet (hList l) L μ η := by
  obtain ⟨d, rfl⟩ : ∃ d, L = max (μ.colLen 0) (η.colLen 0) + d :=
    ⟨L - max (μ.colLen 0) (η.colLen 0), by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, skewDet_succ (hList_zero l) (by omega) (by omega),
      ← ih (by omega) (by omega)]

/-- The skew function vanishes unless the diagrams are nested. -/
theorem listSkew_eq_zero (l : List ℤ) {μ η : YoungDiagram} (h : ¬ η ≤ μ) :
    listSkew l μ η = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, μ.rowLen i < η.rowLen i := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    refine h (YoungDiagram.cells_subset_iff.1 fun ⟨i, j⟩ hx => ?_)
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hx ⊢
    exact lt_of_lt_of_le hx (hcon i)
  refine skewDet_eq_zero_of_lt _ ?_ hi
  by_contra hge
  rw [rowLen_eq_zero (μ := η) (by omega)] at hi
  omega

/-- The skew function of no variables. -/
theorem listSkew_nil (μ η : YoungDiagram) [Decidable (μ = η)] :
    listSkew [] μ η = if μ = η then 1 else 0 :=
  skewDet_delta (hList_zero _) hList_nil_succ (le_max_left _ _) (le_max_right _ _)

/-- The branching rule of the skew functions. -/
theorem listSkew_cons (e : ℤ) (l : List ℤ) (μ η : YoungDiagram) :
    listSkew (e :: l) μ η = ∑ κ : {κ : YoungDiagram // Interlaces κ μ},
      single (e * ((μ.cells.card : ℤ) - κ.1.cells.card)) (1 : ℚ) * listSkew l κ.1 η := by
  rw [listSkew, skewDet_branching (h := hList l) (z := single e (1 : ℚ))
    (by rw [hList_zero, hList_zero]) (hList_cons_succ e l) (le_max_left _ _)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [single_pow, one_pow, listSkew_eq l ((colLen_zero_mono κ.2.le).trans (le_max_left _ _))
    (le_max_right _ _), nsmul_eq_mul, Nat.cast_sub (Finset.card_le_card
      (YoungDiagram.cells_subset_iff.2 κ.2.le)), mul_comm e]

/-- The skew functions do not depend on the order of the variables. -/
theorem listSkew_perm {l l' : List ℤ} (h : l.Perm l') (μ η : YoungDiagram) :
    listSkew l μ η = listSkew l' μ η := by
  rw [listSkew, listSkew]
  congr 1
  funext k
  exact hList_perm h k

/-- The chains along no steps. -/
theorem series_path_nil (a b : YoungDiagram) [Decidable (a = b)] :
    Admissible (Path.weight [] a b) ∧ series (Path.weight [] a b) = if a = b then 1 else 0 := by
  have h0 : Path.weight [] a b = fun _ => 0 := rfl
  rw [h0]
  split_ifs with he
  · have : Fintype (Path [] a b) :=
      { elems := {PLift.up he}, complete := fun x => Finset.mem_singleton.2 rfl }
    refine ⟨admissible_of_finite _, ?_⟩
    rw [series_eq_sum]
    rw [Fintype.sum_eq_single (f := fun _ : Path [] a b => single (0 : ℤ) (1 : ℚ)) ⟨he⟩
      fun x hx => absurd rfl hx]
    rfl
  · have : IsEmpty (Path [] a b) := ⟨fun x => he x.down⟩
    have : Fintype (Path [] a b) := Fintype.ofIsEmpty
    refine ⟨admissible_of_finite _, ?_⟩
    rw [series_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]

/-- The chains behind a step with finitely many targets. -/
theorem series_path_cons (s : Step) (w : List Step) (a b : YoungDiagram)
    [Fintype {ξ // s.Rel a ξ}] (h : ∀ ξ, Admissible (Path.weight w ξ b)) :
    Admissible (Path.weight (s :: w) a b) ∧ series (Path.weight (s :: w) a b) =
      ∑ ξ : {ξ // s.Rel a ξ}, single (s.weight a ξ.1) (1 : ℚ) * series (Path.weight w ξ.1 b) := by
  have hc : ∀ ξ : {ξ // s.Rel a ξ},
      Admissible fun p : Path w ξ.1 b => Path.weight w ξ.1 b p + s.weight a ξ.1 :=
    fun ξ => (h ξ.1).add_const _
  have he : Path.weight (s :: w) a b = fun p : Σ ξ : {ξ // s.Rel a ξ}, Path w ξ.1 b =>
      Path.weight w p.1.1 b p.2 + s.weight a p.1.1 := funext fun p => add_comm _ _
  refine ⟨he ▸ Admissible.sigma hc, ?_⟩
  rw [he]
  refine (series_sigma hc).trans (Finset.sum_congr rfl fun ξ _ => ?_)
  rw [series_add_const (h ξ.1), mul_comm]

/-- The chains along growing steps, from the smaller end. -/
theorem series_path_grow : ∀ (G : List ℤ) (a b : YoungDiagram),
    Admissible (Path.weight (G.map .grow) a b) ∧
      series (Path.weight (G.map .grow) a b) = listSkew G b a := by
  suffices H : ∀ (G : List ℤ), ∀ a b : YoungDiagram,
      ∃ e : Path (G.map Step.grow) a b ≃ Path (G.reverse.map Step.shrink) b a,
        ∀ p, Path.weight _ _ _ (e p) = Path.weight _ _ _ p by
    have S : ∀ (l : List ℤ) (a b : YoungDiagram), Admissible (Path.weight (l.map .shrink) a b) ∧
        series (Path.weight (l.map .shrink) a b) = listSkew l a b := by
      classical
      intro l
      induction l with
      | nil =>
        intro a b
        rw [listSkew_nil]
        exact series_path_nil a b
      | cons e l ih =>
        intro a b
        let : Fintype {ξ // (Step.shrink e).Rel a ξ} := fintypeInterlaces a
        obtain ⟨h1, h2⟩ := series_path_cons (.shrink e) (l.map .shrink) a b fun ξ => (ih ξ b).1
        refine ⟨h1, ?_⟩
        rw [List.map_cons, h2, listSkew_cons]
        exact Fintype.sum_congr _ _ fun ξ => by rw [(ih ξ.1 b).2]; rfl
    intro G a b
    obtain ⟨e, he⟩ := H G a b
    obtain ⟨h1, h2⟩ := series_congr e.symm (v := Path.weight (G.map .grow) a b)
      (fun p => by rw [← he, e.apply_symm_apply]) (S G.reverse b a).1
    refine ⟨h1, ?_⟩
    rw [h2, (S G.reverse b a).2, listSkew_perm (List.reverse_perm G)]
  -- moving the first step of one word to the end of the other
  have snoc : ∀ (u : List Step) (s : Step) (a b : YoungDiagram),
      ∃ e : Path (u ++ [s]) a b ≃ Σ κ : {κ // s.Rel κ b}, Path u a κ.1,
        ∀ p, Path.weight _ _ _ p = Path.weight _ _ _ (e p).2 + s.weight (e p).1.1 b := by
    intro u
    induction u with
    | nil =>
      intro s a b
      refine ⟨
        { toFun := fun p => ⟨⟨a, p.2.down ▸ p.1.2⟩, ⟨rfl⟩⟩
          invFun := fun q => ⟨⟨b, q.2.down ▸ q.1.2⟩, ⟨rfl⟩⟩
          left_inv := fun p => by obtain ⟨⟨ξ, hξ⟩, ⟨h⟩⟩ := p; cases h; rfl
          right_inv := fun q => by obtain ⟨⟨κ, hκ⟩, ⟨h⟩⟩ := q; cases h; rfl }, fun p => ?_⟩
      obtain ⟨⟨ξ, hξ⟩, ⟨h⟩⟩ := p
      cases h
      change _ + 0 = 0 + _
      rw [add_zero, zero_add]
      rfl
    | cons t u ih =>
      intro s a b
      choose e he using fun ξ : YoungDiagram => ih s ξ b
      refine ⟨
        { toFun := fun p => ⟨(e p.1.1 p.2).1, ⟨p.1, (e p.1.1 p.2).2⟩⟩
          invFun := fun q => ⟨q.2.1, (e q.2.1.1).symm ⟨q.1, q.2.2⟩⟩
          left_inv := fun p => by
            obtain ⟨ξ, p⟩ := p
            exact congrArg (Sigma.mk ξ) ((e ξ.1).symm_apply_apply p)
          right_inv := fun q => by
            obtain ⟨κ, ξ, p⟩ := q
            dsimp only
            have h := (e ξ.1).apply_symm_apply ⟨κ, p⟩
            generalize e ξ.1 ((e ξ.1).symm ⟨κ, p⟩) = z at h
            subst h
            rfl }, fun p => ?_⟩
      obtain ⟨ξ, p⟩ := p
      change t.weight a ξ.1 + Path.weight _ _ _ p =
        t.weight a ξ.1 + Path.weight _ _ _ (e ξ.1 p).2 + _
      exact (congrArg (t.weight a ξ.1 + ·) (he ξ.1 p)).trans (add_assoc _ _ _).symm
  intro G
  induction G with
  | nil =>
    intro a b
    exact ⟨Equiv.plift.trans ((Equiv.ofIff eq_comm).trans Equiv.plift.symm), fun _ => rfl⟩
  | cons g G ih =>
    intro a b
    obtain ⟨s, hs⟩ := snoc (G.reverse.map .shrink) (.shrink g) b a
    choose e he using fun ξ : YoungDiagram => ih ξ b
    have hw : (g :: G).reverse.map Step.shrink = G.reverse.map .shrink ++ [.shrink g] := by
      rw [List.reverse_cons, List.map_append]
      rfl
    rw [hw, List.map_cons]
    let e' : Path (.grow g :: G.map .grow) a b ≃
        Σ κ : {κ // (Step.shrink g).Rel κ a}, Path (G.reverse.map .shrink) b κ.1 :=
      { toFun := fun p => ⟨p.1, e p.1.1 p.2⟩
        invFun := fun q => ⟨q.1, (e q.1.1).symm q.2⟩
        left_inv := fun p => by
          obtain ⟨ξ, p⟩ := p
          exact congrArg (Sigma.mk ξ) ((e ξ.1).symm_apply_apply p)
        right_inv := fun q => by
          obtain ⟨ξ, p⟩ := q
          exact congrArg (Sigma.mk ξ) ((e ξ.1).apply_symm_apply p) }
    refine ⟨e'.trans s.symm, fun p => ?_⟩
    have h := hs (s.symm (e' p))
    rw [s.apply_symm_apply] at h
    refine h.trans ?_
    obtain ⟨ξ, p⟩ := p
    change Path.weight _ _ _ (e ξ.1 p) + Step.weight (.shrink g) ξ.1 a =
      Step.weight (.grow g) a ξ.1 + Path.weight _ _ _ p
    rw [he, add_comm]
    rfl

/-- An enumeration of the diagrams inside a given one. -/
@[reducible] def fintypeLe (μ : YoungDiagram) : Fintype {κ : YoungDiagram // κ ≤ μ} :=
  Fintype.ofFinite _

attribute [local instance] fintypeLe

/-- The chains along shrinking and then growing steps. -/
theorem series_path_sorted (G : List ℤ) : ∀ (S : List ℤ) (a b : YoungDiagram),
    Admissible (Path.weight (S.map .shrink ++ G.map .grow) a b) ∧
      series (Path.weight (S.map .shrink ++ G.map .grow) a b) =
        ∑ η : {η // η ≤ a}, listSkew S a η.1 * listSkew G b η.1
  | [], a, b => by
    classical
    obtain ⟨h1, h2⟩ := series_path_grow G a b
    refine ⟨h1, ?_⟩
    rw [List.map_nil, List.nil_append, h2, Finset.sum_eq_single ⟨a, le_rfl⟩
      (fun η _ hη => by
        rw [listSkew_nil, if_neg (fun h => hη (Subtype.ext h.symm)), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), listSkew_nil, if_pos rfl, one_mul]
  | e :: S, a, b => by
    classical
    let : Fintype {ξ // (Step.shrink e).Rel a ξ} := fintypeInterlaces a
    obtain ⟨h1, h2⟩ := series_path_cons (.shrink e) (S.map .shrink ++ G.map .grow) a b
      fun ξ => (series_path_sorted G S ξ b).1
    refine ⟨h1, ?_⟩
    rw [List.map_cons, List.cons_append, h2,
      Fintype.sum_congr _ _ fun ξ => by rw [(series_path_sorted G S ξ.1 b).2]]
    simp only [listSkew_cons, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := (Finset.univ : Finset {η // η ≤ a}))]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    refine Finset.sum_bij_ne_zero (fun η _ _ => ⟨η.1, η.2.trans (Interlaces.le ξ.2)⟩)
      (fun η _ _ => Finset.mem_univ _)
      (fun η _ _ η' _ _ h => Subtype.ext (congrArg Subtype.val h :)) (fun η _ hne => ?_)
      fun η _ _ => rfl
    refine ⟨⟨η.1, ?_⟩, Finset.mem_univ _, hne, rfl⟩
    by_contra hle
    exact hne (by rw [listSkew_eq_zero S hle]; simp)

/-- The sum over the middle diagrams of a sorted word. -/
def sortedSum (w : List Step) (a b : YoungDiagram) : LaurentSeries ℚ :=
  ∑ η : {η // η ≤ a}, listSkew (shrinks w) a η.1 * listSkew (grows w) b η.1

/-- **The series of a word**: that of the word between empty diagrams times the sum for the
sorted word. -/
theorem series_word {w : List Step} (hw : Good w) :
    ∀ a b, Admissible (Path.weight w a b) ∧
      series (Path.weight w a b) = series (Path.weight w ⊥ ⊥) * sortedSum w a b := by
  obtain ⟨K, k, hk, h⟩ := Path.exists_sorting hw
  have H : ∀ a b, Admissible (Path.weight w a b) ∧
      series (Path.weight w a b) = series k * sortedSum w a b := by
    intro a b
    obtain ⟨e, he⟩ := h a b
    obtain ⟨hsa, hss⟩ := series_path_sorted (grows w) (shrinks w) a b
    obtain ⟨h1, h2⟩ := series_congr e.symm (v := Path.weight w a b)
      (fun q => by rw [he, e.apply_symm_apply]; rfl) (hk.prod hsa)
    refine ⟨h1, ?_⟩
    exact h2.trans ((series_prod hk hsa).trans (congrArg (series k * ·) hss))
  have hbot : sortedSum w ⊥ ⊥ = 1 := by
    have h0 : ∀ l, listSkew l (⊥ : YoungDiagram) ⊥ = 1 := fun l => by
      have hc : (⊥ : YoungDiagram).colLen 0 ≤ 0 := le_of_forall_lt fun i hi =>
        absurd (YoungDiagram.mem_iff_lt_colLen.2 hi) (YoungDiagram.notMem_bot _)
      rw [listSkew_eq l hc hc]
      exact Matrix.det_fin_zero
    have hu : ∀ η : {η : YoungDiagram // η ≤ ⊥}, η = ⟨⊥, le_rfl⟩ := fun η =>
      Subtype.ext (le_antisymm η.2 bot_le)
    rw [sortedSum, Fintype.sum_eq_single (⟨⊥, le_rfl⟩ : {η : YoungDiagram // η ≤ ⊥})
      fun η hη => absurd (hu η) hη]
    rw [h0, h0, one_mul]
  intro a b
  refine ⟨(H a b).1, ?_⟩
  rw [(H a b).2, (H ⊥ ⊥).2, hbot, mul_one]

end TopologicalVertex
