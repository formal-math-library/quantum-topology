import Canon.Lemmas.SSet.JoyalHorn.Dual
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Extending a homotopy backwards along an invertible edge

In a quasicategory a map given on `(Λ[1, 1] ⊗ Δ[n]) ∪ (Δ[1] ⊗ ∂Δ[n])`, `n ≥ 1`, extends over
`Δ[1] ⊗ Δ[n]` when its edge over the last vertex of `Δ[n]` is invertible. The simplices of the
prism that change the first coordinate after the vertex `j` are attached for `j = 0, …, n`; all
their horns are inner but the last, which has the invertible edge as its last edge.

## Main result

* `SSet.EdgeExtension.exists_lift_prism_of_fills`: over an inner fibration, when horns at the last
  vertex on the last edge fill; `SSet.EdgeExtension.exists_lift_prism`: when it is invertible.
* `SSet.EdgeExtension.exists_extension_prism`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace SSet.EdgeExtension

variable {n : ℕ}

/-- The simplex of dimension `n + 1` of the prism that changes the first coordinate after the
vertex `j`. -/
noncomputable def prismSimplex (j : Fin (n + 1)) :
    (Δ[n + 1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[n] :=
  lift (stdSimplex.map (SimplexCategory.Hom.mk
    ⟨fun i => if i.val ≤ j.val then 0 else 1, fun a b hab => by
      have hab' : a.val ≤ b.val := hab
      dsimp only
      split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | (exfalso; omega)⟩))
    (stdSimplex.σ j)

/-- The first coordinate of a vertex of a simplex of the prism. -/
theorem prismSimplex_fst (j : Fin (n + 1)) {m : SimplexCategoryᵒᵖ}
    (y : (Δ[n + 1] : SSet.{u}).obj m) (l : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom ((prismSimplex j).app m y).1 l =
      if (stdSimplex.asOrderHom y l).val ≤ j.val then 0 else 1 := rfl

/-- The second coordinate of a vertex of a simplex of the prism. -/
theorem prismSimplex_snd (j : Fin (n + 1)) {m : SimplexCategoryᵒᵖ}
    (y : (Δ[n + 1] : SSet.{u}).obj m) (l : Fin (m.unop.len + 1)) :
    (stdSimplex.asOrderHom ((prismSimplex j).app m y).2 l).val =
      if (stdSimplex.asOrderHom y l).val ≤ j.val then (stdSimplex.asOrderHom y l).val
      else (stdSimplex.asOrderHom y l).val - 1 := by
  change (Fin.predAbove j (stdSimplex.asOrderHom y l)).val = _
  split_ifs with h
  · rw [Fin.predAbove_of_le_castSucc _ _ h]
    rfl
  · rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge h)]
    rfl

/-- The simplices of the prism are determined by their vertices. -/
theorem prismSimplex_injective (j : Fin (n + 1)) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((prismSimplex.{u} j).app m) := fun x y h => by
  refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
    fun l => ?_)))
  have h₁ := congrArg (fun z => stdSimplex.asOrderHom z.1 l) h
  have h₂ := congrArg (fun z => (stdSimplex.asOrderHom z.2 l).val) h
  simp only [prismSimplex_fst, prismSimplex_snd] at h₁ h₂
  change stdSimplex.asOrderHom x l = stdSimplex.asOrderHom y l
  refine Fin.ext ?_
  split_ifs at h₁ h₂ with a b <;>
    first | omega | exact absurd h₁ (by decide)

/-- The part of the prism given at the start. -/
def start (n : ℕ) : (Δ[1] ⊗ Δ[n] : SSet.{u}).Subcomplex :=
  Subcomplex.unionProd.{u} Λ[1, 1] ∂Δ[n]

/-- A simplex is given at the start when its first coordinate is constant at `1` or its second
misses a vertex. -/
theorem mem_start_iff {m : SimplexCategoryᵒᵖ} (x : (Δ[1] ⊗ Δ[n] : SSet.{u}).obj m) :
    x ∈ (start n).obj m ↔ (∃ i, ∀ l, stdSimplex.asOrderHom x.2 l ≠ i) ∨
      ∀ l, stdSimplex.asOrderHom x.1 l = 1 := by
  refine (Subcomplex.mem_unionProd_iff _ _ x).trans (or_congr ?_ ?_)
  · change ¬ Function.Surjective (stdSimplex.asOrderHom x.2) ↔ _
    simp [Function.Surjective]
  · rw [mem_horn_iff]
    constructor
    · intro h l
      by_contra hl
      refine h (Set.eq_univ_of_forall fun y => ?_)
      by_cases hy : y = 1
      · exact Or.inr hy
      · exact Or.inl ⟨l, by omega⟩
    · intro h hu
      rcases (hu ▸ Set.mem_univ 0 :
        (0 : Fin 2) ∈ Set.range (stdSimplex.asOrderHom x.1) ∪ {1}) with ⟨l, hl⟩ | h₀
      · exact absurd ((h l).symm.trans hl) (by decide)
      · exact absurd h₀ (by decide)

/-- The part of the prism given at the start, with the simplices that change the first
coordinate before the vertex `j`. -/
def stage (n j : ℕ) : (Δ[1] ⊗ Δ[n] : SSet.{u}).Subcomplex where
  obj m := {x | x ∈ (start n).obj m ∨
    ∃ i : Fin (n + 1), i.val < j ∧ x ∈ (Subcomplex.range (prismSimplex i)).obj m}
  map θ := by
    rintro x (h | ⟨i, hi, h⟩)
    · exact Or.inl ((start n).map θ h)
    · exact Or.inr ⟨i, hi, (Subcomplex.range (prismSimplex i)).map θ h⟩

/-- A simplex lies in a simplex of the prism when its vertices do. -/
theorem mem_range_prismSimplex (i : Fin (n + 1)) {m : SimplexCategoryᵒᵖ}
    (x : (Δ[1] ⊗ Δ[n] : SSet.{u}).obj m)
    (h₀ : ∀ l, stdSimplex.asOrderHom x.1 l = 0 → (stdSimplex.asOrderHom x.2 l).val ≤ i.val)
    (h₁ : ∀ l, stdSimplex.asOrderHom x.1 l = 1 → i.val ≤ (stdSimplex.asOrderHom x.2 l).val) :
    x ∈ (Subcomplex.range (prismSimplex i)).obj m := by
  have hmono : Monotone fun l : Fin (m.unop.len + 1) =>
      (⟨(stdSimplex.asOrderHom x.2 l).val + (stdSimplex.asOrderHom x.1 l).val,
        by omega⟩ : Fin (n + 2)) := fun a b hab => by
    have e₁ : (stdSimplex.asOrderHom x.1 a).val ≤ (stdSimplex.asOrderHom x.1 b).val :=
      (stdSimplex.asOrderHom x.1).monotone hab
    have e₂ : (stdSimplex.asOrderHom x.2 a).val ≤ (stdSimplex.asOrderHom x.2 b).val :=
      (stdSimplex.asOrderHom x.2).monotone hab
    exact Fin.le_def.2 (by dsimp only; omega)
  refine ⟨stdSimplex.objMk ⟨_, hmono⟩, Prod.ext ?_ ?_⟩
  all_goals
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun l => ?_)))
  · change stdSimplex.asOrderHom ((prismSimplex i).app m _).1 l = stdSimplex.asOrderHom x.1 l
    rw [prismSimplex_fst]
    change (if (stdSimplex.asOrderHom x.2 l).val + (stdSimplex.asOrderHom x.1 l).val ≤ i.val
      then (0 : Fin 2) else 1) = _
    rcases Fin.exists_fin_two.1 ⟨stdSimplex.asOrderHom x.1 l, rfl⟩ with e | e
    · have := h₀ l e
      rw [e, if_pos (by simp; omega)]
    · have := h₁ l e
      rw [e, if_neg (by simp; omega)]
  · change stdSimplex.asOrderHom ((prismSimplex i).app m _).2 l = stdSimplex.asOrderHom x.2 l
    refine Fin.ext ?_
    rw [prismSimplex_snd]
    change (if (stdSimplex.asOrderHom x.2 l).val + (stdSimplex.asOrderHom x.1 l).val ≤ i.val
      then (stdSimplex.asOrderHom x.2 l).val + (stdSimplex.asOrderHom x.1 l).val
      else (stdSimplex.asOrderHom x.2 l).val + (stdSimplex.asOrderHom x.1 l).val - 1) = _
    rcases Fin.exists_fin_two.1 ⟨stdSimplex.asOrderHom x.1 l, rfl⟩ with e | e
    · have := h₀ l e
      rw [e, if_pos (by simp; omega)]
      simp
    · have := h₁ l e
      rw [e, if_neg (by simp; omega)]
      simp

/-- The new simplex of a stage meets the previous one in a horn. -/
theorem preimage_stage (j : Fin (n + 1)) :
    (stage n j.val).preimage (prismSimplex j) = (Λ[n + 1, j.succ] : Subcomplex.{u} _) := by
  ext m y
  change (prismSimplex j).app m y ∈ (stage n j.val).obj m ↔ _
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists]
  constructor
  · rintro (h | ⟨i, hi, y', hy'⟩)
    · rw [mem_start_iff] at h
      rcases h with ⟨i, hi⟩ | h
      · by_cases hij : i.val ≤ j.val
        · refine ⟨i.castSucc, fun l hl => hi l (Fin.ext ?_), fun hc => ?_⟩
          · rw [prismSimplex_snd, hl]
            simp [hij]
          · have := congrArg Fin.val hc
            simp at this
            omega
        · refine ⟨i.succ, fun l hl => hi l (Fin.ext ?_), fun hc => ?_⟩
          · rw [prismSimplex_snd, hl]
            simp only [Fin.val_succ]
            split_ifs <;> omega
          · have := congrArg Fin.val hc
            simp at this
            omega
      · refine ⟨j.castSucc, fun l hl => ?_, Fin.castSucc_lt_succ.ne⟩
        have := h l
        rw [prismSimplex_fst, hl] at this
        simp at this
    · refine ⟨j.castSucc, fun l hl => ?_, Fin.castSucc_lt_succ.ne⟩
      have e₁ := congrArg (fun z => stdSimplex.asOrderHom z.1 l) hy'
      have e₂ := congrArg (fun z => (stdSimplex.asOrderHom z.2 l).val) hy'
      simp only [prismSimplex_fst, prismSimplex_snd, hl, Fin.val_castSucc, le_refl, if_true]
        at e₁ e₂
      split_ifs at e₁ e₂ <;> first | omega | exact absurd e₁ (by decide)
  · rintro ⟨c, hc, hc'⟩
    have hc'' : c.val ≠ j.val + 1 := fun h => hc' (Fin.ext (by simpa using h))
    by_cases hcj : c.val = j.val
    · by_cases hj : j.val = 0
      · refine Or.inl ((mem_start_iff _).2 (Or.inr fun l => ?_))
        rw [prismSimplex_fst, if_neg]
        intro hle
        exact hc l (Fin.ext (by omega))
      · refine Or.inr ⟨⟨j.val - 1, by omega⟩, by dsimp only; omega,
          mem_range_prismSimplex _ _ (fun l hl => ?_) fun l hl => ?_⟩
        · rw [prismSimplex_fst] at hl
          rw [prismSimplex_snd]
          have : (stdSimplex.asOrderHom y l).val ≠ j.val := fun h => hc l (Fin.ext (by omega))
          split_ifs at hl with h
          · rw [if_pos h]
            dsimp only
            omega
          · exact absurd hl (by decide)
        · rw [prismSimplex_fst] at hl
          rw [prismSimplex_snd]
          split_ifs at hl with h
          · exact absurd hl (by decide)
          · rw [if_neg h]
            dsimp only
            omega
    · refine Or.inl ((mem_start_iff _).2 (Or.inl
        ⟨⟨if c.val < j.val then c.val else c.val - 1, by split_ifs <;> omega⟩, fun l hl => ?_⟩))
      have := congrArg Fin.val hl
      rw [prismSimplex_snd] at this
      refine hc l (Fin.ext ?_)
      dsimp only at this
      split_ifs at this <;> omega

/-- Every simplex of the prism lies in some simplex that changes the first coordinate once. -/
theorem stage_eq_top : stage.{u} n (n + 1) = ⊤ := by
  classical
  ext m x
  refine iff_of_true ?_ (Set.mem_univ _)
  by_cases h : ∀ l, stdSimplex.asOrderHom x.1 l = 1
  · exact Or.inl ((mem_start_iff x).2 (Or.inr h))
  let s := Finset.univ.filter fun l => stdSimplex.asOrderHom x.1 l = 0
  have hs : s.Nonempty := by
    obtain ⟨l, hl⟩ := not_forall.1 h
    exact ⟨l, Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right hl⟩⟩
  refine Or.inr ⟨stdSimplex.asOrderHom x.2 (s.max' hs), by omega,
    mem_range_prismSimplex _ _ (fun l hl => ?_) fun l hl => ?_⟩
  · exact Fin.le_def.1 ((stdSimplex.asOrderHom x.2).monotone
      (s.le_max' l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩)))
  · refine Fin.le_def.1 ((stdSimplex.asOrderHom x.2).monotone (le_of_not_gt fun hlt => ?_))
    have e := Fin.le_def.1 ((stdSimplex.asOrderHom x.1).monotone hlt.le)
    rw [(Finset.mem_filter.1 (s.max'_mem hs)).2, hl] at e
    exact absurd e (by decide)

variable {E S : SSet.{u}} {p : E ⟶ S} [InnerFibration p] [Quasicategory S]

/-- A horn at the last vertex over a quasicategory whose last edge is invertible has a filler
over any given simplex of the base. -/
theorem exists_filler_of_eq_last {k : ℕ} {c : Fin (k + 3)} (hc : c = Fin.last (k + 2))
    (σ : (Λ[k + 2, c] : SSet.{u}) ⟶ E) (v : (Δ[k + 2] : SSet.{u}) ⟶ S)
    (hv : σ ≫ p = Λ[k + 2, c].ι ≫ v) (e : (Λ[k + 2, c] : SSet.{u}) _⦋1⦌)
    (he₀ : (e.1 0).val = k + 1) (he₁ : (e.1 1).val = k + 2)
    (he : Nonempty (Edge.mk' (σ.app _ e)).InvStruct) :
    ∃ τ : (Δ[k + 2] : SSet.{u}) ⟶ E, Λ[k + 2, c].ι ≫ τ = σ ∧ τ ≫ p = v := by
  subst hc
  exact JoyalHorn.exists_lift_horn_last_of_isEquivalenceEdge σ v hv e he₀ he₁ he

omit [Quasicategory S] in
/-- Maps on the part given at the start extend over the prism, over any given map to the base, if
horns at the last vertex whose last edge is the edge over the last vertex fill. -/
theorem exists_lift_prism_of_fills (g : (start (n + 1) : SSet.{u}) ⟶ E)
    (v : Δ[1] ⊗ Δ[n + 1] ⟶ S) (hv : g ≫ p = (start (n + 1)).ι ≫ v)
    (hedge : ∀ x : (start.{u} (n + 1) : SSet.{u}) _⦋1⦌,
      stdSimplex.asOrderHom x.1.1 0 = 0 → stdSimplex.asOrderHom x.1.1 1 = 1 →
      (∀ l, stdSimplex.asOrderHom x.1.2 l = Fin.last _) →
        ∀ (k : ℕ) (c : Fin (k + 3)), c = Fin.last (k + 2) →
          ∀ (σ : (Λ[k + 2, c] : SSet.{u}) ⟶ E) (w : (Δ[k + 2] : SSet.{u}) ⟶ S),
            σ ≫ p = Λ[k + 2, c].ι ≫ w →
            ∀ e : (Λ[k + 2, c] : SSet.{u}) _⦋1⦌, (e.1 0).val = k + 1 → (e.1 1).val = k + 2 →
              σ.app _ e = g.app _ x →
                ∃ τ : (Δ[k + 2] : SSet.{u}) ⟶ E, Λ[k + 2, c].ι ≫ τ = σ ∧ τ ≫ p = w) :
    ∃ φ : Δ[1] ⊗ Δ[n + 1] ⟶ E, (start (n + 1)).ι ≫ φ = g ∧ φ ≫ p = v := by
  have hle : ∀ j, start.{u} (n + 1) ≤ stage (n + 1) j := fun j _ _ h => Or.inl h
  have step : ∀ j : ℕ, j ≤ n + 2 → ∃ φ : (stage (n + 1) j : SSet.{u}) ⟶ E,
      Subcomplex.homOfLE (hle j) ≫ φ = g ∧ φ ≫ p = (stage (n + 1) j).ι ≫ v := by
    intro j
    induction j with
    | zero =>
      have h₀ : stage.{u} (n + 1) 0 ≤ start (n + 1) := by
        rintro m x (h | ⟨i, hi, -⟩)
        · exact h
        · exact absurd hi (Nat.not_lt_zero _)
      exact fun _ => ⟨Subcomplex.homOfLE h₀ ≫ g, rfl, by rw [Category.assoc, hv]; rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨φ, hφ, hφv⟩ := ih (by omega)
      let i : Fin (n + 2) := ⟨j, by omega⟩
      let σ : (Λ[n + 2, i.succ] : SSet.{u}) ⟶ E :=
        Subcomplex.homOfLE (preimage_stage i).ge ≫
          (stage (n + 1) j).fromPreimage (prismSimplex i) ≫ φ
      have hσ : σ ≫ p = Λ[n + 2, i.succ].ι ≫ prismSimplex i ≫ v := by
        rw [Category.assoc, Category.assoc, hφv]
        rfl
      obtain ⟨τ, hτ, hτv⟩ : ∃ τ : (Δ[n + 2] : SSet.{u}) ⟶ E,
          Λ[n + 2, i.succ].ι ≫ τ = σ ∧ τ ≫ p = prismSimplex i ≫ v := by
        by_cases hlast : j = n + 1
        · have hi : i.succ = Fin.last (n + 2) := Fin.ext (by simp [i, hlast])
          let e : (Δ[n + 2] : SSet.{u}) _⦋1⦌ :=
            stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe
              ⟨n + 1, by omega⟩ ⟨n + 2, by omega⟩ (Nat.le_succ _))
          have heV : ∀ l, (stdSimplex.asOrderHom e l).val = n + 1 ∨
              (stdSimplex.asOrderHom e l).val = n + 2 := fun l => by
            fin_cases l
            exacts [Or.inl rfl, Or.inr rfl]
          have he : e ∈ (Λ[n + 2, i.succ] : Subcomplex.{u} _).obj _ := by
            rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
            refine ⟨0, ?_⟩
            simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists]
            refine ⟨fun l h => ?_, (Fin.succ_ne_zero _).symm⟩
            have := congrArg Fin.val h
            rcases heV l with e' | e' <;> rw [e'] at this <;> simp at this
          have hx : (prismSimplex i).app _ e ∈ (start (n + 1)).obj _ :=
            (mem_start_iff _).2 (Or.inl ⟨0, fun l h => by
              have := congrArg Fin.val h
              rw [prismSimplex_snd] at this
              rcases heV l with e' | e' <;> rw [e'] at this <;> simp [i, hlast] at this⟩)
          have heq : σ.app _ ⟨e, he⟩ = g.app _ ⟨_, hx⟩ := by
            rw [← hφ]
            rfl
          refine hedge ⟨_, hx⟩ ?_ ?_ (fun l => Fin.ext ?_) n i.succ hi σ _ hσ ⟨e, he⟩ rfl rfl heq
          · rw [prismSimplex_fst, if_pos]
            exact le_of_eq hlast.symm
          · rw [prismSimplex_fst, if_neg]
            change ¬ (n + 2 ≤ j)
            omega
          · rw [prismSimplex_snd]
            rcases heV l with e' | e' <;> rw [e'] <;> simp [i, hlast]
        · have : HasLiftingProperty (Λ[n + 2, i.succ] : Subcomplex.{u} _).ι p :=
            mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions (Fin.succ_pos i)
              (Fin.lt_def.2 (by simp [i]; omega)))
          have sq : CommSq σ (Λ[n + 2, i.succ] : Subcomplex.{u} _).ι p (prismSimplex i ≫ v) :=
            ⟨hσ⟩
          exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
      have : Mono (prismSimplex.{u} i) := by
        have : ∀ m, Mono ((prismSimplex.{u} i).app m) := fun m =>
          (mono_iff_injective _).2 (prismSimplex_injective i m)
        exact NatTrans.mono_of_mono_app _
      obtain ⟨ψ, hψ, hψv, -⟩ := JoyalHorn.exists_glue (F := p)
        (stage (n + 1) j) (prismSimplex i) φ τ
        (fun m y hy => (ConcreteCategory.congr_hom (NatTrans.congr_app hτ m)
          ⟨y, (preimage_stage i).le m hy⟩).symm)
        v hφv hτv
      have h₁ : stage (n + 1) (j + 1) ≤
          stage (n + 1) j ⊔ Subcomplex.range (prismSimplex.{u} i) := by
        rintro m x (h | ⟨i', hi', h⟩)
        · exact Or.inl (Or.inl h)
        · by_cases he : i'.val = j
          · obtain rfl : i' = i := Fin.ext he
            exact Or.inr h
          · exact Or.inl (Or.inr ⟨i', by omega, h⟩)
      refine ⟨Subcomplex.homOfLE h₁ ≫ ψ, ?_, by rw [Category.assoc, hψv]; rfl⟩
      rw [← hφ, ← hψ]
      rfl
  obtain ⟨φ, hφ, hφv⟩ := step (n + 2) le_rfl
  exact ⟨Subcomplex.lift (𝟙 _) (fun m x _ => stage_eq_top.ge m (Set.mem_univ x)) ≫ φ, hφ,
    by rw [Category.assoc, hφv]; rfl⟩

/-- Maps on the part given at the start extend over the prism, over any given map to the base, if
the edge over the last vertex is invertible. -/
theorem exists_lift_prism (g : (start (n + 1) : SSet.{u}) ⟶ E)
    (v : Δ[1] ⊗ Δ[n + 1] ⟶ S) (hv : g ≫ p = (start (n + 1)).ι ≫ v)
    (hedge : ∀ x : (start.{u} (n + 1) : SSet.{u}) _⦋1⦌,
      stdSimplex.asOrderHom x.1.1 0 = 0 → stdSimplex.asOrderHom x.1.1 1 = 1 →
      (∀ l, stdSimplex.asOrderHom x.1.2 l = Fin.last _) →
        Nonempty (Edge.mk' (g.app _ x)).InvStruct) :
    ∃ φ : Δ[1] ⊗ Δ[n + 1] ⟶ E, (start (n + 1)).ι ≫ φ = g ∧ φ ≫ p = v :=
  exists_lift_prism_of_fills g v hv fun x h₀ h₁ h₂ _ _ hc σ w hσ e e₀ e₁ he =>
    exists_filler_of_eq_last hc σ w hσ e e₀ e₁ (he ▸ hedge x h₀ h₁ h₂)

variable {K : SSet.{u}} [Quasicategory K]

/-- Maps on the part given at the start extend over the prism, if the edge over the last vertex
is invertible. -/
theorem exists_extension_prism (g : (start (n + 1) : SSet.{u}) ⟶ K)
    (hedge : ∀ x : (start.{u} (n + 1) : SSet.{u}) _⦋1⦌,
      stdSimplex.asOrderHom x.1.1 0 = 0 → stdSimplex.asOrderHom x.1.1 1 = 1 →
      (∀ l, stdSimplex.asOrderHom x.1.2 l = Fin.last _) →
        Nonempty (Edge.mk' (g.app _ x)).InvStruct) :
    ∃ φ : Δ[1] ⊗ Δ[n + 1] ⟶ K, (start (n + 1)).ι ≫ φ = g :=
  have : Quasicategory (⊤_ SSet.{u}) := by
    rw [quasicategory_iff_innerFibration, innerFibration_iff,
      Subsingleton.elim (Limits.terminal.from (⊤_ SSet.{u})) (𝟙 _)]
    exact innerFibrations.id_mem _
  let ⟨φ, hφ, _⟩ := exists_lift_prism (p := Limits.terminal.from K) g (Limits.terminal.from _)
    (Limits.terminal.hom_ext _ _) hedge
  ⟨φ, hφ⟩

end SSet.EdgeExtension
