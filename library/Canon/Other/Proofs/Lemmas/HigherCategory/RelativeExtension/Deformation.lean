import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Slices
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The degenerate part of a slice over a degenerate simplex

The slice over a simplex deforms into its part of simplices degenerate where the simplex is, as
soon as this simplex is degenerate somewhere, keeping that part.

## Main results

* `Canon.RelativeExtension.exists_deformation`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.RelativeExtension

open RelativeJoin
open CartesianMonoidalCategory (fst snd)

variable {n : ℕ}

/-- The monotone map sending a vertex onto its predecessor. -/
def collapseAt (j : Fin n) : ⦋n⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun i : Fin (n + 1) ↦ if i = j.succ then j.castSucc else i,
    fun a b (h : (a : Fin (n + 1)) ≤ b) ↦ by
      dsimp only
      rw [Fin.le_def] at h
      split_ifs with h₁ h₂ h₂ <;>
        simp only [Fin.ext_iff, Fin.val_succ, Fin.le_def, Fin.val_castSucc] at * <;> omega⟩

theorem collapseAt_succ (j : Fin n) : (collapseAt j).toOrderHom j.succ = j.castSucc :=
  if_pos rfl

theorem collapseAt_of_ne {j : Fin n} {i : Fin (n + 1)} (h : i ≠ j.succ) :
    (collapseAt j).toOrderHom i = i :=
  if_neg h

/-- The vertex onto which the runs of a set of steps collapse. -/
def runStart (S : Finset (Fin n)) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if ∃ j ∈ S, (j : ℕ) = i then runStart S i else i + 1

theorem runStart_le (S : Finset (Fin n)) : ∀ i, runStart S i ≤ i
  | 0 => le_rfl
  | i + 1 => by
    rw [runStart]
    split_ifs
    exacts [(runStart_le S i).trans (Nat.le_succ i), le_rfl]

theorem runStart_mono (S : Finset (Fin n)) : Monotone (runStart S) :=
  monotone_nat_of_le_succ fun i ↦ by
    rw [runStart]
    split_ifs
    exacts [le_rfl, (runStart_le S i).trans (Nat.le_succ i)]

/-- The monotone map collapsing the runs of a set of steps. -/
def collapseRuns (S : Finset (Fin n)) : ⦋n⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun i : Fin (n + 1) ↦
    (⟨runStart S i, lt_of_le_of_lt (runStart_le S i) i.isLt⟩ : Fin (n + 1)),
    fun _ _ h ↦ runStart_mono S h⟩

theorem collapseAt_comp_collapseRuns {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) :
    collapseAt j ≫ collapseRuns S = collapseRuns S := hom_ext fun i ↦ by
  show (collapseRuns S).toOrderHom ((collapseAt j).toOrderHom i) = _
  by_cases h : i = j.succ
  · subst h
    rw [collapseAt_succ]
    refine Fin.ext ?_
    show runStart S (j : ℕ) = runStart S ((j : ℕ) + 1)
    conv_rhs => rw [runStart, if_pos ⟨j, hj, rfl⟩]
  · rw [collapseAt_of_ne h]

theorem collapseRuns_empty : collapseRuns (∅ : Finset (Fin n)) = 𝟙 _ :=
  hom_ext fun i ↦ Fin.ext <| by
    show runStart ∅ (i : ℕ) = i
    generalize (i : ℕ) = k
    cases k <;> simp [runStart]

theorem collapseRuns_insert {S : Finset (Fin n)} {m : Fin n} (hm : ∀ j ∈ S, j < m) :
    collapseRuns (insert m S) = collapseAt m ≫ collapseRuns S := hom_ext fun i ↦ by
  show _ = (collapseRuns S).toOrderHom ((collapseAt m).toOrderHom i)
  have key : ∀ k : ℕ, k ≤ (m : ℕ) → runStart (insert m S) k = runStart S k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runStart, runStart, ih (by omega)]
      have : (∃ j ∈ insert m S, (j : ℕ) = k) ↔ ∃ j ∈ S, (j : ℕ) = k := by
        simp only [Finset.mem_insert, exists_eq_or_imp, or_iff_right_iff_imp]
        omega
      simp only [this]
  by_cases h : i = m.succ
  · subst h
    rw [collapseAt_succ]
    refine Fin.ext ?_
    show runStart (insert m S) ((m : ℕ) + 1) = runStart S (m : ℕ)
    rw [runStart, if_pos ⟨m, Finset.mem_insert_self _ _, rfl⟩, key _ le_rfl]
  · rw [collapseAt_of_ne h]
    refine Fin.ext ?_
    show runStart (insert m S) (i : ℕ) = runStart S (i : ℕ)
    rcases le_or_gt (i : ℕ) m with hi | hi
    · exact key _ hi
    · have hi' : (m : ℕ) + 1 < i := by
        have : (i : ℕ) ≠ m + 1 := fun e ↦ h (Fin.ext e)
        omega
      obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
      rw [hk, runStart, runStart, if_neg, if_neg]
      · rintro ⟨j, hj, e⟩
        have := hm j hj
        rw [Fin.lt_def] at this
        omega
      · rintro ⟨j, hj, e⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · omega
        · have := hm j hj
          rw [Fin.lt_def] at this
          omega

theorem collapseRuns_zero (S : Finset (Fin n)) :
    (collapseRuns S).toOrderHom 0 = 0 :=
  rfl

theorem rightMap_comp {k l : ℕ} (w : ⦋l⦌ ⟶ ⦋k⦌) (v : ⦋k⦌ ⟶ ⦋n⦌) (a : SimplexCategory) :
    rightMap w a ≫ rightMap v a = rightMap (w ≫ v) a :=
  hom_ext fun z ↦ by
    show rightFun v (rightFun w z) = rightFun (w ≫ v) z
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := l) z
    · rw [rightFun_left, rightFun_left, rightFun_left]
    · rw [rightFun_right, rightFun_right, rightFun_right]
      rfl

theorem rightMap_id (a : SimplexCategory) : rightMap (𝟙 ⦋n⦌) a = 𝟙 _ :=
  hom_ext fun z ↦ by
    show rightFun (𝟙 ⦋n⦌) z = z
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := n) z
    exacts [rightFun_left _ i, rightFun_right _ i]

theorem exists_mem_of_mem_iSup {K : SSet.{u}} {ι : Type*} {S : ι → K.Subcomplex}
    {m : SimplexCategoryᵒᵖ} {x : K.obj m} (h : x ∈ (⨆ i, S i : K.Subcomplex).obj m) :
    ∃ i, x ∈ (S i).obj m :=
  Set.mem_iUnion.1 (by simpa using h)

theorem eq_of_mem_horn_last {m : SimplexCategoryᵒᵖ} {s : (Δ[1] : SSet.{u}).obj m}
    (h : s ∈ (Λ[1, Fin.last 1] : SSet.Subcomplex.{u} _).obj m) :
    s = SSet.stdSimplex.const 1 1 m := by
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun l ↦ ?_)))
  by_contra hl
  refine h (Set.eq_univ_of_forall fun z ↦ ?_)
  fin_cases z
  · refine Or.inl ⟨l, ?_⟩
    change SSet.stdSimplex.asOrderHom s l = 0
    exact (Fin.eq_zero_or_eq_succ _).resolve_right fun ⟨i, hi⟩ ↦ hl (hi.trans (by
      rw [Subsingleton.elim i 0]; rfl))
  · exact Or.inr rfl

/-- Along a trivial fibration, a homotopy over a constant one on a part extends. -/
theorem exists_homotopy_extend {K E Z : SSet.{u}} {p : E ⟶ Z}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (A : K.Subcomplex) {f g : K ⟶ E}
    (hfg : f ≫ p = g ≫ p) (H : (A : SSet.{u}) ⊗ Δ[1] ⟶ E) (h₀ : SSet.ι₀ ≫ H = A.ι ≫ f)
    (h₁ : SSet.ι₁ ≫ H = A.ι ≫ g) (hH : H ≫ p = fst _ _ ≫ A.ι ≫ f ≫ p) :
    ∃ G : K ⊗ Δ[1] ⟶ E, SSet.ι₀ ≫ G = f ∧ SSet.ι₁ ≫ G = g ∧ G ≫ p = fst _ _ ≫ f ≫ p ∧
      A.ι ▷ Δ[1] ≫ G = H := by
  let W : Option Bool → SSet.{u}
    | none => (A : SSet.{u}) ⊗ Δ[1]
    | some _ => K
  let a : ∀ i, W i ⟶ K ⊗ Δ[1]
    | none => A.ι ▷ Δ[1]
    | some false => SSet.ι₀
    | some true => SSet.ι₁
  let φ : ∀ i, W i ⟶ E
    | none => H
    | some false => f
    | some true => g
  obtain ⟨G, hG, hG'⟩ := SSet.exists_lift_of_family hp a φ (fst _ _ ≫ f ≫ p)
    (fun i ↦ match i with
      | none => hH
      | some false => rfl
      | some true => hfg.symm)
    fun i j m z z' hzz' ↦ by
      match i, j, z, z', hzz' with
      | none, none, z, z', hzz' =>
        obtain rfl : z = z' := Prod.ext (Subtype.ext (congrArg Prod.fst hzz'))
          (congrArg (fun r : (K ⊗ Δ[1] : SSet.{u}).obj m ↦ r.2) hzz')
        rfl
      | none, some false, ⟨⟨v, h⟩, s⟩, z', hzz' =>
        obtain rfl : v = z' := congrArg Prod.fst hzz'
        obtain rfl : s = SSet.stdSimplex.const 1 0 m := congrArg Prod.snd hzz'
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) ⟨v, h⟩
      | none, some true, ⟨⟨v, h⟩, s⟩, z', hzz' =>
        obtain rfl : v = z' := congrArg Prod.fst hzz'
        obtain rfl : s = SSet.stdSimplex.const 1 1 m := congrArg Prod.snd hzz'
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) ⟨v, h⟩
      | some false, none, z, ⟨⟨v, h⟩, s⟩, hzz' =>
        obtain rfl : v = z := congrArg Prod.fst hzz'.symm
        obtain rfl : s = SSet.stdSimplex.const 1 0 m := congrArg Prod.snd hzz'.symm
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) ⟨v, h⟩).symm
      | some true, none, z, ⟨⟨v, h⟩, s⟩, hzz' =>
        obtain rfl : v = z := congrArg Prod.fst hzz'.symm
        obtain rfl : s = SSet.stdSimplex.const 1 1 m := congrArg Prod.snd hzz'.symm
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) ⟨v, h⟩).symm
      | some false, some false, z, z', hzz' =>
        obtain rfl : z = z' := congrArg Prod.fst hzz'
        rfl
      | some true, some true, z, z', hzz' =>
        obtain rfl : z = z' := congrArg Prod.fst hzz'
        rfl
      | some false, some true, z, z', hzz' =>
        exact absurd (congrArg (fun r : (K ⊗ Δ[1] : SSet.{u}).obj m ↦
          SSet.stdSimplex.asOrderHom r.2 0) hzz') (show (0 : Fin 2) ≠ 1 by decide)
      | some true, some false, z, z', hzz' =>
        exact absurd (congrArg (fun r : (K ⊗ Δ[1] : SSet.{u}).obj m ↦
          SSet.stdSimplex.asOrderHom r.2 0) hzz') (show (1 : Fin 2) ≠ 0 by decide)
  exact ⟨G, hG (some false), hG (some true), hG', hG none⟩

/-- Compatible maps on subcomplexes glue to their union. -/
theorem exists_glueMaps {K Y : SSet.{u}} {ι : Type*} (S : ι → K.Subcomplex)
    (v : ∀ i, (S i : SSet.{u}) ⟶ Y)
    (h : ∀ i j m (x : K.obj m) (hi : x ∈ (S i).obj m) (hj : x ∈ (S j).obj m),
      (v i).app m ⟨x, hi⟩ = (v j).app m ⟨x, hj⟩) :
    ∃ g : ((⨆ i, S i : K.Subcomplex) : SSet.{u}) ⟶ Y,
      ∀ i, SSet.Subcomplex.homOfLE (le_iSup S i) ≫ g = v i := by
  have hmem : ∀ {m} (x : ((⨆ i, S i : K.Subcomplex) : SSet.{u}).obj m),
      ∃ i, x.1 ∈ (S i).obj m := fun x ↦ exists_mem_of_mem_iSup x.2
  refine ⟨{ app := fun m ↦ ↾fun x ↦ (v (hmem x).choose).app m ⟨x.1, (hmem x).choose_spec⟩
            naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_ }, fun i ↦ ?_⟩
  · exact (h _ (hmem x).choose _ _ _ ((S _).map g (hmem x).choose_spec)).trans
      (NatTrans.naturality_apply (v (hmem x).choose) g ⟨x.1, (hmem x).choose_spec⟩)
  · exact NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ h _ i m x.1 _ x.2)

variable {X : SSet.{u}} {P : X _⦋0⦌ → Prop} {ρ : X _⦋n⦌}

variable (P ρ) in
/-- The part of a slice fixed by collapsing some steps. -/
def fixedPart (S : Finset (Fin n)) : (overSimplex P ρ : SSet.{u}).Subcomplex where
  obj a := {κ | ∀ j ∈ S, X.map (rightMap (collapseAt j) a.unop).op κ.1 = κ.1}
  map {a b} g κ hκ j hj := by
    show X.map _ (X.map (joinMap n g.unop).op κ.1) = X.map (joinMap n g.unop).op κ.1
    refine (map_op_map_op (rightMap (collapseAt j) b.unop) (joinMap n g.unop) _).trans ?_
    rw [rightMap_joinMap]
    refine (map_op_map_op (joinMap n g.unop) (rightMap (collapseAt j) a.unop) _).symm.trans ?_
    exact congrArg _ (hκ j hj)

variable (P ρ) in
/-- The part of a slice degenerate at some of the given steps. -/
def degeneratePart (D : Finset (Fin n)) : (overSimplex P ρ : SSet.{u}).Subcomplex :=
  ⨆ j : D, fixedPart P ρ {j.1}

theorem mem_degeneratePart {D : Finset (Fin n)} {a : SimplexCategoryᵒᵖ}
    {κ : (overSimplex P ρ : SSet.{u}).obj a} :
    κ ∈ (degeneratePart P ρ D).obj a ↔
      ∃ j ∈ D, X.map (rightMap (collapseAt j) a.unop).op κ.1 = κ.1 := by
  simp [degeneratePart, fixedPart]

theorem map_collapseRuns_of_forall {k : SimplexCategory} {S : Finset (Fin n)}
    {σ : X.obj (op (joinObj n k))}
    (h : ∀ j ∈ S, X.map (rightMap (collapseAt j) k).op σ = σ) :
    X.map (rightMap (collapseRuns S) k).op σ = σ := by
  induction S using Finset.induction_on_max with
  | empty => rw [collapseRuns_empty, rightMap_id]; exact X.map_id_apply _ σ
  | insert m S hm ih =>
    rw [collapseRuns_insert hm, ← rightMap_comp]
    refine (map_op_map_op _ _ σ).symm.trans ?_
    rw [ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)]
    exact h m (Finset.mem_insert_self m S)

theorem map_collapseRuns_self {S : Finset (Fin n)}
    (h : ∀ j ∈ S, X.map (collapseAt j).op ρ = ρ) : X.map (collapseRuns S).op ρ = ρ := by
  induction S using Finset.induction_on_max with
  | empty => rw [collapseRuns_empty]; exact X.map_id_apply _ ρ
  | insert m S hm ih =>
    rw [collapseRuns_insert hm]
    refine (map_op_map_op _ _ ρ).symm.trans ?_
    rw [ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)]
    exact h m (Finset.mem_insert_self m S)

variable {D : Finset (Fin n)} (hD : ∀ j ∈ D, X.map (collapseAt j).op ρ = ρ)

include hD in
/-- A retraction onto a fixed part, over the slice of the first vertex. -/
theorem exists_retraction_fixedPart {S : Finset (Fin n)} (hS : S ⊆ D) :
    ∃ r : (overSimplex P ρ : SSet.{u}) ⟶ overSimplex P ρ, r ≫ toFirst P ρ = toFirst P ρ ∧
      (∀ a κ, r.app a κ ∈ (fixedPart P ρ S).obj a) ∧
      ∀ a κ, κ ∈ (fixedPart P ρ S).obj a → r.app a κ = κ := by
  refine ⟨restrictRight P (collapseRuns S) (map_collapseRuns_self fun j hj ↦ hD j (hS hj)),
    ?_, fun a κ j hj ↦ ?_, fun a κ hκ ↦ Subtype.ext (map_collapseRuns_of_forall hκ)⟩
  · refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ Subtype.ext ?_)
    show X.map (rightMap (vertexMap (0 : Fin (n + 1))) a.unop).op
      (X.map (rightMap (collapseRuns S) a.unop).op κ.1) = _
    refine (map_op_map_op _ _ _).trans ?_
    rw [rightMap_comp]
    refine congrArg (fun v ↦ X.map (rightMap v a.unop).op κ.1) (hom_ext fun i ↦ ?_)
    exact collapseRuns_zero S
  · show X.map _ (X.map (rightMap (collapseRuns S) a.unop).op κ.1) = _
    refine (map_op_map_op _ _ _).trans ?_
    rw [rightMap_comp, collapseAt_comp_collapseRuns hj]
    rfl

/-- The parts fixed by at least `k` of the steps. -/
abbrev fixedBy (P : X _⦋0⦌ → Prop) (ρ : X _⦋n⦌) (D : Finset (Fin n)) (k : ℕ) :
    (overSimplex P ρ : SSet.{u}).Subcomplex :=
  ⨆ S : {S : Finset (Fin n) // S ⊆ D ∧ k ≤ S.card}, fixedPart P ρ S.1

theorem mem_fixedBy {k : ℕ} {a : SimplexCategoryᵒᵖ} {κ : (overSimplex P ρ : SSet.{u}).obj a} :
    κ ∈ (fixedBy P ρ D k).obj a ↔
      ∃ S ⊆ D, k ≤ S.card ∧ κ ∈ (fixedPart P ρ S).obj a := by
  simp [fixedBy, and_assoc]

variable [SSet.Quasicategory X]

/-- A homotopy over the slice of the first vertex from the inclusion of a part to a map,
keeping the fixed parts. -/
structure IsDeformation (A : (overSimplex P ρ : SSet.{u}).Subcomplex)
    (e : (overSimplex P ρ : SSet.{u}) ⟶ overSimplex P ρ) (D : Finset (Fin n))
    (H : (A : SSet.{u}) ⊗ Δ[1] ⟶ overSimplex P ρ) : Prop where
  ι₀ : SSet.ι₀ ≫ H = A.ι
  ι₁ : SSet.ι₁ ≫ H = A.ι ≫ e
  over : H ≫ toFirst P ρ = fst _ _ ≫ A.ι ≫ toFirst P ρ
  keep {S : Finset (Fin n)} (_ : S ⊆ D) {a : SimplexCategoryᵒᵖ}
    (x : ((A : SSet.{u}) ⊗ Δ[1]).obj a) :
    x.1.1 ∈ (fixedPart P ρ S).obj a → H.app a x ∈ (fixedPart P ρ S).obj a

include hD in
/-- The deformation on the parts fixed by many steps extends to those fixed by one fewer. -/
theorem exists_isDeformation_pred {e : (overSimplex P ρ : SSet.{u}) ⟶ overSimplex P ρ}
    (he : e ≫ toFirst P ρ = toFirst P ρ)
    (heD : ∀ a κ, e.app a κ ∈ (fixedPart P ρ D).obj a) {k : ℕ}
    (h : ∃ H, IsDeformation (fixedBy P ρ D (k + 1)) e D H) :
    ∃ H, IsDeformation (fixedBy P ρ D k) e D H := by
  obtain ⟨H, hH⟩ := h
  let B := fixedBy P ρ D (k + 1)
  let K : SSet.{u} := overSimplex P ρ
  -- on each part, a homotopy agreeing with the given one
  have hpiece : ∀ S : {S : Finset (Fin n) // S ⊆ D ∧ k ≤ S.card},
      ∃ G : (fixedPart P ρ S.1 : SSet.{u}) ⊗ Δ[1] ⟶ K,
        SSet.ι₀ ≫ G = (fixedPart P ρ S.1).ι ∧ SSet.ι₁ ≫ G = (fixedPart P ρ S.1).ι ≫ e ∧
        G ≫ toFirst P ρ = fst _ _ ≫ (fixedPart P ρ S.1).ι ≫ toFirst P ρ ∧
        (∀ a x, G.app a x ∈ (fixedPart P ρ S.1).obj a) ∧
        ∀ a x (hx : x.1.1 ∈ B.obj a), G.app a x = H.app a (⟨x.1.1, hx⟩, x.2) := by
    rintro ⟨S, hS, hk⟩
    obtain ⟨r, hr, hrS, hrfix⟩ := exists_retraction_fixedPart (P := P) hD hS
    let AS := fixedPart P ρ S
    let A₀ : (AS : SSet.{u}).Subcomplex := B.preimage AS.ι
    obtain ⟨G, hG₀, hG₁, hG', hGA⟩ := exists_homotopy_extend (rlp_toFirst P ρ) A₀
      (f := AS.ι) (g := AS.ι ≫ e) (by rw [Category.assoc, he])
      (SSet.Subcomplex.fromPreimage B AS.ι ▷ Δ[1] ≫ H)
      (NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun y ↦
        ConcreteCategory.congr_hom (NatTrans.congr_app hH.ι₀ a) ⟨y.1.1, y.2⟩))
      (NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun y ↦
        ConcreteCategory.congr_hom (NatTrans.congr_app hH.ι₁ a) ⟨y.1.1, y.2⟩))
      (NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun y ↦
        ConcreteCategory.congr_hom (NatTrans.congr_app hH.over a)
          ((⟨y.1.1.1, y.1.2⟩, y.2) : ((B : SSet.{u}) ⊗ Δ[1]).obj a)))
    refine ⟨G ≫ r, ?_, ?_, by rw [Category.assoc, hr]; exact hG', fun a x ↦ hrS a _,
      fun a x hx ↦ ?_⟩
    · rw [← Category.assoc, hG₀]
      exact NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun y ↦ hrfix a _ y.2)
    · rw [← Category.assoc, hG₁]
      exact NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun y ↦
        hrfix a _ fun j hj ↦ heD a y.1 j (hS hj))
    · exact (congrArg (r.app a) (ConcreteCategory.congr_hom (NatTrans.congr_app hGA a)
        ((⟨x.1, hx⟩, x.2) : ((A₀ : SSet.{u}) ⊗ Δ[1]).obj a))).trans
          (hrfix a _ (hH.keep hS
            ((⟨x.1.1, hx⟩, x.2) : ((B : SSet.{u}) ⊗ Δ[1]).obj a) x.1.2))
  choose G hG₀ hG₁ hGover hGmem hGB using hpiece
  let U : {S : Finset (Fin n) // S ⊆ D ∧ k ≤ S.card} → (K ⊗ Δ[1]).Subcomplex := fun S ↦
    { obj := fun a ↦ {x | x.1 ∈ (fixedPart P ρ S.1).obj a}
      map := fun g x hx ↦ (fixedPart P ρ S.1).map g hx }
  have hagree : ∀ S T a (x : (K ⊗ Δ[1]).obj a) (hS : x ∈ (U S).obj a) (hT : x ∈ (U T).obj a),
      (G S).app a (⟨x.1, hS⟩, x.2) = (G T).app a (⟨x.1, hT⟩, x.2) := by
    intro S T a x hS hT
    by_cases hST : S.1 = T.1
    · obtain rfl := Subtype.ext hST
      rfl
    by_cases hB : x.1 ∈ B.obj a
    · exact (hGB S a (⟨x.1, hS⟩, x.2) hB).trans (hGB T a (⟨x.1, hT⟩, x.2) hB).symm
    exfalso
    refine hB (mem_fixedBy.2 ⟨S.1 ∪ T.1, Finset.union_subset S.2.1 T.2.1, ?_, fun j hj ↦
      (Finset.mem_union.1 hj).elim (hS j) (hT j)⟩)
    by_contra hlt
    have h₁ := Finset.eq_of_subset_of_card_le (Finset.subset_union_left : S.1 ⊆ S.1 ∪ T.1)
      (by have := S.2.2; omega)
    have h₂ := Finset.eq_of_subset_of_card_le (Finset.subset_union_right : T.1 ⊆ S.1 ∪ T.1)
      (by have := T.2.2; omega)
    exact hST (h₁.trans h₂.symm)
  obtain ⟨g, hg⟩ := exists_glueMaps U
    (fun S ↦
      { app := fun a ↦ ↾fun x ↦ (G S).app a (⟨x.1.1, x.2⟩, x.1.2)
        naturality := fun a b f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          NatTrans.naturality_apply (G S) f
            ((⟨x.1.1, x.2⟩, x.1.2) : ((fixedPart P ρ S.1 : SSet.{u}) ⊗ Δ[1]).obj a) })
    fun S T a x hS hT ↦ hagree S T a x hS hT
  let H' : (fixedBy P ρ D k : SSet.{u}) ⊗ Δ[1] ⟶ K :=
    { app := fun a ↦ ↾fun x ↦ g.app a ⟨(x.1.1, x.2), by
        obtain ⟨S, hS, hk, hx⟩ := mem_fixedBy.1 x.1.2
        exact le_iSup U ⟨S, hS, hk⟩ a hx⟩
      naturality := fun a b f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        NatTrans.naturality_apply g f (⟨(x.1.1, x.2), _⟩ :
          ((⨆ i, U i : (K ⊗ Δ[1]).Subcomplex) : SSet.{u}).obj a) }
  have hH' : ∀ a (x : ((fixedBy P ρ D k : SSet.{u}) ⊗ Δ[1]).obj a) S
      (hS : x.1.1 ∈ (fixedPart P ρ S.1).obj a), H'.app a x = (G S).app a (⟨x.1.1, hS⟩, x.2) :=
    fun a x S hS ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (hg S) a) ⟨(x.1.1, x.2), hS⟩
  refine ⟨H', ?_, ?_, ?_, fun {T} hT {a} x hx ↦ ?_⟩
  · refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
    obtain ⟨S, hS, hk, hy⟩ := mem_fixedBy.1 y.2
    exact (hH' a _ ⟨S, hS, hk⟩ hy).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hG₀ ⟨S, hS, hk⟩) a) ⟨y.1, hy⟩)
  · refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
    obtain ⟨S, hS, hk, hy⟩ := mem_fixedBy.1 y.2
    exact (hH' a _ ⟨S, hS, hk⟩ hy).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hG₁ ⟨S, hS, hk⟩) a) ⟨y.1, hy⟩)
  · refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    obtain ⟨S, hS, hk, hy⟩ := mem_fixedBy.1 x.1.2
    exact (congrArg ((toFirst P ρ).app a) (hH' a x ⟨S, hS, hk⟩ hy)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hGover ⟨S, hS, hk⟩) a)
        ((⟨x.1.1, hy⟩, x.2) : ((fixedPart P ρ S : SSet.{u}) ⊗ Δ[1]).obj a))
  · obtain ⟨S, hS, hk, hy⟩ := mem_fixedBy.1 x.1.2
    rw [hH' a x ⟨S, hS, hk⟩ hy]
    by_cases hTS : T ⊆ S
    · exact fun j hj ↦ hGmem ⟨S, hS, hk⟩ a _ j (hTS hj)
    have hlt : k + 1 ≤ (S ∪ T).card := by
      have : S ⊂ S ∪ T := Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left,
        fun e ↦ hTS (e ▸ Finset.subset_union_right)⟩
      have := Finset.card_lt_card this
      omega
    have hB : x.1.1 ∈ B.obj a := mem_fixedBy.2 ⟨S ∪ T, Finset.union_subset hS hT, hlt,
      fun j hj ↦ (Finset.mem_union.1 hj).elim (hy j) (hx j)⟩
    refine (hGB ⟨S, hS, hk⟩ a (⟨x.1.1, hy⟩, x.2) hB).symm ▸ ?_
    exact hH.keep hT _ hx

include hD in
/-- A slice over a degenerate simplex deforms into its degenerate part, keeping it. -/
theorem exists_deformation (hne : D.Nonempty) :
    ∃ h : (overSimplex P ρ : SSet.{u}) ⊗ Δ[1] ⟶ overSimplex P ρ,
      SSet.ι₀ ≫ h = 𝟙 _ ∧ (degeneratePart P ρ D).unionProd Λ[1, Fin.last 1] ≤
        (degeneratePart P ρ D).preimage h := by
  obtain ⟨r, hr, hrD, -⟩ := exists_retraction_fixedPart (P := P) hD (subset_refl D)
  let K₀ : SSet.{u} := overSimplex P (firstVertex ρ)
  obtain ⟨sec, hsec⟩ := SSet.exists_hom_of_rlp (rlp_toFirst P ρ) (𝟙 K₀)
  let e : (overSimplex P ρ : SSet.{u}) ⟶ overSimplex P ρ := toFirst P ρ ≫ sec ≫ r
  have he : e ≫ toFirst P ρ = toFirst P ρ := by
    show (toFirst P ρ ≫ sec ≫ r) ≫ toFirst P ρ = _
    rw [Category.assoc, Category.assoc, hr, hsec, Category.comp_id]
  have heD : ∀ a κ, e.app a κ ∈ (fixedPart P ρ D).obj a := fun a κ ↦ hrD a _
  have htop : ∀ {a} {x : (overSimplex P ρ : SSet.{u}).obj a},
      x ∉ (fixedBy P ρ D (D.card + 1)).obj a := fun {a x} hx ↦ by
    obtain ⟨S, hS, hk, -⟩ := mem_fixedBy.1 hx
    have := Finset.card_le_card hS
    omega
  have hall : ∀ j, ∃ H, IsDeformation (fixedBy P ρ D (D.card + 1 - j)) e D H := by
    intro j
    induction j with
    | zero =>
      exact ⟨{ app := fun a ↦ ↾fun x ↦ absurd x.1.2 htop
               naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ absurd x.1.2 htop },
        ⟨NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ absurd x.2 htop),
          NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ absurd x.2 htop),
          NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ absurd x.1.2 htop),
          fun {_} _ {_} x ↦ absurd x.1.2 htop⟩⟩
    | succ j ih =>
      by_cases hj : D.card + 1 ≤ j
      · rwa [show D.card + 1 - (j + 1) = D.card + 1 - j by omega]
      · rw [show D.card + 1 - j = D.card + 1 - (j + 1) + 1 by omega] at ih
        exact exists_isDeformation_pred hD he heD ih
  obtain ⟨H, hH⟩ : ∃ H, IsDeformation (fixedBy P ρ D 1) e D H := by
    have h := hall D.card
    rwa [show D.card + 1 - D.card = 1 by omega] at h
  let B := fixedBy P ρ D 1
  have hBA : ∀ {a} {x : (overSimplex P ρ : SSet.{u}).obj a},
      x ∈ (degeneratePart P ρ D).obj a → x ∈ B.obj a := fun hx ↦ by
    obtain ⟨j, hj, hfix⟩ := mem_degeneratePart.1 hx
    exact mem_fixedBy.2 ⟨{j}, Finset.singleton_subset_iff.2 hj, le_rfl,
      fun i hi ↦ (Finset.mem_singleton.1 hi).symm ▸ hfix⟩
  let K : SSet.{u} := overSimplex P ρ
  obtain ⟨G, hG₀, hG₁, -, hGA⟩ := exists_homotopy_extend (rlp_toFirst P ρ) B (f := 𝟙 K) (g := e)
    (by rw [Category.id_comp, he]) H (by rw [Category.comp_id]; exact hH.ι₀) hH.ι₁
    (by rw [Category.id_comp]; exact hH.over)
  refine ⟨G, hG₀, fun a x hx ↦ ?_⟩
  show G.app a x ∈ (degeneratePart P ρ D).obj a
  obtain hx | hx := (SSet.Subcomplex.mem_unionProd_iff _ _ x).1 hx
  · obtain ⟨x, s⟩ := x
    obtain rfl := eq_of_mem_horn_last hx
    obtain ⟨j, hj⟩ := hne
    exact mem_degeneratePart.2 ⟨j, hj, (ConcreteCategory.congr_hom
      (NatTrans.congr_app hG₁ a) x).symm ▸ heD a x j hj⟩
  · obtain ⟨j, hj, hfix⟩ := mem_degeneratePart.1 hx
    let y : ((B : SSet.{u}) ⊗ Δ[1]).obj a := (⟨x.1, hBA hx⟩, x.2)
    rw [show G.app a x = H.app a y from ConcreteCategory.congr_hom (NatTrans.congr_app hGA a) y]
    exact mem_degeneratePart.2 ⟨j, hj, hH.keep (Finset.singleton_subset_iff.2 hj)
      y (fun i hi ↦ (Finset.mem_singleton.1 hi).symm ▸ hfix) j (Finset.mem_singleton_self j)⟩

end Canon.RelativeExtension
