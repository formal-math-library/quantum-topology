import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Gamma
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Multi
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IdempotentDuals

/-!
# The symmetric monoidal category of idempotents

When the isomorphisms are identities the category of idempotents of a commutative monoid, with
identities in any further directions, is a symmetric monoidal complete `n`-fold Segal space; every
object has a dual.
-/

open CategoryTheory Opposite Simplicial

namespace Canon

namespace IdempotentDuals

variable {M : Type} [AddCommMonoid M] {n : ℕ}

/-- Maps in the category direction restrict each chain. -/
lemma map_value {m a b : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (g : Fin m → chains M a) (l : Fin m) :
    fibreSum (𝟙 (SegalGamma.mk m)) (fun r ↦ restrict θ (g r)) l = restrict θ (g l) :=
  congrFun (fibreSum_id (m := SegalGamma.mk m) fun r ↦ restrict θ (g r)) l

/-- Two chains meeting at a vertex glue uniquely. -/
lemma existsUnique_chains {a b : ℕ} (u : chains M a) (v : chains M b)
    (h : u.1 ⟨(Fin.last a, Fin.last a), le_rfl⟩ = v.1 ⟨(0, 0), le_rfl⟩) :
    ∃! w : chains M (a + b), restrict (SimplicialSpace.frontIncl a b) w = u ∧
      restrict (SimplicialSpace.backIncl a b) w = v := by
  let U : ℕ → ℕ → M := fun i j ↦
    if hij : i ≤ j ∧ j ≤ a then u.1 ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij.1⟩ else 0
  let V : ℕ → ℕ → M := fun i j ↦
    if hij : i ≤ j ∧ j ≤ b then v.1 ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij.1⟩ else 0
  have hU : ∀ i j k, i ≤ j → j ≤ k → k ≤ a → U i j + U j k = U i k := fun i j k h₁ h₂ h₃ ↦ by
    simp only [U, dif_pos (⟨h₁, h₂.trans h₃⟩ : i ≤ j ∧ j ≤ a), dif_pos (And.intro h₂ h₃),
      dif_pos (⟨h₁.trans h₂, h₃⟩ : i ≤ k ∧ k ≤ a)]
    exact u.2 _ _ _ h₁ h₂
  have hV : ∀ i j k, i ≤ j → j ≤ k → k ≤ b → V i j + V j k = V i k := fun i j k h₁ h₂ h₃ ↦ by
    simp only [V, dif_pos (⟨h₁, h₂.trans h₃⟩ : i ≤ j ∧ j ≤ b), dif_pos (And.intro h₂ h₃),
      dif_pos (⟨h₁.trans h₂, h₃⟩ : i ≤ k ∧ k ≤ b)]
    exact v.2 _ _ _ h₁ h₂
  have hUV : U a a = V 0 0 := by
    simp only [U, V, dif_pos (⟨le_rfl, le_rfl⟩ : a ≤ a ∧ a ≤ a),
      dif_pos (⟨le_rfl, b.zero_le⟩ : 0 ≤ 0 ∧ 0 ≤ b)]
    exact h
  let W : ℕ → ℕ → M := fun i j ↦
    if j ≤ a then U i j else if a ≤ i then V (i - a) (j - a) else U i a + V 0 (j - a)
  have hW : ∀ i j k, i ≤ j → j ≤ k → k ≤ a + b → W i j + W j k = W i k := by
    intro i j k h₁ h₂ h₃
    by_cases hk : k ≤ a
    · simp only [W, if_pos (h₂.trans hk), if_pos hk]
      exact hU i j k h₁ h₂ hk
    · by_cases hi : a ≤ i
      · by_cases hj : j ≤ a
        · obtain rfl : i = a := by omega
          obtain rfl : j = i := by omega
          simp only [W, if_pos le_rfl, if_neg hk, Nat.sub_self, hUV]
          exact hV _ _ _ le_rfl (Nat.zero_le _) (by omega)
        · simp only [W, if_neg hj, if_pos hi, if_neg hk, if_pos (hi.trans h₁)]
          exact hV _ _ _ (by omega) (by omega) (by omega)
      · by_cases hj : j ≤ a
        · simp only [W, if_pos hj, if_neg hk, if_neg hi]
          by_cases hja : a ≤ j
          · obtain rfl : j = a := by omega
            simp only [if_pos le_rfl, Nat.sub_self]
          · simp only [if_neg hja, ← add_assoc, hU i j a h₁ hj le_rfl]
        · simp only [W, if_neg hj, if_neg hk, if_neg hi, if_pos (show a ≤ j by omega), add_assoc,
            hV 0 (j - a) (k - a) (Nat.zero_le _) (by omega) (by omega)]
  refine ⟨⟨fun q ↦ W q.1.1.val q.1.2.val,
      fun i j k h₁ h₂ ↦ hW _ _ _ h₁ h₂ (by omega)⟩, ⟨?_, ?_⟩, fun w hw ↦ ?_⟩
  · refine Subtype.ext (funext fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
    change W i.val j.val = _
    have hj : j.val ≤ a := Nat.lt_succ_iff.1 j.isLt
    have hij' : i.val ≤ j.val := hij
    simp only [W, U, if_pos hj, dif_pos (And.intro hij' hj)]
  · refine Subtype.ext (funext fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
    change W (a + i.val) (a + j.val) = _
    have key : V i.val j.val = v.1 ⟨(i, j), hij⟩ :=
      dif_pos (⟨hij, Nat.lt_succ_iff.1 j.isLt⟩ : i.val ≤ j.val ∧ j.val ≤ b)
    refine Eq.trans ?_ key
    simp only [W, if_pos (Nat.le_add_right a i.val), Nat.add_sub_cancel_left]
    split_ifs with hj
    · rw [show j.val = 0 by omega, show i.val = 0 by have : i.val ≤ j.val := hij; omega,
        Nat.add_zero, hUV]
    · rfl
  · refine Subtype.ext (funext fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
    have hu : ∀ i j : Fin (a + b + 1), ∀ hij : i ≤ j, j.val ≤ a →
        w.1 ⟨(i, j), hij⟩ = U i.val j.val := fun i j hij hj ↦ by
      simp only [U, dif_pos (⟨hij, hj⟩ : i.val ≤ j.val ∧ j.val ≤ a), ← hw.1]
      rfl
    have hv : ∀ i j : Fin (a + b + 1), ∀ hij : i ≤ j, a ≤ i.val →
        w.1 ⟨(i, j), hij⟩ = V (i.val - a) (j.val - a) := fun i j hij hi ↦ by
      have : i.val ≤ j.val := hij
      simp only [V, dif_pos (⟨by omega, by omega⟩ : i.val - a ≤ j.val - a ∧ j.val - a ≤ b), ← hw.2]
      exact congrArg w.1 (Subtype.ext (Prod.ext
        (Fin.ext (show i.val = a + (i.val - a) by omega))
        (Fin.ext (show j.val = a + (j.val - a) by omega))))
    change _ = W i.val j.val
    by_cases hj : j.val ≤ a
    · simp only [W, if_pos hj]
      exact hu _ _ _ hj
    · by_cases hi : a ≤ i.val
      · simp only [W, if_neg hj, if_pos hi]
        exact hv _ _ _ hi
      · simp only [W, if_neg hj, if_neg hi]
        rw [← w.2 i ⟨a, by omega⟩ j (show i.val ≤ a by omega) (show a ≤ j.val by omega),
          hu _ _ _ le_rfl, hv _ _ _ le_rfl]
        simp

/-- Each level is a complete Segal space when isomorphisms are identities. -/
theorem isCompleteSegalSpace_level
    (hM : ∀ a b : M, a + b + (a + b) = a + b → a + (a + b) = a → a = a + b) (m : ℕ)
    (k : MultiSimplex (n + 1)) :
    (((gammaSpace M n).level m).direction 0 k).IsCompleteSegalSpace := by
  let S : SSet.{0} := ((gammaSpace M n).level m).direction 0 k ⋙ (evaluation _ _).obj (op ⦋0⦌)
  change SimplicialSpace.IsCompleteSegalSpace (discreteSpace S)
  have hS : ∀ {a b : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌) (g : Fin m → chains M a) (l : Fin m),
      (show Fin m → chains M b from S.map θ.op g) l = restrict θ (g l) :=
    fun θ g l ↦ map_value θ g l
  refine isCompleteSegalSpace_discreteSpace
    { isKan := fun _ ↦ kanComplex_discreteSSet _
      segal := fun a b ↦ isHomotopyPullback_discrete _ fun u v huv ↦ ?_ } ?_
  · have hl : ∀ l, ∃! w, restrict (SimplicialSpace.frontIncl a b) w =
        (show Fin m → chains M a from u) l ∧
        restrict (SimplicialSpace.backIncl a b) w = (show Fin m → chains M b from v) l :=
      fun l ↦ existsUnique_chains _ _ (congrArg (fun w : chains M 0 ↦ w.1 ⟨(0, 0), le_rfl⟩)
        ((hS _ _ l).symm.trans ((congrFun huv l).trans (hS _ _ l))))
    choose w hw hu using hl
    refine ⟨w, ⟨funext fun l ↦ (hS _ w l).trans (hw l).1, funext fun l ↦ (hS _ w l).trans (hw l).2⟩,
      fun w' hw' ↦ funext fun l ↦ hu l _ ⟨?_, ?_⟩⟩
    · exact (hS _ w' l).symm.trans (congrFun hw'.1 l)
    · exact (hS _ w' l).symm.trans (congrFun hw'.2 l)
  · intro f hf
    obtain ⟨⟨s, z, h₂, h₁⟩, t, z', h₀, h₁'⟩ := (isInvertibleEdge_discreteSpace_iff S f).1 hf
    refine ⟨S.map (SimplexCategory.δ 1).op f, funext fun l ↦ Subtype.ext (funext fun q ↦ ?_)⟩
    let f' : chains M 1 := (show Fin m → chains M 1 from f) l
    let s' : chains M 2 := (show Fin m → chains M 2 from s) l
    let t' : chains M 2 := (show Fin m → chains M 2 from t) l
    let z₀ : chains M 0 := (show Fin m → chains M 0 from z) l
    let z₁ : chains M 0 := (show Fin m → chains M 0 from z') l
    have e₂ : restrict (SimplexCategory.δ 2) s' = f' := (hS _ _ l).symm.trans (congrFun h₂ l)
    have e₀ : restrict (SimplexCategory.δ 0) t' = f' := (hS _ _ l).symm.trans (congrFun h₀ l)
    have e₁ : restrict (SimplexCategory.δ 1) s' = restrict (SimplexCategory.σ 0) z₀ :=
      (hS _ _ l).symm.trans ((congrFun h₁ l).trans (hS _ _ l))
    have e₁' : restrict (SimplexCategory.δ 1) t' = restrict (SimplexCategory.σ 0) z₁ :=
      (hS _ _ l).symm.trans ((congrFun h₁' l).trans (hS _ _ l))
    let val {c : ℕ} (w : chains M c) (i j : Fin (c + 1)) (h : i ≤ j) : M := w.1 ⟨(i, j), h⟩
    have a₀ : val s' 0 0 le_rfl = val f' 0 0 le_rfl := congrArg (val · 0 0 le_rfl) e₂
    have a₁ : val s' 0 1 (by decide) = val f' 0 1 (by decide) := congrArg (val · 0 1 (by decide)) e₂
    have b₀ : val s' 0 0 le_rfl = val z₀ 0 0 le_rfl := congrArg (val · 0 0 le_rfl) e₁
    have b₁ : val s' 0 2 (by decide) = val z₀ 0 0 le_rfl := congrArg (val · 0 1 (by decide)) e₁
    have c₀ : val t' 2 2 le_rfl = val f' 1 1 le_rfl := congrArg (val · 1 1 le_rfl) e₀
    have c₁ : val t' 1 2 (by decide) = val f' 0 1 (by decide) := congrArg (val · 0 1 (by decide)) e₀
    have d₀ : val t' 2 2 le_rfl = val z₁ 0 0 le_rfl := congrArg (val · 1 1 le_rfl) e₁'
    have d₁ : val t' 0 2 (by decide) = val z₁ 0 0 le_rfl := congrArg (val · 0 1 (by decide)) e₁'
    have p₀ : val f' 0 1 (by decide) + val s' 1 2 (by decide) = val f' 0 0 le_rfl := by
      rw [← a₁, ← a₀, b₀, ← b₁]
      exact s'.2 0 1 2 (by decide) (by decide)
    have p₁ : val f' 0 1 (by decide) + val t' 0 1 (by decide) = val f' 1 1 le_rfl := by
      rw [add_comm, ← c₁, ← c₀, d₀, ← d₁]
      exact t'.2 0 1 2 (by decide) (by decide)
    have q₀ : val f' 0 1 (by decide) = val f' 0 0 le_rfl := by
      refine (hM _ _ ?_ ?_).trans p₀ <;> rw [p₀]
      · exact f'.2 0 0 0 le_rfl le_rfl
      · exact (add_comm _ _).trans (f'.2 0 0 1 le_rfl (by decide))
    have q₁ : val f' 0 1 (by decide) = val f' 1 1 le_rfl := by
      refine (hM _ _ ?_ ?_).trans p₁ <;> rw [p₁]
      · exact f'.2 1 1 1 le_rfl le_rfl
      · exact f'.2 0 1 1 (by decide) le_rfl
    refine (congrArg (fun w : chains M 1 ↦ w.1 q) ((hS (SimplexCategory.σ 0) _ l).trans
      (congrArg (restrict (SimplexCategory.σ 0)) (hS (SimplexCategory.δ 1) _ l)))).trans ?_
    obtain ⟨⟨i, j⟩, hij⟩ := q
    fin_cases i <;> fin_cases j
    · rfl
    · exact q₀.symm
    · exact absurd (show (1 : Fin 2) ≤ 0 from hij) (by decide)
    · exact q₀.symm.trans q₁

/-- Restrictions along composable maps of simplices compose. -/
lemma restrict_restrict {a b c : SimplexCategory} (θ : a ⟶ b) (φ : b ⟶ c) (w : chains M c.len) :
    restrict θ (restrict φ w) = restrict (θ ≫ φ) w :=
  rfl

/-- Restriction along an identity does nothing. -/
lemma restrict_id {a : SimplexCategory} (w : chains M a.len) : restrict (𝟙 a) w = w :=
  rfl

/-- In a direction after the first the diagram of idempotents is constant. -/
theorem direction_succ_gammaSpace (m : ℕ) (i : Fin n) (k : MultiSimplex (n + 1)) :
    ((gammaSpace M n).level m).direction i.succ k =
      discreteSpace (discreteSSet (Fin m → chains M (k 0).len)) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b θ ↦ by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine NatTrans.ext (funext fun q ↦ ConcreteCategory.hom_ext _ _
      fun g : Fin m → chains M (k 0).len ↦ funext fun l : Fin m ↦ ?_)
    exact (map_value (M := M) (𝟙 (k 0)) g l).trans (Subtype.ext rfl)

/-- The category of idempotents, with identities in all further directions, is a symmetric monoidal
complete `(n + 1)`-fold Segal space. -/
theorem isSymmetricMonoidalComplete_gammaSpace
    (hM : ∀ a b : M, a + b + (a + b) = a + b → a + (a + b) = a → a = a + b) :
    (gammaSpace M n).IsSymmetricMonoidalCompleteNFoldSegalSpace := by
  have hdir : ∀ m (i : Fin (n + 1)) (k : MultiSimplex (n + 1)),
      (((gammaSpace M n).level m).direction i k).IsCompleteSegalSpace := fun m i k ↦ by
    cases i using Fin.cases with
    | zero => exact isCompleteSegalSpace_level hM m k
    | succ i =>
      rw [direction_succ_gammaSpace]
      exact isCompleteSegalSpace_discreteSSet _
  have h : ∀ m, ((gammaSpace M n).level m).IsCompleteNFoldSegalSpace := fun m ↦
    { isKan := fun _ ↦ kanComplex_discreteSSet _
      isSegal := fun i k ↦ (hdir m i k).toIsSegalSpace
      essentiallyConstant := fun i k _ ↦ by
        let e : k 0 ≅ MultiSimplicialSpace.zeroAbove i k 0 :=
          eqToIso (if_neg (Fin.not_lt_zero i)).symm
        have he : MultiSimplicialSpace.toZeroAbove i k 0 = e.hom :=
          dif_neg (Fin.not_lt_zero i)
        refine isWeakEquivalence_discrete _ (Function.bijective_iff_has_inverse.2
          ⟨fun g : Fin m → chains M (k 0).len ↦ fun l ↦ restrict e.inv (g l), ?_, ?_⟩)
        · intro g
          funext (l : Fin m)
          refine Eq.trans (congrArg (restrict e.inv) (map_value _ _ l)) ?_
          exact (restrict_restrict _ _ _).trans ((congrArg (restrict · _)
            ((congrArg (e.inv ≫ ·) he).trans e.inv_hom_id)).trans (restrict_id _))
        · intro g
          funext (l : Fin m)
          refine Eq.trans (map_value _ _ l) ?_
          exact (restrict_restrict _ _ _).trans ((congrArg (restrict · _)
            ((congrArg (· ≫ e.inv) he).trans e.hom_inv_id)).trans (restrict_id _))
      isComplete := fun i k _ ↦ hdir m i k }
  refine ⟨⟨fun m ↦ (h m).toIsNFoldSegalSpace, fun m k ↦ isWeakEquivalence_piLift _ ?_⟩, h⟩
  let E := Fin m → chains M (k.unop ⟨0, n.succ_pos⟩).len
  let L := Fin 1 → chains M (k.unop ⟨0, n.succ_pos⟩).len
  have key : ∀ (g : E) (β : Fin m),
      (show L from (((gammaSpace M n).levelMap (SegalGamma.proj m β)).app k).app (op ⦋0⦌) g) =
        fun _ ↦ g β := by
    intro g β
    funext (j : Fin 1)
    rw [Subsingleton.elim j 0]
    change fibreSum (SegalGamma.proj m β)
      (fun i ↦ restrict (M := M) (𝟙 (k.unop ⟨0, n.succ_pos⟩)) (g i)) (0 : Fin 1) = g β
    refine (Finset.sum_eq_single β (fun i _ hi ↦ if_neg ?_) (by simp)).trans (if_pos ?_)
    · simp [SegalGamma.proj, hi]
    · simp [SegalGamma.proj]
  refine ⟨fun g g' h ↦ funext fun β ↦ ?_,
    fun y ↦ ⟨fun β ↦ (show L from y β) 0, funext fun β ↦ ?_⟩⟩
  · exact congrFun (((key g β).symm.trans (congrFun h β)).trans (key g' β)) (0 : Fin 1)
  · exact (key _ β).trans (funext fun (j : Fin 1) ↦
      congrArg (show L from y β) (Subsingleton.elim 0 j))

/-- Every object of the category of idempotents has a dual. -/
theorem hasDualsForObjects_gammaSpace : (gammaSpace M n).HasDualsForObjects :=
  ⟨_, 𝟙 _, fun _ ↦ IsWeakEquivalence.id _, isInjectivelyFibrant_of_discrete _ fun _ ↦ ⟨_, rfl⟩,
    hasStrictDualsForObjects_gammaSpace⟩

/-- The category of idempotents has duals. -/
theorem hasDuals_gammaSpace : (gammaSpace M 0).HasDuals :=
  ⟨_, 𝟙 _, fun _ ↦ IsWeakEquivalence.id _, isInjectivelyFibrant_of_discrete _ fun _ ↦ ⟨_, rfl⟩,
    hasStrictDualsForObjects_gammaSpace, trivial⟩

end IdempotentDuals

end Canon
