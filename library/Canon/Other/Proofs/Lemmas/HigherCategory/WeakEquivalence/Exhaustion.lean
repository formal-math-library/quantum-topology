import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.PointSimplices

/-!
# Exhaustions by null-homotopic inclusions

A simplicial set exhausted by an increasing sequence of subcomplexes, each inclusion of which is
homotopic to a constant on maps into Kan complexes, is weakly contractible: lifts against a Kan
fibration with one prescribed value exist on each member, two of them agree up to a vertical
homotopy one member earlier, so they can be chosen compatibly.

## Main statements

* `Canon.IsContractibleSSet.of_exhaustion`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen

attribute [local instance 10000] FunctorToTypes.monoidalClosed
attribute [local instance] Canon.fibration_pullback_fst

universe u

namespace Canon

variable {A M E B K : SSet.{u}}

/-- A lift at the start of a homotopy of lifting problems against a Kan fibration gives one at its
end. -/
theorem exists_lift_end (p : E ⟶ B) [Fibration p] (i : A ⟶ M) [Mono i] (S : A ⊗ Δ[1] ⟶ E)
    (T : M ⊗ Δ[1] ⟶ B) (w : i ▷ _ ≫ T = S ≫ p) (L : M ⟶ E) (hL : i ≫ L = SSet.ι₀ ≫ S)
    (hL' : L ≫ p = SSet.ι₀ ≫ T) :
    ∃ L₁ : M ⟶ E, i ≫ L₁ = SSet.ι₁ ≫ S ∧ L₁ ≫ p = SSet.ι₁ ≫ T := by
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  have : Fibration sq₁₃.π := SSet.fibration_pullbackObjObjπ sq₁₃
  have hab : curry S ≫ (ihom A).map p = curry T ≫ (MonoidalClosed.pre i).app B := by
    rw [curry_pre_app, ← curry_natural_right, w]
  obtain ⟨z, hz, hz'⟩ := exists_lift_edgeHom sq₁₃.π (homVertexEquiv L) 1
    (sq₁₃.isPullback.lift (curry S) (curry T) hab) (by
      refine sq₁₃.isPullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans
          (Eq.trans ?_ (Category.assoc (homVertexEquiv L) _ _).symm)
        erw [IsPullback.lift_fst, sq₁₃.π_fst]
        exact (δ_one_curry S).trans
          ((congrArg _ hL.symm).trans (homVertexEquiv_precomp _ _).symm)
      · refine (Category.assoc _ _ _).trans
          (Eq.trans ?_ (Category.assoc (homVertexEquiv L) _ _).symm)
        erw [IsPullback.lift_snd, sq₁₃.π_snd]
        exact (δ_one_curry T).trans
          ((congrArg _ hL'.symm).trans (homVertexEquiv_postcomp _ _).symm))
  have h₁ : z ≫ (MonoidalClosed.pre i).app E = curry S :=
    (congrArg (z ≫ ·) sq₁₃.π_fst).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.fst) hz').trans (IsPullback.lift_fst _ _ _ _)))
  have h₂ : z ≫ (ihom M).map p = curry T :=
    (congrArg (z ≫ ·) sq₁₃.π_snd).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.snd) hz').trans (IsPullback.lift_snd _ _ _ _)))
  have e₁ : i ▷ _ ≫ uncurry z = S :=
    (uncurry_pre_app _ z i).symm.trans ((congrArg uncurry h₁).trans (uncurry_curry S))
  have e₂ : uncurry z ≫ p = T :=
    (uncurry_natural_right z p).symm.trans ((congrArg uncurry h₂).trans (uncurry_curry T))
  refine ⟨SSet.ι₁ ≫ uncurry z, ?_, ?_⟩
  · exact (SSet.ι₁_comp_assoc _ _).symm.trans (congrArg (SSet.ι₁ ≫ ·) e₁)
  · exact (Category.assoc _ _ _).trans (congrArg (SSet.ι₁ ≫ ·) e₂)

/-- A monomorphism which lifts against every Kan fibration between Kan complexes is a weak
equivalence. -/
theorem IsWeakEquivalence.of_exists_lift (i : A ⟶ M)
    (h : ∀ (E B : SSet.{u}) [SSet.KanComplex E] [SSet.KanComplex B] (p : E ⟶ B) [Fibration p]
      (f : A ⟶ E) (g : M ⟶ B), f ≫ p = i ≫ g → ∃ l, i ≫ l = f ∧ l ≫ p = g) :
    IsWeakEquivalence i := by
  intro W hW
  refine mapπ₀_bijective_of_rlp _ fun K L j hj ↦ ⟨fun {v u} sq ↦ ?_⟩
  have : Mono j := hj
  have hfib : Fibration ((MonoidalClosed.pre j).app W) :=
    SSet.fibration_pullbackObjObjπ
      (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom j (Limits.terminal.from W)
        Limits.terminalIsTerminal)
  obtain ⟨l, hl, hl'⟩ := h ((ihom L).obj W) ((ihom K).obj W) ((MonoidalClosed.pre j).app W)
    (curry ((β_ L A).hom ≫ uncurry u)) (curry ((β_ K M).hom ≫ uncurry v)) (by
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry, uncurry_curry,
        BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_naturality_right_assoc, ← uncurry_natural_left, ← sq.w,
        uncurry_pre_app])
  refine CommSq.HasLift.mk' ⟨curry ((β_ M L).hom ≫ uncurry l), ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, BraidedCategory.braiding_naturality_right_assoc,
      ← uncurry_pre_app, hl', uncurry_curry, SymmetricCategory.symmetry_assoc]
  · apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, BraidedCategory.braiding_naturality_left_assoc,
      ← uncurry_natural_left, hl, uncurry_curry, SymmetricCategory.symmetry_assoc]

namespace IsContractibleSSet

variable {A : ℕ → K.Subcomplex} (hA : Monotone A) (v : (Δ[0] : SSet.{u}) ⟶ (A 0 : SSet.{u}))

/-- The vertex in a member of the sequence. -/
abbrev exhaustionVertex (k : ℕ) : (Δ[0] : SSet.{u}) ⟶ (A k : SSet.{u}) :=
  v ≫ SSet.Subcomplex.homOfLE (hA (Nat.zero_le k))

/-- **An increasing union along null-homotopic inclusions is contractible.** -/
theorem of_exhaustion (hcover : ∀ {L} (x : K.obj L), ∃ k, x ∈ (A k).obj L)
    (hnull : ∀ (k : ℕ) (Z : SSet.{u}) [SSet.KanComplex Z] (u : (A (k + 1) : SSet.{u}) ⟶ Z),
      IsHomotopic (SSet.Subcomplex.homOfLE (hA k.le_succ) ≫ u)
        (SSet.stdSimplex.isTerminalObj₀.from _ ≫ exhaustionVertex hA v (k + 1) ≫ u)) :
    IsContractibleSSet K := by
  classical
  let j : ∀ {k l : ℕ}, k ≤ l → ((A k : SSet.{u}) ⟶ (A l : SSet.{u})) :=
    fun h ↦ SSet.Subcomplex.homOfLE (hA h)
  let vK : (Δ[0] : SSet.{u}) ⟶ K := v ≫ (A 0).ι
  suffices h : IsWeakEquivalence vK by
    refine (IsWeakEquivalence.comp_iff_right h).1 ?_
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (vK ≫ _) (𝟙 _)]
    exact IsWeakEquivalence.of_isIso _
  refine .of_exists_lift _ fun E B _ _ p _ e g he ↦ ?_
  -- a lift on each member with the given value at the vertex
  have step₁ : ∀ k, ∃ t : (A k : SSet.{u}) ⟶ E,
      t ≫ p = (A k).ι ≫ g ∧ exhaustionVertex hA v k ≫ t = e := by
    intro k
    obtain ⟨W, hW₀, hW₁⟩ := (hnull k B ((A (k + 1)).ι ≫ g)).exists_homotopy
    let vk := exhaustionVertex hA v k
    have : IsSplitMono vk := ⟨⟨SSet.stdSimplex.isTerminalObj₀.from _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    let σ : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] :=
      CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
    have hσ : SSet.stdSimplex.δ (1 : Fin 2) ≫ σ = SSet.ι₀ :=
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl))
    obtain ⟨y, hy₀, hyp⟩ := exists_lift_edgeHom p e 1 (σ ≫ vk ▷ _ ≫ W) (by
      rw [reassoc_of% hσ, SSet.ι₀_comp_assoc, hW₀, he]
      rfl)
    let S := CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Δ[1] ≫ y
    have hS₀ : SSet.ι₀ ≫ S = e := by
      refine Eq.trans ?_ hy₀
      rw [← Category.assoc]
      exact congrArg (· ≫ y)
        (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl))
    have hSp : S ≫ p = vk ▷ _ ≫ W := by
      rw [Category.assoc, hyp, ← Category.assoc]
      refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
      exact CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [σ])
    obtain ⟨t, ht, htp⟩ := exists_lift_start p vk S W hSp.symm
      (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.ι₁ ≫ S) (by
        rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (vk ≫ _) (𝟙 _),
          Category.id_comp]) (by
        rw [Category.assoc, Category.assoc, hSp, SSet.ι₁_comp_assoc, hW₁, ← Category.assoc,
          ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext ((_ ≫ vk) ≫ _) _])
    exact ⟨t, htp.trans hW₀, ht.trans hS₀⟩
  -- two members of the sequence later, a lift can be matched with a given one
  have step₂ : ∀ k (t : (A (k + 1) : SSet.{u}) ⟶ E), t ≫ p = (A (k + 1)).ι ≫ g →
      exhaustionVertex hA v (k + 1) ≫ t = e → ∃ t' : (A (k + 2) : SSet.{u}) ⟶ E,
        t' ≫ p = (A (k + 2)).ι ≫ g ∧ exhaustionVertex hA v (k + 2) ≫ t' = e ∧
          j (by omega : k ≤ k + 2) ≫ t' = j k.le_succ ≫ t := by
    intro k t htp hte
    obtain ⟨t', ht'p, ht'e⟩ := step₁ (k + 2)
    have hpair : t ≫ p = (j (k + 1).le_succ ≫ t') ≫ p := by
      rw [Category.assoc, ht'p, htp]
      rfl
    have : SSet.KanComplex (pullback p p) := isFibrant_of_fibration (pullback.fst p p)
    obtain ⟨G, hG₀, hG₁⟩ :=
      (hnull k (pullback p p) (pullback.lift t (j (k + 1).le_succ ≫ t') hpair)).exists_homotopy
    let G₁ := G ≫ pullback.fst p p
    let G₂ := G ≫ pullback.snd p p
    have hG : G₁ ≫ p = G₂ ≫ p := by simp only [G₁, G₂, Category.assoc, pullback.condition]
    let i : (A k : SSet.{u}) ⟶ (A (k + 2) : SSet.{u}) := j (by omega)
    have hG₂₀ : SSet.ι₀ ≫ G₂ = i ≫ t' := by
      rw [← Category.assoc, hG₀, Category.assoc, pullback.lift_snd]
      rfl
    have hG₁₀ : SSet.ι₀ ≫ G₁ = j k.le_succ ≫ t := by
      rw [← Category.assoc, hG₀, Category.assoc, pullback.lift_fst]
    have hend : SSet.ι₁ ≫ G₁ = SSet.ι₁ ≫ G₂ := by
      simp only [G₁, G₂, reassoc_of% hG₁, pullback.lift_fst, pullback.lift_snd]
      exact congrArg (_ ≫ ·) (hte.trans ht'e.symm)
    obtain ⟨T, hT₀, hT⟩ := exists_homotopy_extension i (t' ≫ p) (G₂ ≫ p)
      (by rw [← Category.assoc, hG₂₀, Category.assoc])
    obtain ⟨L, hL, hLp⟩ := exists_lift_end p i G₂ T hT t' hG₂₀.symm hT₀.symm
    obtain ⟨t'', ht'', ht''p⟩ := exists_lift_start p i G₁ T (hT.trans hG.symm) L
      (hL.trans hend.symm) hLp
    refine ⟨t'', ht''p.trans (hT₀.trans ht'p), ?_, ht''.trans hG₁₀⟩
    show exhaustionVertex hA v k ≫ i ≫ t'' = e
    rw [ht'', hG₁₀]
    exact hte
  choose t₀ ht₀ ht₀e using step₁ 1
  choose next hnext hnexte hnextj using step₂
  let t : ∀ k, {t : (A (k + 1) : SSet.{u}) ⟶ E //
      t ≫ p = (A (k + 1)).ι ≫ g ∧ exhaustionVertex hA v (k + 1) ≫ t = e} := fun k ↦
    k.rec ⟨t₀, ht₀, ht₀e⟩ fun k t ↦
      ⟨next k t.1 t.2.1 t.2.2, hnext k t.1 t.2.1 t.2.2, hnexte k t.1 t.2.1 t.2.2⟩
  -- the lifts agree one member earlier
  let s : ∀ k, (A k : SSet.{u}) ⟶ E := fun k ↦ j k.le_succ ≫ (t k).1
  have hs : ∀ k l (h : k ≤ l), j h ≫ s l = s k := by
    intro k l h
    induction l, h using Nat.le_induction with
    | base => rfl
    | succ l h ih =>
      rw [← ih]
      exact congrArg (j h ≫ ·) (hnextj l (t l).1 (t l).2.1 (t l).2.2)
  let val : ∀ {L}, K.obj L → E.obj L := fun x ↦
    (s (Nat.find (hcover x))).app _ ⟨x, Nat.find_spec (hcover x)⟩
  have hval : ∀ {L} (x : K.obj L) k (hx : x ∈ (A k).obj L), val x = (s k).app L ⟨x, hx⟩ :=
    fun x k hx ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app (hs _ _ (Nat.find_min' _ hx)) _)
      (⟨x, Nat.find_spec (hcover x)⟩ : (A _ : SSet.{u}).obj _)).symm
  let l : K ⟶ E :=
    { app := fun L ↦ ↾val
      naturality := fun L L' φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        obtain ⟨k, hk⟩ := hcover x
        show val (K.map φ x) = E.map φ (val x)
        rw [hval x k hk, hval (K.map φ x) k ((A k).map φ hk)]
        exact NatTrans.naturality_apply (s k) φ ⟨x, hk⟩ }
  have hl : ∀ k, (A k).ι ≫ l = s k := fun k ↦
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hval x.1 k x.2
  refine ⟨l, ?_, ?_⟩
  · rw [Category.assoc, hl 0]
    exact ((Category.assoc _ _ _).symm.trans rfl).trans (t 0).2.2
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨k, hk⟩ := hcover x
    show p.app L (val x) = g.app L x
    rw [hval x k hk]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (t k).2.1 L)
      ((j k.le_succ).app L ⟨x, hk⟩)

end IsContractibleSSet

end Canon
