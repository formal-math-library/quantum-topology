import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Reindex
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic

/-!
# Bordisms are essentially constant above a vanishing index

If the `i`-th index vanishes, a bordism is submersive over all times in the later directions, so
the intervals in those directions can be widened linearly to the whole box. This gives a homotopy
inverse to the degeneracy which sets the later indices to zero.
-/

open CategoryTheory Opposite Simplicial Set MonoidalCategory

namespace Canon.Bordism

variable {n m l : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory}

/-- Linear interpolation from the intervals of a family to the interval spanned by all of them. -/
def IntervalFamily.spread {k : ℕ} (I : IntervalFamily k l)
    (u : C(TopologicalSimplex l, unitInterval)) : IntervalFamily k l where
  lo t s := (1 - (u s : ℝ)) * I.lo t s + u s * I.lo 0 s
  hi t s := (1 - (u s : ℝ)) * I.hi t s + u s * I.hi (Fin.last k) s
  continuous_lo t := by
    have h₁ := I.continuous_lo t
    have h₂ := I.continuous_lo 0
    have h₃ : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
    fun_prop
  continuous_hi t := by
    have h₁ := I.continuous_hi t
    have h₂ := I.continuous_hi (Fin.last k)
    have h₃ : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
    fun_prop
  lo_lt_hi t s := by
    obtain ⟨h₀, h₁⟩ := (u s).2
    have ht := I.lo_lt_hi t s
    have h0l : I.lo 0 s < I.hi (Fin.last k) s :=
      ((I.monotone_lo s (Fin.zero_le t)).trans_lt ht).trans_le (I.monotone_hi s (Fin.le_last t))
    rcases h₀.eq_or_lt with h | h
    · simp [← h, ht]
    · nlinarith
  monotone_lo s t t' h := by
    have := mul_le_mul_of_nonneg_left (I.monotone_lo s h) (sub_nonneg.2 (u s).2.2)
    linarith
  monotone_hi s t t' h := by
    have := mul_le_mul_of_nonneg_left (I.monotone_hi s h) (sub_nonneg.2 (u s).2.2)
    linarith

/-- Interpolation of the intervals in the directions above `i`. -/
def IntervalGrid.spreadAbove (I : IntervalGrid k l) (i : Fin n)
    (u : C(TopologicalSimplex l, unitInterval)) : IntervalGrid k l :=
  fun j ↦ if i < j then (I j).spread u else I j

theorem IntervalGrid.box_spreadAbove (I : IntervalGrid k l) (i : Fin n)
    (u : C(TopologicalSimplex l, unitInterval)) : (I.spreadAbove i u).box = I.box := by
  have key : ∀ j s, (I.spreadAbove i u j).lo 0 s = (I j).lo 0 s ∧
      (I.spreadAbove i u j).hi (Fin.last _) s = (I j).hi (Fin.last _) s := fun j s ↦ by
    unfold IntervalGrid.spreadAbove
    split_ifs
    · constructor <;> (simp only [IntervalFamily.spread]; ring)
    · exact ⟨rfl, rfl⟩
  ext q
  simp only [IntervalGrid.box, key]

namespace BordismFamily

/-- A family with vanishing `i`-th index keeps its conditions when the intervals above `i` are
interpolated to the whole box. -/
def spreadAbove (σ : BordismFamily n m k l) (i : Fin n) (hk : k i = 0)
    (u : C(TopologicalSimplex l, unitInterval)) : BordismFamily n m k l where
  intervals := σ.intervals.spreadAbove i u
  part := σ.part
  isBordismFamily β :=
    { mem_box := fun p hp ↦ by
        rw [IntervalGrid.box_spreadAbove]
        exact (σ.isBordismFamily β).mem_box p hp
      exists_chart := (σ.isBordismFamily β).exists_chart
      isClosed := fun p hp hb ↦ (σ.isBordismFamily β).isClosed p hp
        (by rwa [IntervalGrid.box_spreadAbove] at hb)
      proper := fun K hK hKb ↦ (σ.isBordismFamily β).proper K hK
        (by rwa [IntervalGrid.box_spreadAbove] at hKb)
      bounded := (σ.isBordismFamily β).bounded
      submersive := fun p hp j t ht ↦ by
        by_cases hj : i < j
        · have h : p.1.2 i ∈ Ioo ((σ.intervals i).lo 0 p.2)
              ((σ.intervals i).hi (Fin.last (k i)) p.2) := (σ.isBordismFamily β).mem_box p hp i
          have hlast : Fin.last (k i) = 0 := Fin.ext (by simp [hk])
          rw [hlast] at h
          intro w
          obtain ⟨e, he, hew⟩ :=
            (σ.isBordismFamily β).submersive p hp i 0 (Ioo_subset_Icc_self h) w
          exact ⟨e, he, fun j' hj' ↦ hew j' (hj.le.trans hj')⟩
        · simp only [IntervalGrid.spreadAbove, if_neg hj] at ht
          exact (σ.isBordismFamily β).submersive p hp j t ht }
  disjoint := σ.disjoint

theorem spreadAbove_reindex (σ : BordismFamily n m k b.len) (i : Fin n) (hk : k i = 0)
    (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (σ.spreadAbove i hk u).reindex some (fun _ ↦ OrderHom.id) f =
      (σ.reindex some (fun _ ↦ OrderHom.id) f).spreadAbove i hk
        (u.comp (TopologicalSimplex.map f)) := by
  have hI : (σ.intervals.spreadAbove i u).reindex (fun _ ↦ OrderHom.id) f =
      (σ.intervals.reindex (fun _ ↦ OrderHom.id) f).spreadAbove i
        (u.comp (TopologicalSimplex.map f)) := funext fun j ↦ by
    simp only [IntervalGrid.reindex, IntervalGrid.spreadAbove]
    split_ifs <;> rfl
  refine BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦ ?_)
  refine (mem_reindex_part _ _ _).trans (Iff.trans ?_ (mem_reindex_part σ _ f).symm)
  show timeParam p ∈ ((σ.intervals.spreadAbove i u).reindex (fun _ ↦ OrderHom.id) f).box ∧ _ ↔ _
  rw [hI, IntervalGrid.box_spreadAbove]
  rfl

theorem spreadAbove_eq_self (σ : BordismFamily n m k l) (i : Fin n) (hk : k i = 0)
    (u : C(TopologicalSimplex l, unitInterval))
    (h : ∀ j, i < j → ∀ t s, (u s : ℝ) * (σ.intervals j).lo t s = u s * (σ.intervals j).lo 0 s ∧
      (u s : ℝ) * (σ.intervals j).hi t s = u s * (σ.intervals j).hi (Fin.last _) s) :
    σ.spreadAbove i hk u = σ := by
  refine BordismFamily.ext (funext fun j ↦ ?_) rfl
  simp only [spreadAbove, IntervalGrid.spreadAbove]
  split_ifs with hj
  · ext t s
    · have := (h j hj t s).1
      simp only [IntervalFamily.spread]
      linarith
    · have := (h j hj t s).2
      simp only [IntervalFamily.spread]
      linarith
  · rfl

/-- A fully spread family is not changed by making all indices above `i` equal to the first. -/
theorem reindex_spreadAbove_one (σ : BordismFamily n m k a.len) (i : Fin n) (hk : k i = 0)
    (g : ∀ j, Fin (k j + 1) →o Fin (k j + 1)) (hg : ∀ j, i < j ∨ g j = OrderHom.id) :
    (σ.spreadAbove i hk (.const _ 1)).reindex some g (𝟙 a) = σ.spreadAbove i hk (.const _ 1) := by
  have hI : (σ.intervals.spreadAbove i (.const _ 1)).reindex g (𝟙 a) =
      σ.intervals.spreadAbove i (.const _ 1) := funext fun j ↦ by
    simp only [IntervalGrid.reindex, IntervalGrid.spreadAbove]
    by_cases hj : i < j
    · ext t s <;> simp [IntervalFamily.reindex, IntervalFamily.spread, hj]
    · rw [(hg j).resolve_left hj]
      ext t s <;> simp [IntervalFamily.reindex, hj]
  refine BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦ ?_)
  refine (mem_reindex_part _ _ _).trans ?_
  show timeParam p ∈ ((σ.intervals.spreadAbove i (.const _ 1)).reindex g (𝟙 a)).box ∧ _ ↔ _
  rw [hI, IntervalGrid.box_spreadAbove, TopologicalSimplex.map_id]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(σ.isBordismFamily β).mem_box p h, h⟩⟩

end BordismFamily

namespace StructuredFamily

variable {S : FamilyPresheaf n}

/-- Interpolation of intervals does not change the underlying family of submanifolds, so keeps a
structure on it. -/
def spreadAbove (σ : StructuredFamily S m k a) (i : Fin n) (hk : k i = 0)
    (u : C(TopologicalSimplex a.len, unitInterval)) : StructuredFamily S m k a :=
  ⟨σ.family.spreadAbove i hk u, σ.str⟩

theorem spreadAbove_reindex (σ : StructuredFamily S m k b) (i : Fin n) (hk : k i = 0)
    (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (σ.spreadAbove i hk u).reindex some (fun _ ↦ OrderHom.id) f =
      (σ.reindex some (fun _ ↦ OrderHom.id) f).spreadAbove i hk
        (u.comp (TopologicalSimplex.map f)) :=
  mk_pull_eq (σ.family.spreadAbove_reindex i hk u f)
    ((σ.family.spreadAbove i hk u).isOpenPullback_reindex _ _ f)
    (σ.family.isOpenPullback_reindex _ _ f) σ.str

theorem spreadAbove_eq_self (σ : StructuredFamily S m k a) (i : Fin n) (hk : k i = 0)
    (u : C(TopologicalSimplex a.len, unitInterval))
    (h : ∀ j, i < j → ∀ t s, (u s : ℝ) * (σ.family.intervals j).lo t s =
        u s * (σ.family.intervals j).lo 0 s ∧
      (u s : ℝ) * (σ.family.intervals j).hi t s =
        u s * (σ.family.intervals j).hi (Fin.last _) s) :
    σ.spreadAbove i hk u = σ :=
  Sigma.ext (σ.family.spreadAbove_eq_self i hk u h) HEq.rfl

theorem reindex_spreadAbove_one (σ : StructuredFamily S m k a) (i : Fin n) (hk : k i = 0)
    (g : ∀ j, Fin (k j + 1) →o Fin (k j + 1)) (hg : ∀ j, i < j ∨ g j = OrderHom.id) :
    (σ.spreadAbove i hk (.const _ 1)).reindex some g (𝟙 a) = σ.spreadAbove i hk (.const _ 1) :=
  (mk_pull_eq (σ.family.reindex_spreadAbove_one i hk g hg)
    ((σ.family.spreadAbove i hk _).isOpenPullback_reindex _ _ _) (IsOpenPullback.refl _)
    σ.str).trans (Sigma.ext rfl (heq_of_eq (S.pull_refl σ.str)))

end StructuredFamily

end Canon.Bordism

namespace Canon

open Bordism MultiSimplicialSpace

variable {n : ℕ}

/-- Bordisms with any structure are essentially constant above a vanishing index. -/
theorem isWeakEquivalence_toZeroAbove_gammaSpace (S : FamilyPresheaf n) (m : ℕ) (i : Fin n)
    (k : MultiSimplex n) (hk : k i = ⦋0⦌) :
    IsWeakEquivalence
      (((StructuredFamily.gammaSpace S).level m).map (toZeroAbove i k).op) := by
  set X := (StructuredFamily.gammaSpace S).level m
  have hk0 : (k i).len = 0 := by simp [hk]
  let H : X.obj (op k) ⊗ Δ[1] ⟶ X.obj (op k) :=
    { app := fun L ↦ ↾fun x ↦ StructuredFamily.spreadAbove x.1 i hk0 (edgeParam x.2)
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine Eq.trans ?_
          (StructuredFamily.spreadAbove_reindex x.1 i hk0 (edgeParam x.2) f.unop).symm
        show StructuredFamily.spreadAbove _ i hk0 (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) = _
        rw [edgeParam_map]
        rfl }
  let s : zeroAbove i k ⟶ k := fun j ↦
    if h : i < j then eqToHom (if_pos h) ≫ SimplexCategory.const _ _ 0 else eqToHom (if_neg h)
  have hsd : s ≫ toZeroAbove i k = 𝟙 (zeroAbove i k) := funext fun j ↦ by
    show s j ≫ toZeroAbove i k j = 𝟙 _
    by_cases h : i < j
    · have : zeroAbove i k j = ⦋0⦌ := if_pos h
      apply (cancel_mono (eqToHom this)).1
      exact SimplexCategory.isTerminalZero.hom_ext _ _
    · simp only [s, toZeroAbove, dif_neg h]
      exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  set d := X.map (toZeroAbove i k).op
  have h₀ : SSet.ι₀ ≫ H = 𝟙 _ := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _
    fun x ↦ StructuredFamily.spreadAbove_eq_self x i hk0 _ fun j _ t p ↦ by
      have aux : ∀ u a b : ℝ, u = 0 → u * a = u * b := fun u a b h ↦ by simp [h]
      exact ⟨aux _ _ _ ((edgeParam_const 0 p).trans Nat.cast_zero),
        aux _ _ _ ((edgeParam_const 0 p).trans Nat.cast_zero)⟩)
  have hde : d ≫ SSet.ι₁ ≫ H = d := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _
    fun y ↦ StructuredFamily.spreadAbove_eq_self _ i hk0 _ fun j hj t p ↦ by
      have h0 : (zeroAbove i k j).len = 0 := by simp [zeroAbove, hj]
      have hsub : ∀ q q' : Fin ((zeroAbove i k j).len + 1), q = q' := fun q q' ↦
        Fin.ext (by omega)
      let g := (toZeroAbove i k j).toOrderHom
      let y' : StructuredFamily S m (fun j ↦ (zeroAbove i k j).len) L.unop := y
      constructor
      · exact congrArg (fun q ↦ (_ : ℝ) * (y'.family.intervals j).lo q
          (TopologicalSimplex.map (𝟙 L.unop) p)) (hsub (g t) (g 0))
      · exact congrArg (fun q ↦ (_ : ℝ) * (y'.family.intervals j).hi q
          (TopologicalSimplex.map (𝟙 L.unop) p)) (hsub (g t) (g (Fin.last _))))
  have hed : (SSet.ι₁ ≫ H) ≫ X.map (toZeroAbove i k ≫ s).op = SSet.ι₁ ≫ H :=
    NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      have hu : edgeParam (SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.const L.unop ⦋1⦌ (1 : Fin 2)) : (Δ[1] : SSet.{0}).obj L) =
            ContinuousMap.const _ 1 := ContinuousMap.ext fun p ↦ Subtype.ext
        ((edgeParam_const 1 p).trans (by simp))
      show StructuredFamily.reindex (StructuredFamily.spreadAbove x i hk0 (edgeParam _)) some _ _ =
        StructuredFamily.spreadAbove x i hk0 (edgeParam _)
      erw [hu]
      refine StructuredFamily.reindex_spreadAbove_one x i hk0 _ fun j ↦ ?_
      by_cases h : i < j
      · exact Or.inl h
      · right
        show (toZeroAbove i k j ≫ s j).toOrderHom = OrderHom.id
        simp only [s, toZeroAbove, dif_neg h]
        erw [eqToHom_trans, eqToHom_refl]
        rfl)
  refine IsWeakEquivalence.of_isHomotopic (g := (SSet.ι₁ ≫ H) ≫ X.map s.op)
    (IsHomotopic.of_eq ?_) ?_
  · rw [← Category.assoc, hde, ← X.map_comp, ← op_comp, hsd, op_id, X.map_id]
  · refine (IsHomotopic.of_eq ?_).trans (IsHomotopic.of_homotopy H h₀ rfl).symm
    rw [Category.assoc, ← X.map_comp, ← op_comp]
    exact hed

/-- Bordisms with the trivial structure are all bordisms. -/
theorem isIso_forget_const (n : ℕ) :
    IsIso (StructuredFamily.forget ((Functor.const (Family n)ᵒᵖ).obj PUnit.{1})) := by
  have : ∀ A,
      IsIso ((StructuredFamily.forget ((Functor.const (Family n)ᵒᵖ).obj PUnit.{1})).app A) :=
    fun A ↦ by
      have : ∀ L, IsIso (((StructuredFamily.forget
          ((Functor.const (Family n)ᵒᵖ).obj PUnit.{1})).app A).app L) := fun L ↦
        (isIso_iff_bijective _).2 ⟨fun x y h ↦ Sigma.ext h HEq.rfl, fun σ ↦ ⟨⟨σ, PUnit.unit⟩, rfl⟩⟩
      exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Bordisms are essentially constant above a vanishing index. -/
theorem isWeakEquivalence_toZeroAbove_pBord (m : ℕ) (i : Fin n) (k : MultiSimplex n)
    (hk : k i = ⦋0⦌) :
    IsWeakEquivalence (((PBord n).level m).map (toZeroAbove i k).op) := by
  have := isIso_forget_const n
  let S := (Functor.const (Family n)ᵒᵖ).obj PUnit.{1}
  have h := isWeakEquivalence_toZeroAbove_gammaSpace S m i k hk
  let F := StructuredFamily.forget S
  have hI : ∀ A, IsIso (F.app A) := fun A ↦ by dsimp [F, S]; infer_instance
  have hF : ((StructuredFamily.gammaSpace S).level m).map (toZeroAbove i k).op ≫
      F.app (SegalGamma.mk m, op k) =
    F.app (SegalGamma.mk m, op (zeroAbove i k)) ≫
      ((PBord n).level m).map (toZeroAbove i k).op := F.naturality _
  have := h.comp (IsWeakEquivalence.of_isIso (F.app (SegalGamma.mk m, op k)))
  rw [hF] at this
  exact (IsWeakEquivalence.comp_iff_right (@IsWeakEquivalence.of_isIso _ _ _ (hI _))).1 this

/-- Framed bordisms are essentially constant above a vanishing index. -/
theorem isWeakEquivalence_toZeroAbove_pBordFr (m : ℕ) (i : Fin n) (k : MultiSimplex n)
    (hk : k i = ⦋0⦌) :
    IsWeakEquivalence (((PBordFr n).level m).map (toZeroAbove i k).op) :=
  isWeakEquivalence_toZeroAbove_gammaSpace (framingStructure n) m i k hk

end Canon
