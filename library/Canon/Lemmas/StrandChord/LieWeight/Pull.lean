/-
The weight of chord diagrams commutes with cabling.
-/
import Mathlib.Data.Fin.Tuple.Sort
import Canon.Lemmas.Lie.Cabling
import Canon.Lemmas.StrandChord.Erase
import Canon.Lemmas.StrandChord.LieWeight.Basic

/-!
# The weight of chord diagrams commutes with cabling

For labels in a Lie algebra, read in its universal enveloping algebra, the state sum of a chord
diagram turns the cabling maps of chord diagrams into the cabling maps of the tensor powers of
the enveloping algebra (`ChordAlgebra.lieWeight_pull`): a label at an end on the strand `j` goes
to the sum of this label over the strands above `j`, which are the places to which a lifting may
move the end.

## Main statements

* `Diagram.sum_rawLifts_image_pair`: a sum over the sets of chords over given chords is a sum
  over the choices of strands for their ends.
* `ChordAlgebra.lieWeight_pull`: naturality of the weight.
-/

open scoped TensorProduct

noncomputable section

namespace StrandChord

variable {ι κ : Type*}

namespace Raw

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {n : ℕ} {α : Type*}
  [Fintype α]

/-- The state sum depends only on the order of the ends on every strand. -/
theorem stateSum_congr_order [DecidableEq ι] [DecidableEq α] {H H' : ℕ}
    {e e' : α × Bool → ι × ℕ} (he : Function.Injective e) (he' : Function.Injective e')
    (hH : ∀ p, (e p).2 < H) (hH' : ∀ p, (e' p).2 < H') (h1 : ∀ p, (e' p).1 = (e p).1)
    (h2 : ∀ p q, (e p).1 = (e q).1 → ((e' p).2 < (e' q).2 ↔ (e p).2 < (e q).2)) (x : Fin n → A) :
    stateSum R H e x = stateSum R H' e' x := by
  classical
  have hrank : ∀ q, rank (Finset.univ.image e') (e' q) = rank (Finset.univ.image e) (e q) := by
    intro q
    simp only [rank, h1 q]
    refine Prod.ext rfl ?_
    simp only [Finset.filter_image]
    rw [Finset.card_image_of_injective _ he', Finset.card_image_of_injective _ he]
    refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
    simp only [h1]
    exact and_congr_right fun hp => h2 p q hp
  obtain ⟨K, hK⟩ : ∃ K, ∀ p, (rank (Finset.univ.image e) (e p)).2 < K :=
    ⟨(Finset.univ.sup fun p => (rank (Finset.univ.image e) (e p)).2) + 1, fun p =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun p => (rank (Finset.univ.image e) (e p)).2)
        (Finset.mem_univ p))⟩
  rw [stateSum_rank he x hH hK, stateSum_rank he' x hH' fun p => by rw [hrank]; exact hK p]
  exact congrArg (fun f => stateSum R K f x) (funext fun p => (hrank p).symm)

end Raw

namespace Diagram

variable [DecidableEq ι] [DecidableEq κ] [Fintype κ] (f : κ → Option ι)

/-- A sum over the sets of chords lying over the chords with the ends `e` is a sum over the
choices of a strand above each end. -/
theorem sum_rawLifts_image_pair {M : Type*} [AddCommMonoid M] :
    ∀ {m : ℕ} {e : Fin m × Bool → ι × ℕ}, Function.Injective e →
      ∀ F : Finset (Sym2 (κ × ℕ)) → M,
    ∑ S ∈ rawLifts f (Finset.univ.image fun a => s(e (a, false), e (a, true))), F S =
      ∑ s ∈ Fintype.piFinset fun p => Finset.univ.filter fun c => f c = some (e p).1,
        F (Finset.univ.image fun a =>
          s((s (a, false), (e (a, false)).2), (s (a, true), (e (a, true)).2))) := by
  intro m
  induction m with
  | zero =>
    intro e _ F
    have h0 : rawLifts f (∅ : Finset (Sym2 (ι × ℕ))) = {∅} := by
      ext S
      simp [rawLifts, chordsOver]
    have h1 : (Fintype.piFinset fun p : Fin 0 × Bool =>
        Finset.univ.filter fun c => f c = some (e p).1) = {fun p => p.1.elim0} := by
      ext s
      simp [funext_iff]
    simp [h0]
  | succ m ih =>
    intro e he F
    set e₁ : Fin m × Bool → ι × ℕ := fun p => e (p.1.succ, p.2) with he₁
    have he₁' : Function.Injective e₁ := fun p q h => by
      have := he h
      simp only [Prod.ext_iff, Fin.succ_inj] at this
      exact Prod.ext this.1 this.2
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        insert 0 (Finset.univ.image Fin.succ) := by
      ext a
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩ <;> simp
    have hne : e (0, false) ≠ e (0, true) := fun h => by simpa using he h
    have hnot : e (0, false) ∉ Raw.points
        (Finset.univ.image fun a : Fin m => s(e₁ (a, false), e₁ (a, true))) := by
      rw [Raw.points_image_pair, Finset.mem_image]
      rintro ⟨⟨a, c⟩, -, h⟩
      have := he h
      simp [Fin.succ_ne_zero] at this
    rw [huniv, Finset.image_insert, Finset.image_image]
    rw [show ((fun a => s(e (a, false), e (a, true))) ∘ Fin.succ) =
      fun a : Fin m => s(e₁ (a, false), e₁ (a, true)) from rfl, sum_rawLifts_insert f hne hnot]
    simp only [ih he₁']
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij'
      (fun q _ => fun p => if p.2 then
          Fin.cons (α := fun _ => κ) q.2 (fun a => q.1.2 (a, true)) p.1
        else Fin.cons (α := fun _ => κ) q.1.1 (fun a => q.1.2 (a, false)) p.1)
      (fun s _ => ((s (0, false), fun p => s (p.1.succ, p.2)), s (0, true)))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, t⟩, b⟩ hq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset] at hq ⊢
      rintro ⟨i, c⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> cases c
      · simpa using hq.1.1
      · simpa using hq.2
      · simpa using hq.1.2 (j, false)
      · simpa using hq.1.2 (j, true)
    · intro s hs
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset] at hs ⊢
      exact ⟨⟨hs _, fun p => hs _⟩, hs _⟩
    · rintro ⟨⟨a, t⟩, b⟩ _
      refine Prod.ext (Prod.ext (by simp) (funext ?_)) (by simp)
      rintro ⟨j, c⟩
      cases c <;> simp
    · intro s _
      funext ⟨i, c⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> cases c <;> simp
    · rintro ⟨⟨a, t⟩, b⟩ _
      simp only [Finset.image_insert, Finset.image_image, Function.comp_def, Fin.cons_zero,
        Fin.cons_succ, he₁, if_true, if_false, Bool.false_eq_true]

end Diagram

section Enveloping

open UniversalEnvelopingAlgebra

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
  [DecidableEq ι] [DecidableEq κ]

/-- The labels given by elements of the Lie algebra at distinct heights, one for each height
below `N`. -/
def levelLabel {N : ℕ} (c : Fin N → ι) (ξ : Fin N → g) (z : ι × ℕ) :
    UniversalEnvelopingAlgebra k g :=
  if h : z.2 < N then
    if c ⟨z.2, h⟩ = z.1 then UniversalEnvelopingAlgebra.ι k (ξ ⟨z.2, h⟩) else 1
  else 1

/-- The product of labels at distinct heights: the label of the top height in its factor times
the product of the labels below it. -/
theorem tensorVal_levelLabel_succ {N : ℕ} (c : Fin (N + 1) → ι) (ξ : Fin (N + 1) → g) :
    Raw.tensorVal k (N + 1) (levelLabel c ξ : ι × ℕ → UniversalEnvelopingAlgebra k g) =
      legAt k g ι (c (Fin.last N)) (ξ (Fin.last N)) *
        Raw.tensorVal k N (levelLabel (fun h => c h.castSucc) fun h => ξ h.castSucc) := by
  rw [legAt_apply, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, Raw.tensorVal,
    Raw.tensorVal, PiTensorProduct.tprod_mul_tprod]
  refine congrArg _ (funext fun i => ?_)
  rw [Pi.mul_apply, Raw.strandProd_succ]
  congr 1
  · rw [levelLabel, dif_pos N.lt_succ_self]
    by_cases h : c (Fin.last N) = i
    · subst h
      rw [Pi.mulSingle_eq_same]
      exact if_pos rfl
    · rw [Pi.mulSingle_eq_of_ne (fun e => h e.symm)]
      exact if_neg h
  · refine Raw.strandProd_congr fun h hh => ?_
    simp only [levelLabel, dif_pos (Nat.lt_succ_of_lt hh), dif_pos hh]
    rfl

variable [Fintype ι] [Fintype κ] (f : κ → Option ι)

/-- A cabling map sends a product of labels at distinct heights to the sum over the choices of a
strand above each of them. -/
theorem pull_tensorVal_levelLabel :
    ∀ {N : ℕ} (c : Fin N → ι) (ξ : Fin N → g),
      UniversalEnvelopingAlgebra.pull k g f
          (Raw.tensorVal k N (levelLabel c ξ : ι × ℕ → UniversalEnvelopingAlgebra k g)) =
        ∑ s ∈ Fintype.piFinset fun h => Finset.univ.filter fun a => f a = some (c h),
          Raw.tensorVal k N (levelLabel s ξ) := by
  intro N
  induction N with
  | zero =>
    intro c ξ
    have h1 : (Fintype.piFinset fun h : Fin 0 =>
        Finset.univ.filter fun a => f a = some (c h)) = {fun h => h.elim0} := by
      ext s
      simp [funext_iff]
    rw [h1, Finset.sum_singleton]
    exact map_one (UniversalEnvelopingAlgebra.pull k g f)
  | succ N ih =>
    intro c ξ
    rw [tensorVal_levelLabel_succ, map_mul, pull_legAt, ih, Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine Finset.sum_bij' (fun q _ => Fin.snoc (α := fun _ => κ) q.2 q.1)
      (fun s _ => (s (Fin.last N), fun h => s h.castSucc)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, t⟩ hq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset] at hq ⊢
      intro h
      rcases Fin.eq_castSucc_or_eq_last h with ⟨j, rfl⟩ | rfl
      · simpa using hq.2 j
      · simpa using hq.1
    · intro s hs
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset] at hs ⊢
      exact ⟨hs _, fun h => hs _⟩
    · rintro ⟨a, t⟩ _
      simp
    · intro s _
      exact Fin.snoc_init_self s
    · rintro ⟨a, t⟩ _
      rw [tensorVal_levelLabel_succ]
      simp

omit [Fintype ι] [Fintype κ] in
/-- With the ends at distinct heights, one at every height below `N`, the labels of a state are
the labels of the levels. -/
theorem stateLabel_eq_levelLabel {α : Type*} {n N : ℕ} (q : α × Bool ≃ Fin N)
    (w : α × Bool → ι) (b : Fin n → g) (σ : α → Fin n) :
    Raw.stateLabel (fun p => (w p, (q p : ℕ))) (fun a => UniversalEnvelopingAlgebra.ι k (b a)) σ =
      levelLabel (fun h => w (q.symm h)) fun h => b (σ (q.symm h).1) := by
  have hinj : Function.Injective fun p => (w p, (q p : ℕ)) := fun p p' h =>
    q.injective (Fin.ext (Prod.mk.inj h).2)
  funext z
  by_cases h : z ∈ Set.range fun p => (w p, (q p : ℕ))
  · obtain ⟨p, rfl⟩ := h
    refine (Raw.stateLabel_apply hinj _ σ p).trans ?_
    rw [levelLabel, dif_pos (q p).isLt]
    simp
  · rw [Raw.stateLabel_of_notMem _ _ _ h, levelLabel]
    split_ifs with h1 h2 <;> try rfl
    exact absurd ⟨q.symm ⟨z.2, h1⟩, Prod.ext h2 (by simp)⟩ h

namespace ChordAlgebra

variable {n : ℕ} {b : Fin n → g}

/-- **Naturality of the weight.**  For labels in a Lie algebra, read in its enveloping algebra,
the weight of a cabled element is the cabled weight. -/
theorem lieWeight_pull
    (hx : Raw.IsInvariantFamily k fun a => UniversalEnvelopingAlgebra.ι k (b a))
    (X : ChordAlgebra k ι) :
    lieWeight k hx (ChordAlgebra.pull k f X) =
      UniversalEnvelopingAlgebra.pull k g f (lieWeight k hx X) := by
  refine AlgHom.congr_fun (algHom_ext k (φ := (lieWeight k hx).comp (ChordAlgebra.pull k f))
    (ψ := (UniversalEnvelopingAlgebra.pull k g f).comp (lieWeight k hx)) fun D => ?_) X
  classical
  set x : Fin n → UniversalEnvelopingAlgebra k g := fun a => UniversalEnvelopingAlgebra.ι k (b a)
  set m := Fintype.card D.chords
  set π : Fin m ≃ D.chords := (Fintype.equivFin _).symm
  set e : Fin m × Bool → ι × ℕ := fun p => Raw.setEnd D.chords (π p.1, p.2) with he_def
  have he : Function.Injective e := (Raw.setEnd_injective D.isValid_chords).comp fun p p' h => by
    simpa [Prod.ext_iff] using h
  have hset : (D.chords : Set (Sym2 (ι × ℕ))) =
      Set.range fun a => s(e (a, false), e (a, true)) := by
    rw [← Raw.range_setEnd D.chords]
    exact (π.surjective.range_comp fun a =>
      s(Raw.setEnd D.chords (a, false), Raw.setEnd D.chords (a, true))).symm
  have himage : D.chords = Finset.univ.image fun a => s(e (a, false), e (a, true)) :=
    Finset.coe_injective (by rw [hset, Finset.coe_image, Finset.coe_univ, Set.image_univ])
  have hH : ∀ p, (e p).2 < 2 * D.degree := fun p =>
    D.snd_lt_two_mul_degree (Raw.setEnd_mem_points _ _)
  obtain ⟨N, q, hq⟩ : ∃ (N : ℕ) (q : Fin m × Bool ≃ Fin N),
      ∀ p p', (e p).2 < (e p').2 → (q p : ℕ) < (q p' : ℕ) := by
    set u := (Fintype.equivFin (Fin m × Bool)).symm with hu
    set v := fun h => (e (u h)).2 with hv
    refine ⟨_, u.symm.trans (Tuple.sort v).symm, fun p p' h => not_le.mp fun hle => ?_⟩
    have := Tuple.monotone_sort v (Fin.le_def.mpr hle)
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply, hv] at this
    omega
  have hord : ∀ (w : Fin m × Bool → κ), (∀ p, f (w p) = some (e p).1) →
      ∀ p p', w p = w p' → ((q p : ℕ) < (q p' : ℕ) ↔ (e p).2 < (e p').2) := by
    intro w hw p p' hpp
    refine ⟨fun h => ?_, fun h => hq p p' h⟩
    rcases lt_trichotomy (e p).2 (e p').2 with h1 | h1 | h1
    · exact h1
    · have he1 : (e p).1 = (e p').1 := Option.some_injective _ (by rw [← hw, ← hw, hpp])
      exact absurd (he (Prod.ext he1 h1)) fun h2 => by subst h2; exact lt_irrefl _ h
    · exact absurd (hq p' p h1) (not_lt.mpr h.le)
  have hD : D.lieValue k x = Raw.stateSum k N (fun p => ((e p).1, (q p : ℕ))) x := by
    conv_lhs => rw [← Diagram.ofRaw_chords D]
    rw [Diagram.lieValue_ofRaw x he hset hH]
    refine Raw.stateSum_congr_order he (fun p p' h => q.injective (Fin.ext (Prod.mk.inj h).2))
      hH (fun p => (q p).isLt) (fun p => rfl) (fun p p' hpp => ?_) x
    show (q p : ℕ) < (q p' : ℕ) ↔ _
    refine ⟨fun h => ?_, fun h => hq p p' h⟩
    rcases lt_trichotomy (e p).2 (e p').2 with h1 | h1 | h1
    · exact h1
    · obtain rfl := he (Prod.ext hpp h1)
      exact absurd h (lt_irrefl _)
    · exact absurd (hq p' p h1) (not_lt.mpr h.le)
  show lieWeight k hx (ChordAlgebra.pull k f (of k ι D)) =
    UniversalEnvelopingAlgebra.pull k g f (lieWeight k hx (of k ι D))
  rw [pull_of, Diagram.sum_map_lifts, map_sum, lieWeight_of, hD, Raw.stateSum, map_sum]
  simp only [stateLabel_eq_levelLabel, pull_tensorVal_levelLabel, x]
  conv_rhs => rw [Finset.sum_comm]
  rw [himage, Diagram.sum_rawLifts_image_pair f he]
  refine Finset.sum_equiv (Equiv.arrowCongr q (Equiv.refl κ)) (fun s => ?_) fun s hs => ?_
  · simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
      id_eq]
    exact ⟨fun h i => h _, fun h p => by simpa using h (q p)⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hes : Function.Injective fun p => (s p, (e p).2) := fun p p' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact he (Prod.ext (Option.some_injective _ (by rw [← hs, ← hs, h1])) h2)
    rw [lieWeight_of, Diagram.lieValue_ofRaw x hes
      (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]) hH]
    rw [Raw.stateSum_congr_order hes (e' := fun p => (s p, (q p : ℕ)))
      (fun p p' h => q.injective (Fin.ext (Prod.mk.inj h).2)) hH (fun p => (q p).isLt)
      (fun p => rfl) (fun p p' hpp => hord s hs p p' hpp) x, Raw.stateSum]
    simp only [stateLabel_eq_levelLabel, x]
    rfl

end ChordAlgebra

end Enveloping

end StrandChord

end
