/-
The trace of a braid on a retract of a tensor power is the value of the cabled braid.
-/
import Canon.Lemmas.BraidRep.CableGen
import Canon.Lemmas.BraidRep.CableRetract
import Canon.Lemmas.QuantumInvariant.TypeACabling.CableCommute
import Canon.Lemmas.QuiverSeries.SkeinModel.RibbonTrace

/-!
# Braids on a retract of a tensor power of a Hecke object

Let `S` be a retract of `X^{⊗r}` whose idempotent is the action of an idempotent `E` of the skein
algebra on `r` strands.  The action of a braid on `S^{⊗k}` is the action of the cabled braid on
`X^{⊗(r k)}` between idempotents, so its trace is the framed HOMFLY value of the cable with the
idempotent on one strand of every cycle.

## Main results

* `QuiverSeries.SkeinModel.rep_hom_comp_cableIncl`: braids of cables.
* `QuiverSeries.SkeinModel.ribbonTrace_rep_retract`: the trace.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace QuiverSeries.SkeinModel

universe w v u

open BraidRep Braid ArtinFamily

section Factor

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] (Y : C)

omit [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- The identity placed on a factor. -/
theorem onFactor_id : ∀ n c : ℕ, onFactor Y (𝟙 Y) n c = 𝟙 (tensorPow Y n)
  | 0, _ => rfl
  | n + 1, 0 => id_whiskerRight Y (tensorPow Y n)
  | n + 1, c + 1 => by
    show Y ◁ onFactor Y (𝟙 Y) n c = _
    rw [onFactor_id n c, MonoidalCategory.whiskerLeft_id]
    rfl

omit [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- A composite placed on a factor. -/
theorem onFactor_comp (g h : Y ⟶ Y) :
    ∀ n c : ℕ, onFactor Y (g ≫ h) n c = onFactor Y g n c ≫ onFactor Y h n c
  | 0, _ => (Category.id_comp _).symm
  | n + 1, 0 => comp_whiskerRight g h (tensorPow Y n)
  | n + 1, c + 1 => by
    show Y ◁ onFactor Y (g ≫ h) n c = _
    rw [onFactor_comp g h n c, MonoidalCategory.whiskerLeft_comp]
    rfl

/-- An endomorphism placed on one of the factors, as a linear map. -/
def onFactorLin : ∀ n c : ℕ, c < n → (End Y →ₗ[K] End (tensorPow Y n))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ =>
    { toFun := fun g => g ▷ tensorPow Y n
      map_add' := fun g h => MonoidalPreadditive.add_whiskerRight g h
      map_smul' := fun r g => MonoidalLinear.smul_whiskerRight r g (tensorPow Y n) }
  | n + 1, c + 1, h =>
    { toFun := fun g => Y ◁ onFactorLin n c (Nat.lt_of_succ_lt_succ h) g
      map_add' := fun g h' => by rw [map_add]; exact MonoidalPreadditive.whiskerLeft_add _ _
      map_smul' := fun r g => by rw [map_smul]; exact MonoidalLinear.whiskerLeft_smul Y r _ }

/-- The linear map places the endomorphism. -/
theorem onFactorLin_apply : ∀ (n c : ℕ) (h : c < n) (g : End Y),
    (onFactorLin (K := K) Y n c h g : tensorPow Y n ⟶ tensorPow Y n) = onFactor Y g n c
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _, _ => rfl
  | n + 1, c + 1, h, g => by
    show Y ◁ onFactorLin (K := K) Y n c _ g = _
    rw [onFactorLin_apply n c _ g]
    rfl

omit [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- An endomorphism on all factors is the product of its copies on the factors. -/
theorem prod_ofFn_onFactor (g : Y ⟶ Y) : ∀ n : ℕ,
    (List.ofFn fun c : Fin n => End.of (onFactor Y g n c)).prod = tensorPowMap g n
  | 0 => rfl
  | n + 1 => by
    let W : End (tensorPow Y n) →* End (tensorPow Y (n + 1)) :=
      { toFun := fun h => Y ◁ h
        map_one' := MonoidalCategory.whiskerLeft_id _ _
        map_mul' := fun a b => MonoidalCategory.whiskerLeft_comp Y b a }
    have h : (List.ofFn fun c : Fin n => End.of (onFactor Y g (n + 1) (c.succ : Fin (n + 1)))).prod =
        Y ◁ tensorPowMap g n := by
      rw [← prod_ofFn_onFactor g n]
      show _ = W _
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [List.ofFn_succ, List.prod_cons, h]
    exact (tensorHom_def' g (tensorPowMap g n)).symm

end Factor

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {q : Kˣ} {X : C}
  (hskein : (β_ X X).hom - (β_ X X).inv = ((q : K) - (q : K)⁻¹) • 𝟙 (X ⊗ X)) {r k : ℕ}

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- Composition on the two sides is additive. -/
theorem conj_add {A B : C} (u : A ⟶ B) (v : B ⟶ A) (g h : B ⟶ B) :
    u ≫ (g + h) ≫ v = u ≫ g ≫ v + u ≫ h ≫ v := by
  rw [Preadditive.add_comp, Preadditive.comp_add]

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- Composition on the two sides is linear. -/
theorem conj_smul {A B : C} (u : A ⟶ B) (v : B ⟶ A) (t : K) (g : B ⟶ B) :
    u ≫ (t • g) ≫ v = t • (u ≫ g ≫ v) := by
  rw [Linear.smul_comp, Linear.comp_smul]

/-- An endomorphism of a cable placed among the cables. -/
def placeHom (c : ℕ) (hc : c < k) : End (tensorPow X r) →ₐ[K] End (tensorPow X (r * k)) :=
  AlgHom.ofLinearMap
    { toFun := fun g => (cableIso X r k).inv ≫ onFactorLin (K := K) (tensorPow X r) k c hc g ≫
        (cableIso X r k).hom
      map_add' := fun g h => by
        rw [map_add]
        exact conj_add _ _ _ _
      map_smul' := fun t g => by
        rw [map_smul]
        exact conj_smul _ _ t _ }
    (by
      show _ ≫ _ ≫ _ = 𝟙 (tensorPow X (r * k))
      rw [onFactorLin_apply, End.one_def, onFactor_id, Category.id_comp, Iso.inv_hom_id])
    fun g h => by
      show _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ _ ≫ _ ≫ _
      rw [onFactorLin_apply, onFactorLin_apply, onFactorLin_apply, End.mul_def, onFactor_comp]
      simp

omit [BraidedCategory C] in
/-- A placed endomorphism, unfolded. -/
theorem placeHom_apply (c : ℕ) (hc : c < k) (g : End (tensorPow X r)) :
    (placeHom (K := K) c hc g : tensorPow X (r * k) ⟶ tensorPow X (r * k)) =
      (cableIso X r k).inv ≫ onFactor (tensorPow X r) g k c ≫ (cableIso X r k).hom := by
  show _ ≫ _ ≫ _ = _
  rw [onFactorLin_apply]

/-- The skein algebra of one cable acts on that cable. -/
theorem repSkein_shiftAlg (c : ℕ) (hc : c < k) (ho : r * c + r ≤ r * k)
    (u : Homfly.SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) r) :
    repSkein hskein (r * k) (Homfly.SkeinAlgebra.shiftAlg _ _ (r * c) ho u) =
      placeHom (K := K) c hc (repSkein hskein r u) := by
  have h : ((placeHom (K := K) c hc).toMonoidHom.comp (repEnd X r)) =
      (repEnd X (r * k)).comp (BraidGroup.shiftHom (r * c) ho) :=
    BraidGroup.monoidHom_ext fun i => by
      show placeHom (K := K) c hc (repEnd X r (BraidGroup.σ i)) =
        repEnd X (r * k) (BraidGroup.shiftHom (r * c) ho (BraidGroup.σ i))
      rw [BraidGroup.shiftHom_σ, repEnd_σ, repEnd_σ, genNat_eq_placeNat, genNat_eq_placeNat]
      exact (placeHom_apply (K := K) c hc _).trans
        (cableIso_conj_onFactor_placeNat X _ r (by have := i.isLt; omega) k c hc)
  have e : (repSkein hskein (r * k)).toLinearMap.comp
        (Homfly.SkeinAlgebra.shiftAlg _ _ (r * c) ho).toLinearMap =
      (placeHom (K := K) c hc).toLinearMap.comp (repSkein hskein r).toLinearMap :=
    QuantumInvariant.skein_linearMap_ext fun β => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Homfly.SkeinAlgebra.shiftAlg_ofBraid, repSkein_ofBraid]
      exact (DFunLike.congr_fun h β).symm
  exact LinearMap.congr_fun e u

omit [MonoidalPreadditive C] in
/-- The places of a run of crossings. -/
theorem repEnd_descProd {M : ℕ} : ∀ (o b : ℕ), o + b < M ∨ b = 0 →
    (repEnd X M (descProd (shift o (BraidGroup.σNat M)) b) : tensorPow X M ⟶ tensorPow X M) =
      genWord X M ((List.range b).map (o + ·))
  | o, 0, _ => by rw [descProd_zero, map_one]; rfl
  | o, b + 1, h => by
    rw [descProd_succ, map_mul, End.mul_def, repEnd_descProd o b (by omega), shift_apply,
      BraidGroup.σNat_of_lt (show o + b < M - 1 by omega), repEnd_σ, List.range_succ,
      List.map_append, genWord_append, List.map_singleton, genWord_cons, genWord_nil,
      Category.comp_id]

omit [MonoidalPreadditive C] in
/-- The places of the crossing of two blocks. -/
theorem repEnd_blockProd {M o b : ℕ} : ∀ a, o + a + b ≤ M →
    (repEnd X M (blockProd (shift o (BraidGroup.σNat M)) a b) : tensorPow X M ⟶ tensorPow X M) =
      genWord X M ((List.range a).reverse.flatMap fun s => (List.range b).map fun t => o + s + t)
  | 0, _ => by rw [blockProd_zero_left, map_one]; rfl
  | a + 1, h => by
    rw [blockProd_succ_left, map_mul, End.mul_def, repEnd_blockProd a (by omega), shift_shift,
      repEnd_descProd (o + a) b (by omega), List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.flatMap_cons, genWord_append]

omit [MonoidalPreadditive C] in
/-- A positive letter of a cabled braid is the crossing of two cables. -/
theorem repEnd_cableStep_true {hN : ∑ _a : Fin k, r = r * k} (e : Fin k ≃ Fin k)
    (i : Fin (k - 1)) :
    (repEnd X (r * k) (cableStep (fun _ => r) hN e (i, true)) :
        tensorPow X (r * k) ⟶ tensorPow X (r * k)) =
      genWord X (r * k) (cableWord r i) := by
  have ho : QuantumInvariant.bundleOffset (fun _ : Unit => r) (fun _ : Fin k => ()) i.val =
      r * i.val := by
    have hi : i.val ≤ k := by have := i.isLt; omega
    rw [QuantumInvariant.bundleOffset, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      mul_comm]
    congr 1
    refine (Finset.card_bij (fun l _ => l.val) (fun l hl => ?_) (fun l _ l' _ h => Fin.ext h)
      fun l hl => ?_).trans (Finset.card_range i.val)
    · exact Finset.mem_range.2 (Finset.mem_filter.1 hl).2
    · exact ⟨⟨l, (Finset.mem_range.1 hl).trans_le hi⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hl⟩, rfl⟩
  have hle : r * i.val + r + r ≤ r * k := by
    have h2 : i.val + 2 ≤ k := by have := i.isLt; omega
    calc r * i.val + r + r = r * (i.val + 2) := by ring
      _ ≤ r * k := Nat.mul_le_mul_left r h2
  have hκ : (fun _ : Fin k => ()) ∘ e.symm = fun _ => () := rfl
  rw [show cableStep (fun _ => r) hN e (i, true) = _ from
      QuantumInvariant.cableStep_true (fun _ : Unit => r) (fun _ : Fin k => ()) hN e i,
    hκ, QuantumInvariant.bundleBraid, ho, repEnd_blockProd r hle]
  rfl

/-- The slots do not matter for cables of one size. -/
theorem cableStep_false_eq_inv {hN : ∑ _a : Fin k, r = r * k} (e : Fin k ≃ Fin k)
    (i : Fin (k - 1)) :
    cableStep (fun _ => r) hN e (i, false) = (cableStep (fun _ => r) hN e (i, true))⁻¹ := by
  rw [show cableStep (fun _ => r) hN e (i, false) = _ from
      QuantumInvariant.cableStep_false (fun _ : Unit => r) (fun _ : Fin k => ()) hN e i,
    show cableStep (fun _ => r) hN e (i, true) = _ from
      QuantumInvariant.cableStep_true (fun _ : Unit => r) (fun _ : Fin k => ()) hN e i]
  rfl

variable {S : C}

omit [MonoidalPreadditive C] in
/-- The inclusion carries a letter to its cabled letter. -/
theorem gen_comp_cableIncl (ι : S ⟶ tensorPow X r) {hN : ∑ _a : Fin k, r = r * k}
    (e : Fin k ≃ Fin k) (i : Fin (k - 1)) :
    genNat S k i ≫ cableIncl ι k =
      cableIncl ι k ≫ repEnd X (r * k) (cableStep (fun _ => r) hN e (i, true)) := by
  rw [repEnd_cableStep_true]
  cases k with
  | zero => exact i.elim0
  | succ k =>
    rw [genNat_eq_gen S k i]
    exact gen_hom_comp_cableIncl ι k i (cableIso_inv_gen_hom X r k i)

omit [MonoidalPreadditive C] in
/-- **The inclusion carries a braid of cables to the cabled braid.** -/
theorem rep_hom_comp_cableIncl (ι : S ⟶ tensorPow X r) {hN : ∑ _a : Fin k, r = r * k} :
    ∀ (w : List (Fin (k - 1) × Bool)) (e : Fin k ≃ Fin k),
      (repEnd S k (BraidGroup.mk k (FreeGroup.mk w)) : tensorPow S k ⟶ tensorPow S k) ≫
          cableIncl ι k =
        cableIncl ι k ≫ repEnd X (r * k) (cableBraid (fun _ => r) hN w e) := by
  intro w
  induction w with
  | nil =>
    intro e
    rw [show BraidGroup.mk k (FreeGroup.mk []) = 1 from map_one _, cableBraid, map_one, map_one,
      End.one_def, End.one_def, Category.id_comp, Category.comp_id]
  | cons l w ih =>
    intro e
    obtain ⟨i, b⟩ := l
    have hmk : BraidGroup.mk k (FreeGroup.mk ((i, b) :: w)) =
        (cond b (BraidGroup.σ i) (BraidGroup.σ i)⁻¹) * BraidGroup.mk k (FreeGroup.mk w) := by
      cases b <;> rfl
    have hlet : (repEnd S k (cond b (BraidGroup.σ i) (BraidGroup.σ i)⁻¹) : _ ⟶ _) ≫
          cableIncl ι k =
        cableIncl ι k ≫ repEnd X (r * k) (cableStep (fun _ => r) hN e (i, b)) := by
      have hpos : (repEnd S k (BraidGroup.σ i) : _ ⟶ _) ≫ cableIncl ι k =
          cableIncl ι k ≫ repEnd X (r * k) (cableStep (fun _ => r) hN e (i, true)) := by
        rw [repEnd_σ]
        exact gen_comp_cableIncl ι e i
      cases b with
      | true => exact hpos
      | false =>
        rw [cableStep_false_eq_inv]
        set g := cableStep (fun _ => r) hN e (i, true)
        calc (repEnd S k (BraidGroup.σ i)⁻¹ : _ ⟶ _) ≫ cableIncl ι k
            = (repEnd S k (BraidGroup.σ i)⁻¹ : _ ⟶ _) ≫ (cableIncl ι k ≫ repEnd X (r * k) g) ≫
                repEnd X (r * k) g⁻¹ := by
              rw [Category.assoc, ← End.mul_def, ← map_mul, inv_mul_cancel, map_one, End.one_def,
                Category.comp_id]
          _ = _ := by
              rw [← hpos]
              simp only [← Category.assoc]
              rw [← End.mul_def, ← map_mul, mul_inv_cancel, map_one, End.one_def,
                Category.id_comp]
    rw [hmk, cableBraid, map_mul, map_mul, End.mul_def, End.mul_def, Category.assoc, hlet,
      ← Category.assoc, ih, Category.assoc]

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) {a : Kˣ}
  (htw : θ.hom.app X = (a : K) • 𝟙 X)
  (hcirc : TensorCat.ribbonDim θ X = Homfly.circleValue a⁻¹ q • 𝟙 (𝟙_ C))
  (hc0 : Homfly.circleValue a⁻¹ q ≠ 0) (ε : (𝟙_ C ⟶ 𝟙_ C) →ₗ[K] K)
  (hε : ε (𝟙 (𝟙_ C)) = 1)
include hskein hθ htw hcirc hc0 hε

/-- **The trace of a braid on a retract** is the value of the cable with one idempotent on every
cycle. -/
theorem ribbonTrace_rep_retract (ι : S ⟶ tensorPow X r) (π : tensorPow X r ⟶ S)
    (hιπ : ι ≫ π = 𝟙 S) {E : Homfly.SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) r}
    (hπι : π ≫ ι = repSkein hskein r E) (hE : E * E = E) {p : ℕ} (w : List (Fin (k - 1) × Bool))
    {f : Fin p → Fin k} (hf : ∀ j, ∃! c, (strandPerm w).SameCycle (f c) j)
    (hN : ∑ _a : Fin k, r = r * k) :
    ε (TensorCat.ribbonTrace θ (rep S k (BraidGroup.mk k (FreeGroup.mk w))).hom) =
      Homfly.skeinTrace 1 a⁻¹ q (r * k)
        ((List.ofFn fun c => Homfly.SkeinAlgebra.shiftAlg _ _
            (cableOffset (fun _ => r) (Equiv.refl _) (f c)) (cableOffset_add_le hN _ _) E).prod *
          Homfly.SkeinAlgebra.ofBraid _ _ (cableBraid (fun _ => r) hN w (Equiv.refl _))) := by
  set T := cableBraid (fun _ => r) hN w (Equiv.refl _) with hT
  let y : Fin k → Homfly.SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) (r * k) := fun j =>
    Homfly.SkeinAlgebra.shiftAlg _ _ (cableOffset (fun _ => r) (Equiv.refl _) j)
      (cableOffset_add_le hN _ _) E
  have hoff : ∀ j : Fin k, cableOffset (fun _ => r) (Equiv.refl (Fin k)) j = r * j.val := fun j => by
    simp [cableOffset, mul_comm]
    exact Or.inl (Finset.card_fin _)
  have hcomm : Pairwise fun b b' => Commute (y b) (y b') := by
    have hlt : ∀ b b' : Fin k, b < b' → Commute (y b) (y b') := fun b b' hb =>
      Homfly.SkeinAlgebra.commute_shiftAlg _ _ _ _ (by
        rw [hoff, hoff, ← Nat.mul_succ]
        exact Nat.mul_le_mul_left r hb) _ _
    intro b b' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt b b' h
    · exact (hlt b' b h).symm
  have hyy : ∀ j, y j * y j = y j := fun j => by rw [← map_mul, hE]
  have hyT : ∀ j, y j * Homfly.SkeinAlgebra.ofBraid _ _ T =
      Homfly.SkeinAlgebra.ofBraid _ _ T * y (strandPerm w j) := fun j =>
    Homfly.SkeinAlgebra.shiftAlg_mul_ofBraid _ _ _ _ (fun β => by
      have h := (QuantumInvariant.shiftHom_mul_cableBraid (fun _ => r) hN w (Equiv.refl _) j β).eq
      simp only [QuantumInvariant.cableOffset_trans_strandPerm (fun _ : Fin k => r) w
        (fun _ => rfl)] at h
      exact h.symm) E
  have hall : cableProj π k ≫ cableIncl ι k =
      repSkein hskein (r * k) ((List.finRange k).map y).prod := by
    rw [cableProj_comp_cableIncl, hπι]
    have h1 : ∀ j : Fin k, repSkein hskein (r * k) (y j) =
        placeHom (K := K) j.val j.isLt (repSkein hskein r E) := fun j => by
      have ho : r * j.val + r ≤ r * k := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left r j.isLt
      rw [← repSkein_shiftAlg hskein j.val j.isLt ho E]
      simp only [y, hoff]
    let Wc : End (tensorPow (tensorPow X r) k) →* End (tensorPow X (r * k)) :=
      { toFun := fun g => (cableIso X r k).inv ≫ g ≫ (cableIso X r k).hom
        map_one' := by show _ ≫ 𝟙 _ ≫ _ = 𝟙 _; simp
        map_mul' := fun g h => by
          show _ ≫ (h ≫ g) ≫ _ = (_ ≫ h ≫ _) ≫ _ ≫ g ≫ _
          simp }
    show Wc _ = _
    rw [← prod_ofFn_onFactor, map_list_prod, map_list_prod, List.map_map, List.map_ofFn,
      List.ofFn_eq_map]
    refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
    rw [Function.comp_apply, Function.comp_apply, h1]
    exact (placeHom_apply _ _ _).symm
  have hG : (repEnd S k (BraidGroup.mk k (FreeGroup.mk w)) : tensorPow S k ⟶ tensorPow S k) ≫
        cableIncl ι k = cableIncl ι k ≫ repEnd X (r * k) T :=
    rep_hom_comp_cableIncl ι w (Equiv.refl _)
  have htr : TensorCat.ribbonTrace θ (rep S k (BraidGroup.mk k (FreeGroup.mk w))).hom =
      TensorCat.ribbonTrace θ (repSkein hskein (r * k)
        (Homfly.SkeinAlgebra.ofBraid _ _ T * ((List.finRange k).map y).prod) : _ ⟶ _) := by
    set g : tensorPow S k ⟶ tensorPow S k := (rep S k (BraidGroup.mk k (FreeGroup.mk w))).hom
    calc TensorCat.ribbonTrace θ g
        = TensorCat.ribbonTrace θ ((g ≫ cableIncl ι k) ≫ cableProj π k) := by
          rw [Category.assoc, cableIncl_comp_cableProj hιπ, Category.comp_id]
      _ = TensorCat.ribbonTrace θ (cableProj π k ≫ g ≫ cableIncl ι k) :=
          TensorCat.ribbonTrace_comm θ _ _
      _ = _ := by
          rw [show g ≫ cableIncl ι k = _ from hG, ← Category.assoc, hall, map_mul, End.mul_def,
            repSkein_ofBraid]
  rw [htr, ribbonTrace_repSkein hskein hθ htw hcirc hc0 ε hε, Homfly.skeinTrace_mul_comm]
  have hinj : Function.Injective f := fun c c' h => (hf (f c)).unique (Equiv.Perm.SameCycle.refl _ _)
    (by rw [← h])
  have hofFn : (List.ofFn fun c => Homfly.SkeinAlgebra.shiftAlg _ _
      (cableOffset (fun _ => r) (Equiv.refl _) (f c)) (cableOffset_add_le hN _ _) E).prod =
      ((List.ofFn f).map y).prod := by
    rw [List.map_ofFn]
    rfl
  rw [hofFn, ← Finset.noncommProd_toFinset _ y (hcomm.set_pairwise _) (List.nodup_finRange k),
    ← Finset.noncommProd_toFinset _ y (hcomm.set_pairwise _) (List.nodup_ofFn.2 hinj)]
  simp only [List.toFinset_finRange]
  exact QuantumInvariant.map_noncommProd_mul_eq _ (Homfly.skeinTrace_mul_comm 1 a⁻¹ q (r * k)) _ y
    hcomm hyy (strandPerm w) hyT (List.ofFn f).toFinset fun j =>
      ⟨f (hf j).choose, List.mem_toFinset.2 ((List.mem_ofFn' _ _).2 ⟨_, rfl⟩),
        (hf j).choose_spec.1⟩

end QuiverSeries.SkeinModel
