import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Sections
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Sections on simplices with a short suffix

For a property of vertices, the suffix of a simplex starts at its first vertex without it. Values
on the simplices with suffix of length at most `n` determine values at the faces of a simplex with
suffix of length `n + 1` which miss a vertex of the suffix, and these do not depend on how such a
face is written.

## Main definitions

* `Canon.RelativeExtension.Short`
* `Canon.RelativeExtension.missValue`
-/

open CategoryTheory Simplicial Opposite Limits

universe u

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}}
  {P : X _⦋0⦌ → Prop} {n : ℕ}

variable (P) in
/-- All vertices but the last `k` have the property. -/
def Short (k : ℕ) {m : SimplexCategoryᵒᵖ} (σ : X.obj m) : Prop :=
  ∀ i : Fin (m.unop.len + 1), (i : ℕ) + k ≤ m.unop.len →
    P (X.map (SimplexCategory.const ⦋0⦌ m.unop i).op σ)

theorem Short.mono {k k' : ℕ} (h : k ≤ k') {m : SimplexCategoryᵒᵖ} {σ : X.obj m}
    (hσ : Short P k σ) : Short P k' σ := fun i hi ↦ hσ i (by omega)

theorem short_zero_iff {m : SimplexCategoryᵒᵖ} {σ : X.obj m} :
    Short P 0 σ ↔ σ ∈ (X.fullSubcomplex_o P).obj m :=
  ⟨fun h i ↦ h i (Nat.le_of_lt_succ i.isLt), fun h i _ ↦ h i⟩

/-- A map into a simplex missing one of its last `n + 1` vertices. -/
def Missed (n : ℕ) {a b : SimplexCategory} (y : b ⟶ a) : Prop :=
  ∃ i : Fin (a.len + 1), a.len ≤ (i : ℕ) + n ∧ ∀ l, y.toOrderHom l ≠ i

theorem Missed.comp {a b b' : SimplexCategory} {y : b ⟶ a} (h : Missed n y) (g : b' ⟶ b) :
    Missed n (g ≫ y) :=
  h.imp fun _ hi ↦ ⟨hi.1, fun l ↦ hi.2 (g.toOrderHom l)⟩

theorem Missed.of_comp {a b b' : SimplexCategory} {y : b ⟶ a} {g : b' ⟶ b}
    (hg : Function.Surjective g.toOrderHom) (h : Missed n (g ≫ y)) : Missed n y :=
  h.imp fun _ hi ↦ ⟨hi.1, fun l ↦ (hg l).elim fun l' e ↦ e ▸ hi.2 l'⟩

/-- An injective face missing a vertex of a suffix of length `n + 1` has a shorter one. -/
theorem short_map_of_injective {a b : SimplexCategory} {σ : X.obj (op a)}
    (hσ : Short P (n + 1) σ) {z : b ⟶ a} (hz : Function.Injective z.toOrderHom)
    (hm : Missed n z) : Short P n (X.map z.op σ) := by
  intro l hl
  rw [← X.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
  refine hσ _ ?_
  obtain ⟨i, hi, hne⟩ := hm
  have hb : (op b).unop.len = b.len := rfl
  by_contra hlt
  change (l : ℕ) + n ≤ b.len at hl
  change ¬ ((z.toOrderHom l : ℕ) + (n + 1) ≤ a.len) at hlt
  have hsub : (Finset.Ici l).image z.toOrderHom ⊆ (Finset.Ici (z.toOrderHom l)).erase i :=
    fun v hv ↦ by
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_erase.2 ⟨hne l', Finset.mem_Ici.2
        (z.toOrderHom.monotone (Finset.mem_Ici.1 hl'))⟩
  have h₁ := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hz] at h₁
  have hmem : (Finset.Ici (z.toOrderHom l)).card ≤ n + 1 := by
    rw [Fin.card_Ici]
    omega
  by_cases hc : i ∈ Finset.Ici (z.toOrderHom l)
  · rw [Finset.card_erase_of_mem hc, Fin.card_Ici] at h₁
    rw [Fin.card_Ici] at hmem h₁
    omega
  · rw [Finset.mem_Ici, Fin.le_def] at hc
    rw [Finset.erase_eq_of_notMem (by rw [Finset.mem_Ici, Fin.le_def]; exact hc)] at h₁
    rw [Fin.card_Ici, Fin.card_Ici] at h₁
    change b.len + 1 - (l : ℕ) ≤ a.len + 1 - (z.toOrderHom l : ℕ) at h₁
    omega

/-- A map onto all of the last `n + 1` vertices, starting without the property, does not shorten
the suffix. -/
theorem missed_of_short {a b : SimplexCategory} {σ : X.obj (op a)} {t : Fin (a.len + 1)}
    (ht : (t : ℕ) + n = a.len) (hbad : ¬ P (X.map (SimplexCategory.const ⦋0⦌ a t).op σ))
    {y : b ⟶ a} (hy : Short P n (X.map y.op σ)) : Missed n y := by
  by_contra h
  simp only [Missed, not_exists, not_and, not_forall, not_not] at h
  obtain ⟨l, hl⟩ := h t (by omega)
  have hP := hy l
  rw [← X.map_comp_apply, ← op_comp, SimplexCategory.const_comp, hl] at hP
  refine hbad (hP ?_)
  have hsub : Finset.Ioi t ⊆ (Finset.Ioi l).image y.toOrderHom := fun v hv ↦ by
    obtain ⟨l', hl'⟩ := h v (by
      have := Finset.mem_Ioi.1 hv
      rw [Fin.lt_def] at this
      omega)
    refine Finset.mem_image.2 ⟨l', Finset.mem_Ioi.2 ?_, hl'⟩
    by_contra hle
    have := y.toOrderHom.monotone (not_lt.1 hle)
    rw [hl, hl'] at this
    exact absurd (Finset.mem_Ioi.1 hv) (not_lt.2 this)
  have h₁ := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Fin.card_Ioi, Fin.card_Ioi] at h₁
  show (l : ℕ) + n ≤ b.len
  omega

/-- A map is onto its image. -/
theorem surjective_factorThruImage {a b : SimplexCategory} (y : b ⟶ a) :
    Function.Surjective (factorThruImage y).toOrderHom :=
  SimplexCategory.epi_iff_surjective.1 inferInstance

theorem injective_imageι {a b : SimplexCategory} (y : b ⟶ a) :
    Function.Injective (image.ι y).toOrderHom :=
  SimplexCategory.mono_iff_injective.1 inferInstance

theorem Missed.imageι {a b : SimplexCategory} {y : b ⟶ a} (h : Missed n y) :
    Missed n (image.ι y) :=
  Missed.of_comp (surjective_factorThruImage y) (by rwa [image.fac])

variable (Φ : PartialSection p F fun {m} σ ↦ Short P n (m := m) σ) {c : I} {a : SimplexCategory}

/-- The value at a face missing a vertex of the suffix. -/
noncomputable def missValue (x : (over p c : SSet.{u}).obj (op a)) (hx : Short P (n + 1) (under x))
    {b : SimplexCategory} (y : b ⟶ a) (hy : Missed n y) : (F.obj c).obj (op b) :=
  (F.obj c).map (factorThruImage y).op (Φ.val c ((over p c : SSet.{u}).map (image.ι y).op x)
    (short_map_of_injective hx (injective_imageι y) hy.imageι))

variable {Φ} {x : (over p c : SSet.{u}).obj (op a)} {hx : Short P (n + 1) (under x)}
  {b : SimplexCategory} {y : b ⟶ a}

theorem missValue_congr {y' : b ⟶ a} (e : y = y') (hy : Missed n y) (hy' : Missed n y') :
    missValue Φ x hx y hy = missValue Φ x hx y' hy' := by
  subst e
  rfl

theorem missValue_eq_of_fac (hy : Missed n y) {d : SimplexCategory} (q : b ⟶ d) {z : d ⟶ a}
    (hz : Function.Injective z.toOrderHom) (hm : Missed n z) (e : q ≫ z = y) :
    missValue Φ x hx y hy = (F.obj c).map q.op
      (Φ.val c ((over p c : SSet.{u}).map z.op x) (short_map_of_injective hx hz hm)) := by
  have : Mono z := SimplexCategory.mono_iff_injective.2 hz
  have : IsSplitEpi (factorThruImage y) := isSplitEpi_of_epi _
  let s := section_ (factorThruImage y)
  have hs : s ≫ factorThruImage y = 𝟙 _ := IsSplitEpi.id _
  have hi : (s ≫ q) ≫ z = image.ι y := by
    rw [Category.assoc, e]
    refine (congrArg (s ≫ ·) (image.fac y).symm).trans ?_
    rw [← Category.assoc, hs, Category.id_comp]
  have hq : factorThruImage y ≫ s ≫ q = q := by
    rw [← cancel_mono z, Category.assoc, hi, image.fac, e]
  have h₁ : Φ.val c ((over p c : SSet.{u}).map (image.ι y).op x)
      (short_map_of_injective hx (injective_imageι y) hy.imageι) = (F.obj c).map (s ≫ q).op
        (Φ.val c ((over p c : SSet.{u}).map z.op x) (short_map_of_injective hx hz hm)) := by
    have he : (over p c : SSet.{u}).map (image.ι y).op x =
        (over p c : SSet.{u}).map (s ≫ q).op ((over p c : SSet.{u}).map z.op x) := by
      rw [← (over p c : SSet.{u}).map_comp_apply, ← op_comp, hi]
    refine (Φ.val_congr he _ ?_).trans (Φ.val_map _ _ _ ?_)
    · rw [← he]
      exact short_map_of_injective hx (injective_imageι y) hy.imageι
    · show Short P n (X.map (s ≫ q).op (X.map z.op (under x)))
      rw [← X.map_comp_apply, ← op_comp, hi]
      exact short_map_of_injective hx (injective_imageι y) hy.imageι
  rw [missValue, h₁, ← (F.obj c).map_comp_apply, ← op_comp, hq]

theorem missValue_comp (hy : Missed n y) {b' : SimplexCategory} (g : b' ⟶ b) :
    missValue Φ x hx (g ≫ y) (hy.comp g) = (F.obj c).map g.op (missValue Φ x hx y hy) := by
  rw [missValue_eq_of_fac (hy.comp g) (g ≫ factorThruImage y) (injective_imageι y) hy.imageι
    (by rw [Category.assoc, image.fac]), op_comp, (F.obj c).map_comp_apply]
  rfl

/-- At a face with a short suffix the value is the given one. -/
theorem missValue_of_short (hy : Missed n y) (h : Short P n (X.map y.op (under x))) :
    missValue Φ x hx y hy = Φ.val c ((over p c : SSet.{u}).map y.op x) h := by
  have he : (over p c : SSet.{u}).map y.op x = (over p c : SSet.{u}).map (factorThruImage y).op
      ((over p c : SSet.{u}).map (image.ι y).op x) := by
    rw [← (over p c : SSet.{u}).map_comp_apply, ← op_comp, image.fac]
  refine ((Φ.val_congr he h ?_).trans (Φ.val_map _ _ _ ?_)).symm
  · rw [← he]
    exact h
  · show Short P n (X.map _ (X.map (image.ι y).op (under x)))
    rw [← X.map_comp_apply, ← op_comp, image.fac]
    exact h

theorem missValue_map {a' : SimplexCategory} (f : a ⟶ a') {x' : (over p c : SSet.{u}).obj (op a')}
    {hx' : Short P (n + 1) (under x')} (e : (over p c : SSet.{u}).map f.op x' = x)
    (hy : Missed n y) (hf : Missed n (y ≫ f)) :
    missValue Φ x hx y hy = missValue Φ x' hx' (y ≫ f) hf := by
  have hzf : Missed n (image.ι y ≫ f) :=
    Missed.of_comp (surjective_factorThruImage y) (by rwa [image.fac_assoc])
  have he : (over p c : SSet.{u}).map (image.ι y).op x =
      (over p c : SSet.{u}).map (image.ι y ≫ f).op x' := by
    rw [op_comp, (over p c : SSet.{u}).map_comp_apply, e]
  have hs : Short P n (X.map (image.ι y ≫ f).op (under x')) := by
    have := short_map_of_injective hx (injective_imageι y) hy.imageι
    rw [← e] at this
    rw [op_comp, X.map_comp_apply]
    exact this
  rw [missValue_congr (image.fac_assoc (f := y) f).symm hf (hzf.comp _),
    missValue_comp hzf, missValue_of_short hzf hs]
  exact congrArg ((F.obj c).map _) (Φ.val_congr he _ _)

/-- Two maps fixing a simplex and braiding each other give the same value. -/
theorem missValue_eq_of_fixed {e e' : a ⟶ a} (h : (over p c : SSet.{u}).map e.op x = x)
    (h' : (over p c : SSet.{u}).map e'.op x = x) (he : Missed n e) (he' : Missed n e')
    (hb : e ≫ e' ≫ e = e' ≫ e ≫ e') : missValue Φ x hx e he = missValue Φ x hx e' he' := by
  rw [missValue_map e' (x := x) (x' := x) (hx' := hx) h' he (he'.comp e),
    missValue_map e (x := x) (x' := x) (hx' := hx) h (he'.comp e) (he.comp _),
    missValue_map e (x := x) (x' := x) (hx' := hx) h he' (he.comp e'),
    missValue_map e' (x := x) (x' := x) (hx' := hx) h' (he.comp e') (he'.comp _)]
  exact missValue_congr (by rw [Category.assoc, hb, Category.assoc]) _ _

theorem missValue_push (Φ : PartialSection p F fun {m} σ ↦ Short P n (m := m) σ) {c' : I}
    (h : c ⟶ c') (x : (over p c : SSet.{u}).obj (op a)) (hx : Short P (n + 1) (under x))
    (hy : Missed n y) : missValue Φ ((overMap p h).app _ x) hx y hy =
      (F.map h).app _ (missValue Φ x hx y hy) := by
  refine Eq.trans ?_ (NatTrans.naturality_apply (F.map h) _ _).symm
  refine congrArg ((F.obj c').map _) (Eq.trans ?_ (Φ.val_push h _ _))
  exact Φ.val_congr (NatTrans.naturality_apply (overMap p h) _ x).symm _ _

end Canon.RelativeExtension
