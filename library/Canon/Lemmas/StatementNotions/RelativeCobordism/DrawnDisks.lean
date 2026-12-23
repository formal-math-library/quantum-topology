/-
The disks of the dotted unknots of a drawn Kirby tangle.
-/
import Canon.Lemmas.StatementNotions.KirbyDrawing.Pieces
import Canon.Lemmas.StatementNotions.KirbyDrawing.Ring
import Canon.Lemmas.StatementNotions.KirbyDrawing.SimpleCrossings
import Canon.Lemmas.StatementNotions.PiercedDisks
import Canon.Lemmas.Tangle.ElementaryDiagram

/-!
# Dotted unknots of drawn Kirby tangles

## Main results

* `StatementNotions.Draws.numDots_eq`: a Kirby tangle has the dotted unknots of its diagram.
* `StatementNotions.Draws.ncard_pierced`: the strands of an elementary diagram pierce the disk of its
  dotted unknot once each.
-/

open Kirby Metric Set TangleB
open scoped ContDiff

namespace StatementNotions

variable {a c m a₁ c₁ m₁ a₂ c₂ m₂ : ℕ} {K : KirbyTangle a c m}

namespace KirbyTangle

theorem injective_disk (K : KirbyTangle a c m) : Function.Injective K.disk := fun i j e =>
  (K.areSpanningDisks.2.1 i j 0 (by simp) 0 (by simp) (congrFun e 0)).1

theorem ncard_range_disk (K : KirbyTangle a c m) : (range K.disk).ncard = m := by
  rw [← image_univ, InjOn.ncard_image K.injective_disk.injOn, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The dotted unknots of two Kirby tangles whose boxes do not overlap. -/
theorem eq_add_of_range_disk {K₁ : KirbyTangle a₁ c₁ m₁} {K₂ : KirbyTangle a₂ c₂ m₂}
    {p : ℝ × ℝ × ℝ} (h : range K.disk = range K₁.disk ∪ (fun Δ w => Δ w + p) '' range K₂.disk)
    (hp : ∀ q ∈ openBox K₂.width K₂.height, q + p ∉ openBox K₁.width K₁.height) : m = m₁ + m₂ := by
  have hd : Disjoint (range K₁.disk) ((fun Δ w => Δ w + p) '' range K₂.disk) := by
    rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨_, ⟨j, rfl⟩, e⟩
    refine hp _ (K₂.areSpanningDisks.2.2.1 j 0 (by simp)).2 ?_
    rw [show K₂.disk j 0 + p = K₁.disk i 0 from congrFun e 0]
    exact (K₁.areSpanningDisks.2.2.1 i 0 (by simp)).2
  rw [← K.ncard_range_disk, h, ncard_union_eq hd (finite_range _) ((finite_range _).image _),
    K₁.ncard_range_disk, InjOn.ncard_image (fun f _ g _ e => funext fun w =>
      add_right_cancel (congrFun e w)), K₂.ncard_range_disk]

end KirbyTangle

/-- **A Kirby tangle has as many dotted unknots as its diagram.** -/
theorem Draws.numDots_eq {p q : ℕ} {D : KirbyDiagram p q} (h : Draws D K) : numDots D = m := by
  induction h with
  | id v h => exact (isPiece_strands h).1
  | crossing o s t h => exact (isPiece_crossing h).1
  | cup s h => exact (isPiece_cup h).1
  | cap s h => exact (isPiece_cap h).1
  | ring => rfl
  | bundleCrossing o p q _ ih =>
    rw [← ih, numDots_simpleCrossings]
    cases o <;> rfl
  | @comp p q r D E a₁ c₁ m₁ a₂ c₂ m₂ a c m K₁ K₂ K _ _ _ hd _ ih₁ ih₂ =>
    rw [KirbyTangle.eq_add_of_range_disk hd, ← ih₁, ← ih₂]
    · rfl
    · exact fun q hq h => (lt_add_of_pos_left K₁.height hq.2.2.2.2.1).not_gt h.2.2.2.2.2
  | @tensor p q r s D E a₁ c₁ m₁ a₂ c₂ m₂ a c m K₁ K₂ K _ _ _ hd _ ih₁ ih₂ =>
    rw [KirbyTangle.eq_add_of_range_disk hd, ← ih₁, ← ih₂]
    · rfl
    · exact fun q hq h => (lt_add_of_pos_left K₁.width hq.1).not_gt h.2.1
  | planarIsotopy _ _ ih => exact ih

/-! ### Pierced disks -/

namespace KirbyTangle

/-- The number of points where the undotted tangle pierces the `i`-th disk. -/
noncomputable def pierced (K : KirbyTangle a c m) (i : Fin m) : ℕ :=
  (K.carrier ∩ K.disk i '' closedBall 0 1).ncard

theorem carrier_inter_disk_ring (v : List Bool) (s : Bool) (i : Fin 1) :
    (ring v s).carrier ∩ (ring v s).disk i '' closedBall 0 1 =
      range fun j : Fin v.length => ((1 / 2 + (j : ℕ) : ℝ), (0 : ℝ), (1 / 2 : ℝ)) := by
  have hr : (1 : ℝ) ≤ max 1 (v.length : ℝ) := le_max_left _ _
  have hr' : (v.length : ℝ) ≤ max 1 (v.length : ℝ) := le_max_right _ _
  have hd := disk_ring v s i
  ext p
  constructor
  · rintro ⟨hp | hp, w, hw, rfl⟩
    · obtain ⟨j, t, -, e⟩ := mem_iUnion.1 hp
      have e := (strands_arc v j t).symm.trans e
      rw [hd] at e ⊢
      obtain ⟨e1, e2, -⟩ := And.imp_right Prod.ext_iff.1 (Prod.ext_iff.1 e)
      exact ⟨j, Prod.ext e1 (Prod.ext e2 (by dsimp only at e2 ⊢; linarith))⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  · rintro ⟨j, rfl⟩
    have hj : ((j : ℕ) : ℝ) + 1 ≤ v.length := by exact_mod_cast j.2
    have hj' : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    refine ⟨Or.inl (mem_iUnion.2 ⟨j, 1 / 2, by norm_num, (strands_arc v j _).trans ?_⟩),
      (((1 / 2 + (j : ℕ) - max 1 (v.length : ℝ) / 2) / (max 1 (v.length : ℝ) / 2 - 1 / 4) : ℝ) : ℂ),
      ?_, ?_⟩
    · split_ifs <;> norm_num
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le,
        le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
      constructor <;> linarith
    · rw [hd, Complex.ofReal_re, Complex.ofReal_im, mul_div_cancel₀ _ (by linarith)]
      cases s <;> simp

/-- `n` vertical strands pierce the disk of the elementary diagram in `n` points. -/
theorem pierced_ring (v : List Bool) (s : Bool) (i : Fin 1) : (ring v s).pierced i = v.length := by
  rw [pierced, carrier_inter_disk_ring, ← image_univ, InjOn.ncard_image, ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  intro j _ k _ e
  simpa [Fin.ext_iff] using e

theorem IsRescaling.pierced_eq {K K' : KirbyTangle a c m} (h : K.IsRescaling K') (i : Fin m) :
    K'.pierced i = K.pierced i := by
  obtain ⟨f, g, h, hd⟩ := h
  have hφ : Function.Injective fun p : ℝ × ℝ × ℝ => (f p.1, p.2.1, g p.2.2) := fun p q e =>
    Prod.ext (h.diffeo_fst.strictMono.injective (congrArg Prod.fst e))
      (Prod.ext (congrArg (·.2.1) e) (h.diffeo_snd.strictMono.injective (congrArg (·.2.2) e)))
  have e : K'.disk i = (fun p : ℝ × ℝ × ℝ => (f p.1, p.2.1, g p.2.2)) ∘ K.disk i := funext (hd i)
  rw [pierced, pierced, h.carrier_eq, e, image_comp, ← image_inter hφ,
    ncard_image_of_injective _ hφ]

theorem IsPlanarIsotopic.pierced_eq {K K' : KirbyTangle a 0 1} (h : K.IsPlanarIsotopic K')
    (i : Fin 1) : K'.pierced i = K.pierced i := by
  obtain ⟨K₁, T, hr, hT, hd, -, h0, hd0, h1, hd1⟩ := h
  have key : ∀ {D E : Fin 1 → ℂ → ℝ × ℝ × ℝ}, range D = range E → D i = E i := fun {D E} e => by
    obtain ⟨j, hj⟩ : D i ∈ range E := e ▸ mem_range_self i
    rw [← hj, Subsingleton.elim i j]
  rw [← hr.pierced_eq i, pierced, pierced, key hd0, ← key hd1, ← h1.toTangleB.carrier_eq,
    h0.toTangleB.carrier_eq]
  exact AreSpanningDisks.ncard_pierced_eq hT.1 hd (fun s => (T s).areSpanningDisks) i 1 0

end KirbyTangle

/-- The disk of the elementary diagram with one dotted unknot is pierced by its strands. -/
def IsPierced : {p q : ℕ} → KirbyDiagram p q → {a c m : ℕ} → KirbyTangle a c m → Prop
  | _, _, .ring n, _, c, m, K => c = 0 ∧ m = 1 ∧ ∀ i, K.pierced i = n
  | _, _, _, _, _, _, _ => True

/-- **The strands of an elementary diagram pierce the disk of its dotted unknot** once each. -/
theorem Draws.ncard_pierced {n : ℕ} (h : Draws (KirbyDiagram.ring n) K) (i : Fin m) :
    K.pierced i = n := by
  have key : ∀ {p q : ℕ} {D : KirbyDiagram p q} {a c m : ℕ} {K : KirbyTangle a c m},
      Draws D K → IsPierced D K := by
    intro p q D a c m K h
    induction h with
    | id | cup | cap | comp | tensor => trivial
    | crossing o | bundleCrossing o => cases o <;> trivial
    | ring v s => exact ⟨rfl, rfl, fun i => KirbyTangle.pierced_ring v s i⟩
    | @planarIsotopy p q D a c m K K' _ h ih =>
      cases D
      case ring n =>
        obtain ⟨rfl, rfl, ih⟩ := ih
        exact ⟨rfl, rfl, fun i => (h.pierced_eq i).trans (ih i)⟩
      all_goals trivial
  exact (key h).2.2 i

end StatementNotions
