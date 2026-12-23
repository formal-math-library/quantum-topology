/-
Gluing integer cocycles along open embeddings.
-/
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.FundamentalGroup.CocycleUnion
import Canon.Lemmas.StatementNotions.OpenModuli.PairCochains

/-!
# Gluing integer cocycles along open embeddings

Integer cocycles on two spaces that cover a third one by open embeddings glue to a cocycle, if they
agree on the overlap.

## Main statements

* `StatementNotions.OpenModuli.exists_isRelCocycle_glue`.
* `StatementNotions.OpenModuli.IsRelCocycle.eq_zero_of_cover`.
-/

open Set Topology VanKampen

universe u

namespace StatementNotions.OpenModuli

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- An integer cocycle in multiplicative notation. -/
theorem IsRelCocycle.isCocycleOn {A : Set X} {c : ∀ x y : X, Path x y → ℤ} (hc : IsRelCocycle A c)
    (U : Set X) : IsCocycleOn U fun x y p => Multiplicative.ofAdd (c x y p) :=
  ⟨fun p q _ _ => congrArg Multiplicative.ofAdd (hc.trans p q), fun p q hp hq h => by
    refine congrArg Multiplicative.ofAdd (hc.homotopic ?_)
    exact Path.Homotopic.of_forall_eq (p' := (p.subtypeMk hp).map continuous_subtype_val)
      (q' := (q.subtypeMk hq).map continuous_subtype_val) (fun _ => rfl) (fun _ => rfl)
      (h.map ⟨_, continuous_subtype_val⟩)⟩

/-- A cocycle vanishes on the paths in `B` if it does so on those that stay in one member of an open
cover of `B`. -/
theorem IsRelCocycle.eq_zero_of_iUnion {A B : Set X} {c : ∀ x y : X, Path x y → ℤ}
    (hc : IsRelCocycle A c) {ι : Type*} {W : ι → Set X} (hW : ∀ i, IsOpen (W i))
    (hB : B ⊆ ⋃ i, W i)
    (h : ∀ i {x y} (p : Path x y), (∀ t, p t ∈ B) → (∀ t, p t ∈ W i) → c _ _ p = 0) {x y : X}
    (p : Path x y) (hp : ∀ t, p t ∈ B) : c _ _ p = 0 :=
  Multiplicative.ofAdd.injective <| IsCocycleOn.eq_of_forall_mem hW (hc.isCocycleOn B)
    (Φ := fun _ _ _ => 1) ⟨fun _ _ _ _ => (mul_one _).symm, fun _ _ _ _ _ => rfl⟩ hB
    (fun i _ _ q hq hq' => congrArg Multiplicative.ofAdd (h i q hq hq')) p hp

/-- A cocycle vanishes on the paths in `B` if it does so on those that stay in one of two open sets
that cover `B`. -/
theorem IsRelCocycle.eq_zero_of_cover {A B U V : Set X} {c : ∀ x y : X, Path x y → ℤ}
    (hc : IsRelCocycle A c) (hU : IsOpen U) (hV : IsOpen V) (hB : B ⊆ U ∪ V)
    (h : ∀ {x y} (p : Path x y), (∀ t, p t ∈ B) → (∀ t, p t ∈ U) ∨ (∀ t, p t ∈ V) → c _ _ p = 0)
    {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ B) : c _ _ p = 0 := by
  refine hc.eq_zero_of_iUnion (W := fun b : Bool => cond b U V) (by rintro (_ | _) <;> assumption)
    (fun z hz => (hB hz).elim (fun h => mem_iUnion.2 ⟨true, h⟩) fun h => mem_iUnion.2 ⟨false, h⟩)
    ?_ p hp
  rintro (_ | _) a b q hq hq'
  · exact h q hq (Or.inr hq')
  · exact h q hq (Or.inl hq')

/-- The path in `X` with a given image under an open embedding. -/
noncomputable def liftPath {i : X → Z} (hi : IsOpenEmbedding i) {a b : Z} (p : Path a b)
    (hp : ∀ t, p t ∈ range i) :
    Path (hi.toHomeomorph.symm ⟨a, by simpa using hp 0⟩)
      (hi.toHomeomorph.symm ⟨b, by simpa using hp 1⟩) :=
  (p.subtypeMk hp).map hi.toHomeomorph.symm.continuous

theorem apply_liftPath {i : X → Z} (hi : IsOpenEmbedding i) {a b : Z} (p : Path a b)
    (hp : ∀ t, p t ∈ range i) (t : unitInterval) : i (liftPath hi p hp t) = p t :=
  congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply ⟨p t, hp t⟩)

open Classical in
/-- The function on the paths of `Z` with the values of `c` on those in the image of `X`. -/
noncomputable def pushPaths {i : X → Z} (hi : IsOpenEmbedding i) (c : ∀ x y : X, Path x y → ℤ)
    (a b : Z) (p : Path a b) : ℤ :=
  if hp : ∀ t, p t ∈ range i then c _ _ (liftPath hi p hp) else 0

theorem pushPaths_eq {i : X → Z} (hi : IsOpenEmbedding i) (c : ∀ x y : X, Path x y → ℤ) {a b : Z}
    (p : Path a b) {x y : X} (q : Path x y) (h : ∀ t, i (q t) = p t) :
    pushPaths hi c a b p = c x y q := by
  have hp : ∀ t, p t ∈ range i := fun t => ⟨q t, h t⟩
  rw [pushPaths, dif_pos hp]
  exact congr_of_forall_eq c _ _ fun t => hi.injective ((apply_liftPath hi p hp t).trans (h t).symm)

theorem isCocycleOn_pushPaths {i : X → Z} (hi : IsOpenEmbedding i) {A : Set X}
    {c : ∀ x y : X, Path x y → ℤ} (hc : IsRelCocycle A c) :
    IsCocycleOn (range i) fun a b p => Multiplicative.ofAdd (pushPaths hi c a b p) := by
  refine ⟨fun p q hp hq => ?_, fun p q hp hq h => ?_⟩
  · change Multiplicative.ofAdd (pushPaths hi c _ _ (p.trans q)) = Multiplicative.ofAdd
      (pushPaths hi c _ _ p + pushPaths hi c _ _ q)
    rw [pushPaths_eq hi c p (liftPath hi p hp) (apply_liftPath hi p hp),
      pushPaths_eq hi c q (liftPath hi q hq) (apply_liftPath hi q hq), ← hc.trans]
    refine congrArg _ (pushPaths_eq hi c _ _ fun t => ?_)
    simp only [Path.trans_apply]
    split_ifs
    · exact apply_liftPath hi p hp _
    · exact apply_liftPath hi q hq _
  · refine congrArg Multiplicative.ofAdd ?_
    rw [pushPaths_eq hi c p (liftPath hi p hp) (apply_liftPath hi p hp),
      pushPaths_eq hi c q (liftPath hi q hq) (apply_liftPath hi q hq)]
    exact hc.homotopic (h.map ⟨_, hi.toHomeomorph.symm.continuous⟩)

/-- Cocycles on two spaces that cover `Z` glue, if they agree on the overlap. -/
theorem exists_isRelCocycle_glue {i : X → Z} {j : Y → Z} (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding j) (hij : ∀ z, z ∈ range i ∨ z ∈ range j) {A : Set X} {B : Set Y}
    {c : ∀ x y : X, Path x y → ℤ} {e : ∀ x y : Y, Path x y → ℤ} (hc : IsRelCocycle A c)
    (he : IsRelCocycle B e) (h : ∀ {x y x' y'} (p : Path x y) (q : Path x' y'),
      (∀ t, i (p t) = j (q t)) → c _ _ p = e _ _ q) :
    ∃ f : ∀ x y : Z, Path x y → ℤ, IsRelCocycle ∅ f ∧
      (∀ {x y} (p : Path x y), f _ _ (p.map hi.continuous) = c _ _ p) ∧
        ∀ {x y} (p : Path x y), f _ _ (p.map hj.continuous) = e _ _ p := by
  obtain ⟨Ψ, hΨ, hΨi, hΨj⟩ := exists_isCocycleOn_union_of_eq hi.isOpen_range hj.isOpen_range
    (isCocycleOn_pushPaths hi hc) (isCocycleOn_pushPaths hj he) fun p hp hq => by
      rw [pushPaths_eq hi c p (liftPath hi p hp) (apply_liftPath hi p hp),
        pushPaths_eq hj e p (liftPath hj p hq) (apply_liftPath hj p hq)]
      exact congrArg _ (h _ _ fun t =>
        (apply_liftPath hi p hp t).trans (apply_liftPath hj p hq t).symm)
  have hU : ∀ {a b : Z} (p : Path a b) (t), p t ∈ range i ∪ range j := fun p t => hij (p t)
  refine ⟨fun x y p => (Ψ x y p).toAdd, ⟨fun p q => ?_, fun {x y p q} hpq => ?_, fun p hp => ?_⟩,
    fun p => ?_, fun p => ?_⟩
  · exact congrArg Multiplicative.toAdd (hΨ.1 p q (hU p) (hU q))
  · refine congrArg Multiplicative.toAdd (hΨ.2 p q (hU p) (hU q) ?_)
    obtain ⟨F⟩ := hpq
    exact ⟨{
      toFun := fun s => ⟨F s, hij (F s)⟩
      continuous_toFun := F.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (F.map_zero_left t)
      map_one_left := fun t => Subtype.ext (F.map_one_left t)
      prop' := fun s t ht => Subtype.ext (F.prop' s t ht) }⟩
  · exact absurd (hp 0) (notMem_empty _)
  · exact (congrArg Multiplicative.toAdd (hΨi _ fun t => ⟨p t, rfl⟩)).trans
      (pushPaths_eq hi c _ p fun _ => rfl)
  · exact (congrArg Multiplicative.toAdd (hΨj _ fun t => ⟨p t, rfl⟩)).trans
      (pushPaths_eq hj e _ p fun _ => rfl)

end StatementNotions.OpenModuli
