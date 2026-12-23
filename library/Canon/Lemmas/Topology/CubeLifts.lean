/-
Maps that fill the squares from the boundary of a cube.
-/
import Canon.Lemmas.FoundationalLemmas.FixedPoints.HomotopyLifting
import Canon.Lemmas.Topology.DeltaGeneratedWeakEquiv
import Canon.Topology.Category.DeltaGenerated.Quillen.CompressionW

/-!
# Maps that fill the squares from the boundary of a cube

Some maps of spaces fill every square from the boundary of a cube
(`DeltaGeneratedQuillen.HasCubeLifts`).  Such a map is a weak equivalence, and paths and squares
lift along it with given lifts of their ends and sides.  Every weak equivalence is turned into such
a map when its source is replaced by the paths that end in its image.

## Main statements

* `DeltaGeneratedQuillen.isPiBijective_of_hasCubeLifts`,
  `DeltaGeneratedQuillen.hasCubeLifts_endPathsStart`
* `DeltaGeneratedQuillen.HasCubeLifts.exists_lift_path`,
  `DeltaGeneratedQuillen.HasCubeLifts.exists_lift_square`
* `DeltaGeneratedQuillen.isPiBijective_restrictPreimage`: a weak equivalence restricts to one over
  every union of path components.
-/

universe u

open Topology unitInterval

namespace DeltaGeneratedQuillen

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {p : C(A, B)}

/-- A continuous map is bijective on path components and homotopy groups exactly when the map of
the Delta-generated replacements is a weak homotopy equivalence. -/
theorem weakHomotopyEquivalences_toDeltaGenerated_map_iff (f : C(A, B)) :
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (TopCat.ofHom f)) ↔
      IsPiBijective f := by
  have hA : IsPiBijective (DeltaGeneratedSpace.counitMap A) :=
    DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap
  have hB : IsPiBijective (DeltaGeneratedSpace.counitMap B) :=
    DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ : IsPiBijective (f.comp (DeltaGeneratedSpace.counitMap A)) :=
      isPiBijective_comp (f := (TopCat.toDeltaGenerated.map (TopCat.ofHom f)).hom.hom) h hB
    exact isPiBijective_of_precomp hA h₁
  · have h₁ : IsPiBijective (f.comp (DeltaGeneratedSpace.counitMap A)) := isPiBijective_comp hA h
    exact isPiBijective_of_postcomp
      (f := (TopCat.toDeltaGenerated.map (TopCat.ofHom f)).hom.hom) hB h₁

/-- A map with fillers for all squares from the boundary of a cube is bijective on path
components and homotopy groups. -/
theorem isPiBijective_of_hasCubeLifts (hp : HasCubeLifts p) : IsPiBijective p := by
  rw [← weakHomotopyEquivalences_toDeltaGenerated_map_iff]
  have key : HasCubeLifts (DeltaGeneratedSpace.liftMap
      (p.comp (DeltaGeneratedSpace.counitMap A))) := by
    intro n f F h
    obtain ⟨L, hL, hpL⟩ := hp n ((DeltaGeneratedSpace.counitMap A).comp f)
      ((DeltaGeneratedSpace.counitMap B).comp F)
      (fun b => congrArg (DeltaGeneratedSpace.counitMap B) (h b))
    have := DeltaGeneratedSpace.cube n
    exact ⟨DeltaGeneratedSpace.liftMap L,
      fun b => DeltaGeneratedSpace.counitMap_injective (hL b),
      ContinuousMap.ext fun c =>
        DeltaGeneratedSpace.counitMap_injective (DFunLike.congr_fun hpL c)⟩
  exact (h2_sub _ (igen_rlp_of_hasCubeLifts _ key)).1

/-- The start of the paths that end in the image of a weak equivalence has fillers for all squares
from the boundary of a cube. -/
theorem hasCubeLifts_endPathsStart {f : C(A, B)} (hf : IsPiBijective f) :
    HasCubeLifts (endPathsStart f) := by
  obtain ⟨h0, hn⟩ := FoundationalLemmas.FixedPoints.isPiBijective_endPathsStart (f := f) hf
  exact hasCubeLifts_of_bijective (isSerreFibration_endPathsStart f) h0.2 hn

/-- The points of the source, with the constant paths at their images, are weakly equivalent to the
space of points with a path ending at their image. -/
theorem isPiBijective_constantEndPath (f : C(A, B)) :
    IsPiBijective (⟨fun a => ⟨(a, ContinuousMap.const I (f a)), rfl⟩,
      (continuous_id.prodMk (ContinuousMap.continuous_const'.comp f.continuous)).subtype_mk _⟩ :
        C(A, EndPaths f)) := by
  let Φ : C((EndPaths f × I) × I, B) := ⟨fun q => q.1.1.1.2 (max q.2 q.1.2), by fun_prop⟩
  have hΦ : ∀ q : EndPaths f × I, Φ (q, 1) = f q.1.1.1 := fun q => by
    change q.1.1.2 (max 1 q.2) = f q.1.1.1
    rw [max_eq_left unitInterval.le_one']
    exact q.1.2
  refine bijective_of_deformation _ ⟨fun p => p.1.1, by fun_prop⟩ (fun _ => rfl)
    ⟨fun q => ⟨(q.1.1.1, Φ.curry q), hΦ q⟩, Continuous.subtype_mk
      (Continuous.prodMk (by fun_prop) Φ.curry.continuous) _⟩
    (fun p => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_)))
    (fun p => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))) (fun _ _ => rfl)
  · change p.1.2 (max t 0) = p.1.2 t
    rw [max_eq_left unitInterval.nonneg']
  · change p.1.2 (max t 1) = f p.1.1
    rw [max_eq_right unitInterval.le_one']
    exact p.2

/-- A weak equivalence restricts to a weak equivalence over every union of path components. -/
theorem isPiBijective_restrictPreimage {f : C(A, B)} (hf : IsPiBijective f) {T : Set B}
    (hT : ∀ b ∈ T, ∀ b', Joined b b' → b' ∈ T) : IsPiBijective (f.restrictPreimage T) := by
  have hp : HasCubeLifts (endPathsStart (f.restrictPreimage T)) := by
    intro n g F h
    let j : C(EndPaths (f.restrictPreimage T), EndPaths f) :=
      ⟨fun p => ⟨(p.1.1.1, (⟨Subtype.val, continuous_subtype_val⟩ : C(T, B)).comp p.1.2),
        congrArg Subtype.val p.2⟩, by
        refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
        exact (ContinuousMap.continuous_postcomp _).comp
          (continuous_snd.comp continuous_subtype_val)⟩
    obtain ⟨L, hL, hpL⟩ := hasCubeLifts_endPathsStart hf n (j.comp g)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(T, B)).comp F)
      (fun b => congrArg Subtype.val (h b))
    have hmem : ∀ (c : I^(Fin n)) (t : I), (L c).1.2 t ∈ T := fun c t => by
      refine hT ((L c).1.2 0) ?_ _ ?_
      · have : (L c).1.2 0 = (F c).1 := DFunLike.congr_fun hpL c
        rw [this]
        exact (F c).2
      · have hI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
          ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
        exact (PathConnectedSpace.joined 0 t).map (L c).1.2.continuous
    let Γ : C((I^(Fin n)) × I, T) := ⟨fun q => ⟨(L q.1).1.2 q.2, hmem q.1 q.2⟩, by fun_prop⟩
    have ha : ∀ c, (L c).1.1 ∈ f ⁻¹' T := fun c => by
      change f (L c).1.1 ∈ T
      rw [← (L c).2]
      exact hmem c 1
    refine ⟨⟨fun c => ⟨(⟨(L c).1.1, ha c⟩, Γ.curry c), Subtype.ext (L c).2⟩, Continuous.subtype_mk
        (Continuous.prodMk (by fun_prop) Γ.curry.continuous) _⟩,
      fun b => ?_, ContinuousMap.ext fun c => Subtype.ext (DFunLike.congr_fun hpL c)⟩
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (ContinuousMap.ext fun t => Subtype.ext ?_))
    · exact congrArg (fun p : EndPaths f => p.1.1) (hL b)
    · exact congrArg (fun p : EndPaths f => p.1.2 t) (hL b)
  exact isPiBijective_comp (isPiBijective_constantEndPath _) (isPiBijective_of_hasCubeLifts hp)

/-- A homotopy lifts with given lifts of its two ends and of its restriction to the boundary of
the cube. -/
theorem HasCubeLifts.exists_lift_homotopy (hp : HasCubeLifts p) (n : ℕ) (α β : C(I^(Fin n), A))
    (κ : C(I × Cube.boundary (Fin n), A)) (h₀ : ∀ b, κ (0, b) = α b) (h₁ : ∀ b, κ (1, b) = β b)
    (H : C(I × I^(Fin n), B)) (hα : ∀ c, H (0, c) = p (α c)) (hβ : ∀ c, H (1, c) = p (β c))
    (hκ : ∀ t (b : Cube.boundary (Fin n)), H (t, b) = p (κ (t, b))) :
    ∃ G : C(I × I^(Fin n), A), (∀ c, G (0, c) = α c) ∧ (∀ c, G (1, c) = β c) ∧
      (∀ t (b : Cube.boundary (Fin n)), G (t, b) = κ (t, b)) ∧ p.comp G = H := by
  let tl : C(I^(Fin (n + 1)), I^(Fin n)) := ⟨fun x k => x k.succ, by fun_prop⟩
  let S : Set (Cube.boundary (Fin (n + 1))) := {b | b.1 0 = 0 ∨ b.1 0 = 1}
  let T : Set (Cube.boundary (Fin (n + 1))) := {b | tl b.1 ∈ Cube.boundary (Fin n)}
  have h0c : Continuous fun b : Cube.boundary (Fin (n + 1)) => b.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have hS : IsClosed S :=
    (isClosed_eq h0c continuous_const).union (isClosed_eq h0c continuous_const)
  have hT : IsClosed T := (isClosed_boundary n).preimage (by fun_prop)
  let f₁ : C(S, A) := ⟨fun b => if (b.1.1 0 : ℝ) ≤ 1 / 2 then α (tl b.1.1) else β (tl b.1.1), by
    refine continuous_if_le (continuous_subtype_val.comp (h0c.comp continuous_subtype_val))
      continuous_const (by fun_prop) (by fun_prop) fun b hb => ?_
    rcases b.2 with h | h
    · rw [h] at hb
      norm_num at hb
    · rw [h] at hb
      norm_num at hb⟩
  let f₂ : C(T, A) := ⟨fun b => κ (b.1.1 0, ⟨tl b.1.1, b.2⟩), by
    refine κ.continuous.comp ((h0c.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk (by fun_prop) _))⟩
  have e₀ : ∀ (b : S), b.1.1 0 = 0 → f₁ b = α (tl b.1.1) := fun b h => if_pos (by rw [h]; norm_num)
  have e₁ : ∀ (b : S), b.1.1 0 = 1 → f₁ b = β (tl b.1.1) := fun b h => if_neg (by rw [h]; norm_num)
  obtain ⟨f, hf₁, hf₂⟩ := exists_glue hS hT (fun b => (mem_boundary_succ_iff b.1).1 b.2) f₁ f₂
    fun b hbS hbT => by
      rcases hbS with h | h
      · exact (e₀ ⟨b, Or.inl h⟩ h).trans ((h₀ ⟨tl b.1, hbT⟩).symm.trans
          (congrArg (fun s => κ (s, ⟨tl b.1, hbT⟩)) h.symm))
      · exact (e₁ ⟨b, Or.inr h⟩ h).trans ((h₁ ⟨tl b.1, hbT⟩).symm.trans
          (congrArg (fun s => κ (s, ⟨tl b.1, hbT⟩)) h.symm))
  obtain ⟨L, hL, hpL⟩ := hp (n + 1) f (H.comp ⟨fun x => (x 0, tl x), by fun_prop⟩) fun b => by
    change H (b.1 0, tl b.1) = p (f b)
    rcases (mem_boundary_succ_iff b.1).1 b.2 with (h | h) | h
    · rw [hf₁ ⟨b, Or.inl h⟩, e₀ ⟨b, Or.inl h⟩ h]
      exact (congrArg (fun s => H (s, tl b.1)) h).trans (hα _)
    · rw [hf₁ ⟨b, Or.inr h⟩, e₁ ⟨b, Or.inr h⟩ h]
      exact (congrArg (fun s => H (s, tl b.1)) h).trans (hβ _)
    · rw [hf₂ ⟨b, h⟩]
      exact hκ _ ⟨_, h⟩
  let cons : C(I × I^(Fin n), I^(Fin (n + 1))) := ⟨fun q => cubeCons q.1 q.2, continuous_cubeCons n⟩
  refine ⟨L.comp cons, fun c => ?_, fun c => ?_, fun t b => ?_, ?_⟩
  · have hb : cubeCons 0 c ∈ Cube.boundary (Fin (n + 1)) :=
      (mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl))
    exact (hL ⟨_, hb⟩).trans ((hf₁ ⟨⟨_, hb⟩, Or.inl rfl⟩).trans (e₀ ⟨⟨_, hb⟩, Or.inl rfl⟩ rfl))
  · have hb : cubeCons 1 c ∈ Cube.boundary (Fin (n + 1)) :=
      (mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl))
    exact (hL ⟨_, hb⟩).trans ((hf₁ ⟨⟨_, hb⟩, Or.inr rfl⟩).trans (e₁ ⟨⟨_, hb⟩, Or.inr rfl⟩ rfl))
  · have hb : cubeCons t b.1 ∈ Cube.boundary (Fin (n + 1)) :=
      (mem_boundary_succ_iff _).2 (Or.inr b.2)
    exact (hL ⟨_, hb⟩).trans (hf₂ ⟨⟨_, hb⟩, b.2⟩)
  · ext q
    exact DFunLike.congr_fun hpL (cons q)

/-- A path lifts with given lifts of its ends. -/
theorem HasCubeLifts.exists_lift_path (hp : HasCubeLifts p) (γ : C(I, B)) (a b : A)
    (ha : γ 0 = p a) (hb : γ 1 = p b) : ∃ δ : C(I, A), δ 0 = a ∧ δ 1 = b ∧ p.comp δ = γ := by
  obtain ⟨G, h0, h1, -, h⟩ := hp.exists_lift_homotopy 0 (.const _ a) (.const _ b)
    ⟨fun q => isEmptyElim q.2, continuous_iff_continuousAt.2 fun q => isEmptyElim q.2⟩
    (fun b => isEmptyElim b) (fun b => isEmptyElim b) (γ.comp .fst) (fun _ => ha) (fun _ => hb)
    (fun _ b => isEmptyElim b)
  exact ⟨G.comp (.prodMk (.id I) (.const _ fun i => i.elim0)), h0 _, h1 _,
    ContinuousMap.ext fun t => DFunLike.congr_fun h (t, _)⟩

/-- A map of a square lifts with given lifts of its four sides. -/
theorem HasCubeLifts.exists_lift_square (hp : HasCubeLifts p) (H : C(I × I, B))
    (l r b t : C(I, A)) (h₀₀ : b 0 = l 0) (h₁₀ : b 1 = r 0) (h₀₁ : t 0 = l 1) (h₁₁ : t 1 = r 1)
    (hl : ∀ s, H (0, s) = p (l s)) (hr : ∀ s, H (1, s) = p (r s)) (hb : ∀ s, H (s, 0) = p (b s))
    (ht : ∀ s, H (s, 1) = p (t s)) :
    ∃ G : C(I × I, A), (∀ s, G (0, s) = l s) ∧ (∀ s, G (1, s) = r s) ∧ (∀ s, G (s, 0) = b s) ∧
      (∀ s, G (s, 1) = t s) ∧ p.comp G = H := by
  have hbd : ∀ c : Cube.boundary (Fin 1), c.1 0 = 0 ∨ c.1 0 = 1 := fun c => by
    obtain ⟨i, hi⟩ := c.2
    rwa [Subsingleton.elim i 0] at hi
  let κ : C(I × Cube.boundary (Fin 1), A) :=
    ⟨fun q => if (q.2.1 0 : ℝ) ≤ 1 / 2 then b q.1 else t q.1, by
      refine continuous_if_le (continuous_subtype_val.comp ((continuous_apply 0).comp
        (continuous_subtype_val.comp continuous_snd))) continuous_const (by fun_prop) (by fun_prop)
        fun q hq => ?_
      rcases hbd q.2 with h | h
      · rw [h] at hq
        norm_num at hq
      · rw [h] at hq
        norm_num at hq⟩
  have e₀ : ∀ s (c : Cube.boundary (Fin 1)), c.1 0 = 0 → κ (s, c) = b s := fun s c h =>
    if_pos (by rw [h]; norm_num)
  have e₁ : ∀ s (c : Cube.boundary (Fin 1)), c.1 0 = 1 → κ (s, c) = t s := fun s c h =>
    if_neg (by rw [h]; norm_num)
  let ev : C(I^(Fin 1), I) := ⟨fun c => c 0, by fun_prop⟩
  obtain ⟨G, hG₀, hG₁, hGκ, hG⟩ := hp.exists_lift_homotopy 1 (l.comp ev) (r.comp ev) κ
    (fun c => by
      rcases hbd c with h | h
      · rw [e₀ _ _ h, h₀₀, ← h]
        rfl
      · rw [e₁ _ _ h, h₀₁, ← h]
        rfl)
    (fun c => by
      rcases hbd c with h | h
      · rw [e₀ _ _ h, h₁₀, ← h]
        rfl
      · rw [e₁ _ _ h, h₁₁, ← h]
        rfl)
    (H.comp ((ContinuousMap.id I).prodMap ev)) (fun c => hl _) (fun c => hr _) fun s c => by
      change H (s, c.1 0) = _
      rcases hbd c with h | h
      · rw [e₀ _ _ h, h, hb]
      · rw [e₁ _ _ h, h, ht]
  have h0 : (fun _ => 0 : I^(Fin 1)) ∈ Cube.boundary (Fin 1) := ⟨0, Or.inl rfl⟩
  have h1 : (fun _ => 1 : I^(Fin 1)) ∈ Cube.boundary (Fin 1) := ⟨0, Or.inr rfl⟩
  exact ⟨G.comp ((ContinuousMap.id I).prodMap ⟨fun s _ => s, by fun_prop⟩), fun s => hG₀ _,
    fun s => hG₁ _, fun s => (hGκ s ⟨_, h0⟩).trans (e₀ s ⟨_, h0⟩ rfl),
    fun s => (hGκ s ⟨_, h1⟩).trans (e₁ s ⟨_, h1⟩ rfl),
    ContinuousMap.ext fun q => DFunLike.congr_fun hG (q.1, fun _ => q.2)⟩

end DeltaGeneratedQuillen
