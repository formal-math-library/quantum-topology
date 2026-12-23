import Canon.Lemmas.SatakeTheory.Unique.Cobar.FinalCriterion
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Words

/-!
# The powers of a pointed endofunctor at an object with a retraction

Let `u` be a transformation from the identity of `C` to an endofunctor `T`, and `y` an object for
which `y ⟶ T y` has a retraction.  Then every functor carries the cone from `y` to the powers
`T ^ (n + 1) y`, indexed by the non-empty words, to a limit cone.

## Main result

* `SatakeTheory.isFinalCone_of_retraction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat Limits
open InfinityCat.MapEdge (cls component)

noncomputable section

namespace SatakeTheory

namespace Words

variable {C E : SSet.{u}} {u : C ⊗ Δ[1] ⟶ C}

/-- The endofunctor acts at the end of a word. -/
theorem fold_snoc (hu : ι₀ ≫ u = 𝟙 C) {d : SimplexCategoryᵒᵖ} (w : Words.{u}.obj d)
    (t : (Δ[1] : SSet.{u}).obj d) (z : C.obj d) :
    fold u (snoc.app d (w, t)).1 z = fold u w.1 (u.app d (z, t)) := by
  refine (fold_dropZeros hu _ _).trans ?_
  exact List.foldr_append ..

variable (u) in
/-- The powers of a pointed endofunctor at an object. -/
def powers (hu : ι₀ ≫ u = 𝟙 C) (y : C _⦋0⦌) : Words ⟶ C :=
  lift (𝟙 _) (SSet.const y) ≫ act u hu

variable (u) in
/-- The cone from an object to the powers of a pointed endofunctor at it. -/
def powerCone (hu : ι₀ ≫ u = 𝟙 C) (y : C _⦋0⦌) : (nonempty.{u} : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  nonempty.ι ▷ Δ[1] ≫ cap ≫ powers u hu y

theorem ι₀_powerCone (hu : ι₀ ≫ u = 𝟙 C) (y : C _⦋0⦌) :
    ι₀ ≫ powerCone u hu y = SSet.const y := by
  rw [powerCone, ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_cap, const_comp, comp_const]
  exact congrArg SSet.const (SSet.const_app_vertex y Words.empty)

theorem ι₁_powerCone (hu : ι₀ ≫ u = 𝟙 C) (y : C _⦋0⦌) :
    ι₁ ≫ powerCone u hu y = nonempty.ι ≫ powers u hu y := by
  rw [powerCone, ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_cap, Category.id_comp]

end Words

open Words

/-- Composition of classes after restriction, with the ends named. -/
theorem cls_comp_restrict {K L D : SSet.{u}} [Quasicategory D] (φ : L ⟶ K) {f g k : K ⟶ D}
    {a b c : K ⊗ Δ[1] ⟶ D} {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g}
    {b₁ : ι₁ ≫ b = k} {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = k}
    (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) {f' g' k' : L ⟶ D}
    (a₀' : ι₀ ≫ φ ▷ Δ[1] ≫ a = f') (a₁' : ι₁ ≫ φ ▷ Δ[1] ≫ a = g')
    (b₀' : ι₀ ≫ φ ▷ Δ[1] ≫ b = g') (b₁' : ι₁ ≫ φ ▷ Δ[1] ≫ b = k')
    (c₀' : ι₀ ≫ φ ▷ Δ[1] ≫ c = f') (c₁' : ι₁ ≫ φ ▷ Δ[1] ≫ c = k') :
    cls (φ ▷ Δ[1] ≫ a) a₀' a₁' ≫ cls (φ ▷ Δ[1] ≫ b) b₀' b₁' = cls (φ ▷ Δ[1] ≫ c) c₀' c₁' := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨φ ▷ Δ[2] ≫ σ, ?_, ?_, ?_⟩
  all_goals rw [← Category.assoc, whisker_exchange, Category.assoc]
  · rw [h₂]
  · rw [h₀]
  · rw [h₁]

/-- Two composites with the same class have the same class after restriction. -/
theorem cls_comp_eq_restrict {K L D : SSet.{u}} [Quasicategory D] (φ : L ⟶ K) {f g g' k : K ⟶ D}
    {a b a' b' : K ⊗ Δ[1] ⟶ D} {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g}
    {b₁ : ι₁ ≫ b = k} {a₀' : ι₀ ≫ a' = f} {a₁' : ι₁ ≫ a' = g'} {b₀' : ι₀ ≫ b' = g'}
    {b₁' : ι₁ ≫ b' = k} (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls a' a₀' a₁' ≫ cls b' b₀' b₁')
    {F H H' M : L ⟶ D} (A₀ : ι₀ ≫ φ ▷ Δ[1] ≫ a = F) (A₁ : ι₁ ≫ φ ▷ Δ[1] ≫ a = H)
    (B₀ : ι₀ ≫ φ ▷ Δ[1] ≫ b = H) (B₁ : ι₁ ≫ φ ▷ Δ[1] ≫ b = M)
    (A₀' : ι₀ ≫ φ ▷ Δ[1] ≫ a' = F) (A₁' : ι₁ ≫ φ ▷ Δ[1] ≫ a' = H')
    (B₀' : ι₀ ≫ φ ▷ Δ[1] ≫ b' = H') (B₁' : ι₁ ≫ φ ▷ Δ[1] ≫ b' = M) :
    cls (φ ▷ Δ[1] ≫ a) A₀ A₁ ≫ cls (φ ▷ Δ[1] ≫ b) B₀ B₁ =
      cls (φ ▷ Δ[1] ≫ a') A₀' A₁' ≫ cls (φ ▷ Δ[1] ≫ b') B₀' B₁' := by
  obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq (cls a a₀ a₁ ≫ cls b b₀ b₁)
  have C₀ : ι₀ ≫ φ ▷ Δ[1] ≫ c = F := by rw [ι₀_comp_assoc, c₀, ← a₀, ← ι₀_comp_assoc, A₀]
  have C₁ : ι₁ ≫ φ ▷ Δ[1] ≫ c = M := by rw [ι₁_comp_assoc, c₁, ← b₁, ← ι₁_comp_assoc, B₁]
  exact (cls_comp_restrict φ hc.symm A₀ A₁ B₀ B₁ C₀ C₁).trans
    (cls_comp_restrict φ (h.symm.trans hc.symm) A₀' A₁' B₀' B₁' C₀ C₁).symm

/-- A family of cones over a diagram is natural along homotopies of the indices. -/
theorem cls_cone_comp {K L Z E : SSet.{u}} [Quasicategory E] {p : K ⟶ E} {a : Z ⟶ E}
    (g : (K ⊗ Z) ⊗ Δ[1] ⟶ E) (g₀ : ι₀ ≫ g = snd K Z ≫ a) (g₁ : ι₁ ≫ g = fst K Z ≫ p)
    (j : L ⊗ Δ[1] ⟶ K) {j₀ j₁ : L ⟶ K} (h₀ : ι₀ ≫ j = j₀) (h₁ : ι₁ ≫ j = j₁) {q₀ q₁ : L ⊗ Z ⟶ E}
    (A₀ : ι₀ ≫ (j₀ ▷ Z) ▷ Δ[1] ≫ g = snd L Z ≫ a) (A₁ : ι₁ ≫ (j₀ ▷ Z) ▷ Δ[1] ≫ g = q₀)
    (B₀ : ι₀ ≫ fst L Z ▷ Δ[1] ≫ j ≫ p = q₀) (B₁ : ι₁ ≫ fst L Z ▷ Δ[1] ≫ j ≫ p = q₁)
    (C₀ : ι₀ ≫ (j₁ ▷ Z) ▷ Δ[1] ≫ g = snd L Z ≫ a) (C₁ : ι₁ ≫ (j₁ ▷ Z) ▷ Δ[1] ≫ g = q₁) :
    cls ((j₀ ▷ Z) ▷ Δ[1] ≫ g) A₀ A₁ ≫ cls (fst L Z ▷ Δ[1] ≫ j ≫ p) B₀ B₁ =
      cls ((j₁ ▷ Z) ▷ Δ[1] ≫ g) C₀ C₁ := by
  subst h₀ h₁
  let φ : ((L ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] ⟶ E :=
    lift (lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _) (snd _ _) ≫ j) (fst _ _ ≫ fst _ _ ≫ snd _ _))
      (fst _ _ ≫ snd _ _) ≫ g
  have h := MapEdge.cls_square φ (((ι₀ ≫ j) ▷ Z) ▷ Δ[1] ≫ g) (fst L Z ▷ Δ[1] ≫ j ≫ p)
    (fst _ _ ≫ snd L Z ≫ a) (((ι₁ ≫ j) ▷ Z) ▷ Δ[1] ≫ g) A₀ A₁ B₀ B₁ (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) C₀ C₁ ?_ ?_ ?_ ?_
  · rw [h, MapEdge.cls_fst, Category.id_comp]
  · ext m ⟨⟨l, z⟩, s⟩
    rfl
  · ext m ⟨⟨l, z⟩, t⟩
    exact congrArg (fun f : K ⊗ Z ⟶ E => f.app m (j.app m (l, t), z)) g₁
  · ext m ⟨⟨l, z⟩, t⟩
    exact congrArg (fun f : K ⊗ Z ⟶ E => f.app m (j.app m (l, t), z)) g₀
  · ext m ⟨⟨l, z⟩, s⟩
    rfl

/-- Equal homotopies have equal classes. -/
theorem cls_congr {K D : SSet.{u}} {f g : K ⟶ D} {a b : K ⊗ Δ[1] ⟶ D} (h : a = b)
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) :
    cls a a₀ a₁ = cls b (h ▸ a₀) (h ▸ a₁) := by
  subst h
  rfl

/-- The first value of the cone of the powers is the transformation itself. -/
theorem powerCone_one {C : SSet.{u}} {u : C ⊗ Δ[1] ⟶ C} (hu : ι₀ ≫ u = 𝟙 C) (y : C _⦋0⦌) :
    lift (SSet.const (push.app _ Words.empty)) (𝟙 Δ[1]) ≫ powerCone u hu y =
      lift (SSet.const y) (𝟙 Δ[1]) ≫ u := by
  rw [← const_comp]
  ext d t
  change fold u (dropZeros ((dropZeros [endSimplex d 1]).map fun s => minMap.app d (s, t))) _ = _
  rw [dropZeros_map_dropZeros _ (minMap_zero_left t), fold_dropZeros hu]
  exact congrArg (fun s => u.app d ((SSet.const y : Δ[1] ⟶ C).app d t, s))
    (SSet.stdSimplex.ext _ _ fun _ => min_eq_right (Fin.le_last _))

/-- A degenerate edge is an isomorphism of the homotopy category. -/
theorem isIso_homMk_of_edge_eq {E : SSet.{u}} {a b : E _⦋0⦌} (e : Edge a b) {x : E _⦋0⦌}
    (h : e.edge = E.σ 0 x) : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  obtain rfl : a = x := by rw [← e.src_eq, h]; exact SSet.δ_comp_σ_succ_apply (i := 0) x
  obtain rfl : b = a := by rw [← e.tgt_eq, h]; exact SSet.δ_comp_σ_self_apply (i := 0) a
  rw [show e = Edge.id b from Edge.ext h]
  exact (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj E) b) ▸ inferInstance

/-- **The cone of the powers at an object with a retraction is an absolute limit.** -/
theorem isFinalCone_of_retraction {C E : SSet.{u}} [Quasicategory E] {u : C ⊗ Δ[1] ⟶ C}
    (hu : ι₀ ≫ u = 𝟙 C) (G : C ⟶ E) (y : C _⦋0⦌) (τ : Δ[2] ⟶ C)
    (τ₂ : SSet.stdSimplex.δ 2 ≫ τ = lift (SSet.const y) (𝟙 Δ[1]) ≫ u)
    (τ₁ : SSet.stdSimplex.δ 1 ≫ τ = SSet.const y) :
    IsFinalCone (powerCone u hu y ≫ G) (G.app _ y) := by
  let N : SSet.{u} := nonempty.{u}
  let p : N ⟶ E := nonempty.ι ≫ powers u hu y ≫ G
  let p' : N ⟶ E := nonempty.ι ≫ push ≫ p
  let h : N ⊗ Δ[1] ⟶ E := powerCone u hu y ≫ G
  let one : N _⦋0⦌ := push.app _ Words.empty
  let σ : Δ[1] ⟶ C := SSet.stdSimplex.δ 0 ≫ τ
  let x := G.app _ y
  have h₀ : ι₀ ≫ h = SSet.const x := by rw [← Category.assoc, ι₀_powerCone, const_comp]
  have h₁ : ι₁ ≫ h = p := by rw [← Category.assoc, ι₁_powerCone, Category.assoc]
  -- the ends of the retraction
  have hσ₀ : ∀ d, σ.app d (endSimplex d 0) = u.app d ((SSet.const y : Δ[1] ⟶ C).app d
      (endSimplex d 1), endSimplex d 1) := fun d => by
    refine Eq.trans (congrArg (τ.app d) (SSet.stdSimplex.ext _ _ fun _ => rfl))
      (congrArg (fun f : Δ[1] ⟶ C => f.app d (endSimplex d 1)) τ₂)
  have hσ₁ : ∀ d, σ.app d (endSimplex d 1) = (SSet.const y : Δ[1] ⟶ C).app d (endSimplex d 1) :=
    fun d => by
      refine Eq.trans (congrArg (τ.app d) (SSet.stdSimplex.ext _ _ fun _ => rfl))
        (congrArg (fun f : Δ[1] ⟶ C => f.app d (endSimplex d 1)) τ₁)
  -- the letters added at the end, and the retraction that takes them away
  let s : N ⊗ Δ[1] ⟶ E := nonempty.ι ▷ Δ[1] ≫ Words ◁ σ ≫ act u hu ≫ G
  have s₀ : ι₀ ≫ s = p' := by
    ext d w
    refine congrArg (G.app d) ((congrArg (fold u w.1.1) (hσ₀ d)).trans ?_)
    exact (fold_snoc hu w.1 (endSimplex d 1) _).symm
  have s₁ : ι₁ ≫ s = p := by
    ext d w
    exact congrArg (G.app d) (congrArg (fold u w.1.1) (hσ₁ d))
  have R1 : cls (extend ≫ p) (by rw [← Category.assoc, ι₀_extend, Category.id_comp] : _ = p)
      (by rw [← Category.assoc, ι₁_extend, Category.assoc] : _ = p') ≫ cls s s₀ s₁ = 𝟙 _ := by
    rw [← MapEdge.cls_fst p (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)]
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
      ⟨nonempty.ι ▷ Δ[2] ≫ Words ◁ τ ≫ act u hu ≫ G, ?_, ?_, ?_⟩
    · ext d ⟨w, t⟩
      refine congrArg (G.app d) ((congrArg (fun f : Δ[1] ⟶ C => fold u w.1.1 (f.app d t)) τ₂).trans
        ?_)
      exact (fold_snoc hu w.1 t _).symm
    · rfl
    · ext d ⟨w, t⟩
      exact congrArg (G.app d) (congrArg (fun f : Δ[1] ⟶ C => fold u w.1.1 (f.app d t)) τ₁)
  let x' : E _⦋0⦌ := p.app _ one
  let w : N ⊗ Δ[1] ⟶ N := nonempty.ι ▷ Δ[1] ≫ cap ≫ push
  have w₀ : ι₀ ≫ w = SSet.const one := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_cap, const_comp, comp_const]
  have w₁ : ι₁ ≫ w = nonempty.ι ≫ push := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_cap, Category.id_comp]
  have v₀ : ι₀ ≫ w ≫ p = SSet.const x' := by rw [← Category.assoc, w₀, const_comp]
  have v₁ : ι₁ ≫ w ≫ p = p' := by rw [← Category.assoc, w₁, Category.assoc]
  have r₀ : ∀ M : SSet.{u}, ι₀ ≫ snd M Δ[1] ≫ σ ≫ G = SSet.const x' := fun M => by
    rw [show SSet.const x' = (SSet.const Words.empty ≫ push ≫ p : M ⟶ E) by
      rw [← Category.assoc, const_comp, const_comp]]
    ext d m
    refine congrArg (G.app d) ((hσ₀ d).trans ?_)
    exact (fold_snoc hu ((SSet.const Words.empty : M ⟶ Words).app d m) (endSimplex d 1) _).symm
  have r₁ : ∀ M : SSet.{u}, ι₁ ≫ snd M Δ[1] ≫ σ ≫ G = SSet.const x := fun M => by
    rw [show SSet.const x = (SSet.const y ≫ G : M ⟶ E) from (const_comp _ _).symm]
    ext d m
    exact congrArg (G.app d) (hσ₁ d)
  have R2 : cls (snd N Δ[1] ≫ σ ≫ G) (r₀ N) (r₁ N) ≫ cls h h₀ h₁ =
      cls (w ≫ p) v₀ v₁ ≫ cls s s₀ s₁ := by
    refine MapEdge.cls_square (lift (lift (fst _ _ ≫ fst _ _ ≫ nonempty.ι) (snd _ _) ≫ cap)
      (fst _ _ ≫ snd _ _ ≫ σ) ≫ act u hu ≫ G) _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · ext d ⟨w, t⟩
      refine congrArg (G.app d) (congrArg (fun f : Words.{u} ⟶ Words => fold u (f.app d w.1).1
        (σ.app d t)) ι₀_cap)
    · ext d ⟨w, t⟩
      exact congrArg (G.app d) (congrArg (fold u (cap.app d (w.1, t)).1) (hσ₁ d))
    · ext d ⟨w, t⟩
      refine congrArg (G.app d) ((congrArg (fold u (cap.app d (w.1, t)).1) (hσ₀ d)).trans ?_)
      exact (fold_snoc hu (cap.app d (w.1, t)) (endSimplex d 1) _).symm
    · ext d ⟨w, t⟩
      exact congrArg (G.app d) (congrArg (fun f : Words.{u} ⟶ Words => fold u (f.app d w.1).1
        (σ.app d t)) ι₁_cap)
  -- the universal family of cones
  let Z := coneSpace p
  let a : Z ⟶ E := pullback.snd _ _
  let g : (N ⊗ Z) ⊗ Δ[1] ⟶ E := coneSpaceCylinder (𝟙 Z)
  have g₀ : ι₀ ≫ g = snd N Z ≫ a := by rw [ι₀_coneSpaceCylinder, Category.id_comp]
  have g₁ : ι₁ ≫ g = fst N Z ≫ p := ι₁_coneSpaceCylinder _
  let g' : Z ⊗ Δ[1] ⟶ E := lift (SSet.const one) (𝟙 Z) ▷ Δ[1] ≫ g
  have g₀' : ι₀ ≫ g' = a := by rw [ι₀_comp_assoc, g₀, lift_snd_assoc, Category.id_comp]
  have g₁' : ι₁ ≫ g' = SSet.const x' := by rw [ι₁_comp_assoc, g₁, lift_fst_assoc, const_comp]
  obtain ⟨f, f₀, f₁, hf⟩ := MapEdge.exists_cls_eq
    (cls g' g₀' g₁' ≫ cls (snd Z Δ[1] ≫ σ ≫ G) (r₀ Z) (r₁ Z))
  refine isFinalCone_of_factor h h₀ h₁ f f₀ f₁ ?_ ?_
  · have T3 := cls_cone_comp g g₀ g₁ extend ι₀_extend ι₁_extend (q₀ := fst N Z ≫ p)
      (q₁ := fst N Z ≫ p') (by rw [ι₀_comp_assoc, g₀, whiskerRight_snd_assoc])
      (by rw [ι₁_comp_assoc, g₁, whiskerRight_fst_assoc, Category.id_comp])
      (by rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_extend, Category.id_comp])
      (by rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_extend, Category.assoc])
      (by rw [ι₀_comp_assoc, g₀, whiskerRight_snd_assoc])
      (by rw [ι₁_comp_assoc, g₁, whiskerRight_fst_assoc, Category.assoc])
    have T4 := cls_cone_comp g g₀ g₁ w w₀ w₁ (q₀ := SSet.const x')
      (q₁ := fst N Z ≫ p') (by rw [ι₀_comp_assoc, g₀, whiskerRight_snd_assoc])
      (by rw [ι₁_comp_assoc, g₁, whiskerRight_fst_assoc, const_comp, comp_const])
      (by rw [ι₀_comp_assoc, v₀, comp_const]) (by rw [ι₁_comp_assoc, v₁])
      (by rw [ι₀_comp_assoc, g₀, whiskerRight_snd_assoc])
      (by rw [ι₁_comp_assoc, g₁, whiskerRight_fst_assoc, Category.assoc])
    have E1 := cls_comp_restrict (snd N Z) hf.symm (f' := snd N Z ≫ a) (g' := SSet.const x')
      (k' := SSet.const x) (by rw [ι₀_comp_assoc, g₀']) (by rw [ι₁_comp_assoc, g₁', comp_const])
      (by rw [ι₀_comp_assoc, r₀, comp_const]) (by rw [ι₁_comp_assoc, r₁, comp_const])
      (by rw [ι₀_comp_assoc, f₀]) (by rw [ι₁_comp_assoc, f₁, comp_const])
    have R1' := cls_comp_restrict (fst N Z) (R1.trans
      (MapEdge.cls_fst p (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).symm) (f' := fst N Z ≫ p)
      (g' := fst N Z ≫ p') (k' := fst N Z ≫ p)
      (by rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_extend, Category.id_comp])
      (by rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_extend, Category.assoc])
      (by rw [ι₀_comp_assoc, s₀]) (by rw [ι₁_comp_assoc, s₁])
      (by rw [ι₀_comp_assoc, ι₀_fst_assoc]) (by rw [ι₁_comp_assoc, ι₁_fst_assoc])
    have R2' := cls_comp_eq_restrict (fst N Z) R2 (F := SSet.const x') (H := SSet.const x)
      (H' := fst N Z ≫ p') (M := fst N Z ≫ p) (by rw [ι₀_comp_assoc, r₀, comp_const])
      (by rw [ι₁_comp_assoc, r₁, comp_const]) (by rw [ι₀_comp_assoc, h₀, comp_const])
      (by rw [ι₁_comp_assoc, h₁]) (by rw [ι₀_comp_assoc, v₀, comp_const])
      (by rw [ι₁_comp_assoc, v₁]) (by rw [ι₀_comp_assoc, s₀]) (by rw [ι₁_comp_assoc, s₁])
    have eσ : snd N Z ▷ Δ[1] ≫ snd Z Δ[1] ≫ σ ≫ G = fst N Z ▷ Δ[1] ≫ snd N Δ[1] ≫ σ ≫ G := rfl
    have eg : snd N Z ▷ Δ[1] ≫ g' = ((SSet.const one : N ⟶ N) ▷ Z) ▷ Δ[1] ≫ g := rfl
    rw [cls_congr eσ, cls_congr eg] at E1
    have R1'' := R1'.trans ((cls_congr (b := fst _ _ ≫ fst N Z ≫ p) rfl _ _).trans
      (MapEdge.cls_fst (fst N Z ≫ p) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)))
    refine (congrArg (· ≫ _) E1.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) R2').trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (T4.trans T3.symm)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) R1'').trans ((Category.comp_id _).trans
            (cls_congr (b := g) ?_ _ _))))))))
    rw [id_whiskerRight, id_whiskerRight, Category.id_comp]
  · intro c hc hcx
    obtain ⟨ρ, ρ₂, ρ₀, ρ₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hf.symm
    obtain ⟨S⟩ := MapEdge.nonempty_compStruct_component (a₀ := g₀') (a₁ := g₁') (b₀ := r₀ Z)
      (b₁ := r₁ Z) (c₀ := f₀) (c₁ := f₁) ρ₂ ρ₀ ρ₁ c
    have hg' : SSet.stdSimplex.δ 2 ≫ τ ≫ G = lift (SSet.const c) (𝟙 Δ[1]) ≫ g' := by
      have h' : lift (𝟙 N) (SSet.const c) ▷ Δ[1] ≫ g = powerCone u hu y ≫ G :=
        (coneCylinder_app (𝟙 Z) c).symm.trans hc
      rw [← Category.assoc, τ₂, ← powerCone_one hu, Category.assoc, ← h']
      rfl
    let e : SSet.Edge (a.app _ c) ((SSet.const x : Z ⟶ E).app _ c) :=
      (SSet.Edge.id x).ofEq hcx.symm (SSet.const_app_vertex x c).symm
    have S' : SSet.Edge.CompStruct (component g' g₀' g₁' c)
        (component (snd Z Δ[1] ≫ σ ≫ G) (r₀ Z) (r₁ Z) c) e :=
      SSet.Edge.CompStruct.mk (SSet.yonedaEquiv (τ ≫ G))
        ((yonedaEquiv_δ_comp 2 _).symm.trans (congrArg SSet.yonedaEquiv hg'))
        ((yonedaEquiv_δ_comp 0 _).symm.trans (congrArg SSet.yonedaEquiv rfl))
        ((yonedaEquiv_δ_comp 1 _).symm.trans ((congrArg SSet.yonedaEquiv
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) τ₁).trans (const_comp y G)))).trans
            (SSet.const_app_edge x (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))))
    refine (MapEdge.isInvertibleTransformation_iff_at f f₀ f₁ c).2 ?_
    rw [← (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨S⟩,
      (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨S'⟩]
    exact isIso_homMk_of_edge_eq e rfl

end SatakeTheory

end
