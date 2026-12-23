/-
A manifold given by its darts is a combinatorial cobordism.
-/
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.TuraevViro.CellMoves.Manifold

/-!
# The cobordism with given darts

## Main results

* `TuraevViro.exists_cellGluing`: 3-cells with given permutations of the darts.
* `TuraevViro.DartComplex.IsManifold.exists_hasDarts`: a manifold is the darts of a cobordism
  between the two surfaces outside.
-/

namespace TuraevViro

open Function Equiv CombinatorialMapB

/-- **Three permutations are the darts of a gluing of 3-cells** when they bound spheres. -/
theorem exists_cellGluing {Y : Type} [Finite Y] {σ α γ : Perm Y} (hα : ∀ y, α (α y) = y)
    (hα₀ : ∀ y, α y ≠ y) (h : IsGenusZero σ α) (hγ : ∀ y, γ (γ y) = y)
    (hγσ : ∀ y, γ (σ y) = σ y ↔ γ y = y) (hσγ : ∀ y, γ y ≠ y → σ (γ (σ y)) = γ y)
    (hf : ∀ y, γ y ≠ y → ¬ σ.SameCycle (γ y) y) :
    ∃ (G : CellGluing) (e : (Σ p, G.Dart p) ≃ Y), (∀ d, e (G.flip d) = α (e d)) ∧
      (∀ d, e (G.step d) = σ (e d)) ∧ ∀ d, e (G.glue d) = γ (e d) := by
  let r := Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α
  let c : Y → Quotient r := Quotient.mk r
  have hcσ : ∀ y, c (σ y) = c y := fun y => Quotient.sound
    ((le_sup_left : Perm.SameCycle.setoid σ ≤ r) (Perm.sameCycle_apply_left.2 (.refl _ _)))
  have hcα : ∀ y, c (α y) = c y := fun y => Quotient.sound
    ((le_sup_right : Perm.SameCycle.setoid α ≤ r) (Perm.sameCycle_apply_left.2 (.refl _ _)))
  let σ' : ∀ p, Perm {y // c y = p} := fun p => σ.subtypePerm fun y => by rw [hcσ]
  let α' : ∀ p, Perm {y // c y = p} := fun p => α.subtypePerm fun y => by rw [hcα]
  have key : ∀ p, ∃ (V E F : Type) (M : CombinatorialMapB {y // c y = p} V E F),
      M.rot = α' p * (σ' p)⁻¹ ∧ M.flip = α' p := fun p =>
    exists_map_of_perms _ _ (fun y => Subtype.ext (hα y.1))
      fun y hy => hα₀ y.1 (congrArg Subtype.val hy)
  choose V E F M hM hM' using key
  have hs : ∀ p, (M p).rot⁻¹ * (M p).flip = σ' p := fun p => by
    rw [hM, hM', mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hg : ∀ p, (M p).HasGenus 0 := fun p => by
    refine (hasGenus_zero_iff _).2 ⟨?_, ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := Quotient.exists_rep p
      exact ⟨⟨y, rfl⟩⟩
    · let t := Perm.SameCycle.setoid (α' p * (σ' p)⁻¹) ⊔ Perm.SameCycle.setoid (α' p)
      have hle : Perm.SameCycle.setoid (σ' p) ⊔ Perm.SameCycle.setoid (α' p) ≤ t := by
        refine sup_le (fun x y hxy => ?_) le_sup_right
        refine hxy.rel_of_forall_rel_apply t.iseqv fun x => ?_
        have h₁ : t x (α' p x) := (le_sup_right : Perm.SameCycle.setoid (α' p) ≤ t)
          (Perm.sameCycle_apply_right.2 (.refl _ _))
        refine t.trans' h₁ (t.symm' ((le_sup_left : Perm.SameCycle.setoid _ ≤ t) ⟨1, ?_⟩))
        simp
      rw [hM, hM', eq_top_iff]
      rintro x y -
      exact hle ((sup_subtypePerm_iff (fun y => by rw [hcσ]) (fun y => by rw [hcα]) x y).2
        (Quotient.exact (x.2.trans y.2.symm)))
    · rw [hs, hM']
      exact h.subtypePerm_of_closed _ _
  let e : (Σ p, {y // c y = p}) ≃ Y := Equiv.sigmaFiberEquiv c
  let γ' : Perm (Σ p, {y // c y = p}) := e.symm.permCongr γ
  have heγ : ∀ d, e (γ' d) = γ (e d) := fun d => e.apply_symm_apply _
  have heσ : ∀ d : Σ p, {y // c y = p}, e ⟨d.1, ((M d.1).rot⁻¹ * (M d.1).flip) d.2⟩ = σ (e d) :=
    fun d => by
      rw [hs]
      rfl
  have hγ' : ∀ d, γ' d = d ↔ γ (e d) = e d := fun d => by rw [← heγ, e.injective.eq_iff]
  have hface : ∀ x y : Σ p, {y // c y = p}, (⟨x.1, (M x.1).face x.2⟩ : Σ p, F p) =
      ⟨y.1, (M y.1).face y.2⟩ → σ.SameCycle (e x) (e y) := by
    rintro ⟨p, x⟩ ⟨q, y⟩ hxy
    obtain rfl : p = q := congrArg Sigma.fst hxy
    have h₁ := ((M p).face_eq_iff x y).1 (eq_of_heq (Sigma.mk.inj hxy).2)
    rw [hs] at h₁
    exact Perm.sameCycle_subtypePerm.1 h₁
  refine ⟨{
    Cell := Quotient r
    Dart := fun p => {y // c y = p}
    Vertex := V
    Edge := E
    Face := F
    sphere := M
    hasGenus_sphere := hg
    glue := γ'
    glue_glue := fun d => e.injective (by rw [heγ, heγ, hγ])
    glue_next_eq_iff := fun d => by rw [hγ', hγ', heσ, hγσ]
    next_glue_next := fun d hd => e.injective (by
      rw [heσ, heγ, heσ, heγ, hσγ _ ((hγ' d).not.1 hd)])
    face_glue_ne := fun d hd hd' => hf _ ((hγ' d).not.1 hd) (heγ d ▸ hface _ _ hd') }, e,
    fun d => ?_, heσ, heγ⟩
  change ((M d.1).flip d.2).1 = α d.2.1
  rw [hM']
  rfl

theorem CellGluing.exists_vertexOf_eq (G : CellGluing) (v : G.MVertex) : ∃ d, G.vertexOf d = v := by
  obtain ⟨⟨p, w⟩, rfl⟩ := Quot.exists_rep v
  obtain ⟨d, rfl⟩ := (G.sphere p).vert_surjective w
  exact ⟨⟨p, d⟩, rfl⟩

namespace DartComplex

variable {X : Type} {A : DartComplex X} [Finite X]

/-- The darts inside a complex are those of a gluing of 3-cells when these are bounded by
spheres. -/
theorem exists_hasDarts_cellGluing (h : IsGenusZero A.innerStep A.innerFlip) :
    ∃ (G : CellGluing) (κ : (Σ p, G.Dart p) → X), G.HasDarts A κ := by
  classical
  let f : A.Inner → A.Inner := fun x => if hx : A.glue x.1 ∈ A.outer then x else ⟨A.glue x.1, hx⟩
  have hf₁ : ∀ x : A.Inner, A.glue x.1 ∈ A.outer → f x = x := fun x hx => dif_pos hx
  have hf₂ : ∀ x : A.Inner, A.glue x.1 ∉ A.outer → (f x).1 = A.glue x.1 := fun x hx =>
    congrArg Subtype.val (dif_neg hx)
  have hf : Involutive f := fun x => by
    by_cases hx : A.glue x.1 ∈ A.outer
    · rw [hf₁ x hx, hf₁ x hx]
    · have h₁ := hf₂ x hx
      refine Subtype.ext ?_
      rw [hf₂ _ (by rw [h₁, A.glue_glue]; exact x.2), h₁, A.glue_glue]
  have hf₃ : ∀ x : A.Inner, f x = x ↔ A.glue x.1 ∈ A.outer := fun x =>
    ⟨fun hx => by_contra fun hx' => A.glue_ne x.1 (by rw [← hf₂ x hx', hx]), hf₁ x⟩
  have hs : ∀ x : A.Inner, A.glue (A.innerStep x).1 ∈ A.outer ↔ A.glue x.1 ∈ A.outer := fun x => by
    rw [← A.step_mem_iff]
    exact iff_of_eq (congrArg (· ∈ A.outer) (A.step_glue_step x.1))
  obtain ⟨G, e, he₁, he₂, he₃⟩ := exists_cellGluing (γ := hf.toPerm) A.innerFlip_innerFlip
    A.innerFlip_ne h hf (fun x => by
      change f _ = _ ↔ f x = x
      rw [hf₃, hf₃, hs]) (fun x hx => by
        have hx' : A.glue x.1 ∉ A.outer := (hf₃ x).not.1 hx
        refine Subtype.ext ((congrArg A.step (hf₂ _ ((hs x).not.2 hx'))).trans ?_)
        exact (A.step_glue_step x.1).trans (hf₂ x hx').symm) fun x hx hx' => by
          have h₁ := (Perm.sameCycle_subtypePerm.1 hx').symm
          rw [show (Involutive.toPerm f hf x).1 = A.glue x.1 from
            hf₂ x ((hf₃ x).not.1 hx)] at h₁
          exact A.not_sameCycle_glue _ h₁
  have hi : ∀ d, G.IsInterior d ↔ A.glue (e d).1 ∉ A.outer := fun d => by
    rw [← hf₃]
    refine not_congr ?_
    rw [← e.injective.eq_iff, he₃]
    rfl
  refine ⟨G, fun d => (e d).1, Subtype.val_injective.comp e.injective, ?_, fun d => ?_, fun d => ?_,
    hi, fun d hd => ?_⟩
  · exact (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  · rw [he₁]
    rfl
  · rw [he₂]
    rfl
  · rw [he₃]
    exact hf₂ _ ((hi d).1 hd)

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}

/-- **A manifold is the darts of a cobordism** between the two surfaces outside. -/
theorem IsManifold.exists_hasDarts (hA : A.IsManifold) {out : D₁ ⊕ D₂ → X}
    (hinj : Injective out) (hr : Set.range out = A.outer)
    (hflip : ∀ y, A.flip (out y) = out (Sum.map N₁.flip N₂.flip y))
    (hstep : ∀ y, A.step (out (Sum.map (N₁.mirror.rot⁻¹ * N₁.mirror.flip) (N₂.rot⁻¹ * N₂.flip) y)) =
      out y) :
    ∃ (W : CombinatorialCobordism N₁ N₂) (κ : (Σ p, W.manifold.Dart p) → X),
      W.HasDarts A κ out := by
  obtain ⟨G, κ, h⟩ := exists_hasDarts_cellGluing hA.cells
  have hside : ∀ y, ∃ d : {d // ¬ G.IsInterior d}, κ d.1 = A.glue (out y) := fun y => by
    have hy : out y ∈ A.outer := hr ▸ ⟨y, rfl⟩
    obtain ⟨d, hd⟩ := h.exists_eq (A.glue_notMem _ hy)
    exact ⟨⟨d, by rwa [h.isInterior_iff, not_not, hd, A.glue_glue]⟩, hd⟩
  choose s hs using hside
  have hs' : Bijective s := by
    refine ⟨fun x y hxy => hinj (A.glue.injective (by rw [← hs, ← hs, hxy])), fun d => ?_⟩
    have hd := d.2
    rw [h.isInterior_iff, not_not, ← hr] at hd
    obtain ⟨y, hy⟩ := hd
    exact ⟨y, Subtype.ext (h.injective (by rw [hs, hy, A.glue_glue]))⟩
  have hss : ∀ y, (s (Sum.map (N₁.mirror.rot⁻¹ * N₁.mirror.flip) (N₂.rot⁻¹ * N₂.flip) y)).1 =
      G.step (s y).1 := fun y => h.injective (by
    rw [hs, h.step_apply, hs, ← A.step_glue_step, hstep])
  refine ⟨{
    manifold :=
      { toCellGluing := G
        twiceLinkEulerChar_eq := fun v => by
          obtain ⟨d, rfl⟩ := G.exists_vertexOf_eq v
          exact (h.isGenusZero_link_iff hA.eq_of_sameCycle hA.sameCycle d).1
            (hA.links.subtypePerm_of_closed _ _) }
    side := Equiv.ofBijective s hs'
    step_inl := fun d => hss (.inl d)
    step_inr := fun d => hss (.inr d)
    flip_class := fun y => ?_ }, κ, h.injective, h.range_eq, hr, h.flip_apply, h.step_apply,
    h.glue_apply, fun y => ?_, hflip⟩
  · obtain ⟨g, hg, hgr⟩ := h.exists_direction hA.eq_of_sameCycle
    have h₁ : g (κ (s (Sum.map N₁.flip N₂.flip y)).1) = g (out y) := by
      rw [hs, ← hflip, ← hgr, DartComplex.around, Perm.mul_apply, A.glue_glue, A.flip_flip]
    have h₂ : g (κ (G.flip (s y).1)) = g (out y) := by
      rw [h.flip_apply, hs, ← hgr (out y), DartComplex.around, Perm.mul_apply]
    exact Quot.eqvGen_exact ((hg _).symm.trans (h₁.trans (h₂.symm.trans (hg _))))
  · refine (congrArg A.glue (hs y)).trans (A.glue_glue _)

end DartComplex

end TuraevViro
