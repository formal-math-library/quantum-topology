/-
Idempotents in the corners of a loop that is joined to a strand.
-/
import Canon.Lemmas.StringNet.CouponAt

/-!
# Idempotents in the corners of a loop joined to a strand

For a coloured graph with loops around the vertices, one of them joined to the strand across a
dart `d₀` by an endomorphism `θ`, this file moves idempotents of the colours of the loops
between the corners of the loops, without passing the place where the loop is joined to the
strand.

## Main results

* `StringNet.couponMk_slide_endo`: endomorphisms of the colours of the loops slide through the
  edges, past endomorphisms of the legs that commute with them.
* `StringNet.couponMk_idempotent_collapse`: an idempotent in all corners of the loop around a
  vertex `p` is the idempotent in the corner before `d₀` only.
* `StringNet.couponMk_absorb`: an endomorphism in the corner before `d₀` is its dual in front
  of `θ`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Mix

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An endomorphism of a leg with loops, carried to the leg with loops of mixed colours when
the two colours of every loop agree, is intertwined with itself by the morphisms towards the
first colours, if it commutes with them. -/
theorem mixed_endo_intertwine₁ (β : Bool) {P S L : C} (p : P ⟶ P) (s : S ⟶ S)
    (Θ : ((Pᘁ : C) ⊗ L) ⊗ S ⟶ ((Pᘁ : C) ⊗ L) ⊗ S)
    (hΘ : Θ ≫ ((pᘁ ▷ L) ⊗ₘ s) = ((pᘁ ▷ L) ⊗ₘ s) ≫ Θ) :
    ((((mixIn₁ β (𝟙 P))ᘁ ▷ L) ⊗ₘ mixOut₁ β (𝟙 S)) ≫ Θ ≫
          (((mixOut₁ β (𝟙 P))ᘁ ▷ L) ⊗ₘ mixIn₁ β (𝟙 S))) ≫
        (((mixIn₁ β p)ᘁ ▷ L) ⊗ₘ mixOut₁ β s) =
      (((mixIn₁ β p)ᘁ ▷ L) ⊗ₘ mixOut₁ β s) ≫ Θ := by
  cases β
  · simpa [mixIn₁, mixOut₁] using hΘ
  · simp [mixIn₁, mixOut₁]

/-- An endomorphism of a leg with loops, carried to the leg with loops of mixed colours when
the two colours of every loop agree, is intertwined with itself by the morphisms towards the
second colours, if it commutes with them. -/
theorem mixed_endo_intertwine₂ (β : Bool) {P S L : C} (p : P ⟶ P) (s : S ⟶ S)
    (Θ : ((Pᘁ : C) ⊗ L) ⊗ S ⟶ ((Pᘁ : C) ⊗ L) ⊗ S)
    (hΘ : Θ ≫ ((pᘁ ▷ L) ⊗ₘ s) = ((pᘁ ▷ L) ⊗ₘ s) ≫ Θ) :
    ((((mixIn₁ β (𝟙 P))ᘁ ▷ L) ⊗ₘ mixOut₁ β (𝟙 S)) ≫ Θ ≫
          (((mixOut₁ β (𝟙 P))ᘁ ▷ L) ⊗ₘ mixIn₁ β (𝟙 S))) ≫
        (((mixIn₂ β p)ᘁ ▷ L) ⊗ₘ mixOut₂ β s) =
      (((mixIn₂ β p)ᘁ ▷ L) ⊗ₘ mixOut₂ β s) ≫ Θ := by
  cases β
  · simp [mixIn₁, mixOut₁, mixIn₂, mixOut₂]
  · simpa [mixIn₁, mixOut₁, mixIn₂, mixOut₂] using hΘ

end Mix

section Collapse

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- **Endomorphisms of the colours of the loops slide through the edges, past endomorphisms of
the legs that commute with them**: `StringNet.cornerLoops_slide_endo` for a graph in which the
leg `d` with the loops next to it passes through an endomorphism `Θ d` that commutes with the
endomorphisms `u` of the loops where they cross the edge of `d`. -/
theorem couponMk_slide_endo (a : V → C) (u : ∀ v, D → (a v ⟶ a v))
    (m : ∀ d : D, a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)))
    (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f)
    (Θ : ∀ d : D, ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))
    (hΘ : ∀ d, Θ d ≫ (((u (M.vert d) d)ᘁ ▷ leg M o X d) ⊗ₘ
          u (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) =
        (((u (M.vert d) d)ᘁ ▷ leg M o X d) ⊗ₘ
          u (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d)) ≫ Θ d) :
    couponMk k o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        ((bif o.1 ((M.rot⁻¹ * M.flip) d) then 𝟙 _
            else u (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d)) ≫ m d ≫
          (bif o.1 d then 𝟙 _ else u (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d))) ▷ _) X ψ Θ =
      couponMk k o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        ((bif o.1 ((M.rot⁻¹ * M.flip) d)
            then u (M.vert ((M.rot⁻¹ * M.flip) d)) ((M.rot⁻¹ * M.flip) d) else 𝟙 _) ≫ m d ≫
          (bif o.1 d then u (M.vert ((M.rot⁻¹ * M.flip) d)) (M.flip d) else 𝟙 _)) ▷ _)
        X ψ Θ := by
  have key := couponMk_slide (k := k) o base (a := a) (b := a) u u
    (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫ m d ▷ _ ≫
      (mixIn₁ (o.1 d) (𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))) ⊗ₘ
        (mixOut₁ (o.1 ((M.rot⁻¹ * M.flip) d)) (𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))))ᘁ)) X ψ
    (fun d => (((mixIn₁ (o.1 d) (𝟙 (a (M.vert d))))ᘁ ▷ leg M o X d) ⊗ₘ
        mixOut₁ (o.1 d) (𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d))))) ≫ Θ d ≫
      (((mixOut₁ (o.1 d) (𝟙 (a (M.vert d))))ᘁ ▷ leg M o X d) ⊗ₘ
        mixIn₁ (o.1 d) (𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d))))))
    Θ Θ (fun d => mixed_endo_intertwine₁ (o.1 d) _ _ (Θ d) (hΘ d))
    (fun d => mixed_endo_intertwine₂ (o.1 d) _ _ (Θ d) (hΘ d))
  simp only [Category.assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate,
    mixIn₁_comp_mixOut₁, mixIn₁_comp_mixOut₂, mixIn₂_comp_mixOut₁, Category.id_comp,
    Category.comp_id, coevaluation_comp_whiskerRight_comp_tensorHom] at key
  exact key

/-- An idempotent in the corners of the loops spreads to the next corner around the vertex,
past the place where a loop is joined to a strand: if the corners at the darts of a set `R`
carry the idempotents `ε`, and `c` is in `R`, the corner at the next dart `rot c` at the same
vertex may carry the idempotent as well, when `rot c` is not the dart `d₀` at which the loop is
joined to the strand. -/
theorem couponMk_idempotent_insert [DecidableEq D] (a : V → C) (ε : ∀ v, a v ⟶ a v)
    (hε : ∀ v, ε v ≫ ε v = ε v) (R : Finset D) (c : D) (hc : c ∈ R) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (d₀ : D) (hcd : M.rot c ≠ d₀)
    (θ : (a (M.vert d₀))ᘁ ⊗ leg M o X d₀ ⟶ (a (M.vert d₀))ᘁ ⊗ leg M o X d₀) :
    couponMk k o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d ∈ R then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _)
        X ψ (couponAt o a X d₀ θ) =
      couponMk k o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d ∈ insert (M.rot c) R then ε (M.vert ((M.rot⁻¹ * M.flip) d))
          else 𝟙 _) ▷ _) X ψ (couponAt o a X d₀ θ) := by
  have hΘ : ∀ d, couponAt o a X d₀ θ d ≫
      (((if d = M.rot c then ε (M.vert d) else 𝟙 (a (M.vert d)))ᘁ ▷ leg M o X d) ⊗ₘ
        (if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _)) =
      (((if d = M.rot c then ε (M.vert d) else 𝟙 (a (M.vert d)))ᘁ ▷ leg M o X d) ⊗ₘ
        (if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _)) ≫
        couponAt o a X d₀ θ d := by
    intro d
    by_cases hd : d = d₀
    · subst hd
      rw [couponAt_self, if_neg (Ne.symm hcd), rightAdjointMate_id, id_whiskerRight,
        id_tensorHom, whisker_exchange]
    · rw [couponAt_of_ne o a X hd, Category.id_comp, Category.comp_id]
  have key := couponMk_slide_endo (k := k) o base a
    (fun v x => if x = M.rot c then ε v else 𝟙 (a v))
    (fun d => if (M.rot⁻¹ * M.flip) d ∈ R then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _)
    X ψ (couponAt o a X d₀ θ) hΘ
  have hflip : ∀ d, M.flip d = M.rot c → (M.rot⁻¹ * M.flip) d = c := fun d hd => by
    rw [Equiv.Perm.mul_apply, hd]
    exact Equiv.Perm.inv_eq_iff_eq.2 rfl
  have ho : ∀ d, M.flip d = M.rot c → o.1 d = !o.1 (M.rot c) := fun d hd => by
    rw [← hd, o.2, Bool.not_not]
  have hins : ∀ d : D, (if (M.rot⁻¹ * M.flip) d = M.rot c
        then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ≫
      (if (M.rot⁻¹ * M.flip) d ∈ R then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ≫ 𝟙 _ =
      if (M.rot⁻¹ * M.flip) d ∈ insert (M.rot c) R then ε (M.vert ((M.rot⁻¹ * M.flip) d))
        else 𝟙 _ := fun d => by
    by_cases h1 : (M.rot⁻¹ * M.flip) d = M.rot c
    · rw [if_pos h1, if_pos (Finset.mem_insert.2 (Or.inl h1)), Category.comp_id]
      by_cases h2 : (M.rot⁻¹ * M.flip) d ∈ R
      · rw [if_pos h2, hε]
      · rw [if_neg h2, Category.comp_id]
    · rw [if_neg h1, Category.id_comp, Category.comp_id]
      by_cases h2 : (M.rot⁻¹ * M.flip) d ∈ R
      · rw [if_pos h2, if_pos (Finset.mem_insert_of_mem h2)]
      · rw [if_neg h2, if_neg fun h => (Finset.mem_insert.1 h).elim h1 h2]
  have hsame : ∀ d : D, 𝟙 _ ≫
      (if (M.rot⁻¹ * M.flip) d ∈ R then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ≫
      (if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) =
      if (M.rot⁻¹ * M.flip) d ∈ R then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _ := fun d => by
    by_cases h1 : M.flip d = M.rot c
    · have h2 : (M.rot⁻¹ * M.flip) d ∈ R := by rw [hflip d h1]; exact hc
      rw [if_pos h1, if_pos h2, Category.id_comp, hε]
    · rw [if_neg h1, Category.id_comp, Category.comp_id]
  cases hs : o.1 (M.rot c)
  · have hL : ∀ d : D, (bif o.1 ((M.rot⁻¹ * M.flip) d) then 𝟙 _
          else if (M.rot⁻¹ * M.flip) d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d))
            else 𝟙 _) =
        if (M.rot⁻¹ * M.flip) d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _ :=
      fun d => cond_ite_of_imp_false _ _ _ _ fun h => by rw [h, hs]
    have hL' : ∀ d : D, (bif o.1 d then 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          else if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) = 𝟙 _ :=
      fun d => cond_ite_of_imp_true' _ _ _ _ fun h => by rw [ho d h, hs]; rfl
    have hR : ∀ d : D, (bif o.1 ((M.rot⁻¹ * M.flip) d)
          then if (M.rot⁻¹ * M.flip) d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d))
            else 𝟙 _
          else 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))) = 𝟙 _ :=
      fun d => cond_ite_of_imp_false' _ _ _ _ fun h => by rw [h, hs]
    have hR' : ∀ d : D, (bif o.1 d
          then if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _
          else 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))) =
        if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _ :=
      fun d => cond_ite_of_imp_true _ _ _ _ fun h => by rw [ho d h, hs]; rfl
    simp only [hL, hL', hR, hR', hins, hsame] at key
    exact key.symm
  · have hL : ∀ d : D, (bif o.1 ((M.rot⁻¹ * M.flip) d) then 𝟙 _
          else if (M.rot⁻¹ * M.flip) d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d))
            else 𝟙 _) = 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d))) :=
      fun d => cond_ite_of_imp_true' _ _ _ _ fun h => by rw [h, hs]
    have hL' : ∀ d : D, (bif o.1 d then 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))
          else if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) =
        if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _ :=
      fun d => cond_ite_of_imp_false _ _ _ _ fun h => by rw [ho d h, hs]; rfl
    have hR : ∀ d : D, (bif o.1 ((M.rot⁻¹ * M.flip) d)
          then if (M.rot⁻¹ * M.flip) d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d))
            else 𝟙 _
          else 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))) =
        if (M.rot⁻¹ * M.flip) d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _ :=
      fun d => cond_ite_of_imp_true _ _ _ _ fun h => by rw [h, hs]
    have hR' : ∀ d : D, (bif o.1 d
          then if M.flip d = M.rot c then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _
          else 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d)))) = 𝟙 _ :=
      fun d => cond_ite_of_imp_false' _ _ _ _ fun h => by rw [ho d h, hs]; rfl
    simp only [hL, hL', hR, hR', hins, hsame] at key
    exact key

/-- **An idempotent in all corners of the loop around a vertex `p` is the idempotent in the
corner before the dart `d₀` only**, for a loop joined at `d₀` to the strand across `d₀`: the
graphs with the idempotents `ε` in all corners, where `ε v` is the identity for `v ≠ p`, and
with `ε` in the corner before the dart `d₀` at `p` only, have the same class. -/
theorem couponMk_idempotent_collapse [DecidableEq D] (a : V → C) (ε : ∀ v, a v ⟶ a v)
    (hε : ∀ v, ε v ≫ ε v = ε v) (p : V) (hp : ∀ v, v ≠ p → ε v = 𝟙 (a v)) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (d₀ : D) (hd₀ : M.vert d₀ = p)
    (θ : (a (M.vert d₀))ᘁ ⊗ leg M o X d₀ ⟶ (a (M.vert d₀))ᘁ ⊗ leg M o X d₀) :
    couponMk k o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        ε (M.vert ((M.rot⁻¹ * M.flip) d)) ▷ _) X ψ (couponAt o a X d₀ θ) =
      couponMk k o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d = d₀ then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _)
        X ψ (couponAt o a X d₀ θ) := by
  have hind : ∀ n : ℕ,
      couponMk k o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d ∈ (Finset.range (n + 1)).image (fun i => (M.rot ^ i) d₀)
          then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _) X ψ (couponAt o a X d₀ θ) =
      couponMk k o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d = d₀ then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _)
        X ψ (couponAt o a X d₀ θ) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.image_singleton, pow_zero,
        Equiv.Perm.coe_one, id_eq, Finset.mem_singleton]
    | succ n ih =>
      rw [← ih, Finset.range_add_one (n := n + 1), Finset.image_insert, pow_succ',
        Equiv.Perm.mul_apply]
      by_cases hcd : M.rot ((M.rot ^ n) d₀) = d₀
      · rw [Finset.insert_eq_of_mem]
        rw [hcd]
        exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos n), rfl⟩
      · exact (couponMk_idempotent_insert o base a ε hε _ ((M.rot ^ n) d₀)
          (Finset.mem_image.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), rfl⟩) X ψ d₀ hcd
          θ).symm
  rw [← hind (orderOf M.rot)]
  congr 1
  funext d
  by_cases h : (M.rot⁻¹ * M.flip) d ∈
      (Finset.range (orderOf M.rot + 1)).image (fun i => (M.rot ^ i) d₀)
  · rw [if_pos h]
  · rw [if_neg h, hp _ fun hv => h ?_]
    have hsc : M.rot.SameCycle d₀ ((M.rot⁻¹ * M.flip) d) :=
      (M.vert_eq_iff _ _).1 (hd₀.trans hv.symm)
    obtain ⟨i, hi, hie⟩ := hsc.exists_pow_eq'
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_lt hi), hie⟩

/-- **An endomorphism in the corner before the dart `d₀` is its dual in front of the
endomorphism that joins the loop to the strand across `d₀`.** -/
theorem couponMk_absorb [DecidableEq D] (a : V → C) (ε : ∀ v, a v ⟶ a v) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (d₀ : D)
    (θ : (a (M.vert d₀))ᘁ ⊗ leg M o X d₀ ⟶ (a (M.vert d₀))ᘁ ⊗ leg M o X d₀) :
    couponMk k o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (if (M.rot⁻¹ * M.flip) d = d₀ then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _)
        X ψ (couponAt o a X d₀ θ) =
      couponMk k o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ
        (couponAt o a X d₀ ((ε (M.vert d₀))ᘁ ▷ leg M o X d₀ ≫ θ)) := by
  have hn0 : ∀ f : F, Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) ≠ 0 := fun f =>
    (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)).ne'
  -- the endomorphism of the loop at the dart `j`: `ε` at `d₀`, the identity elsewhere
  let e : ∀ j : D, a (M.vert j) ⟶ a (M.vert j) := fun j =>
    if j = d₀ then ε (M.vert j) else 𝟙 _
  have hκ : (fun d : D => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
      (if (M.rot⁻¹ * M.flip) d = d₀ then ε (M.vert ((M.rot⁻¹ * M.flip) d)) else 𝟙 _) ▷ _) =
      fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
        (𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ (e ((M.rot⁻¹ * M.flip) d))ᘁ) :=
    funext fun d => by rw [id_tensorHom, coevaluation_comp_rightAdjointMate]
  have hΘ : (fun j : D => (((e j)ᘁ ▷ leg M o X j) ⊗ₘ
      𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) j)))) ≫ couponAt o a X d₀ θ j) =
      couponAt o a X d₀ ((ε (M.vert d₀))ᘁ ▷ leg M o X d₀ ≫ θ) := by
    funext j
    by_cases hj : j = d₀
    · subst hj
      rw [couponAt_self, couponAt_self, tensorHom_id, ← comp_whiskerRight]
      simp only [e, if_pos]
    · rw [couponAt_of_ne o a X hj, couponAt_of_ne o a X hj, Category.comp_id]
      simp only [e, if_neg hj, rightAdjointMate_id, id_whiskerRight, id_tensorHom_id]
  have hdress : ∀ f : F, cornerDress o base a (fun d =>
        η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫
          (𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) d))) ⊗ₘ (e ((M.rot⁻¹ * M.flip) d))ᘁ)) X f (ψ f) =
      cornerDress o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f (ψ f) ≫
        listMap (fun j => ((e j)ᘁ ▷ leg M o X j) ⊗ₘ 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) j))))
          (walk M (base f)) := fun f =>
    (dressWord_natural_strand_closing (A := leg M o X) (⇑(M.rot⁻¹ * M.flip))
      (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) (fun j => (e j)ᘁ)
      (fun j => 𝟙 (a (M.vert ((M.rot⁻¹ * M.flip) j)))) (hn0 f) (base f) (e (base f)) _ _ _ _
      (pivotalCoevaluation_dinatural _)
      (closing_cast_dinatural (X := fun d => a (M.vert d)) (Y := fun d => a (M.vert d)) e
        Function.iterate_minimalPeriod _ _) (ψ f)).symm
  dsimp only [couponMk]
  congr 1
  funext f
  rw [hκ, hdress, ← hΘ, listMap_comp]
  simp only [Category.assoc]

end Collapse

end StringNet
