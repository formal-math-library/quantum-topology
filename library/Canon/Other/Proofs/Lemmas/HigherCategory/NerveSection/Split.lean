import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Join.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Splitting chains at their first object outside a full subcategory

A chain in a category is, in exactly one way, a chain of objects of a full subcategory over some
object outside it, followed by a degeneracy of a nondegenerate chain starting at that object: it is
the image of a chain of the join of the category of such objects over it with `[n]` which meets
every point of `[n]`.

## Main results

* `Canon.NerveSplit.exists_eq_glue`
* `Canon.NerveSplit.glue_unique`
-/

open CategoryTheory Opposite Simplicial
open scoped CategoryTheory.Join

namespace Canon.NerveSplit

variable {E : Type} [SmallCategory E] (P₀ : ObjectProperty E)

/-- The objects of the full subcategory over an object. -/
abbrev Prefix (a : E) : Type := CostructuredArrow P₀.ι a

/-- The objects over the first object of a chain, joined with the chain. -/
def glue {n : ℕ} (σ : ComposableArrows E n) : Prefix P₀ σ.left ⋆ Fin (n + 1) ⥤ E :=
  Join.mkFunctor (CostructuredArrow.proj _ _ ⋙ P₀.ι) σ
    { app := fun c ↦ c.1.hom ≫ σ.map (homOfLE (Fin.zero_le c.2))
      naturality := fun c c' f ↦ by
        show P₀.ι.map f.1.left ≫ c'.1.hom ≫ σ.map _ = (c.1.hom ≫ σ.map _) ≫ σ.map f.2
        rw [CostructuredArrow.w_assoc, Category.assoc, ← σ.map_comp]
        rfl }

instance faithful_glue {n : ℕ} (σ : ComposableArrows E n) : (glue P₀ σ).Faithful where
  map_injective {x y} f g h := by
    induction f using Join.homInduction with
    | left x y f =>
      obtain ⟨g, rfl⟩ := (Join.inclLeft (Prefix P₀ σ.left) (Fin (n + 1))).map_surjective g
      exact congrArg _ (CostructuredArrow.hom_ext _ _ (P₀.ι.map_injective h))
    | right x y f =>
      obtain ⟨g, rfl⟩ := (Join.inclRight (Prefix P₀ σ.left) (Fin (n + 1))).map_surjective g
      exact congrArg _ (Subsingleton.elim _ _)
    | edge c d => exact Subsingleton.elim (α := Join.left c ⟶ Join.right d) _ _

/-- A chain in a join which meets every point on the right. -/
def Covers {C : Type} [SmallCategory C] {n l : ℕ} (y : ComposableArrows (C ⋆ Fin (n + 1)) l) :
    Prop :=
  ∀ i, ∃ k, y.obj k = Join.right i

variable {P₀}

/-- In a chain of a join, an object after one on the right is on the right, further along. -/
theorem exists_eq_right {C : Type} [SmallCategory C] {n l : ℕ}
    (y : ComposableArrows (C ⋆ Fin (n + 1)) l) {i j : Fin (l + 1)} (h : i ≤ j) {r : Fin (n + 1)}
    (hi : y.obj i = Join.right r) : ∃ r', r ≤ r' ∧ y.obj j = Join.right r' := by
  have f := eqToHom hi.symm ≫ y.map (homOfLE h)
  cases hj : y.obj j with
  | left c => exact (Join.false_of_right_to_left (f ≫ eqToHom hj)).elim
  | right r' =>
    obtain ⟨g, -⟩ := (Join.inclRight C (Fin (n + 1))).map_surjective (f ≫ eqToHom hj)
    exact ⟨r', g.le, rfl⟩

/-- Every chain leaving the full subcategory is the glued image of a covering chain over a
nondegenerate chain starting outside it. -/
theorem exists_eq_glue {l : ℕ} (x : ComposableArrows E l) (hx : ∃ k, ¬P₀ (x.obj k)) :
    ∃ (n : ℕ) (σ : (nerve E).nonDegenerate n) (y : ComposableArrows
      (Prefix P₀ (σ.1 : ComposableArrows E n).left ⋆ Fin (n + 1)) l),
      n ≤ l ∧ ¬P₀ (σ.1 : ComposableArrows E n).left ∧ Covers y ∧
        y ⋙ glue P₀ (σ.1 : ComposableArrows E n) = x := by
  classical
  let a := Fin.find (fun k ↦ ¬P₀ (x.obj k)) hx
  have ha : ¬P₀ (x.obj a) := Fin.find_spec hx
  have hlt : ∀ k < a, P₀ (x.obj k) := fun k hk ↦ not_not.1 (Fin.find_min hx hk)
  let g : ⦋l - a⦌ ⟶ ⦋l⦌ := SimplexCategory.Hom.mk
    ⟨fun i : Fin (l - a + 1) ↦ (⟨a + i, by omega⟩ : Fin (l + 1)),
      fun i j h ↦ Fin.le_def.2 (Nat.add_le_add_left (Fin.le_def.1 h) _)⟩
  obtain ⟨n, f, hf, σ, hσ⟩ := (nerve E).exists_nonDegenerate ((nerve E).map g.op x)
  let S : ComposableArrows E n := σ.1
  let F : Fin (l - a + 1) →o Fin (n + 1) := f.toOrderHom
  let G : Fin (l - a + 1) →o Fin (l + 1) := g.toOrderHom
  have hobj : ∀ t, x.obj (G t) = S.obj (F t) := fun t ↦ Functor.congr_obj hσ t
  have hmap : ∀ {s t} (h : s ≤ t), x.map (homOfLE (G.monotone h)) =
      eqToHom (hobj s) ≫ S.map (homOfLE (F.monotone h)) ≫ eqToHom (hobj t).symm :=
    fun h ↦ Functor.congr_hom hσ (homOfLE h)
  have hF₀ : F 0 = 0 := by
    obtain ⟨t, ht⟩ := SimplexCategory.epi_iff_surjective.1 hf 0
    exact le_antisymm (ht ▸ F.monotone (Fin.zero_le t)) (Fin.zero_le _)
  have hG₀ : G 0 = a := Fin.ext (Nat.add_zero _)
  have hS₀ : x.obj a = S.left :=
    (congrArg x.obj hG₀.symm).trans ((hobj 0).trans (congrArg S.obj hF₀))
  let r : ∀ k : Fin (l + 1), a ≤ k → Fin (l - a + 1) := fun k hk ↦
    ⟨k - a, by have := Fin.le_def.1 hk; omega⟩
  have hr : ∀ k hk, G (r k hk) = k := fun k hk ↦
    Fin.ext (Nat.add_sub_cancel' (Fin.le_def.1 hk))
  let o : Fin (l + 1) → Prefix P₀ S.left ⋆ Fin (n + 1) := fun k ↦
    if h : k < a then .left (CostructuredArrow.mk (Y := (⟨x.obj k, hlt k h⟩ : P₀.FullSubcategory))
      (x.map (homOfLE h.le) ≫ eqToHom hS₀))
    else .right (F (r k (not_lt.1 h)))
  have ho : ∀ k, (glue P₀ S).obj (o k) = x.obj k := fun k ↦ by
    simp only [o]
    split_ifs with h
    · rfl
    · exact (hobj _).symm.trans (congrArg x.obj (hr _ (not_lt.1 h)))
  have reduce : ∀ {i j : Fin (l + 1)} (h : i ≤ j) {c c' : Prefix P₀ S.left ⋆ Fin (n + 1)}
      (ei : o i = c) (ej : o j = c') (ψ : c ⟶ c'),
      (glue P₀ S).map ψ = eqToHom ((congrArg (glue P₀ S).obj ei).symm.trans (ho i)) ≫
        x.map (homOfLE h) ≫ eqToHom ((ho j).symm.trans (congrArg (glue P₀ S).obj ej)) →
      ∃ φ : o i ⟶ o j,
        (glue P₀ S).map φ = eqToHom (ho i) ≫ x.map (homOfLE h) ≫ eqToHom (ho j).symm := by
    rintro i j h _ _ rfl rfl ψ hψ
    exact ⟨ψ, hψ⟩
  have lift : ∀ {i j : Fin (l + 1)} (h : i ≤ j), ∃ φ : o i ⟶ o j,
      (glue P₀ S).map φ = eqToHom (ho i) ≫ x.map (homOfLE h) ≫ eqToHom (ho j).symm := by
    intro i j h
    by_cases hj : j < a
    · have hi : i < a := h.trans_lt hj
      let u : (⟨x.obj i, hlt i hi⟩ : P₀.FullSubcategory) ⟶ ⟨x.obj j, hlt j hj⟩ :=
        ObjectProperty.homMk (x.map (homOfLE h))
      have hu : P₀.ι.map u ≫ x.map (homOfLE hj.le) ≫ eqToHom hS₀ =
          x.map (homOfLE hi.le) ≫ eqToHom hS₀ := by
        show x.map (homOfLE h) ≫ _ = _
        rw [← Category.assoc, ← x.map_comp]
        rfl
      refine reduce h (dif_pos hi) (dif_pos hj) ((Join.inclLeft _ _).map
        (CostructuredArrow.homMk (f' := CostructuredArrow.mk _) (f := CostructuredArrow.mk _)
          u hu)) ?_
      exact (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)
    · have hj' : a ≤ j := not_lt.1 hj
      by_cases hi : i < a
      · refine reduce h (dif_pos hi) (dif_neg hj) (Join.edge _ _) ?_
        show (x.map (homOfLE hi.le) ≫ eqToHom hS₀) ≫ S.map (homOfLE (Fin.zero_le (F (r j hj')))) =
          _
        have e : x.map (homOfLE h) = x.map (homOfLE hi.le) ≫ eqToHom (congrArg x.obj hG₀.symm) ≫
            x.map (homOfLE (G.monotone (Fin.zero_le (r j hj')))) ≫
              eqToHom (congrArg x.obj (hr j hj')) := by
          rw [← eqToHom_map x hG₀.symm, ← eqToHom_map x (hr j hj'), ← x.map_comp, ← x.map_comp,
            ← x.map_comp]
          rfl
        have e' : S.map (homOfLE (F.monotone (Fin.zero_le (r j hj')))) =
            eqToHom (congrArg S.obj hF₀) ≫ S.map (homOfLE (Fin.zero_le (F (r j hj')))) := by
          rw [← eqToHom_map S hF₀, ← S.map_comp]
          rfl
        rw [e, hmap (Fin.zero_le (r j hj')), e']
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
        exact (Category.id_comp _).symm.trans
          (congrArg _ (congrArg _ (congrArg _ (Category.comp_id _).symm)))
      · have hi' : a ≤ i := not_lt.1 hi
        have hle : r i hi' ≤ r j hj' := Fin.le_def.2 (Nat.sub_le_sub_right (Fin.le_def.1 h) _)
        refine reduce h (dif_neg hi) (dif_neg hj)
          ((Join.inclRight _ _).map (homOfLE (F.monotone hle))) ?_
        show S.map (homOfLE (F.monotone hle)) = _
        have e : x.map (homOfLE h) = eqToHom (congrArg x.obj (hr i hi').symm) ≫
            x.map (homOfLE (G.monotone hle)) ≫ eqToHom (congrArg x.obj (hr j hj')) := by
          rw [← eqToHom_map x (hr i hi').symm, ← eqToHom_map x (hr j hj'), ← x.map_comp,
            ← x.map_comp]
          rfl
        rw [e, hmap hle]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
        exact (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)
  choose φ hφ using @lift
  refine ⟨n, σ, { obj := o, map := fun {i j} h ↦ φ h.le, map_id := fun i ↦ ?_,
                  map_comp := fun {i j k} p q ↦ ?_ }, ?_, hS₀ ▸ ha, fun i ↦ ?_, ?_⟩
  · exact (glue P₀ S).map_injective (by rw [hφ]; simp)
  · exact (glue P₀ S).map_injective (by
      rw [Functor.map_comp, hφ, hφ, hφ]
      simp [← x.map_comp_assoc])
  · exact (SimplexCategory.len_le_of_epi f).trans (Nat.sub_le l a)
  · obtain ⟨t, ht⟩ := SimplexCategory.epi_iff_surjective.1 hf i
    have hk : a ≤ G t := Fin.le_def.2 (Nat.le_add_right _ _)
    refine ⟨G t, (dif_neg hk.not_gt).trans (congrArg Join.right ?_)⟩
    rw [← ht]
    exact congrArg _ (Fin.ext (Nat.add_sub_cancel_left _ _))
  · exact CategoryTheory.Functor.ext ho fun i j h ↦ hφ h.le

/-- Functors with the same objects whose composites with a faithful one agree are equal. -/
theorem eq_of_comp_faithful {A B C : Type*} [Category A] [Category B] [Category C] {G : B ⥤ C}
    [G.Faithful] {y y' : A ⥤ B} (hobj : ∀ k, y.obj k = y'.obj k) (h : y ⋙ G = y' ⋙ G) : y = y' :=
  CategoryTheory.Functor.ext hobj fun i j φ ↦ G.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h φ)

/-- A covering chain starts its right part at `0`, at its first object outside the full
subcategory. -/
theorem exists_first_right {l n : ℕ} {σ : ComposableArrows E n} (hσ : ¬P₀ σ.left)
    {y : ComposableArrows (Prefix P₀ σ.left ⋆ Fin (n + 1)) l} (hy : Covers y) :
    ∃ a, y.obj a = Join.right 0 ∧ ¬P₀ ((glue P₀ σ).obj (y.obj a)) ∧
      ∀ k < a, P₀ ((glue P₀ σ).obj (y.obj k)) := by
  classical
  have hex : ∃ k, ∃ r, y.obj k = Join.right r := ⟨_, 0, (hy 0).choose_spec⟩
  let a := Fin.find (fun k ↦ ∃ r, y.obj k = Join.right r) hex
  have ha : ∃ r, y.obj a = Join.right r := Fin.find_spec hex
  obtain ⟨r, hr⟩ := ha
  obtain ⟨k₀, hk₀⟩ := hy 0
  obtain ⟨r', hr', e⟩ := exists_eq_right y (not_lt.1 fun h ↦ Fin.find_min hex h ⟨0, hk₀⟩) hr
  obtain rfl : r' = 0 := Join.right.inj (e.symm.trans hk₀)
  obtain rfl : r = 0 := le_antisymm hr' (Fin.zero_le _)
  refine ⟨a, hr, ?_, fun k hk ↦ ?_⟩
  · rw [hr]
    exact hσ
  · cases hk' : y.obj k with
    | left c => exact c.left.2
    | right r => exact absurd ⟨r, hk'⟩ (Fin.find_min hex hk)

/-- From a place on the right a chain of a join goes on along a chain of indices, which is epi
when the chain covers and the place is the first on the right. -/
theorem exists_suffix {l n : ℕ} {σ : ComposableArrows E n}
    {y : ComposableArrows (Prefix P₀ σ.left ⋆ Fin (n + 1)) l} {a : Fin (l + 1)} {r₀ : Fin (n + 1)}
    (ha : y.obj a = Join.right r₀)
    (g : ⦋l - a⦌ ⟶ ⦋l⦌) (hg : ∀ t, (g.toOrderHom t : ℕ) = a + (t : ℕ)) :
    ∃ f : ⦋l - a⦌ ⟶ ⦋n⦌, (∀ t, y.obj (g.toOrderHom t) = Join.right (f.toOrderHom t)) ∧
      (nerve E).map g.op (y ⋙ glue P₀ σ) = (nerve E).map f.op σ ∧
      (Covers y → (∀ k < a, ∀ r, y.obj k ≠ Join.right r) → Epi f) := by
  choose r hr hyr using fun t : Fin (l - a + 1) ↦ exists_eq_right y
    (Fin.le_def.2 ((Nat.le_add_right (a : ℕ) t).trans_eq (hg t).symm) : a ≤ g.toOrderHom t) ha
  let f : ⦋l - a⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨r, fun s t h ↦ by
    obtain ⟨r', hr', e⟩ := exists_eq_right y (g.toOrderHom.monotone h) (hyr s)
    exact hr'.trans_eq (Join.right.inj (e.symm.trans (hyr t)))⟩
  refine ⟨f, hyr, ?_, fun hy hlt ↦ SimplexCategory.epi_iff_surjective.2 fun i ↦ ?_⟩
  swap
  · obtain ⟨k, hk⟩ := hy i
    have hak : a ≤ k := not_lt.1 fun h ↦ hlt k h i hk
    refine ⟨⟨k - a, Nat.lt_succ_of_le (Nat.sub_le_sub_right (Nat.le_of_lt_succ k.2) _)⟩, ?_⟩
    refine Join.right.inj ((hyr _).symm.trans ((congrArg y.obj (Fin.ext ?_)).trans hk))
    exact (hg _).trans (Nat.add_sub_cancel' (Fin.le_def.1 hak))
  · have e : g.toOrderHom.monotone.functor ⋙ y = f.toOrderHom.monotone.functor ⋙
        Join.inclRight (Prefix P₀ σ.left) (Fin (n + 1)) := by
      refine CategoryTheory.Functor.ext hyr fun s t φ ↦ ?_
      have : Subsingleton (Join.right (C := Prefix P₀ σ.left) (r s) ⟶ Join.right (r t)) :=
        ⟨fun p q ↦ congrArg ULift.up (Subsingleton.elim (α := r s ⟶ r t) p.down q.down)⟩
      refine (cancel_epi (eqToHom (hyr s).symm)).1 ((cancel_mono (eqToHom (hyr t))).1 ?_)
      exact Subsingleton.elim _ _
    exact congrArg (· ⋙ glue P₀ σ) e

/-- A covering chain and the chain on the right are determined by the glued chain. -/
theorem glue_unique {l n n' : ℕ} (σ : (nerve E).nonDegenerate n)
    (σ' : (nerve E).nonDegenerate n') (hσ : ¬P₀ (σ.1 : ComposableArrows E n).left)
    (hσ' : ¬P₀ (σ'.1 : ComposableArrows E n').left)
    {y : ComposableArrows (Prefix P₀ (σ.1 : ComposableArrows E n).left ⋆ Fin (n + 1)) l}
    {y' : ComposableArrows (Prefix P₀ (σ'.1 : ComposableArrows E n').left ⋆ Fin (n' + 1)) l}
    (hy : Covers y) (hy' : Covers y')
    (h : y ⋙ glue P₀ (σ.1 : ComposableArrows E n) =
      y' ⋙ glue P₀ (σ'.1 : ComposableArrows E n')) :
    (⟨⟨n, σ⟩, y⟩ : Σ (t : Σ k, (nerve E).nonDegenerate k), ComposableArrows
      (Prefix P₀ (t.2.1 : ComposableArrows E t.1).left ⋆ Fin (t.1 + 1)) l) = ⟨⟨n', σ'⟩, y'⟩ := by
  obtain ⟨a, ha, hna, hlt⟩ := exists_first_right hσ hy
  obtain ⟨a', ha', hna', hlt'⟩ := exists_first_right hσ' hy'
  have hx : ∀ k, (glue P₀ (σ.1 : ComposableArrows E n)).obj (y.obj k) =
      (glue P₀ (σ'.1 : ComposableArrows E n')).obj (y'.obj k) := fun k ↦ Functor.congr_obj h k
  obtain rfl : a = a' := le_antisymm (not_lt.1 fun hh ↦ hna' (hx a' ▸ hlt a' hh))
    (not_lt.1 fun hh ↦ hna (hx a ▸ hlt' a hh))
  have hr : ∀ k < a, ∀ r, y.obj k ≠ Join.right r := fun k hk r e ↦ by
    obtain ⟨r', hr', e'⟩ := exists_eq_right y hk.le e
    obtain rfl : r' = 0 := Join.right.inj (e'.symm.trans ha)
    obtain rfl : r = 0 := le_antisymm hr' (Fin.zero_le _)
    exact hna (by have := hlt k hk; rw [e] at this; rwa [ha])
  have hr' : ∀ k < a, ∀ r, y'.obj k ≠ Join.right r := fun k hk r e ↦ by
    obtain ⟨r', hr', e'⟩ := exists_eq_right y' hk.le e
    obtain rfl : r' = 0 := Join.right.inj (e'.symm.trans ha')
    obtain rfl : r = 0 := le_antisymm hr' (Fin.zero_le _)
    exact hna' (by have := hlt' k hk; rw [e] at this; rwa [ha'])
  let g : ⦋l - a⦌ ⟶ ⦋l⦌ := SimplexCategory.Hom.mk
    ⟨fun i : Fin (l - a + 1) ↦ (⟨a + i, by omega⟩ : Fin (l + 1)),
      fun i j h ↦ Fin.le_def.2 (Nat.add_le_add_left (Fin.le_def.1 h) _)⟩
  obtain ⟨f, hyf, ef, hf⟩ := exists_suffix ha g fun _ ↦ rfl
  obtain ⟨f', hyf', ef', hf'⟩ := exists_suffix ha' g fun _ ↦ rfl
  have := hf hy hr
  have := hf' hy' hr'
  have e : (nerve E).map f.op σ.1 = (nerve E).map f'.op σ'.1 :=
    ef.symm.trans ((congrArg ((nerve E).map g.op) h).trans ef')
  obtain rfl := (nerve E).unique_nonDegenerate_dim _ f σ rfl f' σ' e
  obtain rfl := (nerve E).unique_nonDegenerate_simplex _ f σ rfl f' σ' e
  obtain rfl := (nerve E).unique_nonDegenerate_map _ f σ rfl f' σ e
  have := faithful_glue P₀ (σ.1 : ComposableArrows E n)
  refine congrArg (Sigma.mk _) (eq_of_comp_faithful
    (G := glue P₀ (σ.1 : ComposableArrows E n)) (fun k ↦ ?_) h)
  by_cases hk : k < a
  · cases hc : y.obj k with
    | right r => exact absurd hc (hr k hk r)
    | left c =>
      cases hc' : y'.obj k with
      | right r => exact absurd hc' (hr' k hk r)
      | left c' =>
        have hleft : c.left.obj = c'.left.obj := by
          have := hx k
          rwa [hc, hc'] at this
        refine congrArg Join.left (CostructuredArrow.obj_ext _ _
          (ObjectProperty.FullSubcategory.ext hleft) ?_)
        have hhom := Functor.congr_hom h (homOfLE hk.le)
        have edge_eq : ∀ (z : ComposableArrows
            (Prefix P₀ (σ.1 : ComposableArrows E n).left ⋆ Fin (n + 1)) l) (d) (hd : z.obj k =
              Join.left d) (hz : z.obj a = Join.right 0),
            (glue P₀ (σ.1 : ComposableArrows E n)).map (z.map (homOfLE hk.le)) =
              eqToHom (congrArg _ hd) ≫ d.hom ≫ eqToHom (congrArg _ hz).symm := by
          intro z d hd hz
          have : z.map (homOfLE hk.le) = eqToHom hd ≫ Join.edge d 0 ≫ eqToHom hz.symm := by
            refine (cancel_epi (eqToHom hd.symm)).1 ((cancel_mono (eqToHom hz)).1 ?_)
            exact Subsingleton.elim (α := Join.left d ⟶ Join.right 0) _ _
          rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
          refine congrArg (eqToHom _ ≫ ·) (congrArg (· ≫ eqToHom _) ?_)
          exact (congrArg (d.hom ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id
              _)
        rw [Functor.comp_map, Functor.comp_map, edge_eq y c hc ha, edge_eq y' c' hc' ha'] at hhom
        have key : ∀ {A B B' C D : E} (p : A = B) (p' : A = B') (q : C = D) (q' : C = D)
            (u : B ⟶ C) (u' : B' ⟶ C), eqToHom p ≫ u ≫ eqToHom q = eqToHom p' ≫ u' ≫ eqToHom q' →
              eqToHom (p.symm.trans p') ≫ u' = u := by
          rintro A B B' C D rfl rfl rfl q' u u' e
          simpa using e.symm
        rw [eqToHom_map]
        refine key (congrArg _ hc) ((hx k).trans (congrArg _ hc')) _
          ((congrArg _ ha').symm.trans (hx a).symm) _ _ (hhom.trans ?_)
        simp only [Category.assoc]
        erw [eqToHom_trans_assoc, Category.assoc, eqToHom_trans]
  · have hk' : a ≤ k := not_lt.1 hk
    let t : Fin (l - a + 1) := ⟨k - a, by have := Fin.le_def.1 hk'; omega⟩
    have ht : g.toOrderHom t = k := Fin.ext (Nat.add_sub_cancel' (Fin.le_def.1 hk'))
    rw [← ht]
    exact (hyf t).trans (hyf' t).symm

end Canon.NerveSplit
