import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Semisimplification

/-!
# Idempotents that split a quotient of the Temperley–Lieb category

Idempotents with scalar corners, without maps between different ones, none of them negligible,
through which every identity factors up to negligible morphisms, split every category obtained
from the idempotent completion by a full linear functor that kills exactly the negligible
morphisms and through whose image every identity factors.
-/

noncomputable section

universe u

namespace Canon.TL

open CategoryTheory CategoryTheory.Idempotents

variable {K : Type u} [Field K] {δ : K} {ι : Type*} {d : ι → ℕ}

variable (f : ∀ j, TemperleyLieb δ (d j)) (hf : ∀ j, IsIdempotentElem (f j))

/-- A family of idempotents with scalar corners that is orthogonal, not negligible and spans the
identities up to negligible morphisms. -/
structure IsSplittingIdempotents : Prop where
  orth : ∀ i j, i ≠ j → ∀ x : TLCat.of δ (d i) ⟶ TLCat.of δ (d j),
    (f i).asHom ≫ x ≫ (f j).asHom = 0
  scalar : ∀ i (x : TLCat.of δ (d i) ⟶ TLCat.of δ (d i)),
    ∃ c : K, (f i).asHom ≫ x ≫ (f i).asHom = c • (f i).asHom
  not_negligible : ∀ i, ¬IsNegligible (f i).asHom
  id_mem_span : ∀ n : ℕ, 𝟙 (TLCat.of δ n) ∈
    Submodule.span K {x | ∃ (j : ι) (v : TLCat.of δ n ⟶ TLCat.of δ (d j))
      (u : TLCat.of δ (d j) ⟶ TLCat.of δ n), x = v ≫ (f j).asHom ≫ u} ⊔
    Submodule.span K {x | IsNegligible x}

variable {f}

/-- Linear combinations of negligible morphisms are negligible. -/
theorem isNegligible_of_mem_span {X Y : TLCat δ} {x : X ⟶ Y}
    (hx : x ∈ Submodule.span K {x : X ⟶ Y | IsNegligible x}) : IsNegligible x := by
  induction hx using Submodule.span_induction with
  | mem x h => exact h
  | zero => exact .zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul r x _ hx => exact hx.smul r

/-- An endomorphism through an object whose identity factors through a family does so too. -/
theorem comp_mem_span {D : Type*} [Category* D] [Preadditive D] [Linear K D] {s : ι → D}
    {X P : D} (i : P ⟶ X) (r : X ⟶ P)
    (hX : 𝟙 X ∈ Submodule.span K {f | ∃ a, ∃ u : X ⟶ s a, ∃ v : s a ⟶ X, u ≫ v = f}) :
    i ≫ r ∈ Submodule.span K {f | ∃ a, ∃ u : P ⟶ s a, ∃ v : s a ⟶ P, u ≫ v = f} := by
  have h : ∀ g ∈ Submodule.span K {f | ∃ a, ∃ u : X ⟶ s a, ∃ v : s a ⟶ X, u ≫ v = f},
      i ≫ g ≫ r ∈ Submodule.span K {f | ∃ a, ∃ u : P ⟶ s a, ∃ v : s a ⟶ P, u ≫ v = f} := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨a, u, v, rfl⟩ := h
      exact Submodule.subset_span ⟨a, i ≫ u, v ≫ r, by simp⟩
    | zero => simp
    | add g g' _ _ hg hg' => simpa using add_mem hg hg'
    | smul c g _ hg => simpa using Submodule.smul_mem _ c hg
  simpa using h _ hX

/-- Idempotents splitting the Temperley–Lieb category up to negligible morphisms give a splitting
family in a category under the idempotent completion. -/
theorem IsSplittingIdempotents.isSplittingFamily_map (h : IsSplittingIdempotents f)
    {D : Type*} [Category* D] [Preadditive D] [Linear K D] (G : Karoubi (TLCat δ) ⥤ D)
    [G.Additive] [G.Linear K] [G.Full]
    (hG : ∀ {P Q : Karoubi (TLCat δ)} (g : P ⟶ Q), G.map g = 0 ↔ IsNegligible g.f)
    (hobj : ∀ Y : D, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ)
      (i : ∀ a, Y ⟶ G.obj ((toKaroubi (TLCat δ)).obj (TLCat.of δ (n a))))
      (r : ∀ a, G.obj ((toKaroubi (TLCat δ)).obj (TLCat.of δ (n a))) ⟶ Y),
      ∑ a, i a ≫ r a = 𝟙 Y) :
    IsSplittingFamily K fun j => G.obj (idempotentObj (f j) (hf j)) where
  eq_zero a b hab φ := by
    obtain ⟨g, rfl⟩ := G.map_surjective φ
    refine (hG g).2 ?_
    rw [← g.comm]
    exact (h.orth a b hab g.f).symm ▸ .zero
  exists_smul a φ := by
    obtain ⟨g, rfl⟩ := G.map_surjective φ
    obtain ⟨c, hc⟩ := h.scalar a g.f
    refine ⟨c, ?_⟩
    rw [← G.map_id, ← G.map_smul]
    exact congrArg G.map (Karoubi.hom_ext _ _ (g.comm.symm.trans hc))
  id_ne_zero a h0 := by
    rw [← G.map_id, hG] at h0
    exact h.not_negligible a h0
  id_mem_span Y := by
    obtain ⟨J, _, m, i, r, hir⟩ := hobj Y
    rw [← hir]
    refine Submodule.sum_mem _ fun a _ => comp_mem_span (i a) (r a) ?_
    generalize m a = n
    let N : Submodule K ((toKaroubi (TLCat δ)).obj (TLCat.of δ n) ⟶
        (toKaroubi (TLCat δ)).obj (TLCat.of δ n)) :=
      Submodule.span K {g | IsNegligible g.f}
    refine id_mem_span_map G _ N (fun g hg => ?_) ?_
    · induction hg using Submodule.span_induction with
      | mem g h => exact (hG g).2 h
      | zero => exact G.map_zero _ _
      | add x y _ _ hx hy => rw [G.map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [G.map_smul, hx, smul_zero]
    · let L : (TLCat.of δ n ⟶ TLCat.of δ n) →ₗ[K]
          ((toKaroubi (TLCat δ)).obj (TLCat.of δ n) ⟶ (toKaroubi (TLCat δ)).obj (TLCat.of δ n)) :=
        { toFun := (toKaroubi (TLCat δ)).map
          map_add' := fun x y => (toKaroubi (TLCat δ)).map_add
          map_smul' := fun c x => Karoubi.hom_ext _ _ rfl }
      have := Submodule.mem_map_of_mem (f := L) (h.id_mem_span n)
      rw [Submodule.map_sup, Submodule.map_span, Submodule.map_span,
        show L (𝟙 _) = 𝟙 _ from (toKaroubi (TLCat δ)).map_id _] at this
      refine SetLike.le_def.1 (sup_le_sup (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)) this
      · rintro _ ⟨_, ⟨j, v, u, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨j,
          ⟨v ≫ (f j).asHom, ?_⟩, ⟨(f j).asHom ≫ u, ?_⟩, Karoubi.hom_ext _ _ ?_⟩
        · show 𝟙 _ ≫ (v ≫ (f j).asHom) ≫ (f j).asHom = _
          rw [Category.id_comp, Category.assoc]
          exact congrArg (v ≫ ·) (hf j)
        · show (f j).asHom ≫ ((f j).asHom ≫ u) ≫ 𝟙 _ = _
          rw [Category.comp_id, ← Category.assoc]
          exact congrArg (· ≫ u) (hf j)
        · show (v ≫ (f j).asHom) ≫ (f j).asHom ≫ u = v ≫ (f j).asHom ≫ u
          rw [Category.assoc, ← Category.assoc (f j).asHom]
          exact congrArg (v ≫ · ≫ u) (hf j)
      · rintro _ ⟨x, hx, rfl⟩
        exact Submodule.subset_span hx

end Canon.TL

end
