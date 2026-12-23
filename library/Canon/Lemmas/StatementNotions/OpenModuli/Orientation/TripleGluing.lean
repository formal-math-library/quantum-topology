/-
The exact sequence of a triple for spaces that consist of two pieces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairLaws

/-!
# The triple of a glued pair

If the pair `(Z, C)` is glued from `(X, A)` and `(Y, B)`, and `W` is the union of `C` and the image
of `Y`, then the pieces have the cochains of `(Z, W)` and `(W, C)`.

## Main statements

* `StatementNotions.OpenModuli.IsPairGluing.isShortExact_triple`
-/

open Set Topology Function DetCohomology

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Complexes

variable {M₀ M₁ N₀ N₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] {d : M₀ →ₗ[ℤ] M₁} {d' : N₀ →ₗ[ℤ] N₁} {φ : Square d d'}

/-- A bijective map of complexes has an inverse. -/
theorem exists_inverse_of_bijective (h₀ : Bijective φ.φ₀) (h₁ : Bijective φ.φ₁) :
    ∃ χ : Square d' d, φ.comp χ = Square.id d ∧ χ.comp φ = Square.id d' := by
  let e₀ := LinearEquiv.ofBijective φ.φ₀ h₀
  let e₁ := LinearEquiv.ofBijective φ.φ₁ h₁
  refine ⟨⟨e₀.symm, e₁.symm, fun n => h₁.1 ?_⟩, square_ext' e₀.symm_apply_apply e₁.symm_apply_apply,
    square_ext' e₀.apply_symm_apply e₁.apply_symm_apply⟩
  exact (φ.comm _).symm.trans ((congrArg d' (e₀.apply_symm_apply n)).trans
    (e₁.apply_symm_apply _).symm)

theorem isQuis_of_bijective (h₀ : Bijective φ.φ₀) (h₁ : Bijective φ.φ₁) : φ.IsQuis := by
  obtain ⟨χ, h, h'⟩ := exists_inverse_of_bijective h₀ h₁
  exact isQuis_of_inverse h h'

theorem nonempty_res_of_bijective (h₀ : Bijective φ.φ₀) (h₁ : Bijective φ.φ₁) (a : Res d') :
    Nonempty (Res d) := by
  obtain ⟨χ, h, h'⟩ := exists_inverse_of_bijective h₀ h₁
  exact ⟨a.push (isQuis_of_inverse h' h)⟩

end Complexes

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z} {i : C(X, Z)} {j : C(Y, Z)}

/-- The second piece as a part of the union of its image with `C`. -/
def toUnion (C : Set Z) (j : C(Y, Z)) : C(Y, ↥(C ∪ range j)) :=
  ⟨fun y => ⟨j y, .inr ⟨y, rfl⟩⟩, j.continuous.subtype_mk _⟩

/-- The cochains of the first two terms of a triple. -/
abbrev tripleLeft (C : Set Z) (j : C(Y, Z)) :
    Square (relCoboundary (C ∪ range j)) (relCoboundary C) :=
  relRestrict (.id Z) fun _ hz => .inl hz

/-- The cochains of the last two terms of a triple. -/
abbrev tripleRight (C : Set Z) (j : C(Y, Z)) :
    Square (relCoboundary C) (relCoboundary (Subtype.val ⁻¹' C : Set ↥(C ∪ range j))) :=
  relRestrict ((ContinuousMap.id Z).restrict (C ∪ range j)) (mapsTo_preimage _ _)

/-- The cochains of a triple form a short exact sequence if every cochain of the last pair extends to
the whole space. -/
theorem isShortExact_triple_of_surjective (h₀ : Surjective (tripleRight C j).φ₀)
    (h₁ : Surjective (tripleRight C j).φ₁) : IsShortExact (tripleLeft C j) (tripleRight C j) where
  injective₀ m n hmn := Subtype.ext (congrArg Subtype.val hmn :)
  injective₁ c e hce := Subtype.ext (congrArg Subtype.val hce :)
  surjective₀ := h₀
  surjective₁ := h₁
  exact₀ F := by
    refine ⟨fun hF => ⟨⟨F.1, fun z hz => congrFun (congrArg Subtype.val hF) ⟨z, hz⟩⟩, rfl⟩, ?_⟩
    rintro ⟨G, rfl⟩
    exact Subtype.ext (funext fun z => G.2 z z.2)
  exact₁ c := by
    refine ⟨fun hc => ⟨⟨c.1, c.2.trans, c.2.homotopic, fun p hp => ?_⟩, rfl⟩, ?_⟩
    · exact congrFun (congrFun (congrFun (congrArg Subtype.val hc) _) _) (p.subtypeMk hp)
    · rintro ⟨e, rfl⟩
      exact Subtype.ext (funext fun x => funext fun y => funext fun p =>
        e.2.eq_zero _ fun t => (p t).2)

namespace IsPairGluing

theorem mapsTo_left (h : IsPairGluing A B C i j) : MapsTo i A (C ∪ range j) :=
  fun x => (h.mem_left x).1

theorem mapsTo_toUnion (h : IsPairGluing A B C i j) :
    MapsTo (toUnion C j) B (Subtype.val ⁻¹' C) := fun y => (h.mem_right y).1

theorem isOpen_union (h : IsPairGluing A B C i j) : IsOpen (C ∪ range j) :=
  h.isOpen.union h.right.isOpen_range

theorem isOpenEmbedding_toUnion (h : IsPairGluing A B C i j) : IsOpenEmbedding (toUnion C j) :=
  .of_comp _ h.isOpen_union.isOpenEmbedding_subtypeVal h.right

/-- A cocycle that vanishes on `C` and on the image of `Y` vanishes on their union. -/
theorem eq_zero_of_union (h : IsPairGluing A B C i j) (c : relCocycles C)
    (hc : ∀ {x y} (p : Path x y), c.1 _ _ (p.map j.continuous) = 0) {x y : Z} (p : Path x y)
    (hp : ∀ t, p t ∈ C ∪ range j) : c.1 _ _ p = 0 := by
  refine c.2.eq_zero_of_cover h.isOpen h.right.isOpen_range subset_rfl (fun q _ hq => ?_) p hp
  rcases hq with hq | hq
  · exact c.2.eq_zero q hq
  · rw [h.eq_map_right c.1 q hq, hc]

theorem bijective_left₀ (h : IsPairGluing A B C i j) :
    Bijective (relRestrict i h.mapsTo_left).φ₀ := by
  refine ⟨fun m n hmn => Subtype.ext (funext fun z => ?_), fun m =>
    ⟨⟨(h.extension.φ₀ m).1, ?_⟩, Subtype.ext (funext fun x => h.extension_apply m x)⟩⟩
  · rcases h.mem_range z with ⟨x, rfl⟩ | hz
    · exact congrFun (congrArg Subtype.val hmn) x
    · exact (m.2 z (.inr hz)).trans (n.2 z (.inr hz)).symm
  · rintro z (hz | ⟨y, rfl⟩)
    · exact (h.extension.φ₀ m).2 z hz
    · exact h.extend_apply_right m y

theorem bijective_left₁ (h : IsPairGluing A B C i j) :
    Bijective (relRestrict i h.mapsTo_left).φ₁ := by
  refine ⟨fun c e hce => relCocycles_ext h.left h.right h.mem_range (fun p => ?_) fun p => ?_,
    fun c => ⟨⟨(h.extension.φ₁ c).1, (h.extension.φ₁ c).2.trans, (h.extension.φ₁ c).2.homotopic,
      h.eq_zero_of_union _ (h.extension_map_right c)⟩, Subtype.ext (funext fun x => funext fun y =>
        funext fun p => h.extension_map c p)⟩⟩
  · exact congrFun (congrFun (congrFun (congrArg Subtype.val hce) _) _) p
  · exact (c.2.eq_zero _ fun t => .inr ⟨p t, rfl⟩).trans
      (e.2.eq_zero _ fun t => .inr ⟨p t, rfl⟩).symm

theorem injective_right₀ (h : IsPairGluing A B C i j) :
    Injective (relRestrict (toUnion C j) h.mapsTo_toUnion).φ₀ := by
  refine fun m n hmn => Subtype.ext (funext fun z => ?_)
  obtain ⟨z, hz | ⟨y, rfl⟩⟩ := z
  · exact (m.2 _ hz).trans (n.2 _ hz).symm
  · exact congrFun (congrArg Subtype.val hmn) y

theorem injective_right₁ (h : IsPairGluing A B C i j) :
    Injective (relRestrict (toUnion C j) h.mapsTo_toUnion).φ₁ := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => Subtype.ext (funext fun x => funext fun y =>
    funext fun p => ?_)
  refine c.2.eq_zero_of_cover (h.isOpen.preimage continuous_subtype_val)
    h.isOpenEmbedding_toUnion.isOpen_range (B := univ) (fun z _ => ?_) (fun q _ hq => ?_) p
    fun _ => trivial
  · exact z.2.imp_right fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩
  · rcases hq with hq | hq
    · exact c.2.eq_zero q hq
    · let r := liftPath h.isOpenEmbedding_toUnion q hq
      refine (VanKampen.congr_of_forall_eq c.1 _ (r.map (toUnion C j).continuous)
        fun t => (apply_liftPath h.isOpenEmbedding_toUnion q hq t).symm).trans ?_
      exact congrFun (congrFun (congrFun (congrArg Subtype.val hc) _) _) r

theorem bijective_right₀ (h : IsPairGluing A B C i j) :
    Bijective (relRestrict (toUnion C j) h.mapsTo_toUnion).φ₀ :=
  ⟨h.injective_right₀, fun m => (h.isShortExact.surjective₀ m).imp'
    (tripleRight C j).φ₀ fun _ hf => hf⟩

theorem bijective_right₁ (h : IsPairGluing A B C i j) :
    Bijective (relRestrict (toUnion C j) h.mapsTo_toUnion).φ₁ :=
  ⟨h.injective_right₁, fun c => (h.isShortExact.surjective₁ c).imp'
    (tripleRight C j).φ₁ fun _ hf => hf⟩

/-- The cochains of the triple of a glued pair form a short exact sequence. -/
theorem isShortExact_triple (h : IsPairGluing A B C i j) :
    IsShortExact (tripleLeft C j) (tripleRight C j) :=
  isShortExact_triple_of_surjective
    (fun _ => (h.isShortExact.surjective₀ _).imp fun _ hf => h.injective_right₀ hf)
    fun _ => (h.isShortExact.surjective₁ _).imp fun _ hf => h.injective_right₁ hf

end IsPairGluing

end StatementNotions.OpenModuli
