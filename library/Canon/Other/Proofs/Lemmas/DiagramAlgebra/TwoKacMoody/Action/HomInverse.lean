import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Inverting comparisons seen through functors

Let a family of linear functors reflect isomorphisms jointly. If after each functor the comparison
of index `n` at an object is bijective on the morphisms out of every object, some entries invert
the comparison. Conversely an inverse makes each of these maps bijective.

## Main statements

* `Canon.TwoKacMoody.Action.exists_isInverse_of_map_bijective`: entries of an inverse exist.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v w v' w' z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} (A : Action k D I) {E : Type v'} [Category.{w'} E] [Preadditive E] [Linear k E]
  (Φ : D ⥤ E) (n : ℤ) (i : I) (M : D) (T : E)

/-- The comparison of index `n` on the morphisms out of `T` after the functor `Φ`. -/
def comparisonMap :
    (T ⟶ Φ.obj ((A.G (pos i)).obj ((A.G (neg i)).obj M))) × (Fin (-n).toNat → (T ⟶ Φ.obj M)) →ₗ[k]
      (T ⟶ Φ.obj ((A.G (neg i)).obj ((A.G (pos i)).obj M))) × (Fin n.toNat → (T ⟶ Φ.obj M)) :=
  (Linear.rightComp k T (Φ.map (A.sigma i i M)) ∘ₗ LinearMap.fst k _ _ +
      ∑ m : Fin (-n).toNat, Linear.rightComp k T (Φ.map (A.dottedUnit i m M)) ∘ₗ
        LinearMap.proj m ∘ₗ LinearMap.snd k _ _).prod
    (LinearMap.pi fun m : Fin n.toNat =>
      Linear.rightComp k T (Φ.map (A.dottedCounit i m M)) ∘ₗ LinearMap.fst k _ _)

lemma comparisonMap_apply (f : T ⟶ Φ.obj ((A.G (pos i)).obj ((A.G (neg i)).obj M)))
    (t : Fin (-n).toNat → (T ⟶ Φ.obj M)) :
    A.comparisonMap Φ n i M T (f, t) =
      (f ≫ Φ.map (A.sigma i i M) + ∑ m, t m ≫ Φ.map (A.dottedUnit i m M),
        fun m : Fin n.toNat => f ≫ Φ.map (A.dottedCounit i m M)) := by
  simp [comparisonMap]
  rfl

omit [Preadditive D] [Linear k D] [Linear k E] in
/-- Entries that invert the maps `σ`, `c` and `d` make `(f, t) ↦ (f σ + Σ t d, f c)` bijective. -/
theorem bijective_of_inverse {P Q R : E} (T : E) {a b : ℕ} {σ : P ⟶ Q} {w : Q ⟶ P}
    {c : ℕ → (P ⟶ R)} {d : ℕ → (R ⟶ Q)} {cup : ℕ → (R ⟶ P)} {cap : ℕ → (Q ⟶ R)}
    (hom_inv : σ ≫ w + ∑ m ∈ Finset.range b, c m ≫ cup m = 𝟙 P)
    (inv_hom : w ≫ σ + ∑ m ∈ Finset.range a, cap m ≫ d m = 𝟙 Q)
    (w_c : ∀ m < b, w ≫ c m = 0) (cup_σ : ∀ m < b, cup m ≫ σ = 0)
    (cup_c : ∀ m l, m < b → l < b → cup m ≫ c l = if m = l then 𝟙 R else 0)
    (d_w : ∀ m < a, d m ≫ w = 0) (σ_cap : ∀ m < a, σ ≫ cap m = 0)
    (d_cap : ∀ m l, m < a → l < a → d m ≫ cap l = if m = l then 𝟙 R else 0) :
    Function.Bijective fun p : (T ⟶ P) × (Fin a → (T ⟶ R)) =>
      (p.1 ≫ σ + ∑ m : Fin a, p.2 m ≫ d m, fun m : Fin b => p.1 ≫ c m) := by
  simp only [Finset.sum_range] at hom_inv inv_hom
  refine Function.bijective_iff_has_inverse.2
    ⟨fun q => (q.1 ≫ w + ∑ m : Fin b, q.2 m ≫ cup m, fun m => q.1 ≫ cap m),
      fun p => Prod.ext ?_ (funext fun l => ?_), fun q => Prod.ext ?_ (funext fun l => ?_)⟩
  · simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc,
      fun m : Fin a => d_w m m.2, comp_zero, Finset.sum_const_zero, add_zero,
      ← Preadditive.comp_sum, ← Preadditive.comp_add, hom_inv, Category.comp_id]
  · simp [Preadditive.sum_comp, σ_cap l l.2, fun m : Fin a => d_cap m l m.2 l.2, Fin.val_inj,
      comp_ite]
  · simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc,
      fun m : Fin b => cup_σ m m.2, comp_zero, Finset.sum_const_zero, add_zero,
      ← Preadditive.comp_sum, ← Preadditive.comp_add, inv_hom, Category.comp_id]
  · simp [Preadditive.sum_comp, w_c l l.2, fun m : Fin b => cup_c m l m.2 l.2, Fin.val_inj,
      comp_ite]

variable {A n i M}

/-- An inverse makes the comparison bijective after every linear functor. -/
theorem IsInverse.bijective_comparisonMap [Φ.Additive] {e : A.Entries i M}
    (h : IsInverse n e) : Function.Bijective (A.comparisonMap Φ n i M T) := by
  rw [show ⇑(A.comparisonMap Φ n i M T) = _ from
    funext fun p => comparisonMap_apply A Φ n i M T p.1 p.2]
  refine bijective_of_inverse T (w := Φ.map e.crossInv)
    (c := fun m => Φ.map (A.dottedCounit i m M)) (d := fun m => Φ.map (A.dottedUnit i m M))
    (cup := fun m => Φ.map (e.cupInv m)) (cap := fun m => Φ.map (e.capInv m))
    ?_ ?_ (fun m hm => ?_) (fun m hm => ?_) (fun m l hm hl => ?_) (fun m hm => ?_)
    (fun m hm => ?_) fun m l hm hl => ?_
  · simpa using congrArg Φ.map h.hom_inv
  · simpa using congrArg Φ.map h.inv_hom
  · simpa using congrArg Φ.map (h.crossInv_counit m (by omega))
  · simpa using congrArg Φ.map (h.cupInv_sigma m (by omega))
  · simpa [apply_ite Φ.map] using congrArg Φ.map (h.cupInv_counit m l (by omega) (by omega))
  · simpa using congrArg Φ.map (h.unit_crossInv m (by omega))
  · simpa using congrArg Φ.map (h.sigma_capInv m (by omega))
  · simpa [apply_ite Φ.map] using congrArg Φ.map (h.unit_capInv m l (by omega) (by omega))

section matrix

variable [HasFiniteBiproducts D] [HasBinaryBiproducts D] {P Q M : D} {a b : ℕ} (σ : P ⟶ Q)
  (c : Fin b → (P ⟶ M)) (d : Fin a → (M ⟶ Q))

/-- The comparison as one morphism between biproducts. -/
def matrixMap : (P ⊞ ⨁ fun _ : Fin a => M) ⟶ (Q ⊞ ⨁ fun _ : Fin b => M) :=
  biprod.lift (biprod.desc σ (biproduct.desc d)) (biprod.desc (biproduct.lift c) 0)

/-- Precomposed by a block, the comparison morphism. -/
lemma inl_matrixMap :
    biprod.inl ≫ matrixMap σ c d = σ ≫ biprod.inl + biproduct.lift c ≫ biprod.inr := by
  ext <;> simp [matrixMap]

lemma inr_matrixMap (m : Fin a) :
    biproduct.ι (fun _ : Fin a => M) m ≫ biprod.inr ≫ matrixMap σ c d = d m ≫ biprod.inl := by
  ext <;> simp [matrixMap]

lemma matrixMap_fst : matrixMap σ c d ≫ biprod.fst = biprod.fst ≫ σ +
    ∑ m, biprod.snd ≫ biproduct.π (fun _ : Fin a => M) m ≫ d m := by
  ext <;> simp [matrixMap, biproduct.desc_eq, Preadditive.comp_sum]

lemma matrixMap_snd (m : Fin b) :
    matrixMap σ c d ≫ biprod.snd ≫ biproduct.π (fun _ : Fin b => M) m = biprod.fst ≫ c m := by
  ext <;> simp [matrixMap]

/-- An invertible comparison morphism has inverse entries. -/
lemma exists_inverse_of_isIso (hab : a = 0 ∨ b = 0) [IsIso (matrixMap σ c d)] :
    ∃ (w : Q ⟶ P) (cup : Fin b → (M ⟶ P)) (cap : Fin a → (Q ⟶ M)),
      σ ≫ w + ∑ m, c m ≫ cup m = 𝟙 P ∧ w ≫ σ + ∑ m, cap m ≫ d m = 𝟙 Q ∧
      (∀ m, w ≫ c m = 0) ∧ (∀ m, cup m ≫ σ = 0) ∧
      (∀ m l, cup m ≫ c l = if m = l then 𝟙 M else 0) ∧
      (∀ m, d m ≫ w = 0) ∧ (∀ m, σ ≫ cap m = 0) ∧
      ∀ m l, d m ≫ cap l = if m = l then 𝟙 M else 0 := by
  classical
  set ρ := matrixMap σ c d
  have h₁ : σ ≫ biprod.inl ≫ inv ρ + biproduct.lift c ≫ biprod.inr ≫ inv ρ = biprod.inl := by
    rw [← Category.assoc, ← Category.assoc (biproduct.lift c), ← Preadditive.add_comp,
      IsIso.comp_inv_eq, inl_matrixMap]
  have h₂ : ∀ m, d m ≫ biprod.inl ≫ inv ρ =
      biproduct.ι (fun _ : Fin a => M) m ≫ biprod.inr := fun m => by
    rw [← Category.assoc, IsIso.comp_inv_eq, Category.assoc, inr_matrixMap]
  have h₃ : inv ρ ≫ ρ ≫ biprod.fst = biprod.fst := IsIso.inv_hom_id_assoc _ _
  have h₄ : ∀ m, inv ρ ≫ ρ ≫ biprod.snd ≫ biproduct.π (fun _ : Fin b => M) m =
      biprod.snd ≫ biproduct.π (fun _ : Fin b => M) m := fun m => IsIso.inv_hom_id_assoc _ _
  have hf : ρ ≫ biprod.fst = _ := matrixMap_fst σ c d
  have hs : ∀ m, ρ ≫ biprod.snd ≫ biproduct.π (fun _ : Fin b => M) m = biprod.fst ≫ c m :=
    matrixMap_snd σ c d
  simp only [hf, Preadditive.comp_add, Preadditive.comp_sum] at h₃
  simp only [hs] at h₄
  refine ⟨biprod.inl ≫ inv ρ ≫ biprod.fst,
    fun m => biproduct.ι (fun _ : Fin b => M) m ≫ biprod.inr ≫ inv ρ ≫ biprod.fst,
    fun m => biprod.inl ≫ inv ρ ≫ biprod.snd ≫ biproduct.π (fun _ : Fin a => M) m,
    ?_, ?_, fun m => ?_, fun m => ?_, fun m l => ?_, fun m => ?_, fun m => ?_, fun m l => ?_⟩
  · simpa [biproduct.lift_eq, Preadditive.sum_comp] using congrArg (· ≫ biprod.fst) h₁
  · simpa [Preadditive.comp_sum] using congrArg (biprod.inl ≫ ·) h₃
  · simpa using congrArg (biprod.inl ≫ ·) (h₄ m)
  · rcases hab with rfl | rfl
    · simpa using congrArg (fun x => biproduct.ι (fun _ : Fin b => M) m ≫ biprod.inr ≫ x) h₃
    · exact m.elim0
  · simpa [biproduct.ι_π, dite_eq_ite] using
      congrArg (fun x => biproduct.ι (fun _ : Fin b => M) m ≫ biprod.inr ≫ x) (h₄ l)
  · simpa using congrArg (· ≫ biprod.fst) (h₂ m)
  · rcases hab with rfl | rfl
    · exact m.elim0
    · simpa [biproduct.lift_eq, Preadditive.sum_comp] using
        congrArg (· ≫ biprod.snd ≫ biproduct.π (fun _ : Fin a => M) m) h₁
  · simpa [biproduct.ι_π, dite_eq_ite] using
      congrArg (· ≫ biprod.snd ≫ biproduct.π (fun _ : Fin a => M) l) (h₂ m)

/-- A functor under which the comparison is bijective out of each object inverts it. -/
lemma isIso_map_matrixMap (F : D ⥤ E) [F.Additive]
    (h : ∀ T : E, Function.Bijective fun p : (T ⟶ F.obj P) × (Fin a → (T ⟶ F.obj M)) =>
      (p.1 ≫ F.map σ + ∑ m, p.2 m ≫ F.map (d m), fun m => p.1 ≫ F.map (c m))) :
    IsIso (F.map (matrixMap σ c d)) := by
  classical
  let enc : ∀ T, (T ⟶ F.obj (P ⊞ ⨁ fun _ : Fin a => M)) →
      (T ⟶ F.obj P) × (Fin a → (T ⟶ F.obj M)) := fun T w =>
    (w ≫ F.map biprod.fst, fun m => w ≫ F.map (biprod.snd ≫ biproduct.π _ m))
  let dec : ∀ T, (T ⟶ F.obj (Q ⊞ ⨁ fun _ : Fin b => M)) →
      (T ⟶ F.obj Q) × (Fin b → (T ⟶ F.obj M)) := fun T w =>
    (w ≫ F.map biprod.fst, fun m => w ≫ F.map (biprod.snd ≫ biproduct.π _ m))
  have inj : ∀ {R : D} {e : ℕ} (T : E) (w w' : T ⟶ F.obj (R ⊞ ⨁ fun _ : Fin e => M)),
      w ≫ F.map biprod.fst = w' ≫ F.map biprod.fst →
      (∀ m, w ≫ F.map (biprod.snd ≫ biproduct.π _ m) =
        w' ≫ F.map (biprod.snd ≫ biproduct.π _ m)) → w = w' := by
    intro R e T w w' e₁ e₂
    rw [← Category.comp_id w, ← Category.comp_id w', ← F.map_id, ← biprod.total,
      ← Category.id_comp (biprod.inr : (⨁ fun _ : Fin e => M) ⟶ _), ← biproduct.total]
    simp only [F.map_comp] at e₂
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, F.map_add, F.map_sum, F.map_comp,
      Preadditive.comp_add, Category.assoc, reassoc_of% e₁, fun m => reassoc_of% (e₂ m)]
  have comm : ∀ T (w : T ⟶ F.obj (P ⊞ ⨁ fun _ : Fin a => M)),
      dec T (w ≫ F.map (matrixMap σ c d)) =
      ((enc T w).1 ≫ F.map σ + ∑ m, (enc T w).2 m ≫ F.map (d m),
        fun m => (enc T w).1 ≫ F.map (c m)) := by
    intro T w
    refine Prod.ext ?_ (funext fun m => ?_)
    · simp only [dec, enc]
      rw [Category.assoc, ← F.map_comp, matrixMap_fst, F.map_add, F.map_sum, Preadditive.comp_add,
        Preadditive.comp_sum]
      simp only [F.map_comp, Category.assoc]
    · simp only [dec, enc]
      rw [Category.assoc, ← F.map_comp, matrixMap_snd, F.map_comp, ← Category.assoc]
  have bij : ∀ T, Function.Bijective
      fun w : T ⟶ F.obj (P ⊞ ⨁ fun _ : Fin a => M) => w ≫ F.map (matrixMap σ c d) := by
    intro T
    refine ⟨fun w w' e => ?_, fun z => ?_⟩
    · have e' := (h T).injective ((comm T w).symm.trans ((congrArg (dec T) e).trans (comm T w')))
      exact inj T w w' (congrArg Prod.fst e') (congrFun (congrArg Prod.snd e'))
    · obtain ⟨p, hp⟩ := (h T).surjective (dec T z)
      refine ⟨p.1 ≫ F.map biprod.inl +
        ∑ m, p.2 m ≫ F.map (biproduct.ι (fun _ : Fin a => M) m ≫ biprod.inr), ?_⟩
      have he : enc T (p.1 ≫ F.map biprod.inl +
          ∑ m, p.2 m ≫ F.map (biproduct.ι (fun _ : Fin a => M) m ≫ biprod.inr)) = p := by
        refine Prod.ext ?_ (funext fun m => ?_)
        · simp only [enc, Preadditive.add_comp, Preadditive.sum_comp, Category.assoc,
            ← F.map_comp, biprod.inl_fst, biprod.inr_fst, comp_zero, F.map_zero, F.map_id,
            Finset.sum_const_zero, add_zero, Category.comp_id]
        · simp only [enc, Preadditive.add_comp, Preadditive.sum_comp, Category.assoc,
            ← F.map_comp, biprod.inl_snd_assoc, biprod.inr_snd_assoc, zero_comp, comp_zero,
            F.map_zero, biproduct.ι_π, dite_eq_ite, eqToHom_refl, apply_ite F.map, F.map_id,
            comp_ite, Category.comp_id, zero_add, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have e' : dec T ((p.1 ≫ F.map biprod.inl + ∑ m, p.2 m ≫
          F.map (biproduct.ι (fun _ : Fin a => M) m ≫ biprod.inr)) ≫
          F.map (matrixMap σ c d)) = dec T z := (comm T _).trans (by rw [he]; exact hp)
      exact inj T _ z (congrArg Prod.fst e') (congrFun (congrArg Prod.snd e'))
  obtain ⟨g, hg⟩ := (bij _).surjective (𝟙 _)
  exact ⟨g, (bij _).injective (by
    show (F.map _ ≫ g) ≫ F.map _ = 𝟙 _ ≫ F.map _
    rw [Category.assoc, show g ≫ F.map _ = 𝟙 _ from hg, Category.comp_id, Category.id_comp]), hg⟩

end matrix

variable {J : Type*} {E' : J → Type v'} [∀ j, Category.{w'} (E' j)] [∀ j, Preadditive (E' j)]
  [∀ j, Linear k (E' j)] (Ψ : ∀ j, D ⥤ E' j) [∀ j, (Ψ j).Additive]

/-- If functors that jointly reflect isomorphisms see a bijective comparison, it has an inverse. -/
theorem exists_isInverse_of_map_bijective [HasFiniteBiproducts D]
    (hΨ : ∀ {P Q : D} (f : P ⟶ Q), (∀ j, IsIso ((Ψ j).map f)) → IsIso f)
    (h : ∀ j T, Function.Bijective (A.comparisonMap (Ψ j) n i M T)) :
    ∃ e : A.Entries i M, IsInverse n e := by
  classical
  have : HasBinaryBiproducts D := hasBinaryBiproducts_of_finite_biproducts D
  let c : Fin n.toNat → _ := fun m => A.dottedCounit i m M
  let d : Fin (-n).toNat → _ := fun m => A.dottedUnit i m M
  have : IsIso (matrixMap (A.sigma i i M) c d) := hΨ _ fun j => isIso_map_matrixMap _ c d (Ψ j)
    fun T => by
      simpa only [show ⇑(A.comparisonMap (Ψ j) n i M T) = _ from
        funext fun p => comparisonMap_apply A (Ψ j) n i M T p.1 p.2] using h j T
  obtain ⟨w, cup, cap, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    exists_inverse_of_isIso (A.sigma i i M) c d (by omega)
  refine ⟨⟨w, fun m => if hm : m < n.toNat then cup ⟨m, hm⟩ else 0,
    fun m => if hm : m < (-n).toNat then cap ⟨m, hm⟩ else 0⟩, ?_, ?_, fun m hm => ?_,
    fun m hm => ?_, fun m l hm hl => ?_, fun m hm => ?_, fun m hm => ?_, fun m l hm hl => ?_,
    fun m hm => dif_neg (by omega), fun m hm => dif_neg (by omega)⟩
  · rw [Finset.sum_range]
    simpa only [Fin.is_lt, dite_true, Fin.eta] using h₁
  · rw [Finset.sum_range]
    simpa only [Fin.is_lt, dite_true, Fin.eta] using h₂
  · exact h₃ ⟨m, by omega⟩
  · simp only [dif_pos (show m < n.toNat by omega)]
    exact h₄ _
  · simp only [dif_pos (show m < n.toNat by omega)]
    exact (h₅ ⟨m, by omega⟩ ⟨l, by omega⟩).trans (if_congr Fin.ext_iff rfl rfl)
  · exact h₆ ⟨m, by omega⟩
  · simp only [dif_pos (show m < (-n).toNat by omega)]
    exact h₇ _
  · simp only [dif_pos (show l < (-n).toNat by omega)]
    exact (h₈ ⟨m, by omega⟩ ⟨l, by omega⟩).trans (if_congr Fin.ext_iff rfl rfl)

end Canon.TwoKacMoody.Action

end
