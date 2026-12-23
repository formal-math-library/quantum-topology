import Canon.Lemmas.MainEquivalence.CompactValues.ComparedValues
import Canon.Lemmas.MainEquivalence.DegreeParts.InvariantSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.MonoidalPowers

/-!
# Telescopes of products with moving labels

Let `Ψ : 𝒟 ⥤ 𝒞` be a monoidal functor and `ι : Ψ J ⟶ C`.  For local systems on a curve the objects
of `𝒟` are labels at a point of the curve, and `C` is the integral over the curve of a label that
moves.  The functors `K ↦ Ψ K ⊗ C ^ n` are joined by the permutations of the factors and by the maps
`Ψ (K ⊗ J) ⊗ C ^ n ⟶ Ψ K ⊗ C ^ (n + 1)`, which move a label.

Two homological functors that agree on these products, with these maps, agree on the telescopes of
their sums of invariants.

## Main definitions

* `SatakeTheory.MainEquivalence.labelProducts`: products of labels with powers.
* `SatakeTheory.MainEquivalence.moveLabel`, `SatakeTheory.MainEquivalence.moveLabels`: labels that move.
* `SatakeTheory.MainEquivalence.AgreeOnProducts`: functors that agree on the products.
* `SatakeTheory.MainEquivalence.LabelTelescope`: telescopes of sums of invariants of products.

## Main results

* `SatakeTheory.MainEquivalence.IsInvariantSum.exists_iso`: functors that agree on sums of invariants.
* `SatakeTheory.MainEquivalence.LabelTelescope.hom_ext`: maps out of the values at a telescope.
* `SatakeTheory.MainEquivalence.LabelTelescope.exists_iso_toPart`,
  `SatakeTheory.MainEquivalence.LabelTelescope.exists_iso`: functors that agree on telescopes.
-/

noncomputable section

universe w t v' v u' u

open CategoryTheory Limits MonoidalCategory Pretriangulated BraidRep SatakeTheory.CoarseFunctor
  Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

section Sums

variable {A U I : Type*} [Category* A] [Category* U] {H : I → Type*} {G : I → A}
  {m : ∀ i, H i → (G i ⟶ G i)} {b : A} {ω : ∀ i, G i ⟶ b}

/-- Arrows out of a sum of invariants are determined by their components. -/
theorem IsInvariantSum.hom_ext (h : IsInvariantSum m ω) {Z : A} {f g : b ⟶ Z}
    (hfg : ∀ i, ω i ≫ f = ω i ≫ g) : f = g :=
  (h.2 (fun i => ω i ≫ g) fun i σ => by rw [← Category.assoc, h.1]).unique hfg fun _ => rfl

/-- **Functors that agree on objects with actions** of finite groups agree on the sum of their
invariants. -/
theorem IsInvariantSum.exists_iso [Preadditive A] [Preadditive U] [∀ i, Group (H i)]
    [∀ i, Finite (H i)] [IsIdempotentComplete A] [HasColimitsOfShape (Discrete I) A]
    (hm : ∀ i σ τ, m i (σ * τ) = m i σ ≫ m i τ) (hG : ∀ n : ℕ, n ≠ 0 → ∀ X : A, IsIso (n • 𝟙 X))
    (h : IsInvariantSum m ω) (F F' : A ⥤ U) [F.Additive] [F'.Additive]
    [PreservesColimitsOfShape (Discrete I) F] [PreservesColimitsOfShape (Discrete I) F']
    (Φ : ∀ i, F.obj (G i) ≅ F'.obj (G i))
    (hΦ : ∀ i σ, F.map (m i σ) ≫ (Φ i).hom = (Φ i).hom ≫ F'.map (m i σ)) :
    ∃ Θ : F.obj b ≅ F'.obj b, ∀ i, F.map (ω i) ≫ Θ.hom = (Φ i).hom ≫ F'.map (ω i) := by
  have hF := h.map hm hG F
  have hF' := h.map hm hG F'
  obtain ⟨f, hf, -⟩ := hF.2 (fun i => (Φ i).hom ≫ F'.map (ω i)) fun i σ => by
    rw [← Category.assoc, hΦ, Category.assoc, hF'.1]
  obtain ⟨g, hg, -⟩ := hF'.2 (fun i => (Φ i).inv ≫ F.map (ω i)) fun i σ => by
    have h' : F'.map (m i σ) ≫ (Φ i).inv = (Φ i).inv ≫ F.map (m i σ) := by
      rw [Iso.comp_inv_eq, Category.assoc, hΦ, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, h', Category.assoc, hF.1]
  refine ⟨⟨f, g, hF.hom_ext fun i => ?_, hF'.hom_ext fun i => ?_⟩, hf⟩
  · rw [← Category.assoc, hf, Category.assoc, hg, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [← Category.assoc, hg, Category.assoc, hf, Iso.inv_hom_id_assoc, Category.comp_id]

end Sums

/-- Squares for a composition. -/
private theorem map_comp_comm {𝒞 𝒰 : Type*} [Category* 𝒞] [Category* 𝒰] {F F' : 𝒞 ⥤ 𝒰} {X Y Z : 𝒞}
    {f : X ⟶ Y} {g : Y ⟶ Z} {a : F.obj X ⟶ F'.obj X} {b : F.obj Y ⟶ F'.obj Y}
    {c : F.obj Z ⟶ F'.obj Z} (h : F.map f ≫ b = a ≫ F'.map f) (h' : F.map g ≫ c = b ≫ F'.map g) :
    F.map (f ≫ g) ≫ c = a ≫ F'.map (f ≫ g) := by
  rw [F.map_comp, Category.assoc, h', reassoc_of% h, F'.map_comp]

variable {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {𝒞 : Type u} [Category.{v} 𝒞]
  [MonoidalCategory 𝒞] {𝒰 : Type*} [Category* 𝒰] (Ψ : 𝒟 ⥤ 𝒞)

/-- Products of labels with a power of `C`. -/
abbrev labelProducts (C : 𝒞) (n : ℕ) : 𝒟 ⥤ 𝒞 := Ψ ⋙ tensorRight (tensorPow C n)

variable {Ψ} [Ψ.OplaxMonoidal] {J : 𝒟} {C : 𝒞} (ι : Ψ.obj J ⟶ C)

/-- A label **moves**. -/
def moveLabel (n : ℕ) (K : 𝒟) :
    (labelProducts Ψ C n).obj (K ⊗ J) ⟶ (labelProducts Ψ C (n + 1)).obj K :=
  (Functor.OplaxMonoidal.δ Ψ K J ≫ Ψ.obj K ◁ ι) ▷ tensorPow C n ≫ (α_ _ _ _).hom

/-- Several labels move, one after the other. -/
def moveLabels (n : ℕ) : ∀ (e : ℕ) (K : 𝒟),
    (labelProducts Ψ C n).obj (K ⊗ tensorPow J e) ⟶ (labelProducts Ψ C (n + e)).obj K
  | 0, K => (labelProducts Ψ C n).map (ρ_ K).hom
  | e + 1, K => (labelProducts Ψ C n).map (α_ K J (tensorPow J e)).inv ≫
      moveLabels n e (K ⊗ J) ≫ moveLabel ι (n + e) K

/-- Functors that agree when one label moves agree when several labels move. -/
theorem map_moveLabels_comp {F F' : 𝒞 ⥤ 𝒰}
    (Φ : ∀ n, labelProducts Ψ C n ⋙ F ≅ labelProducts Ψ C n ⋙ F')
    (hΦ : ∀ n K, F.map (moveLabel ι n K) ≫ (Φ (n + 1)).hom.app K =
      (Φ n).hom.app (K ⊗ J) ≫ F'.map (moveLabel ι n K)) (n e : ℕ) (K : 𝒟) :
    F.map (moveLabels ι n e K) ≫ (Φ (n + e)).hom.app K =
      (Φ n).hom.app (K ⊗ tensorPow J e) ≫ F'.map (moveLabels ι n e K) := by
  induction e generalizing K with
  | zero => exact (Φ n).hom.naturality _
  | succ e ih =>
    have h : F.map ((labelProducts Ψ C n).map (α_ K J (tensorPow J e)).inv) ≫ _ = _ ≫ F'.map _ :=
      (Φ n).hom.naturality _
    exact map_comp_comm h (map_comp_comm (ih _) (hΦ _ _))

/-- Functors that agree when one label moves agree on the maps of vectors. -/
private theorem map_vector_comp {F F' : 𝒞 ⥤ 𝒰}
    {Φ : ∀ n, labelProducts Ψ C n ⋙ F ≅ labelProducts Ψ C n ⋙ F'}
    (hΦ : ∀ n K, F.map (moveLabel ι n K) ≫ (Φ (n + 1)).hom.app K =
      (Φ n).hom.app (K ⊗ J) ≫ F'.map (moveLabel ι n K)) {n e : ℕ} {K K' : 𝒟}
    (κ : K ⟶ K' ⊗ tensorPow J e) :
    F.map ((labelProducts Ψ C n).map κ ≫ moveLabels ι n e K') ≫ (Φ (n + e)).hom.app K' =
      (Φ n).hom.app K ≫ F'.map ((labelProducts Ψ C n).map κ ≫ moveLabels ι n e K') :=
  map_comp_comm ((Φ n).hom.naturality κ) (map_moveLabels_comp ι Φ hΦ n e K')

variable [SymmetricCategory 𝒞]

/-- The permutations of the factors act from the other side. -/
private theorem map_permPow_mul {F : 𝒞 ⥤ 𝒰} (X : 𝒞) {n : ℕ} (σ τ : (Equiv.Perm (Fin n))ᵐᵒᵖ) :
    F.map (X ◁ (permPow C n (σ * τ).unop).hom) =
      F.map (X ◁ (permPow C n σ.unop).hom) ≫ F.map (X ◁ (permPow C n τ.unop).hom) := by
  rw [MulOpposite.unop_mul, map_mul, ← F.map_comp, ← MonoidalCategory.whiskerLeft_comp]
  rfl

private theorem finite_op (n : ℕ) : Finite (Equiv.Perm (Fin n))ᵐᵒᵖ :=
  .of_equiv _ MulOpposite.opEquiv

/-- Two functors **agree on the products** of labels, with the permutations of the factors and the
labels that move. -/
def AgreeOnProducts (F F' : 𝒞 ⥤ 𝒰) : Prop :=
  ∃ Φ : ∀ n, labelProducts Ψ C n ⋙ F ≅ labelProducts Ψ C n ⋙ F',
    (∀ n K (σ : Equiv.Perm (Fin n)), F.map (Ψ.obj K ◁ (permPow C n σ).hom) ≫ (Φ n).hom.app K =
      (Φ n).hom.app K ≫ F'.map (Ψ.obj K ◁ (permPow C n σ).hom)) ∧
    ∀ n K, F.map (moveLabel ι n K) ≫ (Φ (n + 1)).hom.app K =
      (Φ n).hom.app (K ⊗ J) ≫ F'.map (moveLabel ι n K)

variable {𝒯 : Type u'} [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯] (Q : 𝒞 ⥤ 𝒯)

/-- **Telescopes of products**: `Z` is the telescope of the sums of the invariants of the products
of labels with the powers of `C`, read in a triangulated category. -/
structure LabelTelescope (Z : 𝒯) where
  /-- The labels. -/
  label : ℕ → 𝒟
  /-- The sums of the invariants. -/
  part : ℕ → 𝒯
  /-- The products map to the sums. -/
  toPart (m n : ℕ) : Q.obj ((labelProducts Ψ C n).obj (label m)) ⟶ part m
  isInvariantSum (m : ℕ) : IsInvariantSum
    (fun n (σ : Equiv.Perm (Fin n)) => Q.map (Ψ.obj (label m) ◁ (permPow C n σ).hom)) (toPart m)
  /-- The steps of the telescope. -/
  step (m : ℕ) : part m ⟶ part (m + 1)
  /-- The number of labels that move in a step. -/
  degree : ℕ
  /-- The vectors of a step. -/
  vector (m : ℕ) : label m ⟶ label (m + 1) ⊗ tensorPow J degree
  toPart_step (m n : ℕ) : toPart m n ≫ step m = Q.map ((labelProducts Ψ C n).map (vector m) ≫
    moveLabels ι n degree _) ≫ toPart (m + 1) (n + degree)
  /-- The sums map to `Z`. -/
  proj (m : ℕ) : part m ⟶ Z
  exists_triangle : ∃ a b, Triangle.mk (telescopeMap.{w} part step) a b ∈ distTriang 𝒯 ∧
    ∀ m, Sigma.ι (fun n : ULift.{w} ℕ => part n.down) ⟨m⟩ ≫ a = proj m

namespace LabelTelescope

variable {ι Q} {Z : 𝒯} (T : LabelTelescope.{w} ι Q Z)

/-- An endomorphism of a telescope **moves labels** if on each product it is a sum of vectors,
followed by labels that move. -/
def MovesLabels (f : Z ⟶ Z) : Prop :=
  ∀ m n, T.toPart m n ≫ T.proj m ≫ f ∈ AddSubgroup.closure
    {g | ∃ (m' e : ℕ) (κ : T.label m ⟶ T.label m' ⊗ tensorPow J e), g = Q.map
      ((labelProducts Ψ C n).map κ ≫ moveLabels ι n e _) ≫ T.toPart m' (n + e) ≫ T.proj m'}

private theorem isInvariantSum_unop (m : ℕ) :
    IsInvariantSum (fun n (σ : (Equiv.Perm (Fin n))ᵐᵒᵖ) =>
      Q.map (Ψ.obj (T.label m) ◁ (permPow C n σ.unop).hom)) (T.toPart m) :=
  ⟨fun n σ => (T.isInvariantSum m).1 n σ.unop, fun _ x hx =>
    (T.isInvariantSum m).2 x fun n σ => hx n (.op σ)⟩

variable (F F' : 𝒯 ⥤ AddCommGrpCat.{t}) [F.IsHomological] [F'.IsHomological]
  [PreservesColimitsOfShape (Discrete ℕ) F] [PreservesColimitsOfShape (Discrete ℕ) F']
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F'] [IsIdempotentComplete 𝒯]
  [HasColimitsOfShape (Discrete ℕ) 𝒯] (h𝒯 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒯, IsIso (n • 𝟙 X))

include h𝒯

omit [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F] in
private theorem part_hom_ext (m : ℕ) {A : AddCommGrpCat} {f g : F.obj (T.part m) ⟶ A}
    (h : ∀ n, F.map (T.toPart m n) ≫ f = F.map (T.toPart m n) ≫ g) : f = g :=
  have := finite_op
  ((T.isInvariantSum_unop m).map (fun _ => map_permPow_mul _) h𝒯 F).hom_ext h

/-- Maps out of the values at a telescope are determined on the products of labels. -/
theorem hom_ext {A : AddCommGrpCat} {f g : F.obj Z ⟶ A}
    (h : ∀ m n, F.map (T.toPart m n ≫ T.proj m) ≫ f = F.map (T.toPart m n ≫ T.proj m) ≫ g) :
    f = g := by
  obtain ⟨a, b, hT, ha⟩ := T.exists_triangle
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨m, y, rfl⟩ := exists_map_telescope_eq hT F z
  rw [ha]
  refine ConcreteCategory.congr_hom (T.part_hom_ext F h𝒯 m fun n => ?_ :
    F.map (T.proj m) ≫ f = F.map (T.proj m) ≫ g) y
  simpa only [F.map_comp, Category.assoc] using h m n

/-- **Functors that agree on products of labels** agree on telescopes of their sums of invariants,
with the maps from the products. -/
theorem exists_iso_toPart {Φ : ∀ n, labelProducts Ψ C n ⋙ Q ⋙ F ≅ labelProducts Ψ C n ⋙ Q ⋙ F'}
    (hΦ : ∀ n K (σ : Equiv.Perm (Fin n)),
      F.map (Q.map (Ψ.obj K ◁ (permPow C n σ).hom)) ≫ (Φ n).hom.app K =
        (Φ n).hom.app K ≫ F'.map (Q.map (Ψ.obj K ◁ (permPow C n σ).hom)))
    (hΦ' : ∀ n K, F.map (Q.map (moveLabel ι n K)) ≫ (Φ (n + 1)).hom.app K =
      (Φ n).hom.app (K ⊗ J) ≫ F'.map (Q.map (moveLabel ι n K))) :
    ∃ Θ : F.obj Z ≅ F'.obj Z, ∀ m n, F.map (T.toPart m n ≫ T.proj m) ≫ Θ.hom =
      (Φ n).hom.app (T.label m) ≫ F'.map (T.toPart m n ≫ T.proj m) := by
  have := finite_op
  choose Θ hΘ using fun m => (T.isInvariantSum_unop m).exists_iso (fun _ => map_permPow_mul _) h𝒯
    F F' (fun n => (Φ n).app (T.label m)) fun n σ => hΦ n _ σ.unop
  obtain ⟨a, b, hT, ha⟩ := T.exists_triangle
  obtain ⟨Ω, hΩ⟩ := exists_telescope_iso F F' hT Θ fun m => T.part_hom_ext F h𝒯 m fun n => by
    have h : F.map (T.toPart m n ≫ T.step m) ≫ (Θ (m + 1)).hom =
        (Φ n).hom.app (T.label m) ≫ F'.map (T.toPart m n ≫ T.step m) := by
      rw [T.toPart_step]
      exact map_comp_comm (map_vector_comp (F := Q ⋙ F) (F' := Q ⋙ F') ι hΦ' (T.vector m))
        (hΘ (m + 1) (n + T.degree))
    have h' := hΘ m n
    simp only [Functor.map_comp, Category.assoc] at h
    rw [h, reassoc_of% h']
    rfl
  simp only [ha] at hΩ
  exact ⟨Ω, fun m n => map_comp_comm (hΘ m n) (hΩ m)⟩

/-- **Functors that agree on products of labels** agree on telescopes of their sums of invariants,
with the endomorphisms that move labels. -/
theorem exists_iso (h : AgreeOnProducts ι (Q ⋙ F) (Q ⋙ F')) :
    ∃ Θ : F.obj Z ≅ F'.obj Z, ∀ f, T.MovesLabels f → F.map f ≫ Θ.hom = Θ.hom ≫ F'.map f := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := h
  obtain ⟨Θ, hΘ⟩ := T.exists_iso_toPart F F' h𝒯 hΦ hΦ'
  refine ⟨Θ, fun f hf => T.hom_ext F h𝒯 fun m n => ?_⟩
  have key {g : Q.obj ((labelProducts Ψ C n).obj (T.label m)) ⟶ Z}
      (hg : g ∈ AddSubgroup.closure {g | ∃ (m' e : ℕ) (κ : T.label m ⟶ T.label m' ⊗ tensorPow J e),
        g = Q.map ((labelProducts Ψ C n).map κ ≫ moveLabels ι n e _) ≫
          T.toPart m' (n + e) ≫ T.proj m'}) :
      F.map g ≫ Θ.hom = (Φ n).hom.app (T.label m) ≫ F'.map g := by
    induction hg using AddSubgroup.closure_induction with
    | mem g hg =>
      obtain ⟨m', e, κ, rfl⟩ := hg
      exact map_comp_comm (map_vector_comp (F := Q ⋙ F) (F' := Q ⋙ F') ι hΦ' κ) (hΘ m' (n + e))
    | zero => simp
    | add g g' _ _ h h' =>
      rw [F.map_add, F'.map_add, Preadditive.add_comp, Preadditive.comp_add, h, h']
    | neg g _ h => rw [F.map_neg, F'.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, h]
  rw [reassoc_of% hΘ m n, ← F.map_comp_assoc, Category.assoc, key (hf m n), ← F'.map_comp,
    Category.assoc]

end LabelTelescope

end SatakeTheory.MainEquivalence

end
