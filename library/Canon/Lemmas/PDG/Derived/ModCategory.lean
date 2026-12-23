import Canon.Algebra.PDG.Module
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# The category of p-DG modules and its homotopy category

Morphisms of p-DG modules form groups, null-homotopic maps are closed under sums, composites and
restriction of scalars to the ground ring, and homotopy is a congruence; so the homotopy category
is preadditive (`PDG.HomotopyCategory.preadditive`) and the shift acts on it
(`PDG.Mod.shiftFunctor`).
-/

noncomputable section

open CategoryTheory Finset

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

namespace Mod

variable {M N P : Mod A}

/-- Morphisms with the same values are equal. -/
@[ext]
theorem hom_ext {f g : M ⟶ N} (h : ∀ m, f.toLinearMap m = g.toLinearMap m) : f = g :=
  Hom.ext (LinearMap.ext h)

/-- The map of the identity. -/
@[simp]
theorem id_toLinearMap : (𝟙 M : M ⟶ M).toLinearMap = LinearMap.id := rfl

/-- The map of a composite. -/
@[simp]
theorem comp_toLinearMap (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

/-- The map of a morphism, over the ground ring. -/
def Hom.base (f : M ⟶ N) : M.carrier →ₗ[k] N.carrier :=
  f.toLinearMap.restrictScalars k

/-- The value of the map over the ground ring. -/
@[simp]
theorem Hom.base_apply (f : M ⟶ N) (m : M.carrier) : Hom.base f m = f.toLinearMap m := rfl

/-- A morphism commutes with the iterated differentials. -/
theorem Hom.map_pow (f : M ⟶ N) (i : ℕ) (m : M.carrier) :
    f.toLinearMap ((M.d ^ i) m) = (N.d ^ i) (f.toLinearMap m) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, f.map_d, ih]; rfl

instance : Zero (M ⟶ N) :=
  ⟨{ toLinearMap := 0
     map_mem := fun _ _ _ => zero_mem _
     map_d := fun _ => (map_zero N.d).symm }⟩

instance : Add (M ⟶ N) :=
  ⟨fun f g =>
    { toLinearMap := f.toLinearMap + g.toLinearMap
      map_mem := fun i m hm => add_mem (f.map_mem i m hm) (g.map_mem i m hm)
      map_d := fun m => by simp [f.map_d, g.map_d] }⟩

instance : Neg (M ⟶ N) :=
  ⟨fun f =>
    { toLinearMap := -f.toLinearMap
      map_mem := fun i m hm => neg_mem (f.map_mem i m hm)
      map_d := fun m => by simp [f.map_d] }⟩

/-- The map of the zero morphism. -/
@[simp]
theorem zero_toLinearMap : (0 : M ⟶ N).toLinearMap = 0 := rfl

/-- The map of a sum. -/
@[simp]
theorem add_toLinearMap (f g : M ⟶ N) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

/-- The map of a negative. -/
@[simp]
theorem neg_toLinearMap (f : M ⟶ N) : (-f).toLinearMap = -f.toLinearMap := rfl

instance : Sub (M ⟶ N) :=
  ⟨fun f g =>
    { toLinearMap := f.toLinearMap - g.toLinearMap
      map_mem := fun i m hm => sub_mem (f.map_mem i m hm) (g.map_mem i m hm)
      map_d := fun m => by simp [f.map_d, g.map_d] }⟩

/-- The map of a difference. -/
@[simp]
theorem sub_toLinearMap (f g : M ⟶ N) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := rfl

instance : AddCommGroup (M ⟶ N) where
  add_assoc f g h := Hom.ext (add_assoc _ _ _)
  zero_add f := Hom.ext (zero_add _)
  add_zero f := Hom.ext (add_zero _)
  add_comm f g := Hom.ext (add_comm _ _)
  neg_add_cancel f := Hom.ext (neg_add_cancel _)
  sub_eq_add_neg f g := Hom.ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Preadditive (Mod A) where
  add_comp _ _ _ f f' g := Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ f g g' := Hom.ext (LinearMap.add_comp _ _ _)

end Mod

section Homotopy

variable {M N P : Mod A} {R : Type*} [Ring R] [Module R M.carrier] [Module R N.carrier]
  [Module R P.carrier]

/-- The zero map is null-homotopic. -/
theorem IsNullHomotopic.zero : IsNullHomotopic R (M := M) (N := N) fun _ => 0 :=
  ⟨0, fun _ _ _ => zero_mem _, fun m => by simp⟩

/-- A map equal to a null-homotopic one is null-homotopic. -/
theorem IsNullHomotopic.congr {f g : M.carrier → N.carrier}
    (hf : IsNullHomotopic R (M := M) (N := N) f) (h : ∀ m, f m = g m) :
    IsNullHomotopic R (M := M) (N := N) g :=
  funext h ▸ hf

/-- Sums of null-homotopic maps are null-homotopic. -/
theorem IsNullHomotopic.add {f g : M.carrier → N.carrier}
    (hf : IsNullHomotopic R (M := M) (N := N) f) (hg : IsNullHomotopic R (M := M) (N := N) g) :
    IsNullHomotopic R (M := M) (N := N) fun m => f m + g m := by
  obtain ⟨a, ha, ha'⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hg
  refine ⟨a + b, fun i m hm => add_mem (ha i m hm) (hb i m hm), fun m => ?_⟩
  simp [ha', hb', Finset.sum_add_distrib]

/-- Negatives of null-homotopic maps are null-homotopic. -/
theorem IsNullHomotopic.neg {f : M.carrier → N.carrier}
    (hf : IsNullHomotopic R (M := M) (N := N) f) :
    IsNullHomotopic R (M := M) (N := N) fun m => -f m := by
  obtain ⟨a, ha, ha'⟩ := hf
  exact ⟨-a, fun i m hm => neg_mem (ha i m hm), fun m => by simp [ha']⟩

/-- Differences of null-homotopic maps are null-homotopic. -/
theorem IsNullHomotopic.sub {f g : M.carrier → N.carrier}
    (hf : IsNullHomotopic R (M := M) (N := N) f) (hg : IsNullHomotopic R (M := M) (N := N) g) :
    IsNullHomotopic R (M := M) (N := N) fun m => f m - g m :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg _ _).symm

/-- A null-homotopic map followed by a map that commutes with the differentials is
null-homotopic. -/
theorem IsNullHomotopic.comp_left {f : M.carrier → N.carrier}
    (hf : IsNullHomotopic R (M := M) (N := N) f) (g : N.carrier →ₗ[R] P.carrier)
    (hg : ∀ i, ∀ n ∈ N.grading i, g n ∈ P.grading i) (hgd : ∀ n, g (N.d n) = P.d (g n)) :
    IsNullHomotopic R (M := M) (N := P) fun m => g (f m) := by
  obtain ⟨a, ha, ha'⟩ := hf
  have hpow : ∀ (i : ℕ) n, g ((N.d ^ i) n) = (P.d ^ i) (g n) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro n; rw [pow_succ', pow_succ', Module.End.mul_apply, hgd, ih]; rfl
  refine ⟨g.comp a, fun i m hm => hg _ _ (ha i m hm), fun m => ?_⟩
  simp [ha', map_sum, hpow]

/-- A map that commutes with the differentials followed by a null-homotopic map is
null-homotopic. -/
theorem IsNullHomotopic.comp_right {f : N.carrier → P.carrier}
    (hf : IsNullHomotopic R (M := N) (N := P) f) (g : M.carrier →ₗ[R] N.carrier)
    (hg : ∀ i, ∀ m ∈ M.grading i, g m ∈ N.grading i) (hgd : ∀ m, g (M.d m) = N.d (g m)) :
    IsNullHomotopic R (M := M) (N := P) fun m => f (g m) := by
  obtain ⟨a, ha, ha'⟩ := hf
  have hpow : ∀ (i : ℕ) m, g ((M.d ^ i) m) = (N.d ^ i) (g m) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro n; rw [pow_succ', pow_succ', Module.End.mul_apply, hgd, ih]; rfl
  refine ⟨a.comp g, fun i m hm => ha _ _ (hg i m hm), fun m => ?_⟩
  simp [ha', hpow]

end Homotopy

/-- A map null-homotopic over the algebra is null-homotopic over the ground ring. -/
theorem IsNullHomotopic.base {M N : Mod A} {f : M.carrier → N.carrier}
    (hf : IsNullHomotopic A.carrier (M := M) (N := N) f) :
    IsNullHomotopic k (M := M) (N := N) f := by
  obtain ⟨a, ha, ha'⟩ := hf
  exact ⟨a.restrictScalars k, ha, ha'⟩

instance : Congruence (homotopic A) where
  equivalence := fun {M N} =>
    { refl := fun f => IsNullHomotopic.zero.congr fun m => (sub_self _).symm
      symm := fun {f g} h => (IsNullHomotopic.neg h).congr fun m => neg_sub _ _
      trans := fun {f g e} h h' => (IsNullHomotopic.add h h').congr fun m =>
        sub_add_sub_cancel _ _ _ }
  comp_left f g g' h :=
    (IsNullHomotopic.comp_right h f.toLinearMap f.map_mem f.map_d).congr fun _ => rfl
  comp_right g h :=
    (IsNullHomotopic.comp_left h g.toLinearMap g.map_mem g.map_d).congr fun m => by simp

/-- Homotopy is compatible with addition. -/
theorem homotopic_add ⦃M N : Mod A⦄ (f₁ f₂ g₁ g₂ : M ⟶ N) (hf : homotopic A f₁ f₂)
    (hg : homotopic A g₁ g₂) : homotopic A (f₁ + g₁) (f₂ + g₂) :=
  (IsNullHomotopic.add hf hg).congr fun m => by simp [add_sub_add_comm]

/-- The homotopy category is preadditive. -/
instance HomotopyCategory.preadditive : Preadditive (HomotopyCategory A) :=
  Quotient.preadditive (homotopic A) homotopic_add

/-- The projection to the homotopy category. -/
abbrev toHomotopy (A : Alg k p δ) : Mod A ⥤ HomotopyCategory A :=
  Quotient.functor (homotopic A)

instance : (toHomotopy A).Additive :=
  Quotient.functor_additive (homotopic A) homotopic_add

instance : (toHomotopy A).Full :=
  inferInstanceAs (Quotient.functor (homotopic A)).Full

/-- The projection to the derived category. -/
abbrev derivedQ (A : Alg k p δ) : HomotopyCategory A ⥤ DerivedCategory A :=
  (quasiIso A).Q

instance : (derivedQ A).IsLocalization (quasiIso A) :=
  inferInstanceAs ((quasiIso A).Q.IsLocalization (quasiIso A))

/-- Two morphisms agree in the homotopy category exactly when their difference is
null-homotopic. -/
theorem functor_map_eq_iff {M N : Mod A} (f g : M ⟶ N) :
    (toHomotopy A).map f = (toHomotopy A).map g ↔
      IsNullHomotopic A.carrier (M := M) (N := N) fun m => f.toLinearMap m - g.toLinearMap m :=
  Quotient.functor_map_eq_iff (homotopic A) f g

namespace Mod

/-- The shift of the grading as a functor. -/
def shiftFunctor (A : Alg k p δ) (t : ℤ) : Mod A ⥤ Mod A where
  obj M := M.shift t
  map f := ⟨f.toLinearMap, fun i m hm => f.map_mem (i - t) m hm, f.map_d⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (t : ℤ) : (shiftFunctor A t).Additive where

/-- Two shifts make one. -/
def shiftShiftIso (M : Mod A) (s t r : ℤ) (h : t + s = r) : (M.shift s).shift t ≅ M.shift r where
  hom := ⟨LinearMap.id, fun i m hm => by
    change m ∈ M.grading (i - r)
    change m ∈ M.grading (i - t - s) at hm
    rwa [← h, ← sub_sub], fun _ => rfl⟩
  inv := ⟨LinearMap.id, fun i m hm => by
    change m ∈ M.grading (i - t - s)
    change m ∈ M.grading (i - r) at hm
    rwa [sub_sub, h], fun _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The shift by zero does nothing. -/
def shiftZeroIso (M : Mod A) : M.shift 0 ≅ M where
  hom := ⟨LinearMap.id, fun i m hm => by
    change m ∈ M.grading (i - 0) at hm
    rwa [sub_zero] at hm, fun _ => rfl⟩
  inv := ⟨LinearMap.id, fun i m hm => by
    change m ∈ M.grading (i - 0)
    rwa [sub_zero], fun _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A homotopy stays one after a shift. -/
theorem isNullHomotopic_shift {M N : Mod A} (t : ℤ) {R : Type*} [Ring R] [Module R M.carrier]
    [Module R N.carrier] {f : M.carrier → N.carrier}
    (hf : IsNullHomotopic R (M := M) (N := N) f) :
    @IsNullHomotopic _ _ _ _ A R _ (M.shift t) (N.shift t) ‹Module R M.carrier›
      ‹Module R N.carrier› f := by
  obtain ⟨a, ha, ha'⟩ := hf
  refine ⟨a, fun i m hm => ?_, ha'⟩
  have := ha _ m hm
  rwa [sub_right_comm] at this

end Mod

end PDG
