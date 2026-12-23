import Canon.Other.Proofs.LinkHomology.BarNatan.TangleBracket
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Deformation retractions of differentials

Gaussian elimination for Bar-Natan's complexes. The cube of resolutions is read as one object
with an endomorphism of square zero, so that a cancellation is an identity between
endomorphisms; deformation retractions of such objects compose, pass to cones and, when their
matrices respect the degrees of the summands, give homotopy equivalences of complexes.
-/

namespace CategoryTheory

open Limits

variable {C : Type*} [Category C] [Preadditive C]

/-- A deformation retraction of `(X, d)` onto `(Y, d')`: maps `f`, `g` that commute with the
differentials with `g ≫ f = 𝟙`, and a homotopy `h` from `f ≫ g` to the identity that vanishes
composed with them and with itself. -/
structure DeformationRetraction {X Y : C} (d : X ⟶ X) (d' : Y ⟶ Y) where
  /-- The projection. -/
  f : X ⟶ Y
  /-- The inclusion. -/
  g : Y ⟶ X
  /-- The homotopy. -/
  h : X ⟶ X
  comm_f : d ≫ f = f ≫ d'
  comm_g : d' ≫ g = g ≫ d
  g_f : g ≫ f = 𝟙 Y
  homotopy : f ≫ g + (d ≫ h + h ≫ d) = 𝟙 X
  g_h : g ≫ h = 0
  h_f : h ≫ f = 0
  h_h : h ≫ h = 0

namespace DeformationRetraction

variable {X Y Z : C} {d : X ⟶ X} {d' : Y ⟶ Y} {d'' : Z ⟶ Z}

/-- An isomorphism that commutes with the differentials is a deformation retraction. -/
@[simps]
def ofIso (e : X ≅ Y) (he : d ≫ e.hom = e.hom ≫ d') : DeformationRetraction d d' where
  f := e.hom
  g := e.inv
  h := 0
  comm_f := he
  comm_g := by
    rw [← cancel_epi e.hom, ← Category.assoc, ← he, Category.assoc, e.hom_inv_id,
      Category.comp_id, ← Category.assoc, e.hom_inv_id, Category.id_comp]
  g_f := e.inv_hom_id
  homotopy := by simp
  g_h := comp_zero
  h_f := zero_comp
  h_h := comp_zero

/-- Deformation retractions compose. -/
@[simps]
def trans (r : DeformationRetraction d d') (r' : DeformationRetraction d' d'') :
    DeformationRetraction d d'' where
  f := r.f ≫ r'.f
  g := r'.g ≫ r.g
  h := r.h + r.f ≫ r'.h ≫ r.g
  comm_f := by rw [← Category.assoc, r.comm_f, Category.assoc, r'.comm_f, Category.assoc]
  comm_g := by rw [← Category.assoc, r'.comm_g, Category.assoc, r.comm_g, Category.assoc]
  g_f := by rw [Category.assoc, ← Category.assoc r.g, r.g_f, Category.id_comp, r'.g_f]
  homotopy := by
    have h₁ : d ≫ r.f ≫ r'.h ≫ r.g = r.f ≫ (d' ≫ r'.h) ≫ r.g := by
      simp only [← Category.assoc, r.comm_f]
    have h₂ : (r.f ≫ r'.h ≫ r.g) ≫ d = r.f ≫ (r'.h ≫ d') ≫ r.g := by
      simp only [Category.assoc, r.comm_g]
    have h₃ : (r.f ≫ r'.f) ≫ r'.g ≫ r.g = r.f ≫ (r'.f ≫ r'.g) ≫ r.g := by
      simp only [Category.assoc]
    have key : r.f ≫ (r'.f ≫ r'.g + (d' ≫ r'.h + r'.h ≫ d')) ≫ r.g = r.f ≫ r.g := by
      rw [r'.homotopy, Category.id_comp]
    simp only [Preadditive.add_comp, Preadditive.comp_add] at key
    rw [Preadditive.comp_add, Preadditive.add_comp, h₁, h₂, h₃]
    refine Eq.trans ?_ r.homotopy
    rw [← key]
    abel
  g_h := by
    simp only [Preadditive.comp_add, Category.assoc, r.g_h, comp_zero, zero_add]
    rw [← Category.assoc r.g, r.g_f, Category.id_comp, ← Category.assoc, r'.g_h, zero_comp]
  h_f := by
    simp only [Preadditive.add_comp, Category.assoc]
    rw [← Category.assoc r.h, r.h_f, zero_comp, zero_add, ← Category.assoc r.g, r.g_f,
      Category.id_comp, r'.h_f, comp_zero]
  h_h := by
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, r.h_h, zero_add]
    simp only [← Category.assoc, r.h_f, zero_comp, zero_add]
    simp only [Category.assoc, r.g_h, comp_zero, zero_add]
    rw [← Category.assoc r.g, r.g_f, Category.id_comp, ← Category.assoc r'.h, r'.h_h,
      zero_comp, comp_zero]

end DeformationRetraction

namespace Limits.Bicone

variable {κ : Type*} {F : κ → C} (b : Bicone F) (d : b.pt ⟶ b.pt)

/-- The entry of an endomorphism of a biproduct from one summand to another. -/
def entry (i j : κ) : F i ⟶ F j := b.ι i ≫ d ≫ b.π j

variable {b d}

variable [Fintype κ]

theorem comp_π_eq_sum (ht : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt) (j : κ) :
    d ≫ b.π j = ∑ i, b.π i ≫ b.entry d i j := by
  simp only [entry, ← Category.assoc, ← Preadditive.sum_comp, ht, Category.id_comp]

theorem ι_comp_eq_sum (ht : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt) (i : κ) :
    b.ι i ≫ d = ∑ j, b.entry d i j ≫ b.ι j := by
  simp only [entry, Category.assoc, ← Preadditive.comp_sum, ht, Category.comp_id]

theorem sum_entry_comp_entry (ht : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt) (hd : d ≫ d = 0) (i k : κ) :
    ∑ j, b.entry d i j ≫ b.entry d j k = 0 := by
  calc ∑ j, b.entry d i j ≫ b.entry d j k
      = b.ι i ≫ d ≫ ∑ j, b.π j ≫ b.entry d j k := by
        simp only [Preadditive.comp_sum, entry, Category.assoc]
    _ = 0 := by
        rw [← comp_π_eq_sum ht, ← Category.assoc d, hd, zero_comp, comp_zero]

end Limits.Bicone

namespace DeformationRetraction

section Square

variable {F : Bool × Bool → C} (b : Bicone F) (d : b.pt ⟶ b.pt)

/-- The cancellation in a square of blocks `00, 10, 01, 11` in which the edge `00 → 01` is a
split monomorphism and the edge `01 → 11` a split epimorphism, with complementary idempotents:
it leaves the block `10`. -/
def ofSquare (ht : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt) (hd : d ≫ d = 0)
    (hle : ∀ i j, ¬i ≤ j → b.entry d i j = 0)
    (hdiag : b.entry d (false, false) (true, true) = 0)
    (ε : F (false, true) ⟶ F (false, false)) (η : F (true, true) ⟶ F (false, true))
    (hε : b.entry d (false, true) (false, true) ≫ ε +
      ε ≫ b.entry d (false, false) (false, false) = 0)
    (hη : b.entry d (true, true) (true, true) ≫ η +
      η ≫ b.entry d (false, true) (false, true) = 0)
    (hsε : b.entry d (false, false) (false, true) ≫ ε = 𝟙 _)
    (hηm : η ≫ b.entry d (false, true) (true, true) = 𝟙 _)
    (hηε : η ≫ ε = 0)
    (hsum : ε ≫ b.entry d (false, false) (false, true) +
      b.entry d (false, true) (true, true) ≫ η -
      ε ≫ b.entry d (false, false) (false, true) ≫ b.entry d (false, true) (true, true) ≫ η =
        𝟙 _) :
    DeformationRetraction d (b.entry d (true, false) (true, false)) where
  f := b.π (true, false) - b.π (false, true) ≫ ε ≫ b.entry d (false, false) (true, false)
  g := b.ι (true, false) - b.entry d (true, false) (true, true) ≫ η ≫ b.ι (false, true)
  h := b.π (false, true) ≫ ε ≫ b.ι (false, false) + b.π (true, true) ≫ η ≫ b.ι (false, true)
  comm_f := by
    have e₁ := Bicone.comp_π_eq_sum (b := b) (d := d) ht (true, false)
    have e₂ := Bicone.comp_π_eq_sum (b := b) (d := d) ht (false, true)
    have q := Bicone.sum_entry_comp_entry ht hd (false, false) (true, false)
    simp +decide only [Fintype.sum_prod_type, Fintype.sum_bool, hle, not_false_eq_true, comp_zero,
      add_zero, zero_add] at e₁ e₂ q
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, e₁, reassoc_of% e₂,
      Preadditive.add_comp, reassoc_of% hsε, eq_neg_of_add_eq_zero_left q, Preadditive.neg_comp,
      Preadditive.comp_neg, reassoc_of% (eq_neg_of_add_eq_zero_left hε)]
    abel
  comm_g := by
    have e₁ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht (true, false)
    have e₂ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht (false, true)
    have q := Bicone.sum_entry_comp_entry ht hd (true, false) (true, true)
    simp +decide only [Fintype.sum_prod_type, Fintype.sum_bool, hle, not_false_eq_true, zero_comp,
      add_zero] at e₁ e₂ q
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, e₁, e₂,
      Preadditive.comp_add, reassoc_of% hηm,
      reassoc_of% (eq_neg_of_add_eq_zero_right hη), Preadditive.neg_comp, Preadditive.comp_neg,
      reassoc_of% (eq_neg_of_add_eq_zero_right q)]
    abel
  g_f := by
    simp +decide [Preadditive.comp_sub, Preadditive.sub_comp, reassoc_of% hηε]
  homotopy := by
    have e₁ := Bicone.comp_π_eq_sum (b := b) (d := d) ht (false, true)
    have e₂ := Bicone.comp_π_eq_sum (b := b) (d := d) ht (true, true)
    have e₃ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht (false, false)
    have e₄ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht (false, true)
    have q := Bicone.sum_entry_comp_entry ht hd (false, false) (true, true)
    simp +decide only [Fintype.sum_prod_type, Fintype.sum_bool, hle, hdiag, not_false_eq_true,
      comp_zero, zero_comp, add_zero, zero_add] at e₁ e₂ e₃ e₄ q
    have key := congrArg (fun k => b.π (false, true) ≫ k ≫ b.ι (false, true)) hsum
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp,
      Preadditive.comp_add, Category.assoc, Category.id_comp] at key
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at ht
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, reassoc_of% e₁,
      reassoc_of% e₂, e₃, e₄, Preadditive.add_comp, Preadditive.comp_add, reassoc_of% hsε,
      reassoc_of% hηm, reassoc_of% (eq_neg_of_add_eq_zero_left hε),
      reassoc_of% (eq_neg_of_add_eq_zero_left hη), Preadditive.neg_comp, Preadditive.comp_neg,
      reassoc_of% (eq_neg_of_add_eq_zero_left q)]
    rw [← ht, ← key]
    abel
  g_h := by simp +decide [Preadditive.sub_comp, reassoc_of% hηε]
  h_f := by simp +decide [Preadditive.comp_sub, reassoc_of% hηε]
  h_h := by simp +decide [reassoc_of% hηε]

end Square

section TwoBlocks

variable {F : Bool → C} (b : Bicone F) (d : b.pt ⟶ b.pt) (ht : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt)
  (hlow : b.entry d true false = 0)

/-- Cancellation in two blocks whose edge is a split epimorphism with kernel `Y`, the first
Reidemeister move with the circle beside the `0`-smoothing: it leaves `Y`. -/
def ofSplitEpi {Y : C} (d' : Y ⟶ Y) (s : Y ⟶ F false) (ε : F false ⟶ Y) (η : F true ⟶ F false)
    (hd : d ≫ d = 0) (hs : d' ≫ s = s ≫ b.entry d false false)
    (hε : b.entry d false false ≫ ε = ε ≫ d')
    (hη : b.entry d true true ≫ η + η ≫ b.entry d false false = 0)
    (hsε : s ≫ ε = 𝟙 Y) (hηm : η ≫ b.entry d false true = 𝟙 _) (hηε : η ≫ ε = 0)
    (hsum : ε ≫ s + b.entry d false true ≫ η - ε ≫ s ≫ b.entry d false true ≫ η = 𝟙 _) :
    DeformationRetraction d d' where
  f := b.π false ≫ ε
  g := (s - s ≫ b.entry d false true ≫ η) ≫ b.ι false
  h := b.π true ≫ η ≫ b.ι false
  comm_f := by
    have e₁ := Bicone.comp_π_eq_sum (b := b) (d := d) ht false
    simp only [Fintype.sum_bool, hlow, comp_zero, zero_add] at e₁
    rw [reassoc_of% e₁, hε, Category.assoc]
  comm_g := by
    have e₁ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht false
    have q := Bicone.sum_entry_comp_entry ht hd false true
    simp only [Fintype.sum_bool] at e₁ q
    simp only [Category.assoc, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_add,
      e₁, reassoc_of% hs, reassoc_of% hηm, reassoc_of% (eq_neg_of_add_eq_zero_right hη),
      reassoc_of% (eq_neg_of_add_eq_zero_right q), Preadditive.neg_comp, Preadditive.comp_neg]
    abel
  g_f := by simp [Preadditive.sub_comp, hsε, hηε]
  homotopy := by
    have e₁ := Bicone.comp_π_eq_sum (b := b) (d := d) ht true
    have e₂ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht false
    simp only [Fintype.sum_bool] at e₁ e₂ ht
    have key := congrArg (fun k => b.π false ≫ k ≫ b.ι false) hsum
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp,
      Preadditive.comp_add, Category.assoc, Category.id_comp] at key
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, reassoc_of% e₁, e₂,
      Preadditive.add_comp, Preadditive.comp_add, reassoc_of% hηm,
      reassoc_of% (eq_neg_of_add_eq_zero_left hη), Preadditive.neg_comp, Preadditive.comp_neg]
    rw [← ht, ← key]
    abel
  g_h := by simp [Preadditive.sub_comp]
  h_f := by simp [hηε]
  h_h := by simp

/-- Cancellation in two blocks whose edge is a split monomorphism with cokernel `Y`, the first
Reidemeister move with the circle beside the `1`-smoothing: it leaves `Y`. -/
def ofSplitMono {Y : C} (d' : Y ⟶ Y) (ε : F true ⟶ F false) (m : F true ⟶ Y) (η : Y ⟶ F true)
    (hd : d ≫ d = 0) (hm : b.entry d true true ≫ m = m ≫ d')
    (hη : d' ≫ η = η ≫ b.entry d true true)
    (hε : b.entry d true true ≫ ε + ε ≫ b.entry d false false = 0)
    (hsε : b.entry d false true ≫ ε = 𝟙 _) (hηm : η ≫ m = 𝟙 Y) (hηε : η ≫ ε = 0)
    (hsum : ε ≫ b.entry d false true + m ≫ η - ε ≫ b.entry d false true ≫ m ≫ η = 𝟙 _) :
    DeformationRetraction d d' where
  f := b.π true ≫ (m - ε ≫ b.entry d false true ≫ m)
  g := η ≫ b.ι true
  h := b.π true ≫ ε ≫ b.ι false
  comm_f := by
    have e₁ := Bicone.comp_π_eq_sum (b := b) (d := d) ht true
    have q := Bicone.sum_entry_comp_entry ht hd false true
    simp only [Fintype.sum_bool] at e₁ q
    simp only [reassoc_of% e₁, Category.assoc, Preadditive.comp_sub, Preadditive.sub_comp,
      Preadditive.add_comp, ← hm, reassoc_of% hsε,
      reassoc_of% (eq_neg_of_add_eq_zero_left hε), reassoc_of% (eq_neg_of_add_eq_zero_left q),
      Preadditive.neg_comp, Preadditive.comp_neg]
    abel
  comm_g := by
    have e₁ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht true
    simp only [Fintype.sum_bool, hlow, zero_comp, add_zero] at e₁
    rw [Category.assoc, e₁, reassoc_of% hη]
  g_f := by simp [Preadditive.comp_sub, hηm, reassoc_of% hηε]
  homotopy := by
    have e₁ := Bicone.comp_π_eq_sum (b := b) (d := d) ht true
    have e₂ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht false
    simp only [Fintype.sum_bool] at e₁ e₂ ht
    have key := congrArg (fun k => b.π true ≫ k ≫ b.ι true) hsum
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp,
      Preadditive.comp_add, Category.assoc, Category.id_comp] at key
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, reassoc_of% e₁, e₂,
      Preadditive.add_comp, Preadditive.comp_add, reassoc_of% hsε,
      reassoc_of% (eq_neg_of_add_eq_zero_left hε), Preadditive.neg_comp, Preadditive.comp_neg]
    rw [← ht, ← key]
    abel
  g_h := by simp [reassoc_of% hηε]
  h_f := by simp [Preadditive.comp_sub]
  h_h := by simp

/-- The cone of a map is retracted onto the cone of the composite with the inclusion, when its
source is retracted. -/
def coneSource {G : Bool → C} (b' : Bicone G) (d' : b'.pt ⟶ b'.pt)
    (ht' : ∑ i, b'.π i ≫ b'.ι i = 𝟙 b'.pt) (hlow' : b'.entry d' true false = 0)
    (hd : d ≫ d = 0) (e : F true ≅ G true)
    (he : b.entry d true true ≫ e.hom = e.hom ≫ b'.entry d' true true)
    (r : DeformationRetraction (b.entry d false false) (b'.entry d' false false))
    (hψ : r.g ≫ b.entry d false true ≫ e.hom = b'.entry d' false true) :
    DeformationRetraction d d' where
  f := b.π false ≫ r.f ≫ b'.ι false - b.π false ≫ r.h ≫ b.entry d false true ≫ e.hom ≫ b'.ι true +
    b.π true ≫ e.hom ≫ b'.ι true
  g := b'.π false ≫ r.g ≫ b.ι false + b'.π true ≫ e.inv ≫ b.ι true
  h := b.π false ≫ r.h ≫ b.ι false
  comm_f := by
    have e₁ := Bicone.comp_π_eq_sum (b := b) (d := d) ht false
    have e₂ := Bicone.comp_π_eq_sum (b := b) (d := d) ht true
    have e₃ := Bicone.ι_comp_eq_sum (b := b') (d := d') ht' false
    have e₄ := Bicone.ι_comp_eq_sum (b := b') (d := d') ht' true
    have q := Bicone.sum_entry_comp_entry ht hd false true
    simp only [Fintype.sum_bool, hlow, hlow', zero_comp, comp_zero, add_zero, zero_add]
      at e₁ e₂ e₃ e₄ q
    have key := congrArg
      (fun k => b.π false ≫ k ≫ b.entry d false true ≫ e.hom ≫ b'.ι true) r.homotopy
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
      reassoc_of% (eq_neg_of_add_eq_zero_right q), Preadditive.neg_comp, Preadditive.comp_neg]
      at key
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, reassoc_of% e₁,
      reassoc_of% e₂, e₃, e₄, ← hψ, Preadditive.add_comp, Preadditive.comp_add,
      reassoc_of% r.comm_f, reassoc_of% he.symm]
    rw [← key]
    abel
  comm_g := by
    have e₁ := Bicone.comp_π_eq_sum (b := b') (d := d') ht' false
    have e₂ := Bicone.comp_π_eq_sum (b := b') (d := d') ht' true
    have e₃ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht false
    have e₄ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht true
    simp only [Fintype.sum_bool, hlow, hlow', zero_comp, comp_zero, add_zero, zero_add]
      at e₁ e₂ e₃ e₄
    have he' : b'.entry d' true true ≫ e.inv = e.inv ≫ b.entry d true true := by
      rw [← cancel_epi e.hom, ← reassoc_of% he, e.hom_inv_id, e.hom_inv_id_assoc,
        Category.comp_id]
    simp only [Category.assoc, reassoc_of% e₁, reassoc_of% e₂, e₃, e₄, ← hψ,
      Preadditive.add_comp, Preadditive.comp_add, reassoc_of% r.comm_g, reassoc_of% he',
      e.hom_inv_id_assoc]
    abel
  g_f := by
    simp only [Fintype.sum_bool] at ht'
    simp [Preadditive.comp_sub, reassoc_of% r.g_f, reassoc_of% r.g_h, ← ht', add_comm]
  homotopy := by
    have e₁ := Bicone.comp_π_eq_sum (b := b) (d := d) ht false
    have e₂ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht false
    simp only [Fintype.sum_bool, hlow, comp_zero, zero_add] at e₁ e₂ ht
    have key := congrArg (fun k => b.π false ≫ k ≫ b.ι false) r.homotopy
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp]
      at key
    simp [Preadditive.sub_comp, reassoc_of% e₁, e₂, ← ht, ← key]
    abel
  g_h := by simp [reassoc_of% r.g_h]
  h_f := by simp [Preadditive.comp_sub, reassoc_of% r.h_f, reassoc_of% r.h_h]
  h_h := by simp [reassoc_of% r.h_h]

/-- The cone of a map is retracted onto the cone of the composite with the projection, when its
target is retracted. -/
def coneTarget {G : Bool → C} (b' : Bicone G) (d' : b'.pt ⟶ b'.pt)
    (ht' : ∑ i, b'.π i ≫ b'.ι i = 𝟙 b'.pt) (hlow' : b'.entry d' true false = 0)
    (hd : d ≫ d = 0) (e : F false ≅ G false)
    (he : b.entry d false false ≫ e.hom = e.hom ≫ b'.entry d' false false)
    (r : DeformationRetraction (b.entry d true true) (b'.entry d' true true))
    (hψ : e.inv ≫ b.entry d false true ≫ r.f = b'.entry d' false true) :
    DeformationRetraction d d' where
  f := b.π false ≫ e.hom ≫ b'.ι false + b.π true ≫ r.f ≫ b'.ι true
  g := b'.π false ≫ e.inv ≫ b.ι false - b'.π false ≫ e.inv ≫ b.entry d false true ≫ r.h ≫ b.ι true +
    b'.π true ≫ r.g ≫ b.ι true
  h := b.π true ≫ r.h ≫ b.ι true
  comm_f := by
    have e₁ := Bicone.comp_π_eq_sum (b := b) (d := d) ht false
    have e₂ := Bicone.comp_π_eq_sum (b := b) (d := d) ht true
    have e₃ := Bicone.ι_comp_eq_sum (b := b') (d := d') ht' false
    have e₄ := Bicone.ι_comp_eq_sum (b := b') (d := d') ht' true
    simp only [Fintype.sum_bool, hlow, hlow', zero_comp, comp_zero, add_zero, zero_add]
      at e₁ e₂ e₃ e₄
    simp only [Category.assoc, reassoc_of% e₁, reassoc_of% e₂, e₃, e₄, ← hψ,
      Preadditive.add_comp, Preadditive.comp_add, reassoc_of% r.comm_f, reassoc_of% he.symm,
      e.hom_inv_id_assoc]
    abel
  comm_g := by
    have e₁ := Bicone.comp_π_eq_sum (b := b') (d := d') ht' false
    have e₂ := Bicone.comp_π_eq_sum (b := b') (d := d') ht' true
    have e₃ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht false
    have e₄ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht true
    have q := Bicone.sum_entry_comp_entry ht hd false true
    simp only [Fintype.sum_bool, hlow, hlow', zero_comp, comp_zero, add_zero, zero_add]
      at e₁ e₂ e₃ e₄ q
    have he' : b'.entry d' false false ≫ e.inv = e.inv ≫ b.entry d false false := by
      rw [← cancel_epi e.hom, ← reassoc_of% he, e.hom_inv_id, e.hom_inv_id_assoc,
        Category.comp_id]
    have key := congrArg
      (fun k => b'.π false ≫ e.inv ≫ b.entry d false true ≫ k ≫ b.ι true) r.homotopy
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
      reassoc_of% (eq_neg_of_add_eq_zero_left q), Preadditive.neg_comp, Preadditive.comp_neg]
      at key
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, reassoc_of% e₁,
      reassoc_of% e₂, e₃, e₄, ← hψ, Preadditive.add_comp, Preadditive.comp_add,
      reassoc_of% r.comm_g, reassoc_of% he']
    rw [← key]
    abel
  g_f := by
    simp only [Fintype.sum_bool] at ht'
    simp [Preadditive.sub_comp, reassoc_of% r.g_f, reassoc_of% r.h_f, ← ht', add_comm]
  homotopy := by
    have e₁ := Bicone.comp_π_eq_sum (b := b) (d := d) ht true
    have e₂ := Bicone.ι_comp_eq_sum (b := b) (d := d) ht true
    simp only [Fintype.sum_bool, hlow, zero_comp, add_zero] at e₁ e₂ ht
    have key := congrArg (fun k => b.π true ≫ k ≫ b.ι true) r.homotopy
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp]
      at key
    simp [Preadditive.comp_sub, reassoc_of% e₁, e₂, ← ht, ← key]
    abel
  g_h := by simp [Preadditive.sub_comp, reassoc_of% r.g_h, reassoc_of% r.h_h]
  h_f := by simp [reassoc_of% r.h_f]
  h_h := by simp [reassoc_of% r.h_h]

end TwoBlocks

end DeformationRetraction

namespace Mat_

theorem comp_apply_of_unique_left {M N K : Mat_ C} (F : M ⟶ N) (G : N ⟶ K) {i : M.ι} {k : K.ι}
    (j : N.ι) (h : ∀ z, z ≠ j → F i z = 0) : (F ≫ G) i k = F i j ≫ G j k :=
  (comp_apply F G i k).trans (Finset.sum_eq_single j (fun z _ hz => by rw [h z hz, zero_comp])
    fun h => absurd (Finset.mem_univ _) h)

theorem comp_apply_of_unique_right {M N K : Mat_ C} (F : M ⟶ N) (G : N ⟶ K) {i : M.ι} {k : K.ι}
    (j : N.ι) (h : ∀ z, z ≠ j → G z k = 0) : (F ≫ G) i k = F i j ≫ G j k :=
  (comp_apply F G i k).trans (Finset.sum_eq_single j (fun z _ hz => by rw [h z hz, comp_zero])
    fun h => absurd (Finset.mem_univ _) h)

theorem sum_apply {M N : Mat_ C} {α : Type*} (s : Finset α) (F : α → (M ⟶ N)) (i : M.ι) (j : N.ι) :
    (∑ a ∈ s, F a) i j = ∑ a ∈ s, F a i j :=
  map_sum (AddMonoidHom.mk' (fun G : M ⟶ N => G i j) fun _ _ => rfl) F s

/-- A matrix raises given degrees of the summands by `n` where it is not zero. -/
def SupportedIn {M N : Mat_ C} (deg : M.ι → ℤ) (deg' : N.ι → ℤ) (n : ℤ) (F : M ⟶ N) : Prop :=
  ∀ i j, deg' j ≠ deg i + n → F i j = 0

section Support

variable {M N K : Mat_ C} {deg : M.ι → ℤ} {deg' : N.ι → ℤ} {deg'' : K.ι → ℤ} {m n : ℤ}

theorem supportedIn_zero : SupportedIn deg deg' n (0 : M ⟶ N) := fun _ _ _ => rfl

theorem supportedIn_id : SupportedIn deg deg 0 (𝟙 M) := fun i j h =>
  id_apply_of_ne M i j fun e => h (by rw [e, add_zero])

theorem SupportedIn.add {F F' : M ⟶ N} (h : SupportedIn deg deg' n F)
    (h' : SupportedIn deg deg' n F') : SupportedIn deg deg' n (F + F') := fun i j hij => by
  rw [add_apply, h i j hij, h' i j hij, add_zero]

theorem SupportedIn.neg {F : M ⟶ N} (h : SupportedIn deg deg' n F) :
    SupportedIn deg deg' n (-F) := fun i j hij =>
  (show (-F) i j = -(F i j) from rfl).trans (by rw [h i j hij, neg_zero])

theorem SupportedIn.sub {F F' : M ⟶ N} (h : SupportedIn deg deg' n F)
    (h' : SupportedIn deg deg' n F') : SupportedIn deg deg' n (F - F') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem SupportedIn.comp {F : M ⟶ N} {G : N ⟶ K} (h : SupportedIn deg deg' m F)
    (h' : SupportedIn deg' deg'' n G) {k : ℤ} (hk : m + n = k) :
    SupportedIn deg deg'' k (F ≫ G) := fun i l hil =>
  (comp_apply F G i l).trans (Finset.sum_eq_zero fun j _ => by
    by_cases hj : deg' j = deg i + m
    · rw [h' j l (by rw [hj, add_assoc, hk]; exact hil), comp_zero]
    · rw [h i j hj, zero_comp])

end Support

section Columns

variable (M N : Mat_ C) (deg : M.ι → ℤ) (deg' : N.ι → ℤ) {K : Mat_ C} (deg'' : K.ι → ℤ)

/-- The summands of degree `r`. -/
abbrev column (r : ℤ) : Mat_ C := ⟨{i : M.ι // deg i = r}, fun i => M.X i.1⟩

variable {M N}

/-- The part of a matrix from the summands of degree `r` to those of degree `s`. -/
def block (F : M ⟶ N) (r s : ℤ) : column M deg r ⟶ column N deg' s := fun i j => F i.1 j.1

theorem block_comp (F : M ⟶ N) (G : N ⟶ K) {r s t n : ℤ} (hF : SupportedIn deg deg' n F)
    (hs : r + n = s) :
    block deg deg'' (F ≫ G) r t = block deg deg' F r s ≫ block deg' deg'' G s t := by
  classical
  refine hom_ext _ _ fun i k => ?_
  refine Eq.trans ?_ (comp_apply (block deg deg' F r s) _ i k).symm
  refine (comp_apply F G i.1 k.1).trans ?_
  refine ((Finset.sum_subtype (Finset.univ.filter fun j => deg' j = s)
    (fun _ => Finset.mem_filter_univ _) fun j => F i.1 j ≫ G j k.1).symm.trans ?_).symm
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
    rw [hF i.1 j (by simpa [i.2, hs] using hj), zero_comp]

theorem block_id (r : ℤ) : block deg deg (𝟙 M) r r = 𝟙 (column M deg r) := by
  refine hom_ext _ _ fun i j => ?_
  show (𝟙 M : M ⟶ M) i.1 j.1 = _
  by_cases hij : i = j
  · subst hij
    exact (id_apply_self M _).trans (id_apply_self (column M deg r) i).symm
  · exact (id_apply_of_ne M _ _ fun e => hij (Subtype.ext e)).trans
      (id_apply_of_ne (column M deg r) i j hij).symm

/-- A deformation retraction by matrices that respect the degrees of the summands gives a
homotopy equivalence of the complexes of columns, by the blocks of its matrices. -/
theorem exists_homotopyEquiv_of_retraction {d : M ⟶ M} {d' : N ⟶ N} (R : DeformationRetraction d d')
    (hd : SupportedIn deg deg 1 d) (hd' : SupportedIn deg' deg' 1 d')
    (hf : SupportedIn deg deg' 0 R.f) (hg : SupportedIn deg' deg 0 R.g)
    (hh : SupportedIn deg deg (-1) R.h)
    (sq : ∀ r, block deg deg d r (r + 1) ≫ block deg deg d (r + 1) (r + 1 + 1) = 0)
    (sq' : ∀ r, block deg' deg' d' r (r + 1) ≫ block deg' deg' d' (r + 1) (r + 1 + 1) = 0) :
    ∃ e : HomotopyEquiv (CochainComplex.of (column M deg) (fun r => block deg deg d r (r + 1)) sq)
        (CochainComplex.of (column N deg') (fun r => block deg' deg' d' r (r + 1)) sq'),
      (∀ r, e.hom.f r = block deg deg' R.f r r) ∧ ∀ r, e.inv.f r = block deg' deg R.g r r := by
  let P := CochainComplex.of (column M deg) (fun r => block deg deg d r (r + 1)) sq
  let Q := CochainComplex.of (column N deg') (fun r => block deg' deg' d' r (r + 1)) sq'
  let φ : P ⟶ Q :=
    { f := fun r => block deg deg' R.f r r
      comm' := by
        rintro r _ (rfl : r + 1 = _)
        simp only [P, Q, CochainComplex.of_d]
        rw [← block_comp deg deg' deg' R.f d' hf (add_zero r),
          ← block_comp deg deg deg' d R.f hd rfl, R.comm_f] }
  let ψ : Q ⟶ P :=
    { f := fun r => block deg' deg R.g r r
      comm' := by
        rintro r _ (rfl : r + 1 = _)
        simp only [P, Q, CochainComplex.of_d]
        rw [← block_comp deg' deg deg R.g d hg (add_zero r),
          ← block_comp deg' deg' deg d' R.g hd' rfl, R.comm_g] }
  have hψφ : ψ ≫ φ = 𝟙 Q := HomologicalComplex.hom_ext _ _ fun r => by
    show block deg' deg R.g r r ≫ block deg deg' R.f r r = 𝟙 _
    rw [← block_comp deg' deg deg' R.g R.f hg (add_zero r), R.g_f, block_id]
  refine ⟨⟨φ, ψ, ⟨fun i j => if j + 1 = i then -block deg deg R.h i j else 0, fun i j h => if_neg h,
      fun r => ?_⟩, Homotopy.ofEq hψφ⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨r, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (r + 1) (r + 1 + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl)]
  simp only [P, CochainComplex.of_d, if_pos, HomologicalComplex.comp_f,
    HomologicalComplex.id_f, Preadditive.comp_neg, Preadditive.neg_comp]
  show block deg deg' R.f (r + 1) (r + 1) ≫ block deg' deg R.g (r + 1) (r + 1) = _
  rw [← block_comp deg deg' deg R.f R.g hf (add_zero _),
    ← block_comp deg deg deg d R.h hd rfl,
    ← block_comp deg deg deg R.h d hh (show r + 1 + -1 = r by omega)]
  refine Eq.trans ?_ (congrArg (_ + ·) (block_id deg (r + 1)))
  rw [← R.homotopy]
  ext i j
  show (R.f ≫ R.g) i.1 j.1 = -((d ≫ R.h) i.1 j.1) + -((R.h ≫ d) i.1 j.1) +
    ((R.f ≫ R.g) i.1 j.1 + ((d ≫ R.h) i.1 j.1 + (R.h ≫ d) i.1 j.1))
  abel

/-- A deformation retraction by matrices that respect the degrees of the summands makes the
complexes of columns isomorphic in the homotopy category. -/
theorem nonempty_iso_of_retraction {d : M ⟶ M} {d' : N ⟶ N} (R : DeformationRetraction d d')
    (hd : SupportedIn deg deg 1 d) (hd' : SupportedIn deg' deg' 1 d')
    (hf : SupportedIn deg deg' 0 R.f) (hg : SupportedIn deg' deg 0 R.g)
    (hh : SupportedIn deg deg (-1) R.h)
    (sq : ∀ r, block deg deg d r (r + 1) ≫ block deg deg d (r + 1) (r + 1 + 1) = 0)
    (sq' : ∀ r, block deg' deg' d' r (r + 1) ≫ block deg' deg' d' (r + 1) (r + 1 + 1) = 0) :
    Nonempty ((HomotopyCategory.quotient (Mat_ C) (ComplexShape.up ℤ)).obj
        (CochainComplex.of (column M deg) (fun r => block deg deg d r (r + 1)) sq) ≅
      (HomotopyCategory.quotient (Mat_ C) (ComplexShape.up ℤ)).obj
        (CochainComplex.of (column N deg') (fun r => block deg' deg' d' r (r + 1)) sq')) :=
  let ⟨e, _⟩ := exists_homotopyEquiv_of_retraction deg deg' R hd hd' hf hg hh sq sq'
  ⟨HomotopyCategory.isoOfHomotopyEquiv e⟩

end Columns

end Mat_

end CategoryTheory

namespace Canon

open BarNatan CategoryTheory

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} (k : Type*) [CommRing k]

/-- All states of a planar code, one summand each. -/
noncomputable abbrev allStates (hD : D.IsPlanar) : Mat_ (UndottedCob k b) :=
  ⟨Finset (Fin D.numCrossings), fun B => ⟨stateSmoothing hD B⟩⟩

/-- The matrix of the signed edges of the cube between all states. -/
noncomputable def edgeMatrix (hD : D.IsPlanar) : allStates k hD ⟶ allStates k hD :=
  fun B B' => edgeEntry k hD B B'

variable {k}

theorem supportedIn_edgeMatrix (hD : D.IsPlanar) (c : ℤ) :
    Mat_.SupportedIn (M := allStates k hD) (N := allStates k hD)
      (fun B => (B.card : ℤ) - c) (fun B => (B.card : ℤ) - c) 1 (edgeMatrix k hD) := by
  intro B B' h
  refine edgeEntry_of_not_covBy fun hc => h ?_
  obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 hc
  simp [Finset.card_insert_of_notMem ha, add_sub_right_comm]

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

open UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {k : Type*} [CommRing k]

/-- The homological degree of a state. -/
abbrev stateDegree (D : VirtualTangleDiagram b) (B : Finset (Fin D.numCrossings)) : ℤ :=
  (B.card : ℤ) - D.numNegative

/-- The matrix of all signed edges squares to zero. -/
theorem edgeMatrix_comp_self (hD : D.IsPlanar) :
    edgeMatrix k hD ≫ edgeMatrix k hD = 0 := by
  classical
  have hs := supportedIn_edgeMatrix (k := k) hD (D.numNegative : ℤ)
  refine Mat_.hom_ext _ _ fun B B'' => ?_
  refine Eq.trans ?_ (Eq.refl (0 : (allStates k hD).X B ⟶ (allStates k hD).X B''))
  by_cases hr : D.stateDegree B'' = D.stateDegree B + 1 + 1
  · have h := sum_edgeEntry_comp (k := k) hD (fun r => Equiv.refl (D.Layer r))
      (r := D.stateDegree B) ⟨B, rfl⟩ ⟨B'', hr⟩
    exact (congrFun (congrFun (Mat_.block_comp D.stateDegree D.stateDegree D.stateDegree _
      (edgeMatrix k hD) (t := D.stateDegree B + 1 + 1) hs (rfl : D.stateDegree B + 1 = _))
      ⟨B, rfl⟩) ⟨B'', hr⟩).trans h
  · exact (Mat_.SupportedIn.comp hs hs rfl) B B'' fun e => hr (e.trans (add_assoc _ _ _).symm)

theorem block_edgeMatrix_comp (hD : D.IsPlanar) (r : ℤ) :
    Mat_.block D.stateDegree D.stateDegree (edgeMatrix k hD) r (r + 1) ≫
      Mat_.block D.stateDegree D.stateDegree (edgeMatrix k hD) (r + 1) (r + 1 + 1) = 0 := by
  refine Mat_.hom_ext _ _ fun B B'' => ?_
  refine (Mat_.comp_apply (Mat_.block D.stateDegree D.stateDegree (edgeMatrix k hD) r (r + 1))
    (Mat_.block D.stateDegree D.stateDegree (edgeMatrix k hD) (r + 1) (r + 1 + 1)) B B'').trans ?_
  simp only [Mat_.block, edgeMatrix]
  exact sum_edgeEntry_comp hD (fun r => Equiv.refl (D.Layer r)) B B''

/-- The bracket is the complex of columns of the matrix of all edges. -/
theorem bracket_eq_columns (hD : D.IsPlanar) :
    D.bracket k hD = CochainComplex.of (Mat_.column (allStates k hD) D.stateDegree)
      (fun r => Mat_.block D.stateDegree D.stateDegree (edgeMatrix k hD) r (r + 1))
      (block_edgeMatrix_comp hD) := by
  unfold bracket bracketAlong Mat_.block edgeMatrix Mat_.column allStates
  rfl

/-- A deformation retraction between all the states of two planar codes whose matrices respect
the homological degrees makes the brackets isomorphic in the homotopy category. -/
theorem nonempty_bracket_iso_of_retraction (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (R : DeformationRetraction (edgeMatrix k hD) (edgeMatrix k hD'))
    (hf : Mat_.SupportedIn D.stateDegree D'.stateDegree 0 R.f)
    (hg : Mat_.SupportedIn D'.stateDegree D.stateDegree 0 R.g)
    (hh : Mat_.SupportedIn D.stateDegree D.stateDegree (-1) R.h) :
    Nonempty ((HomotopyCategory.quotient _ _).obj (D.bracket k hD) ≅
      (HomotopyCategory.quotient _ _).obj (D'.bracket k hD')) := by
  rw [bracket_eq_columns hD, bracket_eq_columns hD']
  exact Mat_.nonempty_iso_of_retraction D.stateDegree D'.stateDegree R
    (supportedIn_edgeMatrix hD _) (supportedIn_edgeMatrix hD' _) hf hg hh
    (block_edgeMatrix_comp hD) (block_edgeMatrix_comp hD')

end VirtualTangleDiagram

end Canon
