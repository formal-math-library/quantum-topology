import Canon.Other.Proofs.Category.GradedProjective.Dual
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Graded dimensions of maps between graded projective modules

Over a field, when the homogeneous parts of the algebra are finite dimensional and vanish in
sufficiently negative degrees, the maps of all degrees between two graded projective modules have a
Laurent series as graded dimension. It is additive in both modules.
-/

noncomputable section

namespace Canon.GradedProjective

open CategoryTheory

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜]

/-- A matrix of a map, with each entry in its homogeneous part. -/
def homEntries (X Y : GradedProjective 𝒜) :
    (X ⟶ Y) →ₗ[k] (i : X.index) → (j : Y.index) → ↥(𝒜 (X.deg i - Y.deg j)) where
  toFun f i j := ⟨matrix f i j, matrix_mem f i j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma homEntries_injective (X Y : GradedProjective 𝒜) : Function.Injective (homEntries X Y) :=
  fun _ _ h => hom_ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun h i) j))

lemma finiteDimensional_hom (hfin : ∀ n, (𝒜 n).FG) (X Y : GradedProjective 𝒜) :
    FiniteDimensional k (X ⟶ Y) := by
  have (n : ℤ) : Module.Finite k ↥(𝒜 n) := Module.Finite.iff_fg.2 (hfin n)
  exact FiniteDimensional.of_injective _ (homEntries_injective X Y)

lemma eq_zero_of_deg_lt {b : ℤ} (hb : ∀ n < b, 𝒜 n = ⊥) {X Y : GradedProjective 𝒜}
    (h : ∀ i j, X.deg i - Y.deg j < b) (f : X ⟶ Y) : f = 0 := by
  refine hom_ext (Matrix.ext fun i j => ?_)
  show matrix f i j = 0
  have hm := matrix_mem f i j
  rw [hb _ (h i j)] at hm
  exact (Submodule.mem_bot k).1 hm

variable (hfin : ∀ n, (𝒜 n).FG) (hbdd : ∃ b, ∀ n < b, 𝒜 n = ⊥)

include hbdd in
lemma bddBelow_support_finrank (X Y : GradedProjective 𝒜) :
    ∃ b, ∀ n < b, Module.finrank k ((shift n).obj X ⟶ Y) = 0 := by
  obtain ⟨b, hb⟩ := hbdd
  obtain ⟨cX, hcX⟩ := (Set.finite_range X.deg).bddAbove
  obtain ⟨cY, hcY⟩ := (Set.finite_range Y.deg).bddBelow
  refine ⟨b - cX + cY, fun n hn => ?_⟩
  have h (f : (shift n).obj X ⟶ Y) : f = 0 := eq_zero_of_deg_lt hb (fun i j => by
    show X.deg i + n - Y.deg j < b
    have h1 : X.deg i ≤ cX := hcX ⟨i, rfl⟩
    have h2 : cY ≤ Y.deg j := hcY ⟨j, rfl⟩
    omega) f
  have : Subsingleton ((shift n).obj X ⟶ Y) := ⟨fun f g => (h f).trans (h g).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- The graded dimension `Σ_n q ^ n dim HOM(P, Q)_n` of the maps of all degrees from `P` to `Q`,
where a map of degree `n` is a degree preserving map `P{n} ⟶ Q`. -/
def homRank (X Y : GradedProjective 𝒜) : LaurentSeries ℤ :=
  HahnSeries.ofSuppBddBelow (fun n => (Module.finrank k ((shift n).obj X ⟶ Y) : ℤ)) <| by
    obtain ⟨b, hb⟩ := bddBelow_support_finrank hbdd X Y
    exact ⟨b, fun n hn => not_lt.1 fun h => hn (by simp [hb n h])⟩

@[simp] lemma coeff_homRank (X Y : GradedProjective 𝒜) (n : ℤ) :
    (homRank hbdd X Y).coeff n = Module.finrank k ((shift n).obj X ⟶ Y) := rfl

lemma homRank_congr {X X' Y Y' : GradedProjective 𝒜} (e : X ≅ X') (e' : Y ≅ Y') :
    homRank hbdd X Y = homRank hbdd X' Y' := by
  ext n
  simp only [coeff_homRank]
  exact congrArg Nat.cast (Linear.homCongr k ((shift n).mapIso e) e').finrank_eq

/-- Maps out of a biproduct are pairs of maps. -/
def biconeHomEquiv {X X' : GradedProjective 𝒜} (b : Limits.BinaryBicone X X')
    (hb : b.IsBilimit) (Y : GradedProjective 𝒜) : (b.pt ⟶ Y) ≃ₗ[k] (X ⟶ Y) × (X' ⟶ Y) where
  toFun g := (b.inl ≫ g, b.inr ≫ g)
  invFun p := b.fst ≫ p.1 + b.snd ≫ p.2
  map_add' f g := by simp
  map_smul' c f := by simp
  left_inv g := by
    show b.fst ≫ b.inl ≫ g + b.snd ≫ b.inr ≫ g = g
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, bicone_total b hb,
      Category.id_comp]
  right_inv p := by simp

/-- Maps into a biproduct are pairs of maps. -/
def biconeHomEquiv' {Y Y' : GradedProjective 𝒜} (b : Limits.BinaryBicone Y Y')
    (hb : b.IsBilimit) (X : GradedProjective 𝒜) : (X ⟶ b.pt) ≃ₗ[k] (X ⟶ Y) × (X ⟶ Y') where
  toFun g := (g ≫ b.fst, g ≫ b.snd)
  invFun p := p.1 ≫ b.inl + p.2 ≫ b.inr
  map_add' f g := by simp
  map_smul' c f := by simp
  left_inv g := by
    show (g ≫ b.fst) ≫ b.inl + (g ≫ b.snd) ≫ b.inr = g
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, bicone_total b hb,
      Category.comp_id]
  right_inv p := by simp

include hfin in
lemma homRank_bicone_left {X X' : GradedProjective 𝒜} (b : Limits.BinaryBicone X X')
    (hb : b.IsBilimit) (Y : GradedProjective 𝒜) :
    homRank hbdd b.pt Y = homRank hbdd X Y + homRank hbdd X' Y := by
  ext n
  have := Limits.preservesBinaryBiproducts_of_preservesBiproducts (shift (𝒜 := 𝒜) n)
  have hb' := Limits.isBinaryBilimitOfPreserves (shift (𝒜 := 𝒜) n) hb
  have := finiteDimensional_hom hfin ((shift n).obj X) Y
  have := finiteDimensional_hom hfin ((shift n).obj X') Y
  have h := (biconeHomEquiv ((shift n).mapBinaryBicone b) hb' Y).finrank_eq
  rw [Module.finrank_prod] at h
  simp only [coeff_homRank, HahnSeries.coeff_add]
  exact_mod_cast h

include hfin in
lemma homRank_bicone_right (X : GradedProjective 𝒜) {Y Y' : GradedProjective 𝒜}
    (b : Limits.BinaryBicone Y Y') (hb : b.IsBilimit) :
    homRank hbdd X b.pt = homRank hbdd X Y + homRank hbdd X Y' := by
  ext n
  have := finiteDimensional_hom hfin ((shift n).obj X) Y
  have := finiteDimensional_hom hfin ((shift n).obj X) Y'
  have h := (biconeHomEquiv' b hb ((shift n).obj X)).finrank_eq
  rw [Module.finrank_prod] at h
  simp only [coeff_homRank, HahnSeries.coeff_add]
  exact_mod_cast h

/-- The biadditive map on Grothendieck groups given by `([P], [Q]) ↦ gdim HOM(P, Q)`. -/
def K0.homRankHom : K0 𝒜 →+ K0 𝒜 →+ LaurentSeries ℤ :=
  SplitK0.lift
    (fun X => SplitK0.lift (fun Y => homRank hbdd X Y)
      (fun _ _ e => homRank_congr hbdd (Iso.refl X) e)
      (fun _ _ b hb => homRank_bicone_right hfin hbdd X b hb))
    (fun X X' e => SplitK0.hom_ext fun Y => by
      simpa using homRank_congr hbdd e (Iso.refl Y))
    (fun X X' b hb => SplitK0.hom_ext fun Y =>
      (SplitK0.lift_of _ _ _ Y).trans <| (homRank_bicone_left hfin hbdd b hb Y).trans <|
        (congrArg₂ (· + ·) (SplitK0.lift_of _ _ _ Y).symm (SplitK0.lift_of _ _ _ Y).symm).trans
          rfl)

@[simp] lemma K0.homRankHom_of (X Y : GradedProjective 𝒜) :
    K0.homRankHom hfin hbdd (K0.of X) (K0.of Y) = homRank hbdd X Y :=
  (DFunLike.congr_fun (SplitK0.lift_of _ _ _ X) (SplitK0.of Y)).trans (SplitK0.lift_of _ _ _ Y)

end Canon.GradedProjective
