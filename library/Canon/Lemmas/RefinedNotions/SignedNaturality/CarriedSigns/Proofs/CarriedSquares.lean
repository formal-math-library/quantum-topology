/-
Squares of the morphisms of hat tops in a corner for carried families of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.SidedCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedCorners
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.MapEntries
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.PureTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteAssociativity

/-!
# Squares for carried circles

A biholomorphism of surfaces carries three families of circles to those of another surface, with
signs of the common points of each two of them.  Then the morphisms of hat tops in the second corner
commute with the maps of the complexes if the last two families have the same windings, and those in
the first corner if the first two have.

## Main results

* `RefinedNotions.SignedNaturality.exists_triangles_eq`: the numbers of triangles.
* `RefinedNotions.SignedNaturality.hasUpperSquare_of_triangles`: the squares of the second corner when
  the numbers of triangles are carried.
* `RefinedNotions.SignedNaturality.hasUpperSquare_of_hasCarriedSigns`,
  `RefinedNotions.SignedNaturality.hasLowerSquare_of_hasCarriedSigns`: the squares.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherProofs.FloerNaturality
open FloerAnalysis.Degeneration (Gen)
open Supplements.TriangleRatio (isTamedTriangleFamily_of_mem)
open FurtherTheory.FloerNaturality (injective_three)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Any two elements of a class are equivalent. -/
theorem rel_of_mem_class {α : Type*} (s : Setoid α) (x : α) :
    ∀ y ∈ {y | s x y}, ∀ z ∈ {z | s x z}, s y z :=
  fun _ hy _ hz => s.trans (s.symm hy) hz

variable {N N' : ℕ} {D : MultiDiagram N} {D' : MultiDiagram N'} {m : Fin D.k} {m' : Fin D'.k}
  {h : D.Surface → D'.Surface} {i j l : Fin N} {i' j' l' : Fin N'} {W : C(D.Surface, Circle)}
  {W' : C(D'.Surface, Circle)} {F : Set (Fin D.d → Circle → D.Surface)}
  {F' : Set (Fin D'.d → Circle → D'.Surface)} {p : D.Generator i j → ℤˣ}
  {q : D.Generator j l → ℤˣ} {r : D.Generator i l → ℤˣ} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Δ : MultiAnalyticData D} {Δ' : MultiAnalyticData D'} {J : Fin N → Fin N → D.PathOn}
  {J' : Fin N' → Fin N' → D'.PathOn} {K : D.FamilyOn} {L : D'.FamilyOn} {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l}

section Triangles

variable (hij' : i' ≠ j') (hjl' : j' ≠ l') (hil' : i' ≠ l')
  (H₁ : HasCarriedSigns h (D.curve i) (D.curve j) (classTwist W F) p (D'.curve i') (D'.curve j')
    (classTwist W' F'))
  (H₂ : HasCarriedSigns h (D.curve j) (D.curve l) (classTwist W F) q (D'.curve j') (D'.curve l')
    (classTwist W' F'))
  (H₃ : HasCarriedSigns h (D.curve i) (D.curve l) (classTwist W F) r (D'.curve i') (D'.curve l')
    (classTwist W' F'))
  (hw : h (D.w m) = D'.w m') (hk : D.k = 1) (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
  (h₂ : Δ.IsRegularPath 3 j l hjl (J j l)) (h₃ : Δ.IsRegularPath 3 i l hil (J i l))
  (hK : Δ.IsRegularFamily 3 J i j l K) (hL : Δ'.IsRegularFamily 3 J' i' j' l' L)
  (hKL : ∀ z, IntertwinesPaths h (fun _ => K z) fun _ => L z)
  (hs : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
    windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve j)))
include hij' hjl' hil' H₁ H₂ H₃ hw hk h₁ h₂ h₃ hK hL hKL hs

/-- **The numbers of triangles** are carried with the signs of the corners. -/
theorem exists_triangles_eq {A : Set (D.Generator i j)} {B : Set (D.Generator j l)}
    {C : Set (D.Generator i l)}
    (hA : ∀ x ∈ A, ∀ x' ∈ A, joinedPoints (D.curve i) (D.curve j) x x')
    (hB : ∀ y ∈ B, ∀ y' ∈ B, joinedPoints (D.curve j) (D.curve l) y y')
    (hC : ∀ v ∈ C, ∀ v' ∈ C, joinedPoints (D.curve i) (D.curve l) v v') {δ : ZMod 2}
    (hδ : ∀ x ∈ A, ∀ x' : D'.Generator i' j', Carries h x.1 x'.1 →
      (absoluteRule _ _).parity (D'.curve i') (D'.curve j') x' =
        (absoluteRule _ _).parity (D.curve i) (D.curve j) x + δ) :
    ∃ κ : ℤˣ, ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ⦃x' : D'.Generator i' j'⦄ ⦃y' : D'.Generator j' l'⦄
      ⦃v' : D'.Generator i' l'⦄, Carries h x.1 x'.1 → Carries h y.1 y'.1 → Carries h v.1 v'.1 →
      ((absoluteRule _ _).twist (classTwist W' F')).triangles m' L x' y' v' =
        (κ * (p x * q y * r v) *
          ((-1) ^ ((absoluteRule _ _).parity (D.curve j) (D.curve l) y).val) ^ δ.val : ℤˣ) *
        ((absoluteRule _ _).twist (classTwist W F)).triangles m K x y v := by
  have hC₀ := (areCrossing_comp_curve (D := D) (injective_three hij hjl hil)).three
    (i := 0) (j := 1) (l := 2) (by decide) (by decide)
  have hC₁ := (areCrossing_comp_curve (D := D') (injective_three hij' hjl' hil')).three
    (i := 0) (j := 1) (l := 2) (by decide) (by decide)
  obtain ⟨κ, hκ⟩ := exists_levelCount_triangle_eq hij hjl hil h₁.path h₂.path h₃.path hk hs hA hB hC
    H₁ H₂ H₃ hC₀ hC₁ hδ
  exact ⟨κ, fun x hx y hy v hv x' y' v' hx' hy' hv' => hκ x hx y hy v hv hx' hy' hv' K
    (hK.2.imp fun _ h => h.2) L (isTamedTriangleFamily_of_mem Δ' (hL.2.imp fun _ h => h.2)) hKL _ _
      hw⟩

/-- Points that are carried to those of a triangle are joined by triangles. -/
theorem nonempty_triClass_of_carried {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {x' : D'.Generator i' j'} {y' : D'.Generator j' l'}
    {v' : D'.Generator i' l'} (hx : Carries h x.1 x'.1) (hy : Carries h y.1 y'.1)
    (hv : Carries h v.1 v'.1)
    (hne : ((absoluteRule _ _).twist (classTwist W' F')).triangles m' L x' y' v' ≠ 0) :
    Nonempty (D.TriClass x y v) := by
  obtain ⟨δ, hδ⟩ := H₁.exists_parity_eq_add (StatementNotions.isTamedPath_of_mem Δ hij h₁.path)
    (rel_of_mem_class (joinedPoints _ _) x)
  obtain ⟨κ, hκ⟩ := exists_triangles_eq hij' hjl' hil' H₁ H₂ H₃ hw hk h₁ h₂ h₃ hK hL hKL hs
    (rel_of_mem_class _ x) (rel_of_mem_class _ y) (rel_of_mem_class _ v) hδ
  rw [hκ x ((joinedPoints _ _).refl x) y ((joinedPoints _ _).refl y) v ((joinedPoints _ _).refl v)
    hx hy hv] at hne
  exact SignRule.nonempty_triClass_of_triangles_ne_zero (right_ne_zero_of_mul hne)

end Triangles

section Squares

variable {hij' : i' ≠ j'} {hjl' : j' ≠ l'} {hil' : i' ≠ l'}
  (H₁ : HasCarriedSigns h (D.curve i) (D.curve j) (classTwist W F) p (D'.curve i') (D'.curve j')
    (classTwist W' F'))
  (H₂ : HasCarriedSigns h (D.curve j) (D.curve l) (classTwist W F) q (D'.curve j') (D'.curve l')
    (classTwist W' F'))
  (H₃ : HasCarriedSigns h (D.curve i) (D.curve l) (classTwist W F) r (D'.curve i') (D'.curve l')
    (classTwist W' F'))
  (hw : h (D.w m) = D'.w m') (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
  (h₂ : Δ.IsRegularPath 3 j l hjl (J j l)) (h₃ : Δ.IsRegularPath 3 i l hil (J i l))
  (hK : Δ.IsRegularFamily 3 J i j l K) (h₁' : Δ'.IsRegularPath 3 i' j' hij' (J' i' j'))
  (h₂' : Δ'.IsRegularPath 3 j' l' hjl' (J' j' l')) (h₃' : Δ'.IsRegularPath 3 i' l' hil' (J' i' l'))
  (hL : Δ'.IsRegularFamily 3 J' i' j' l' L) (hi₁ : IntertwinesPaths h (J i j) (J' i' j'))
  (hi₂ : IntertwinesPaths h (J j l) (J' j' l')) (hi₃ : IntertwinesPaths h (J i l) (J' i' l'))
include H₁ H₂ H₃ hw h₁ h₂ h₃ hK h₁' h₂' h₃' hL hi₁ hi₂ hi₃

/-- **Squares of the second corner** when the numbers of triangles are carried with the signs of the
corners, up to signs of the odd points of the second corner and one sign for every two classes. -/
theorem hasUpperSquare_of_triangles {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    {S₁' : Set (D'.Generator i' j')} {S₃' : Set (D'.Generator i' l')} (C : IsUpperCorner D m S₁ S₃)
    (C' : IsUpperCorner D' m' S₁' S₃')
    (hS : ∀ y ∈ torsionGenerators D m j l, ∀ ⦃x v⦄, D.TriClass x y v → x ∈ S₁ → ∀ v' ∈ S₃',
      Carries h v.1 v'.1 → v ∈ S₃)
    (hN : ∀ x₀ v₀, ∃ (κ : ℤˣ) (δ : ℕ), ∀ x, joinedPoints (D.curve i) (D.curve j) x₀ x →
      ∀ y ∈ torsionGenerators D m j l, ∀ v, joinedPoints (D.curve i) (D.curve l) v₀ v →
      ∀ ⦃x' : D'.Generator i' j'⦄ ⦃y' : D'.Generator j' l'⦄ ⦃v' : D'.Generator i' l'⦄,
      Carries h x.1 x'.1 → Carries h y.1 y'.1 → Carries h v.1 v'.1 →
      ((absoluteRule _ _).twist (classTwist W' F')).triangles m' L x' y' v' =
        (κ * (p x * q y * r v) *
          ((-1) ^ ((absoluteRule _ _).parity (D.curve j) (D.curve l) y).val) ^ δ : ℤˣ) *
        ((absoluteRule _ _).twist (classTwist W F)).triangles m K x y v)
    {ι₁ : S₁ → S₁'} {ι₃ : S₃ → S₃'} (hι₁ : ∀ x, Carries h x.1.1 (ι₁ x).1.1)
    (hι₃ : ∀ x, Carries h x.1.1 (ι₃ x).1.1) {θ : torsionGenerators D m j l →₀ ℤ}
    (hθ : ((absoluteRule _ _).twist (classTwist W F)).IsHatTop m (J j l) θ) :
    SignRule.HasUpperSquare ((absoluteRule _ _).twist (classTwist W F))
      ((absoluteRule _ _).twist (classTwist W' F')) m m' hjl hjl' ι₁ ι₃ (fun x => p x.1)
      (fun x => r x.1) Δ Δ' (J i j) (J i l) (J' i' j') (J' i' l') := by
  have hk := C.product.one
  have hk' := C'.product.one
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have : Finite (D'.Generator i' j') := (D'.pair i' j' hij').finite_generator
  have : Finite (D'.Generator j' l') := (D'.pair j' l' hjl').finite_generator
  have : Finite (D'.Generator i' l') := (D'.pair i' l' hil').finite_generator
  have t₁ := StatementNotions.isTamedPath_of_mem Δ hij h₁.path
  have t₂ := StatementNotions.isTamedPath_of_mem Δ hjl h₂.path
  have t₃ := StatementNotions.isTamedPath_of_mem Δ hil h₃.path
  have t₁' := StatementNotions.isTamedPath_of_mem Δ' hij' h₁'.path
  have t₂' := StatementNotions.isTamedPath_of_mem Δ' hjl' h₂'.path
  have t₃' := StatementNotions.isTamedPath_of_mem Δ' hil' h₃'.path
  obtain ⟨θ, hθ, n, hn⟩ := hθ.exists_parity (isLawful_twist_absoluteRule _ _) h₂
  obtain ⟨ι₂, hb₂, hι₂⟩ := H₂.exists_torsion hw hk hk' hjl hjl'
  have hθ' := H₂.isHatTop hw t₂ t₂' hi₂ hk hk' hjl hjl' hι₂ hθ
  have k₁ := H₁.isCarriedBy (m := m) hw t₁ t₁' hi₁ hij' C.product.fst.closed hι₁
  have k₃ := H₃.isCarriedBy (m := m) hw t₃ t₃' hi₃ hil' C.product.top.closed hι₃
  have f := (isLawful_twist_absoluteRule (classTwist W F) m).isMap_upperMap C h₁ h₂ h₃ hK
    hθ.hasOneTorsionClass hθ.map_eq_zero
  have f' := (isLawful_twist_absoluteRule (classTwist W' F') m').isMap_upperMap C' h₁' h₂' h₃' hL
    hθ'.hasOneTorsionClass hθ'.map_eq_zero
  refine ⟨k₁, k₃, _, _, ⟨J j l, K, θ, f, h₂, SignRule.isRegularFamily_congr
      (trianglePaths_fst _ _ _ hjl).symm (trianglePaths_snd _ _ _ hij).symm
        (trianglePaths_top _ _ _).symm hK, hθ, rfl⟩,
    ⟨J' j' l', L, _, f', h₂', SignRule.isRegularFamily_congr
      (trianglePaths_fst _ _ _ hjl').symm (trianglePaths_snd _ _ _ hij').symm
        (trianglePaths_top _ _ _).symm hL, hθ', rfl⟩,
    k₁.hom_comp_eq_of_entries k₃ f f' (fun x₀ v₀ => ?_) fun x v hv => ?_⟩
  · obtain ⟨κ, δ, hκ⟩ := hN x₀.1 v₀.1
    refine ⟨κ * ((-1) ^ n.val) ^ δ, fun x v hx hv => ?_⟩
    refine (SignRule.upperMap_single_apply _ _ _ _).trans ((finsum_eq_mul_of_bijective hb₂
      fun y => ?_).trans (congrArg (_ * ·) (SignRule.upperMap_single_apply _ _ _ _)).symm)
    rw [signedChains_apply hb₂.1, hκ x.1 hx y.1 y.2 v.1 hv (hι₁ x) (hι₂ y) (hι₃ v)]
    by_cases hy : θ y = 0
    · simp only [hy, zero_mul, mul_zero]
    · rw [show (absoluteRule _ _).parity _ _ y.1 = n from hn y hy]
      push_cast
      linear_combination (κ * p x.1 * r v.1 * ((-1) ^ n.val) ^ δ * θ y *
        SignRule.triangles _ m K x.1 y.1 v.1) * Int.units_coe_mul_self (q y.1)
  · obtain ⟨y', hy'⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero
      ((SignRule.upperMap_single_apply _ _ _ _).symm.trans_ne hv))
    obtain ⟨y, rfl⟩ := hb₂.2 y'
    obtain ⟨e, he⟩ := H₃.exists_equiv
    obtain ⟨v₀, hv₀⟩ := e.surjective v.1
    obtain ⟨κ, δ, hκ⟩ := hN x.1 v₀
    have hne := right_ne_zero_of_mul hy'
    rw [hκ x.1 ((joinedPoints _ _).refl _) y.1 y.2 v₀ ((joinedPoints _ _).refl _) (hι₁ x) (hι₂ y)
      ((he _ _).2 hv₀)] at hne
    obtain ⟨ψ⟩ := SignRule.nonempty_triClass_of_triangles_ne_zero (right_ne_zero_of_mul hne)
    exact ⟨⟨v₀, hS y.1 y.2 ψ x.2 v.1 v.2 ((he _ _).2 hv₀)⟩,
      Subtype.ext (((he _ _).1 (hι₃ _)).symm.trans hv₀)⟩

variable (hKL : ∀ z, IntertwinesPaths h (fun _ => K z) fun _ => L z)
include hKL

/-- **Squares of the second corner** for carried signs. -/
theorem hasUpperSquare_of_hasCarriedSigns {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    {S₁' : Set (D'.Generator i' j')} {S₃' : Set (D'.Generator i' l')} (C : IsUpperCorner D m S₁ S₃)
    (C' : IsUpperCorner D' m' S₁' S₃')
    (hS : ∀ y ∈ torsionGenerators D m j l, ∀ ⦃x v⦄, D.TriClass x y v → x ∈ S₁ → v ∈ S₃)
    (hs : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
      windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve j)))
    {ι₁ : S₁ → S₁'} {ι₃ : S₃ → S₃'} (hι₁ : ∀ x, Carries h x.1.1 (ι₁ x).1.1)
    (hι₃ : ∀ x, Carries h x.1.1 (ι₃ x).1.1) {θ : torsionGenerators D m j l →₀ ℤ}
    (hθ : ((absoluteRule _ _).twist (classTwist W F)).IsHatTop m (J j l) θ) :
    SignRule.HasUpperSquare ((absoluteRule _ _).twist (classTwist W F))
      ((absoluteRule _ _).twist (classTwist W' F')) m m' hjl hjl' ι₁ ι₃ (fun x => p x.1)
      (fun x => r x.1) Δ Δ' (J i j) (J i l) (J' i' j') (J' i' l') := by
  refine hasUpperSquare_of_triangles H₁ H₂ H₃ hw h₁ h₂ h₃ hK h₁' h₂' h₃' hL hi₁ hi₂ hi₃ C C'
    (fun y hy x v ψ hx _ _ _ => hS y hy ψ hx) (fun x₀ v₀ => ?_) hι₁ hι₃ hθ
  obtain ⟨δ, hδ⟩ := H₁.exists_parity_eq_add (StatementNotions.isTamedPath_of_mem Δ hij h₁.path)
    (rel_of_mem_class (joinedPoints _ _) x₀)
  obtain ⟨κ, hκ⟩ := exists_triangles_eq hij' hjl' hil' H₁ H₂ H₃ hw C.product.one h₁ h₂ h₃ hK hL hKL
    hs (rel_of_mem_class _ x₀) (B := torsionGenerators D m j l) (fun y hy y' hy' =>
      joinedPoints_of_hasOneTorsionClass hθ.hasOneTorsionClass ⟨y, hy⟩ ⟨y', hy'⟩)
    (rel_of_mem_class _ v₀) hδ
  exact ⟨κ, δ.val, hκ⟩

/-- **Squares of the first corner** for carried signs. -/
theorem hasLowerSquare_of_hasCarriedSigns {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    {S₂' : Set (D'.Generator j' l')} {S₃' : Set (D'.Generator i' l')} (C : IsLowerCorner D m S₂ S₃)
    (C' : IsLowerCorner D' m' S₂' S₃')
    (hS : ∀ x ∈ torsionGenerators D m i j, ∀ ⦃y v⦄, D.TriClass x y v → y ∈ S₂ → v ∈ S₃)
    (hs : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
      windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve j)))
    {ι₂ : S₂ → S₂'} {ι₃ : S₃ → S₃'} (hι₂ : ∀ x, Carries h x.1.1 (ι₂ x).1.1)
    (hι₃ : ∀ x, Carries h x.1.1 (ι₃ x).1.1) {θ : torsionGenerators D m i j →₀ ℤ}
    (hθ : ((absoluteRule _ _).twist (classTwist W F)).IsHatTop m (J i j) θ) :
    SignRule.HasLowerSquare ((absoluteRule _ _).twist (classTwist W F))
      ((absoluteRule _ _).twist (classTwist W' F')) m m' hij hij' ι₂ ι₃ (fun x => q x.1)
      (fun x => r x.1) Δ Δ' (J j l) (J i l) (J' j' l') (J' i' l') := by
  have hk := C.product.one
  have hk' := C'.product.one
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have : Finite (D'.Generator i' j') := (D'.pair i' j' hij').finite_generator
  have : Finite (D'.Generator j' l') := (D'.pair j' l' hjl').finite_generator
  have : Finite (D'.Generator i' l') := (D'.pair i' l' hil').finite_generator
  have t₁ := StatementNotions.isTamedPath_of_mem Δ hij h₁.path
  have t₂ := StatementNotions.isTamedPath_of_mem Δ hjl h₂.path
  have t₃ := StatementNotions.isTamedPath_of_mem Δ hil h₃.path
  have t₁' := StatementNotions.isTamedPath_of_mem Δ' hij' h₁'.path
  have t₂' := StatementNotions.isTamedPath_of_mem Δ' hjl' h₂'.path
  have t₃' := StatementNotions.isTamedPath_of_mem Δ' hil' h₃'.path
  obtain ⟨n, hn⟩ := hθ.exists_hasParity (isLawful_twist_absoluteRule _ _) h₁
  obtain ⟨ι₁, hb₁, hι₁⟩ := H₁.exists_torsion hw hk hk' hij hij'
  have hθ' := H₁.isHatTop hw t₁ t₁' hi₁ hk hk' hij hij' hι₁ hθ
  have hA : ∀ y ∈ torsionGenerators D m i j, ∀ y' ∈ torsionGenerators D m i j,
      joinedPoints (D.curve i) (D.curve j) y y' := fun y hy y' hy' =>
    joinedPoints_of_hasOneTorsionClass hθ.hasOneTorsionClass ⟨y, hy⟩ ⟨y', hy'⟩
  obtain ⟨δ, hδ⟩ := H₁.exists_parity_eq_add t₁ hA
  have hn' := H₁.hasParity hw t₁ t₁' hi₁ hij' C.product.fst.closed hb₁ hι₁
    (fun x => hδ x.1 x.2 _ (hι₁ x)) hn
  have k₂ := H₂.isCarriedBy (m := m) hw t₂ t₂' hi₂ hjl' C.product.snd.closed hι₂
  have k₃ := H₃.isCarriedBy (m := m) hw t₃ t₃' hi₃ hil' C.product.top.closed hι₃
  have f := (isLawful_twist_absoluteRule (classTwist W F) m).isMap_lowerMap C h₁ h₂ h₃ hK
    hθ.hasOneTorsionClass hθ.map_eq_zero n
  have f' := (isLawful_twist_absoluteRule (classTwist W' F') m').isMap_lowerMap C' h₁' h₂' h₃' hL
    hθ'.hasOneTorsionClass hθ'.map_eq_zero (n + δ.val)
  refine ⟨k₂, k₃, _, _, ⟨J i j, K, θ, n, f, h₁, SignRule.isRegularFamily_congr
      (trianglePaths_fst _ _ _ hjl).symm (trianglePaths_snd _ _ _ hij).symm
        (trianglePaths_top _ _ _).symm hK, hθ, hn, rfl⟩,
    ⟨J' i' j', L, _, _, f', h₁', SignRule.isRegularFamily_congr
      (trianglePaths_fst _ _ _ hjl').symm (trianglePaths_snd _ _ _ hij').symm
        (trianglePaths_top _ _ _).symm hL, hθ', hn', rfl⟩,
    k₂.hom_comp_eq_of_entries k₃ f f' (fun y₀ v₀ => ?_) fun y v hv => ?_⟩
  · obtain ⟨δ₂, hδ₂⟩ := H₂.exists_parity_eq_add t₂ (rel_of_mem_class (joinedPoints _ _) y₀.1)
    obtain ⟨κ, hκ⟩ := exists_triangles_eq hij' hjl' hil' H₁ H₂ H₃ hw hk h₁ h₂ h₃ hK hL hKL hs
      hA (rel_of_mem_class _ y₀.1) (rel_of_mem_class _ v₀.1) hδ
    refine ⟨κ * (-1) ^ (((n + δ.val : ℕ) : ZMod 2) * δ₂).val, fun y v hy hv => ?_⟩
    refine (SignRule.lowerMap_single_apply _ _ _ _ _).trans ((finsum_eq_mul_of_bijective hb₁
      fun x => ?_).trans (congrArg (_ * ·) (SignRule.lowerMap_single_apply _ _ _ _ _)).symm)
    rw [signedChains_apply hb₁.1, hκ x.1 x.2 y.1 hy v.1 hv (hι₁ x) (hι₂ y) (hι₃ v)]
    have e : ∀ n δ s δ₂ : ZMod 2, (-1 : ℤ) ^ ((n + δ) * (s + δ₂)).val * ((-1) ^ s.val) ^ δ.val =
        (-1) ^ ((n + δ) * δ₂).val * (-1) ^ (n * s).val := by decide
    have e' := e n δ ((absoluteRule _ _).parity _ _ y.1) δ₂
    have e₂ : ((absoluteRule _ _).twist (classTwist W' F')).parity (D'.curve j') (D'.curve l')
        (ι₂ y).1 = (absoluteRule _ _).parity _ _ y.1 + δ₂ := hδ₂ y.1 hy _ (hι₂ y)
    have e₃ : ((absoluteRule _ _).twist (classTwist W F)).parity _ _ y.1 =
      (absoluteRule _ _).parity _ _ y.1 := rfl
    rw [e₂, e₃]
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination (θ x * κ * q y.1 * r v.1 * SignRule.triangles _ m K x.1 y.1 v.1) *
      (e' + (-1) ^ ((n + δ) * ((absoluteRule _ _).parity _ _ y.1 + δ₂)).val *
        ((-1) ^ ((absoluteRule _ _).parity _ _ y.1).val) ^ δ.val * Int.units_coe_mul_self (p x.1))
  · obtain ⟨x', hx'⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero
      ((SignRule.lowerMap_single_apply _ _ _ _ _).symm.trans_ne hv))
    obtain ⟨x, rfl⟩ := hb₁.2 x'
    obtain ⟨e, he⟩ := H₃.exists_equiv
    obtain ⟨v₀, hv₀⟩ := e.surjective v.1
    obtain ⟨ψ⟩ := nonempty_triClass_of_carried hij' hjl' hil' H₁ H₂ H₃ hw hk h₁ h₂ h₃ hK hL hKL hs
      (hι₁ x) (hι₂ y) ((he _ _).2 hv₀) (right_ne_zero_of_mul (right_ne_zero_of_mul hx'))
    exact ⟨⟨v₀, hS x.1 x.2 ψ y.2⟩, Subtype.ext (((he _ _).1 (hι₃ _)).symm.trans hv₀)⟩

end Squares

end RefinedNotions.SignedNaturality
