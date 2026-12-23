import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Prism
import Canon.Other.Proofs.LinkHomology.Spectrum.SteenrodSquare
import Mathlib.Algebra.CharP.Two

/-!
# Relative cochains modulo two

Cochains modulo two that vanish on the simplices lying in some member of a family of subsets,
their cocycles and coboundaries, pullback along maps, the prism of a homotopy, and the behaviour
of the second Steenrod square under pullback.
-/

noncomputable section

open Finset

namespace Canon.ModTwoCochain

open Canon.LinkHomology

/-- A cochain modulo two: a function of singular simplices. -/
abbrev Cochain (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  SingularSimplex X n → ZMod 2

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {m n : ℕ}

theorem add_self_eq_zero (f : Cochain X n) : f + f = 0 :=
  ZModModule.add_self f

/-- Evaluation on a boundary is evaluation of the coboundary. -/
theorem evalChain_singularBoundary (f : Cochain X n) (c : singularChains X (n + 1)) :
    evalChain f (singularBoundary X n c) = evalChain (modTwoCoboundary X n f) c := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (evalChain f).comp (singularBoundary X n))
    (g := evalChain (modTwoCoboundary X n f)) fun σ => ?_) c
  simp only [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, map_zsmul,
    evalChain_toChain, modTwoCoboundary_apply]
  refine sum_congr rfl fun i _ => ?_
  rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> rw [h]
  · exact one_zsmul _
  · rw [neg_one_zsmul, ZModModule.neg_eq_self]

/-- The coboundary squares to zero. -/
theorem coboundary_coboundary (f : Cochain X n) :
    modTwoCoboundary X (n + 1) (modTwoCoboundary X n f) = 0 := by
  funext σ
  rw [← evalChain_toChain (modTwoCoboundary X (n + 1) (modTwoCoboundary X n f)) σ,
    ← evalChain_singularBoundary, ← evalChain_singularBoundary, singularBoundary_boundary,
    map_zero, Pi.zero_apply]

/-- A simplex lies in a member of the family. -/
def IsSmall (𝒜 : Set (Set X)) (σ : SingularSimplex X n) : Prop :=
  ∃ A ∈ 𝒜, Set.range σ ⊆ A

theorem IsSmall.face {𝒜 : Set (Set X)} {σ : SingularSimplex X (n + 1)} (h : IsSmall 𝒜 σ)
    (i : Fin (n + 2)) : IsSmall 𝒜 (σ.face i) := by
  obtain ⟨A, hA, hσ⟩ := h
  exact ⟨A, hA, (Set.range_comp_subset_range _ σ).trans hσ⟩

@[simp]
theorem isSmall_singleton {A : Set X} {σ : SingularSimplex X n} :
    IsSmall {A} σ ↔ Set.range σ ⊆ A := by
  simp [IsSmall]

@[simp]
theorem isSmall_pair {A B : Set X} {σ : SingularSimplex X n} :
    IsSmall {A, B} σ ↔ Set.range σ ⊆ A ∨ Set.range σ ⊆ B := by
  simp [IsSmall]

/-- A cochain relative to a family: it vanishes on the simplices lying in a member. -/
def IsRelCochain (𝒜 : Set (Set X)) (f : Cochain X n) : Prop :=
  ∀ σ, IsSmall 𝒜 σ → f σ = 0

variable {𝒜 : Set (Set X)} {ℬ : Set (Set Y)} {f g : Cochain X n}

theorem IsRelCochain.zero : IsRelCochain 𝒜 (0 : Cochain X n) :=
  fun _ _ => rfl

theorem IsRelCochain.add (hf : IsRelCochain 𝒜 f) (hg : IsRelCochain 𝒜 g) :
    IsRelCochain 𝒜 (f + g) :=
  fun σ h => by rw [Pi.add_apply, hf σ h, hg σ h, add_zero]

theorem IsRelCochain.coboundary (hf : IsRelCochain 𝒜 f) :
    IsRelCochain 𝒜 (modTwoCoboundary X n f) := fun σ h => by
  rw [modTwoCoboundary_apply]
  exact sum_eq_zero fun i _ => hf _ (h.face i)

theorem IsRelCochain.cupOmitting {p q : ℕ} (k : ℕ) {f : Cochain X p}
    (hf : IsRelCochain 𝒜 f) (g : Cochain X q) (n : ℕ) :
    IsRelCochain 𝒜 (LinkHomology.cupOmitting k f g n) := fun σ h => by
  rw [LinkHomology.cupOmitting, CupI.pairSum]
  refine sum_eq_zero fun U _ => mul_eq_zero_of_left ?_ _
  unfold valueOnFace
  split_ifs
  · obtain ⟨A, hA, hσ⟩ := h
    exact hf _ ⟨A, hA, (Set.range_comp_subset_range _ σ).trans hσ⟩
  · rfl

/-- A relative cocycle. -/
def IsRelCocycle (𝒜 : Set (Set X)) (f : Cochain X n) : Prop :=
  IsRelCochain 𝒜 f ∧ modTwoCoboundary X n f = 0

/-- A coboundary of a relative cochain; in degree zero only zero is one. -/
def IsRelCoboundary (𝒜 : Set (Set X)) : {n : ℕ} → Cochain X n → Prop
  | 0, f => f = 0
  | n + 1, f => ∃ g : Cochain X n, IsRelCochain 𝒜 g ∧ modTwoCoboundary X n g = f

theorem IsRelCocycle.add (hf : IsRelCocycle 𝒜 f) (hg : IsRelCocycle 𝒜 g) :
    IsRelCocycle 𝒜 (f + g) :=
  ⟨hf.1.add hg.1, by rw [map_add, hf.2, hg.2, add_zero]⟩

theorem IsRelCoboundary.zero : IsRelCoboundary 𝒜 (0 : Cochain X n) := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, .zero, map_zero _⟩

theorem IsRelCoboundary.add (hf : IsRelCoboundary 𝒜 f) (hg : IsRelCoboundary 𝒜 g) :
    IsRelCoboundary 𝒜 (f + g) := by
  cases n with
  | zero =>
    rw [show f = 0 from hf, show g = 0 from hg]
    exact add_zero (0 : Cochain X 0)
  | succ n =>
    obtain ⟨a, ha, rfl⟩ := hf
    obtain ⟨b, hb, rfl⟩ := hg
    exact ⟨a + b, ha.add hb, map_add _ _ _⟩

theorem IsRelCoboundary.of_add (h : IsRelCoboundary 𝒜 (f + g)) (hg : IsRelCoboundary 𝒜 g) :
    IsRelCoboundary 𝒜 f := by
  have := h.add hg
  rwa [add_assoc, add_self_eq_zero, add_zero] at this

theorem IsRelCoboundary.isRelCocycle (hf : IsRelCoboundary 𝒜 f) : IsRelCocycle 𝒜 f := by
  cases n with
  | zero => rw [show f = 0 from hf]; exact ⟨.zero, map_zero _⟩
  | succ n =>
    obtain ⟨a, ha, rfl⟩ := hf
    exact ⟨ha.coboundary, coboundary_coboundary a⟩

/-- The pullback of a cochain along a map. -/
def pullback (φ : C(X, Y)) (g : Cochain Y n) : Cochain X n :=
  fun σ => g (φ.comp σ)

theorem pullback_add (φ : C(X, Y)) (g g' : Cochain Y n) :
    pullback φ (g + g') = pullback φ g + pullback φ g' :=
  rfl

theorem pullback_id (g : Cochain X n) : pullback (ContinuousMap.id X) g = g :=
  rfl

theorem pullback_comp (ψ : C(Y, Z)) (φ : C(X, Y)) (g : Cochain Z n) :
    pullback (ψ.comp φ) g = pullback φ (pullback ψ g) :=
  rfl

theorem coboundary_pullback (φ : C(X, Y)) (g : Cochain Y n) :
    modTwoCoboundary X n (pullback φ g) = pullback φ (modTwoCoboundary Y n g) := by
  funext σ
  simp only [pullback, modTwoCoboundary_apply]
  rfl

theorem cupOmitting_pullback {p q : ℕ} (φ : C(X, Y)) (k : ℕ) (f : Cochain Y p) (g : Cochain Y q)
    (n : ℕ) :
    cupOmitting k (pullback φ f) (pullback φ g) n = pullback φ (cupOmitting k f g n) :=
  rfl

/-- Each member of the first family is carried into a member of the second. -/
def MapsFamily (φ : C(X, Y)) (𝒜 : Set (Set X)) (ℬ : Set (Set Y)) : Prop :=
  ∀ A ∈ 𝒜, ∃ B ∈ ℬ, Set.MapsTo φ A B

theorem mapsFamily_singleton {φ : C(X, Y)} {A : Set X} {B : Set Y} (h : Set.MapsTo φ A B) :
    MapsFamily φ {A} {B} :=
  fun _ hA => ⟨B, rfl, Set.mem_singleton_iff.1 hA ▸ h⟩

theorem MapsFamily.isSmall {φ : C(X, Y)} (h : MapsFamily φ 𝒜 ℬ) {σ : SingularSimplex X n}
    (hσ : IsSmall 𝒜 σ) : IsSmall ℬ (φ.comp σ) := by
  obtain ⟨A, hA, hσA⟩ := hσ
  obtain ⟨B, hB, hAB⟩ := h A hA
  exact ⟨B, hB, Set.range_subset_iff.2 fun t => hAB (hσA ⟨t, rfl⟩)⟩

theorem MapsFamily.comp {φ : C(X, Y)} {ψ : C(Y, Z)} {𝒞 : Set (Set Z)} (h : MapsFamily φ 𝒜 ℬ)
    (h' : MapsFamily ψ ℬ 𝒞) : MapsFamily (ψ.comp φ) 𝒜 𝒞 := by
  intro A hA
  obtain ⟨B, hB, hAB⟩ := h A hA
  obtain ⟨C, hC, hBC⟩ := h' B hB
  exact ⟨C, hC, hBC.comp hAB⟩

theorem IsRelCochain.pullback {φ : C(X, Y)} (h : MapsFamily φ 𝒜 ℬ) {g : Cochain Y n}
    (hg : IsRelCochain ℬ g) : IsRelCochain 𝒜 (ModTwoCochain.pullback φ g) :=
  fun _ hσ => hg _ (h.isSmall hσ)

theorem IsRelCocycle.pullback {φ : C(X, Y)} (h : MapsFamily φ 𝒜 ℬ) {g : Cochain Y n}
    (hg : IsRelCocycle ℬ g) : IsRelCocycle 𝒜 (ModTwoCochain.pullback φ g) :=
  ⟨hg.1.pullback h, by
    rw [coboundary_pullback, hg.2]
    rfl⟩

theorem IsRelCoboundary.pullback {φ : C(X, Y)} (h : MapsFamily φ 𝒜 ℬ) {g : Cochain Y n}
    (hg : IsRelCoboundary ℬ g) : IsRelCoboundary 𝒜 (ModTwoCochain.pullback φ g) := by
  cases n with
  | zero => rw [show g = 0 from hg]; rfl
  | succ n =>
    obtain ⟨a, ha, rfl⟩ := hg
    exact ⟨_, ha.pullback h, coboundary_pullback φ a⟩

/-- Every relative cocycle of degree `n` is a coboundary. -/
def IsAcyclic (𝒜 : Set (Set X)) (n : ℕ) : Prop :=
  ∀ f : Cochain X n, IsRelCocycle 𝒜 f → IsRelCoboundary 𝒜 f

/-- The cochain representing the second Steenrod square of a cochain of degree `m`. -/
def square (f : Cochain X m) : Cochain X (m + 2) :=
  cupOmitting 4 f f (m + 2)

/-- Some relative class of degree `m` has a non-zero second Steenrod square. -/
def HasSquare (𝒜 : Set (Set X)) (m : ℕ) : Prop :=
  ∃ f : Cochain X m, IsRelCocycle 𝒜 f ∧ ¬ IsRelCoboundary 𝒜 (square f)

theorem IsRelCocycle.square {f : Cochain X m} (hf : IsRelCocycle 𝒜 f) :
    IsRelCocycle 𝒜 (ModTwoCochain.square f) := by
  refine ⟨hf.1.cupOmitting 4 f _, ?_⟩
  rw [ModTwoCochain.square, coboundary_cupOmitting, hf.2, cupOmitting_zero_left,
    cupOmitting_zero_right, zero_add, zero_add]
  exact ZModModule.add_self _

/-- The square of a coboundary is a coboundary, with an explicit primitive. -/
theorem square_coboundary {y : Cochain X m} :
    modTwoCoboundary X (m + 2)
        (cupOmitting 3 y (modTwoCoboundary X m y) (m + 2) + cupOmitting 4 y y (m + 2)) =
      square (modTwoCoboundary X m y) := by
  have h6 : ∀ z : Cochain X (m + 1 + 2), z + z = 0 := ZModModule.add_self
  rw [map_add, coboundary_cupOmitting, coboundary_cupOmitting, coboundary_coboundary,
    cupOmitting_zero_right, square]
  linear_combination (norm := abel) h6 (cupOmitting 5 y (modTwoCoboundary X m y) (m + 1 + 2)) +
    h6 (cupOmitting 5 (modTwoCoboundary X m y) y (m + 1 + 2)) +
    h6 (cupOmitting 6 y y (m + 1 + 2))

/-- The square of a sum of cocycles differs from the sum of the squares by a coboundary. -/
theorem square_add {f g : Cochain X m} (hf : IsRelCocycle 𝒜 f) (hg : IsRelCocycle 𝒜 g) :
    IsRelCoboundary 𝒜 (square (f + g) + square f + square g) := by
  refine ⟨cupOmitting 2 f g (m + 1), hf.1.cupOmitting 2 g _, ?_⟩
  have h6 : ∀ z : Cochain X (m + 2), z + z = 0 := ZModModule.add_self
  rw [coboundary_cupOmitting, hf.2, hg.2, cupOmitting_zero_left, cupOmitting_zero_right, square,
    square, square, cupOmitting_add_left, cupOmitting_add_right, cupOmitting_add_right]
  linear_combination (norm := abel) -(h6 (cupOmitting 4 f f (m + 2))) -
    h6 (cupOmitting 4 g g (m + 2))

/-- Cohomologous cocycles have cohomologous squares. -/
theorem IsRelCoboundary.square_add {f g : Cochain X m} (hf : IsRelCocycle 𝒜 f)
    (h : IsRelCoboundary 𝒜 g) :
    IsRelCoboundary 𝒜 (ModTwoCochain.square (f + g) + ModTwoCochain.square f) := by
  refine (ModTwoCochain.square_add hf h.isRelCocycle).of_add ?_
  cases m with
  | zero =>
    rw [show g = 0 from h, ModTwoCochain.square, cupOmitting_zero_left]
    exact .zero
  | succ m =>
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨_, (ha.cupOmitting 3 _ _).add (ha.cupOmitting 4 _ _), square_coboundary⟩

/-- A map of families inducing a bijection on relative classes. -/
structure IsClassIso (φ : C(X, Y)) (𝒜 : Set (Set X)) (ℬ : Set (Set Y)) : Prop where
  mapsFamily : MapsFamily φ 𝒜 ℬ
  surjective : ∀ {n : ℕ} (f : Cochain X n), IsRelCocycle 𝒜 f →
    ∃ g : Cochain Y n, IsRelCocycle ℬ g ∧ IsRelCoboundary 𝒜 (ModTwoCochain.pullback φ g + f)
  injective : ∀ {n : ℕ} (g : Cochain Y n), IsRelCocycle ℬ g →
    IsRelCoboundary 𝒜 (ModTwoCochain.pullback φ g) → IsRelCoboundary ℬ g

theorem IsClassIso.comp {φ : C(X, Y)} {ψ : C(Y, Z)} {𝒞 : Set (Set Z)} (h : IsClassIso φ 𝒜 ℬ)
    (h' : IsClassIso ψ ℬ 𝒞) : IsClassIso (ψ.comp φ) 𝒜 𝒞 where
  mapsFamily := h.mapsFamily.comp h'.mapsFamily
  surjective f hf := by
    obtain ⟨g, hg, hgf⟩ := h.surjective f hf
    obtain ⟨k, hk, hkg⟩ := h'.surjective g hg
    refine ⟨k, hk, ?_⟩
    have h1 := hkg.pullback h.mapsFamily
    rw [pullback_add] at h1
    have h2 := h1.add hgf
    rwa [add_assoc, ← add_assoc (ModTwoCochain.pullback φ g), add_self_eq_zero, zero_add] at h2
  injective g hg h2 := h'.injective g hg (h.injective _ (hg.pullback h'.mapsFamily) h2)

theorem IsClassIso.isAcyclic_iff {φ : C(X, Y)} (h : IsClassIso φ 𝒜 ℬ) {n : ℕ} :
    IsAcyclic 𝒜 n ↔ IsAcyclic ℬ n := by
  refine ⟨fun ha g hg => h.injective g hg (ha _ (hg.pullback h.mapsFamily)), fun hb f hf => ?_⟩
  obtain ⟨g, hg, hgf⟩ := h.surjective f hf
  rw [add_comm] at hgf
  exact hgf.of_add ((hb g hg).pullback h.mapsFamily)

theorem IsClassIso.hasSquare_iff {φ : C(X, Y)} (h : IsClassIso φ 𝒜 ℬ) {m : ℕ} :
    HasSquare 𝒜 m ↔ HasSquare ℬ m := by
  constructor
  · rintro ⟨f, hf, hne⟩
    obtain ⟨g, hg, hgf⟩ := h.surjective f hf
    refine ⟨g, hg, fun hnull => hne ?_⟩
    have h1 : IsRelCoboundary 𝒜 (ModTwoCochain.square (f + (pullback φ g + f)) + square f) :=
      hgf.square_add hf
    rw [show f + (pullback φ g + f) = pullback φ g by
      rw [add_left_comm, add_self_eq_zero f, add_zero]] at h1
    rw [add_comm (square (pullback φ g))] at h1
    refine h1.of_add ?_
    exact hnull.pullback h.mapsFamily
  · rintro ⟨g, hg, hne⟩
    exact ⟨_, hg.pullback h.mapsFamily, fun hnull => hne (h.injective _ hg.square hnull)⟩

/-- The prism of a homotopy, transposed to cochains. -/
def homotopyCochain (H : C(X × ℝ, Y)) (g : Cochain Y (n + 1)) : Cochain X n :=
  fun τ => evalChain g (pushChain H (n + 1) (prismChain X 1 n τ.toChain))

/-- The inclusion at height `t`. -/
def slice (X : Type) [TopologicalSpace X] (t : ℝ) : C(X, X × ℝ) :=
  (ContinuousMap.id X).prodMk (ContinuousMap.const _ t)

theorem singularBoundary_prismChain_zero (h : ℝ) (τ : SingularSimplex X 0) :
    singularBoundary (X × ℝ) 0 (prismChain X h 0 τ.toChain) =
      SingularSimplex.toChain ((slice X h).comp τ) -
        SingularSimplex.toChain ((slice X 0).comp τ) := by
  rw [prismChain_toChain, FiniteGauge.prismSum_zero, singularBoundary_prismSimplex,
    FiniteGauge.tupleCoboundary, Fin.sum_univ_two, sub_eq_add_neg]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one]
  congr 1
  · rw [show (Fin.cons (levelVertices 0 0 0) (levelVertices h 0) :
      Fin 2 → ClosedSimplex 0 × ℝ) ∘ Fin.succAbove 0 = levelVertices h 0 from
      funext fun i => by simp [Fin.succAbove_zero], prismSimplex_levelVertices]
    rfl
  · rw [show (Fin.cons (levelVertices 0 0 0) (levelVertices h 0) :
      Fin 2 → ClosedSimplex 0 × ℝ) ∘ Fin.succAbove 1 = levelVertices 0 0 from
      funext fun i => by fin_cases i; rfl, prismSimplex_levelVertices, neg_one_zsmul]
    rfl

theorem evalChain_pushChain (φ : C(X, Y)) (g : Cochain Y n) (c : singularChains X n) :
    evalChain g (pushChain φ n c) = evalChain (pullback φ g) c :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := (evalChain g).comp (pushChain φ n))
    (g := evalChain (pullback φ g)) fun σ => by simp [pullback]) c

theorem homotopyCochain_zero (H : C(X × ℝ, Y)) :
    homotopyCochain H (0 : Cochain Y (n + 1)) = 0 := by
  funext τ
  rw [homotopyCochain, show (evalChain (0 : Cochain Y (n + 1))) = 0 from
    singularChains_addHom_ext fun σ => by simp]
  rfl

/-- The prism is a homotopy between the pullbacks along the two ends, in degree zero. -/
theorem homotopyCochain_coboundary_zero (H : C(X × ℝ, Y)) (g : Cochain Y 0) :
    homotopyCochain H (modTwoCoboundary Y 0 g) =
      pullback (H.comp (slice X 1)) g + pullback (H.comp (slice X 0)) g := by
  funext τ
  rw [homotopyCochain, ← evalChain_singularBoundary, ← pushChain_singularBoundary,
    singularBoundary_prismChain_zero, map_sub, map_sub, pushChain_toChain, pushChain_toChain,
    evalChain_toChain, evalChain_toChain, ZModModule.sub_eq_add]
  rfl

/-- The prism is a homotopy between the pullbacks along the two ends. -/
theorem homotopyCochain_coboundary (H : C(X × ℝ, Y)) (g : Cochain Y (n + 1)) :
    homotopyCochain H (modTwoCoboundary Y (n + 1) g) +
        modTwoCoboundary X n (homotopyCochain H g) =
      pullback (H.comp (slice X 1)) g + pullback (H.comp (slice X 0)) g := by
  funext τ
  have h : modTwoCoboundary X n (homotopyCochain H g) τ =
      evalChain g (pushChain H (n + 1) (prismChain X 1 n (singularBoundary X n τ.toChain))) := by
    rw [← evalChain_toChain (modTwoCoboundary X n (homotopyCochain H g)) τ,
      ← evalChain_singularBoundary]
    exact DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain (homotopyCochain H g))
      (g := (evalChain g).comp ((pushChain H (n + 1)).comp (prismChain X 1 n)))
      fun σ => by simp [homotopyCochain]) _
  rw [Pi.add_apply, h, homotopyCochain, ← evalChain_singularBoundary,
    ← pushChain_singularBoundary, singularBoundary_prismChain, map_sub, map_sub, map_sub, map_sub,
    sub_add_cancel, pushChain_toChain, pushChain_toChain, pushChain_toChain, pushChain_toChain,
    evalChain_toChain, evalChain_toChain, ZModModule.sub_eq_add]
  rfl

theorem homotopyCochain_isRelCochain (H : C(X × ℝ, Y))
    (hH : ∀ A ∈ 𝒜, ∃ B ∈ ℬ, Set.MapsTo H (A ×ˢ Set.univ) B) {g : Cochain Y (n + 1)}
    (hg : IsRelCochain ℬ g) : IsRelCochain 𝒜 (homotopyCochain H g) := by
  rintro τ ⟨A, hA, hτ⟩
  obtain ⟨B, hB, hAB⟩ := hH A hA
  refine AddSubgroup.mem_bot.1 (map_mem_of_mem_chainsOf (evalChain g) (H := ⊥) (fun σ hσ => ?_)
    (pushChain_mem_chainsWithin H hAB
      (prismChain_mem_chainsWithin 1 (toChain_mem_chainsOf hτ))))
  rw [evalChain_toChain]
  exact AddSubgroup.mem_bot.2 (hg σ ⟨B, hB, hσ⟩)

/-- Pullbacks along maps that are homotopic within the families differ by a coboundary. -/
theorem isRelCoboundary_pullback_add {φ₀ φ₁ : C(X, Y)} (H : C(X × ℝ, Y))
    (h0 : ∀ x, H (x, 0) = φ₀ x) (h1 : ∀ x, H (x, 1) = φ₁ x)
    (hH : ∀ A ∈ 𝒜, ∃ B ∈ ℬ, Set.MapsTo H (A ×ˢ Set.univ) B) {g : Cochain Y n}
    (hg : IsRelCocycle ℬ g) : IsRelCoboundary 𝒜 (pullback φ₁ g + pullback φ₀ g) := by
  obtain rfl : φ₀ = H.comp (slice X 0) := ContinuousMap.ext fun x => (h0 x).symm
  obtain rfl : φ₁ = H.comp (slice X 1) := ContinuousMap.ext fun x => (h1 x).symm
  cases n with
  | zero =>
    show pullback _ g + pullback _ g = 0
    rw [← homotopyCochain_coboundary_zero, hg.2, homotopyCochain_zero]
  | succ n =>
    refine ⟨homotopyCochain H g, homotopyCochain_isRelCochain H hH hg.1, ?_⟩
    rw [← homotopyCochain_coboundary, hg.2, homotopyCochain_zero, zero_add]

end Canon.ModTwoCochain

end
