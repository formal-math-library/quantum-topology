/-
Monoidal homomorphisms from strings of objects.
-/
import Canon.Lemmas.StatementNotions.HomomorphismStrings.StringMaps
import Canon.Lemmas.StatementNotions.SegalTricategory.Modifications

/-!
# Monoidal homomorphisms from strings of objects

The cells of a monoidal homomorphism are determined by lying over strings of objects, if there are
enough of these. They satisfy the axioms if the cells of the two monoidal bicategories lie over the
strings.

* `StatementNotions.HomomorphismStrings.ImageString.IsComplete`: there are enough strings.
* `StatementNotions.HomomorphismStrings.ImageString.IsComplete.exists_homomorphism`: the homomorphism.
-/

universe w₁ v₁ u₁ w v u

noncomputable section

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.HomomorphismStrings.ImageString

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
  {S : TensorAssociator A} {M : TensorAssociator B} {F : A ⥤ᵖ B}
  {χ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F} {U : TensorUnit S} {V : TensorUnit M}
  {ι : V.unit ⟶ F.obj U.unit}

/-- The string on some of the vertices. -/
def comap {n : ℕ} (σ : ImageString χ U V ι n) {m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) :
    ImageString χ U V ι m where
  obj i j ij := σ.obj (θ i) (θ j) (θ.monotone ij)
  s ij jk := σ.s (θ.monotone ij) (θ.monotone jk)
  isEquivalence_s ij jk := σ.isEquivalence_s (θ.monotone ij) (θ.monotone jk)
  e i := σ.e (θ i)
  isEquivalence_e i := σ.isEquivalence_e (θ i)
  m ij jk := σ.m (θ.monotone ij) (θ.monotone jk)
  u i := σ.u (θ i)
  χ ij jk := σ.χ (θ.monotone ij) (θ.monotone jk)
  ι i := σ.ι (θ i)
  ωS ij jk kl := σ.ωS (θ.monotone ij) (θ.monotone jk) (θ.monotone kl)
  γS ij := σ.γS (θ.monotone ij)
  δS ij := σ.δS (θ.monotone ij)
  ωM ij jk kl := σ.ωM (θ.monotone ij) (θ.monotone jk) (θ.monotone kl)
  γM ij := σ.γM (θ.monotone ij)
  δM ij := σ.δM (θ.monotone ij)

/-- Strings with the same objects, 1-cells and 2-cells are equal. -/
theorem ext_heq {n : ℕ} {σ σ' : ImageString χ U V ι n}
    (obj : ∀ i j ij, σ.obj i j ij = σ'.obj i j ij)
    (hs : ∀ {i j k} (ij : i ≤ j) (jk : j ≤ k), σ.s ij jk ≍ σ'.s ij jk) (he : ∀ i, σ.e i ≍ σ'.e i)
    (hm : ∀ {i j k} (ij : i ≤ j) (jk : j ≤ k), σ.m ij jk ≍ σ'.m ij jk) (hu : ∀ i, σ.u i ≍ σ'.u i)
    (hχ : ∀ {i j k} (ij : i ≤ j) (jk : j ≤ k), σ.χ ij jk ≍ σ'.χ ij jk) (hι : ∀ i, σ.ι i ≍ σ'.ι i)
    (ωS : ∀ {i j k l} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l), σ.ωS ij jk kl ≍ σ'.ωS ij jk kl)
    (γS : ∀ {i j} (ij : i ≤ j), σ.γS ij ≍ σ'.γS ij) (δS : ∀ {i j} (ij : i ≤ j), σ.δS ij ≍ σ'.δS ij)
    (ωM : ∀ {i j k l} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l), σ.ωM ij jk kl ≍ σ'.ωM ij jk kl)
    (γM : ∀ {i j} (ij : i ≤ j), σ.γM ij ≍ σ'.γM ij)
    (δM : ∀ {i j} (ij : i ≤ j), σ.δM ij ≍ σ'.δM ij) : σ = σ' := by
  obtain ⟨o, s, _, e, _, m, u, x, y, o₁, g₁, d₁, o₂, g₂, d₂⟩ := σ
  obtain ⟨o', s', _, e', _, m', u', x', y', o₁', g₁', d₁', o₂', g₂', d₂'⟩ := σ'
  obtain rfl : o = o' := by funext i j ij; exact obj i j ij
  obtain rfl : @s = @s' := by funext i j k ij jk; exact eq_of_heq (hs ij jk)
  obtain rfl : e = e' := by funext i; exact eq_of_heq (he i)
  obtain rfl : @m = @m' := by funext i j k ij jk; exact eq_of_heq (hm ij jk)
  obtain rfl : u = u' := by funext i; exact eq_of_heq (hu i)
  obtain rfl : @x = @x' := by funext i j k ij jk; exact eq_of_heq (hχ ij jk)
  obtain rfl : y = y' := by funext i; exact eq_of_heq (hι i)
  obtain rfl : @o₁ = @o₁' := by funext i j k l ij jk kl; exact eq_of_heq (ωS ij jk kl)
  obtain rfl : @g₁ = @g₁' := by funext i j ij; exact eq_of_heq (γS ij)
  obtain rfl : @d₁ = @d₁' := by funext i j ij; exact eq_of_heq (δS ij)
  obtain rfl : @o₂ = @o₂' := by funext i j k l ij jk kl; exact eq_of_heq (ωM ij jk kl)
  obtain rfl : @g₂ = @g₂' := by funext i j ij; exact eq_of_heq (γM ij)
  obtain rfl : @d₂ = @d₂' := by funext i j ij; exact eq_of_heq (δM ij)
  rfl

/-- Strings that determine the cells of a homomorphism: they restrict to faces, all objects are
those of a string, up to equivalence, and so are all 1-cells. -/
structure IsComplete (𝒞 : ∀ n, Set (ImageString χ U V ι n)) : Prop where
  comap_mem {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) {σ : ImageString χ U V ι n}
    (h : σ ∈ 𝒞 n) : σ.comap θ ∈ 𝒞 m
  exists_string {n : ℕ} (X : Fin n → A) : ∃ σ ∈ 𝒞 n, ∀ i,
    ∃ x : X i ⟶ σ.obj i.castSucc i.succ i.castSucc_le_succ, Bicategory.IsEquivalence x
  exists_map {n : ℕ} {σ σ' : ImageString χ U V ι n} (_ : σ ∈ 𝒞 n) (_ : σ' ∈ 𝒞 n)
    (p : ∀ i : Fin n, σ.obj i.castSucc i.succ i.castSucc_le_succ ⟶
      σ'.obj i.castSucc i.succ i.castSucc_le_succ) :
    ∃ f : σ.Map σ', ∀ i : Fin n, Nonempty (f.app i.castSucc_le_succ ≅ p i)

variable {𝒞 : ∀ n, Set (ImageString χ U V ι n)} (h : IsComplete 𝒞)

include h

/-- 1-cells to the objects of two strings are compared by a map of strings. -/
theorem IsComplete.exists_comp_iso {n : ℕ} {σ σ' : ImageString χ U V ι n} (hσ : σ ∈ 𝒞 n)
    (hσ' : σ' ∈ 𝒞 n) {X : Fin n → A} {x : ∀ i, X i ⟶ σ.obj i.castSucc i.succ i.castSucc_le_succ}
    (hx : ∀ i, Bicategory.IsEquivalence (x i))
    (x' : ∀ i, X i ⟶ σ'.obj i.castSucc i.succ i.castSucc_le_succ) :
    ∃ f : σ.Map σ', ∀ i : Fin n, Nonempty (x i ≫ f.app i.castSucc_le_succ ≅ x' i) := by
  choose p hp using fun i => SegalTricategory.exists_comp_iso (hx i) (x' i)
  obtain ⟨f, hf⟩ := h.exists_map hσ hσ' p
  exact ⟨f, fun i => ⟨whiskerLeftIso (x i) (hf i).some ≪≫ (hp i).some⟩⟩

/-- The associativity cells. -/
theorem IsComplete.exists_assoc :
    ∃ ω : ∀ X Y Z, AssocCell χ X Y Z, ∀ n, ∀ σ ∈ 𝒞 n, σ.AssocOver ω := by
  have h₀₁ : (0 : Fin 4) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 4) ≤ 2 := by decide
  have h₂₃ : (2 : Fin 4) ≤ 3 := by decide
  choose σ hσ x hx using fun X Y Z : A => h.exists_string ![X, Y, Z]
  choose t ht using fun X Y Z : A => TriangleComm.exists_iso
    (isEquivalence_map F ((σ X Y Z).isEquivalence_fold h₀₁ (h₁₂.trans h₂₃) (hx X Y Z 0)
      ((σ X Y Z).isEquivalence_fold h₁₂ h₂₃ (hx X Y Z 1) (hx X Y Z 2))))
    ((σ X Y Z).assocStart h₀₁ h₁₂ h₂₃ (x X Y Z 0) (x X Y Z 1) (x X Y Z 2))
    ((σ X Y Z).assocEnd h₀₁ h₁₂ h₂₃ (x X Y Z 0) (x X Y Z 1) (x X Y Z 2))
  refine ⟨fun X Y Z => (t X Y Z).symm, fun n τ hτ i j k l ij jk kl X Y Z x' y' z' => ?_⟩
  let θ : Fin 4 →o Fin (n + 1) := ⟨![i, j, k, l], Fin.monotone_iff_le_succ.2 fun p =>
    match p with | 0 => ij | 1 => jk | 2 => kl⟩
  obtain ⟨f, hf⟩ := h.exists_comp_iso (hσ X Y Z) (h.comap_mem θ hτ) (hx X Y Z) fun p =>
    match p with | 0 => x' | 1 => y' | 2 => z'
  exact f.assoc (hf 0).some (hf 1).some (hf 2).some (ht X Y Z)

/-- The left unit cells. -/
theorem IsComplete.exists_left :
    ∃ γ : ∀ X, LeftUnitCell χ ι X, ∀ n, ∀ σ ∈ 𝒞 n, σ.LeftOver γ := by
  have h₀₁ : (0 : Fin 2) ≤ 1 := by decide
  choose σ hσ x hx using fun X : A => h.exists_string ![X]
  choose t ht using fun X : A => TriangleComm.exists_iso (isEquivalence_map F (hx X 0))
    ((σ X).leftStart h₀₁ (x X 0)) (V.lTri ((σ X).γM h₀₁) (F.map (x X 0)))
  refine ⟨fun X => (t X).symm, fun n τ hτ i j ij X x' => ?_⟩
  let θ : Fin 2 →o Fin (n + 1) := ⟨![i, j], Fin.monotone_iff_le_succ.2 fun p =>
    match p with | 0 => ij⟩
  obtain ⟨f, hf⟩ := h.exists_comp_iso (hσ X) (h.comap_mem θ hτ) (hx X) fun p =>
    match p with | 0 => x'
  exact f.left (hf 0).some (ht X)

/-- The right unit cells. -/
theorem IsComplete.exists_right :
    ∃ δ : ∀ X, RightUnitCell χ ι X, ∀ n, ∀ σ ∈ 𝒞 n, σ.RightOver δ := by
  have h₀₁ : (0 : Fin 2) ≤ 1 := by decide
  choose σ hσ x hx using fun X : A => h.exists_string ![X]
  choose t ht using fun X : A => TriangleComm.exists_iso (isEquivalence_map F (hx X 0))
    ((σ X).rightStart h₀₁ (x X 0)) (V.rTri ((σ X).δM h₀₁) (F.map (x X 0)))
  refine ⟨fun X => t X, fun n τ hτ i j ij X x' => ?_⟩
  let θ : Fin 2 →o Fin (n + 1) := ⟨![i, j], Fin.monotone_iff_le_succ.2 fun p =>
    match p with | 0 => ij⟩
  obtain ⟨f, hf⟩ := h.exists_comp_iso (hσ X) (h.comap_mem θ hτ) (hx X) fun p =>
    match p with | 0 => x'
  exact f.right (hf 0).some (ht X)

end StatementNotions.HomomorphismStrings.ImageString

namespace StatementNotions.HomomorphismStrings.ImageString

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
  {M : MonoidalBicategory A} {M' : MonoidalBicategory B} {F : A ⥤ᵖ B}
  {χ : Bicategory.Equivalence ((F.prod F).comp M'.tensor) (M.tensor.comp F)}
  {ι : Bicategory.Equivalence M'.tensorUnit.unit (F.obj M.tensorUnit.unit)}
  {𝒞 : ∀ n, Set (ImageString χ.hom M.tensorUnit M'.tensorUnit ι.hom n)}

/-- Comparisons of the products and of the units belong to a monoidal homomorphism if there are
enough strings over which the cells of the two monoidal bicategories lie. -/
theorem IsComplete.exists_homomorphism (h : IsComplete 𝒞)
    (h₁ : ∀ n, ∀ σ ∈ 𝒞 n, σ.PentagonOver M.pentagonator)
    (h₂ : ∀ n, ∀ σ ∈ 𝒞 n, σ.ImagePentagonOver M'.pentagonator)
    (h₃ : ∀ n, ∀ σ ∈ 𝒞 n, σ.MiddleOver M.twoUnitors)
    (h₄ : ∀ n, ∀ σ ∈ 𝒞 n, σ.ImageMiddleOver M'.twoUnitors) :
    ∃ H : MonoidalHomomorphism M M', H.toPseudofunctor = F := by
  obtain ⟨ω, hω⟩ := h.exists_assoc
  obtain ⟨γ, hγ⟩ := h.exists_left
  obtain ⟨δ, hδ⟩ := h.exists_right
  refine ⟨{ F with
    χ := χ
    ι := ι
    ω := ω
    ω_naturality := fun {X Y Z X' Y' Z'} f g k => ?_
    γ := γ
    γ_naturality := fun {X X'} f => ?_
    δ := δ
    δ_naturality := fun {X X'} f => ?_
    hta1 := fun X Y Z W => ?_
    hta2 := fun X Y => ?_ }, rfl⟩
  · obtain ⟨σ, hσ, x⟩ := h.exists_string ![X', Y', Z']
    exact σ.assoc_naturality (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide)
      (x 0).choose_spec (x 1).choose_spec (x 2).choose_spec (hω _ σ hσ) f g k
  · obtain ⟨σ, hσ, x⟩ := h.exists_string ![X']
    exact σ.left_naturality (i := 0) (j := 1) (by decide) (x 0).choose_spec (hγ _ σ hσ) f
  · obtain ⟨σ, hσ, x⟩ := h.exists_string ![X']
    exact σ.right_naturality (i := 0) (j := 1) (by decide) (x 0).choose_spec (hδ _ σ hσ) f
  · obtain ⟨σ, hσ, x⟩ := h.exists_string ![X, Y, Z, W]
    have h₀₁ : (0 : Fin 5) ≤ 1 := by decide
    have h₁₂ : (1 : Fin 5) ≤ 2 := by decide
    have h₂₃ : (2 : Fin 5) ≤ 3 := by decide
    have h₃₄ : (3 : Fin 5) ≤ 4 := by decide
    exact TriangleComm.unique (isEquivalence_map F (σ.isEquivalence_fold h₀₁
        (h₁₂.trans (h₂₃.trans h₃₄)) (x 0).choose_spec (σ.isEquivalence_fold h₁₂ (h₂₃.trans h₃₄)
          (x 1).choose_spec (σ.isEquivalence_fold h₂₃ h₃₄ (x 2).choose_spec (x 3).choose_spec))))
      (σ.hta1Left_over h₀₁ h₁₂ h₂₃ h₃₄ _ _ _ _ (hω _ σ hσ) (h₂ _ σ hσ))
      (σ.hta1Right_over h₀₁ h₁₂ h₂₃ h₃₄ _ _ _ _ (hω _ σ hσ) (h₁ _ σ hσ))
  · obtain ⟨σ, hσ, x⟩ := h.exists_string ![X, Y]
    have h₀₁ : (0 : Fin 3) ≤ 1 := by decide
    have h₁₂ : (1 : Fin 3) ≤ 2 := by decide
    exact TriangleComm.unique (isEquivalence_map F (σ.isEquivalence_fold h₀₁ h₁₂
        (x 0).choose_spec (x 1).choose_spec))
      (σ.hta2Left_over h₀₁ h₁₂ _ _ (hω _ σ hσ) (hγ _ σ hσ) (hδ _ σ hσ) (h₄ _ σ hσ))
      (σ.hta2Right_over h₀₁ h₁₂ _ _ (h₃ _ σ hσ))

end StatementNotions.HomomorphismStrings.ImageString
