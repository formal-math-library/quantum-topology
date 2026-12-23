/-
Trifunctors from strings of arrows.
-/
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Axioms
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Maps
import Canon.Lemmas.StatementNotions.SegalTricategory.Modifications

/-!
# Trifunctors from strings of arrows

The cells of a trifunctor are determined by lying over strings of arrows, if there are enough of
these. They satisfy the axioms if the cells of the two tricategories lie over the strings.

* `StatementNotions.AlgebraicTrifunctor.StringPair`: a string in the source and one in the target.
* `StatementNotions.AlgebraicTrifunctor.IsComplete`: there are enough strings.
* `StatementNotions.AlgebraicTrifunctor.IsComplete.exists_cells`: the cells of the trifunctor.
-/

universe w v u x w' v' u' x'

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.AlgebraicTrifunctor

open SegalTricategory

section Vectors

variable {O : Type*}

/-- Elements chosen for all objects. -/
theorem exists_of_vec₁ {X : O → Sort*} {P : ∀ v : Fin 1 → O, X (v 0) → Prop}
    (h : ∀ v, ∃ x, P v x) : ∃ x : ∀ a, X a, ∀ v, P v (x (v 0)) := by
  choose x hx using h
  refine ⟨fun a => x ![a], fun v => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, v = ![a] := ⟨v 0, funext fun i => match i with | 0 => rfl⟩
  exact hx _

/-- Elements chosen for all pairs. -/
theorem exists_of_vec₂ {X : O → O → Sort*} {P : ∀ v : Fin 2 → O, X (v 0) (v 1) → Prop}
    (h : ∀ v, ∃ x, P v x) : ∃ x : ∀ a b, X a b, ∀ v, P v (x (v 0) (v 1)) := by
  choose x hx using h
  refine ⟨fun a b => x ![a, b], fun v => ?_⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, funext fun i => match i with | 0 | 1 => rfl⟩
  exact hx _

/-- Elements chosen for all triples. -/
theorem exists_of_vec₃ {X : O → O → O → Sort*}
    {P : ∀ v : Fin 3 → O, X (v 0) (v 1) (v 2) → Prop} (h : ∀ v, ∃ x, P v x) :
    ∃ x : ∀ a b c, X a b c, ∀ v, P v (x (v 0) (v 1) (v 2)) := by
  choose x hx using h
  refine ⟨fun a b c => x ![a, b, c], fun v => ?_⟩
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, v = ![a, b, c] :=
    ⟨v 0, v 1, v 2, funext fun i => match i with | 0 | 1 | 2 => rfl⟩
  exact hx _

/-- Elements chosen for all quadruples. -/
theorem exists_of_vec₄ {X : O → O → O → O → Sort*}
    {P : ∀ v : Fin 4 → O, X (v 0) (v 1) (v 2) (v 3) → Prop} (h : ∀ v, ∃ x, P v x) :
    ∃ x : ∀ a b c d, X a b c d, ∀ v, P v (x (v 0) (v 1) (v 2) (v 3)) := by
  choose x hx using h
  refine ⟨fun a b c d => x ![a, b, c, d], fun v => ?_⟩
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, v = ![a, b, c, d] :=
    ⟨v 0, v 1, v 2, v 3, funext fun i => match i with | 0 | 1 | 2 | 3 => rfl⟩
  exact hx _

end Vectors

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} {F : ∀ a b, S.Hom a b ⥤ᵖ T.Hom (obj a) (obj b)}

/-- A string of arrows in the source of a trifunctor and one in the target, with the comparisons of
the trifunctor over them. -/
structure StringPair (χ : CompComparison F) (ι : UnitComparison F) {n : ℕ}
    (v : Fin (n + 1) → S.Obj) where
  /-- The string in the source. -/
  source : ArrowString S.associator S.leftUnitor S.rightUnitor v
  /-- The string in the target. -/
  target : ArrowString T.associator T.leftUnitor T.rightUnitor fun i => obj (v i)
  /-- The comparisons. -/
  comparison : Comparison χ ι source target

variable {χ : CompComparison F} {ι : UnitComparison F} {m n : ℕ} {v : Fin (n + 1) → S.Obj}

namespace StringPair

/-- The strings on some of the vertices. -/
def comap (P : StringPair χ ι v) (θ : Fin (m + 1) →o Fin (n + 1)) : StringPair χ ι (v ∘ θ) where
  source := P.source.comap θ
  target := P.target.comap θ
  comparison :=
    { app ij := P.comparison.app (θ.monotone ij)
      χ ij jk := P.comparison.χ (θ.monotone ij) (θ.monotone jk)
      ι i := P.comparison.ι (θ i) }

/-- Pairs of the same strings with the same comparisons are equal. -/
theorem ext_heq {P P' : StringPair χ ι v} (hs : P.source = P'.source) (ht : P.target = P'.target)
    (ha : ∀ {i j : Fin (n + 1)} (ij : i ≤ j), P.comparison.app ij ≍ P'.comparison.app ij)
    (hχ : ∀ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k),
      P.comparison.χ ij jk ≍ P'.comparison.χ ij jk)
    (hι : ∀ i, P.comparison.ι i ≍ P'.comparison.ι i) : P = P' := by
  obtain ⟨σ, τ, a, c, i⟩ := P
  obtain ⟨σ', τ', a', c', i'⟩ := P'
  obtain rfl : σ = σ' := hs
  obtain rfl : τ = τ' := ht
  obtain rfl : @a = @a' := by funext i j ij; exact eq_of_heq (ha ij)
  obtain rfl : @c = @c' := by funext i j k ij jk; exact eq_of_heq (hχ ij jk)
  obtain rfl : i = i' := by funext i; exact eq_of_heq (hι i)
  rfl

end StringPair

/-- Strings that determine the cells of a trifunctor: they restrict to faces, all arrows are those
of a string, up to equivalence, and so are all 2-morphisms. -/
structure IsComplete (𝒞 : ∀ (n : ℕ) (v : Fin (n + 1) → S.Obj), Set (StringPair χ ι v)) :
    Prop where
  comap_mem {m n : ℕ} {v : Fin (n + 1) → S.Obj} (θ : Fin (m + 1) →o Fin (n + 1))
    {P : StringPair χ ι v} (h : P ∈ 𝒞 n v) : P.comap θ ∈ 𝒞 m (v ∘ θ)
  isEquivalence_app {n : ℕ} {v : Fin (n + 1) → S.Obj} {P : StringPair χ ι v} (h : P ∈ 𝒞 n v)
    {i j : Fin (n + 1)} (ij : i ≤ j) : Bicategory.IsEquivalence (P.comparison.app ij)
  exists_string {n : ℕ} {v : Fin (n + 1) → S.Obj}
    (f : ∀ i : Fin n, S.Hom (v i.castSucc) (v i.succ)) : ∃ P ∈ 𝒞 n v, ∀ i,
      ∃ x : f i ⟶ P.source.arr i.castSucc i.succ i.castSucc_le_succ, Bicategory.IsEquivalence x
  exists_map {n : ℕ} {v : Fin (n + 1) → S.Obj} {P P' : StringPair χ ι v} (_ : P ∈ 𝒞 n v)
    (_ : P' ∈ 𝒞 n v) (p : ∀ i : Fin n, P.source.arr i.castSucc i.succ i.castSucc_le_succ ⟶
      P'.source.arr i.castSucc i.succ i.castSucc_le_succ) :
    ∃ M : P.comparison.Map P'.comparison, M.IsCoherent ∧
      ∀ i : Fin n, Nonempty (M.source.app i.castSucc_le_succ ≅ p i)

namespace IsComplete

variable {𝒞 : ∀ (n : ℕ) (v : Fin (n + 1) → S.Obj), Set (StringPair χ ι v)} (h : IsComplete 𝒞)

include h

/-- 2-morphisms to the arrows of two strings are compared by a map of strings. -/
theorem exists_comp_iso {P P' : StringPair χ ι v} (hP : P ∈ 𝒞 n v) (hP' : P' ∈ 𝒞 n v)
    {f : ∀ i : Fin n, S.Hom (v i.castSucc) (v i.succ)}
    {x : ∀ i, f i ⟶ P.source.arr i.castSucc i.succ i.castSucc_le_succ}
    (hx : ∀ i, Bicategory.IsEquivalence (x i))
    (x' : ∀ i, f i ⟶ P'.source.arr i.castSucc i.succ i.castSucc_le_succ) :
    ∃ M : P.comparison.Map P'.comparison, M.IsCoherent ∧
      ∀ i : Fin n, Nonempty (x i ≫ M.source.app i.castSucc_le_succ ≅ x' i) := by
  choose p hp using fun i => SegalTricategory.exists_comp_iso (hx i) (x' i)
  obtain ⟨M, hM, k⟩ := h.exists_map hP hP' p
  exact ⟨M, hM, fun i => ⟨whiskerLeftIso (x i) (k i).some ≪≫ (hp i).some⟩⟩

/-- The cells `ω`. -/
theorem exists_assoc :
    ∃ ω : ∀ (a b c d : S.Obj) (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d), AssocCell χ f g h,
      ∀ (n : ℕ) (v : Fin (n + 1) → S.Obj), ∀ P ∈ 𝒞 n v,
        P.comparison.AssocOver fun {a b c d} => ω a b c d := by
  have h₀₁ : (0 : Fin 4) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 4) ≤ 2 := by decide
  have h₂₃ : (2 : Fin 4) ≤ 3 := by decide
  obtain ⟨ω, hω⟩ := exists_of_vec₄ (O := S.Obj)
    (X := fun a b c d => ∀ (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d), AssocCell χ f g h)
    (P := fun v ω => ∀ P ∈ 𝒞 3 v, ∀ {f : S.Hom (v 0) (v 1)} {g : S.Hom (v 1) (v 2)}
      {h : S.Hom (v 2) (v 3)} (x : f ⟶ P.source.arr 0 1 h₀₁) (y : g ⟶ P.source.arr 1 2 h₁₂)
      (z : h ⟶ P.source.arr 2 3 h₂₃), TriangleComm (P.comparison.assocStart h₀₁ h₁₂ h₂₃ x y z)
        (P.comparison.assocEnd h₀₁ h₁₂ h₂₃ x y z) (ω f g h).hom) fun v => by
      choose P hP x hx using fun (f : S.Hom (v 0) (v 1)) (g : S.Hom (v 1) (v 2))
        (k : S.Hom (v 2) (v 3)) => h.exists_string (v := v) fun i => match i with
          | 0 => f
          | 1 => g
          | 2 => k
      choose t ht using fun (f : S.Hom (v 0) (v 1)) (g : S.Hom (v 1) (v 2))
        (k : S.Hom (v 2) (v 3)) => TriangleComm.exists_iso
          ((P f g k).comparison.isEquivalence_img (h₀₁.trans (h₁₂.trans h₂₃))
            ((P f g k).source.isEquivalence_fold h₀₁ (h₁₂.trans h₂₃) (hx f g k 0)
              ((P f g k).source.isEquivalence_fold h₁₂ h₂₃ (hx f g k 1) (hx f g k 2)))
            (h.isEquivalence_app (hP f g k) _))
          ((P f g k).comparison.assocStart h₀₁ h₁₂ h₂₃ (x f g k 0) (x f g k 1) (x f g k 2))
          ((P f g k).comparison.assocEnd h₀₁ h₁₂ h₂₃ (x f g k 0) (x f g k 1) (x f g k 2))
      refine ⟨t, fun P' hP' f g k x' y' z' => ?_⟩
      obtain ⟨M, hM, e⟩ := h.exists_comp_iso (hP f g k) hP' (hx f g k) fun i => match i with
        | 0 => x'
        | 1 => y'
        | 2 => z'
      exact M.assoc (e 0).some (e 1).some (e 2).some hM (ht f g k)
  refine ⟨ω, fun n v P hP i j k l ij jk kl _ _ _ x y z => ?_⟩
  let θ : Fin 4 →o Fin (n + 1) := ⟨![i, j, k, l], Fin.monotone_iff_le_succ.2 fun p =>
    match p with | 0 => ij | 1 => jk | 2 => kl⟩
  exact hω (v ∘ θ) (P.comap θ) (h.comap_mem θ hP) x y z

/-- The cells `γ`. -/
theorem exists_left : ∃ γ : ∀ (a b : S.Obj) (f : S.Hom a b), LeftCell χ ι f,
    ∀ (n : ℕ) (v : Fin (n + 1) → S.Obj), ∀ P ∈ 𝒞 n v,
      P.comparison.LeftOver fun {a b} => γ a b := by
  have h₀₁ : (0 : Fin 2) ≤ 1 := by decide
  obtain ⟨γ, hγ⟩ := exists_of_vec₂ (O := S.Obj) (X := fun a b => ∀ f : S.Hom a b, LeftCell χ ι f)
    (P := fun v γ => ∀ P ∈ 𝒞 1 v, ∀ {f : S.Hom (v 0) (v 1)} (x : f ⟶ P.source.arr 0 1 h₀₁),
      TriangleComm (leftTri T.leftUnitor (P.target.γ h₀₁) (P.comparison.img h₀₁ x))
        (P.comparison.leftEnd h₀₁ x) (γ f).hom) fun v => by
      choose P hP x hx using fun f : S.Hom (v 0) (v 1) =>
        h.exists_string (v := v) fun i => match i with | 0 => f
      choose t ht using fun f : S.Hom (v 0) (v 1) => TriangleComm.exists_iso
        ((P f).comparison.isEquivalence_img h₀₁ (hx f 0) (h.isEquivalence_app (hP f) _))
        (leftTri T.leftUnitor ((P f).target.γ h₀₁) ((P f).comparison.img h₀₁ (x f 0)))
        ((P f).comparison.leftEnd h₀₁ (x f 0))
      refine ⟨t, fun P' hP' f x' => ?_⟩
      obtain ⟨M, hM, e⟩ := h.exists_comp_iso (hP f) hP' (hx f) fun i => match i with | 0 => x'
      exact M.left (e 0).some hM (ht f)
  refine ⟨γ, fun n v P hP i j ij _ x => ?_⟩
  let θ : Fin 2 →o Fin (n + 1) := ⟨![i, j], Fin.monotone_iff_le_succ.2 fun p =>
    match p with | 0 => ij⟩
  exact hγ (v ∘ θ) (P.comap θ) (h.comap_mem θ hP) x

/-- The cells `δ`. -/
theorem exists_right : ∃ δ : ∀ (a b : S.Obj) (f : S.Hom a b), RightCell χ ι f,
    ∀ (n : ℕ) (v : Fin (n + 1) → S.Obj), ∀ P ∈ 𝒞 n v,
      P.comparison.RightOver fun {a b} => δ a b := by
  have h₀₁ : (0 : Fin 2) ≤ 1 := by decide
  obtain ⟨δ, hδ⟩ := exists_of_vec₂ (O := S.Obj) (X := fun a b => ∀ f : S.Hom a b, RightCell χ ι f)
    (P := fun v δ => ∀ P ∈ 𝒞 1 v, ∀ {f : S.Hom (v 0) (v 1)} (x : f ⟶ P.source.arr 0 1 h₀₁),
      TriangleComm (P.comparison.rightStart h₀₁ x)
        (rightTri T.rightUnitor (P.target.δ h₀₁) (P.comparison.img h₀₁ x)) (δ f).hom) fun v => by
      choose P hP x hx using fun f : S.Hom (v 0) (v 1) =>
        h.exists_string (v := v) fun i => match i with | 0 => f
      choose t ht using fun f : S.Hom (v 0) (v 1) => TriangleComm.exists_iso
        ((P f).comparison.isEquivalence_img h₀₁ (hx f 0) (h.isEquivalence_app (hP f) _))
        ((P f).comparison.rightStart h₀₁ (x f 0))
        (rightTri T.rightUnitor ((P f).target.δ h₀₁) ((P f).comparison.img h₀₁ (x f 0)))
      refine ⟨t, fun P' hP' f x' => ?_⟩
      obtain ⟨M, hM, e⟩ := h.exists_comp_iso (hP f) hP' (hx f) fun i => match i with | 0 => x'
      exact M.right (e 0).some hM (ht f)
  refine ⟨δ, fun n v P hP i j ij _ x => ?_⟩
  let θ : Fin 2 →o Fin (n + 1) := ⟨![i, j], Fin.monotone_iff_le_succ.2 fun p =>
    match p with | 0 => ij⟩
  exact hδ (v ∘ θ) (P.comap θ) (h.comap_mem θ hP) x

/-- **Comparisons of composites and of identities belong to a trifunctor** if there are enough
strings over which the cells of the two tricategories lie. -/
theorem exists_cells (h₁ : ∀ n v, ∀ P ∈ 𝒞 n v, P.source.PentagonatorOver S.pentagonator)
    (h₂ : ∀ n v, ∀ P ∈ 𝒞 n v, P.target.PentagonatorOver T.pentagonator)
    (h₃ : ∀ n v, ∀ P ∈ 𝒞 n v, P.source.MiddleUnitOver S.middleUnit)
    (h₄ : ∀ n v, ∀ P ∈ 𝒞 n v, P.target.MiddleUnitOver T.middleUnit) :
    ∃ (ω : ∀ {a b c d : S.Obj} (f : S.Hom a b) (g : S.Hom b c) (k : S.Hom c d), AssocCell χ f g k)
      (γ : ∀ {a b : S.Obj} (f : S.Hom a b), LeftCell χ ι f)
      (δ : ∀ {a b : S.Obj} (f : S.Hom a b), RightCell χ ι f),
      (AssocNatural ω ∧ LeftNatural γ ∧ RightNatural δ ∧ HTA1 ω ∧ HTA2 ω γ δ) ∧
      ∀ n v, ∀ P ∈ 𝒞 n v, P.comparison.AssocOver ω ∧ P.comparison.LeftOver γ ∧
        P.comparison.RightOver δ := by
  obtain ⟨ω, hω⟩ := h.exists_assoc
  obtain ⟨γ, hγ⟩ := h.exists_left
  obtain ⟨δ, hδ⟩ := h.exists_right
  refine ⟨fun {a b c d} => ω a b c d, fun {a b} => γ a b, fun {a b} => δ a b,
    ⟨fun {a b c d f f' g g' k k'} p q r => ?_, fun {a b f f'} p => ?_, fun {a b f f'} p => ?_,
      fun {a b c d e} f g k l => ?_, fun {a b c} f g => ?_⟩,
    fun n v P hP => ⟨hω n v P hP, hγ n v P hP, hδ n v P hP⟩⟩
  · obtain ⟨P, hP, x⟩ := h.exists_string (v := ![a, b, c, d]) fun i => match i with
      | 0 => f'
      | 1 => g'
      | 2 => k'
    exact P.comparison.assoc_naturality (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide)
      (by decide) (h.isEquivalence_app hP) (x 0).choose_spec (x 1).choose_spec (x 2).choose_spec
      (hω _ _ P hP) p q r
  · obtain ⟨P, hP, x⟩ := h.exists_string (v := ![a, b]) fun i => match i with | 0 => f'
    exact P.comparison.left_naturality (i := 0) (j := 1) (by decide) (h.isEquivalence_app hP)
      (x 0).choose_spec (hγ _ _ P hP) p
  · obtain ⟨P, hP, x⟩ := h.exists_string (v := ![a, b]) fun i => match i with | 0 => f'
    exact P.comparison.right_naturality (i := 0) (j := 1) (by decide) (h.isEquivalence_app hP)
      (x 0).choose_spec (hδ _ _ P hP) p
  · obtain ⟨P, hP, x⟩ := h.exists_string (v := ![a, b, c, d, e]) fun i => match i with
      | 0 => f
      | 1 => g
      | 2 => k
      | 3 => l
    have h₀₁ : (0 : Fin 5) ≤ 1 := by decide
    have h₁₂ : (1 : Fin 5) ≤ 2 := by decide
    have h₂₃ : (2 : Fin 5) ≤ 3 := by decide
    have h₃₄ : (3 : Fin 5) ≤ 4 := by decide
    exact TriangleComm.unique (P.comparison.isEquivalence_img _ (P.source.isEquivalence_fold h₀₁
        (h₁₂.trans (h₂₃.trans h₃₄)) (x 0).choose_spec (P.source.isEquivalence_fold h₁₂
          (h₂₃.trans h₃₄) (x 1).choose_spec (P.source.isEquivalence_fold h₂₃ h₃₄
            (x 2).choose_spec (x 3).choose_spec))) (h.isEquivalence_app hP _))
      (P.comparison.hta1Left_over h₀₁ h₁₂ h₂₃ h₃₄ _ _ _ _ (hω _ _ P hP) (h₂ _ _ P hP))
      (P.comparison.hta1Right_over h₀₁ h₁₂ h₂₃ h₃₄ _ _ _ _ (hω _ _ P hP) (h₁ _ _ P hP))
  · obtain ⟨P, hP, x⟩ := h.exists_string (v := ![a, b, c]) fun i => match i with
      | 0 => f
      | 1 => g
    have h₀₁ : (0 : Fin 3) ≤ 1 := by decide
    have h₁₂ : (1 : Fin 3) ≤ 2 := by decide
    exact TriangleComm.unique (P.comparison.isEquivalence_img _ (P.source.isEquivalence_fold h₀₁
        h₁₂ (x 0).choose_spec (x 1).choose_spec) (h.isEquivalence_app hP _))
      (P.comparison.hta2Left_over h₀₁ h₁₂ _ _ (hω _ _ P hP) (hγ _ _ P hP) (hδ _ _ P hP)
        (h₄ _ _ P hP))
      (P.comparison.hta2Right_over h₀₁ h₁₂ _ _ (h₃ _ _ P hP))

end IsComplete

end StatementNotions.AlgebraicTrifunctor
