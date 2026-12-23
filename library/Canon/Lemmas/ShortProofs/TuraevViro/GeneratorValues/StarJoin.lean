/-
The rows of two trees slid to one star, read by labels.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StarRows

/-!
# Rows of two trees with one star

A band of a star has two rims whose sides read the same labels, from slides of two trees.  Then
pairing, root, discs and signs of the rims agree and the rows of the two trees agree up to the
weights of the slid sides.

## Main results

* `pair_eq_of_labels`: the pairing is known from the labels.
* `rows_of_slides`: **the rows of the two trees.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

/-- **The pairing by labels.**  Paired sides have reversed labels and a side paired with itself has
no reverse among the labels. -/
theorem pair_eq_of_labels {R : Type t} {V : Type*} {lab : R → V × V}
    (hinj : Function.Injective lab) {pair pair' : R → R}
    (h : ∀ b, pair b ≠ b → lab (pair b) = (lab b).swap)
    (h₀ : ∀ b, pair b = b → (lab b).swap ∉ Set.range lab)
    (h' : ∀ b, pair' b ≠ b → lab (pair' b) = (lab b).swap)
    (h₀' : ∀ b, pair' b = b → (lab b).swap ∉ Set.range lab) : pair = pair' := by
  funext b
  by_cases e : pair b = b
  · by_cases e' : pair' b = b
    · rw [e, e']
    · exact absurd ⟨_, h' b e'⟩ (h₀ b e)
  · by_cases e' : pair' b = b
    · exact absurd ⟨_, h b e⟩ (h₀' b e')
    · exact hinj ((h b e).trans (h' b e').symm)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {Rm κ : Type t} [Finite Rm] [Fintype κ]

open Classical in
/-- **The rows of the two trees.**  The star band has the rims `segs`, `segs'`, with the same
labels along the arcs and round the rim, and its values along both are related to the rows `g`,
`g'` of the two trees by the weights of the slides. -/
theorem rows_of_slides
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
    {S : BandShape C Rm κ} {V : Type*} {lab : Rm → V × V} (hinj : Function.Injective lab)
    {I : Type*} {idx : κ → I} (hidx : Function.Injective idx)
    {pair pair' : Rm → Rm} {b₀ b₀' : Rm} {T T' : TreeShape}
    {aq R₁ R₂ aq' R₁' R₂' segs segs' : List (List Rm)} {AP CH AP' CH' : List Rm} {cs cs' : List κ}
    (hrim : IsSubdividedRim S pair b₀ T (aq ++ CH :: (R₁ ++ AP :: R₂)) cs segs)
    (hrim' : IsSubdividedRim S pair' b₀' T' (aq' ++ CH' :: (R₁' ++ AP' :: R₂')) cs' segs')
    (hmoved : ∀ b, pair b ≠ b → lab (pair b) = (lab b).swap)
    (hfixed : ∀ b, pair b = b → (lab b).swap ∉ Set.range lab)
    (hmoved' : ∀ b, pair' b ≠ b → lab (pair' b) = (lab b).swap)
    (hfixed' : ∀ b, pair' b = b → (lab b).swap ∉ Set.range lab)
    (hword : segs'.flatten.map lab = segs.flatten.map lab)
    (harcs : (aq' ++ CH' :: (R₁' ++ AP' :: R₂')).flatten.map lab =
      (aq ++ CH :: (R₁ ++ AP :: R₂)).flatten.map lab)
    (hcs : cs'.map idx = cs.map idx) (hlong : AP'.tail ≠ [])
    {σ τ σ' τ' : Rm → Rm} {d d' : Rm → κ} {l l' : List Rm}
    (hl : l = ((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++
      ((CH :: (aq ++ AP :: (R₁ ++ R₂))).map fun A => A.tail.reverse).flatten)
    (hl' : l' = ((cs'.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++
      ((CH' :: (aq' ++ AP' :: (R₁' ++ R₂'))).map fun A => A.tail.reverse).flatten)
    (hS : IsTreePathShape { S with sign := rimSign pair (aq ++ CH :: (R₁ ++ AP :: R₂)) } pair l b₀
      T σ τ d)
    (hS' : IsTreePathShape { S with sign := rimSign pair' (aq' ++ CH' :: (R₁' ++ AP' :: R₂')) }
      pair' l' b₀' T' σ' τ' d')
    {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k}
    {L L' : List (Center C)} {g : 𝟙_ C ⟶ (listObj id L).1} {g' : 𝟙_ C ⟶ (listObj id L').1}
    {m₁ m₁' m₂ m₂' : ℕ} :
    let z := fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))
    let z' := fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d' b))
    ∀ (f : 𝟙_ C ⟶ (T.block σ z b₀).1) (f' : 𝟙_ C ⟶ (T'.block σ' z' b₀').1)
      (e : L = (T.leaves σ b₀).map z) (e' : L' = (T'.leaves σ' b₀').map z'),
    IsBandTreeValue k r w S pair b₀ (rimSign pair (aq ++ CH :: (R₁ ++ AP :: R₂))) l T Φ
      (T.block σ z b₀) f →
    IsBandTreeValue k r w S pair' b₀' (rimSign pair' (aq' ++ CH' :: (R₁' ++ AP' :: R₂'))) l' T' Φ
      (T'.block σ' z' b₀') f' →
    w ^ m₁ • (f ≫ (TreeShape.flatIso σ z T b₀).hom.f) =
      w ^ m₁' • (g ≫ (eqToHom (congrArg (listObj id) e)).f) →
    w ^ m₂ • (f' ≫ (TreeShape.flatIso σ' z' T' b₀').hom.f) =
      w ^ m₂' • (g' ≫ (eqToHom (congrArg (listObj id) e')).f) →
    ∃ eq : L = L', w ^ (m₂ + m₁') • (g ≫ (eqToHom (congrArg (listObj id) eq)).f) =
      w ^ (m₁ + m₂') • g' := by
  intro z z' f f' e e' hv hv' h₁ h₂
  obtain rfl : pair = pair' := pair_eq_of_labels hinj hmoved hfixed hmoved' hfixed'
  obtain rfl : cs' = cs := List.map_injective_iff.2 hidx hcs
  have hflat : segs'.flatten = segs.flatten := List.map_injective_iff.2 hinj hword
  have harcs' := List.map_injective_iff.2 hinj harcs
  have hb : b₀ = b₀' := by
    obtain ⟨A, t, hs, hA⟩ := hrim.head_eq
    obtain ⟨A', t', hs', hA'⟩ := hrim'.head_eq
    subst hs hs'
    obtain ⟨x, A, rfl⟩ := List.exists_cons_of_ne_nil (hrim.ne_nil A List.mem_cons_self)
    obtain ⟨x', A', rfl⟩ := List.exists_cons_of_ne_nil (hrim'.ne_nil A' List.mem_cons_self)
    simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
    exact (hA.symm.trans hflat.1.symm).trans hA'
  subst hb
  have hsgn : rimSign pair (aq' ++ CH' :: (R₁' ++ AP' :: R₂')) =
      rimSign pair (aq ++ CH :: (R₁ ++ AP :: R₂)) :=
    rimSign_congr pair fun b => by rw [harcs']
  rw [hsgn] at hS' hv'
  have hmem : ∀ {a b c d : List (List Rm)} {P Q : List Rm} {x : Rm},
      x ∈ ((Q :: (a ++ P :: (b ++ c))).map fun A => A.tail.reverse).flatten →
      d = a ++ Q :: (b ++ P :: c) → ∃ A ∈ d, x ∈ A.tail := fun {a b c d P Q x} hx hd => by
    simp only [List.map_cons, List.map_append, List.mem_flatten, List.mem_cons, List.mem_append,
      List.mem_map] at hx
    obtain ⟨B, hB, hxB⟩ := hx
    rcases hB with rfl | ⟨A, hA, rfl⟩ | rfl | ⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩
    all_goals exact ⟨_, by simp [*], List.mem_reverse.1 hxB⟩
  subst hl hl'
  refine rows_across_star hdim hr hw (fun a ha => ?_) (fun e₀ => ?_) hS hS' f f' e e' hv hv' h₁ h₂
  · rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨A, hA, ha'⟩ := hmem ha rfl
      exact (hrim.pair_ne_of_mem_tail hA ha').1
    · obtain ⟨A, hA, ha'⟩ := hmem ha rfl
      exact (hrim'.pair_ne_of_mem_tail hA ha').1
  · refine hlong (List.reverse_eq_nil_iff.1 (List.flatten_eq_nil_iff.1 e₀ _ ?_))
    simp

end ShortProofs.TuraevViroExtended

end
