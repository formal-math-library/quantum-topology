/-
The tree value of a band from a chain at its sides that starts at other first sides.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainRebase

/-!
# Tree values through a chain at other first sides

A chain at the sides of a tree path shape in one cell around a band is carried to the first side
of the band.  It ends in the tree sphere of the shape, whose word reads the kept sides, and the
tree value of a fixed graph is the evaluation after the change of first sides below.

## Main results

* `IsOneCellBand.exists_treeValue_of_chain`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm κ : Type t} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm}

omit [IsSpherical C] in
open Classical in
/-- **The tree value through a chain from other first sides.** -/
theorem IsOneCellBand.exists_treeValue_of_chain
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (w : k) {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
    {o q : Orientation M} {base b₁ : {b : F → D // ∀ f, M.face (b f) = f}}
    {Y : F → Option (Center C)} {Γ : Set E} {j : Rm → D} {disc : κ → F}
    (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc) {sgn : Rm → Bool}
    (hq : ∀ b, q.1 (M.flip (j b)) = sgn b) {l : List Rm} {T : TreeShape} {σ τ : Rm → Rm}
    {d : Rm → κ} (hS : IsTreePathShape { S with sign := sgn } pair l b₀ T σ τ d)
    (hb : ∀ f, M.face (b₁.1 f) = M.face (base.1 f))
    (hbY : ∀ f, leftDualColours Y f ≠ none → b₁.1 f = base.1 f)
    {N : CombinatorialMapB D' V' E' F'} {q' : Orientation N} {g : F' → D'}
    {U : F' → Option (Center C)} {μ : D' → D} {m : List D}
    {A : extendedSpace k C M q b₁.1 (leftDualColours Y) →ₗ[k] extendedSpace k C N q' g U}
    (P : VertexChain k M q b₁.1 (leftDualColours Y) N q' g U μ m A) (hm : m = l.map j) :
    ∃ (c : F' → D') (hc : ∀ f, N.face (g f) = N.face (c f)) (hcY : ∀ f, U f ≠ none → g f = c f)
      (f₀ : F') (hT : IsTreeSphere N c U f₀ T) (φ : D' → Rm)
      (e : treeBlock N c U f₀ T =
        T.block σ (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) b₀),
      (∀ i < T.len 0, φ ((⇑(N.rot⁻¹ * N.flip))^[i] (c f₀)) = σ^[i] b₀ ∧
        μ ((⇑(N.rot⁻¹ * N.flip))^[i] (c f₀)) = j (σ^[i] b₀)) ∧
      (∀ x ∈ T.leaves (⇑(N.rot⁻¹ * N.flip)) (c f₀), treeColour (U (N.face (N.flip x))) =
        treeColour (leftDualColours (fun i => some (S.colour i)) (d (φ x)))) ∧
      (∀ f, U f = none → f = f₀) ∧
      ∀ (X : fixedNets k M o base.1 (leftDualColours Y)) (a : k)
        (y : extendedSpace k C M q b₁.1 (leftDualColours Y)),
        extendedReorient k M o q base.1 (leftDualColours Y) X.1 =
            a • extendedRebase k q hb hbY y →
          IsBandTreeValue k r w S pair b₀ sgn l T (fun g θ => h.band.bandNet h.sphere g θ r w X.1)
            (T.block σ
              (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) b₀)
            (a • (evalTree k q' hT (extendedRebase k q' hc hcY (A y)) ≫
              eqToHom (congrArg (·.1) e))) := by
  subst hm
  have h' := h.reorient hq
  obtain ⟨c, A', hc, hcY, P', hA⟩ := P.exists_rebase base.2 hb hbY fun f =>
    (P.mem_range_iff k _).2 (hS.base_ne h' f)
  obtain ⟨f₀, hT, hword, hcol, hblock⟩ := hS.isTreeSphere_of_chain h' P'
  have : Nonempty Rm := ⟨b₀⟩
  let φ : D' → Rm := Function.invFun j ∘ μ
  have hφ : ∀ i < T.len 0, φ ((⇑(N.rot⁻¹ * N.flip))^[i] (c f₀)) = σ^[i] b₀ := fun i hi =>
    (congrArg (Function.invFun j) (hword i hi)).trans
      (Function.leftInverse_invFun h.band.cutRim.injective _)
  have hleaf : ∀ x ∈ T.leaves (⇑(N.rot⁻¹ * N.flip)) (c f₀),
      U (N.face (N.flip x)) = leftDualColours (fun i => some (S.colour i)) (d (φ x)) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iterate.1
      ((T.word_perm 0 (c f₀) hT.paired).mem_iff.2 (List.mem_append_left _ hx))
    have hσ : σ^[i] b₀ ∈ T.leaves σ b₀ := by
      rw [← hφ i hi, ← TreeShape.map_leaves _ σ φ T 0 hφ]
      exact List.mem_map_of_mem hx
    rw [hφ i hi]
    exact hcol i hi hσ
  refine ⟨c, hc, hcY, f₀, hT, φ, hblock, fun i hi => ⟨hφ i hi, hword i hi⟩,
    fun x hx => congrArg treeColour (hleaf x hx), fun f hf => ?_, fun X a y hX => ?_⟩
  · by_contra hne
    obtain ⟨x, hx, rfl⟩ := hT.covered f hne
    rw [hleaf x hx] at hf
    exact Option.some_ne_none _ hf
  · refine ⟨D, V, E, F, ‹_›, M, o, base, Y, Γ, j, disc, h, q, hq, X, fun _ _ => rfl, D', V', E', F',
      ‹_›, N, q', c, U, μ, A', f₀, hT, hblock, P', ?_⟩
    rw [hX, map_smul, map_smul, ← hA, Linear.smul_comp]

end ShortProofs.TuraevViroExtended
