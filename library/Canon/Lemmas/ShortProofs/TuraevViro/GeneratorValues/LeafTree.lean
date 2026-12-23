/-
The tree of a band read from the loop of one of its discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CircleLeaf
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorSpheres
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainBase

/-!
# Trees read from a leaf

A band has a chain down to its tree for its first sides and one for first sides that start the
cell of the band at a leaf.  The two differ by a change of first sides, and below the second chain
the loop of the disc of the leaf starts its two 2-cells.

## Main results

* `IsTreePathShape.exists_leafTree`: **the two chains and the loop.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours base_eq_of_leftDualColours_ne_none)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {Rm κ : Type t} [Finite Rm] {S : BandShape C Rm κ} {pair : Rm → Rm}
  {b₀ : Rm} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base base' : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
  {j : Rm → D} {disc : κ → F} {U K V₀ : List Rm} {T : TreeShape} {σ p : Rm → Rm}
  {d : Rm → κ} {i : κ} {a : Rm}

open Classical in
/-- **The tree of a band and the loop of a leaf.** -/
theorem IsTreePathShape.exists_leafTree
    (hS : IsTreePathShape S pair (U ++ K ++ V₀) b₀ T σ p d)
    (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc)
    (hb : ∀ f, Y f ≠ none → base.1 f = base'.1 f) (ha : a ∈ T.leaves σ b₀)
    (hbase : base'.1 (M.face (j a)) = j a) (hside : ∀ b, b ∈ S.side i ↔ b = a ∨ b ∈ K)
    (hK : ∀ b ∈ K, S.next b ∈ S.side i)
    (hoff : ∀ b ∈ U ++ V₀, b ∉ S.side i ∧ S.next b ∉ S.side i) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (o' : Orientation M') (bR bn : F' → D') (Z' : F' → Option (Center C)) (ι : D' → D)
      (hRn : ∀ f, M'.face (bR f) = M'.face (bn f)) (hRnY : ∀ f, Z' f ≠ none → bR f = bn f)
      (AR : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C M' o' bR Z')
      (A : extendedSpace k C M o base'.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C M' o' bn Z') (x : D') (c : F'),
      VertexChain k M o base.1 (leftDualColours Y) M' o' bR Z' ι ((U ++ K ++ V₀).map j) AR ∧
        VertexChain k M o base'.1 (leftDualColours Y) M' o' bn Z' ι ((U ++ K ++ V₀).map j) A ∧
        (∀ u, extendedRebase k o' hRn hRnY (AR u) = A (extendedRebase k o
          (fun f => (base.2 f).trans (base'.2 f).symm)
          (base_eq_of_leftDualColours_ne_none Y hb) u)) ∧
        IsTreeSphere M' bR Z' (M'.face x) T ∧
        (∀ m < T.len 0, ι ((⇑(M'.rot⁻¹ * M'.flip))^[m] (bR (M'.face x))) = j (σ^[m] b₀)) ∧
        (∀ m < T.len 0, σ^[m] b₀ ∈ T.leaves σ b₀ →
          Z' (M'.face (M'.flip ((⇑(M'.rot⁻¹ * M'.flip))^[m] (bR (M'.face x))))) =
            leftDualColours (fun i => some (S.colour i)) (d (σ^[m] b₀))) ∧
        (treeObject M' bR Z' (M'.face x) T = (T.block σ
          (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) b₀ :
            DrinfeldCenter C)) ∧
        x ∈ T.leaves (⇑(M'.rot⁻¹ * M'.flip)) (bR (M'.face x)) ∧
        ι x = j a ∧ ι (bn c) = base'.1 (disc i) ∧ M'.face x ≠ c ∧ M'.face (M'.flip x) = c ∧
        bn c = M'.flip x ∧ bn (M'.face x) = x ∧ M'.vert (M'.flip x) = M'.vert x ∧
        walk M' (bn c) = [M'.flip x] ∧
        (∀ f, Z' f = none → f = M'.face x) ∧
        ∀ y, M.face (ι y) = disc i ∨ M.face (M.flip (ι y)) = disc i ↔ y = x ∨ y = M'.flip x := by
  obtain ⟨D', V', E', F', _, M', o', bR, Z', ι, AR, f₀', -, PR, -⟩ := hS.exists_tree h
  obtain ⟨f₀, hT, hword, hcol, hobj⟩ := hS.isTreeSphere_of_chain h PR
  have hRface := PR.face_base' k base.2
  have hinj := PR.injective k
  -- the leaf is kept
  obtain ⟨m, hm, hma⟩ := List.mem_iterate.1 (T.mem_word_of_mem_leaves _ _ ha)
  set s := ⇑(M'.rot⁻¹ * M'.flip)
  have hxa : ι (s^[m] (bR f₀)) = j a := (hword m hm).trans (congrArg j hma.symm)
  have hk : ∀ f, base'.1 f ∈ Set.range ι := fun f => by
    by_cases hf : Y f = none
    · obtain rfl := h.eq_of_none f _ hf (h.band.cutRim.face_rim a)
      exact ⟨_, hxa.trans hbase.symm⟩
    · rw [← hb f hf]
      exact PR.base_mem_range base.2 f
  obtain ⟨bn, A, hRn, hRnY, P, hA⟩ := PR.exists_rebase base'.2
    (fun f => (base.2 f).trans (base'.2 f).symm) (base_eq_of_leftDualColours_ne_none Y hb) hk
  obtain ⟨x, c, hx, hc, hne, hcx, hbc, hbx, hloop, hxn, hone, hdisc⟩ :=
    hS.exists_circleLeaf h (fun f hf => (hb f hf).symm) ha hbase hside hK hoff P
  obtain rfl : f₀ = M'.face x := by
    rw [← hRface f₀]
    exact hone _ (by rw [hRface]; exact hT.ordinary)
  have : Nonempty D' := ⟨x⟩
  have hleaf : x ∈ T.leaves s (bR (M'.face x)) := by
    rw [← TreeShape.map_leaves σ s (Function.invFun ι ∘ j) T 0 (i := b₀) fun n hn => ?_]
    · refine List.mem_map.2 ⟨a, ha, ?_⟩
      rw [Function.comp_apply, ← hx]
      exact Function.leftInverse_invFun hinj x
    · rw [Function.comp_apply, ← hword n hn]
      exact Function.leftInverse_invFun hinj _
  have hfar : M.face (ι (M'.flip x)) = disc i := by
    rw [← base'.2 (disc i), ← hc, hbc]
  have hwalk : walk M' (bn c) = [M'.flip x] := by
    rw [← hRnY c fun e => hne (by rw [← hRface c, ← hone _ (by rw [hRface]; exact e)]), ← hcx]
    exact hT.disc x hleaf
  refine ⟨D', V', E', F', ‹_›, M', o', bR, bn, Z', ι, hRn, hRnY, AR, A, x, c, PR, P, hA, hT,
    hword, hcol, hobj, hleaf, hx, hc, hne, hcx, hbc, hbx, hloop, hwalk,
    fun f hf => (hRface f).symm.trans (hone _ (by rw [hRface]; exact hf)),
    fun y => ⟨hdisc y, ?_⟩⟩
  rintro (rfl | rfl)
  · rw [hx]
    exact (h.onDisc_iff a i).2 ((hside a).2 (Or.inl rfl))
  · exact Or.inl hfar

end ShortProofs.TuraevViroExtended

end
