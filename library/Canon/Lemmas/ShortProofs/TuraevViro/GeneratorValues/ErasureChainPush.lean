/-
Chains of vertex erasures through a change of first sides and the erasure of an edge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainEdge
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainRebase

/-!
# Chains through a contraction

A chain of vertex erasures that keeps the first sides and the ends of an edge passes through the
change to these first sides followed by the contraction along the edge.

## Main results

* `VertexChain.exists_push`: the chain below.
* `mem_range_of_push`: the darts that the chain below keeps.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' Dn Vn En Fn : Type t} [Finite D] [Finite D'] [Finite Dn]
  {M : CombinatorialMapB D V E F} {N : CombinatorialMapB Dn Vn En Fn}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {p : Orientation N} {o' : Orientation M'}
  {base bB : F → D} {c : Fn → Dn} {base' : F' → D'}
  {Z : F → Option (Center C)} {W : Fn → Option (Center C)} {Z' : F' → Option (Center C)}
  {κ : Dn → D} {l : List D} {A : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C N p c W}

/-- **A chain through a change of first sides and a contraction.** -/
theorem VertexChain.exists_push (Q : VertexChain k M o base Z N p c W κ l A)
    (hB : ∀ f, M.face (base f) = M.face (bB f)) (hBY : ∀ f, Z f ≠ none → base f = bB f)
    (hc : EraseCompatible M M' ι d o o' bB base') (hn : Z' (hc.1.faceMap (M.face d)) = none)
    (hZ : ∀ f, Z' (hc.1.faceMap f) = Z f) (hk : ∀ f, bB f ∈ Set.range κ) (hd : d ∈ Set.range κ)
    (hd' : M.flip d ∈ Set.range κ) :
    ∃ (c₁ : Fn → Dn) (h₁ : ∀ f, N.face (c f) = N.face (c₁ f))
      (hY₁ : ∀ f, W f ≠ none → c f = c₁ f) (Dm Vm Em Fm : Type t) (_ : Finite Dm)
      (N' : CombinatorialMapB Dm Vm Em Fm) (p' : Orientation N') (c' : Fm → Dm)
      (W' : Fm → Option (Center C)) (κ' : Dm → D') (ι' : Dm → Dn) (d' : Dn) (l' : List D')
      (A' : extendedSpace k C M' o' base' Z' →ₗ[k] extendedSpace k C N' p' c' W')
      (hc' : EraseCompatible N N' ι' d' p p' c₁ c') (hn' : W' (hc'.1.faceMap (N.face d')) = none)
      (hW : ∀ f, W' (hc'.1.faceMap f) = W f),
      VertexChain k M' o' base' Z' N' p' c' W' κ' l' A' ∧ (∀ x, ι (κ' x) = κ (ι' x)) ∧
        κ d' = d ∧ l'.map ι = l ∧ ∀ z,
          A' (extendedEraseEdgeNet k hc hn
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hZ f)))
                (extendedRebase k o hB hBY z))) =
            extendedEraseEdgeNet k hc' hn'
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hW f)))
                (extendedRebase k p h₁ hY₁ (A z))) := by
  have hbB : ∀ f, M.face (bB f) = f := hc.face_base
  obtain ⟨c₁, T₁, h₁, hY₁, Q₁, heq₁⟩ := Q.exists_rebase hbB hB hBY hk
  obtain ⟨Dm, Vm, Em, Fm, _, N', p', c', W', κ', ι', d', l', A', hc', hn', hW, hA', hsq, hd₂, hl,
    heq⟩ := Q₁.exists_edgeSquare hc hn hZ hd hd'
  refine ⟨c₁, h₁, hY₁, Dm, Vm, Em, Fm, ‹_›, N', p', c', W', κ', ι', d', l', A', hc', hn', hW, hA',
    hsq, hd₂, hl, fun z => ?_⟩
  rw [heq₁ z]
  exact heq _

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The chain below keeps the darts over those that the chain above keeps. -/
theorem mem_range_of_push (hE : M.IsEdgeErasure M' ι d)
    (Q : VertexChain k M o base Z N p c W κ l A) (hd : d ∈ Set.range κ)
    (hd' : M.flip d ∈ Set.range κ) {Dm Vm Em Fm : Type t} [Finite Dm]
    {N' : CombinatorialMapB Dm Vm Em Fm} {p' : Orientation N'} {c' : Fm → Dm}
    {W' : Fm → Option (Center C)} {κ' : Dm → D'} {l' : List D'}
    {A' : extendedSpace k C M' o' base' Z' →ₗ[k] extendedSpace k C N' p' c' W'}
    (hA' : VertexChain k M' o' base' Z' N' p' c' W' κ' l' A') (hl : l'.map ι = l) {z : D'}
    (hz : ι z ∈ Set.range κ) : z ∈ Set.range κ' := by
  refine (hA'.mem_range_iff k z).2 fun u hu => ?_
  have hmem : ι u ∈ l := hl ▸ List.mem_map_of_mem hu
  obtain ⟨h₁, h₂⟩ := (Q.mem_range_iff k (ι z)).1 hz _ hmem
  refine ⟨fun e => h₁ (congrArg ι e), fun e => h₂ ?_⟩
  rw [e]
  refine apply_rot_of_notMem hE fun e' => ?_
  have hout : M.rot (ι u) ∉ Set.range κ := fun hr =>
    ((Q.mem_range_iff k _).1 hr _ hmem).2 rfl
  rcases e' with e' | e'
  · exact hout (e'.symm ▸ hd)
  · exact hout (Set.mem_singleton_iff.1 e' ▸ hd')

end ShortProofs.TuraevViroExtended
