/-
Tree values with a separated block of listed sides moved to the front.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainSwap
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeVertexSphere
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelTrans

/-!
# The order of separated blocks

Two chains of erasures which differ by exchanging the first two blocks, separated from each other,
end in isomorphic decompositions with the same maps.  So a tree value does not change when a
block of sides along discs is moved to the front of the list, also when it comes last.

## Main results

* `VertexChain.exists_relabel_swap`: **two separated blocks exchanged.**
* `IsBandTreeValue.move_front`: **the tree values.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel leftDualColours)

section Chain

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] [Preadditive C] [Linear k C]
  {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''}
  {o : Orientation M} {o' : Orientation M'} {o'' : Orientation M''} {base : F → D}
  {base' : F' → D'} {base'' : F'' → D''} {Z : F → Option (Center C)}
  {Z' : F' → Option (Center C)} {Z'' : F'' → Option (Center C)} {ι : D' → D} {ι' : D'' → D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
  {T' : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M'' o'' base'' Z''}

/-- **Two separated blocks exchanged.** -/
theorem VertexChain.exists_relabel_swap {a c b : List D}
    (P : VertexChain k M o base Z M' o' base' Z' ι (a ++ c ++ b) T)
    (P' : VertexChain k M o base Z M'' o'' base'' Z'' ι' (c ++ a ++ b) T')
    (hsep : ∀ v ∈ c, ∀ u ∈ a, ∀ x ∈ [v, M.flip v, M.flip (M.rot v)], x ≠ u ∧ x ≠ M.rot u) :
    ∃ (R : CellRelabel M' M'') (hZ : ∀ f, Z' f = Z'' (R.face f))
      (ho : ∀ d, o'.1 d = o''.1 (R.dart d)) (hb : ∀ f, R.dart (base' f) = base'' (R.face f)),
      ∀ z, relabelNet R hZ ho hb k (T z) = T' z := by
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, o₁, base₁, Z₁, κ₁, ν₁, b₁, U₁, W₁, H₁, G₁, hb₁, hν₁, hT₁⟩ :=
    P.exists_split (a ++ c) b rfl
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, o₂, base₂, Z₂, κ₂, ν₂, b₂, U₂, W₂, H₂, G₂, hb₂, hν₂, hT₂⟩ :=
    P'.exists_split (c ++ a) b rfl
  obtain ⟨Da, Va, Ea, Fa, _, Ma, oa, basea, Za, κa, νa, ba, Ua, Wa, Ha, -, -, -, -⟩ :=
    H₁.exists_split a c rfl
  obtain ⟨Dc, Vc, Ec, Fc, _, Mc, oc, basec, Zc, κc, νc, bc, Uc, Wc, Hc, -, -, -, -⟩ :=
    H₂.exists_split c a rfl
  obtain ⟨Dm, Vm, Em, Fm, _, N, p, cN, WN, μ, μ', la, l', A, B, PA, PB, hsq, hla, hl', hAB⟩ :=
    Ha.exists_chainSquare Hc fun v hv =>
      ⟨(Ha.mem_range_iff k _).2 fun u hu => hsep v hv u hu _ (by simp),
        (Ha.mem_range_iff k _).2 fun u hu => hsep v hv u hu _ (by simp),
        (Ha.mem_range_iff k _).2 fun u hu => hsep v hv u hu _ (by simp)⟩
  obtain ⟨R₁, hZ₁, ho₁, hb₁', hd₁, hR₁⟩ := H₁.exists_relabel (Ha.trans PA) (reflRelabel M)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by rw [hla]; exact List.map_id _)
  obtain ⟨R₂, hZ₂, ho₂, hb₂', hd₂, hR₂⟩ := (Hc.trans PB).exists_relabel H₂ (reflRelabel M)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by rw [hl']; exact List.map_id _)
  let R : CellRelabel M₁ M₂ :=
    ⟨R₁.dart.trans R₂.dart, R₁.vert.trans R₂.vert, R₁.edge.trans R₂.edge, R₁.face.trans R₂.face,
      fun d => by simp [R₁.map_rot, R₂.map_rot], fun d => by simp [R₁.map_flip, R₂.map_flip],
      fun d => by simp [R₁.map_vert, R₂.map_vert], fun d => by simp [R₁.map_edge, R₂.map_edge],
      fun d => by simp [R₁.map_face, R₂.map_face]⟩
  have hd : ∀ x, κ₂ (R.dart x) = κ₁ x := fun x =>
    (hd₂ _).symm.trans ((hsq _).symm.trans (hd₁ x).symm)
  obtain ⟨R', hZ', ho', hb', -, hR'⟩ := G₁.exists_relabel G₂ R
    (fun f => (hZ₁ f).trans (hZ₂ _)) (fun d => (ho₁ d).trans (ho₂ _))
    (fun f => (congrArg R₂.dart (hb₁' f)).trans (hb₂' _))
    (List.map_injective_iff.2 (H₂.injective k) (by
      rw [List.map_map, hb₂, ← hb₁]
      exact List.map_congr_left fun x _ => hd x))
  refine ⟨R', hZ', ho', hb', fun z => ?_⟩
  have e := (hR₂ z).trans (congrArg U₂ (relabelNet_refl _ _ _ z))
  have e' := (hR₁ z).trans (congrArg (A ∘ₗ Ua) (relabelNet_refl _ _ _ z))
  rw [LinearMap.comp_apply] at e e'
  rw [hT₁, hT₂, hR', ← e, ← hAB, ← e']
  exact congrArg W₂ (relabelNet_trans R₁ R₂ R (fun _ => rfl) hZ₁ ho₁ hb₁' hZ₂ ho₂ hb₂' _ _ _ _).symm

end Chain

section Band

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {Rm κ : Type t} [Finite Rm] [Fintype κ]
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
  {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {sgn : Rm → Bool} {a c b : List Rm}
  {T : TreeShape} {σ p : Rm → Rm} {d : Rm → κ}
  {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k}
  {B : Center C} {f : 𝟙_ C ⟶ B.1}

open Classical in
/-- **A block along discs moved to the front.** -/
theorem IsBandTreeValue.move_front
    (hf : IsBandTreeValue k r w S pair b₀ sgn (a ++ c ++ b) T Φ B f)
    (hS : IsTreePathShape { S with sign := sgn } pair (c ++ a ++ b) b₀ T σ p d)
    (hc : ∀ x ∈ c, pair (S.next x) = S.next x ∧ pair x = x)
    (hsep : ∀ v ∈ c, ∀ u ∈ a, v ≠ u ∧ S.next u ≠ v ∧ S.next v ≠ u) :
    IsBandTreeValue k r w S pair b₀ sgn (c ++ a ++ b) T Φ B f := by
  obtain ⟨D, V, E, F, _, M, o, base, Y, Γ, j, disc, h, q, hq, x, hx, D', V', E', F', _, M', o',
    base', Z', ι, L, f₀, hT, e, P, rfl⟩ := hf
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, o₁, base₁, Z₁, ι₁, L₁, f₁, hT₁, P₁, -⟩ :=
    hS.exists_tree (h.reorient hq)
  have hinj := h.band.cutRim.injective
  obtain ⟨R, hZ, ho, hb, hR⟩ := VertexChain.exists_relabel_swap (a := a.map j) (c := c.map j)
    (b := b.map j) (by simpa only [← List.map_append] using P)
    (by simpa only [← List.map_append] using P₁) (fun v hv u hu y hy => by
      obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
      obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hu
      obtain ⟨hne, hun, hvn⟩ := hsep v hv' u hu'
      have hfar : ∀ x, pair x = x → ∀ y, M.flip (j x) ≠ j y := fun x hx y e =>
        h.ne_flip_side y hx e.symm
      rw [h.rot_rim u]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · refine ⟨fun e => hne (hinj e), fun e => ?_⟩
        by_cases hd : pair (S.next u) = S.next u
        · exact h.ne_flip_side v hd e
        · exact hfar v (hc v hv').2 (S.next u) (by rw [e, M.flip_flip])
      · exact ⟨hfar v (hc v hv').2 u, fun e => hun (hinj (M.flip.injective e)).symm⟩
      · rw [h.rot_rim v, M.flip_flip]
        refine ⟨fun e => hvn (hinj e), fun e => ?_⟩
        exact hfar _ (hc v hv').1 (S.next u) (by rw [e, M.flip_flip]))
  have hf₁ : R.face f₀ = f₁ := by
    have hnone : ∀ g, Z₁ g = none → Y (M.face (ι₁ (base₁ g))) = none := fun g hg =>
      Option.map_eq_none_iff.1 ((P₁.colour_eq k base.2 g).trans hg)
    have h₁ := hnone f₁ hT₁.ordinary
    have h₂ := hnone _ ((hZ f₀).symm.trans hT.ordinary)
    rw [← hT₁.face_base (R.face f₀), ← hT₁.face_base f₁, P₁.face_eq_iff k]
    exact h.eq_of_none _ _ h₂ h₁
  refine ⟨D, V, E, F, ‹_›, M, o, base, Y, Γ, j, disc, h, q, hq, x, hx, D₁, V₁, E₁, F₁, ‹_›, M₁,
    o₁, base₁, Z₁, ι₁, L₁, f₁, hT₁, (treeBlock_relabel R hb hZ hf₁).trans e, P₁, ?_⟩
  rw [evalTree_relabelNet R hZ ho hb hT hT₁ hf₁, hR, Category.assoc, eqToHom_trans]

end Band

end ShortProofs.TuraevViroExtended

end
