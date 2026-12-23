import Canon.Lemmas.Supergeometry.Line.FlatTwist
import Canon.Lemmas.Supergeometry.Line.FockTwist

/-!
# The Clifford twist in dimension `1|1`

## Main definitions

* `Supermanifold.LineBordism.fockSystem`: the Fock spaces of a bordism over all parameters.
* `Supermanifold.flatCliffordTwist`: the twist that they form.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

namespace Supermanifold

open LineBordism

/-- The Fock spaces of a bordism over all parameters. -/
def LineBordism.fockSystem {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁)
    (n : ℤ) : LocalSystem S.space where
  fibre := B.Fock n
  parity _ := Fock.Pieces.parity _
  parity_parity _ := Fock.Space.parity_parity
  transport := B.transport n
  bijective_transport := B.eventually_bijective_transport n
  transport_parity := B.eventually_transport_parity n
  transport_transport := B.eventually_transport_transport n

/-- The Fock spaces of bordisms form a locally constant twist. -/
def flatCliffordTwist (n : ℤ) : FlatTwist.{0} where
  obj B := B.fockSystem n
  map _ h := ⟨h.fock n, h.fock_parity n, h.eventually_fock_transport n⟩
  bijective_map _ h := h.bijective_fock n
  map_id h := h.fock_id n
  map_comp _ _ hφ hψ h := hφ.fock_comp n hψ h
  map_flip h := h.fock_flip n
  glue h := ⟨h.fock n, h.parity_fock n, h.eventually_fock_transport n⟩
  existsUnique_glue g s _ _ _ b hb := g.existsUnique_fock n s b hb
  glue_assoc a b c d := a.fock_assoc n b c d
  map_glue g' g _ _ _ h₁ h₂ h e₁ e₂ := g'.fock_map n g h₁ h₂ h e₁ e₂
  one := fockOne n
  isFlat_one := eventually_transport_one n
  map_one _ h := h.fock_one n
  one_glue B := B.one_fock n
  glue_one B := B.fock_one n
  union w := ⟨w.fock n, w.parity_fock n, w.eventually_fock_transport n⟩
  bijective_union w := w.bijective_fock n
  union_comm w w' s _ _ _ _ := w.fock_comm n w' s
  union_assoc a b c d := a.fock_assoc n b c d
  map_union w' w _ _ _ hφ hψ hχ e₁ e₂ := w'.fock_map n w hφ hψ hχ e₁ e₂
  glue_union g h k w₁ w₂ w e₁ e₂ e₃ e₄ s _ y₁ x₂ _ _ _ :=
    g.fock_union n h k w₁ w₂ w e₁ e₂ e₃ e₄ s y₁ x₂
  existsUnique_smul_one _ hY := existsUnique_smul_fockOne n hY
  one_union w h _ := w.one_fock n h

end Supermanifold

end
