/-
Maps of coloured graphs through which the functionals of bands pass.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandMoves

/-!
# Maps that pass bands

A linear map of coloured graphs of given colours passes the bands of a spine when it keeps fixed
graphs and carries every band in the spine to one of the same shape, the functional multiplied by
the weight of one vertex a given number of times.  Forward moves have this property; so have
composites that go back along the erasure of an edge, where the moves form no chain.

## Main definitions

* `PassesBands`: the property.

## Main results

* `PassesBands.trans`, `BandMoves.passesBands`: composites and forward moves.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- `L` keeps fixed graphs, and every band with its spine in `Γ` has below it a band of the same
shape whose functional after `L`, times `w ^ n`, is that of the band. -/
def PassesBands {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
    (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C)) (Γ : Set E)
    (M' : CombinatorialMapB D' V' E' F') (o' : Orientation M')
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) (Y' : F' → Option (Center C))
    (ι : D' → D) (n : ℕ)
    (L : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
      extendedSpace k C M' o' base'.1 (leftDualColours Y')) : Prop :=
  (∀ x ∈ fixedNets k M o base.1 (leftDualColours Y),
      L x ∈ fixedNets k M' o' base'.1 (leftDualColours Y')) ∧
    ∀ {Rm : Type t} [Finite Rm] {κ : Type t} [Fintype κ] {S : BandShape C Rm κ} {Γ₀ : Set E}
      {j : Rm → D} {disc : κ → F} (h : IsBandIn S M o base Y Γ₀ j disc), Γ₀ ⊆ Γ →
      ∀ hs : h.cutRim.IsCutSphere k C o base,
      ∃ (Γ₀' : Set E') (j' : Rm → D') (disc' : κ → F')
        (h' : IsBandIn S M' o' base' Y' Γ₀' j' disc')
        (hs' : h'.cutRim.IsCutSphere k C o' base'),
        (∀ x, M'.edge x ∈ Γ₀' ↔ M.edge (ι x) ∈ Γ₀) ∧ (∀ b, ι (j' b) = j b) ∧
          (∀ i, ι (base'.1 (disc' i)) = base.1 (disc i)) ∧
          ∀ (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q)
            (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
            (r : {r : SimpleClass C → k //
              ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
            (w : k), w ≠ 0 → ∀ x : extendedSpace k C M o base.1 (leftDualColours Y),
              h.bandNet hs g θ r w x = w ^ n * h'.bandNet hs' g θ r w (L x)

variable {k C} {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {o : Orientation M} {o' : Orientation M'}
  {o'' : Orientation M''} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {base'' : {b : F'' → D'' // ∀ f, M''.face (b f) = f}} {Y : F → Option (Center C)}
  {Y' : F' → Option (Center C)} {Y'' : F'' → Option (Center C)} {Γ : Set E} {Γ' : Set E'}
  {ι : D' → D} {ι' : D'' → D'} {m n : ℕ}
  {L : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
    extendedSpace k C M' o' base'.1 (leftDualColours Y')}
  {L' : extendedSpace k C M' o' base'.1 (leftDualColours Y') →ₗ[k]
    extendedSpace k C M'' o'' base''.1 (leftDualColours Y'')}

omit [IsSpherical C] in
/-- Composites. -/
theorem PassesBands.trans (h₁ : PassesBands k C M o base Y Γ M' o' base' Y' ι m L)
    (hΓ : ∀ x, M'.edge x ∈ Γ' ↔ M.edge (ι x) ∈ Γ)
    (h₂ : PassesBands k C M' o' base' Y' Γ' M'' o'' base'' Y'' ι' n L') :
    PassesBands k C M o base Y Γ M'' o'' base'' Y'' (ι ∘ ι') (m + n) (L' ∘ₗ L) := by
  refine ⟨fun x hx => h₂.1 _ (h₁.1 x hx), fun h hsub hs => ?_⟩
  obtain ⟨Γ₁, j₁, disc₁, hb₁, hs₁, hm₁, hj₁, hd₁, hv₁⟩ := h₁.2 h hsub hs
  have hsub' : Γ₁ ⊆ Γ' := fun e he => by
    obtain ⟨x, rfl⟩ := M'.edge_surjective e
    exact (hΓ x).2 (hsub ((hm₁ x).1 he))
  obtain ⟨Γ₂, j₂, disc₂, hb₂, hs₂, hm₂, hj₂, hd₂, hv₂⟩ := h₂.2 hb₁ hsub' hs₁
  refine ⟨Γ₂, j₂, disc₂, hb₂, hs₂, fun x => (hm₂ x).trans (hm₁ _),
    fun b => (congrArg ι (hj₂ b)).trans (hj₁ b), fun i => (congrArg ι (hd₂ i)).trans (hd₁ i),
    fun g θ r w hw x => ?_⟩
  rw [hv₁ g θ r w hw x, hv₂ g θ r w hw, pow_add, mul_assoc]
  rfl

/-- Forward moves pass bands. -/
theorem BandMoves.passesBands
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (P : BandMoves k C M o base Y Γ M' o' base' Y' Γ' ι n L) :
    PassesBands k C M o base Y Γ M' o' base' Y' ι n L := by
  refine ⟨fun x hx => P.mapsTo_fixedNets hdim hx, fun h hsub hs => ?_⟩
  obtain ⟨Γ₀', j', disc', h', hs', hm, hj, hd, hv⟩ := P.exists_band hdim h hsub hs
  exact ⟨Γ₀', j', disc', h', hs', hm, hj, hd, fun g θ r w _ x => hv g θ r w x⟩

end ShortProofs.TuraevViroExtended
