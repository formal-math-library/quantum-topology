/-
The tree values of two bands on a sphere whose spines take the two ways around a cell.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.DigonBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideTurnsValues

/-!
# Two ways around a cell on a sphere

Let the union of two spines on a sphere be subdivided edges, two of which have the same ends and
bound a cell, and let each band leave out one of the two.  On the image of the cylinder operator
the tree values of the functionals of the two bands then agree up to weights.

## Main results

* `IsSlideTurns.exists_digon_values`: **the two tree values**.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet TreeShape
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

attribute [local instance] Reduction.finite

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ Γ₁ Γ₂ : Set E}
  {o p : Orientation M} {tw : D → D} {lL lQ lr : List D} {L L' Q Q' : D} {Δ : List D}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {Rm₁ κ₁ Rm₂ κ₂ : Type t} [Finite Rm₁] [Fintype κ₁] [Finite Rm₂] [Fintype κ₂]
  {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂} {j₁ : Rm₁ → D} {j₂ : Rm₂ → D}
  {disc₁ : κ₁ → F} {disc₂ : κ₂ → F} {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ : Rm₂}

open Classical in
/-- **The tree values of bands on the two sides of a cell agree.**  The bands are read from one
side with one shape, and `p` runs alike along the two paths. -/
theorem IsSlideTurns.exists_digon_values
    (h : IsSlideTurns M Γ p tw lL lQ lr L L' [] Q Q' Δ)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
    (hf : IsFullSpine M {f | Y f = none} Γ) (hA : ∀ d, M.edge d ∉ Γ → Y (M.face d) = none)
    (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hbase : ∀ f, Y f ≠ none → ∀ v ∈ lL ++ lQ ++ lr, M.vert (base.1 f) ≠ M.vert v)
    (hΓ₁ : ∀ x, M.edge x ∈ Γ₁ ↔
      M.edge x ∈ Γ ∧ (∀ v ∈ lL, x ≠ v ∧ x ≠ tw v) ∧ x ≠ L' ∧ x ≠ L)
    (hΓ₂ : ∀ x, M.edge x ∈ Γ₂ ↔
      M.edge x ∈ Γ ∧ (∀ v ∈ lQ, x ≠ v ∧ x ≠ tw v) ∧ x ≠ Q ∧ x ≠ Q')
    (h₁ : IsBandIn S₁ M o base Y Γ₁ j₁ disc₁) (hs₁ : h₁.cutRim.IsCutSphere k C o base)
    (hroot₁ : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S₁.next), q = q')
    (hv₁ : M.vert (j₁ b₁) ≠ M.vert (M.flip (j₁ b₁)))
    (hpair₁ : ∀ b, pair₁ b ≠ b → M.flip (j₁ b) = j₁ (pair₁ b))
    (hpair₁' : ∀ b, pair₁ b = b → Y (M.face (M.flip (j₁ b))) ≠ none)
    {sgn₁ : Rm₁ → Bool} (hsgn₁ : ∀ b, p.1 (M.flip (j₁ b)) = sgn₁ b)
    (h₂ : IsBandIn S₂ M o base Y Γ₂ j₂ disc₂) (hs₂ : h₂.cutRim.IsCutSphere k C o base)
    (hroot₂ : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S₂.next), q = q')
    (hv₂ : M.vert (j₂ b₂) ≠ M.vert (M.flip (j₂ b₂)))
    (hpair₂ : ∀ b, pair₂ b ≠ b → M.flip (j₂ b) = j₂ (pair₂ b))
    (hpair₂' : ∀ b, pair₂ b = b → Y (M.face (M.flip (j₂ b))) ≠ none)
    {sgn₂ : Rm₂ → Bool} (hsgn₂ : ∀ b, p.1 (M.flip (j₂ b)) = sgn₂ b)
    (hside : p.1 L = p.1 Q) (hat : ∃ b, j₁ b = Q)
    {T : TreeShape} (hT : T.len 0 ≠ 0)
    {l₁ : List Rm₁} {σ₁ τ₁ : Rm₁ → Rm₁} {d₁ : Rm₁ → κ₁}
    (hT₁ : IsTreePathShape { S₁ with sign := sgn₁ } pair₁ l₁ b₁ T σ₁ τ₁ d₁)
    (hl₁ : l₁.map j₁ = lQ ++ lr)
    {l₂ : List Rm₂} {σ₂ τ₂ : Rm₂ → Rm₂} {d₂ : Rm₂ → κ₂}
    (hT₂ : IsTreePathShape { S₂ with sign := sgn₂ } pair₂ l₂ b₂ T σ₂ τ₂ d₂)
    (hl₂ : l₂.map j₂ = lL ++ lr) (hstart : j₁ b₁ = j₂ b₂)
    {x : extendedStateSpace k C M o base Y}
    (hx : x ∈ LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)) :
    let z₁ := fun b => treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))
    let z₂ := fun b => treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
    ∃ (f₁ : 𝟙_ C ⟶ (T.block σ₁ z₁ b₁).1) (f₂ : 𝟙_ C ⟶ (T.block σ₂ z₂ b₂).1)
      (e : T.block σ₁ z₁ b₁ = T.block σ₂ z₂ b₂),
      IsBandTreeValue k r w S₁ pair₁ b₁ sgn₁ l₁ T
          (fun g θ => h₁.bandFunctional hs₁ g θ r.1 w x) _ f₁ ∧
        IsBandTreeValue k r w S₂ pair₂ b₂ sgn₂ l₂ T
          (fun g θ => h₂.bandFunctional hs₂ g θ r.1 w x) _ f₂ ∧
        w ^ lL.length • f₂ = w ^ lQ.length • (f₁ ≫ eqToHom (congrArg (·.1) e)) := by
  intro z₁ z₂
  obtain ⟨X, o', p', base', ψ, kL, kQ, kr, es, e₁, e₁', e₃, e₃', Δ₁, Δ₂, k₁, k₂, dk₁, dk₂, g₁,
    hg₁, g₂, hg₂, n, y, hy, hp', ⟨hkL, hkQ, hkr⟩, ⟨he₁, -, hes, he₃, -⟩, ⟨hk₁, hk₂⟩, hM, hB₁, hB₂,
    hval₁, hval₂⟩ := h.exists_reducedBands (pair₁ := pair₁) (pair₂ := pair₂) (b₁ := b₁) (b₂ := b₂)
      hdim r w hf hA hconn hχ hjoin hbase hΓ₁ hΓ₂ h₁ hs₁ hroot₁ hv₁ hpair₁ hpair₁' h₂ hs₂ hroot₂
      hv₂ hpair₂ hpair₂' (by obtain ⟨b, hb⟩ := hat; exact ⟨b, by simp [hb]⟩) hx
  obtain rfl : es = [] := List.map_eq_nil_iff.1 hes
  have hinj : Function.Injective X.dartBelow := X.reduces.injective
  obtain ⟨f₁, f₂, e, hf₁, hf₂, hff⟩ := exists_digon_bandTreeValues hdim r w g₁ hg₁ g₂ hg₂ hM
    (by rw [hp', hp', he₁, he₃, hside]) hB₁ hB₂
    (sgn₁ := sgn₁) (fun b => by rw [hp', X.flip_apply, hk₁, hsgn₁])
    (sgn₂ := sgn₂) (fun b => by rw [hp', X.flip_apply, hk₂, hsgn₂]) hT hT₁
    (List.map_injective_iff.2 hinj (by
      rw [List.map_map, List.map_append, hkQ, hkr, ← hl₁]
      exact List.map_congr_left fun b _ => hk₁ b)) hT₂
    (List.map_injective_iff.2 hinj (by
      rw [List.map_map, List.map_append, hkL, hkr, ← hl₂]
      exact List.map_congr_left fun b _ => hk₂ b))
    (hinj (by rw [hk₁, hk₂, hstart])) hy
  refine ⟨w ^ n • f₁, w ^ n • f₂, e, ?_, ?_, ?_⟩
  · simpa only [← hval₁] using hf₁.smul (w ^ n)
  · simpa only [← hval₂] using hf₂.smul (w ^ n)
  · rw [← hkL, ← hkQ, List.length_map, List.length_map, smul_comm (w ^ kL.length),
      hff, Linear.smul_comp, smul_comm (w ^ kQ.length)]

end ShortProofs.TuraevViroExtended
