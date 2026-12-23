/-
The braiding on the values of pants read from the outer circle.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidTurnsValues
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsTurnValue

/-!
# The braiding on the values of pants

On a decomposition that reduces to the paths of a braiding the values of the two pairs of pants,
read from the outer circle and carried to any colours, differ by the braiding of the colours of
the inner circles.

## Main results

* `IsBraidTurns.pantsLegs_eq_comp_braiding`: **the law of the braiding for the values of pants.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet TreeShape
open TuraevViro.Excision (leftDualColours)

section Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {B B' S S' A A' : C}

/-- The braiding before three legs bracketed to the left is the braiding after them. -/
theorem braiding_straightLegs (b : B ⟶ B') (c : S ⟶ S') (a : A ⟶ A') :
    ((α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom) ≫ ((c ⊗ₘ (b ⊗ₘ a)) ≫ (α_ S' B' A').inv) =
      ((b ⊗ₘ (c ⊗ₘ a)) ≫ (α_ B' S' A').inv) ≫ (β_ B' S').hom ▷ A' := by
  simp only [Category.assoc, MonoidalCategory.associator_inv_naturality,
    Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, BraidedCategory.braiding_naturality]

end Legs

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ Γ₀ Γ₂ : Set E} {N : ℕ}
  {p : Fin 6 → Fin (N + 1) → D} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {R₀ R₂ κ₀ κ₂ : Type t} [Finite R₀] [Finite R₂] [Fintype κ₀] [Fintype κ₂]
  {S₀ : BandShape C R₀ κ₀} {S₂ : BandShape C R₂ κ₂} {j₀ : R₀ → D} {j₂ : R₂ → D}
  {disc₀ : κ₀ → F} {disc₂ : κ₂ → F}
  {pair₀ : R₀ → R₀} {pair₂ : R₂ → R₂} {root₀ b₀ : R₀} {root₂ b₂ : R₂}
  {A₁ A₂ CL CR CU : List R₀} {A₁' A₂' CL' CR' CU' : List R₂}
  {d₀ d₁ d₂ : κ₀} {c₀ c₁ c₂ : κ₂}

/-- **The values of the two pairs of pants, read from their outer circles and carried to any
colours, differ by the braiding.** -/
theorem IsBraidTurns.pantsLegs_eq_comp_braiding (h : IsBraidTurns M Γ p) (hN : N ≠ 0)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
    (hf : IsFullSpine M {f | Y f = none} Γ) (hA : ∀ d, M.edge d ∉ Γ → Y (M.face d) = none)
    (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hbase : ∀ f, Y f ≠ none → ∃ i : Fin 6, i.1 < 3 ∧ M.vert (base.1 f) = M.vert (p i 0))
    (hY : ∀ i a, Y (M.face (p i a)) = none)
    (hY' : ∀ i a, Y (M.face (M.flip (p i a))) = none ↔ 3 ≤ i)
    (hΓ₀ : ∀ x, M.edge x ∈ Γ₀ ↔ ∃ i, i ≠ 3 ∧ ∃ a, x = p i a ∨ x = M.flip (p i a))
    (hΓ₂ : ∀ x, M.edge x ∈ Γ₂ ↔ ∃ i, i ≠ 5 ∧ ∃ a, x = p i a ∨ x = M.flip (p i a))
    (h₀ : IsBandIn S₀ M o base Y Γ₀ j₀ disc₀) (hs₀ : h₀.cutRim.IsCutSphere k C o base)
    (hR₀ : IsPantsRim S₀ pair₀ root₀ A₁ A₂ CL CR CU d₂ d₁ d₀)
    (hpaths₀ : [A₁, A₂, CL, CR, CU].map (List.map j₀) =
      ([5, 4, 2, 1, 0] : List (Fin 6)).map fun i => List.ofFn (p i))
    (hpair₀ : ∀ b, pair₀ b ≠ b → M.flip (j₀ b) = j₀ (pair₀ b))
    (hpair₀' : ∀ b, pair₀ b = b → Y (M.face (M.flip (j₀ b))) ≠ none)
    (hb₀ : CU.head? = some b₀)
    (h₂ : IsBandIn S₂ M o base Y Γ₂ j₂ disc₂) (hs₂ : h₂.cutRim.IsCutSphere k C o base)
    (hR₂ : IsPantsRim S₂ pair₂ root₂ A₁' A₂' CL' CR' CU' c₁ c₂ c₀)
    (hpaths₂ : [A₁', A₂', CL', CR', CU'].map (List.map j₂) =
      ([4, 3, 1, 2, 0] : List (Fin 6)).map fun i => List.ofFn (p i))
    (hpair₂ : ∀ b, pair₂ b ≠ b → M.flip (j₂ b) = j₂ (pair₂ b))
    (hpair₂' : ∀ b, pair₂ b = b → Y (M.face (M.flip (j₂ b))) ≠ none)
    (hb₂ : CU'.head? = some b₂)
    {x : extendedStateSpace k C M o base Y}
    (hx : x ∈ LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)) :
    let z₀ : κ₀ → Center C := fun i => treeColour (leftDualColours (fun i => some (S₀.colour i)) i)
    let z : κ₂ → Center C := fun i => treeColour (leftDualColours (fun i => some (S₂.colour i)) i)
    let B₀ := z₀ d₀ ⊗ ((z₀ d₂ ⊗ 𝟙_ (Center C)) ⊗ ((z₀ d₁ ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ (Center C)))
    let B₂ := z c₀ ⊗ ((z c₁ ⊗ 𝟙_ (Center C)) ⊗ ((z c₂ ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ (Center C)))
    ∀ (f₀ : 𝟙_ C ⟶ B₀.1) (f₂ : 𝟙_ C ⟶ B₂.1),
      IsBandTreeValue k r w S₀ pair₀ b₀ (rimSign pair₀ [A₁, A₂])
          (rimSides S₀ [A₁, A₂] [d₂, d₁, d₀]) (leaf (spike (leaf nil) (spike (leaf nil) nil)))
          (fun g θ => h₀.bandFunctional hs₀ g θ r.1 w x) B₀ f₀ →
      IsBandTreeValue k r w S₂ pair₂ b₂ (rimSign pair₂ [A₁', A₂'])
          (rimSides S₂ [A₁', A₂'] [c₁, c₂, c₀]) (leaf (spike (leaf nil) (spike (leaf nil) nil)))
          (fun g θ => h₂.bandFunctional hs₂ g θ r.1 w x) B₂ f₂ →
      ∃ (e₀ : z₀ d₀ = z c₀) (e₁ : z₀ d₁ = z c₁) (e₂ : z₀ d₂ = z c₂),
        ∀ {Y' L R : Center C} (a : z c₀ ⟶ Y') (b : z c₁ ⟶ L) (c : z c₂ ⟶ R),
          f₂ ≫ (pantsLegs a b c).f =
            (f₀ ≫ (pantsLegs (eqToHom e₀ ≫ a) (eqToHom e₂ ≫ c) (eqToHom e₁ ≫ b)).f) ≫
              (Y' ◁ (β_ R L).hom).f := by
  classical
  intro z₀ z B₀ B₂ f₀ f₂ hf₀ hf₂
  obtain ⟨g₀, g₂, hg₀, hg₂, hgg⟩ := h.exists_bandTreeValues hdim r w hf hA hconn hχ hjoin hbase
    hY hY' hΓ₀ hΓ₂ h₀ hs₀ hR₀ hpaths₀ hpair₀ hpair₀' h₂ hs₂ hR₂ hpaths₂ hpair₂ hpair₂' hx
  -- the discs across the circles
  have hcell : ∀ {R κ : Type t} {S : BandShape C R κ} {Δ : Set E} {j : R → D} {disc : κ → F}
      (hb : IsBandIn S M o base Y Δ j disc) {c : κ} {L : List R} {i : Fin 6},
      S.side c = L.reverse → L.map j = List.ofFn (p i) →
      Y (M.face (M.flip (p i (Fin.last N)))) = some (S.colour c) := by
    intro R κ S Δ j disc hb c L i hc e
    obtain ⟨b, hb', hb''⟩ := List.mem_map.1
      (e ▸ List.mem_ofFn.2 ⟨_, rfl⟩ : p i (Fin.last N) ∈ L.map j)
    have hm : M.flip (j b) ∈ walk M (base.1 (disc c)) := by
      rw [← hb.side_eq c, hc]
      exact List.mem_map.2 ⟨b, List.mem_reverse.2 hb', rfl⟩
    rw [hb''] at hm
    rw [((mem_walk_iff M _ _).1 hm).trans (base.2 _), hb.colour_eq]
  obtain ⟨-, -, eL, eR, eU⟩ : A₁.map j₀ = List.ofFn (p 5) ∧ A₂.map j₀ = List.ofFn (p 4) ∧
      CL.map j₀ = List.ofFn (p 2) ∧ CR.map j₀ = List.ofFn (p 1) ∧
        CU.map j₀ = List.ofFn (p 0) := by simpa using hpaths₀
  obtain ⟨-, -, eL', eR', eU'⟩ : A₁'.map j₂ = List.ofFn (p 4) ∧ A₂'.map j₂ = List.ofFn (p 3) ∧
      CL'.map j₂ = List.ofFn (p 1) ∧ CR'.map j₂ = List.ofFn (p 2) ∧
        CU'.map j₂ = List.ofFn (p 0) := by simpa using hpaths₂
  have heq : ∀ {c : κ₀} {c' : κ₂} {L : List R₀} {L' : List R₂} {i : Fin 6},
      S₀.side c = L.reverse → L.map j₀ = List.ofFn (p i) → S₂.side c' = L'.reverse →
        L'.map j₂ = List.ofFn (p i) → z₀ c = z c' := fun hc e hc' e' => by
    have := (hcell h₀ hc e).symm.trans (hcell h₂ hc' e')
    simp only [z₀, z, leftDualColours, this]
  have e₀ := heq hR₀.side.2.2 eU hR₂.side.2.2 eU'
  have e₁ := heq hR₀.side.2.1 eR hR₂.side.1 eL'
  have e₂ := heq hR₀.side.1 eL hR₂.side.2.1 eR'
  have hlen : ∀ {R : Type t} {L : List R} {j : R → D}, L.map j = List.ofFn (p 0) →
      2 ≤ L.length := fun {R L j} e => by
    have := congrArg List.length e
    rw [List.length_map, List.length_ofFn] at this
    omega
  refine ⟨e₀, e₁, e₂, fun {Y' L R} a b c => ?_⟩
  -- the colours of the first band in those of the second
  have gen : ∀ {u v t : Center C}, u = z c₂ → v = z c₁ → t = z c₀ →
      ∀ (eu : u = z c₂) (ev : v = z c₁) (et : t = z c₀)
        (f : 𝟙_ C ⟶ (t ⊗ ((u ⊗ 𝟙_ (Center C)) ⊗ ((v ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ (Center C)))).1),
      (∀ g : 𝟙_ C ⟶ ((u ⊗ 𝟙_ (Center C)) ⊗ ((v ⊗ 𝟙_ (Center C)) ⊗ (t ⊗ 𝟙_ (Center C)))).1,
        IsBandTreeValue k r w S₀ pair₀ root₀ (rimSign pair₀ [A₁, A₂])
            (rimSides S₀ [A₁, A₂] [d₂, d₁, d₀]) (spike (leaf nil) (spike (leaf nil) (leaf nil)))
            (fun g θ => h₀.bandFunctional hs₀ g θ r.1 w x)
            ((u ⊗ 𝟙_ (Center C)) ⊗ ((v ⊗ 𝟙_ (Center C)) ⊗ (t ⊗ 𝟙_ (Center C)))) g →
        f ≫ (pantsLegs (eqToHom et ≫ a) (eqToHom eu ≫ c) (eqToHom ev ≫ b)).f =
          turnEquiv (R ⊗ L).1 Y'.1 (g ≫
            ((((ρ_ _).hom ≫ eqToHom eu ≫ c) ⊗ₘ (((ρ_ _).hom ≫ eqToHom ev ≫ b) ⊗ₘ
              ((ρ_ _).hom ≫ eqToHom et ≫ a))) ≫ (α_ R L Y').inv).f)) →
      f ≫ (pantsLegs (eqToHom et ≫ a) (eqToHom eu ≫ c) (eqToHom ev ≫ b)).f =
        turnEquiv (R ⊗ L).1 Y'.1 (g₀ ≫
          ((((ρ_ (z c₂)).hom ≫ c) ⊗ₘ (((ρ_ (z c₁)).hom ≫ b) ⊗ₘ ((ρ_ (z c₀)).hom ≫ a))) ≫
            (α_ R L Y').inv).f) := by
    rintro _ _ _ rfl rfl rfl eu ev et f hf
    have := hf g₀ hg₀
    simp only [eqToHom_refl, Category.id_comp] at this ⊢
    exact this
  have hval₀ : f₀ ≫ (pantsLegs (eqToHom e₀ ≫ a) (eqToHom e₂ ≫ c) (eqToHom e₁ ≫ b)).f =
      turnEquiv (R ⊗ L).1 Y'.1 (g₀ ≫
        ((((ρ_ (z c₂)).hom ≫ c) ⊗ₘ (((ρ_ (z c₁)).hom ≫ b) ⊗ₘ ((ρ_ (z c₀)).hom ≫ a))) ≫
          (α_ R L Y').inv).f) := gen e₂ e₁ e₀ e₂ e₁ e₀ f₀ fun g hg => by
    obtain ⟨f₀', hf₀', hlegs⟩ := hR₀.exists_turnedValue r w hb₀ (hlen eU) g hg
    rw [IsBandTreeValue.unique hdim hr hw hf₀ hf₀']
    exact hlegs _ _ _
  obtain ⟨f₂', hf₂', hlegs⟩ := hR₂.exists_turnedValue r w hb₂ (hlen eU') g₂ hg₂
  rw [IsBandTreeValue.unique hdim hr hw hf₂ hf₂', hlegs a b c, hval₀, hgg]
  have key := braiding_straightLegs ((ρ_ (z c₂)).hom ≫ c) ((ρ_ (z c₁)).hom ≫ b)
    ((ρ_ (z c₀)).hom ≫ a)
  refine Eq.trans (congrArg _ ?_) ((turnEquiv_comp_tensorHom (g₀ ≫
    ((((ρ_ (z c₂)).hom ≫ c) ⊗ₘ (((ρ_ (z c₁)).hom ≫ b) ⊗ₘ ((ρ_ (z c₀)).hom ≫ a))) ≫
      (α_ R L Y').inv).f) (β_ R L).hom.f (𝟙 Y'.1)).trans ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (g₀ ≫ ·)
      (congrArg (fun m => m.f) key)).trans ?_)
    rw [MonoidalCategory.tensorHom_id]
    exact (Category.assoc _ _ _).symm
  · rw [MonoidalCategory.id_tensorHom]
    rfl

end ShortProofs.TuraevViroExtended

end
