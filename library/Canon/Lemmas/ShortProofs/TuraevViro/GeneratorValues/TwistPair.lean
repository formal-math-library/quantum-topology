/-
The twist between the fixed string nets of the two erasures of the annulus with a wound edge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.NetRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistSpheres
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeIso

/-!
# The twist on the annulus with two loops

The annulus with two loops, a straight edge `L` and a wound edge `Q` gives a fixed string net on
each of the two decompositions with one of the edges erased.  Renamed along the isomorphism that
sends `L` to `Q`, they differ by the inverse twist of the colour of the first disc.

## Main results

* `eq_smul_relabelNet_of_twist`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TuraevViro.Excision (CellRelabel)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D₀ V₀ E₀ F₀ D₁ V₁ E₁ F₁ : Type t} [Finite D] [Finite D₀] [Finite D₁]
  {M : CombinatorialMapB D V E F} {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {ι₀ : D₀ → D} {ι₁ : D₁ → D}
  {o : Orientation M} {o₀ : Orientation M₀} {o₁ : Orientation M₁}
  {base baseB : F → D} {base₀ : F₀ → D₀} {base₁ base₁' : F₁ → D₁}
  {Z : F → Option (Center C)} {Z₀ : F₀ → Option (Center C)} {Z₁ : F₁ → Option (Center C)}
  {L x Q y : D}

/-- **The fixed nets of the two erasures differ by the inverse twist.** -/
theorem eq_smul_relabelNet_of_twist
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (hL : walk M L = [L, x, M.flip Q]) (hl : walk M (M.flip L) = [M.flip L, y, Q])
    (hx : walk M (M.flip x) = [M.flip x]) (hy : walk M (M.flip y) = [M.flip y])
    (hcov : ∀ f, f = M.face L ∨ f = M.face (M.flip L) ∨ f = M.face (M.flip x) ∨
      f = M.face (M.flip y))
    (hV : ∀ p, p = M.vert L ∨ p = M.vert (M.flip L))
    (hc₀ : EraseCompatible M M₀ ι₀ (M.flip Q) o o₀ baseB base₀)
    (hn₀ : Z₀ (hc₀.1.faceMap (M.face (M.flip Q))) = none)
    (hZ₀ : ∀ f, Z₀ (hc₀.1.faceMap f) = Z f) (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Z f ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face L → f ≠ M.face (M.flip L) → base f = baseB f)
    (hc₁ : EraseCompatible M M₁ ι₁ L o o₁ base base₁)
    (hn₁ : Z₁ (hc₁.1.faceMap (M.face L)) = none) (hZ₁ : ∀ f, Z₁ (hc₁.1.faceMap f) = Z f)
    (hb₁ : ∀ f, M₁.face (base₁ f) = M₁.face (base₁' f))
    (hbY₁ : ∀ f, Z₁ f ≠ none → base₁ f = base₁' f)
    (hQ : ι₁ (base₁' (hc₁.1.faceMap (M.face L))) = Q)
    (R : CellRelabel M₀ M₁) (hZ : ∀ f, Z₀ f = Z₁ (R.face f))
    (ho : ∀ d, o₀.1 d = o₁.1 (R.dart d)) (hb : ∀ f, R.dart (base₀ f) = base₁' (R.face f))
    (hR : ∀ z, ι₀ z = L → ι₁ (R.dart z) = Q) {t : k}
    (ht : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app
        ((leaf nil).block (⇑(M.rot⁻¹ * M.flip))
          (fun i => treeColour (Z (M.face (M.flip i)))) x) = t • 𝟙 _)
    (z : fixedNets k M o base Z) (y₀ : extendedSpace k C M₀ o₀ base₀ Z₀)
    (y₁ : extendedSpace k C M₁ o₁ base₁' Z₁)
    (hy₀ : y₀ = extendedEraseEdgeNet k hc₀ hn₀
      (extendedPrecomp (fun f => eqToHom (congrArg discSource (hZ₀ f)))
        (extendedRebase k o hB hBY z.1)))
    (hy₁ : y₁ = extendedRebase k o₁ hb₁ hbY₁ (extendedEraseEdgeNet k hc₁ hn₁
      (extendedPrecomp (fun f => eqToHom (congrArg discSource (hZ₁ f))) z.1)))
    (hf : relabelNet R hZ ho hb k y₀ ∈ fixedNets k M₁ o₁ base₁' Z₁)
    (hf₁ : y₁ ∈ fixedNets k M₁ o₁ base₁' Z₁) :
    y₁ = t • relabelNet R hZ ho hb k y₀ := by
  have hne : M.vert L ≠ M.vert (M.flip L) := hc₁.1.vert_ne
  have hneQ : M.vert Q ≠ M.vert (M.flip Q) := fun e =>
    hc₀.1.vert_ne (by rw [M.flip_flip]; exact e.symm)
  have hVQ : ∀ p, p = M.vert Q ∨ p = M.vert (M.flip Q) := fun p => by
    rcases hV p, hV (M.vert Q), hV (M.vert (M.flip Q)) with
      ⟨h | h, h' | h', h'' | h''⟩ <;> first
      | exact Or.inl (h.trans h'.symm)
      | exact Or.inr (h.trans h''.symm)
      | exact absurd (h'.trans h''.symm) hneQ
  have h₀ := isTreeSphere_straight hc₀ hn₀ hL hl hx hy hcov hne hV
  have hb₁f : ∀ f, M₁.face (base₁' f) = f := fun f => (hb₁ f).symm.trans (hc₁.2.2.2.2.1 f)
  have h₁ := isTreeSphere_wound hc₁ hb₁f hQ hn₁ hL hl hx hy hcov hneQ hVQ
  obtain ⟨hn, hlast⟩ := branch_of_walk hL
  obtain ⟨hm, hlast'⟩ := branch_of_walk hl
  obtain ⟨e₁, e₂, h⟩ := evalTree_twist k hθ hc₀ hn₀ hZ₀ h₀ rfl hB hBY hoff hc₁ hn₁ hZ₁ h₁ rfl hQ
    hb₁ hbY₁ hn hlast hm hlast'
  have hstep : (M.rot⁻¹ * M.flip) L = x := by
    rw [walk, hn] at hL
    exact (List.cons.inj (List.cons.inj hL).2).1
  have hface : R.face (hc₀.1.faceMap (M.face (M.flip Q))) = hc₁.1.faceMap (M.face L) := by
    have e₀ : ι₀ (base₀ (hc₀.1.faceMap (M.face (M.flip Q)))) = L := by
      have hp : (M.rot⁻¹ * M.flip) (M.flip Q) = L := by
        rw [walk, hn] at hL
        have hQ₂ := (List.cons.inj (List.cons.inj (List.cons.inj hL).2).2).1
        rw [← hQ₂]
        have := Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := L)
        rwa [hn] at this
      rw [hc₀.new_faceMap, hp]
    have e₁ := (hR _ e₀).trans hQ.symm
    exact (congrArg R.face (h₀.face_base _)).symm.trans ((R.map_face _).trans
      ((congrArg M₁.face (hc₁.1.injective e₁)).trans (hb₁f _)))
  have hev := evalTree_relabelNet R hZ ho hb h₀ h₁ hface y₀
  have ht' : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app
      ((leaf nil).block (⇑(M.rot⁻¹ * M.flip))
        (fun i => treeColour (Z (M.face (M.flip i)))) ((M.rot⁻¹ * M.flip) L)) = t • 𝟙 _ := by
    rw [hstep]
    exact ht
  have htw : evalTree k o₁ h₁ y₁ = t • evalTree k o₁ h₁ (relabelNet R hZ ho hb k y₀) := by
    have key : ∀ {P Q A B : DrinfeldCenter C} (a : P = A ⊗ B) (b : A ⊗ B = Q) (f : A ⟶ A)
        (_ : f = t • 𝟙 A) {W : C} (g : W ⟶ (DrinfeldCenter.forget C).obj P),
        g ≫ (DrinfeldCenter.forget C).map (eqToHom a ≫ f ▷ B ≫ eqToHom b) =
          t • (g ≫ eqToHom (congrArg (DrinfeldCenter.forget C).obj (a.trans b))) := by
      rintro P Q A B rfl rfl f rfl W g
      simp
      exact Linear.comp_smul _ _ _ _ _ _
    rw [hy₁, h z.1, ← hy₀]
    refine (key e₁ e₂ _ ht' _).trans (congrArg (t • ·) ?_)
    rw [hev]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
      (Category.comp_id _))
  have : (⟨y₁, hf₁⟩ : fixedNets k M₁ o₁ base₁' Z₁) = t • ⟨_, hf⟩ :=
    (treeNetEquiv k o₁ h₁ hdim).injective ((DrinfeldCenter.forget C).map_injective (by
      rw [map_smul, Functor.map_smul]
      exact htw))
  exact congrArg Subtype.val this

end ShortProofs.TuraevViroExtended
